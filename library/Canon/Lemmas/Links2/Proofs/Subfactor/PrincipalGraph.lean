import Canon.Lemmas.SharedLemmasB.Proofs.PointedGraph
import Canon.Lemmas.Links2.Proofs.Subfactor.StandardLattice
import Canon.Other.Proofs.Subfactor.LatticeInvariants

/-!
# Principal graphs

The proofs read a principal graph off an abstract sequence of algebras with Jones projections,
`Canon.Subfactor.principalPart`.  The official definitions read it off an increasing sequence of
subalgebras.  When the algebras of the first sequence are the subalgebras of the second, the two
pointed graphs are isomorphic: a bijection of their vertices keeps the marked vertex, the depths and
the numbers of edges.

## Main results

* `exists_equiv_principalPart`: the isomorphism, for any such sequences.
* `isomorphic_principalGraph`: the principal graphs of a standard λ-lattice agree.
-/

open Module Subfactor
open scoped ComplexOrder

universe v w

namespace Published2.Links.Subfactor

open SharedLemmasB (pointedGraphEquiv)

section Sequence

variable {𝔅 : Type v} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {A : ℕ → Type w} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {A₀ : ℕ → StarSubalgebra ℂ 𝔅} {e₀ : ℕ → 𝔅} {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)}

/-- Let `A₀ 0 ⊆ A₀ 1 ⊆ ⋯` be finite-dimensional subalgebras with a faithful positive functional and
Jones projections `e₀`, and let `A 0 → A 1 → ⋯` be the same algebras as a sequence of maps.  Then
the graph of the proofs for the sequence is the official graph for the subalgebras: a bijection of
vertices keeps the depths, the marked vertex and the numbers of edges. -/
theorem exists_equiv_principalPart
    (h₀ : Canon.Subfactor.IsMinimalProjection (1 : A 0))
    (h₁ : LambdaLattice.IsMinimalProjection (A₀ 0) 1 ∧ (1 : 𝔅) ∉ projectionIdeal A₀ e₀ 0)
    [∀ k, FiniteDimensional ℂ (A₀ k)] (t : 𝔅 →ₗ[ℂ] ℂ)
    (ht : ∀ k, ∀ x ∈ A₀ k, x ≠ 0 → 0 < t (star x * x))
    (he₀zero : e₀ 0 = 0) (he₀mem : ∀ k, e₀ (k + 1) ∈ A₀ (k + 2)) (hmono : ∀ k, A₀ k ≤ A₀ (k + 1))
    (g : ∀ k, A₀ k ≃⋆ₐ[ℂ] A k)
    (hι : ∀ k (x : A₀ k) (h : x.1 ∈ A₀ (k + 1)), ι k (g k x) = g (k + 1) ⟨x.1, h⟩)
    (he : ∀ k (h : e₀ (k + 1) ∈ A₀ (k + 2)), g (k + 2) ⟨e₀ (k + 1), h⟩ = e k) :
    ∃ f : ProjectionVertex A₀ e₀ ≃ (Canon.Subfactor.principalPart e ι h₀).V,
      (∀ v, (f v).1 = v.1) ∧
      f (projectionGraph A₀ e₀ h₁).base = (Canon.Subfactor.principalPart e ι h₀).base ∧
      ∀ v w, (Canon.Subfactor.principalPart e ι h₀).mult (f v) (f w) =
        (projectionGraph A₀ e₀ h₁).adj v w := by
  have hbij : ∀ k, Function.Bijective (g k).toStarAlgHom := fun k => (g k).bijective
  have key : ∀ k (x : A₀ k), (LambdaLattice.IsMinimalProjection (A₀ k) x.1 ∧
      x.1 ∉ projectionIdeal A₀ e₀ k) ↔ Canon.Subfactor.IsMinimalProjection (g k x) ∧
        g k x ∉ Canon.Subfactor.basicIdeal e k := fun k x => and_congr
    ((isMinimalProjection_iff_other (A₀ k) t (ht k) x).trans
      (isMinimalProjection_other_map_iff _ (hbij k) x).symm)
    (mem_basicIdeal_iff_other A₀ e₀ e (fun k => (g k).toStarAlgHom) he₀zero he₀mem hbij he k
      x).not.symm
  let E : ∀ k, {p : 𝔅 // LambdaLattice.IsMinimalProjection (A₀ k) p ∧
      p ∉ projectionIdeal A₀ e₀ k} ≃ Canon.Subfactor.NewProjection e k := fun k =>
    { toFun := fun p => ⟨g k ⟨p.1, p.2.1.1⟩, (key k _).1 p.2⟩
      invFun := fun q =>
        ⟨((g k).symm q.1).1, (key k _).2 (by rw [(g k).apply_symm_apply]; exact q.2)⟩
      left_inv := fun p => by simp
      right_inv := fun q => Subtype.ext ((g k).apply_symm_apply _) }
  have hE : ∀ k p q, LambdaLattice.ProjectionEquiv (A₀ k) p.1 q.1 ↔
      (Canon.Subfactor.equivalenceSetoid e k).r (E k p) (E k q) := fun k p q => by
    have aux (v : A₀ k) : star v.1 * v.1 = p.1 ∧ v.1 * star v.1 = q.1 ↔
        star (g k v) * g k v = (E k p).1 ∧ g k v * star (g k v) = (E k q).1 := by
      rw [← map_star, ← map_mul, ← map_mul]
      have h (x y : A₀ k) : x.1 = y.1 ↔ g k x = g k y :=
        Subtype.ext_iff.symm.trans (EquivLike.injective (g k)).eq_iff.symm
      exact and_congr (h (star v * v) ⟨p.1, p.2.1.1⟩) (h (v * star v) ⟨q.1, q.2.1.1⟩)
    exact ⟨fun ⟨v, hv, h⟩ => ⟨_, (aux ⟨v, hv⟩).1 h⟩, fun ⟨v, h⟩ => ⟨_, ((g k).symm v).2,
      (aux _).2 (by rwa [(g k).apply_symm_apply])⟩⟩
  let f : ProjectionVertex A₀ e₀ ≃ (Canon.Subfactor.principalPart e ι h₀).V :=
    Equiv.sigmaCongrRight fun k => Quot.congr (E k) (hE k)
  refine ⟨f, fun v => rfl, ?_, fun v w => ?_⟩
  · exact congrArg (Sigma.mk 0) (congrArg (Quotient.mk _) (Subtype.ext (map_one (g 0))))
  have hup : ∀ v w : ProjectionVertex A₀ e₀, w.1 = v.1 + 1 →
      Canon.Subfactor.upEdges e ι (f v) (f w) =
        finrank ℂ (projectionCorner A₀ w.1 v.2.out.1 w.2.out.1) := by
    rintro ⟨k, a⟩ ⟨_, b⟩ rfl
    have ha := hmono k a.out.2.1.1
    refine Eq.trans ?_ (finrank_cornerSubspace_eq_corner A₀ (fun k => (g k).toStarAlgHom) hbij
      (k + 1) ⟨a.out.1, ha⟩ ⟨b.out.1, b.out.2.1.1⟩)
    refine (show _ = Canon.Subfactor.edgeCount e ι k (Quot.congr (E k) (hE k) a)
      (Quot.congr (E (k + 1)) (hE (k + 1)) b) from dif_pos rfl).trans ?_
    conv_lhs => rw [← Quot.out_eq a, ← Quot.out_eq b]
    exact congrArg (fun x => finrank ℂ (Canon.Subfactor.cornerSubspace x _)) (hι k ⟨_, _⟩ ha)
  have hzero : ∀ v w, w.1 ≠ v.1 + 1 → Canon.Subfactor.upEdges e ι (f v) (f w) = 0 :=
    fun v w h => dif_neg h
  change Canon.Subfactor.upEdges e ι (f v) (f w) + Canon.Subfactor.upEdges e ι (f w) (f v) =
    ite _ _ _
  split_ifs with h1 h2
  · rw [hup v w h1, hzero w v (by omega), add_zero]
  · rw [hzero v w h1, hup w v h2, zero_add]
  · rw [hzero v w h1, hzero w v h2]

end Sequence

/-- The official principal graph of a standard λ-lattice is isomorphic to the principal graph of the
lattice of the proofs that it gives. -/
theorem isomorphic_principalGraph_toOther {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄) (hL : L.IsStandard) :
    L.principalGraph.Isomorphic (pointedGraphEquiv (L.toOther hL).principalGraph).2 := by
  have h : ∀ k, L.alg 0 k = L.alg 0 (0 + k) := fun k => by rw [Nat.zero_add]
  have := L.alg_finite 0
  obtain ⟨f, -, hbase, hf⟩ := exists_equiv_principalPart (A₀ := L.alg 0) (e₀ := L.e)
    (e := (L.toOther hL).rowProj 0) (ι := (L.toOther hL).rowIncl 0)
    ((L.toOther hL).isMinimalProjection_one 0) L.isMinimalProjection_one L.tr
    (fun k x _ hx => by
      obtain ⟨r, hr, hxr⟩ := L.tr_star_mul_self_pos x hx
      exact hxr.symm ▸ Complex.zero_lt_real.2 hr) L.e_zero
    (fun k => L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (L.e_mem (k + 1) (by omega)))
    (fun k => L.alg_mono _ _ _ _ le_rfl k.le_succ)
    (fun k => StarAlgEquiv.ofBijective (StarSubalgebra.inclusion (h k).le)
      ⟨StarSubalgebra.inclusion_injective _, fun x => ⟨⟨x.1, (h k).ge x.2⟩, rfl⟩⟩)
    (fun k x hx => rfl) fun k hk => Subtype.ext (congrArg (fun m => L.e (m + 1)) k.zero_add.symm)
  exact ⟨f, hbase, hf⟩

/-- The principal graph of a standard λ-lattice of the proofs is isomorphic, as a pointed graph, to
the official principal graph of the official standard λ-lattice that it is. -/
theorem isomorphic_principalGraph (L : Canon.Subfactor.StandardLambdaLattice) :
    (StandardLattice.ofOther L).principalGraph.Isomorphic
      (pointedGraphEquiv L.principalGraph).2 := by
  have h := isomorphic_principalGraph_toOther _ (StandardLattice.ofOther L).isStandard
  rwa [StandardLattice.toOther_ofOther] at h

end Published2.Links.Subfactor

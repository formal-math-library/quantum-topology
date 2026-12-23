import Canon.Lemmas.Links2.Proofs.Subfactor.PrincipalGraph
import Canon.Lemmas.Subfactor.Gap.GradedFields
import Canon.Published2.PointedGraph.Depth

/-!
# The depth of a vertex of the principal graph of a standard λ-lattice

The proofs define the depth of a vertex of the principal graph of a standard λ-lattice as the number
of the algebra whose minimal projections form the vertex. It is the official depth, the distance
from the base vertex, in the principal graph of the proofs and in the official one.

## Main results

* `depth_eq_level`: the official depth in the official principal graph of a λ-lattice.
* `exists_equiv_depth`: an isomorphism of the two principal graphs carries one depth to the other.
* `depth_eq`: the depth of the proofs is the distance in the graph of the proofs.
-/

namespace Published2.Links.Subfactor

open SharedLemmasB (pointedGraphEquiv)

/-- A function on the vertices of a pointed graph is the official depth if it vanishes at the base
vertex only, grows by at most one along an edge, and drops by one along some edge wherever it does
not vanish. -/
private theorem depth_eq_of_levels {V : Type*} (G : PointedGraph V) (d : V → ℕ)
    (h0 : ∀ v, d v = 0 ↔ v = G.base) (h1 : ∀ v w, G.adj v w ≠ 0 → d w ≤ d v + 1)
    (h2 : ∀ v, d v ≠ 0 → ∃ u, G.adj u v ≠ 0 ∧ d u + 1 = d v) (v : V) :
    PointedGraph.depth G v = d v := by
  refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
  · obtain ⟨n, hn⟩ : ∃ n, d v = n := ⟨_, rfl⟩
    rw [hn]
    induction n generalizing v with
    | zero =>
      rw [(h0 v).1 hn]
      exact SimpleGraph.edist_self.le
    | succ n ih =>
      obtain ⟨u, hu, hun⟩ := h2 v (by omega)
      have hne : u ≠ v := by
        rintro rfl
        omega
      refine (SimpleGraph.edist_triangle (v := u)).trans ?_
      rw [SimpleGraph.edist_eq_one_iff_adj.2 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, .inl hu⟩)]
      exact add_le_add_left (ih u (by omega)) 1
  · have key : ∀ {a b : V} (q : (SimpleGraph.fromRel fun v w ↦ G.adj v w ≠ 0).Walk a b),
        d b ≤ d a + q.length := fun {a b} q ↦ by
      induction q with
      | nil => simp
      | cons h q ih =>
        have h3 := ((SimpleGraph.fromRel_adj _ _ _).1 h).2
        have h4 := h1 _ _ (h3.elim id fun h ↦ by rwa [G.adj_comm])
        rw [SimpleGraph.Walk.length_cons]
        omega
    have h5 := key p
    rw [(h0 _).2 rfl, zero_add] at h5
    exact_mod_cast h5

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

private theorem level_eq_zero_iff (L : LambdaLattice 𝔄) (v : L.PrincipalVertex) :
    v.1 = 0 ↔ v = L.principalGraph.base := by
  refine ⟨fun h ↦ L.eq_of_projectionEquiv_out h rfl ?_, fun h ↦ h ▸ rfl⟩
  rw [L.eq_one_of_isMinimalProjection_alg_zero_zero (L.isMinimalProjection_out v h).1,
    L.out_base_eq_one]
  exact LambdaLattice.ProjectionEquiv.refl _ (one_mem _) ⟨IsIdempotentElem.one, star_one 𝔄⟩

private theorem level_le_of_adj (L : LambdaLattice 𝔄) (v w : L.PrincipalVertex)
    (h : L.principalGraph.adj v w ≠ 0) : w.1 ≤ v.1 + 1 := by
  change (if w.1 = v.1 + 1 then _ else if v.1 = w.1 + 1 then _ else 0) ≠ 0 at h
  split_ifs at h <;> omega

/-- The official depth of a vertex of the official principal graph of a λ-lattice is the number of
the algebra whose minimal projections form the vertex. -/
theorem depth_eq_level (L : LambdaLattice 𝔄) (v : L.PrincipalVertex) :
    PointedGraph.depth L.principalGraph v = v.1 :=
  depth_eq_of_levels _ (fun v ↦ v.1) (level_eq_zero_iff L) (level_le_of_adj L)
    (fun v hv ↦ (L.exists_adj_ne_zero_of_fst_ne_zero v hv).imp fun _ h ↦ h.symm) v

private theorem exists_equiv_depth_toOther {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄) (hL : L.IsStandard) :
    ∃ f : L.PrincipalVertex ≃ (L.toOther hL).principalGraph.V,
      f L.principalGraph.base = (L.toOther hL).principalGraph.base ∧
      (∀ v w, (L.toOther hL).principalGraph.mult (f v) (f w) = L.principalGraph.adj v w) ∧
      ∀ v, (L.toOther hL).depth (f v) = v.1 := by
  have h : ∀ k, L.alg 0 k = L.alg 0 (0 + k) := fun k ↦ by rw [Nat.zero_add]
  have := L.alg_finite 0
  obtain ⟨f, hlevel, hbase, hf⟩ := exists_equiv_principalPart (A₀ := L.alg 0) (e₀ := L.e)
    (e := (L.toOther hL).rowProj 0) (ι := (L.toOther hL).rowIncl 0)
    ((L.toOther hL).isMinimalProjection_one 0) L.isMinimalProjection_one L.tr
    (fun k x _ hx ↦ by
      obtain ⟨r, hr, hxr⟩ := L.tr_star_mul_self_pos x hx
      exact hxr.symm ▸ Complex.zero_lt_real.2 hr) L.e_zero
    (fun k ↦ L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (L.e_mem (k + 1) (by omega)))
    (fun k ↦ L.alg_mono _ _ _ _ le_rfl k.le_succ)
    (fun k ↦ StarAlgEquiv.ofBijective (StarSubalgebra.inclusion (h k).le)
      ⟨StarSubalgebra.inclusion_injective _, fun x ↦ ⟨⟨x.1, (h k).ge x.2⟩, rfl⟩⟩)
    (fun k x hx ↦ rfl) fun k hk ↦ Subtype.ext (congrArg (fun m ↦ L.e (m + 1)) k.zero_add.symm)
  exact ⟨f, hbase, hf, hlevel⟩

/-- The official principal graph of a standard λ-lattice of the proofs is isomorphic to the
principal graph of the proofs by a bijection of vertices that keeps the base vertex and the numbers
of edges and carries the official depth to the depth of the proofs. -/
theorem exists_equiv_depth (L : Canon.Subfactor.StandardLambdaLattice) :
    ∃ f : (StandardLattice.ofOther L).PrincipalVertex ≃ L.principalGraph.V,
      f (StandardLattice.ofOther L).principalGraph.base = L.principalGraph.base ∧
      (∀ v w, L.principalGraph.mult (f v) (f w) =
        (StandardLattice.ofOther L).principalGraph.adj v w) ∧
      ∀ v, PointedGraph.depth (StandardLattice.ofOther L).principalGraph v = L.depth (f v) := by
  have h := exists_equiv_depth_toOther _ (StandardLattice.ofOther L).isStandard
  rw [StandardLattice.toOther_ofOther] at h
  obtain ⟨f, hbase, hf, hlevel⟩ := h
  exact ⟨f, hbase, hf, fun v ↦ by rw [depth_eq_level, hlevel]⟩

/-- The depth of a vertex of the principal graph in the proofs is the official depth, the distance
from the base vertex, in the same graph. -/
theorem depth_eq (L : Canon.Subfactor.StandardLambdaLattice) (v : L.principalGraph.V) :
    PointedGraph.depth (pointedGraphEquiv L.principalGraph).2 v = L.depth v := by
  have h := exists_equiv_depth_toOther _ (StandardLattice.ofOther L).isStandard
  rw [StandardLattice.toOther_ofOther] at h
  obtain ⟨f, hbase, hf, hlevel⟩ := h
  have hlevel' : ∀ w, (f.symm w).1 = L.depth w := fun w ↦ by
    rw [← hlevel, Equiv.apply_symm_apply]
  have hf' : ∀ v w, L.principalGraph.mult v w =
      (StandardLattice.ofOther L).principalGraph.adj (f.symm v) (f.symm w) := fun v w ↦ by
    rw [← hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine depth_eq_of_levels _ L.depth (fun v ↦ ?_) (fun v w hvw ↦ ?_) (fun v hv ↦ ?_) v
  · rw [← hlevel', level_eq_zero_iff, Equiv.symm_apply_eq, hbase]
    rfl
  · rw [← hlevel', ← hlevel']
    exact level_le_of_adj _ _ _ (hf' v w ▸ hvw)
  · rw [← hlevel'] at hv
    obtain ⟨u, hu, huv⟩ := LambdaLattice.exists_adj_ne_zero_of_fst_ne_zero _ _ hv
    refine ⟨f u, ?_, by rw [hlevel, hu, hlevel']⟩
    change L.principalGraph.mult (f u) v ≠ 0
    rwa [hf', Equiv.symm_apply_apply]

end Published2.Links.Subfactor

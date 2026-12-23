import Canon.Bridge.Proofs.HigherBord.Embedded.Ours
import Canon.Lemmas.Links3.Proofs.Bordism.ContinuousBordisms
import Canon.Lemmas.Manifold.ConnectedSum.Interior

/-!
# Closed manifolds times an interval

A closed manifold is an object of the bordisms cut in one direction.  The official notion says that
the manifold is embedded as the fibre of the object over the midpoint of its first interval.  The
proofs use the objects that are the product of the embedded manifold with their interval.  These are
the official ones whose manifold is such a product.

## Main results

* `exists_isSmoothEmbedding_iff`: the two notions of an embedding into `ℝ^∞` agree.
* `isThickening_iff`: an element is the manifold times its interval if and only if the manifold is
  embedded as its fibre over the midpoint and the element is a product.
-/

open CategoryTheory Simplicial Set Function HigherBord Canon.Bordism
open Unoriented.BordismB (ClosedManifold)
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ThickenedManifold

variable {k : ℕ} {X : Canon.ClosedManifold k} {e : X.carrier → ℕ → ℝ}

/-- A map from a closed manifold to `ℝ^∞` is a smooth embedding into some `ℝ^N` if and only if, with
a constant time, it is an injective immersion into some `ℝ^r × ℝ`. -/
theorem exists_isSmoothEmbedding_iff (c : Fin (1 + 0) → ℝ) :
    (∃ N : ℕ, (∀ x j, N ≤ j → e x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 k) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) => e x j) ↔
    ∃ (r : ℕ) (j : X.carrier → (Fin r → ℝ) × (Fin (1 + 0) → ℝ)),
      ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) ∞ j ∧ Injective j ∧
      (∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) j x)) ∧
      ∀ x, e x = extendZero r (j x).1 ∧ (j x).2 = c := by
  constructor
  · rintro ⟨r, hr, he⟩
    have hs : ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) ∞
        fun x => ((fun i : Fin r => e x i), c) := he.contMDiff.prodMk_space contMDiff_const
    refine ⟨r, _, hs, fun a b hab => he.isEmbedding.injective (congrArg Prod.fst hab), fun x => ?_,
      fun x => ⟨funext fun i => ?_, rfl⟩⟩
    · refine injective_mfderiv_of_comp ((hs x).mdifferentiableAt (by simp)) (φ := Prod.fst)
        differentiableAt_fst (Filter.Eventually.of_forall fun _ => rfl) ?_
      exact (he.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
    · by_cases hi : i < r
      · simp [extendZero, hi]
      · simp [extendZero, hi, hr x i (not_lt.1 hi)]
  · rintro ⟨r, j, hs, hi, hd, hj⟩
    have h1 : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ fun x => (j x).1 :=
      ((contMDiff_prod_module_iff _).1 hs).1
    have he : IsEmbeddingFamily (M := X) fun (_ : Canon.TopologicalSimplex 0) x => e x := by
      refine ⟨0, r, fun q => (j q.2).1, fun _ => 0, h1.comp contMDiff_snd, continuous_const,
        fun s x => (hj x).1, fun s => ⟨fun a b hab => hi (Prod.ext hab ?_),
          fun x => ?_⟩⟩
      · exact (hj a).2.trans (hj b).2.symm
      · exact injective_mfderiv_of_comp ((h1 x).mdifferentiableAt (by simp))
          (φ := fun y : Fin r → ℝ => (y, c)) (by fun_prop)
          (Filter.Eventually.of_forall fun x => show ((j x).1, c) = j x from
            Prod.ext rfl (hj x).2.symm) (hd x)
    exact he.exists_isSmoothEmbedding (stdSimplex.vertex 0)

variable {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
  {p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌}
  {v : BordismFamilyOfDim (k + 1) 1 1 (fun i => (K.unop i).len) 0}

/-- Every element of the bordisms of the proofs over a point has the intervals and the manifold of a
vertex of the official ones. -/
theorem exists_vertex (v : BordismFamilyOfDim (k + 1) 1 1 (fun i => (K.unop i).len) 0) :
    ∃ p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌,
      v.intervals = toGrid (PBordGamma.intervals p) ∧
        v.part 0 = restrictStd (PBordGamma.total p 0) := by
  obtain ⟨q, rfl⟩ := ContinuousBordisms.toOfDim_bijective.2 v
  rw [Nat.add_comm 1 k]
  exact ⟨q, rfl, rfl⟩

/-- **Thickenings.** Let an element `v` of the bordisms of the proofs have the intervals and the
manifold of a vertex `p` of the official ones.  It is the closed manifold `X`, embedded by `e`,
times its interval if and only if `X` is embedded by `e` as the fibre of `p` over the midpoint of
its first interval, and `p` is a product with its interval. -/
theorem isThickening_iff (hI : v.intervals = toGrid (PBordGamma.intervals p))
    (hM : v.part 0 = restrictStd (PBordGamma.total p 0)) :
    IsThickening v X e ↔
      PBordGamma.IsEmbeddedClosedManifold p (.ofOther X)
          (fun x => (e x, fun _ => PBordGamma.midpoint p (Fin.addNat 0 0) 0, ExtSimplex.vertex 0)) ∧
        ∀ y ∈ PBordGamma.total p 0, ∀ t, (t, y.2.2) ∈ boxFamily (PBordGamma.intervals p) →
          (y.1, t, y.2.2) ∈ PBordGamma.total p 0 := by
  have hs : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 :=
    fun s => ContinuousBordisms.extSimplex_zero_eq s _
  let I := PBordGamma.intervals p
  set c := PBordGamma.midpoint p (Fin.addNat 0 0) 0 with hc
  have hcbox : ((fun _ => c, ExtSimplex.vertex 0) : (Fin (1 + 0) → ℝ) × ExtSimplex 0) ∈
      boxFamily I := fun i => by
    obtain rfl : i = Fin.addNat 0 0 := Subsingleton.elim (α := Fin 1) _ _
    have h1 := (I (Fin.addNat 0 0)).lt 0 (ExtSimplex.vertex 0)
    have h2 := (I (Fin.addNat 0 0)).b_mono 0 (Fin.last _) (Fin.zero_le _) (ExtSimplex.vertex 0)
    simp only [hc, PBordGamma.midpoint]
    constructor <;> linarith
  have hkey : v.part 0 = {q | timeParam q ∈ v.intervals.box ∧ q.1.1 ∈ range e} ↔
      ∀ a t, (a, t, ExtSimplex.vertex 0) ∈ PBordGamma.total p 0 ↔
        (t, ExtSimplex.vertex 0) ∈ boxFamily I ∧ a ∈ range e := by
    rw [hM, hI, Set.ext_iff]
    have h : ∀ q : Point 1 0, (q ∈ restrictStd (PBordGamma.total p 0) ↔
        (q.1.1, q.1.2, ExtSimplex.vertex 0) ∈ PBordGamma.total p 0) ∧
        (timeParam q ∈ (toGrid I).box ↔ (q.1.2, ExtSimplex.vertex 0) ∈ boxFamily I) := fun q => by
      rw [← hs (stdToExt q.2)]
      exact ⟨Iff.rfl, Iff.rfl⟩
    refine ⟨fun h' a t => ?_, fun h' q => ?_⟩
    · let q : Point 1 0 := ((a, t), stdSimplex.vertex 0)
      exact (h q).1.symm.trans ((h' q).trans (and_congr_left' (h q).2))
    · exact (h q).1.trans ((h' _ _).trans (and_congr_left' (h q).2.symm))
  refine (and_congr (exists_isSmoothEmbedding_iff fun _ => c) hkey).trans ?_
  constructor
  · rintro ⟨⟨r, j, h1, h2, h3, hj⟩, hpart⟩
    refine ⟨⟨r, j, h1, h2, h3, fun x => ?_, Set.ext fun y => ⟨?_, fun ⟨hy, hyc⟩ => ?_⟩⟩,
      fun y hy t ht => ?_⟩
    · exact Prod.ext (hj x).1 (Prod.ext (hj x).2.symm rfl)
    · rintro ⟨x, rfl⟩
      exact ⟨(hpart _ _).2 ⟨hcbox, x, rfl⟩, rfl⟩
    · obtain ⟨a, t, s⟩ := y
      obtain rfl := hs s
      obtain ⟨-, x, rfl⟩ := (hpart a t).1 hy
      refine ⟨x, Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)⟩
      obtain rfl : i = Fin.addNat 0 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hyc.symm
    · obtain ⟨a, t', s⟩ := y
      obtain rfl := hs s
      exact (hpart a t).2 ⟨ht, ((hpart a t').1 hy).2⟩
  · rintro ⟨⟨r, j, h1, h2, h3, hj, hrange⟩, hprod⟩
    refine ⟨⟨r, j, h1, h2, h3, fun x => ?_⟩, fun a t => ⟨fun h => ?_, fun ⟨ht, x, hx⟩ => ?_⟩⟩
    · exact ⟨congrArg Prod.fst (hj x), (congrArg (fun y => y.2.1) (hj x)).symm⟩
    · obtain ⟨x, hx⟩ := hrange.ge ⟨hprod _ h (fun _ => c) hcbox, rfl⟩
      exact ⟨StablePBordTuple.mem_box p h, x, congrArg Prod.fst hx⟩
    · subst hx
      exact hprod _ (hrange.le (mem_range_self x)).1 t ht

end Published3.Links.ThickenedManifold

/-
The skein-valued count of all curves and that of the curves without closed components.
-/
import Canon.Lemmas.FurtherProofs.OoguriVafa.ClosedSign
import Canon.Lemmas.FurtherProofs.SkeinCount.SmallPerturbations
import Canon.Lemmas.FurtherProofs.SkeinCount.UniqueTerm

/-!
# The skein-valued count of all curves

In the count of all curves each curve has the sign of its closed components.

## Main results

* `FurtherProofs.OoguriVafa.sum_closedSign_smul_eq`: the sum of the contributions with signs does
  not depend on the list of the curves.
* `FurtherProofs.OoguriVafa.isTotalCount_iff_isCount`: the count agrees with
  `SkeinCount.IsCount`, where all signs are `1`, if this is so for the solutions of small
  perturbations.
* `FurtherProofs.OoguriVafa.IsTotalCount.exists_forall_sub_mem`: small perturbations with one
  solution.
-/

open AlgebraicTopology Filter Set SkeinCount
open scoped Manifold ContDiff

namespace FurtherProofs.OoguriVafa

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}

/-- **The sum of the contributions with signs** does not depend on the list of the curves. -/
theorem sum_closedSign_smul_eq {Λ : Perturbation σ J (range i)} {S : Set (BareMap (range i))}
    {m : ℕ} {u : Fin m → BareMap (range i)} {t : Fin m → CountSkein F} (hu : IsListOf S u)
    (ht : ∀ k, HasTerm B Λ (u k) hJ (t k)) {m' : ℕ} {u' : Fin m' → BareMap (range i)}
    (hu' : IsListOf S u') {t' : Fin m' → CountSkein F} (ht' : ∀ k, HasTerm B Λ (u' k) hJ (t' k)) :
    ∑ k, IsTotalCount.closedSign (u k) • t k = ∑ k, IsTotalCount.closedSign (u' k) • t' k := by
  choose e he using fun k => (hu'.2 (u k) (hu.1 k)).exists
  choose e' he' using fun k => (hu.2 (u' k) (hu'.1 k)).exists
  refine Fintype.sum_equiv ⟨e, e', fun k => (hu.2 (u k) (hu.1 k)).unique ((he k).trans (he' _))
    ((he k).trans (he k).symm), fun k => (hu'.2 (u' k) (hu'.1 k)).unique ((he' k).trans (he _))
      ((he' k).trans (he' k).symm)⟩ _ _ fun k => ?_
  rw [closedSign_eq_of_isIsomorphic (he k), (ht k).unique ((ht' (e k)).of_isIsomorphic (he k))]
  rfl

/-- **The count of all curves is `SkeinCount.IsCount`** if the closed components of the solutions of
small perturbations have the sign `1`, for example if there are none. -/
theorem isTotalCount_iff_isCount {v : BareMap (range i)} (hv : HasClass (range i) v.toFun A)
    (h : ∀ n, ∀ᶠ Λ in smallPerturbations σ J (range i), ∀ u ∈ solutions Λ (ofClass A) n,
      IsTotalCount.closedSign u = 1) {y : CountSkein F} :
    IsTotalCount B σ hJ A y ↔ IsCount B σ hJ (ofClass A) (CompletedSkein.of y) := by
  have hsum {n : ℤ} {m : ℕ} {Λ : Perturbation σ J (range i)} {u : Fin m → BareMap (range i)}
      {t : Fin m → CountSkein F} (hΛ : ∀ u ∈ solutions Λ (ofClass A) n,
        IsTotalCount.closedSign u = 1) (hu : IsListOf (solutions Λ (ofClass A) n) u) :
      ∑ k, IsTotalCount.closedSign (u k) • t k = ∑ k, t k :=
    Finset.sum_congr rfl fun k _ => by rw [hΛ _ (hu.1 k), one_smul]
  rw [isCount_coe_iff]
  refine and_congr_right fun _ => ⟨fun h1 => ⟨A, Subset.rfl, fun n => ⟨(h1 n).1, ?_⟩⟩,
    fun ⟨d, hd, h1⟩ n => ?_⟩
  · filter_upwards [(h1 n).2, h n] with Λ h2 h3 hΛ
    obtain ⟨m, u, t, hu, ht, h4⟩ := h2 hΛ
    rw [hsum h3 hu] at h4
    exact ⟨m, u, t, hu, ht, QuotientAddGroup.eq_iff_sub_mem.2 h4⟩
  · obtain rfl : d = A := (existsUnique_hasClass v.continuous_toFun v.mapsTo_boundary).unique
      (hd hv) hv
    refine ⟨(h1 n).1, ?_⟩
    filter_upwards [(h1 n).2, h n] with Λ h2 h3 hΛ
    obtain ⟨m, u, t, hu, ht, h4⟩ := h2 hΛ
    refine ⟨m, u, t, hu, ht, ?_⟩
    rw [hsum h3 hu]
    exact QuotientAddGroup.eq_iff_sub_mem.1 h4

/-- **The count of all curves is that of one curve** `v`, up to a high power of `z`, if a small
perturbation has no other solution. -/
theorem IsTotalCount.exists_forall_sub_mem {y : CountSkein F} (h : IsTotalCount B σ hJ A y)
    (n : ℤ) : ∃ ε > 0, ∀ Λ : Perturbation σ J (range i), Λ.IsSmall ε →
      ∀ v ∈ solutions Λ (ofClass A) n, (∀ u ∈ solutions Λ (ofClass A) n, u.IsIsomorphic v) →
        ∀ t, HasTerm B Λ v hJ t → y - closedSign v • t ∈ orderSubgroup F (1 - n) := by
  obtain ⟨ε, hε, h1⟩ := hasBasis_smallPerturbations.eventually_iff.1 (h.2 n).2
  refine ⟨ε, hε, fun Λ hΛ v hv huniq t ht => ?_⟩
  have hlist : IsListOf (solutions Λ (ofClass A) n) fun _ : Fin 1 => v :=
    ⟨fun _ => hv, fun u hu => ⟨0, huniq u hu, fun k _ => Subsingleton.elim k 0⟩⟩
  obtain ⟨m, u, t', hu, ht', h2⟩ := h1 hΛ ⟨⟨1, _, hlist⟩, fun u hu =>
    ⟨t, ht.of_isIsomorphic (huniq u hu)⟩⟩
  rwa [sum_closedSign_smul_eq hu ht' hlist fun _ => ht, Fin.sum_univ_one] at h2

end FurtherProofs.OoguriVafa

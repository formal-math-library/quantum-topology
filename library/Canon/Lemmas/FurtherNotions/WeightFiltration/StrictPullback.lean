/-
The pull-backs along regular maps are strict for the vanishing filtration.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Agreement
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Push
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Strictness of pull-backs

The vanishing filtrations of projective varieties are respected by the pull-backs along regular
maps, and strictly so: a pull-back in the step `k` is that of a class in the step `k`.

## Main results

* `FurtherNotions.WeightFiltration.exists_mem_vanishingFiltration_map_eq`
-/

open AlgebraicTopology Module Module.Grassmannian

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V']
  [Module ℂ V'] [FiniteDimensional ℂ V'] {a b a' b' : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {g : C(Z', Z)}

/-- Every regular map of projective varieties is covered by one of hypercoverings. -/
theorem exists_isHypercovering_homOver (hZ : IsZariskiClosedPair Z) (hZ' : IsZariskiClosedPair Z')
    (hg : IsRegularPairMap Z' Z g) (m : ℕ) :
    ∃ (X' : SmoothTruncation Z' m) (X : SmoothTruncation Z m),
      IsHypercovering X' ∧ IsHypercovering X ∧ Nonempty (TruncationHomOver g le_rfl X' X) := by
  obtain ⟨X', hX'⟩ := exists_isHypercovering hZ' m
  obtain ⟨X, hX, ⟨f⟩⟩ := exists_isHypercovering_hom hZ le_rfl (pushTruncation hg X')
  exact ⟨X', X, hX', hX, ⟨f.toFun, f.isRegular, f.continuous, f.face_toFun, f.toBase_toFun⟩⟩

/-- **Pull-backs are strict** for the vanishing filtration: a pull-back along a regular map that is
in the step `k` is the pull-back of a class in the step `k`. -/
theorem exists_mem_vanishingFiltration_map_eq (hZ : IsZariskiClosedPair Z)
    (hZ' : IsZariskiClosedPair Z') (hg : IsRegularPairMap Z' Z g) {i k : ℕ}
    {c : singularCohomologyB ℚ Z ℚ i}
    (hc : singularCohomologyB.map ℚ ℚ i g c ∈ vanishingFiltration Z' hZ' i k) :
    ∃ b ∈ vanishingFiltration Z hZ i k,
      singularCohomologyB.map ℚ ℚ i g b = singularCohomologyB.map ℚ ℚ i g c := by
  have hi : i + 1 < i + 2 := by omega
  have hk : i - k ≤ i + 2 := by omega
  obtain ⟨X', X, hX', hX, ⟨f⟩⟩ := exists_isHypercovering_homOver hZ hZ' hg (i + 2)
  suffices h : (vanishingFiltration Z' hZ' i k).comap (singularCohomologyB.map ℚ ℚ i g) ≤
      vanishingFiltration Z hZ i k ⊔ LinearMap.ker (singularCohomologyB.map ℚ ℚ i g) by
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.1 (h hc)
    exact ⟨b, hb, by rw [map_add, show singularCohomologyB.map ℚ ℚ i g d = 0 from hd, add_zero]⟩
  -- it is enough to show this for the real classes
  have hcomp : (vanishingFiltration Z' hZ' i k).comap (singularCohomologyB.map ℚ ℚ i g) =
      LinearMap.ker (singularCohomologyB.map ℚ ℚ i
        (g.comp (firstLevels X' hk).realisationMap)) := by
    rw [vanishingFiltration_eq_ker hZ' hi hX' k hk, singularCohomologyB.map_comp,
      LinearMap.ker_comp]
  rw [← Submodule.baseChange_le_iff (A := ℝ), hcomp]
  intro x hx
  obtain ⟨N, hN⟩ := hZ.exists_isHomologyFinite
  have := hN.finite_singularCohomologyB_rat i
  rw [mem_baseChange_ker_iff, singularCohomologyB.map_comp] at hx
  obtain ⟨b, hb, hbx⟩ := f.exists_map_firstLevels_eq_zero hk
    (singularCohomologyB.map ℝ ℝ i X.realisationMap (coefficientTensor ℚ ℝ Z i x)) (by
      rwa [f.map_realisation_map, (firstLevelsHom _ hk).map_realisation_map])
  obtain ⟨b, rfl⟩ := (hX.map_realisationMap_bijective hZ hi).2 b
  obtain ⟨y, rfl⟩ := (coefficientTensor_bijective (k := ℚ) (K := ℝ)).2 b
  rw [(firstLevelsHom X hk).map_realisation_map] at hb
  rw [f.map_realisation_map, f.map_realisation_map] at hbx
  rw [← add_sub_cancel y x]
  refine add_mem (Submodule.baseChange_mono ℝ le_sup_left ?_)
    (Submodule.baseChange_mono ℝ le_sup_right ?_)
  · rwa [vanishingFiltration_eq_ker hZ hi hX k hk, mem_baseChange_ker_iff]
  · rw [mem_baseChange_ker_iff, map_sub, map_sub, sub_eq_zero]
    exact ((hX'.map_realisationMap_bijective hZ' hi).1 hbx).symm

end FurtherNotions.WeightFiltration

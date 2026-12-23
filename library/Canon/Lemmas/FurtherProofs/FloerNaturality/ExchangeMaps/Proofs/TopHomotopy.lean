/-
Lemmas only: homotopy equivalences that keep the degree keep the highest class.
-/
import Canon.Lemmas.FloerTheory.LevelMap.Restriction
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.TopStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.HomotopyInverses

/-!
# Homotopy equivalences and the highest class

A chain map given by coefficients that keeps the degree and has an inverse up to homotopy on the
levels `i < 0` takes cycles of the levels `i ≤ 0` with the highest class to such cycles.

## Main results

* `FurtherProofs.FloerNaturality.IsTopCycle.map_of_homology`: maps that are bijective on homology.
* `FurtherProofs.FloerNaturality.IsTopCycle.map_of_hasHomotopyInverse`: homotopy equivalences.
-/

open Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FloerAnalysis.FlavourLevels
open FurtherTheory.FloerNaturality FloerAnalysis.GradedTower

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {R : Type*} [CommRing R]

/-- The shift of a single generator whose new level is a level of the target. -/
private theorem levelShift_single_of_mem {G : Type*} {L L' : Set ℤ} {e k : ℤ} (hk : k ∈ L)
    (h : k + e ∈ L') (x : G) (r : R) :
    FloerTheory.LevelMap.levelShift R G e L L' (Finsupp.single (x, ⟨k, hk⟩) r) =
      Finsupp.single (x, ⟨k + e, h⟩) r := by
  simp only [FloerTheory.LevelMap.levelShift, Finsupp.linearCombination_single]
  rw [dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one]

variable (R) in
/-- The chains of the levels `i ≤ 0`, shifted down by one, are those of the levels `i < 0`. -/
def shiftDown (G : Type*) :
    (G × ↥(Iic (0 : ℤ)) →₀ R) ≃ₗ[R] (G × Flavour.minus.levels →₀ R) :=
  LinearEquiv.ofLinearMap (FloerTheory.LevelMap.levelShift R G (-1) _ _)
    (FloerTheory.LevelMap.levelShift R G 1 _ _)
    (Finsupp.lhom_ext fun ⟨x, k, hk⟩ r => by
      have h₁ : k + 1 ∈ Iic (0 : ℤ) := by
        have : k < 0 := hk
        exact mem_Iic.2 (by omega)
      have h₂ : k + 1 + -1 ∈ Flavour.minus.levels := by rwa [add_neg_cancel_right]
      have h₃ : (⟨k + 1 + -1, h₂⟩ : Flavour.minus.levels) = ⟨k, hk⟩ :=
        Subtype.ext (add_neg_cancel_right k 1)
      rw [LinearMap.comp_apply, levelShift_single_of_mem hk h₁, levelShift_single_of_mem h₁ h₂, h₃,
        LinearMap.id_apply])
    (Finsupp.lhom_ext fun ⟨x, k, hk⟩ r => by
      have h₁ : k + -1 ∈ Flavour.minus.levels := by
        have : k ≤ 0 := hk
        exact (by omega : k + -1 < 0)
      have h₂ : k + -1 + 1 ∈ Iic (0 : ℤ) := by rwa [neg_add_cancel_right]
      have h₃ : (⟨k + -1 + 1, h₂⟩ : ↥(Iic (0 : ℤ))) = ⟨k, hk⟩ :=
        Subtype.ext (neg_add_cancel_right k 1)
      rw [LinearMap.comp_apply, levelShift_single_of_mem hk h₁, levelShift_single_of_mem h₁ h₂, h₃,
        LinearMap.id_apply])

/-- The shift commutes with maps given by coefficients. -/
theorem shiftDown_levelMap {G G' : Type*} [Finite G'] {F : G → G' → ℤ → R}
    (hfin : ∀ x y, {n | F x y n ≠ 0}.Finite) (hneg : ∀ x y n, n < 0 → F x y n = 0)
    (v : G × ↥(Iic (0 : ℤ)) →₀ R) : shiftDown R G' (levelMap F (Iic 0) v) =
      levelMap F Flavour.minus.levels (shiftDown R G v) :=
  LinearMap.congr_fun (FloerTheory.LevelMap.levelShift_levelMap (isSummable_of_finite hfin _)
    (isSummable_of_finite hfin _) hneg (-1) fun i hi k hk => .inl
      ⟨fun _ => by
        have : i ≤ 0 := hi
        exact (by omega : i + -1 < 0), fun _ => by
        have : k < 0 := hk
        exact mem_Iic.2 (by omega)⟩) v

variable {G G' : Type*} [Finite G] [Finite G'] {c : G → G → ℤ → R}
  {c' : G' → G' → ℤ → R} {F : G → G' → ℤ → R} {M : G → ℤ} {M' : G' → ℤ} {L : Set ℤ} {e : ℤ}
  {θ : G × L →₀ R} (H : IsGradedBy c M) (H' : IsGradedBy c' M')
  (hdeg : ∀ x y n, F x y n ≠ 0 → M' y = M x + 2 * n)

include H H' hdeg

/-- **Chain maps that keep the degree and are bijective on homology** keep the highest class. -/
theorem IsTopCycle.map_of_homology (hs : IsSummable F L)
    (hcomm : levelMap F L ∘ₗ levelDifferential c L = levelDifferential c' L ∘ₗ levelMap F L)
    (hinj : ∀ v, levelDifferential c L v = 0 →
      levelMap F L v ∈ LinearMap.range (levelDifferential c' L) →
        v ∈ LinearMap.range (levelDifferential c L))
    (hsurj : ∀ w, levelDifferential c' L w = 0 → ∃ v, levelDifferential c L v = 0 ∧
      levelMap F L v - w ∈ LinearMap.range (levelDifferential c' L))
    (h : IsTopCycle c M L e θ) : IsTopCycle c' M' L e (levelMap F L θ) := by
  classical
  have hfil := levelMap_filter (M := M) (M' := M') hs hdeg
  have hc := fun v => LinearMap.congr_fun hcomm v
  simp only [LinearMap.comp_apply] at hc
  have lift : ∀ {k} {w : G' × L →₀ R}, w ∈ degreeChains R L M' k → levelDifferential c' L w = 0 →
      ∃ v ∈ degreeChains R L M k, levelDifferential c L v = 0 ∧
        levelMap F L v - w ∈ LinearMap.range (levelDifferential c' L) := fun {k w} hw hw0 => by
    obtain ⟨v, hv0, t, ht⟩ := hsurj w hw0
    refine ⟨v.filter fun p => levelDegree M p = k, filter_mem_supported _ _,
      (H.lowersByOne _).filter_cycle hv0 k, t.filter fun p => levelDegree M' p = k + 1, ?_⟩
    rw [hfil, (H'.lowersByOne _).map_filter, add_sub_cancel_right]
    refine (congrArg (Finsupp.filter _) ht).trans ?_
    rw [Finsupp.filter_sub, filter_eq_self hw]
  refine ⟨?_, by rw [← hc, h.differential_eq_zero, map_zero], fun hr => h.notMem_range
    (hinj θ h.differential_eq_zero hr), fun w hw hw0 => ?_, fun k hk w hw hw0 => ?_⟩
  · rw [← filter_eq_self h.mem_degreeChains, hfil]
    exact filter_mem_supported _ _
  · obtain ⟨v, hv, hv0, hvw⟩ := lift hw hw0
    obtain ⟨r, t, ht⟩ := h.exists_sub_mem_range v hv hv0
    refine ⟨r, ?_⟩
    have : w - r • levelMap F L θ = levelMap F L (v - r • θ) - (levelMap F L v - w) := by
      rw [map_sub, map_smul]
      abel
    rw [this, ← ht, hc]
    exact sub_mem ⟨_, rfl⟩ hvw
  · obtain ⟨v, hv, hv0, hvw⟩ := lift hw hw0
    obtain ⟨t, rfl⟩ := h.mem_range_of_lt k hk v hv hv0
    rw [← sub_sub_cancel (levelMap F L (levelDifferential c L t)) w, hc]
    exact sub_mem ⟨_, rfl⟩ (by rwa [← hc])

/-- **Homotopy equivalences that keep the degree** keep the highest class. -/
theorem IsTopCycle.map_of_hasHomotopyInverse (hneg : ∀ x y n, n < 0 → F x y n = 0)
    (hF : HasHomotopyInverse (lowerLevel R G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (lowerLevel R G' Flavour.minus.levels)
      (levelDifferential c' Flavour.minus.levels) (levelMap F Flavour.minus.levels))
    {θ : G × ↥(Iic (0 : ℤ)) →₀ R} (h : IsTopCycle c M (Iic 0) e θ) :
    IsTopCycle c' M' (Iic 0) e (levelMap F (Iic 0) θ) := by
  have hfin : ∀ x y, {n | F x y n ≠ 0}.Finite := fun x y =>
    Set.Subsingleton.finite fun n hn n' hn' => by
      have := hdeg x y n hn
      have := hdeg x y n' hn'
      omega
  have sF := shiftDown_levelMap hfin hneg
  have sc : ∀ v, shiftDown R G (levelDifferential c (Iic 0) v) =
      levelDifferential c _ (shiftDown R G v) := shiftDown_levelMap H.finite H.eq_zero_of_neg
  have sc' : ∀ v, shiftDown R G' (levelDifferential c' (Iic 0) v) =
      levelDifferential c' _ (shiftDown R G' v) := shiftDown_levelMap H'.finite H'.eq_zero_of_neg
  obtain ⟨ψ, ⟨-, hF'⟩, ⟨-, hψ⟩, ⟨-, -, k, -, hk⟩, -, -, k', -, hk'⟩ := hF
  replace hF' := fun v => LinearMap.congr_fun hF' v
  replace hψ := fun v => LinearMap.congr_fun hψ v
  replace hk := fun v => LinearMap.congr_fun hk v
  replace hk' := fun v => LinearMap.congr_fun hk' v
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply]
    at hF' hψ hk hk'
  refine IsTopCycle.map_of_homology H H' hdeg (isSummable_of_finite hfin _)
    (LinearMap.ext fun v => (shiftDown R G').injective ?_) (fun v hv ⟨w, hw⟩ => ?_)
    (fun w hw => ?_) h
  · simp only [LinearMap.comp_apply, sF, sc, sc', hF']
  · have h₁ := hk (shiftDown R G v)
    rw [← sc, hv, map_zero, map_zero, add_zero, ← sF, ← hw, sc', hψ] at h₁
    refine ⟨(shiftDown R G).symm (ψ (shiftDown R G' w) - k (shiftDown R G v)),
      (shiftDown R G).injective ?_⟩
    rw [sc, LinearEquiv.apply_symm_apply, map_sub, ← h₁, sub_sub_cancel]
  · have h₀ : levelDifferential c' _ (shiftDown R G' w) = 0 := by rw [← sc', hw, map_zero]
    have h₁ := hk' (shiftDown R G' w)
    rw [h₀, map_zero, add_zero] at h₁
    refine ⟨(shiftDown R G).symm (ψ (shiftDown R G' w)), (shiftDown R G).injective ?_,
      (shiftDown R G').symm (k' (shiftDown R G' w)), (shiftDown R G').injective ?_⟩
    · rw [sc, LinearEquiv.apply_symm_apply, ← hψ, h₀, map_zero, map_zero]
    · rw [sc', LinearEquiv.apply_symm_apply, map_sub, sF, LinearEquiv.apply_symm_apply, h₁]

end FurtherProofs.FloerNaturality

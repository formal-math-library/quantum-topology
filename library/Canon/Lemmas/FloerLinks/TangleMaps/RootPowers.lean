/-
How the powers of root values behave under composition, homotopy and inverses.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Basic

/-!
# Powers of root values

A balanced map is root normal, and so is its composite with a root normal one on either side, the
powers adding.  Balanced maps compose, pass to homotopic maps and to homotopy inverses.

## Main results

* `FloerLinks.TangleMaps.IsRootBalanced.isRootNormal`, `IsRootBalanced.compose`,
  `IsRootBalanced.inverse`, `IsRootBalanced.compose_isRootNormal`,
  `IsRootNormal.compose_isRootBalanced`, `IsRootBalanced.of_isHomotopic`.
* `FloerLinks.TangleMaps.rootFactor_ne_zero`: the root value does not vanish.
-/

noncomputable section

open GlFoam FoamCat

namespace FloerLinks.TangleMaps

open Monochrome RootValue

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D'' : DrawnDiagram} {d d' p q : ℤ}

/-- The factor does not vanish. -/
theorem rootFactor_ne_zero (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (p : ℤ) (a : Fin N) :
    rootFactor p D D' a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (sphereRoot_ne_zero a))
    (rootGauge_ne_zero (isFillable_monochrome hD' a)))
    (inv_ne_zero (rootGauge_ne_zero (isFillable_monochrome hD a)))

/-- Factors multiply and the powers add. -/
theorem rootFactor_mul (hD' : D'.IsUncoloured) (p q : ℤ) (a : Fin N) :
    rootFactor q D' D'' a * rootFactor p D D' a = rootFactor (p + q) D D'' a := by
  have := rootGauge_ne_zero (isFillable_monochrome hD' a)
  rw [rootFactor, rootFactor, rootFactor, zpow_add₀ (sphereRoot_ne_zero a)]
  field_simp

/-- The factor of the power zero between a diagram and itself. -/
theorem rootFactor_self (hD : D.IsUncoloured) (a : Fin N) : rootFactor 0 D D a = 1 := by
  rw [rootFactor, zpow_zero, one_mul,
    mul_inv_cancel₀ (rootGauge_ne_zero (isFillable_monochrome hD a))]

/-- A map that carries the functional is root normal. -/
theorem isRootNormal_of_carriesFunctional {f : GradedChainMap N D D' d}
    (h : ∀ a, CarriesFunctional (monochromeFunctional D a) (monochromeFunctional D' a)
      (f.toFun 0) (rootFactor p D D' a)) : IsRootNormal p f := fun hD a => by
  rw [monochromeValue, (h a).value (extendedDifferential_monochromeCycle hD a),
    monochromeFunctional_monochromeCycle, mul_one]

/-- A map that carries the cycle is root normal. -/
theorem isRootNormal_of_carriesVector (hD' : D'.IsUncoloured) {f : GradedChainMap N D D' d}
    (h : ∀ (hD : D.IsUncoloured) a, CarriesVector (monochromeCycle hD a) (monochromeCycle hD' a)
      (f.toFun 0) (rootFactor p D D' a)) : IsRootNormal p f := fun hD a => by
  rw [monochromeValue, (h hD a).value (monochromeFunctional_differential hD' a),
    monochromeFunctional_monochromeCycle, mul_one]

/-- A balanced map is root normal. -/
theorem IsRootBalanced.isRootNormal (hD' : D'.IsUncoloured) {f : GradedChainMap N D D' d}
    (h : IsRootBalanced p f) : IsRootNormal p f :=
  isRootNormal_of_carriesVector hD' fun hD a => (h hD hD' a).2

/-- Balanced maps compose. -/
theorem IsRootBalanced.compose (hD' : D'.IsUncoloured) {f : GradedChainMap N D D' d}
    {g : GradedChainMap N D' D'' d'} (hf : IsRootBalanced p f) (hg : IsRootBalanced q g) :
    IsRootBalanced (p + q) (FoamKom.compose f g) := fun hD hD'' a => by
  obtain ⟨f₁, f₂⟩ := hf hD hD' a
  obtain ⟨g₁, g₂⟩ := hg hD' hD'' a
  rw [← rootFactor_mul hD' p q a]
  exact ⟨f₁.comp g₁, f₂.comp g₂⟩

/-- A root normal map after a balanced one is root normal. -/
theorem IsRootBalanced.compose_isRootNormal (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured)
    {f : GradedChainMap N D D' d} {g : GradedChainMap N D' D'' d'} (hf : IsRootBalanced p f)
    (hg : IsRootNormal q g) : IsRootNormal (p + q) (FoamKom.compose f g) := fun hD a => by
  have hg' := hg hD' a
  rw [monochromeValue] at hg'
  show monochromeFunctional D'' a
      (extendedMap _ ((g.toFun 0).comp (f.toFun 0)) (monochromeCycle hD a)) = _
  rw [extendedMap_comp, eq_of_sub_mem (monochromeFunctional_differential hD'' a) (u := _)
    (v := extendedMap (RatFunInt N) (g.toFun 0)
      (rootFactor p D D' a • monochromeCycle hD' a)) (by
        rw [← map_sub]
        exact extendedMap_boundary g (hf hD hD' a).2), map_smul, map_smul, hg', smul_eq_mul,
    mul_comm, rootFactor_mul hD']

/-- A balanced map after a root normal one is root normal. -/
theorem IsRootNormal.compose_isRootBalanced (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured)
    {f : GradedChainMap N D D' d} {g : GradedChainMap N D' D'' d'} (hf : IsRootNormal p f)
    (hg : IsRootBalanced q g) : IsRootNormal (p + q) (FoamKom.compose f g) := fun hD a => by
  have hf' := hf hD a
  rw [monochromeValue] at hf'
  show monochromeFunctional D'' a
      (extendedMap _ ((g.toFun 0).comp (f.toFun 0)) (monochromeCycle hD a)) = _
  rw [extendedMap_comp, (hg hD' hD'' a).1 _
    (extendedMap_cycle f (extendedDifferential_monochromeCycle hD a)), hf', rootFactor_mul hD']

/-- Homotopic maps in degree zero are balanced alike. -/
theorem IsRootBalanced.of_homotopicInZero {f g : GradedChainMap N D D' d}
    (h : HomotopicInZero (f.toFun 0) (g.toFun 0)) (hg : IsRootBalanced p g) :
    IsRootBalanced p f := fun hD hD' a =>
  ⟨(hg hD hD' a).1.of_homotopicInZero (monochromeFunctional_differential hD' a) h,
    (hg hD hD' a).2.of_homotopicInZero (extendedDifferential_monochromeCycle hD a) h⟩

/-- Homotopic maps have one chain homotopy in degree zero. -/
theorem homotopicInZero_of_isHomotopic {f g : GradedChainMap N D D' d}
    (h : FoamKom.IsHomotopic g f) : HomotopicInZero (f.toFun 0) (g.toFun 0) := by
  obtain ⟨-, H, -, -, e⟩ := h
  exact ⟨H 0 (-1), H 1 0, by simpa using e 0⟩

/-- A map homotopic to a balanced one is balanced. -/
theorem IsRootBalanced.of_isHomotopic {f g : GradedChainMap N D D' d}
    (h : FoamKom.IsHomotopic f g) (hg : IsRootBalanced p g) : IsRootBalanced p f :=
  hg.of_homotopicInZero (homotopicInZero_of_isHomotopic h.symm)

/-- A homotopy inverse of a balanced map is balanced with the opposite power. -/
theorem IsRootBalanced.inverse {f : GradedChainMap N D D' 0} {g : GradedChainMap N D' D 0}
    (h : f.IsHomotopyInverse g) (hf : IsRootBalanced p f) : IsRootBalanced (-p) g :=
  fun hD' hD a => by
    have hw : rootFactor (-p) D' D a * rootFactor p D D' a = 1 := by
      rw [rootFactor_mul hD', add_neg_cancel, rootFactor_self hD]
    exact ⟨(hf hD hD' a).1.inverse (monochromeFunctional_differential hD' a) h hw,
      (hf hD hD' a).2.inverse (extendedDifferential_monochromeCycle hD a) h hw⟩

end FloerLinks.TangleMaps

end

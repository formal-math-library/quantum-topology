/-
Classes of degree three with coefficients in the units of a field, trivial action, any universe.
-/
import Canon.GroupCohomology.Cocycle3
import Canon.Lemmas.CategoricalGroup.ObstructionClass
import Canon.Lemmas.GroupCohomology.NormalisedThreeCocycle
import Canon.TensorCat.Picard.LiftRealisation

/-!
# Three-cocycles of the trivial module `k^×`

* `TensorCat.trivialUnitsModule.cocycleValue z`: the values of a cocycle of degree three with
  coefficients in `TensorCat.trivialUnitsModule k G`, a multiplicative 3-cocycle.
* `TensorCat.trivialUnitsModule.exists_cocycleValue_eq`: every multiplicative 3-cocycle is one;
  `π_eq_iff`: classes agree when the values differ by a coboundary; `exists_unital_π_eq`: every
  class has values that are `1` at units.
-/

noncomputable section

namespace TensorCat.trivialUnitsModule

open CategoryTheory groupCohomology

universe w t

variable {k : Type w} [Field k] {G : Type (max w t)} [Group G]

/-- The values of a cocycle of degree three. -/
abbrev cocycleValue (z : cocycles (trivialUnitsModule.{w, t} k G) 3) (g h l : G) : kˣ :=
  Additive.toMul (iCocycles (trivialUnitsModule.{w, t} k G) 3 z ![g, h, l]).down

/-- A function of three elements as a cochain. -/
def cochain₃ (ω : G → G → G → kˣ) : (Fin 3 → G) → trivialUnitsModule.{w, t} k G :=
  fun v => ULift.up (Additive.ofMul (ω (v 0) (v 1) (v 2)))

/-- A function of two elements as a cochain. -/
def cochain₂ (ψ : G → G → kˣ) : (Fin 2 → G) → trivialUnitsModule.{w, t} k G :=
  fun v => ULift.up (Additive.ofMul (ψ (v 0) (v 1)))

theorem d_cochain₂ (ψ : G → G → kˣ) (v : Fin 3 → G) :
    inhomogeneousCochains.d (trivialUnitsModule.{w, t} k G) 2 (cochain₂ ψ) v =
      ULift.up (Additive.ofMul (ψ (v 1) (v 2) / ψ (v 0 * v 1) (v 2) * ψ (v 0) (v 1 * v 2) /
        ψ (v 0) (v 1))) := by
  erw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_three]
  simp only [cochain₂, Fin.contractNth, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Fin.succ, Fin.castSucc]
  simp only [Fin.castAdd, Fin.castLE_zero] at *
  refine ULift.ext _ _ ?_
  change Additive.ofMul (ψ (v 1) (v 2)) +
      (-Additive.ofMul (ψ (v 0 * v 1) (v 2)) + Additive.ofMul (ψ (v 0) (v 1 * v 2)) +
        -Additive.ofMul (ψ (v 0) (v 1))) =
      (Additive.ofMul _ - _ + _ - _ : Additive kˣ)
  abel

theorem d_cochain₃ (ω : G → G → G → kˣ) (v : Fin 4 → G) :
    inhomogeneousCochains.d (trivialUnitsModule.{w, t} k G) 3 (cochain₃ ω) v =
      ULift.up (Additive.ofMul (ω (v 1) (v 2) (v 3) / ω (v 0 * v 1) (v 2) (v 3) *
        ω (v 0) (v 1 * v 2) (v 3) / ω (v 0) (v 1) (v 2 * v 3) * ω (v 0) (v 1) (v 2))) := by
  erw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_four]
  simp only [cochain₃, Fin.contractNth, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Fin.succ, Fin.castSucc]
  simp only [Fin.castAdd, Fin.castLE_zero] at *
  refine ULift.ext _ _ ?_
  change Additive.ofMul (ω (v 1) (v 2) (v 3)) +
      (-Additive.ofMul (ω (v 0 * v 1) (v 2) (v 3)) + Additive.ofMul (ω (v 0) (v 1 * v 2) (v 3)) +
        -Additive.ofMul (ω (v 0) (v 1) (v 2 * v 3)) + Additive.ofMul (ω (v 0) (v 1) (v 2))) =
      (Additive.ofMul _ - _ + _ - _ + _ : Additive kˣ)
  abel

theorem iCocycles_eq_cochain₃ (z : cocycles (trivialUnitsModule.{w, t} k G) 3) :
    iCocycles (trivialUnitsModule.{w, t} k G) 3 z = cochain₃ (cocycleValue z) :=
  funext fun v => congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- The values of a cocycle have zero coboundary. -/
theorem d_cochain₃_cocycleValue (z : cocycles (trivialUnitsModule.{w, t} k G) 3) :
    inhomogeneousCochains.d (trivialUnitsModule.{w, t} k G) 3 (cochain₃ (cocycleValue z)) = 0 := by
  rw [← iCocycles_eq_cochain₃]
  have h := ConcreteCategory.congr_hom
    ((inhomogeneousCochains (trivialUnitsModule.{w, t} k G)).iCycles_d 3 4) z
  rw [inhomogeneousCochains.d_def] at h
  exact h

/-- The values of a cocycle form a multiplicative 3-cocycle. -/
theorem isMulCocycle₃B_cocycleValue (z : cocycles (trivialUnitsModule.{w, t} k G) 3) :
    IsMulCocycle₃B (cocycleValue z) := fun a b c d => by
  have h := congrArg ULift.down ((d_cochain₃ (cocycleValue z) ![a, b, c, d]).symm.trans
    (congrFun (d_cochain₃_cocycleValue z) ![a, b, c, d]))
  change Additive.ofMul (cocycleValue z b c d / cocycleValue z (a * b) c d *
    cocycleValue z a (b * c) d / cocycleValue z a b (c * d) * cocycleValue z a b c) =
      (0 : Additive kˣ) at h
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul, ofMul_div] at h ⊢
  linear_combination (norm := abel) -h

/-- A multiplicative 3-cocycle as a cocycle. -/
theorem exists_cocycleValue_eq {ω : G → G → G → kˣ} (hω : IsMulCocycle₃B ω) :
    ∃ z : cocycles (trivialUnitsModule.{w, t} k G) 3, cocycleValue z = ω := by
  have hd : inhomogeneousCochains.d (trivialUnitsModule.{w, t} k G) 3 (cochain₃ ω) = 0 := by
    funext v
    rw [d_cochain₃]
    refine ULift.ext _ _ ?_
    have e := congrArg Additive.ofMul (hω (v 0) (v 1) (v 2) (v 3))
    simp only [ofMul_mul, ofMul_div] at e ⊢
    change _ = (0 : Additive kˣ)
    linear_combination (norm := abel) -e
  refine ⟨cocyclesMk (cochain₃ ω) hd, funext fun g => funext fun h => funext fun l => ?_⟩
  rw [cocycleValue, iCocycles_mk]
  rfl

/-- The values of a sum of cocycles multiply. -/
theorem cocycleValue_add (z z' : cocycles (trivialUnitsModule.{w, t} k G) 3) :
    cocycleValue (z + z') = fun g h l => cocycleValue z g h l * cocycleValue z' g h l :=
  funext fun g => funext fun h => funext fun l => by
    rw [cocycleValue, map_add]
    rfl

/-- The values of the zero cocycle are `1`. -/
theorem cocycleValue_zero :
    cocycleValue (0 : cocycles (trivialUnitsModule.{w, t} k G) 3) = fun _ _ _ => (1 : kˣ) :=
  funext fun g => funext fun h => funext fun l => by
    rw [cocycleValue, map_zero]
    rfl

/-- A cocycle vanishes at a triple exactly when its value there is `1`. -/
theorem iCocycles_eq_zero_iff (z : cocycles (trivialUnitsModule.{w, t} k G) 3) (g h l : G) :
    iCocycles (trivialUnitsModule.{w, t} k G) 3 z ![g, h, l] = 0 ↔ cocycleValue z g h l = 1 :=
  ⟨fun e => congrArg (fun x => Additive.toMul x.down) e,
    fun e => ULift.ext _ _ (Additive.toMul.injective e)⟩

/-- Classes agree exactly when the values differ by a coboundary. -/
theorem π_eq_iff (z z' : cocycles (trivialUnitsModule.{w, t} k G) 3) :
    π (trivialUnitsModule.{w, t} k G) 3 z = π (trivialUnitsModule.{w, t} k G) 3 z' ↔
      ∃ ψ : G → G → kˣ, ∀ g h l, cocycleValue z' g h l =
        cocycleValue z g h l * (ψ g h * ψ (g * h) l * (ψ h l * ψ g (h * l))⁻¹) := by
  have hz : ∀ z : cocycles (trivialUnitsModule.{w, t} k G) 3,
      ∃ h, cocyclesMk (cochain₃ (cocycleValue z)) h = z := fun z => by
    refine ⟨d_cochain₃_cocycleValue z, (ModuleCat.mono_iff_injective
      (iCocycles (trivialUnitsModule.{w, t} k G) 3)).1 inferInstance ?_⟩
    rw [iCocycles_mk, iCocycles_eq_cochain₃]
  obtain ⟨h, e⟩ := hz z
  obtain ⟨h', e'⟩ := hz z'
  conv_lhs => rw [← e, ← e']
  rw [IsCategoricalGroup.π_cocyclesMk_eq]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun g h => Additive.toMul (b ![g, h]).down, fun g h l => ?_⟩
    have hb' : cochain₂ (fun g h => Additive.toMul (b ![g, h]).down) = b := funext fun v =>
      congrArg b (funext fun i => by fin_cases i <;> rfl)
    rw [← hb'] at hb
    have e := congrArg ULift.down ((d_cochain₂ _ ![g, h, l]).symm.trans (congrFun hb ![g, h, l]))
    let φ : G → G → kˣ := fun g h => Additive.toMul (b ![g, h]).down
    change Additive.ofMul (φ h l / φ (g * h) l * φ g (h * l) / φ g h) =
      Additive.ofMul (cocycleValue z g h l) - Additive.ofMul (cocycleValue z' g h l) at e
    change cocycleValue z' g h l =
      cocycleValue z g h l * (φ g h * φ (g * h) l * (φ h l * φ g (h * l))⁻¹)
    refine Additive.ofMul.injective ?_
    simp only [ofMul_mul, ofMul_inv, ofMul_div] at e ⊢
    linear_combination (norm := abel) e
  · rintro ⟨ψ, hψ⟩
    refine ⟨cochain₂ ψ, funext fun v => ?_⟩
    rw [d_cochain₂]
    refine ULift.ext _ _ ?_
    change Additive.ofMul _ = Additive.ofMul (cocycleValue z (v 0) (v 1) (v 2)) -
      Additive.ofMul (cocycleValue z' (v 0) (v 1) (v 2))
    rw [hψ]
    simp only [ofMul_mul, ofMul_inv, ofMul_div]
    abel

/-- Every class has a cocycle whose values are `1` at units. -/
theorem exists_unital_π_eq (x : groupCohomology (trivialUnitsModule.{w, t} k G) 3) :
    ∃ z, π (trivialUnitsModule.{w, t} k G) 3 z = x ∧ ∀ g h, cocycleValue z 1 g h = 1 ∧
      cocycleValue z g 1 h = 1 ∧ cocycleValue z g h 1 = 1 := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (π (trivialUnitsModule.{w, t} k G) 3)).1
    (inferInstanceAs
      (Epi ((inhomogeneousCochains (trivialUnitsModule.{w, t} k G)).homologyπ 3))) x
  obtain ⟨ψ, ω', hω', e, hl, hm, hr⟩ :=
    (isMulCocycle₃B_cocycleValue z).exists_mul_coboundary_unital
  obtain ⟨z', rfl⟩ := exists_cocycleValue_eq hω'
  exact ⟨z', ((π_eq_iff z z').2 ⟨ψ, e⟩).symm, fun g h => ⟨hl g h, hm g h, hr g h⟩⟩

end TensorCat.trivialUnitsModule

end

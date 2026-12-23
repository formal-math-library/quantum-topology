/-
Normalised representatives of classes of degree three with values in the units of a field.
-/
import Canon.GroupCohomology.Cocycle3
import Canon.Lemmas.TensorCat.GradedExtension.PentagonClass

/-!
# Normalised 3-cocycles

* `groupCohomology.IsMulCocycle₃B.exists_mul_coboundary_unital`: a 3-cocycle is changed by a
  coboundary into one that is `1` as soon as one argument is `1`; two such cocycles that differ by
  a coboundary differ by the coboundary of a cochain with the same property
  (`groupCohomology.exists_unital_of_eq_mul_coboundary`).
* `TensorCat.mkCocycle₃`: a 3-cocycle with values in `k^×` as a cocycle of the standard complex;
  every cocycle is one (`TensorCat.exists_mkCocycle₃_eq`), every class has a normalised
  representative (`TensorCat.exists_unital_π_eq`), classes agree when the cocycles differ by a
  coboundary (`TensorCat.π_mkCocycle₃_eq_iff`) and add as the cocycles multiply.
-/

noncomputable section

universe w

namespace groupCohomology

variable {G M : Type*} [Group G] [CommGroup M] {ω ω' : G → G → G → M}

/-- A 3-cocycle times a coboundary is a 3-cocycle. -/
theorem IsMulCocycle₃B.mul_coboundary (hω : IsMulCocycle₃B ω) (ψ : G → G → M) :
    IsMulCocycle₃B fun g h l => ω g h l * (ψ g h * ψ (g * h) l * (ψ h l * ψ g (h * l))⁻¹) := by
  refine hω.mul (ω' := fun g h l => ψ g h * ψ (g * h) l * (ψ h l * ψ g (h * l))⁻¹)
    fun a b c d => ?_
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul, ofMul_inv, mul_assoc]
  abel

/-- The cocycle equation fixes a cocycle at a unit in the first place. -/
theorem IsMulCocycle₃B.map_one_left_eq (hω : IsMulCocycle₃B ω) (g h : G) :
    ω 1 g h * ω 1 1 g = ω 1 1 (g * h) := by
  have e := hω 1 1 g h
  simp only [one_mul] at e
  refine (mul_left_cancel (a := ω 1 g h) ?_).symm
  rw [e]
  ac_rfl

/-- The cocycle equation fixes a cocycle at a unit in the last place. -/
theorem IsMulCocycle₃B.map_one_right_eq (hω : IsMulCocycle₃B ω) (g h : G) :
    ω g h 1 * ω h 1 1 = ω (g * h) 1 1 := by
  have e := hω g h 1 1
  simp only [mul_one] at e
  refine (mul_right_cancel (b := ω g h 1) ?_).symm
  rw [e]
  ac_rfl

/-- A 3-cocycle that is `1` at a unit in the middle is `1` at a unit in any place. -/
theorem IsMulCocycle₃B.unital_of_map_one_mid (hω : IsMulCocycle₃B ω) (h : ∀ g l, ω g 1 l = 1) :
    (∀ g l, ω 1 g l = 1) ∧ (∀ g l, ω g 1 l = 1) ∧ ∀ g l, ω g l 1 = 1 :=
  ⟨fun g l => by simpa [h] using hω.map_one_left_eq g l, h,
    fun g l => by simpa [h] using hω.map_one_right_eq g l⟩

/-- A 3-cocycle times a suitable coboundary is `1` as soon as one argument is `1`. -/
theorem IsMulCocycle₃B.exists_mul_coboundary_unital (hω : IsMulCocycle₃B ω) :
    ∃ (ψ : G → G → M) (ω' : G → G → G → M), IsMulCocycle₃B ω' ∧
      (∀ g h l, ω' g h l = ω g h l * (ψ g h * ψ (g * h) l * (ψ h l * ψ g (h * l))⁻¹)) ∧
      (∀ g h, ω' 1 g h = 1) ∧ (∀ g h, ω' g 1 h = 1) ∧ ∀ g h, ω' g h 1 = 1 := by
  classical
  let ψ : G → G → M := fun g h =>
    if g = 1 then ω 1 1 h else if h = 1 then (ω g 1 1)⁻¹ else 1
  have hl : ∀ h, ψ 1 h = ω 1 1 h := fun h => if_pos rfl
  have hr : ∀ g, ψ g 1 = (ω g 1 1)⁻¹ := fun g => by
    by_cases hg : g = 1
    · subst hg
      simp [ψ, hω.map_one_one_one]
    · simp [ψ, hg]
  have hc := hω.mul_coboundary ψ
  refine ⟨ψ, _, hc, fun _ _ _ => rfl, hc.unital_of_map_one_mid fun g l => ?_⟩
  rw [mul_one, one_mul, hr, hl, hω.map_one_mid]
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

/-- Two 3-cocycles that are `1` at units and differ by a coboundary differ by the coboundary of a
cochain that is `1` at units. -/
theorem exists_unital_of_eq_mul_coboundary (h : ∀ g l, ω g 1 l = 1) (h' : ∀ g l, ω' g 1 l = 1)
    {ψ : G → G → M}
    (e : ∀ g h l, ω' g h l = ω g h l * (ψ g h * ψ (g * h) l * (ψ h l * ψ g (h * l))⁻¹)) :
    ∃ φ : G → G → M, (∀ g, φ 1 g = 1) ∧ (∀ g, φ g 1 = 1) ∧
      ∀ g h l, ω' g h l = ω g h l * (φ g h * φ (g * h) l * (φ h l * φ g (h * l))⁻¹) := by
  have key : ∀ g l, ψ g 1 = ψ 1 l := fun g l => by
    have := e g 1 l
    rw [h, h', mul_one, one_mul, one_mul] at this
    refine (mul_inv_eq_one.1 ?_)
    refine Additive.ofMul.injective ?_
    have := congrArg Additive.ofMul this
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at this ⊢
    linear_combination (norm := abel) -this
  refine ⟨fun g l => ψ g l * (ψ 1 1)⁻¹, fun g => ?_, fun g => ?_, fun g h l => ?_⟩
  · simp [← key 1 g]
  · simp [key g 1]
  · rw [e]
    refine Additive.ofMul.injective ?_
    simp only [ofMul_mul, ofMul_inv]
    abel

end groupCohomology

namespace TensorCat

open CategoryTheory groupCohomology

variable {k : Type w} [Field k] {G : Type w} [Group G] {ω ω' : G → G → G → kˣ}

/-- A function of two elements of `G` as a cochain with values in `k^×`. -/
def unitsCochain₂ (ψ : G → G → kˣ) : (Fin 2 → G) → unitsModule k G :=
  fun v => Additive.ofMul (ψ (v 0) (v 1))

theorem d_unitsCochain₂ (ψ : G → G → kˣ) (v : Fin 3 → G) :
    inhomogeneousCochains.d (unitsModule k G) 2 (unitsCochain₂ ψ) v =
      Additive.ofMul (ψ (v 1) (v 2) / ψ (v 0 * v 1) (v 2) * ψ (v 0) (v 1 * v 2) /
        ψ (v 0) (v 1)) := by
  erw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_three]
  simp only [unitsCochain₂, Fin.contractNth, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Fin.succ, Fin.castSucc]
  simp only [Fin.castAdd, Fin.castLE_zero] at *
  change Additive.ofMul (ψ (v 1) (v 2)) +
      ((-1 : ℤ) • Additive.ofMul (ψ (v 0 * v 1) (v 2)) +
        (1 : ℤ) • Additive.ofMul (ψ (v 0) (v 1 * v 2)) +
        (-1 : ℤ) • Additive.ofMul (ψ (v 0) (v 1))) =
      (Additive.ofMul _ - _ + _ - _ : Additive kˣ)
  rw [neg_one_zsmul, neg_one_zsmul, one_zsmul]
  abel

/-- A 3-cocycle with values in `k^×` as a cocycle of the standard complex. -/
def mkCocycle₃ (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω) : cocycles (unitsModule k G) 3 :=
  cocyclesMk (unitsCochain₃ ω) (funext fun v => by
    rw [d_unitsCochain₃]
    have e := congrArg Additive.ofMul (hω (v 0) (v 1) (v 2) (v 3))
    simp only [ofMul_mul, ofMul_div] at e ⊢
    change _ = (0 : Additive kˣ)
    linear_combination (norm := abel) -e)

@[simp]
theorem iCocycles_mkCocycle₃ (hω : IsMulCocycle₃B ω) (v : Fin 3 → G) :
    iCocycles (unitsModule k G) 3 (mkCocycle₃ ω hω) v =
      Additive.ofMul (ω (v 0) (v 1) (v 2)) := by
  rw [mkCocycle₃, iCocycles_mk]
  rfl

/-- Every cocycle of degree three with values in `k^×` comes from a 3-cocycle. -/
theorem exists_mkCocycle₃_eq (z : cocycles (unitsModule k G) 3) :
    ∃ (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω),
      (∀ g h l, ω g h l = Additive.toMul (iCocycles (unitsModule k G) 3 z ![g, h, l])) ∧
        mkCocycle₃ ω hω = z := by
  let ω : G → G → G → kˣ := fun g h l =>
    Additive.toMul (iCocycles (unitsModule k G) 3 z ![g, h, l])
  have hf : iCocycles (unitsModule k G) 3 z = unitsCochain₃ ω := funext fun v => by
    change iCocycles (unitsModule k G) 3 z v = iCocycles (unitsModule k G) 3 z ![v 0, v 1, v 2]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  have hd : inhomogeneousCochains.d (unitsModule k G) 3 (unitsCochain₃ ω) = 0 := by
    rw [← hf]
    have h := ConcreteCategory.congr_hom ((inhomogeneousCochains (unitsModule k G)).iCycles_d 3 4) z
    rw [inhomogeneousCochains.d_def] at h
    exact h
  have hω : IsMulCocycle₃B ω := fun a b c d => by
    have h := congrArg Additive.toMul
      ((d_unitsCochain₃ ω ![a, b, c, d]).symm.trans (congrFun hd ![a, b, c, d]))
    change ω b c d / ω (a * b) c d * ω a (b * c) d / ω a b (c * d) * ω a b c = 1 at h
    have h' := congrArg Additive.ofMul h
    refine Additive.ofMul.injective ?_
    simp only [ofMul_mul, ofMul_div, ofMul_one] at h' ⊢
    linear_combination (norm := abel) -h' 
  refine ⟨ω, hω, fun _ _ _ => rfl, ?_⟩
  apply (ModuleCat.mono_iff_injective (iCocycles (unitsModule k G) 3)).1 inferInstance
  rw [mkCocycle₃, iCocycles_mk]
  exact hf.symm

/-- Two 3-cocycles have the same class when they differ by a coboundary. -/
theorem π_mkCocycle₃_eq_iff (hω : IsMulCocycle₃B ω) (hω' : IsMulCocycle₃B ω') :
    π (unitsModule k G) 3 (mkCocycle₃ ω hω) = π (unitsModule k G) 3 (mkCocycle₃ ω' hω') ↔
      ∃ ψ : G → G → kˣ,
        ∀ g h l, ω' g h l = ω g h l * (ψ g h * ψ (g * h) l * (ψ h l * ψ g (h * l))⁻¹) := by
  rw [mkCocycle₃, mkCocycle₃, IsCategoricalGroup.π_cocyclesMk_eq]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun g h => Additive.toMul (α := kˣ) (b ![g, h]), fun g h l => ?_⟩
    have hb' : unitsCochain₂ (fun g h => Additive.toMul (α := kˣ) (b ![g, h])) = b := funext fun v =>
      congrArg b (funext fun i => by fin_cases i <;> rfl)
    rw [← hb'] at hb
    have e := congrArg Additive.toMul
      ((d_unitsCochain₂ _ ![g, h, l]).symm.trans (congrFun hb ![g, h, l]))
    change Additive.toMul (α := kˣ) (b ![h, l]) / Additive.toMul (α := kˣ) (b ![g * h, l]) *
      Additive.toMul (α := kˣ) (b ![g, h * l]) / Additive.toMul (α := kˣ) (b ![g, h]) =
        ω g h l / ω' g h l at e
    have e' := congrArg Additive.ofMul e
    refine Additive.ofMul.injective ?_
    simp only [ofMul_mul, ofMul_inv, ofMul_div] at e' ⊢
    linear_combination (norm := abel) e'
  · rintro ⟨ψ, hψ⟩
    refine ⟨unitsCochain₂ ψ, funext fun v => ?_⟩
    rw [d_unitsCochain₂]
    change Additive.ofMul _ = Additive.ofMul (ω (v 0) (v 1) (v 2) / ω' (v 0) (v 1) (v 2))
    rw [hψ]
    simp only [ofMul_mul, ofMul_inv, ofMul_div]
    abel

/-- Every class of degree three has a representative that is `1` as soon as one argument is
`1`. -/
theorem exists_unital_π_eq (x : groupCohomology (unitsModule k G) 3) :
    ∃ (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω), π (unitsModule k G) 3 (mkCocycle₃ ω hω) = x ∧
      (∀ g h, ω 1 g h = 1) ∧ (∀ g h, ω g 1 h = 1) ∧ ∀ g h, ω g h 1 = 1 := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (π (unitsModule k G) 3)).1
    (inferInstanceAs (Epi ((inhomogeneousCochains (unitsModule k G)).homologyπ 3))) x
  obtain ⟨ω, hω, -, rfl⟩ := exists_mkCocycle₃_eq z
  obtain ⟨ψ, ω', hω', e, hl, hm, hr⟩ := hω.exists_mul_coboundary_unital
  exact ⟨ω', hω', ((π_mkCocycle₃_eq_iff hω hω').2 ⟨ψ, e⟩).symm, hl, hm, hr⟩

/-- The class of a product of 3-cocycles is the sum of the classes. -/
theorem π_mkCocycle₃_mul (hω : IsMulCocycle₃B ω) (hω' : IsMulCocycle₃B ω') :
    π (unitsModule k G) 3 (mkCocycle₃ (ω * ω') (hω.mul hω')) =
      π (unitsModule k G) 3 (mkCocycle₃ ω hω) + π (unitsModule k G) 3 (mkCocycle₃ ω' hω') := by
  rw [← map_add]
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles (unitsModule k G) 3)).1 inferInstance
  rw [map_add]
  funext v
  rw [Pi.add_apply, iCocycles_mkCocycle₃, iCocycles_mkCocycle₃, iCocycles_mkCocycle₃]
  rfl

end TensorCat

end

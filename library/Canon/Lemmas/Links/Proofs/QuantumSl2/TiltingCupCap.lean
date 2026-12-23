/-
Two normalisations of the cup and the cap of the fundamental tilting module of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumSl2.TiltingFundamental
import Canon.Published.QuantumGroup.TiltingCupCap

/-!
# The cup and the cap of the fundamental tilting module in two normalisations

The fundamental tilting module `V` of quantum `sl₂` is its own dual. The unit of the duality sends
`1` to an invariant vector of `V ⊗ V`, which is determined up to a unit of the field; with that
vector the invariant functional on `V ⊗ V` is determined too.

* `QuantumSl2.TiltingCat.cup` sends `1` to `q v₀ ⊗ v₁ - v₁ ⊗ v₀`, and
  `Published.QuantumGroup.fundamentalTilting.cup` sends it to `q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`.
* `QuantumSl2.TiltingCat.cap` has the value `-1` at `v₀ ⊗ v₁`, and
  `Published.QuantumGroup.fundamentalTilting.cap` has the value `q` there.

The first cup is `-q` times the second one, and the first cap is `(-q)⁻¹` times the second one. So
the two dualities are carried to each other by the automorphism `-q` of `V`, and they are equal
exactly when `q = -1`; the cap followed by the cup, and the loop value, are always the same.

## Main results

* `Published.Links.TiltingCupCap.fundamental_eq`: the two fundamental tilting modules are equal.
* `Published.Links.TiltingCupCap.cup_eq`, `Published.Links.TiltingCupCap.cap_eq`: the cups and the
  caps agree up to the units `-q` and `(-q)⁻¹`.
* `Published.Links.TiltingCupCap.cap_comp_cup_eq`, `Published.Links.TiltingCupCap.cup_comp_cap_eq`:
  the two composites agree.
* `Published.Links.TiltingCupCap.rightDualIso_hom`: the isomorphism between the two dualities is
  multiplication by `-q`.
* `Published.Links.TiltingCupCap.cup_eq_iff`, `Published.Links.TiltingCupCap.cap_eq_iff`,
  `Published.Links.TiltingCupCap.exactPairing_eq_iff`: the cups, the caps and the dualities are
  equal exactly when `q = -1`.
-/

namespace Published.Links.TiltingCupCap

open CategoryTheory MonoidalCategory QuantumSl2 Published.QuantumGroup

universe u

variable {k : Type u} [Field k]

section Rescaling

variable {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {X Y : C}

/-- If the coevaluations of two dualities between `X` and `Y` differ by the scalar `c`, then the
isomorphism between the two right duals is multiplication by `c`. -/
theorem rightDualIso_hom_eq_smul (p₁ p₂ : ExactPairing X Y) (c : k)
    (h : p₂.coevaluation' = c • p₁.coevaluation') : (rightDualIso p₁ p₂).hom = c • 𝟙 Y := by
  change (ρ_ Y).inv ≫ Y ◁ p₂.coevaluation' ≫ Y ◁ 𝟙 X ▷ Y ≫ (α_ _ _ _).inv ≫
    p₁.evaluation' ▷ Y ≫ (λ_ Y).hom = _
  rw [h, MonoidalLinear.whiskerLeft_smul]
  have h1 := p₁.coevaluation_evaluation'
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Linear.smul_comp, Linear.comp_smul]
  rw [reassoc_of% h1]
  simp

end Rescaling

variable (q : kˣ)

/-- The fundamental tilting modules `QuantumSl2.TiltingCat.fundamental` and
`Published.QuantumGroup.fundamentalTilting` are equal. -/
theorem fundamental_eq : TiltingCat.fundamental q = fundamentalTilting q :=
  rfl

/-- The cup `QuantumSl2.TiltingCat.cup`, with the invariant vector `q v₀ ⊗ v₁ - v₁ ⊗ v₀`, is `-q`
times the cup `Published.QuantumGroup.fundamentalTilting.cup`, with the invariant vector
`q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`. -/
theorem cup_eq : TiltingCat.cup q = (-(q : k)) • fundamentalTilting.cup q := by
  apply ObjectProperty.hom_ext
  apply LusztigModule.hom_ext
  apply WeightModuleB.hom_ext
  change WeightModuleB.coevMatrix q = (-(q : k)) • fundamentalTilting.cupMatrix q
  ext ⟨i, j⟩ ⟨⟩
  fin_cases i <;> fin_cases j <;>
    simp [WeightModuleB.coevMatrix, fundamentalTilting.cupMatrix]

/-- The cap `QuantumSl2.TiltingCat.cap`, with the values `-1` at `v₀ ⊗ v₁` and `q⁻¹` at `v₁ ⊗ v₀`,
is `(-q)⁻¹` times the cap `Published.QuantumGroup.fundamentalTilting.cap`, with the values `q` and
`-1` there. -/
theorem cap_eq : TiltingCat.cap q = (-(q : k))⁻¹ • fundamentalTilting.cap q := by
  apply ObjectProperty.hom_ext
  apply LusztigModule.hom_ext
  apply WeightModuleB.hom_ext
  change -WeightModuleB.evMatrix q = (-(q : k))⁻¹ • fundamentalTilting.capMatrix q
  ext ⟨⟩ ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [WeightModuleB.evMatrix, fundamentalTilting.capMatrix]

/-- The cap followed by the cup is the same endomorphism of `V ⊗ V` in both normalisations. -/
theorem cap_comp_cup_eq :
    TiltingCat.cap q ≫ TiltingCat.cup q = fundamentalTilting.cap q ≫ fundamentalTilting.cup q := by
  have hq : -(q : k) ≠ 0 := neg_ne_zero.2 q.ne_zero
  rw [cap_eq, cup_eq]
  refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
  refine (congrArg _ (Linear.comp_smul _ _ _ _ _ _)).trans ?_
  rw [smul_smul, inv_mul_cancel₀ hq]
  exact one_smul _ _

/-- The cup followed by the cap, the loop value, is the same in both normalisations. -/
theorem cup_comp_cap_eq :
    TiltingCat.cup q ≫ TiltingCat.cap q = fundamentalTilting.cup q ≫ fundamentalTilting.cap q := by
  have hq : -(q : k) ≠ 0 := neg_ne_zero.2 q.ne_zero
  rw [cap_eq, cup_eq]
  refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
  refine (congrArg _ (Linear.comp_smul _ _ _ _ _ _)).trans ?_
  rw [smul_smul, mul_inv_cancel₀ hq]
  exact one_smul _ _

/-- The isomorphism between the dualities `Published.QuantumGroup.fundamentalTilting.exactPairing`
and `QuantumSl2.TiltingCat.exactPairing` of the fundamental tilting module with itself is
multiplication by `-q`. -/
theorem rightDualIso_hom :
    (rightDualIso (fundamentalTilting.exactPairing q) (TiltingCat.exactPairing q)).hom =
      (-(q : k)) • 𝟙 (fundamentalTilting q) :=
  rightDualIso_hom_eq_smul _ _ _ (cup_eq q)

/-- The cups of the two normalisations are equal exactly when `q = -1`. -/
theorem cup_eq_iff : TiltingCat.cup q = fundamentalTilting.cup q ↔ q = -1 := by
  constructor
  · intro h
    have h1 : WeightModuleB.coevMatrix q = fundamentalTilting.cupMatrix q :=
      congrArg (fun f : 𝟙_ (TiltingCat q) ⟶ fundamentalTilting q ⊗ fundamentalTilting q =>
        f.hom.1.1) h
    have h2 := congrFun (congrFun h1 (0, 1)) ()
    ext
    simpa [WeightModuleB.coevMatrix, fundamentalTilting.cupMatrix] using h2
  · rintro rfl
    rw [cup_eq, Units.val_neg, Units.val_one, neg_neg]
    exact one_smul _ _

/-- The caps of the two normalisations are equal exactly when `q = -1`. -/
theorem cap_eq_iff : TiltingCat.cap q = fundamentalTilting.cap q ↔ q = -1 := by
  constructor
  · intro h
    have h1 : -WeightModuleB.evMatrix q = fundamentalTilting.capMatrix q :=
      congrArg (fun f : fundamentalTilting q ⊗ fundamentalTilting q ⟶ 𝟙_ (TiltingCat q) =>
        f.hom.1.1) h
    have h2 := congrFun (congrFun h1 ()) (0, 1)
    ext
    simpa [WeightModuleB.evMatrix, fundamentalTilting.capMatrix] using h2.symm
  · rintro rfl
    rw [cap_eq, Units.val_neg, Units.val_one, neg_neg, inv_one]
    exact one_smul _ _

/-- The dualities `QuantumSl2.TiltingCat.exactPairing` and
`Published.QuantumGroup.fundamentalTilting.exactPairing` of the fundamental tilting module with
itself are equal exactly when `q = -1`. -/
theorem exactPairing_eq_iff :
    TiltingCat.exactPairing q = fundamentalTilting.exactPairing q ↔ q = -1 := by
  constructor
  · intro h
    exact (cup_eq_iff q).1 (congrArg (fun p => p.coevaluation') h)
  · intro h
    have h1 := (cup_eq_iff q).2 h
    have h2 := (cap_eq_iff q).2 h
    unfold TiltingCat.exactPairing fundamentalTilting.exactPairing
    congr 1

end Published.Links.TiltingCupCap

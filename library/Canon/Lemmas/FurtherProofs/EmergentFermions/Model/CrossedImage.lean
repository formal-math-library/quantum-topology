import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CrossedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.JoinPast
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictValues

/-!
# Crossed half-braidings along homomorphisms of data

A homomorphism of data may twist a central element. We give conditions on its cochains under which
it takes the strict half-braiding of this element to a crossed half-braiding.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.Hom.exists_imageData_crossedCells`
-/

universe v u

open CategoryTheory MonoidalCategory Limits StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

open StepDelooping HigherFusion FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  (P : LineCrossing F)

namespace FermionDelooping

variable {K : Type*} [Group K] {c : CentralInvolution K} {x : AssociatorCochain c} {u : K}
  (hu : x.IsTrivialAt u) {b : K → ZMod 2} (hb : x.IsMark b)

@[simp] theorem charge_crossedCells (k : FermionDelooping F c) :
    IsLine.charge ((crossedCells P hb hu).app k) = b k.elt := rfl

end FermionDelooping

namespace FermionDatum

variable [TensorCat.IsFusion ℂ M] {d d' : FermionDatum} (E : d.Hom d') {u : d.group}
  {u' : d'.group} (hu : d.cochain.IsTrivialAt u) (hu' : d'.cochain.IsTrivialAt u')
  {b : d'.group → ZMod 2} (hb : d'.cochain.IsMark b)

/-- **A homomorphism of data that twists a central element takes its strict half-braiding to a
crossed one**, if the marks of the images are the differences of the charges of the element on both
sides. -/
theorem Hom.exists_imageData_crossedCells (hF : F.IsIsing)
    (he : E.map u = d'.involution.elt * u') (ht : E.cochain.twist u = 1)
    (hq : ∀ g, b (E.map g) = E.cochain.charge u g + E.cochain.charge g u)
    (hS : ∀ g h, (E.scalar u g h * E.scalar g h u * (sign (E.cochain.charge g h *
      (1 + b (E.map (g * h)))) * root (lift (d'.cochain.twist (E.map g) (E.map h)))) : ℂ) =
        E.scalar g u h) :
    ∃ (I : (strictCells P hu).ImageData (E.homData P) (crossedCells P hb hu')) (_ : IsLine I.hom),
      IsLine.charge I.hom = 0 ∧ ∀ {z x} (i : z ⟶ (E.homData P).obj x) [IsLine i],
        Value (I.squares i).hom (sign (IsLine.charge i * (1 + b z.elt))) := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  have hm (g : d.group) : b (E.map g) + E.cochain.charge g u = E.cochain.charge u g := by
    rw [hq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let e : (⟨d'.involution.elt * u'⟩ : FermionDelooping F d'.involution) ⟶ (E.homData P).obj ⟨u⟩ :=
    (⟨𝟙_ M, isStep_unit he.symm⟩ : StepDelooping.Hom _ _)
  have hc {z : FermionDelooping F d'.involution} {x : FermionDelooping F d.involution}
      (i : z ⟶ (E.homData P).obj x) : F.Carries 1 (Hom.obj i) (b (E.map x.elt)) (b z.elt) :=
    carries_mark hb i
  let sq : BraidSquares (E.homData P) e (strictCells P hu).app (crossedCells P hb hu').app :=
    fun _ x i => homIso (joinPast (P.cross 1 (Hom.obj i) (hc i)) (F.mul (hm x.elt)))
  let _ : IsLine e := ⟨0, F.unit⟩
  have hsq {z : FermionDelooping F d'.involution} {x : FermionDelooping F d.involution}
      (i : z ⟶ (E.homData P).obj x) [IsLine i] : Value (sq i).hom
        (sign (IsLine.charge i * (1 + b z.elt))) := by
    have hx : b (E.map x.elt) = b z.elt := congrArg b (Value.elt_eq h₀ i :)
    let p : Hom.obj i ≅ F.line (IsLine.charge i) := IsLine.iso
    have h := FermionLines.HasValue.cross P p (hc i) hx
    rw [one_mul, ← sign_add] at h
    rw [mul_add, mul_one]
    exact hasValue_joinPast p h (sign_mul_self _) (.mul (hm x.elt))
  refine ⟨⟨e, ⟨(⟨𝟙_ M, isStep_unit he⟩ : StepDelooping.Hom _ _), ⟨homIso (λ_ (𝟙_ M)).symm⟩,
    ⟨homIso (λ_ (𝟙_ M))⟩⟩, sq, fun {z z' x x' i i'} _ {v} g n => ?_,
      fun {z w x y} i j hi hj => ?_⟩, ⟨0, F.unit⟩, rfl, fun i _ => hsq i⟩
  · unfold Pseudofunctor.OverCell Bicategory.LegsComm
    rw [Hom.compOver_hom, Hom.compOver_hom]
    by_cases hg : IsZero (Hom.obj g)
    · exact (isZero_tensor_right (M := M) _ (isZero_tensor_right _
        (isZero_tensor_left hg _))).eq_of_tgt _ _
    let j : (⟨u⟩ : FermionDelooping F d.involution) ⟶ ⟨u⟩ := 𝟙 _
    let l := morIso ((E.homData P).toPseudofunctor.idOver e)
    have hl : l = Iso.refl (𝟙_ M ⊗ 𝟙_ M) := by
      have h : (λ_ (𝟙_ M)).hom ≫ (ρ_ (𝟙_ M)).inv ≫ 𝟙_ M ◁ 𝟙 (𝟙_ M) = 𝟙 _ := by
        simp [MonoidalCategory.unitors_equal]
      exact Iso.ext h
    obtain ⟨ε, hε, hx⟩ := (Hom.isStep g).resolve_left hg
    have h₀ := E.cochain.charge_shift ε 0 x.elt u
    have h₁ := E.cochain.charge_shift 0 ε u x.elt
    rw [CentralInvolution.shift_zero, ← hx] at h₀ h₁
    have c₀ : F.Carries 0 (Hom.obj g) (E.cochain.charge x'.elt u) (E.cochain.charge x.elt u) :=
      .inr ⟨ε, hε, by rw [h₀, mul_zero, zero_mul]⟩
    have c₁ : F.Carries 1 (Hom.obj g) (E.cochain.charge u x'.elt) (E.cochain.charge u x.elt) :=
      .inr ⟨ε, hε, by rw [h₁, ht]⟩
    have hv := carries_mark hb v
    have hg' : F.Carries 1 (Hom.obj g) (b (E.map x'.elt)) (b (E.map x.elt)) :=
      carries_mark hb ((E.homData P).map g)
    have e₁ := carries_mark hb (v ≫ i')
    have e₂ := carries_mark hb (i ≫ (E.homData P).map g)
    have hn := P.cross_natural (morIso n).hom e₁ e₂
    have h₂ : P.cross 1 _ e₁ = _ := P.cross_tensor hv (hc i') e₁
    have h₃ : P.cross 1 _ e₂ = _ := P.cross_tensor (hc i) hg' e₂
    rw [h₂, h₃] at hn
    have h₄ := P.scales_pair hε (add_zero 1) hg' c₀ c₁ (hm _) (hm _)
    rw [show pairScalar ε _ 1 0 = 1 by simp [pairScalar], Scales, one_smul] at h₄
    have h := joinPast_natural hn h₄ (i := l) (j := l) hl hl
      (s₁ := comparisonSquare P E.cochain g j) (comparisonSquare_id_right P _ g hg _ c₀)
      (t₁ := comparisonSquare P E.cochain j g) (comparisonSquare_id_left P _ g hg _ ht c₁)
    exact h
  · obtain ⟨_⟩ := nonempty_isLine hF d'.ne_one hi
    obtain ⟨_⟩ := nonempty_isLine hF d'.ne_one hj
    refine (Value.eq_iff h₀ (((value_crossed P hb hu' _ _).whiskerRight _).comp
      (E.value_compOver P (E.value_tensorSquare P h₀ (hsq i) (E.value_idOver P _))
        (E.value_compOver P (E.value_ωSquareAt P h₀) (E.value_tensorSquare P h₀ (E.value_idOver P _)
          (hsq j))))) ((E.value_compOver P (E.value_ωSquareAt P h₀)
            (E.value_compOver P (hsq _) (E.value_ωSquareAt P h₀))).comp
              ((E.value_map₂ P (value_monoidality hu _ _)).whiskerLeft _))).2 ?_
    have hz : E.map x.elt = z.elt := (Value.elt_eq h₀ i :)
    have hw : E.map y.elt = w.elt := (Value.elt_eq h₀ j :)
    have hce : IsLine.charge e = 0 := rfl
    have h := hS x.elt y.elt
    have h₁ := d'.cochain.charge_shift 1 0 0 u' z.elt w.elt
    have h₂ := d'.cochain.charge_shift 0 1 0 z.elt u' w.elt
    have h₃ := d'.cochain.charge_shift 0 0 1 z.elt w.elt u'
    have h₄ := d'.cochain.twist_shift 1 0 u' z.elt
    have h₅ := d'.cochain.twist_shift 0 1 z.elt u'
    have h₆ := hm x.elt
    simp only [map_mul, hz, hw, CentralInvolution.shift_zero, CentralInvolution.shift_one, mul_zero,
      mul_one, add_zero, zero_add, hu'.left, hu'.middle, hu'.right, hu'.twist_left,
      hu'.twist_right, hb.mul] at h h₁ h₂ h₃ h₄ h₅ h₆
    have key (ε ε' β β' q r t : ZMod 2) : ε * (1 + β) + r * ε' + (ε * β' + ε' * (1 + β')) +
        q * (1 + (β + β' + t)) =
          (β + r) * ε' + ((ε + ε' + q) * (1 + (β + β' + t)) + (ε + ε') * t) := by
      revert ε ε' β β' q r t
      decide
    have h₇ := congrArg sign (key (IsLine.charge i) (IsLine.charge j) (b z.elt) (b w.elt)
      (E.cochain.charge x.elt y.elt) (E.cochain.charge x.elt u) (d'.cochain.twist z.elt w.elt))
    have h₈ : (root (lift (d'.cochain.twist z.elt w.elt)) * (E.scalar x.elt u y.elt : ℂ)⁻¹ : ℂ) =
        sign (E.cochain.charge x.elt y.elt *
          (1 + (b z.elt + b w.elt + d'.cochain.twist z.elt w.elt))) *
            ((E.scalar u x.elt y.elt : ℂ)⁻¹ * (E.scalar x.elt y.elt u : ℂ)⁻¹) := by
      rw [mul_inv_eq_iff_eq_mul₀ (Units.ne_zero _), ← h]
      field_simp
      rw [pow_two, sign_mul_self]
    simp only [sign_add] at h₇
    simp [hce, h₁, h₂, h₃, h₄, h₅, ← h₆, hb.mul]
    linear_combination (sign (IsLine.charge i * (1 + b z.elt)) *
      sign (E.cochain.charge x.elt u * IsLine.charge j) *
      (sign (IsLine.charge i * b w.elt) * sign (IsLine.charge j * (1 + b w.elt)))) * h₈ +
        ((E.scalar u x.elt y.elt : ℂ)⁻¹ * (E.scalar x.elt y.elt u : ℂ)⁻¹) * h₇

end FermionDatum

end FurtherProofs.EmergentFermions

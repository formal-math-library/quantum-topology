import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.FermionPassage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.HomomorphismValues
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictValues

/-!
# Half-braidings of central elements along a homomorphism

Two central elements at which the charges are trivial have strict half-braidings. If a homomorphism
of data takes one half-braiding to the other, then it takes one element to the other, and the values
of the squares are scalars that compare them.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.Hom.exists_phase`
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

open StepDelooping HigherFusion FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F}

namespace FermionDatum.Hom

variable {d d' : FermionDatum} (E : d.Hom d') {u : d.group} {u' : d'.group}
  {hu : d.cochain.IsTrivialAt u} {hu' : d'.cochain.IsTrivialAt u'}
  {e : (⟨u'⟩ : FermionDelooping F d'.involution) ⟶ (E.homData P).obj ⟨u⟩} [IsLine e]

theorem charge_eq_of_braidSquares [TensorCat.IsFusion ℂ M]
    (sq : BraidSquares (E.homData P) e (strictCells P hu).app (strictCells P hu').app)
    (g : d.group) : E.cochain.charge u g = E.cochain.charge g u := by
  have h := (Value.exists_units (sq (𝟙 ((E.homData P).obj ⟨g⟩)))).1
  simp only [charge_comp, charge_strictCells, charge_tensorHom, charge_χApp, charge_map, charge_id,
    add_zero, zero_add] at h
  exact (add_left_cancel h).symm

variable {sq : BraidSquares (E.homData P) e (strictCells P hu).app (strictCells P hu').app}
  (hn : SquaresNatural sq (strictCells P hu).squares (strictCells P hu').squares)

include hn

/-- The square along a line differs by a sign from that along the identity. -/
theorem value_of_squaresNatural (h₀ : ¬ IsZero (𝟙_ M)) {A : FermionDelooping F d.involution}
    {A' : FermionDelooping F d'.involution} {i : A' ⟶ (E.homData P).obj A} [IsLine i]
    (hi : Bicategory.IsEquivalence i) {z z' : ℂ}
    (hz : Value (sq (𝟙 ((E.homData P).obj A))).hom z) (hz' : Value (sq i).hom z') :
    z' = sign (IsLine.charge e * IsLine.charge i) * z := by
  let n : i ≫ 𝟙 ((E.homData P).obj A) ≅ i ≫ (E.homData P).map (𝟙 A) :=
    Bicategory.whiskerLeftIso i ((E.homData P).mapId A).symm
  have hn' : Value n.hom 1 := ((E.value_mapId P A).inv (one_mul 1)).whiskerLeft i
  have h := (Value.eq_iff h₀ (((value_squares hu' i).whiskerRight _).comp
    (E.value_compOver P hz' (E.value_tensorSquare P h₀ hn' (E.value_idOver P e))))
    ((E.value_compOver P (E.value_tensorSquare P h₀ (E.value_idOver P e) hn') hz).comp
      ((E.value_map₂ P (value_squares hu (𝟙 A))).whiskerLeft _))).1 (hn i (𝟙 _) hi n)
  simpa using h

/-- The values of the squares are multiplicative, up to the scalars of the comparison. -/
theorem value_mul_of_squaresMonoidal [TensorCat.IsFusion ℂ M] (h₀ : ¬ IsZero (𝟙_ M))
    (hm : SquaresMonoidal sq (strictCells P hu).monoidality (strictCells P hu').monoidality)
    {v : d.group → ℂˣ} (hv : ∀ g, Value (sq (𝟙 ((E.homData P).obj ⟨g⟩))).hom (v g))
    (g h : d.group) : (v g * v h * (E.scalar g u h)⁻¹ : ℂ) = (E.scalar u g h)⁻¹ *
      (E.scalar g h u)⁻¹ * (sign (IsLine.charge e * d'.cochain.twist (E.map g) (E.map h)) *
        v (g * h)) := by
  let k := (E.homData P).tensorEnd (𝟙 ((E.homData P).obj ⟨g⟩)) (𝟙 ((E.homData P).obj ⟨h⟩))
  obtain ⟨w, hw⟩ := (Value.exists_units (sq k)).2
  have hw' := E.value_of_squaresNatural hn h₀ (i := k)
    (Bicategory.MonoidalHomomorphismData.isEquivalence_tensorEnd
      (Bicategory.isEquivalence_id _) (Bicategory.isEquivalence_id _)) (hv (g * h)) hw
  have hk : IsLine.charge k = E.cochain.charge g h := by simp [k]
  have h₁ := (Value.eq_iff h₀ (((value_monoidality hu' _ _).whiskerRight _).comp
    (E.value_compOver P (E.value_tensorSquare P h₀ (hv g) (E.value_idOver P _))
      (E.value_compOver P (E.value_ωSquareAt P h₀) (E.value_tensorSquare P h₀ (E.value_idOver P _)
        (hv h))))) ((E.value_compOver P (E.value_ωSquareAt P h₀)
          (E.value_compOver P hw (E.value_ωSquareAt P h₀))).comp
            ((E.value_map₂ P (value_monoidality hu _ _)).whiskerLeft _))).1
              (hm (𝟙 _) (𝟙 _) (Bicategory.isEquivalence_id _) (Bicategory.isEquivalence_id _))
  have h₂ : sign (IsLine.charge e * E.cochain.charge g h) * sign (d'.cochain.twist (E.map g)
      (E.map h) * IsLine.charge e + E.cochain.charge g h * IsLine.charge e) =
        sign (IsLine.charge e * d'.cochain.twist (E.map g) (E.map h)) := by
    rw [← sign_add]
    congr 1
    linear_combination (IsLine.charge e * E.cochain.charge g h) *
      (CharTwo.two_eq_zero (R := ZMod 2))
  simp only [elt_obj, elt_tensorObj, charge_id, charge_comp, charge_tensorHom, charge_χApp,
    charge_strictCells, hu'.left, hu'.right, hu'.middle, hw', hk, add_zero, zero_add, mul_zero,
    zero_mul, sign_zero, one_mul, mul_one, Units.val_inv_eq_inv_val] at h₁ ⊢
  rw [← h₂]
  linear_combination h₁

/-- A 1-morphism of charge one changes the sign of the value if the ends are fermions. -/
theorem value_shift_of_squaresNatural (hq : ∀ g, E.cochain.charge u g = E.cochain.charge g u)
    {A B : FermionDelooping F d.involution} (g : A ⟶ B) {δ : ZMod 2}
    (hg : F.HasCharge δ (Hom.obj g)) (hg₀ : ¬ IsZero (Hom.obj g))
    (hB : B.elt = d.involution.shift δ A.elt) {z z' : ℂˣ}
    (hz : Value (sq (𝟙 ((E.homData P).obj A))).hom z)
    (hz' : Value (sq (𝟙 ((E.homData P).obj B))).hom z') :
    (z' : ℂ) = sign (δ * IsLine.charge e) * z := by
  have h₁ (k : d.group) (ε : ZMod 2) : E.cochain.charge (d.involution.shift ε k) u =
      E.cochain.charge k u := by
    have := E.cochain.charge_shift ε 0 k u
    rwa [d.involution.shift_zero, mul_zero, add_zero] at this
  have ht : E.cochain.twist u = 0 := by
    have h₂ := E.cochain.charge_shift 0 1 u 1
    rw [d.involution.shift_zero, hq, h₁, hq 1, mul_one] at h₂
    exact left_eq_add.1 h₂
  have hA : E.cochain.charge B.elt u = E.cochain.charge A.elt u := by rw [hB, h₁]
  have h := hn (𝟙 ((E.homData P).obj A)) (𝟙 ((E.homData P).obj B)) (Bicategory.isEquivalence_id _)
    (Bicategory.idNat ((E.homData P).map g))
  unfold Pseudofunctor.OverCell Bicategory.LegsComm at h
  rw [compOver_hom, compOver_hom] at h
  let j : (⟨u⟩ : FermionDelooping F d.involution) ⟶ ⟨u⟩ := 𝟙 _
  refine eq_sign_mul_of_natural (G := Hom.obj g) (IsLine.iso (f := e)) (hq A.elt)
    ((hq B.elt).trans hA) (i := morIso ((E.homData P).toPseudofunctor.idOver e)) ?_ hg ?_ rfl hA
    (s := comparisonSquare P E.cochain j g) ?_ (s' := comparisonSquare P E.cochain g j) ?_
    (t := morIso (sq (𝟙 _))) hz (t' := morIso (sq (𝟙 _))) hz' h
  · exact congrArg ((λ_ (Hom.obj e)).hom ≫ (ρ_ (Hom.obj e)).inv ≫ ·)
      (Bicategory.whiskerLeft_id e (𝟙 _)) |>.trans
        (congrArg ((λ_ (Hom.obj e)).hom ≫ ·) (Category.comp_id _))
  · exact fun hz => hg₀ (F.isZero_of_tensor_line (F.isZero_of_tensor_line (hz.of_iso
      ((α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerRightIso (IsLine.iso (f := e)).symm _)))))
  · have hz : ¬ IsZero (Hom.obj j ⊗ Hom.obj g) := fun hz => hg₀ (hz.of_iso (λ_ _).symm)
    rw [comparisonSquare_of_not_isZero P j g hz, braiding_tensor_left, ← one_mul (1 : ℂ)]
    exact (Scales.braiding (𝟙_ M) _).tensor (P.scales_zero ((hq B.elt).trans hA) (hq A.elt) ht _)
  · have hz : ¬ IsZero (Hom.obj g ⊗ Hom.obj j) := fun hz => hg₀ (hz.of_iso (ρ_ _).symm)
    rw [comparisonSquare_of_not_isZero P g j hz, braiding_tensor_left, ← one_mul (1 : ℂ)]
    exact (Scales.braiding (Hom.obj g) _).tensor (P.scales_unit hA rfl _)

omit hn in
/-- **Scalars compare the half-braidings of two central elements along a homomorphism.** -/
theorem exists_phase [TensorCat.IsFusion ℂ M] (hF : F.IsIsing)
    (h : (strictCells P hu).IsImage (E.homomorphism P).toMonoidalHomomorphismData
      (strictCells P hu')) {a : d'.group → ZMod 2}
    (ha : ∀ g h, a (g * h) = a g + a h + d'.cochain.twist g h)
    (ha' : ∀ g, a (d'.involution.elt * g) = a g + 1) :
    E.map u = u' ∧ (∀ g, E.cochain.charge u g = E.cochain.charge g u) ∧
      ∃ κ : d.group → ℂˣ, (∀ e g, κ (d.involution.shift e g) = κ g) ∧ ∀ g h,
        E.scalar u g h * E.scalar g h u * κ (g * h) = E.scalar g u h * κ g * κ h := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  obtain ⟨e, sq, he, hn, hm⟩ : (strictCells P hu).IsImage (E.homData P) (strictCells P hu') := h
  obtain ⟨_⟩ := nonempty_isLine hF d'.ne_one he
  have hq := E.charge_eq_of_braidSquares sq
  choose v hv using fun g : d.group =>
    (Value.exists_units (sq (𝟙 ((E.homData P).obj (⟨g⟩ : FermionDelooping F d.involution))))).2
  have hs (g : d.group) : (v (d.involution.elt * g) : ℂ) = sign (IsLine.charge e) * v g := by
    obtain ⟨σ, _, hσ, -⟩ := hF
    let f : (⟨g⟩ : FermionDelooping F d.involution) ⟶ ⟨d.involution.elt * g⟩ :=
      ⟨σ, .inr ⟨1, hσ, (d.involution.shift_one g).symm⟩⟩
    have h := E.value_shift_of_squaresNatural hn hq f hσ (Simple.not_isZero σ)
      (d.involution.shift_one g).symm (hv _) (hv _)
    rwa [one_mul] at h
  refine ⟨(congrArg elt (eq_of_isEquivalence hF d'.ne_one he)).symm, hq, fun g => (v g)⁻¹ *
    .mk0 (sign (IsLine.charge e * a (E.map g))) (sign_ne_zero _), fun δ g => ?_, fun g h => ?_⟩
  · obtain rfl | rfl := bit_cases δ
    · rw [d.involution.shift_zero]
    · ext
      simp only [d.involution.shift_one, hs, map_mul, E.map_involution, ha', mul_add, sign_add,
        Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, mul_one]
      field_simp [sign_ne_zero]
  · have h₁ := E.value_mul_of_squaresMonoidal hn (Simple.not_isZero _) hm hv g h
    have h₂ := sign_mul_self (IsLine.charge e * d'.cochain.twist (E.map g) (E.map h))
    ext
    simp only [map_mul, ha, mul_add, sign_add, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0] at h₁ ⊢
    field_simp at h₁ ⊢
    rw [h₁]
    linear_combination (E.scalar g u h * v (g * h) * sign (IsLine.charge e * a (E.map g)) *
      sign (IsLine.charge e * a (E.map h)) : ℂ) * h₂

end FermionDatum.Hom

end FurtherProofs.EmergentFermions

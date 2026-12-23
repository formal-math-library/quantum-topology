import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.JoinPast
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PullbackHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictValues

/-!
# Strict half-braidings along homomorphisms of data

A homomorphism of data that does not twist a central element takes the half-braiding of this element
to that of its image.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.Hom.exists_imageData_strictCells`
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

open StepDelooping HigherFusion FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  (P : LineCrossing F)

namespace FermionDatum

variable [TensorCat.IsFusion ℂ M] {d d' : FermionDatum} (E : d.Hom d') {u : d.group}
  {u' : d'.group} (hu : d.cochain.IsTrivialAt u) (hu' : d'.cochain.IsTrivialAt u')

/-- **A homomorphism of data takes the strict half-braiding of a central element to a strict one**
if it does not twist the element and the charges of the element on both sides agree. -/
theorem Hom.exists_imageData_strictCells (hF : F.IsIsing) (he : E.map u = u')
    (ht : E.cochain.twist u = 0) (hq : ∀ g, E.cochain.charge g u = E.cochain.charge u g)
    (hS : ∀ g h, (E.scalar u g h * E.scalar g h u : ℂ) = E.scalar g u h) :
    ∃ (I : (strictCells P hu).ImageData (E.homData P) (strictCells P hu')) (_ : IsLine I.hom),
      IsLine.charge I.hom = 0 ∧ ∀ {z x} (i : z ⟶ (E.homData P).obj x) [IsLine i],
        Value (I.squares i).hom 1 := by
  let e : (⟨u'⟩ : FermionDelooping F d'.involution) ⟶ (E.homData P).obj ⟨u⟩ :=
    (⟨𝟙_ M, isStep_unit he.symm⟩ : StepDelooping.Hom _ _)
  let sq : BraidSquares (E.homData P) e (strictCells P hu).app (strictCells P hu').app :=
    fun _ x i => homIso (joinPast (unitCross (Hom.obj i))
      (λ_ _ ≪≫ eqToIso (congrArg F.line (hq x.elt))))
  let _ : IsLine e := ⟨0, F.unit⟩
  have hsq {z : FermionDelooping F d'.involution} {x : FermionDelooping F d.involution}
      (i : z ⟶ (E.homData P).obj x) [IsLine i] : Value (sq i).hom 1 := by
    let p : Hom.obj i ≅ F.line (IsLine.charge i) := IsLine.iso
    have h₁ := (FermionLines.HasValue.rightUnitor p).comp
      (FermionLines.HasValue.inv (f := λ_ (Hom.obj i)) (FermionLines.HasValue.leftUnitor p)
        (one_mul 1))
    have h₂ : F.HasValue (Iso.refl (F.line (E.cochain.charge x.elt u)))
        (Iso.refl (F.line (E.cochain.charge u x.elt)))
        (eqToHom (congrArg F.line (hq x.elt))) 1 := ⟨hq x.elt, by simp⟩
    have h₃ := (FermionLines.HasValue.leftUnitor (Iso.refl (F.line
      (E.cochain.charge x.elt u)))).comp h₂
    rw [one_mul] at h₁ h₃
    exact hasValue_joinPast p h₁ (one_mul 1) h₃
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
    have c₁ : F.Carries 0 (Hom.obj g) (E.cochain.charge u x'.elt) (E.cochain.charge u x.elt) :=
      .inr ⟨ε, hε, by rw [h₁, ht]⟩
    have h₄ := P.cross_eqToHom (hq x'.elt) (hq x.elt) c₀ c₁
    have h₅ : Hom.obj g ◁ (λ_ _ ≪≫ eqToIso (congrArg F.line (hq x'.elt))).hom ≫
        (P.cross 0 _ c₁).hom = (crossPair (unitCross (Hom.obj g)) (P.cross 0 _ c₀)).hom ≫
          (λ_ _ ≪≫ eqToIso (congrArg F.line (hq x.elt))).hom ▷ Hom.obj g := by
      simp only [crossPair_hom, unitCross, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, h₄, comp_whiskerRight]
      monoidal
    have h := joinPast_natural (slides_unitCross (morIso n).hom) h₅ (i := l) (j := l) hl hl
      (s₁ := comparisonSquare P E.cochain g j) (comparisonSquare_id_right P _ g hg _ c₀)
      (t₁ := comparisonSquare P E.cochain j g) (comparisonSquare_id_left P _ g hg _ ht c₁)
    refine Eq.trans (congrArg (fun z => z ▷ _ ≫ _) ?_) h
    change (α_ (𝟙_ M) (Hom.obj v) (𝟙_ M)).hom = _
    simp only [unitCross, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    monoidal
  · have := TensorCat.IsFusion.simple_unit ℂ M
    have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
    obtain ⟨_⟩ := nonempty_isLine hF d'.ne_one hi
    obtain ⟨_⟩ := nonempty_isLine hF d'.ne_one hj
    refine (Value.eq_iff h₀ (((value_monoidality hu' _ _).whiskerRight _).comp
      (E.value_compOver P (E.value_tensorSquare P h₀ (hsq i) (E.value_idOver P _))
        (E.value_compOver P (E.value_ωSquareAt P h₀) (E.value_tensorSquare P h₀ (E.value_idOver P _)
          (hsq j))))) ((E.value_compOver P (E.value_ωSquareAt P h₀)
            (E.value_compOver P (hsq _) (E.value_ωSquareAt P h₀))).comp
              ((E.value_map₂ P (value_monoidality hu _ _)).whiskerLeft _))).2 ?_
    have hce : IsLine.charge e = 0 := rfl
    simp only [← hS x.elt y.elt, Units.val_inv_eq_inv_val]
    simp [hce, hu'.left, hu'.right, hu'.middle, hu'.twist_left, hu'.twist_right, hq]
    ring

end FermionDatum

end FurtherProofs.EmergentFermions

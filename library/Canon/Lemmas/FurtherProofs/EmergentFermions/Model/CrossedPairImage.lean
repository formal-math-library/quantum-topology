import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.TwistComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CrossedPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ProductImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictImage

/-!
# Crossed odd pairs along homomorphisms of data

Let a homomorphism of data twist a central element of order two and exchange two marks. Then it
takes the strict odd pair of this element to the crossed one of its image.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.Hom.Twists.isImage_crossedPair`
-/

universe v u

open CategoryTheory MonoidalCategory Limits HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

open StepDelooping FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  (P : LineCrossing F) {d d' : FermionDatum} [TensorCat.IsFusion ℂ M]
  [InverseLines P d.cochain] [InverseLines P d'.cochain]

namespace FermionDatum.Hom

/-- **A homomorphism of data that twists an element of order two takes its strict odd pair to a
crossed one.** -/
theorem Twists.isImage_crossedPair {E : d.Hom d'} (hF : F.IsIsing) {u : d.group} {u' : d'.group}
    {b : d.group → ZMod 2} {b' : d'.group → ZMod 2} (hE : E.Twists u u' b b')
    (h₁ : d.cochain.IsTrivialAt 1) (hu : d.cochain.IsTrivialAt u) (h : u * u = 1)
    (h₁' : d'.cochain.IsTrivialAt 1) (hb : d'.cochain.IsMark b') (hu' : d'.cochain.IsTrivialAt u')
    (h' : u' * u' = 1) :
    (strictPair P h₁ hu h b).IsImage (E.homData P) (crossedPair P h₁' hb hu' h') := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  have hN := hE.isNormal
  obtain ⟨I, _, I₀, hI⟩ := E.exists_imageData_strictCells P h₁ h₁' hF (map_one _) hN.twist
    (fun g => (hN.charge g).2.trans (hN.charge g).1.symm) fun g h => by simp [hN.scalar]
  obtain ⟨J, _, J₀, hJ⟩ := E.exists_imageData_crossedCells P hu hu' hb hF hE.map_eq hE.twist_eq
    hE.mark_eq hE.scalar_eq
  obtain ⟨na, ha⟩ := E.exists_cellsOver_strictMul P hF (X := strictCells P h₁)
    (Y := strictCells P hu) (Z := strictCells P hu) (fun _ => rfl) (fun _ => rfl) (one_mul _)
    (one_mul _) (hN.charge _).1 I₀ J₀ J₀ (γ := strictMulCell P h₁ hu hu (one_mul _))
    (δ := (crossedPair P h₁' hb hu' h').actCell) (g := 1) (a := 1)
    (b := fun e g => sign (e * (1 + b' g))) (l := fun e g => sign (e * (1 + b' g)))
    (fun _ => value_lineIso _ 1) (fun _ => by dsimp only [crossedPair]; exact value_lineIso _ 1)
    hI hJ hJ fun e k => by simp [hN.scalar, h₁'.left, h₁'.middle, h₁'.twist_left]
  obtain ⟨nm, hm⟩ := E.exists_cellsOver_strictMul P hF (X := strictCells P hu)
    (Y := strictCells P hu) (Z := strictCells P h₁) (fun _ => rfl) (fun _ => rfl) h
    (involution_mul_mul_self hu' h') hE.charge_self J₀ J₀ I₀ (γ := strictMulCell P hu hu h₁ h)
    (δ := (crossedPair P h₁' hb hu' h').mulCell) (g := fun g => root (-(2 * lift (b' g))))
    (a := fun e g => sign (e * (1 + b' g))) (b := fun e g => sign (e * (1 + b' g))) (l := 1)
    (fun _ => value_lineIso _ 1) (fun _ => by dsimp only [crossedPair]; exact value_lineIso _ _)
    hJ hJ hI fun e k => by
      have h₂ := d'.cochain.twist_shift 1 1 u' u'
      have h₃ := congrArg Units.val (hE.scalar_self k)
      rw [CentralInvolution.shift_one, hu'.twist_left] at h₂
      have h₄ : (root (-(2 * lift (b' (E.map k)))) * root (2 * lift (b' (E.map k))) : ℂ) = 1 := by
        rw [← Units.val_mul, ← root_add, neg_add_cancel, root_zero, Units.val_one]
      simp only [Units.val_mul] at h₃
      simp only [hu'.charge_involution_mul, h₂, sign_mul_self, Pi.one_apply, add_zero, mul_zero,
        sign_zero, one_mul, mul_one, Units.val_mul, Units.val_inv_eq_inv_val, ← h₃]
      field_simp
      exact h₄
  let nl : loop F ⟨d'.involution.elt * u'⟩ ≫ J.hom ≅ J.hom ≫ (E.homData P).map (loop F ⟨u⟩) :=
    lineIso (by simp [J₀]) 1
  have hl : Value nl.hom 1 := value_lineIso _ 1
  let δ : CellOver (tensorAssociator P d'.cochain) (crossedCells P hb hu').app
    (crossedCells P hb hu').app (loop F ⟨d'.involution.elt * u'⟩) :=
    (crossedPair P h₁' hb hu' h').loopCell
  have hδ (z) : Value (δ z).hom 1 := by dsimp only [δ, crossedPair]; exact value_lineIso _ 1
  refine ⟨I, J, na, nm, nl, ha, hm, fun z x i hi => ?_⟩
  obtain ⟨_⟩ := nonempty_isLine hF d'.ne_one hi
  have hz : E.map x.elt = z.elt := (Value.elt_eq h₀ i :)
  refine (Value.eq_iff h₀ (((hδ z).whiskerRight _).comp (E.value_compOver P (hJ i)
      (E.value_tensorSquare P h₀ (E.value_idOver P _) hl)))
    ((E.value_compOver P (E.value_tensorSquare P h₀ hl (E.value_idOver P _)) (hJ i)).comp
      ((E.value_map₂ P (value_loopCell hu b x)).whiskerLeft _))).2 ?_
  have h₂ : b x.elt = E.cochain.charge u x.elt + (E.cochain.charge x.elt u +
      E.cochain.twist x.elt) := by
    rw [← add_assoc, ← hE.mark_eq, hE.mark_map, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [J₀, h₂, charge_loop, charge_id, sign_add, zero_add, mul_zero, add_zero, mul_one,
    one_mul]
  linear_combination -(sign (IsLine.charge i) * sign (IsLine.charge i * (1 + b' z.elt)) *
    sign (E.cochain.charge x.elt u) * sign (E.cochain.twist x.elt)) *
      sign_mul_self (E.cochain.charge u x.elt)

end FermionDatum.Hom

end FurtherProofs.EmergentFermions

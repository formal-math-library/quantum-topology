/-
The sum over the simple objects of the values of three loops around a strand.
-/
import Canon.Lemmas.CGP.Keychain.ClosureStage
import Canon.Lemmas.CGP.KeychainValue
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Lemmas.SurgeredRibbon.Recolour
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.RibbonSpherical

/-!
# Three loops around a strand, summed over the simple objects

In a modular category the closure of a strand coloured by a simple object `l`, with loops
coloured `X` and `Y` around it and one coloured `Z` that runs the other way, has a value; its sum
over `l`, weighted by the dimension of `l`, is `D²` times the dimension of `Hom(Z, X ⊗ Y)`.

## Main results

* `FurtherTheory.GraphTheory.rightPartialTrace_braiding_inv`: a loop that runs the other way is a
  loop of the dual colour.
* `FurtherTheory.GraphTheory.eval_closure_threeLinks`: the value of the closure.
* `FurtherTheory.GraphTheory.sum_dim_mul_sPairing`: the sum.
-/

open CategoryTheory MonoidalCategory TensorCat Module

noncomputable section

universe w v u

namespace FurtherTheory.GraphTheory

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A loop coloured `Z`, clasped with the inverse braidings around a strand, is the loop of the
dual colour on the left of the strand. -/
theorem rightPartialTrace_braiding_inv (Z Z' V : C) [ExactPairing Z Z'] [ExactPairing Z' Z] :
    Pivotal.rightPartialTrace Z Z' ((β_ Z V).inv ≫ (β_ V Z).inv) =
      Pivotal.encircleLeft Z' Z V := by
  have h1 : V ◁ η_ Z Z' ≫ (α_ V Z Z').inv ≫ (β_ Z V).inv ▷ Z' =
      (β_ (𝟙_ C) V).inv ≫ η_ Z Z' ▷ V ≫ (α_ Z Z' V).hom ≫ Z ◁ (β_ Z' V).hom ≫
        (α_ Z V Z').inv := by
    rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
      BraidedCategory.braiding_tensor_left_inv]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  have h2 : (β_ V Z).inv ▷ Z' ≫ (α_ V Z Z').hom ≫ V ◁ ε_ Z' Z =
      (α_ Z V Z').hom ≫ Z ◁ (β_ V Z').hom ≫ (α_ Z Z' V).inv ≫ ε_ Z' Z ▷ V ≫
        (β_ V (𝟙_ C)).inv := by
    rw [BraidedCategory.braiding_inv_naturality_left, BraidedCategory.braiding_tensor_right_inv]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  calc
    _ = (ρ_ V).inv ≫ (V ◁ η_ Z Z' ≫ (α_ V Z Z').inv ≫ (β_ Z V).inv ▷ Z') ≫
          ((β_ V Z).inv ▷ Z' ≫ (α_ V Z Z').hom ≫ V ◁ ε_ Z' Z) ≫ (ρ_ V).hom := by
      simp [Pivotal.rightPartialTrace]
    _ = _ := by
      rw [h1, h2]
      simp [Pivotal.encircleLeft, Pivotal.leftPartialTrace, Pivotal.monodromy,
        braiding_inv_tensorUnit_left, braiding_inv_tensorUnit_right]

end Braided

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A ribbon structure makes a dual object `Wᘁ`, with `W` as its dual, spherical: the left trace of
an endomorphism is its trace. -/
theorem leftTrace_rightDual (hθ : IsRibbon θ) (W : C) (g : (Wᘁ : C) ⟶ Wᘁ) :
    @Pivotal.leftTrace C _ _ Wᘁ W (twistedPairing θ W) _ g = ribbonTrace θ g := by
  let _ := twistedPairing θ W
  rw [← Pivotal.rightTrace_rightMate, ← ribbonTrace_eq_rightTrace θ]
  exact ribbonTrace_rightMate hθ Wᘁ W g

/-- The trace of a loop coloured `W` that runs the other way around `V` is that of the double
braiding of `V` with the dual of `W`. -/
theorem ribbonTrace_eval_openHopfInv (hθ : IsRibbon θ) (V W : C) :
    ribbonTrace θ (RibbonDiagramB.eval θ (RibbonDiagramB.openHopfInv V W) : V ⟶ V) =
      sPairing θ V (Wᘁ : C) := by
  let _ := twistedPairing θ W
  let _ := twistedPairing θ V
  have h1 : RibbonDiagramB.eval θ (RibbonDiagramB.openHopfInv V W) =
      Pivotal.encircleLeft (Wᘁ : C) W V :=
    (RibbonDiagramB.eval_openHopfInv θ V W).trans (rightPartialTrace_braiding_inv W Wᘁ V)
  refine (congrArg (fun f : V ⟶ V => ribbonTrace θ f) h1).trans ?_
  rw [ribbonTrace_eq_rightTrace θ, ← Pivotal.leftTrace_encircle V Vᘁ (Wᘁ : C) W,
    leftTrace_rightDual hθ, sPairing_symm, sPairing_eq_ribbonTrace_encircle hθ.1]

/-- The trace of a loop coloured `W` around `V` is that of their double braiding. -/
theorem ribbonTrace_eval_openHopf (hθ : IsTwist θ) (V W : C) :
    ribbonTrace θ (RibbonDiagramB.eval θ (RibbonDiagramB.openHopf V W) : V ⟶ V) =
      sPairing θ V W :=
  (congrArg (ribbonTrace θ) (RibbonDiagramB.eval_openHopf θ V W)).trans
    (sPairing_eq_ribbonTrace_encircle hθ V W).symm

end Ribbon

section Linear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable (k) in
/-- The closure of a strand coloured by a simple object with the three loops is the trace of the
double braiding with a tensor product. -/
theorem eval_closure_threeLinks [IsFusion k C] (hθ : IsRibbon θ) (l : SimpleClass C)
    (A : Fin 3 → C) :
    RibbonDiagramB.eval θ (RibbonDiagramB.HopfRing.threeLinks l.out A).closure =
      sPairing θ l.out ((A 0 ⊗ A 1) ⊗ ((A 2)ᘁ : C)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  set V := l.out
  have hV : ∀ f : V ⟶ V, ∃ c : k, f = c • 𝟙 V := fun f =>
    (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k V) f).imp fun _ h => h.symm
  have hd : ribbonDim θ V ≠ 0 := fun h => endScalar_ribbonDim_ne_zero k θ V (by
    rw [h]
    exact (endScalar_eq_zero_iff (IsTensor.unit_end (k := k) (C := C)) _).2 rfl)
  obtain ⟨a, ha⟩ := hV (RibbonDiagramB.eval θ (RibbonDiagramB.openHopf V (A 0)))
  obtain ⟨b, hb⟩ := hV (RibbonDiagramB.eval θ (RibbonDiagramB.openHopf V (A 1)))
  obtain ⟨c, hc⟩ := hV (RibbonDiagramB.eval θ (RibbonDiagramB.openHopfInv V (A 2)))
  obtain ⟨c', hc'⟩ := hV (@Pivotal.encircle C _ _ _ ((A 2)ᘁ : C) _ _ (twistedPairing θ _) V)
  have hcc : c = c' := by
    have h1 := ribbonTrace_eval_openHopfInv hθ V (A 2)
    rw [sPairing_eq_ribbonTrace_encircle hθ.1, hc'] at h1
    have h2 : ribbonTrace θ (c • 𝟙 V) = ribbonTrace θ (c' • 𝟙 V) :=
      (congrArg (fun f : V ⟶ V => ribbonTrace θ f) hc.symm).trans h1
    rw [ribbonTrace_smul, ribbonTrace_smul] at h2
    exact smul_left_injective k hd h2
  have h1 : RibbonDiagramB.eval θ (RibbonDiagramB.HopfRing.threeLinks V A) =
      (a * (b * c)) • 𝟙 V := by
    rw [RibbonDiagramB.HopfRing.threeLinks, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_comp]
    refine (congrArg₂ (fun f g : V ⟶ V => f ≫ g) ha
      (congrArg₂ (fun f g : V ⟶ V => f ≫ g) hb hc)).trans ?_
    simp [smul_smul, mul_comm]
  have h2 : @Pivotal.encircle C _ _ _ ((A 0 ⊗ A 1) ⊗ ((A 2)ᘁ : C)) _ _ (twistedPairing θ _) V =
      (a * (b * c)) • 𝟙 V := by
    rw [encircle_tensor_twistedPairing hθ.1, encircle_tensor_twistedPairing hθ.1, hc', ← hcc]
    refine (congrArg₂ (fun f g : V ⟶ V => (c • 𝟙 V) ≫ f ≫ g)
      ((RibbonDiagramB.eval_openHopf θ V (A 1)).symm.trans hb)
      ((RibbonDiagramB.eval_openHopf θ V (A 0)).symm.trans ha)).trans ?_
    simp [smul_smul, mul_comm, mul_left_comm]
  rw [RibbonDiagramB.eval_closure_eq_ribbonTrace, sPairing_eq_ribbonTrace_encircle hθ.1, h2]
  exact congrArg (fun f : V ⟶ V => ribbonTrace θ f) h1

variable (k) in
/-- **The sum over the simple objects.** -/
theorem sum_dim_mul_sPairing [Fintype (SimpleClass C)] (hθ : IsModular k θ) (W : C) :
    ∑ l : SimpleClass C, ribbonScalarDim k θ l.out * endScalar k (sPairing θ l.out W) =
      premodularDim k θ * (finrank k (𝟙_ C ⟶ W) : k) := by
  classical
  have := hθ.1.1
  have h := hθ.1.2
  have hdet := hθ.isUnit_det_sMatrix k
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso (C := C) k
  calc
    _ = ∑ w : SimpleClass C, (finrank k (w.out ⟶ W) : k) *
          ∑ l : SimpleClass C, ribbonScalarDim k θ l.out * sMatrix k θ l w := by
      simp only [endScalar_sPairing_eq_sum k θ _ W, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
    _ = ∑ w : SimpleClass C, (finrank k (w.out ⟶ W) : k) *
          if w = SimpleClass.unit k C then ∑ l : SimpleClass C, ribbonScalarDim k θ l.out ^ 2
          else 0 := by
      refine Finset.sum_congr rfl fun w _ => congrArg _ ?_
      exact ModularData.sum_dim_mul_S (N := fun x y z : SimpleClass C =>
          fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k)
        (one := SimpleClass.unit k C) (d := fun x => ribbonScalarDim k θ x.out) hdet
        (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_frobenius k)
        (fun x y z => fusionCoeff_comm k x.out y.out z.out) (sMatrix_mul_sMatrix k θ h.1)
        (sMatrix_symm k θ) (sMatrix_unit_right k θ) (fun x => ribbonScalarDim_ne_zero k θ x.out)
        (h.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ h.1) w
    _ = _ := by
      rw [Finset.sum_congr rfl fun w _ => mul_ite _ _ _ _]
      simp only [mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hθ.1.premodularDim_eq_sum k, mul_comm, (Linear.homCongr k e (Iso.refl W)).finrank_eq]

end Linear

end FurtherTheory.GraphTheory

end

import Canon.Lemmas.AGS.BoundaryCorner
import Canon.Lemmas.AGS.RibbonRoot
import Canon.Lemmas.DefectTQFT.AGS.FramingValues
import Canon.Lemmas.DefectTQFT.AGS.InducedEndomorphism
import Canon.Lemmas.DefectTQFT.AGS.RibbonElementOperator
import Canon.Lemmas.DefectTQFT.AGS.SeparatingImplementation
import Canon.Lemmas.DefectTQFT.AGS.StabilizerGenerators
import Canon.Lemmas.DefectTQFT.AGS.TwistGroup
import Canon.Lemmas.FurtherTheory.AGS.LoopAlgebraAction

/-!
# The action on the loop algebra without marked points

Over a modular category every automorphism of the free group on the loops of the handles that fixes
the element around the cilium is a product of Dehn twists, which act on the loop algebra by
conjugation with operators.  Conjugation with the element around the cilium is implemented by the
twist of the category, so it does not move the invariant elements.

## Main results

* `FurtherTheory.AGS.exists_monodromyEndomorphism_unmarked`: every such automorphism acts.
* `FurtherTheory.AGS.comp_conj_boundaryWord`: the twist about the cilium fixes the invariant
  elements.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
open _root_.AGS DefectTQFT
open DefectTQFT.AGS (IsCurveMonodromy boundaryWord endWeight)

namespace FurtherTheory.AGS

section Implement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {W : C} {g : ℕ}
  {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
  (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ)

/-- Conjugation with the element around the cilium is implemented by the twist. -/
theorem implements_conj_boundaryWord (hg : 1 ≤ g) (htw : IsTwist θ) :
    Implements (handleLoopHom hφ) (strandTwist θ W)
      (DefectTQFT.AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W)
      (MulAut.conj (boundaryWord g)⁻¹) (show Aut W from θ.app W) := by
  refine Implements.of_generators framingExponent_of
    (framingExponent_map_mul hg _ (by simp))
    (commute_strandTwist_loopHom θ _) fun x => ?_
  have hN := framingExponent_conj_boundaryWord hg (.of x)
  rw [MulAut.conj_apply, inv_inv, hN, framingExponent_of, neg_zero, zpow_zero, _root_.one_mul,
    _root_.map_mul, _root_.map_mul, _root_.map_inv, handleLoopHom_of, handleLoopHom_boundaryWord]
  set L := operatorLift W (show Aut W from θ.app W)
  set S := strandTwist θ W
  set M := monodromyAut W
  set U := familyAut (hφ.action x x.isLt)
  -- the twist of the whole commutes with everything
  have hT : ∀ A : OperatorGroup W, Commute (L * S * M) A := fun A => funext fun V => Iso.ext <| by
    have e : ((L * S * M) V).hom = θ.hom.app (V ⊗ W) := by
      rw [htw V W, MonoidalCategory.tensorHom_def]
      exact Category.assoc (β_ V W).hom (β_ W V).hom _
    show (A V).hom ≫ ((L * S * M) V).hom = ((L * S * M) V).hom ≫ (A V).hom
    rw [e]
    exact θ.hom.naturality (A V).hom
  have hSM : Commute S M := funext fun V => Iso.ext <| by
    show ((β_ V W).hom ≫ (β_ W V).hom) ≫ θ.hom.app V ▷ W =
      θ.hom.app V ▷ W ≫ (β_ V W).hom ≫ (β_ W V).hom
    simp
  have hSU : Commute S U := commute_strandTwist_familyAut θ _
  have h₁ : (S * M)⁻¹ * U * (S * M) = M⁻¹ * U * M := by
    rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc U, ← hSU.eq]
    group
  have h₂ : (M * S ^ (2 * g))⁻¹ * U * (M * S ^ (2 * g)) = M⁻¹ * U * M := by
    have h := ((hSM.inv_right.mul_right hSU).mul_right hSM).pow_left (2 * g)
    rw [mul_inv_rev, show (S ^ (2 * g))⁻¹ * M⁻¹ * U * (M * S ^ (2 * g)) =
      (S ^ (2 * g))⁻¹ * (M⁻¹ * U * M * S ^ (2 * g)) by group, ← h.eq, inv_mul_cancel_left]
  rw [h₂, ← h₁]
  calc L * U * L⁻¹ = L * S * M * ((S * M)⁻¹ * U * (S * M)) * (L * S * M)⁻¹ := by group
    _ = _ := by rw [(hT _).eq, mul_inv_cancel_right]

/-- An implemented automorphism that fixes the element around the cilium acts on the loop algebra,
and on the operators of the invariant elements by conjugation. -/
theorem exists_monodromyEndomorphism_of_implements [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    {κ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) (hr : IsRibbon θ)
    {act : (graphAlgebra F g).X ⊗ W ⟶ W}
    (hmul : MonObj.mul (X := (graphAlgebra F g).X) ▷ W ≫ act = (α_ _ _ W).hom ≫ _ ◁ act ≫ act)
    (hone : MonObj.one (X := (graphAlgebra F g).X) ▷ W ≫ act = (λ_ W).hom)
    (hfaith : IsFaithfulAction act)
    (hgen : ∀ (i : Fin (2 * g)) (V : C),
      matrixOperator act (generator (GluingPattern.puncturedTorus.rep g) F i V) = φ i V)
    {ρ : MulAut (FreeGroup (Fin (2 * g)))} (hρ : ρ (boundaryWord g) = boundaryWord g) {L : Aut W}
    (hL : Implements (handleLoopHom hφ) (strandTwist θ W)
      (DefectTQFT.AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) ρ L) :
    ∃ f, IsMonodromyEndomorphism θ (graphPattern g 0) F ρ.toMonoidHom f ∧
      ∀ x : 𝟙_ C ⟶ (graphAlgebra F g).X,
        invariantOperator act (x ≫ f.hom) = L.inv ≫ invariantOperator act x ≫ L.hom := by
  obtain ⟨f, hf, hw, hx⟩ := exists_inducedEndomorphism hφ hmul hone hfaith hgen hL
  choose N hN hN' using hw
  have hr' : IsRibbon (κ ≪≫ κ).symm := by rwa [hκ, Iso.symm_symm_eq]
  let M := fun w => Monodromy.scale κ (-endWeight (GluingPattern.puncturedTorus.rep g) w) (N w)
  have hM : ∀ w, IsPathMonodromy κ (GluingPattern.puncturedTorus.rep g) F w (M w) := fun w => by
    obtain ⟨x, hx, h⟩ := hN w
    refine (isPathMonodromy_iff κ w _).2 ⟨hr', x, hx, ?_⟩
    show Monodromy.scale κ _ (N w) = _
    rw [show N w = _ from funext h, ← scale_circle hκ, Monodromy.scale_scale, neg_add_cancel_left]
  refine ⟨{ hom := f }, ⟨κ, hκ, M, hM, fun w V => ?_⟩, hx⟩
  rw [show M w V ≫ f = _ from scale_comp κ _ (N w) f V]
  show _ = Monodromy.scale κ (-endWeight _ (ρ w)) (N (ρ w)) V
  rw [endWeight_map ρ hρ w]
  exact congrFun (congrArg (Monodromy.scale κ _)
    (isCurveMonodromy_unique (hN' w) (hN (ρ w)))) V

end Implement

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] [IsFusion k C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Without marked points every automorphism that fixes the element around the cilium acts on the
loop algebra** of a modular category. -/
theorem exists_monodromyEndomorphism_unmarked (hθ : IsModular k θ) (F : CoendAlgebra C) {g : ℕ}
    {ρ : MulAut (FreeGroup (Fin (2 * g)))} (hρ : ρ (boundaryWord g) = boundaryWord g) :
    ∃ φ, IsMonodromyEndomorphism θ (graphPattern g 0) F ρ.toMonoidHom φ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e, he⟩ := exists_biproduct_iso_coend k F
  obtain ⟨φ, hφ⟩ := exists_handleFamily F (t := fun V => θ.hom.app V ≫ θ.hom.app V)
    (coevaluation_comp_twist_sq hθ.1.2)
    (fun loop ω hloop hω => bijective_linkPairing hθ F e he loop ω hloop hω) g
  obtain ⟨act, hmul, hone, hfaith, hgen⟩ := exists_loopAction F hφ
  obtain ⟨κ, hκ⟩ := exists_sqrt_natIso k θ.symm
  obtain ⟨L, hL⟩ : ∃ L, Implements (handleLoopHom hφ) (strandTwist θ _)
      (DefectTQFT.AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift _) ρ
        L := by
    refine (Subgroup.closure_le (implementedAut (handleLoopHom hφ) (strandTwist θ _)
      (DefectTQFT.AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift _)
      (commute_operatorLift_strandTwist θ))).2 ?_ (twistGroup_eq g ρ hρ)
    rintro ρ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, i', hne, he, rfl⟩)
    · exact ⟨_, implements_twistA hφ hθ i.pos i⟩
    · exact ⟨_, implements_twistB hφ hθ i.pos i⟩
    · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.castSucc := ⟨⟨(i : ℕ), by omega⟩, Fin.ext rfl⟩
      obtain rfl : i' = j.succ := Fin.ext he
      exact ⟨_, implements_twistChain hθ hφ j hne⟩
  obtain ⟨f, hf, -⟩ := exists_monodromyEndomorphism_of_implements hφ hκ hθ.1.2 hmul hone hfaith hgen
    hρ hL
  exact ⟨f, hf⟩

/-- **The twist about the cilium fixes the invariant elements** of the loop algebra of a modular
category. -/
theorem comp_conj_boundaryWord (hθ : IsModular k θ) {F : CoendAlgebra C} {g : ℕ}
    {f : graphAlgebra F g ⟶ graphAlgebra F g}
    (hf : IsMonodromyEndomorphism θ (graphPattern g 0) F
      (MulAut.conj (boundaryWord g)⁻¹).toMonoidHom f) (x : 𝟙_ C ⟶ (graphAlgebra F g).X) :
    x ≫ f.hom = x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain rfl : f = 𝟙 _ := by
      have hb : (MulAut.conj (boundaryWord 0)⁻¹) = 1 := by simp [boundaryWord]
      rw [hb] at hf
      refine hf.unique ?_
      obtain ⟨κ, hκ, M, hM, -⟩ := hf
      exact ⟨κ, hκ, M, hM, fun w V => Category.comp_id _⟩
    exact Category.comp_id x
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e, he⟩ := exists_biproduct_iso_coend k F
  obtain ⟨φ, hφ⟩ := exists_handleFamily F (t := fun V => θ.hom.app V ≫ θ.hom.app V)
    (coevaluation_comp_twist_sq hθ.1.2)
    (fun loop ω hloop hω => bijective_linkPairing hθ F e he loop ω hloop hω) g
  obtain ⟨act, hmul, hone, hfaith, hgen⟩ := exists_loopAction F hφ
  obtain ⟨κ, hκ⟩ := exists_sqrt_natIso k θ.symm
  obtain ⟨f', hf', hx⟩ := exists_monodromyEndomorphism_of_implements hφ hκ hθ.1.2 hmul hone hfaith
    hgen (by simp) (implements_conj_boundaryWord hφ hg hθ.1.2.1)
  rw [hf.unique hf']
  refine hfaith.bijective_invariantOperator.1 ((hx x).trans ?_)
  rw [Iso.inv_comp_eq]
  exact θ.hom.naturality _

end FurtherTheory.AGS

import Canon.HigherFusion.Ribbon.Proofs.BoxIndex
import Canon.Lemmas.HigherCat.CoherentFractions
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.OrdinaryFixedPoints
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.TwistOfValues

/-!
# The truncation depends on the values on pictures alone

Two ribbon (∞,1)-categories whose values on pictures are weakly equivalent have equivalent
truncations: there is an equivalence of braided categories that preserves the twists of the full
turn.

## Main results

* `HigherFusion.RotatedPictureExtension.exists_braidedEquivalence`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- Automorphisms of the identity functor that agree at an object agree at the isomorphic ones. -/
theorem app_eq_of_iso {E : Type*} [Category* E] {θ θ' : 𝟭 E ≅ 𝟭 E} {x y : E} (i : x ≅ y)
    (h : θ.hom.app x = θ'.hom.app x) : θ.hom.app y = θ'.hom.app y := by
  have n := θ.hom.naturality i.hom
  have n' := θ'.hom.naturality i.hom
  rw [h] at n
  exact (cancel_epi i.hom).1 (n.trans n'.symm)

namespace RotatedPictureExtension

variable {C C' : RotatedPictureExtension} [MonoidalCategory (BraidedTruncation C.Y)]
  [BraidedCategory (BraidedTruncation C.Y)] [MonoidalCategory (BraidedTruncation C'.Y)]
  [BraidedCategory (BraidedTruncation C'.Y)]
  {θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)}
  {θ' : 𝟭 (BraidedTruncation C'.Y) ≅ 𝟭 (BraidedTruncation C'.Y)}

/-- **The truncation depends on the values on pictures alone.**  If the values of two categories are
weakly equivalent, then some equivalence of their truncations is braided and preserves the twists of
the full turn. -/
theorem exists_braidedEquivalence (B : C.FullTurnTwistComparisons θ)
    (B' : C'.FullTurnTwistComparisons θ') (hY : IsKMonoidal 2 0 C.Y) (hA : HasAdjoints C.Y)
    (w : C.G ⟶ cobar C'.G) (hw : ∀ X, HigherCat.IsWeakEquivalence (w.app X)) :
    ∃ (K : BraidedTruncation C.Y ⥤ BraidedTruncation C'.Y) (_ : K.Braided), K.IsEquivalence ∧
      TensorCat.PreservesTwist K θ θ' := by
  let M : NUpleSimplicialSpace.{0} 3 := cobar C.Y
  let φ : C.Y ⟶ M := cobar.unit C.Y
  have kY : ∀ k, SSet.KanComplex (C.Y.obj k) := fun _ => hY.1.1.kanComplex_level _
  have kM : ∀ k, SSet.KanComplex (M.obj k) := fun _ => coherentNat.kanComplex_of_kanComplex kY
  have hφ : ∀ k, HigherCat.IsWeakEquivalence (φ.app k) := cobar.isWeakEquivalence_unit_app C.Y
  have hM : IsKMonoidal 2 0 M := ⟨(isHybrid_iff_of_levelwise φ kY kM hφ).1 hY.1,
    fun j hj => (isJConnected_iff_of_levelwise φ hφ).1 (hY.2 j hj)⟩
  have hAM : HasAdjoints M := (hasAdjoints_iff_of_levelwise φ kY kM hφ).1 hA
  obtain ⟨m, b, ⟨BM⟩⟩ := exists_braidedTruncationComparisons hM.1.1 (hM.2 1 rfl)
  -- the values over the fibrant delooping
  let C₁ := C.replace φ hφ hM hAM
  let : MonoidalCategory (BraidedTruncation C₁.Y) := m
  let : BraidedCategory (BraidedTruncation C₁.Y) := b
  obtain ⟨hK₁⟩ := nonempty_braided_truncationMap φ C.isPresentation.1 C.isPresentation.2.1
    B.braided BM
  have eK₁ := isEquivalence_truncationMap φ C.isPresentation.1 kM hφ
  obtain ⟨θ₁, h₁⟩ := TensorCat.exists_preservesTwist_of_isEquivalence (truncationMap φ) θ
  let B₁ : C₁.FullTurnTwistComparisons θ₁ :=
    ⟨BM, fun a => C.twist_eq_replace φ hφ hM hAM h₁ a (B.twist_eq a)⟩
  -- the comparison of the fibrant values
  obtain ⟨c, hc, hw₁⟩ := coherentNat.exists_extension_component
    (Functor.whiskerLeft BoxCell.toPicture.op w) C₁.comparison (fun _ => hw _)
    C₁.isWeakEquivalence_comparison fun _ => kM _
  let u := Functor.whiskerLeft BoxCell.toPicture.op (cobar.unit C'.G)
  -- the map of the deloopings
  obtain ⟨a, ha⟩ := coherentNat.exists_natTrans_postcomp BoxCell.toIndex.op (H := C'.Y) kM
    (isInjectivelyFibrant_cobar kY) (isWeakEquivalence_reindex_toIndex kM C'.Y) C'.comparison
    C'.isWeakEquivalence_comparison ((coherentNat.precomp u _).app (op ⦋0⦌) c)
  have ha' : ∀ k, HigherCat.IsWeakEquivalence (a.app k) := by
    intro k
    obtain ⟨J, rfl⟩ : ∃ J : BoxCellᵒᵖ, BoxCell.toIndex.op.obj J = k :=
      ⟨op (Cell.standard fun i => (k.unop i).len), rfl⟩
    have h := coherentNat.homotopyClass_component_eq ha J
    rw [FusionFieldTheory.component_postcomp] at h
    exact .of_comp_left (C'.isWeakEquivalence_comparison J)
      (((cobar.isWeakEquivalence_unit_app C'.G _).comp (hc J)).of_homotopyClass_eq
        (h.trans (congrArg HomotopyClass.mk (FusionFieldTheory.component_precomp _ _ J))).symm)
  let C₃ := C'.replace a ha' hM hAM
  let : MonoidalCategory (BraidedTruncation C₃.Y) := m
  let : BraidedCategory (BraidedTruncation C₃.Y) := b
  obtain ⟨hK₃⟩ := nonempty_braided_truncationMap a C'.isPresentation.1 C'.isPresentation.2.1
    B'.braided BM
  have eK₃ := isEquivalence_truncationMap a C'.isPresentation.1 kM ha'
  obtain ⟨θ₃, h₃⟩ := TensorCat.exists_preservesTwist_of_isEquivalence (truncationMap a) θ'
  have key : ∀ x : BraidedTruncation M, θ₃.hom.app x = θ₁.hom.app x := by
    intro x
    obtain ⟨b₀, ⟨i⟩⟩ : ∃ b : (C₃.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌,
        Nonempty (C₃.objectClass b ≅ x) := C₃.exists_truncationObj_iso x
    have t₃ := C'.twist_eq_replace a ha' hM hAM h₃ b₀ (B'.twist_eq b₀)
    have t₁ : C₃.endHom b₀ 0 ≫ θ₁.hom.app (C₃.objectClass b₀) = C₃.endHom b₀ 1 := by
      have kG : ∀ X, SSet.KanComplex ((cobar C'.G).obj X) := fun _ =>
        coherentNat.kanComplex_of_kanComplex C'.kanComplex
      obtain ⟨p, hp⟩ := (hw _).bijective_mapπ₀.2
        (SSet.π₀.mk (((cobar.unit C'.G).app (op (PictureCell.mk (squareCell 0)))).app (op ⦋0⦌) b₀))
      obtain ⟨a₀, rfl⟩ := SSet.π₀.mk_surjective p
      have e₁ := mk_transformations_app (C := C₁) kG c hc w hw₁ a₀
      have e₃ := mk_transformations_app (C := C₃) kG c hc (cobar.unit C'.G) ha.symm b₀
      have e₂ := congrArg (SSet.mapπ₀ ((C₁.withValues kG c hc).transformations.app _)) hp
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₂
      exact twist_eq_withValues B₁ C'.kanComplex C₃.comparison C₃.isWeakEquivalence_comparison
        (e₃.symm.trans (e₂.symm.trans e₁))
    have e : θ₃.hom.app (C₃.objectClass b₀) = θ₁.hom.app (C₃.objectClass b₀) :=
      (cancel_epi (C₃.endHom b₀ 0)).1 (t₃.trans t₁.symm)
    exact app_eq_of_iso i e
  let e := (truncationMap a).asEquivalence
  let : e.functor.Braided := hK₃
  let := TensorCat.inverseBraided e
  have h : TensorCat.PreservesTwist e.functor θ' θ₁ := fun x => (h₃ x).trans (key _)
  exact ⟨truncationMap φ ⋙ e.inverse, inferInstance, inferInstance, h₁.comp (h.inverse e)⟩

end RotatedPictureExtension

end HigherFusion

end

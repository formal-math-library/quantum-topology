/-
Conjugates of 2-morphisms by invertible objects, their sums and cancellation.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SquareCancel
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CentralSum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.InvertibleObject

/-!
# Conjugates by invertible objects

The cells of two 1-morphisms between half-braided objects relate 2-morphisms at an object `x`: the
second is the conjugate of the first by `x`. If `x` is invertible, every 2-morphism has exactly one
conjugate. Conjugation respects sums and passes to retracts of the object, and a 1-morphism with
cells that is an equivalence may be cancelled.

## Main results

* `FarTopology.Fusion.existsUnique_related`: conjugates by invertible objects.
* `FarTopology.Fusion.Related.sum`, `FarTopology.Fusion.Related.of_pointRetraction`,
  `FarTopology.Fusion.Related.of_whiskerLeft`.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion
open FurtherProofs.EmergentFermions (whiskerLeft_sum sum_whiskerRight tensorHom₂_sum
  isEquivalence_tensorLeftBy)

namespace FarTopology.Fusion

section Squares

variable {B : Type u} [Bicategory.{w, v} B] {a b c a' b' c' : B}

/-- Commuting 2-morphisms of legs are summed. -/
theorem LegsComm.sum (k : Type w₀) [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {J : Type*} {s : Finset J} {x : a ⟶ b}
    {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂}
    {r : J → (u ⟶ u₂)} {t : J → (v ⟶ v₂)} (h : ∀ j, LegsComm n m (r j) (t j)) :
    LegsComm n m (∑ j ∈ s, r j) (∑ j ∈ s, t j) := by
  unfold LegsComm at *
  rw [sum_whiskerRight (k := k), whiskerLeft_sum (k := k), Preadditive.sum_comp,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => h j

/-- A square pasted along an end is cancelled. -/
theorem LegsComm.of_sqVPaste {x : c ⟶ c'} {p p₂ : b ⟶ c} {q q₂ : b' ⟶ c'} {k : a ⟶ a'}
    {k' : b ⟶ b'} {r : a ⟶ b} {l : a' ⟶ b'} {σ : r ≫ k' ≅ k ≫ l} {τ : p ≫ x ≅ k' ≫ q}
    {τ₂ : p₂ ≫ x ≅ k' ≫ q₂} {s : p ⟶ p₂} {t : q ⟶ q₂} (hr : Bicategory.IsEquivalence r)
    (h : LegsComm (Bicategory.sqVPaste σ τ) (Bicategory.sqVPaste σ τ₂) (r ◁ s) (l ◁ t)) :
    LegsComm τ τ₂ s t := by
  unfold LegsComm at *
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hr _ _ ?_
  rw [← cancel_epi (α_ r p x).hom, ← cancel_mono ((α_ r k' q₂).inv ≫ σ.hom ▷ q₂ ≫ (α_ _ _ _).hom)]
  calc _ = (r ◁ s) ▷ x ≫ (α_ _ _ _).hom ≫ r ◁ τ₂.hom ≫ (α_ _ _ _).inv ≫ σ.hom ▷ q₂ ≫
        (α_ _ _ _).hom := by bicategory
    _ = _ := by
      simp only [h, whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      simp

end Squares

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {a a' b x y : M}
  {h : BraidFamily C.toTensorAssociator a} {h' : BraidFamily C.toTensorAssociator a'} {f g : a ⟶ a'}
  {γ : CellOver C.toTensorAssociator h h' f} {δ : CellOver C.toTensorAssociator h h' g}

variable (γ δ) in
/-- **A 2-morphism has exactly one conjugate** by an invertible object. -/
theorem existsUnique_related (hx : Equivalent M C.tensorUnit.unit (C.tensorObj x y))
    (hx' : Equivalent M C.tensorUnit.unit (C.tensorObj y x)) (hh : Bicategory.IsEquivalence (h x))
    (η : f ⟶ g) : ∃! η', Related γ δ x η η' := by
  have := isEquivalence_tensorLeftBy C hx hx' a a'
  let P := (tensorLeftBy C.toTensorAssociator x).mapFunctor a a'
  have ⟨_, ⟨u⟩, ⟨v⟩⟩ := hh
  obtain ⟨s, hs⟩ := LegsComm.exists_right (Bicategory.Equivalence.mkOfAdjointifyCounit u v) rfl
    (γ x) (δ x) (rightMap₂ η x)
  obtain ⟨η', rfl⟩ := P.map_surjective (X := f) (Y := g) s
  exact ⟨η', hs, fun θ hθ => P.map_injective (LegsComm.unique_right hh hθ hs)⟩

/-- Related pairs are summed. -/
theorem Related.sum {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
    [∀ a b : M, Linear k (a ⟶ b)] (hC : C.IsLinear k) {J : Type*} {s : Finset J}
    {η η' : J → (f ⟶ g)} (H : ∀ j, Related γ δ x (η j) (η' j)) :
    Related γ δ x (∑ j ∈ s, η j) (∑ j ∈ s, η' j) := by
  have := hC.toLocallyLinear
  have e : leftMap₂ (S := C.toTensorAssociator) x (∑ j ∈ s, η' j) = ∑ j ∈ s, leftMap₂ x (η' j) :=
    map_sum (AddMonoidHom.mk' (fun t : f ⟶ g => C.tensorHom₂ (𝟙 (𝟙 x)) t)
      fun t t' => by simpa using hC.map₂_add_smul_right (𝟙 (𝟙 x)) t t' 1) _ _
  exact (congrArg₂ (LegsComm _ _) (tensorHom₂_sum hC s η (𝟙 (𝟙 x))) e).mpr (LegsComm.sum k H)

/-- Relations pass to retracts of the object. -/
theorem Related.of_pointRetraction {n : FamilySquares C.toTensorAssociator h}
    {n' : FamilySquares C.toTensorAssociator h'} (hγ : CellNatural n n' γ)
    (hδ : CellNatural n n' δ) (r : PointRetraction x y) {η η' : f ⟶ g}
    (hx : Related γ δ x η η') : Related γ δ y η η' :=
  let m := Reduction.mapRetract (tensorLeftBy C.toTensorAssociator a) r
  hx.of_map hγ hδ r.point fun hij => eq_of_whiskerLeft_eq_of_section m.i m.r m.retract hij

/-- A 1-morphism with cells that is an equivalence is cancelled from a related pair. -/
theorem Related.of_whiskerLeft {l : b ⟶ a} {h₀ : BraidFamily C.toTensorAssociator b}
    (ε : CellOver C.toTensorAssociator h₀ h l) (hl : Bicategory.IsEquivalence l) {η η' : f ⟶ g}
    (hη : Related (compCell ε γ) (compCell ε δ) x (l ◁ η) (l ◁ η')) : Related γ δ x η η' := by
  refine LegsComm.of_sqVPaste (σ := ε x) (SymBicatGeneral.isEquivalence_tensorHom
    C.toTensorAssociator hl ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩) ?_
  have key (F : M ⥤ᵖ M) (η : f ⟶ g) : ((F.mapComp l f).inv ≫ F.map₂ (l ◁ η)) ≫
      (F.mapComp l g).hom = F.map l ◁ F.map₂ η := by simp [Pseudofunctor.map₂_whisker_left]
  exact (congrArg₂ (LegsComm _ _) (key (tensorRightBy C.toTensorAssociator x) η)
    (key (tensorLeftBy C.toTensorAssociator x) η')).mp
      (((LegsComm.inv (rightComp l f x) (leftComp x l f) (legsComm_compCell ε γ x)).comp hη).comp
        (legsComm_compCell ε δ x))

end FarTopology.Fusion

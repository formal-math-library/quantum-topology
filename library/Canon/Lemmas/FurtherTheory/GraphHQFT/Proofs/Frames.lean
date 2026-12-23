/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.MovedVector
import Canon.Lemmas.FurtherTheory.GraphHQFT.RowMove
import Canon.Lemmas.FurtherTheory.GraphHQFT.ToFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.TwoFrames

/-!
# Fillings given by two systems of tracks of one colouring

## Main results

* `FurtherTheory.GraphHQFT.MappedGraph.isMoved`: if the colours and morphisms of a colouring are
  those of two systems of tracks, then the colourings of the graph with its arcs named by the inputs
  are the same up to the choice of the tracks.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT (moveLabel rowMoveIso)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : MappedGraph X x}
  {τ τ' : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {U U' : Fin P.graph.arcs → C}

namespace MappedGraph

open GGraph (elem degree leg)

/-- The element between two tracks of equal arcs. -/
theorem quot_congr {r r' : Fin P.graph.arcs} (e : r' = r) :
    quot φ (τ' r') (τ r') = quot φ (τ' r) (τ r) := by
  subst e
  rfl

/-- The labels of an arc of a coupon along two systems of tracks. -/
theorem quot_move {c : Fin P.graph.coupons}
    (σ σ' : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) (top : Bool)
    (i : Fin (P.graph.legs c top).length) :
    quot φ (imageLeg σ' top i) (τ' _) *
        quot φ (τ' ((P.graph.legs c top).get i).1) (τ ((P.graph.legs c top).get i).1) =
      quot φ σ' σ * quot φ (imageLeg σ top i) (τ _) :=
  (quot_mul φ _ _ _).trans (quot_imageLeg rfl top i).symm

variable {u : Precolouring S φ P.toGGraph} (f : u.Frame τ U) (f' : u.Frame τ' U')

theorem legMoveIso_hom {c : Fin P.graph.coupons}
    (σ σ' : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) {s : G}
    (hs : quot φ σ' σ = s) (top : Bool) (i : Fin (P.graph.legs c top).length)
    (hg : quot φ (imageLeg σ' top i) (τ' _) * quot φ (τ' _) (τ _) =
      s * quot φ (imageLeg σ top i) (τ _)) :
    (f.legMoveIso f' σ σ' hs top i).hom ≫ (S.action.γ s _).hom.app _ =
      (gaugeIso S hg (f.moveIso f' _)).hom := by
  have key : ∀ {a b c d e : G} (h₁ : a * b = e) (h₂ : c * d = e) (h : a * b = c * d) {Y Z : C}
      (κ : Y ≅ (S.action.F b).obj Z),
      (S.action.compIso h₁ (Iso.refl _) κ ≪≫ S.action.splitIso h₂ _).hom ≫
        (S.action.γ c d).hom.app Z = (gaugeIso S h κ).hom := by
    rintro a b c d _ h₁ rfl h Y Z κ
    simp [GroupAction.compIso, transIso, GroupAction.mulIso, GroupAction.splitIso, gaugeIso,
      GroupAction.congrIso]
  exact key _ _ hg _

variable [RightRigidCategory C]

theorem signedIso_move {ε : Bool} (hε : ε = true) {r r' : Fin P.graph.arcs} (e : r' = r)
    {g g' s : G} (h' : signed ε ((S.action.F g').obj (U' r)) = (S.action.F g').obj (U' r'))
    (h : signed ε ((S.action.F g).obj (U r)) = (S.action.F g).obj (U r'))
    (hg : g' * quot φ (τ' r') (τ r') = s * g) (hg₀ : g' * quot φ (τ' r) (τ r) = s * g)
    (θ : (S.action.F g').obj (U' r) ≅ (S.action.F s).obj ((S.action.F g).obj (U r)))
    (hθ : θ.hom ≫ (S.action.γ s g).hom.app (U r) = (gaugeIso S hg₀ (f.moveIso f' r)).hom) :
    (eqToIso h').hom ≫ (gaugeIso S hg (f.moveIso f' r')).hom =
      (signedIso _ θ rfl).hom ≫ (S.action.F s).map (eqToIso h).hom ≫
        (S.action.γ s g).hom.app (U r') := by
  subst hε e
  have key : ∀ {A B D : C} (θ : A ⟶ (S.action.F s).obj B) (δ : (S.action.F s).obj B ⟶ D)
      (κ : A ⟶ D), θ ≫ δ = κ → 𝟙 A ≫ κ = θ ≫ (S.action.F s).map (𝟙 B) ≫ δ := by
    rintro A B D θ δ _ rfl
    simp
  exact key _ _ _ hθ

end MappedGraph

variable [RightRigidCategory C] {u : Colouring S φ P.toGGraph}
  {σ σ' : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}
  {A A' : ∀ r, Path x (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  {T T' : ∀ c, Path x (P.map (P.graph.copy (.inr c)))}

open MappedGraph in
/-- **Two systems of tracks of one colouring give colourings that differ by their tracks.** -/
theorem Colouring.Frame.isMoved (f : u.Frame τ U σ m) (f' : u.Frame τ' U' σ' m')
    (hP : P.graph.IsUpright) (hA : ∀ r, .mk (A r) = (τ r).trans (.mk (startPath r)))
    (hA' : ∀ r, .mk (A' r) = (τ' r).trans (.mk (startPath r))) (hT : ∀ c, .mk (T c) = σ c)
    (hT' : ∀ c, .mk (T' c) = σ' c)
    (hU : ∀ r, S.grading.component (imageDegree φ (τ r)) (U r))
    (hU' : ∀ r, S.grading.component (imageDegree φ (τ' r)) (U' r)) :
    IsMoved (colouringByInputs hP hA hT φ hU m) (colouringByInputs hP hA' hT' φ hU' m')
      (fun a => quot φ (τ' (hP.legEquiv false a)) (τ (hP.legEquiv false a)))
      (fun c => quot φ (σ' c) (σ c)) (fun a => f.moveIso f'.toFrame (hP.legEquiv false a)) where
  arc_eq a := by
    have key : ∀ {y : X} {A A' : Path x y} {α α' : Path.Homotopic.Quotient x y}, .mk A = α →
        .mk A' = α' → φ (FundamentalGroup.Concat.mk (A'.trans A.symm)) = quot φ α' α := by
      rintro y A A' _ _ rfl rfl
      rfl
    exact (key (hA _) (hA' _)).trans (quot_trans φ _ _ _)
  coupon_eq c := by
    have key : ∀ {y : X} {A A' : Path x y} {α α' : Path.Homotopic.Quotient x y}, .mk A = α →
        .mk A' = α' → φ (FundamentalGroup.Concat.mk (A'.trans A.symm)) = quot φ α' α := by
      rintro y A A' _ _ rfl rfl
      rfl
    exact key (hT c) (hT' c)
  hom_eq c := by
    let b : hP.byInputs.Arc → G := fun a =>
      quot φ (τ' (hP.legEquiv false a)) (τ (hP.legEquiv false a))
    let κ := fun a : hP.byInputs.Arc => f.moveIso f'.toFrame (hP.legEquiv false a)
    have hi : ∀ i : Fin (P.graph.legs c false).length,
        quot φ (imageLeg (σ' c) false i) (τ' _) * b ⟨c, i⟩ =
          quot φ (σ' c) (σ c) * quot φ (imageLeg (σ c) false i) (τ _) :=
      fun i => quot_move (σ c) (σ' c) false i
    have ho : ∀ j : Fin (P.graph.legs c false).length,
        quot φ (imageLeg (σ' c) true (j.cast (hP.2 c).1.symm)) (τ' _) *
            b (hP.byInputs.perm.symm ⟨c, j⟩) =
          quot φ (σ' c) (σ c) *
            quot φ (imageLeg (σ c) true (j.cast (hP.2 c).1.symm)) (τ _) := fun j =>
      (congrArg (_ * ·) (quot_congr (φ := φ) (τ := τ) (τ' := τ')
        (hP.legEquiv_false_perm_symm c (j.cast (hP.2 c).1.symm)))).trans
          (quot_move (σ c) (σ' c) true (j.cast (hP.2 c).1.symm))
    have hε : ∀ top (i : Fin (P.graph.legs c top).length),
        (((P.graph.legs c top).get i).2 != top) = true := fun top i => by
      rw [hP.end_eq (List.get_mem (P.graph.legs c top) i)]
      cases top <;> rfl
    have hm := fun top i => quot_move (φ := φ) (τ := τ) (τ' := τ') (σ c) (σ' c) top i
    refine ⟨ofFn_move hi, ofFn_move ho, movedHom_conj S κ _ _ _ _ _ _ ?_ ?_
      (f.comp_baseMoveIso f' c rfl)⟩
    · refine rowIso_move (b := b) S κ rfl hi _ _ _ _ fun i => ?_
      exact signedIso_move f.toFrame f'.toFrame (hε false i) rfl _ _ (hi i) (hm false i) _
        (legMoveIso_hom _ _ _ _ rfl _ _ _)
    · refine rowIso_move (b := b) S κ (hP.2 c).1 ho _ _ _ _ fun i => ?_
      exact signedIso_move f.toFrame f'.toFrame (hε true i) (hP.legEquiv_false_perm_symm c i) _ _
        (ho (i.cast (hP.2 c).1)) (hm true i) _ (legMoveIso_hom _ _ _ _ rfl _ _ _)

end FurtherTheory.GraphHQFT

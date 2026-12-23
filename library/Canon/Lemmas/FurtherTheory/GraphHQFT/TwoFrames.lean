/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingOfSystem

/-!
# A colouring read along two systems of tracks

If the colours and morphisms of a colouring are those of two systems of tracks, then the colours of
one system are those of the other moved by the elements by which the tracks differ, and the
morphisms correspond.

## Main definitions

* `FurtherTheory.GraphHQFT.Precolouring.Frame.moveIso`: the comparison of the colours.
* `FurtherTheory.GraphHQFT.Precolouring.Frame.baseMoveIso`: the comparison of the objects of the
  bases of the coupons.

## Main results

* `FurtherTheory.GraphHQFT.Colouring.Frame.comp_baseMoveIso`: the comparison of the morphisms.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {P : MappedGraph X x} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {τ τ' : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {U U' : Fin P.graph.arcs → C}

theorem MappedGraph.quot_imageLeg {c : Fin P.graph.coupons}
    {σ σ' : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))} {s : G}
    (hs : quot φ σ' σ = s) (top : Bool) (i : Fin (P.graph.legs c top).length) :
    s * quot φ (imageLeg σ top i) (τ _) = quot φ (imageLeg σ' top i) (τ _) := by
  rw [← hs, imageLeg, imageLeg, ← quot_trans φ σ' σ
    ((Path.Homotopic.Quotient.mk (P.graph.legPath c top i)).map P.map), quot_mul]

namespace Precolouring.Frame

variable {u : Precolouring S φ P.toGGraph} (f : u.Frame τ U) (f' : u.Frame τ' U')

/-- The colours along two systems of tracks. -/
def moveIso (r : Fin P.graph.arcs) : U' r ≅ (S.action.F (quot φ (τ' r) (τ r))).obj (U r) :=
  let γ := (P.exists_track (.inl r)).choose_spec.some
  S.action.leftDivIso (quot_mul φ (MappedGraph.image γ) (τ' r) (τ r)) (f'.iso γ _ rfl)
    (f.iso γ _ rfl)

/-- The comparison of the colours can be read along any track. -/
theorem compIso_moveIso {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) {a b : G}
    (ha : quot φ (MappedGraph.image γ) (τ' r) = a) (hb : quot φ (MappedGraph.image γ) (τ r) = b)
    (h : a * quot φ (τ' r) (τ r) = b) :
    S.action.compIso h (f'.iso γ a ha) (f.moveIso f' r) = f.iso γ b hb := by
  let δ := (P.exists_track (.inl r)).choose_spec.some
  have h₁ := S.action.compIso_leftDivIso (quot_mul φ (MappedGraph.image δ) (τ' r) (τ r))
    (f'.iso δ _ rfl) (f.iso δ _ rfl)
  have h₂ := f'.compIso_iso (γ.trans δ.symm) δ γ (MappedGraph.trans_symm_trans _ _) _ _ a rfl rfl ha
    (by rw [← ha, MappedGraph.elem_mul_quot, MappedGraph.trans_symm_trans])
  have h₃ := f.compIso_iso (γ.trans δ.symm) δ γ (MappedGraph.trans_symm_trans _ _) _ _ b rfl rfl hb
    (by rw [← hb, MappedGraph.elem_mul_quot, MappedGraph.trans_symm_trans])
  rw [← h₂, ← h₃, ← h₁]
  exact S.action.compIso_assoc _ _ _ _ _ _ _

variable {c : Fin P.graph.coupons}
  (σ σ' : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) {s : G} (hs : quot φ σ' σ = s)
  (top : Bool)

/-- The colours of an arc of a coupon along two systems of tracks. -/
def legMoveIso (i : Fin (P.graph.legs c top).length) :
    (S.action.F (quot φ (MappedGraph.imageLeg σ' top i) (τ' _))).obj
        (U' ((P.graph.legs c top).get i).1) ≅ (S.action.F s).obj
      ((S.action.F (quot φ (MappedGraph.imageLeg σ top i) (τ _))).obj
        (U ((P.graph.legs c top).get i).1)) :=
  S.action.compIso (quot_mul φ _ (τ' _) (τ _)) (Iso.refl _) (f.moveIso f' _) ≪≫
    S.action.splitIso (MappedGraph.quot_imageLeg hs top i) _

theorem compIso_legMoveIso_refl (i : Fin (P.graph.legs c top).length) :
    S.action.compIso (MappedGraph.quot_imageLeg hs top i) (f.legMoveIso f' σ σ' hs top i)
        (Iso.refl _) =
      S.action.compIso (quot_mul φ _ (τ' _) (τ _)) (Iso.refl _) (f.moveIso f' _) := by
  ext
  simp [legMoveIso, GroupAction.compIso, transIso, GroupAction.splitIso]

theorem compIso_legMoveIso {p : P.Point} (γ : P.Track p (.inr c)) {a b : G}
    (ha : quot φ (MappedGraph.image γ) σ' = a) (hb : quot φ (MappedGraph.image γ) σ = b)
    (h : a * s = b)
    (i : Fin (P.graph.legs c top).length) :
    S.action.compIso h (f'.leg σ' γ a ha top i) (f.legMoveIso f' σ σ' hs top i) =
      f.leg σ γ b hb top i := by
  have h₁ : b * quot φ (MappedGraph.imageLeg σ top i) (τ _) =
      quot φ (MappedGraph.image (GGraph.leg γ top i)) (τ _) := by
    rw [← hb, MappedGraph.quot_leg]
  have h₂ : a * quot φ (MappedGraph.imageLeg σ' top i) (τ' _) =
      quot φ (MappedGraph.image (GGraph.leg γ top i)) (τ' _) := by
    rw [← ha, MappedGraph.quot_leg]
  refine S.action.compIso_left_inj h₁ (Iso.refl _) ?_
  rw [S.action.compIso_assoc _ _ _ h h₁ (MappedGraph.quot_imageLeg hs top i)
      (by rw [← ha, MappedGraph.quot_leg]), compIso_legMoveIso_refl, f.compIso_leg_refl,
    ← S.action.compIso_assoc _ _ _ h₂ (quot_mul φ _ _ _), f'.compIso_leg_refl]
  exact f.compIso_moveIso f' _ _ _ _

variable [RightRigidCategory C]

/-- The objects of a base of a coupon along two systems of tracks. -/
def baseMoveIso : systemObj φ S τ' U' σ' top ≅ (S.action.F s).obj (systemObj φ S τ U σ top) :=
  tensorIso _ rfl fun i => signedIso _ (f.legMoveIso f' σ σ' hs top i) rfl

theorem compIso_baseMoveIso {p : P.Point} (γ : P.Track p (.inr c)) {a b : G}
    (ha : quot φ (MappedGraph.image γ) σ' = a) (hb : quot φ (MappedGraph.image γ) σ = b)
    (h : a * s = b) :
    S.action.compIso h (f'.baseIso σ' γ a ha top) (f.baseMoveIso f' σ σ' hs top) =
      f.baseIso σ γ b hb top := by
  refine (tensorIso_transIso (S.action.mulIso h) rfl rfl rfl _ _).symm.trans ?_
  refine congrArg (tensorIso _ rfl) (funext fun i => ?_)
  rw [← f.compIso_legMoveIso f' σ σ' hs top γ ha hb h i]
  exact (signedIso_transIso (S.action.mulIso h) _ _ rfl rfl rfl).symm

end Precolouring.Frame

variable [RightRigidCategory C] {u : Colouring S φ P.toGGraph}
  {σ σ' : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}

/-- **The morphisms of the coupons along two systems of tracks correspond.** -/
theorem Colouring.Frame.comp_baseMoveIso (f : u.Frame τ U σ m) (f' : u.Frame τ' U' σ' m')
    (c : Fin P.graph.coupons) {s : G} (hs : quot φ (σ' c) (σ c) = s) :
    m' c ≫ (f.baseMoveIso f'.toFrame (σ c) (σ' c) hs true).hom =
      (f.baseMoveIso f'.toFrame (σ c) (σ' c) hs false).hom ≫ (S.action.F s).map (m c) := by
  let γ := (P.exists_track (.inr c)).choose_spec.some
  have h : quot φ (MappedGraph.image γ) (σ' c) * s = quot φ (MappedGraph.image γ) (σ c) := by
    rw [← hs, quot_mul]
  refine S.action.hom_comp_eq h (f'.hom_eq γ _ rfl) ?_
  rw [f.compIso_baseMoveIso f'.toFrame _ _ hs _ γ rfl rfl h,
    f.compIso_baseMoveIso f'.toFrame _ _ hs _ γ rfl rfl h]
  exact f.hom_eq γ _ rfl

end FurtherTheory.GraphHQFT

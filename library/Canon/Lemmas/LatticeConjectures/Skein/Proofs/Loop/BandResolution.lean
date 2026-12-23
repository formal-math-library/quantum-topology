/-
The caps of a band resolved into junctions.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandEnds

/-!
# The caps of a band resolved

In the bent box of an edge the lanes of the loop and the edge itself are caps. Their value is the
sum over the junctions on the edge of the cap of the new label after the maps at the two ends,
the edge being directed from its tail.

## Main results

* `LatticeConjectures.Skein.twistedEvaluation_eq_evaluation`: the cap of a colour along an edge.
* `LatticeConjectures.Skein.ThickGraph.exists_bandCaps`: the caps of the lanes of an edge.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Modular (netBundle pointObj)
open scoped Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

/-- The cap of a colour directed along an edge, as the pairing of its letters. -/
theorem twistedEvaluation_eq_evaluation {C : Type w} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X : C) {d : Bool} (hd : d = true) :
    ∃ ha : (X, d) = (X, !(!d)),
      (eqToHom (congrArg TangleB.RibbonCat.signedObj ha) ▷
          TangleB.RibbonCat.signedObj (X, !d)) ≫ (letterPairing θ (X, !d)).evaluation' =
        (eqToHom (by subst hd; rfl : TangleB.RibbonCat.signedObj (X, d) = X) ⊗ₘ
            eqToHom (by subst hd; rfl : TangleB.RibbonCat.signedObj (X, !d) = Xᘁ)) ≫
          ModifiedTrace.twistedEvaluation θ X := by
  subst hd
  refine ⟨rfl, ?_⟩
  have key : ∀ {A A' P : C} (h : A = A) (h' : A' = A') (f : A ⊗ A' ⟶ P),
      f = (eqToHom h ⊗ₘ eqToHom h') ≫ f := by
    intros
    simp
  simp only [eqToHom_refl, id_whiskerRight, Category.id_comp]
  exact key _ _ (ModifiedTrace.twistedEvaluation θ X)

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F P : Type*}
  [Fintype E] [DecidableEq P] {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}} {c : (x : E ⊕ V) → T.SiteBasis Γ x}
  {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [Linear ℂ C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [Limits.HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C}

namespace ThickGraph

variable (G : ThickGraph Γ) (S : M → C) (L : PlaquetteCurves Γ P) (p : P) (s : M)
  (htail : G.tail = b.1) {σ : Splittings B θ S} (ν : σ.Vacuum)
  (pe : ∀ q, (realFunctor T S).obj (pointObj T q) ≅ pointColour S q)
include htail

omit [Fintype E] in
/-- The edges are directed from their tails. -/
theorem alongBranching_eq_true (e : E) : G.alongBranching b.1 e = true := by
  simp [alongBranching, htail]

/-- **The caps of the lanes of an edge resolved.** The lanes are one diagram of caps in the bent
box. Its value is the sum over the junctions on the edge of the cap of the new label, directed
from the tail, after the maps at the two ends. -/
theorem exists_bandCaps (hθ : TensorCat.IsRibbon θ) {Bd : BendProfile} {e : E}
    (hBd : Bd.HasLanes (G.bandU L p e)) :
    ∃ Ξ₀ : Diagram
        (boundary (bandRow (G.bandColour L p (S s) true (G.alongBranching b.1)
          (fun e => S (T.dartLabel Γ c (b.1 e))) e)))
        (boundary FreeMonoidalCategory.unit),
      Ξ₀.figure.map (Bd.bendBox G e) =
        (⨆ i, curveFigureOn (Icc (19 / 512) (493 / 512)) (G.lanePoint e (G.bandU L p e i))
          (G.laneFraming e (G.bandU L p e i))
          (outward (G.bandColour L p (S s) true (G.alongBranching b.1)
            (fun e => S (T.dartLabel Γ c (b.1 e))) e i).2)
          (G.bandColour L p (S s) true (G.alongBranching b.1)
            (fun e => S (T.dartLabel Γ c (b.1 e))) e i).1) ∧
      ∀ hA hA', Ξ₀.presentedVal hθ hA hA' = (rowEval _).hom ≫
        (∑ x : EdgeChoice b (netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e,
          (((G.tailMap S L p s htail ν pe x ≫
              eqToHom (congrArg (fun d => obj (FreeMonoidalCategory.of (S x.1, d)))
                (G.alongBranching_eq_true htail e).symm)) ≫
              eqToHom (signedObj_eq (S x.1, G.alongBranching b.1 e)).symm) ⊗ₘ
            ((G.headMap S L p s htail ν pe x ≫
              eqToHom (congrArg (fun d => obj (FreeMonoidalCategory.of (S x.1, !d)))
                (G.alongBranching_eq_true htail e).symm)) ≫
              eqToHom (signedObj_eq (S x.1, !G.alongBranching b.1 e)).symm)) ≫
            (eqToHom (congrArg (fun d => TangleB.RibbonCat.signedObj (S x.1, d))
                (G.alongBranching_eq_true htail e)) ⊗ₘ
              eqToHom (congrArg (fun d => TangleB.RibbonCat.signedObj (S x.1, !d))
                (G.alongBranching_eq_true htail e))) ≫
              ModifiedTrace.twistedEvaluation θ (S x.1)) ≫
          (rowEval FreeMonoidalCategory.unit).inv := by
  obtain ⟨Ξ₀, hfig, hval⟩ := Bd.exists_capsDiagram_word G hθ (G.strictAnti_bandU e) hBd
    (G.bandColour L p (S s) true (G.alongBranching b.1) (fun e => S (T.dartLabel Γ c (b.1 e))) e) e
  refine ⟨Ξ₀, hfig, fun hA hA' => ?_⟩
  rw [hval hA hA' S (pt' := id) (σ' := Modular.opposite) (fun _ => rfl) _
    (G.ofFn_bandColour_laneWord S L p s htail e)]
  refine congrArg (fun f => CategoryStruct.comp _ (CategoryStruct.comp f _))
    ((G.rowPoints_nestedEval_eq_sum S L p s htail ν pe hθ.1 e).trans
      (Finset.sum_congr rfl fun x _ => ?_))
  have key : ∀ {A A' X X' Y Y' Z Z' P : C} (f : A ⟶ X) (f' : A' ⟶ X') (h₁ : X = Y) (h₂ : Y = Z)
      (h₃ : Z = X) (h₁' : X' = Y') (h₂' : Y' = Z') (h₃' : Z' = X') (g : X ⊗ X' ⟶ P),
      (f ⊗ₘ f') ≫ g = (((f ≫ eqToHom h₁) ≫ eqToHom h₂) ⊗ₘ ((f' ≫ eqToHom h₁') ≫ eqToHom h₂')) ≫
        (eqToHom h₃ ⊗ₘ eqToHom h₃') ≫ g := by
    rintro A A' X X' _ _ _ _ P f f' rfl rfl h₃ rfl rfl h₃' g
    simp
  exact key _ _ _ _ _ _ _ _ _

end ThickGraph

end LatticeConjectures.Skein

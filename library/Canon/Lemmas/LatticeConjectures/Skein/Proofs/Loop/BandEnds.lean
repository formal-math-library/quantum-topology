/-
The maps at the two ends of a band for a choice of a junction.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandLines
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.EdgeSum
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateGraphs

/-!
# The maps at the two ends of a band

Along the branching the lanes of an edge show, from left to right at the tail, the strings of the
bottom sheet, those of the top sheet and the old label. A junction of these strings beside the
label gives a map from the lanes at each end to the new label, and the nested caps of the lanes
are the sum over the junctions of the cap of the new label after the two maps.

## Main definitions

* `LatticeConjectures.Skein.laneWord`: the points that the lanes of an edge show at the tail.
* `LatticeConjectures.Skein.ThickGraph.tailMap`, `LatticeConjectures.Skein.ThickGraph.headMap`:
  the maps at the two ends of a band for a junction.
* `LatticeConjectures.Skein.ThickGraph.choiceTail`,
  `LatticeConjectures.Skein.ThickGraph.choiceHead`: the same for a choice on every edge.

## Main results

* `LatticeConjectures.Skein.ThickGraph.ofFn_bandColour_laneWord`: the lanes show these points.
* `LatticeConjectures.Skein.ThickGraph.rowPoints_nestedEval_eq_sum`: the caps of a band resolved.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonDiagramB
open LatticeConjectures.Modular

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype D] [DecidableEq D] {V E F P : Type*} [DecidableEq P]
  {Γ : CombinatorialMapB D V E F}

/-- The points that the lanes of an edge show from left to right at its tail: the strings of the
curve of colour `s` in the bottom sheet, those in the top sheet and the label. -/
abbrev laneWord (L : PlaquetteCurves Γ P) (p : P) (dir : E → D) (s : M) (a : M) (e : E) :
    List (M × Bool) :=
  (bundleWord L (fun q => decide (q = p)) dir e false).map (pointLabel L fun _ => s) ++
    ((bundleWord L (fun q => decide (q = p)) dir e true).map (pointLabel L fun _ => s) ++
      [(a, true)])

namespace ThickGraph

variable (G : ThickGraph Γ) [Fintype M] [DecidableEq M] {T : FusionTheory M} [Fintype E]
  {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (S : M → C)
  (L : PlaquetteCurves Γ P) (p : P) (s : M) {b : {dir : E → D // Γ.IsBranching dir}}
  {c : (x : E ⊕ V) → T.SiteBasis Γ x} (htail : G.tail = b.1)
include htail

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The lanes of an edge show the points of its word.** -/
theorem ofFn_bandColour_laneWord (e : E) :
    List.ofFn (G.bandColour L p (S s) true (G.alongBranching b.1)
        (fun e => S (T.dartLabel Γ c (b.1 e))) e) =
      (laneWord L p b.1 s (T.dartLabel Γ c (b.1 e)) e).map fun q => (S q.1, q.2) := by
  rw [ofFn_bandColour (G := G) htail]
  simp [laneWord, pointLabel, alongBranching, htail, List.map_map, Function.comp_def]

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [Limits.HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C}
  {σ : Splittings B θ S} (ν : σ.Vacuum)
  (pe : ∀ q, (realFunctor T S).obj (pointObj T q) ≅ pointColour S q)

/-- **The map at the tail of a band**: the lanes read as the strings beside the label, in a
junction. -/
def tailMap {e : E}
    (x : EdgeChoice b (netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e) :
    obj (listRow (List.ofFn (G.bandColour L p (S s) true (G.alongBranching b.1)
        (fun e => S (T.dartLabel Γ c (b.1 e))) e))) ⟶
      obj (FreeMonoidalCategory.of (S x.1, true)) :=
  (rowPoints S (pt := id) (w := laneWord L p b.1 s (T.dartLabel Γ c (b.1 e)) e)
      ((ends_listRow _).trans (G.ofFn_bandColour_laneWord S L p s htail e))).hom ≫
    (tailWindow S (pt' := id) (pt := pointLabel L fun _ => s)
      (w := bundleWord L (fun q => decide (q = p)) b.1 e)
      (List.map_id _) (List.map_id _) rfl).hom ≫
    ν.legEnd pe (bundleWord L (fun q => decide (q = p)) b.1 e) x.2

/-- **The map at the head of a band**: the lanes read as the dual label beside the strings, in a
junction. -/
def headMap {e : E}
    (x : EdgeChoice b (netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e) :
    obj (listRow (List.ofFn fun j => ((G.bandColour L p (S s) true (G.alongBranching b.1)
          (fun e => S (T.dartLabel Γ c (b.1 e))) e j.rev).1,
        !(G.bandColour L p (S s) true (G.alongBranching b.1)
          (fun e => S (T.dartLabel Γ c (b.1 e))) e j.rev).2))) ⟶
      obj (FreeMonoidalCategory.of (S x.1, false)) :=
  (rowPoints S (pt := id)
      (w := ((laneWord L p b.1 s (T.dartLabel Γ c (b.1 e)) e).map opposite).reverse)
      (ends_rev_row (σ := opposite) (pt := id) (fun _ => rfl)
        (G.ofFn_bandColour_laneWord S L p s htail e))).hom ≫
    (headWindow S (pointLabel_joinPoint (L := L) fun _ => s) (pt' := id) (σ' := opposite)
      (fun _ => rfl)
      (w := bundleWord L (fun q => decide (q = p)) b.1 e) (List.map_id _) (List.map_id _) rfl).hom ≫
    ν.rootEnd pe (pointLabel_joinPoint (L := L) fun _ => s)
      (bundleWord L (fun q => decide (q = p)) b.1 e) x.2

/-- The maps at the tails of the bands for a choice on every edge. -/
def choiceTail (k : ∀ e, EdgeChoice b (netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e)
    (e : E) :
    obj (listRow (List.ofFn (G.bandColour L p (S s) true (G.alongBranching b.1)
        (fun e => S (T.dartLabel Γ c (b.1 e))) e))) ⟶
      obj (FreeMonoidalCategory.of (S (k e).1, G.alongBranching b.1 e)) :=
  G.tailMap S L p s htail ν pe (k e) ≫ eqToHom (by simp [alongBranching, htail])

/-- The maps at the heads of the bands for a choice on every edge. -/
def choiceHead (k : ∀ e, EdgeChoice b (netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e)
    (e : E) :
    obj (listRow (List.ofFn fun j => ((G.bandColour L p (S s) true (G.alongBranching b.1)
          (fun e => S (T.dartLabel Γ c (b.1 e))) e j.rev).1,
        !(G.bandColour L p (S s) true (G.alongBranching b.1)
          (fun e => S (T.dartLabel Γ c (b.1 e))) e j.rev).2))) ⟶
      obj (FreeMonoidalCategory.of (S (k e).1, !G.alongBranching b.1 e)) :=
  G.headMap S L p s htail ν pe (k e) ≫ eqToHom (by simp [alongBranching, htail])

/-- **The caps of a band resolved**: the nested caps of its lanes are the sum over the junctions of
the cap of the new label after the maps at the two ends. -/
theorem rowPoints_nestedEval_eq_sum (hθ : TensorCat.IsTwist θ) (e : E) :
    ((rowPoints S (pt := id) (w := laneWord L p b.1 s (T.dartLabel Γ c (b.1 e)) e)
          ((ends_listRow _).trans (G.ofFn_bandColour_laneWord S L p s htail e))).hom ⊗ₘ
        (rowPoints S (pt := id)
          (w := ((laneWord L p b.1 s (T.dartLabel Γ c (b.1 e)) e).map opposite).reverse)
          (ends_rev_row (σ := opposite) (pt := id) (fun _ => rfl)
            (G.ofFn_bandColour_laneWord S L p s htail e))).hom) ≫
        nestedEval (pointCap θ S) (pt := id) (σ := opposite) (fun _ => rfl)
          (laneWord L p b.1 s (T.dartLabel Γ c (b.1 e)) e) [] =
      ∑ x : EdgeChoice b (netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e,
        (G.tailMap S L p s htail ν pe x ⊗ₘ G.headMap S L p s htail ν pe x) ≫
          ModifiedTrace.twistedEvaluation θ (S x.1) := by
  refine (congrArg (_ ≫ ·) (nestedEval_eq_sum_edgeChoice ν pe L (fun q => decide (q = p)) b.1
    (fun _ => s) b c hθ e (pt' := id) (σ' := opposite) (fun _ => rfl) (List.map_id _)
    (List.map_id _) rfl)).trans ((Preadditive.comp_sum ..).trans ?_)
  exact Finset.sum_congr rfl fun x _ => tensorHom_comp_tensorHom_assoc _ _ _ _ _

end ThickGraph

end LatticeConjectures.Skein

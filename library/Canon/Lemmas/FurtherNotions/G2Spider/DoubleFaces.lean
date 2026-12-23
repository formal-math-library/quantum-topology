/-
Faces of G2 webs with double legs.
-/
import Canon.Lemmas.FurtherNotions.G2Spider.Joins

/-!
# Faces of G2 webs with double legs

The values of the faces with single sides and double legs whose exterior angles add up to less than
a full turn, up to cyclic order of the legs.  A corner with a double leg is a multiple of two
corners with single legs that are joined, so they follow from the values of the faces with single
legs.

## Main definitions

* `FurtherNotions.G2Spider.faceHom`: the morphism of a face.

## Main results

* `FurtherNotions.G2Spider.faceHom_double`, `FurtherNotions.G2Spider.faceHom_single_double`,
  `FurtherNotions.G2Spider.faceHom_two_single_double`,
  `FurtherNotions.G2Spider.faceHom_three_single_double`: faces with one double leg.
* `FurtherNotions.G2Spider.faceHom_two_double`, `FurtherNotions.G2Spider.faceHom_single_two_double`: faces
  with two double legs.
-/

universe u

open CategoryTheory PresentedBicategory

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature Skein.PlanarWebCategory
open FurtherTheory.G2Spider (sliceDiagram_eq Inverses spiderInclusion)
open Skein.G2Layers (fork join hPiece exec exec_append_some exec_shift)

variable {K : Type u} [CommRing K] {v : Kˣ}

/-! ### The five-sided face -/

/-- Turning respects equations between combinations with five legs. -/
theorem rotated_congr {m n : singleSignature.Diagram K}
    (h : DiagEq (singleRelations v) [] (strands 5) m n) :
    DiagEq (singleRelations v) [] (strands 5) (rotated 5 m) (rotated 5 n) :=
  ((DiagEq.refl (rel := singleRelations v) (ι_mem_cells (k := K)
    (l := ([], (.cup () : singleSignature.Piece), [])) ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩)).mul
      ((h.whisk (strands 1) (strands 1)).cast rfl rfl)).mul
    (DiagEq.refl (ι_mem_cells (k := K) (l := ([], (.cap () : singleSignature.Piece), strands 5))
      ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩))

/-- Turning a list of slices with five legs. -/
theorem rotated_sliceDiagram {l : List G2Layers.Layer} (h : exec 0 l = some 5) :
    rotated 5 (sliceDiagram 0 l : singleSignature.Diagram K) =
      sliceDiagram 0 ((0, .cup ()) :: PlanarWebSignature.shift 1 l ++ [(0, .cap ())]) := by
  rw [show (0, .cup ()) :: PlanarWebSignature.shift 1 l ++ [(0, .cap ())] =
      [(0, .cup ())] ++ PlanarWebSignature.shift 1 l ++ [(0, .cap ())] from rfl,
    sliceDiagram_append (n := 0) (m := 7) (exec_append_some (m := 2) rfl (exec_shift h 1 1)),
    sliceDiagram_append (n := 0) (m := 2) rfl, ← whisk_sliceDiagram h 1 1]
  simp [rotated, sliceDiagram, layerProd, layersOf, layer]
  rfl

/-- The five trees on five legs. -/
def treeForm : Fin 5 → List G2Layers.Layer :=
  ![(0, .vertex ()) :: fork 2 ++ fork 3,
    [(0, .cup ()), (1, .vertex ()), (0, .cap ()), (2, .vertex ()), (1, .cap ()), (3, .vertex ()),
      (2, .cap ())],
    (0, .vertex ()) :: fork 1 ++ fork 3,
    (0, .vertex ()) :: (2, .cup ()) :: hPiece 3,
    (0, .cup ()) :: (1, .vertex ()) :: hPiece 3]

/-- The five strands beside a vertex on five legs. -/
def arcForm : Fin 5 → List G2Layers.Layer :=
  ![(0, .cup ()) :: (2, .cup ()) :: fork 3, [(0, .cup ()), (1, .vertex ())],
    [(0, .vertex ()), (3, .cup ())], [(0, .vertex ()), (2, .cup ())],
    (0, .cup ()) :: (1, .cup ()) :: fork 3]

/-- The turned trees and strands beside vertices. -/
theorem rotated_iterate_forms : ∀ i : Fin 5, DiagEq (singleRelations v) [] (strands 5)
    ((rotated 5)^[i] (layerProd K fiveTreeLayers - layerProd K strandVertexLayers))
    (sliceDiagram 0 (treeForm i) - sliceDiagram 0 (arcForm i)) := by
  have step : ∀ {m : singleSignature.Diagram K} {x y x' y' : List G2Layers.Layer}
      (os os' : List (ℕ × singleSignature.Instr)), exec 0 x = some 5 → exec 0 y = some 5 →
      execScript [] os ((0, .cup ()) :: PlanarWebSignature.shift 1 x ++ [(0, .cap ())]) =
        some x' →
      execScript [] os' ((0, .cup ()) :: PlanarWebSignature.shift 1 y ++ [(0, .cap ())]) =
        some y' →
      DiagEq (singleRelations v) [] (strands 5) m (sliceDiagram 0 x - sliceDiagram 0 y) →
      DiagEq (singleRelations v) [] (strands 5) (rotated 5 m)
        (sliceDiagram 0 x' - sliceDiagram 0 y') := by
    intro m x y x' y' os os' hx hy h h' e
    have hr : ∀ {z : List G2Layers.Layer}, exec 0 z = some 5 →
        exec 0 ((0, .cup ()) :: PlanarWebSignature.shift 1 z ++ [(0, .cap ())]) = some 5 :=
      fun hz => exec_append_some (m := 7) (exec_append_some (a := [(0, .cup ())]) (m := 2) rfl
        (exec_shift hz 1 1)) rfl
    have e' := rotated_congr e
    rw [show rotated 5 (sliceDiagram 0 x - sliceDiagram 0 y : singleSignature.Diagram K) =
      rotated 5 (sliceDiagram 0 x) - rotated 5 (sliceDiagram 0 y) by
        simp [rotated, map_sub, mul_sub, sub_mul], rotated_sliceDiagram hx,
      rotated_sliceDiagram hy] at e'
    exact e'.trans ((sliceDiagram_eq (n := 0) os h (hr hx)).sub
      (sliceDiagram_eq (n := 0) os' h' (hr hy)))
  have h₀ : DiagEq (singleRelations v) [] (strands 5)
      (layerProd K fiveTreeLayers - layerProd K strandVertexLayers)
      (sliceDiagram 0 (treeForm 0) - sliceDiagram 0 (arcForm 0)) :=
    (sliceDiagram_eq (n := 0) (x := slicesOf fiveTreeLayers) [(1, .bendLeft 2), (2, .fromRight),
      (3, .fromRight), (1, .untwist), (3, .bendLeft 3), (4, .fromRight), (5, .fromRight),
      (3, .untwist)] (by decide +kernel) rfl).sub
    (sliceDiagram_eq (n := 0) (x := slicesOf strandVertexLayers) [(2, .bendLeft 2), (1, .fromRight),
      (2, .bendLeft 3), (3, .fromRight), (4, .fromRight), (2, .untwist)] (by decide +kernel) rfl)
  have h₁ := step (x' := treeForm 1) (y' := arcForm 1)
    [(2, .twist ()), (4, .fromLeft), (3, .fromLeft), (2, .straightLeft), (4, .twist ()),
      (6, .fromLeft), (5, .fromLeft), (4, .straightLeft), (5, .fromRight), (4, .fromRight),
      (3, .fromRight), (2, .fromRight)]
    [(3, .twist ()), (5, .fromLeft), (4, .fromLeft), (3, .straightLeft), (2, .fromLeft),
      (3, .straightLeft), (2, .fromRight), (1, .straightRight)] rfl rfl
    (by decide +kernel) (by decide +kernel) h₀
  have h₂ := step (x' := treeForm 2) (y' := arcForm 2)
    [(1, .untwist), (5, .fromRight), (4, .fromRight), (3, .fromRight), (2, .fromRight),
      (0, .untwist), (1, .bendLeft 0), (2, .fromRight), (3, .fromRight), (1, .untwist),
      (0, .fromRight), (2, .fromRight), (1, .fromRight), (3, .fromRight), (2, .fromRight),
      (3, .bendLeft 3), (4, .fromRight), (5, .fromRight), (3, .untwist), (1, .bendLeft 1),
      (2, .fromRight), (3, .fromRight), (1, .untwist)]
    [(2, .fromRight), (1, .straightRight), (0, .fromRight)] rfl rfl
    (by decide +kernel) (by decide +kernel) h₁
  have h₃ := step (x' := treeForm 3) (y' := arcForm 3)
    [(5, .fromRight), (4, .fromRight), (3, .fromRight), (2, .fromRight), (0, .untwist),
      (0, .fromRight), (1, .bendLeft 2), (2, .fromRight), (3, .fromRight), (4, .fromRight),
      (5, .fromRight), (1, .untwist), (1, .fromRight), (2, .bendLeft 4), (3, .fromRight),
      (4, .fromRight), (2, .untwist), (2, .bendLeft 2), (1, .fromRight), (2, .bendLeft 3),
      (3, .fromRight), (4, .fromRight), (2, .untwist)] [(2, .fromRight), (0, .untwist)] rfl rfl
    (by decide +kernel) (by decide +kernel) h₂
  have h₄ := step (x' := treeForm 4) (y' := arcForm 4)
    [(7, .fromRight), (6, .fromRight), (5, .fromRight), (4, .fromRight), (3, .fromRight),
      (2, .fromRight), (0, .untwist), (2, .twist ()), (4, .fromLeft), (3, .fromLeft),
      (2, .straightLeft), (1, .fromLeft), (2, .straightLeft), (1, .bendLeft 0), (0, .fromRight),
      (1, .bendLeft 1), (2, .fromRight), (3, .fromRight), (4, .fromRight), (5, .fromRight),
      (6, .fromRight), (7, .fromRight), (1, .untwist), (1, .fromRight), (2, .fromRight),
      (3, .fromRight), (4, .bendLeft 4), (5, .fromRight), (6, .fromRight), (4, .untwist)]
    [(2, .fromRight), (0, .untwist), (1, .bendLeft 0), (0, .fromRight), (1, .bendLeft 1),
      (2, .fromRight), (3, .fromRight), (4, .fromRight), (1, .untwist), (1, .fromRight)] rfl rfl
    (by decide +kernel) (by decide +kernel) h₃
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

/-- The trees have five legs. -/
theorem exec_treeForm (i : Fin 5) : exec 0 (treeForm i) = some 5 := by
  fin_cases i <;> rfl

/-- The strands beside vertices have five legs. -/
theorem exec_arcForm (i : Fin 5) : exec 0 (arcForm i) = some 5 := by
  fin_cases i <;> rfl

/-- The face with five sides, drawn with its last two corners on a rung. -/
theorem sliceHom_pentagon :
    (sliceHom (treeForm 1 ++ hPiece 3) rfl : strandsObj v 0 ⟶ strandsObj v 5) =
      ∑ i, (sliceHom (treeForm i) (exec_treeForm i) - sliceHom (arcForm i) (exec_arcForm i)) := by
  have r := rotated_iterate_forms (K := K) (v := v)
  have e := diagEq_of_rel (rel := singleRelations v) (x := []) (y := strands 5) Relation.pentagon
    (prod_mem_cells (polygonLayers_isWeb 2)) (Submodule.sum_mem _ fun i hi =>
      (r ⟨i, Finset.mem_range.1 hi⟩).mem_left)
  have e₁ : DiagEq (singleRelations v) [] (strands 5) (sliceDiagram 0 (treeForm 1 ++ hPiece 3))
      (layerProd K (polygonLayers 3)) :=
    sliceDiagram_eq (n := 0) (y := slicesOf (polygonLayers 3)) [(7, .twist ()), (9, .fromLeft),
      (8, .fromLeft), (7, .straightLeft), (9, .twist ()), (11, .fromLeft), (10, .fromLeft),
      (9, .straightLeft), (0, .untwist), (8, .fromLeft), (7, .twist ()), (9, .fromLeft),
      (8, .fromLeft), (7, .straightLeft), (6, .fromLeft), (5, .fromLeft), (4, .fromLeft),
      (3, .fromLeft), (7, .fromLeft), (6, .fromLeft), (5, .fromLeft), (4, .fromLeft),
      (2, .fromLeft), (3, .fromLeft), (1, .fromLeft), (2, .fromLeft)] (by decide +kernel) rfl
  rw [Finset.sum_range, Fin.sum_univ_five] at e
  rw [Fin.sum_univ_five]
  exact (e₁.trans (e.trans (((((r 0).add (r 1)).add (r 2)).add (r 3)).add (r 4)))).mk_eq

/-! ### Faces with double legs -/

section Faces

variable {a b k : K}

open Strand

/-- The morphism of a face. -/
abbrev faceHom (v : Kˣ) (w : List Strand) : (⟨[]⟩ : G2.Spider v) ⟶ ⟨w⟩ :=
  ofSlices (faceRelations v) [] w (slicesOf (faceLayers w))

/-- Single strands with the last two of five joined. -/
abbrev joinedHom (v : Kˣ) (l : List G2Layers.Layer) :
    (⟨[]⟩ : G2.Spider v) ⟶ ⟨[single, single, single, double]⟩ :=
  ofSlices (faceRelations v) [] [single, single, single, double] (l.map singleSlice ++ joinSlices 3)

/-- Joining the last two of five single ends. -/
def joinLast (v : Kˣ) : (strandsObj v 0 ⟶ strandsObj v 5) →+
    ((⟨[]⟩ : G2.Spider v) ⟶ ⟨[single, single, single, double]⟩) :=
  (Preadditive.rightComp ((spiderInclusion v).obj (strandsObj v 0))
    (show (spiderInclusion v).obj (strandsObj v 5) ⟶ _ from
      ofSlices (faceRelations v) (singleWord (strands 5)) [single, single, single, double]
        (joinSlices 3))).comp (spiderInclusion v).mapAddHom

/-- Joining the last two of five single ends of slices. -/
theorem joinLast_sliceHom {l : List G2Layers.Layer} (hl : exec 0 l = some 5) :
    joinLast v (sliceHom l hl : strandsObj v 0 ⟶ strandsObj v 5) = joinedHom v l :=
  (congrArg (· ≫ ofSlices (faceRelations v) (singleWord (strands 5))
    [single, single, single, double] (joinSlices 3)) (spiderInclusion_sliceHom hl)).trans
      (ofSlices_append (rel := faceRelations v) (singleSlice_run hl)).symm

/-- A face with three single legs and a double one. -/
theorem faceHom_three_single_double (h : Inverses v a b k) :
    faceHom v [single, single, single, double] =
      joinedHom v (arcForm 1) + joinedHom v (arcForm 3) := by
  have e := ((joinLast_sliceHom (l := treeForm 1 ++ hPiece 3) rfl).symm.trans
    (congrArg (joinLast v) sliceHom_pentagon)).trans ((map_sum (joinLast v) _ _).trans
      (Finset.sum_congr rfl fun i _ => (map_sub (joinLast v) _ _).trans (congrArg₂ (· - ·)
        (joinLast_sliceHom (exec_treeForm i)) (joinLast_sliceHom (exec_arcForm i)))))
  rw [Fin.sum_univ_five] at e
  have fork₀ : ∀ {l : List G2Layers.Layer}, exec 0 l = some 4 → joinedHom v (l ++ fork 3) = 0 := by
    intro l hl
    have hr : run [] (l.map singleSlice) = some ([single, single, single] ++ [single] ++ []) :=
      singleSlice_run hl
    have t := ofSlices_inside_zero (t := [single, single, single, double]) (q := []) rfl
      (ofSlices_fork_join h) hr
    simpa [joinedHom, joinSlices, shift, singleSlice, fork] using t
  have rung : ∀ {l : List G2Layers.Layer}, exec 0 l = some 5 → joinedHom v (l ++ hPiece 3) =
      (1 - (power v 2 + 2 + power v (-2))) • joinedHom v l := by
    intro l hl
    have hr : run [] (l.map singleSlice) =
        some ([single, single, single] ++ [single, single] ++ []) := singleSlice_run hl
    have t := ofSlices_inside (t := [single, single, single, double]) (q := []) rfl rfl
      (ofSlices_rung_join h) hr
    simpa [joinedHom, joinSlices, shift, singleSlice, fork, hPiece, G2Layers.join] using t
  have a₂ : joinedHom v (arcForm 2) = 0 :=
    ofSlices_inside_zero (l := [single, single, single]) (r := []) (p := [(0, .vertex none)])
      (q := []) rfl (ofSlices_cup_join h) rfl
  have t₁ : faceHom v [single, single, single, double] = joinedHom v (treeForm 1) :=
    ofSlices_of_script [(7, .bendLeft 3), (8, .fromRight), (9, .fromRight), (7, .untwist)]
      (by decide +kernel)
  rw [rung (exec_treeForm 1), a₂,
    show treeForm 0 = ((0, .vertex ()) :: fork 2) ++ fork 3 from rfl, fork₀ rfl,
    show treeForm 2 = ((0, .vertex ()) :: fork 1) ++ fork 3 from rfl, fork₀ rfl,
    show treeForm 3 = arcForm 3 ++ hPiece 3 from rfl, rung rfl,
    show treeForm 4 = arcForm 1 ++ hPiece 3 from rfl, rung rfl,
    show arcForm 0 = [(0, .cup ()), (2, .cup ())] ++ fork 3 from rfl, fork₀ rfl,
    show arcForm 4 = [(0, .cup ()), (1, .cup ())] ++ fork 3 from rfl, fork₀ rfl, ← t₁] at e
  have solve : ∀ {M : Type u} [AddCommGroup M] [Module K M] {x y z : M} {c : K}, k * c = 1 →
      (1 - c) • x = 0 - 0 + (x - y) + (0 - 0) + ((1 - c) • z - z) + ((1 - c) • y - 0) →
        x = y + z := by
    intro M _ _ x y z c hc e
    have e₁ : c • x = c • (y + z) := by linear_combination (norm := module) (-1 : K) • e
    simpa [smul_smul, hc] using congrArg (k • ·) e₁
  exact solve h.norm e

/-- The morphism of the layers of a face. -/
theorem faceHom_eq (w : List Strand) : faceHom v w =
    homMk (layerProd K (faceLayers w)) (prod_mem_cells (faceLayers_isWeb w)) :=
  (ofSlices_eq (runs_slicesOf (faceLayers_isWeb w))).trans
    (homMk_congr (congrArg _ (layersOf_slicesOf (faceLayers_isWeb w))))

/-- A face with one side and a double leg vanishes. -/
theorem faceHom_double : faceHom v [double] = 0 :=
  (faceHom_eq _).trans (Hom₂.mk_eq_zero_iff.2
    (mem_ideal_of_mem (.inr FaceRelation.doubleMonogon) (prod_mem_cells (faceLayers_isWeb _))))

/-- A face with two double legs is a multiple of a double strand. -/
theorem faceHom_two_double : faceHom v [double, double] = (power v 2 + 2 + power v (-2)) •
    ofSlices (faceRelations v) [] [double, double] [(0, .cup double)] := by
  have hr : run (S := signature) [] [(0, .cup double)] = some [double, double] := rfl
  rw [faceHom_eq, ofSlices_eq hr]
  exact (diagEq_of_rel (rel := faceRelations v) FaceRelation.doubleBigon
    (prod_mem_cells (faceLayers_isWeb _))
    (Submodule.smul_mem _ _ (prod_mem_cells (isWeb_layersOf hr)))).mk_eq

/-- A face with a single and a double leg vanishes. -/
theorem faceHom_single_double (h : Inverses v a b k) : faceHom v [single, double] = 0 := by
  have e : faceHom v [single, double] = ofSlices (faceRelations v) [] [single, double]
      ([(0, .cup single)] ++ shift 1 ((fork 0).map singleSlice ++ joinSlices 0) ++ []) :=
    ofSlices_of_script [(3, .bendLeft 1), (4, .fromRight), (5, .fromRight), (3, .untwist),
      (3, .bendLeft 0), (0, .untwist), (0, .fromRight), (1, .bendLeft 1), (2, .fromRight),
      (3, .fromRight), (1, .untwist)] (by decide +kernel)
  exact e.trans (ofSlices_inside_zero (l := [single]) (r := []) rfl (ofSlices_fork_join h) rfl)

/-- A face with two single legs and a double one is a multiple of a vertex. -/
theorem faceHom_two_single_double (h : Inverses v a b k) :
    faceHom v [single, single, double] = (-(power v 2 + 1 + power v (-2))) •
      ofSlices (faceRelations v) [] [single, single, double] [(0, .vertex (some 0))] := by
  have e₁ : faceHom v [single, single, double] =
      ofSlices (faceRelations v) [] [single, single, double]
        ([(0, .cup single), (1, .cup single)] ++
          shift 2 ((hPiece 0).map singleSlice ++ joinSlices 0) ++ []) :=
    ofSlices_of_script [(5, .bendLeft 2), (6, .fromRight), (7, .fromRight), (5, .untwist),
      (0, .untwist), (1, .bendLeft 0), (0, .fromRight), (1, .bendLeft 1), (2, .fromRight),
      (3, .fromRight), (4, .fromRight), (5, .fromRight), (4, .bendLeft 1), (5, .fromRight),
      (6, .fromRight), (4, .untwist), (1, .untwist), (1, .fromRight), (2, .bendLeft 3),
      (3, .fromRight), (4, .fromRight), (2, .untwist), (2, .bendLeft 1), (1, .fromRight),
      (2, .bendLeft 2), (3, .fromRight), (4, .fromRight), (2, .untwist)] (by decide +kernel)
  have e₂ := ofSlices_inside (t := [single, single, double]) (q := [])
    (l := ([single, single] : List Strand)) (r := []) (p := [(0, .cup single), (1, .cup single)])
    rfl rfl (ofSlices_rung_join h) rfl
  have e₃ : ofSlices (faceRelations v) [] [single, single, double]
      ([(0, .cup single), (1, .cup single)] ++ shift 2 (joinSlices 0) ++ []) =
        ofSlices (faceRelations v) [] [single, single, double] [(0, .vertex (some 0))] :=
    ofSlices_of_script [(2, .twist (some 1)), (4, .fromLeft), (3, .fromLeft), (2, .straightLeft),
      (1, .fromLeft), (1, .twist (some 0)), (4, .straightLeft), (3, .fromLeft), (2, .fromLeft),
      (1, .straightLeft), (0, .fromLeft), (1, .straightLeft)] (by decide +kernel)
  rw [show -(power v 2 + 1 + power v (-2)) = 1 - (power v 2 + 2 + power v (-2)) by ring, ← e₃]
  exact e₁.trans e₂

/-- A face with a single leg and two double ones vanishes. -/
theorem faceHom_single_two_double (h : Inverses v a b k) :
    faceHom v [single, double, double] = 0 := by
  have e := congrArg (· ≫ ofSlices (faceRelations v) [single, single, single, double]
    [single, double, double] (joinSlices 1)) (faceHom_three_single_double h)
  have app : ∀ {p : List signature.Slice}, run [] p = some [single, single, single, double] →
      ofSlices (faceRelations v) [] [single, single, single, double] p ≫ ofSlices (faceRelations v)
        [single, single, single, double] [single, double, double] (joinSlices 1) =
      ofSlices (faceRelations v) [] [single, double, double] (p ++ joinSlices 1) := fun hp =>
    (ofSlices_append (rel := faceRelations v) hp).symm
  simp only [Preadditive.add_comp] at e
  rw [app rfl, app rfl, app rfl] at e
  have l₁ : ofSlices (faceRelations v) [] [single, double, double]
      (slicesOf (faceLayers [single, single, single, double]) ++ joinSlices 1) =
        ofSlices (faceRelations v) [] [single, double, double]
          ([(0, .cup single), (1, .vertex none), (0, .cap single), (2, .cup single)] ++
            shift 1 ((hPiece 0).map singleSlice ++ joinSlices 0) ++
              [(3, .vertex (some 1)), (2, .cap single), (3, .cap single)]) :=
    ofSlices_of_script [(9, .fromRight), (8, .fromRight), (7, .fromRight), (10, .fromRight),
      (9, .fromRight), (11, .fromRight), (10, .fromRight), (8, .fromRight), (9, .fromRight),
      (5, .bendLeft 2), (6, .fromRight), (7, .fromRight), (9, .bendRight 3), (8, .fromLeft),
      (5, .untwist), (5, .fromLeft), (3, .bendLeft 1), (4, .fromRight), (5, .fromRight),
      (6, .fromLeft), (3, .untwist), (3, .fromLeft)] (by decide +kernel)
  have l₂ := ofSlices_inside (t := [single, double, double]) (l := ([single] : List Strand))
    (r := [single, single])
    (p := [(0, .cup single), (1, .vertex none), (0, .cap single), (2, .cup single)])
    (q := [(3, .vertex (some 1)), (2, .cap single), (3, .cap single)]) rfl rfl
    (ofSlices_rung_join h) rfl
  have l₃ : ofSlices (faceRelations v) [] [single, double, double]
      ([(0, .cup single), (1, .vertex none), (0, .cap single), (2, .cup single)] ++
        shift 1 (joinSlices 0) ++ [(3, .vertex (some 1)), (2, .cap single), (3, .cap single)]) =
      faceHom v [single, double, double] :=
    ofSlices_of_script [(3, .fromRight), (3, .twist (some 1)), (6, .fromRight), (5, .fromLeft),
      (4, .fromLeft), (7, .straightRight), (3, .straightLeft)] (by decide +kernel)
  have r₁ : ofSlices (faceRelations v) [] [single, double, double]
      ((arcForm 1).map singleSlice ++ joinSlices 3 ++ joinSlices 1) =
      ofSlices (faceRelations v) [] [single, double, double]
        ([(0, .cup single), (1, .cup single)] ++
          shift 1 ((fork 0).map singleSlice ++ joinSlices 0) ++ joinSlices 2) :=
    ofSlices_of_script [(4, .fromRight), (3, .fromRight), (2, .fromRight), (5, .fromRight),
      (4, .fromRight), (3, .fromRight), (6, .fromRight), (5, .fromRight), (4, .fromRight),
      (2, .bendRight 3), (1, .fromLeft)] (by decide +kernel)
  have r₂ := ofSlices_inside_zero (t := [single, double, double]) (l := ([single] : List Strand))
    (r := [single, single]) (p := [(0, .cup single), (1, .cup single)]) (q := joinSlices 2) rfl
    (ofSlices_fork_join h) rfl
  have r₃ : ofSlices (faceRelations v) [] [single, double, double]
      ((arcForm 3).map singleSlice ++ joinSlices 3 ++ joinSlices 1) =
      faceHom v [single, double, double] :=
    ofSlices_of_script [(2, .twist (some 1)), (4, .fromLeft), (3, .fromLeft), (2, .straightLeft),
      (0, .twist none), (3, .fromLeft), (4, .straightLeft), (4, .fromRight), (3, .fromRight),
      (3, .twist (some 1)), (7, .fromRight), (6, .fromRight), (5, .fromLeft), (4, .fromLeft),
      (3, .straightLeft), (6, .fromRight)] (by decide +kernel)
  rw [r₁.trans r₂, r₃, zero_add] at e
  have solve : ∀ {M : Type u} [AddCommGroup M] [Module K M] {x : M} {c : K}, k * c = 1 →
      (1 - c) • x = x → x = 0 := by
    intro M _ _ x c hc e
    have e₁ : c • x = 0 := by linear_combination (norm := module) (-1 : K) • e
    simpa [smul_smul, hc] using congrArg (k • ·) e₁
  exact solve h.norm ((congrArg (_ • ·) l₃).symm.trans (l₂.symm.trans (l₁.symm.trans e)))

end Faces

end FurtherNotions.G2Spider

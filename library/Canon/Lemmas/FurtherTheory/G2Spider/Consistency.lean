/-
The coefficients for which relations of the shape of those of the G2 spider are consistent.
-/
import Canon.Lemmas.Skein.Spider.G2.Slices
import Canon.Lemmas.Skein.Spider.G2.ThreeModel
import Canon.Lemmas.WebCategory.DiagEq
import Canon.Lemmas.WebCategory.SliceScript
import Mathlib.Tactic.Module

/-!
# Consistent coefficients of the G2 relations

Give the faces of a G2 web on single strands any values: a loop `l`, a bigon `b`, a triangle `t`,
the trees and the arcs of a square `c` and `d`, and the trees less the strands beside vertices of a
pentagon `e`.  Two legs of the square joined by an arc form a bigon, and so do two legs of the
pentagon; reducing first the bigon or first the square or pentagon gives two equations between the
values, unless all webs vanish.

## Main definitions

* `FurtherTheory.G2Spider.HasValues`: relations that give the faces these values.

## Main results

* `FurtherTheory.G2Spider.HasValues.id_eq_zero`, `FurtherTheory.G2Spider.HasValues.vertex_eq_zero`:
  with values that do not fit together the empty web or the vertex vanishes.
-/

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature
  Skein.PlanarWebCategory Skein.G2Layers Skein.G2.ThreeModel

variable {K : Type} [CommRing K] {rel : singleSignature.Relations K}

variable (K) in
/-- The combination of webs that is a list of slices on `n` strands. -/
abbrev slices (n : ℕ) (l : List Layer) : singleSignature.Diagram K :=
  layerProd K (layersOf (strands n) l)

/-- Slices that fit form a web. -/
theorem slices_mem {n m : ℕ} {l : List Layer} (h : exec n l = some m) :
    slices K n l ∈ webSpan K (strands n) (strands m) :=
  prod_mem_cells (isWeb_layersOf (runs_of_exec h))

/-- Slices put above others. -/
theorem slices_append {n m : ℕ} {a : List Layer} (h : exec n a = some m) (b : List Layer) :
    slices K n (a ++ b) = slices K n a * slices K m b := by
  simp [slices, layerProd, layersOf_append (runs_of_exec h)]

/-- Slices beside further strands. -/
theorem whisk_slices {n m : ℕ} {d : List singleSignature.Layer}
    (hd : singleSignature.IsWeb (strands n) (strands m) d) (a b : ℕ) :
    whisk K (strands a) (strands b) (layerProd K d) =
      slices K (a + n + b) (PlanarWebSignature.shift a (slicesOf d)) := by
  have e := layersOf_shift (strands a) (strands b) hd
  rw [List.length_replicate, ← strands_add, ← strands_add] at e
  simp only [slices, layerProd, e, whisk_prod, whiskLayers]

/-- Isotopic lists of slices are equal combinations of webs. -/
theorem diagEq_of_iso {n m : ℕ} {a b : List Layer} (i : Iso n a b) (h : exec n b = some m) :
    DiagEq rel (strands n) (strands m) (slices K n a) (slices K n b) := by
  have ha : exec n a = some m := i.exec_eq.trans h
  exact ⟨slices_mem ha, slices_mem h, Hom₂.mk_eq_mk_iff.1 (congrArg
    (ofWebClass (rel := rel) (s := ⟨strands n⟩) (t := ⟨strands m⟩))
    (i.class_eq (runs_of_exec ha) (runs_of_exec h)))⟩

/-- A web that contains one side of an equation, after an isotopy, equals the web with the other
side in its place. -/
theorem diagEq_of_contains {n m k j : ℕ} {A B : List singleSignature.Layer} {r : K}
    (h : DiagEq rel (strands k) (strands j) (layerProd K A) (r • layerProd K B))
    (hA : singleSignature.IsWeb (strands k) (strands j) A)
    (hB : singleSignature.IsWeb (strands k) (strands j) B) {W C : List Layer}
    (p q : List Layer) (a b : ℕ) (os os' : List (ℕ × singleSignature.Instr))
    (hW : execScript (strands n) os W =
      some (p ++ PlanarWebSignature.shift a (slicesOf A) ++ q))
    (hC : execScript (strands n) os' (p ++ PlanarWebSignature.shift a (slicesOf B) ++ q) = some C)
    (hp : exec n p = some (a + k + b)) (hq : exec (a + j + b) q = some m) :
    DiagEq rel (strands n) (strands m) (slices K n W) (r • slices K n C) := by
  have fits : ∀ {D : List singleSignature.Layer}, singleSignature.IsWeb (strands k) (strands j) D →
      exec n (p ++ PlanarWebSignature.shift a (slicesOf D)) = some (a + j + b) ∧
      slices K n (p ++ PlanarWebSignature.shift a (slicesOf D) ++ q) =
        slices K n p * whisk K (strands a) (strands b) (layerProd K D) *
          slices K (a + j + b) q := by
    intro D hD
    have e : exec k (slicesOf D) = some j := by
      have := runs_slicesOf hD
      rw [runs_eq_exec] at this
      obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.1 this
      rw [ht, show t = j by simpa using congrArg List.length h]
    have e' := exec_append_some hp (exec_shift e a b)
    exact ⟨e', by rw [slices_append e', slices_append hp, whisk_slices hD]⟩
  have h₁ := diagEq_of_iso (K := K) (rel := rel) (SliceIso.of_execScript hW)
    (exec_append_some (fits hA).1 hq)
  have h₂ := ((DiagEq.refl (rel := rel) (slices_mem (K := K) hp)).mul
    ((h.whisk (strands a) (strands b)).cast (x' := strands (a + k + b))
      (y' := strands (a + j + b)) (by simp [strands_add]) (by simp [strands_add]))).mul
    (DiagEq.refl (rel := rel) (slices_mem (K := K) hq))
  have h₃ := (diagEq_of_iso (K := K) (rel := rel) (SliceIso.of_execScript hC).symm
    (exec_append_some (fits hB).1 hq)).symm
  rw [(fits hA).2] at h₁
  rw [map_smul, mul_smul_comm, smul_mul_assoc, ← (fits hB).2] at h₂
  exact (h₁.trans h₂).trans (h₃.smul r)

/-- The first two ends joined by an arc. -/
theorem diagEq_join {k m : ℕ} {W : List Layer} {Y : singleSignature.Diagram K}
    (hW : exec 0 W = some k)
    (h : DiagEq rel (strands 0) (strands m) (slices K 0 (W ++ [(0, .cap ())])) Y) :
    DiagEq rel (strands 0) (strands m) (slices K 0 W * slices K k [(0, .cap ())]) Y :=
  slices_append (K := K) hW _ ▸ h

/-- Slices turned by bending their first end over to the last place. -/
def turnSlices (l : List Layer) : List Layer :=
  (0, .cup ()) :: PlanarWebSignature.shift 1 l ++ [(0, .cap ())]

/-- The vertex is a web. -/
theorem vertex_isWeb : singleSignature.IsWeb [] (strands 3) [between 0 (.vertex ()) 0] := by
  repeat' constructor

variable (rel) in
/-- The relations give the faces of a web the values `l` of a loop, `b` of a bigon, `t` of a
triangle, `c` and `d` of the trees and the arcs of a square and `e` of the trees less the strands
beside vertices of a pentagon. -/
structure HasValues (l b t c d e : K) : Prop where
  /-- the loop -/
  loop : layerProd K loopLayers - l • 1 ∈ rel [] []
  /-- the face with one side -/
  monogon : layerProd K monogonLayers ∈ rel [] (strands 1)
  /-- the face with two sides -/
  bigon : layerProd K bigonLayers - b • 1 ∈ rel (strands 1) (strands 1)
  /-- the face with three sides -/
  triangle : layerProd K (polygonLayers 1) - t • layerProd K [between 0 (.vertex ()) 0] ∈
    rel [] (strands 3)
  /-- the face with four sides -/
  square : layerProd K (polygonLayers 2) -
      (c • (layerProd K treeLayers + rotated 4 (layerProd K treeLayers)) +
        d • (layerProd K [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
          layerProd K [between 0 (.cup ()) 0, between 1 (.cup ()) 1])) ∈ rel [] (strands 4)
  /-- the face with five sides -/
  pentagon : layerProd K (polygonLayers 3) - e • ∑ i ∈ Finset.range 5,
      (rotated 5)^[i] (layerProd K fiveTreeLayers - layerProd K strandVertexLayers) ∈
    rel [] (strands 5)

/-- The values of the source. -/
theorem hasValues_singleRelations (v : Kˣ) :
    HasValues (singleRelations v)
      (power v 10 + power v 8 + power v 2 + 1 + power v (-2) + power v (-8) + power v (-10))
      (-(power v 6 + power v 4 + power v 2 + power v (-2) + power v (-4) + power v (-6)))
      (power v 4 + 1 + power v (-4)) (-(power v 2 + power v (-2)))
      (power v 2 + 1 + power v (-2)) 1 where
  loop := Relation.loop
  monogon := Relation.monogon
  bigon := by rw [neg_smul, sub_neg_eq_add]; exact Relation.bigon
  triangle := Relation.triangle
  square := by rw [neg_smul, sub_add_eq_sub_sub, sub_neg_eq_add]; exact Relation.square
  pentagon := by rw [one_smul]; exact Relation.pentagon

namespace HasValues

variable {l b t c d e : K}

/-- A loop is `l` times nothing. -/
theorem loop_eq (h : HasValues rel l b t c d e) :
    DiagEq rel (strands 0) (strands 0) (layerProd K loopLayers) (l • layerProd K []) :=
  diagEq_of_rel h.loop (prod_mem_cells loopLayers_isWeb)
    (Submodule.smul_mem _ _ (one_mem_cells () _))

/-- A monogon is zero. -/
theorem monogon_eq (h : HasValues rel l b t c d e) :
    DiagEq rel (strands 0) (strands 1) (layerProd K monogonLayers)
      ((0 : K) • layerProd K monogonLayers) :=
  diagEq_of_rel (by rw [zero_smul, sub_zero]; exact h.monogon) (prod_mem_cells monogonLayers_isWeb)
    (Submodule.smul_mem _ _ (prod_mem_cells monogonLayers_isWeb))

/-- A bigon is `b` times a strand. -/
theorem bigon_eq (h : HasValues rel l b t c d e) :
    DiagEq rel (strands 1) (strands 1) (layerProd K bigonLayers) (b • layerProd K []) :=
  diagEq_of_rel h.bigon (prod_mem_cells bigonLayers_isWeb)
    (Submodule.smul_mem _ _ (one_mem_cells () _))

/-- A triangle is `t` times a vertex. -/
theorem triangle_eq (h : HasValues rel l b t c d e) :
    DiagEq rel (strands 0) (strands 3) (layerProd K (polygonLayers 1))
      (t • layerProd K [between 0 (.vertex ()) 0]) :=
  diagEq_of_rel h.triangle (prod_mem_cells (polygonLayers_isWeb 0))
    (Submodule.smul_mem _ _ (prod_mem_cells vertex_isWeb))

/-- The square with two legs joined by an arc. -/
theorem square_join (h : HasValues rel l b t c d e) :
    DiagEq rel (strands 0) (strands 2) (layerProd K (polygonLayers 2) * slices K 4 [(0, .cap ())])
      ((b * b) • slices K 0 [(0, .cup ())]) :=
  mul_smul b b (slices K 0 [(0, .cup ())]) ▸ diagEq_join (W := slicesOf (polygonLayers 2)) rfl
    ((diagEq_of_contains h.bigon_eq bigonLayers_isWeb rfl (m := 2) (C := [(0, .vertex ()),
      (0, .cup ()), (1, .cap ()), (1, .vertex ()), (0, .cap ()), (1, .cap ())])
      [(0, .vertex ()), (0, .cup ()), (1, .cap ())]
      [(1, .vertex ()), (0, .cap ()), (1, .cap ())] 0 2 [(0, .fromLeft), (1, .twist ()),
      (3, .fromLeft), (2, .fromLeft), (9, .fromRight), (8, .fromRight), (7, .fromRight)] []
      (by decide +kernel) rfl rfl rfl).trans
    ((diagEq_of_contains h.bigon_eq bigonLayers_isWeb rfl (m := 2) (C := [(0, .cup ())])
      [(0, .cup ())] [] 0 1 [(0, .twist ()), (3, .straightLeft), (3, .twist ()), (6, .fromLeft),
      (5, .fromLeft), (4, .fromLeft), (3, .straightLeft)] [] (by decide +kernel) rfl rfl
      rfl).smul b))

/-- The trees and arcs of the square with two legs joined by an arc. -/
theorem square_terms_join (h : HasValues rel l b t c d e) :
    DiagEq rel (strands 0) (strands 2)
      ((c • (layerProd K treeLayers + rotated 4 (layerProd K treeLayers)) +
        d • (layerProd K [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
          layerProd K [between 0 (.cup ()) 0, between 1 (.cup ()) 1])) *
        slices K 4 [(0, .cap ())])
      ((c * b + d * (l + 1)) • slices K 0 [(0, .cup ())]) := by
  have hT := diagEq_join (k := 4) (W := slicesOf treeLayers) rfl (diagEq_of_contains h.monogon_eq
    monogonLayers_isWeb monogonLayers_isWeb (m := 2) (C := slicesOf treeLayers ++ [(0, .cap ())])
    [(0, .vertex ())] [(0, .cap ())] 0 3 [(0, .fromLeft), (2, .fromRight)]
    [(2, .fromLeft), (0, .fromRight)] (by decide +kernel) (by decide +kernel) rfl rfl)
  have hR := diagEq_join (k := 4) (W := turnSlices (slicesOf treeLayers)) rfl (diagEq_of_contains
    h.bigon_eq bigonLayers_isWeb rfl (m := 2) (C := [(0, .cup ())]) [(0, .cup ())] [] 0 1
    [(3, .fromRight), (2, .fromRight)] [] (by decide +kernel) (by decide +kernel) rfl rfl)
  have hA := diagEq_join (k := 4) (W := [(0, .cup ()), (2, .cup ())]) rfl (diagEq_of_contains
    h.loop_eq loopLayers_isWeb rfl (m := 2) (C := [(0, .cup ())]) [(0, .cup ())] [] 0 2
    [(0, .fromLeft)] [] (by decide +kernel) (by decide +kernel) rfl rfl)
  have hN := diagEq_join (k := 4) (W := [(0, .cup ()), (1, .cup ())]) rfl (diagEq_of_iso
    (rel := rel) (b := [(0, .cup ())]) (SliceIso.of_execScript (os := [(1, .straightRight)])
      (by decide +kernel)) rfl)
  have := ((hT.add hR).smul c).add ((hA.add hN).smul d)
  rw [zero_smul, zero_add] at this
  convert this using 1
  · rw [rotated_layerProd]
    simp only [← add_mul, ← smul_mul_assoc]
    rfl
  · module

/-- The pentagon with two legs joined by an arc. -/
theorem pentagon_join (h : HasValues rel l b t c d e) :
    DiagEq rel (strands 0) (strands 3) (layerProd K (polygonLayers 3) * slices K 5 [(0, .cap ())])
      ((b * t) • slices K 0 [(0, .vertex ())]) :=
  mul_smul b t (slices K 0 [(0, .vertex ())]) ▸ diagEq_join (W := slicesOf (polygonLayers 3)) rfl
    ((diagEq_of_contains h.bigon_eq bigonLayers_isWeb rfl (m := 3) (C := [(0, .vertex ()),
      (0, .cup ()), (1, .cap ()), (1, .vertex ()), (0, .cap ()), (2, .vertex ()), (1, .cap ()),
      (2, .cap ())]) [(0, .vertex ()), (0, .cup ()), (1, .cap ())] [(1, .vertex ()), (0, .cap ()),
      (2, .vertex ()), (1, .cap ()), (2, .cap ())] 0 2 [(0, .fromLeft), (1, .twist ()),
      (3, .fromLeft), (2, .fromLeft), (11, .fromRight), (10, .fromRight), (9, .fromRight),
      (8, .fromRight), (7, .fromRight)] [] (by decide +kernel) (by decide +kernel) rfl rfl).trans
    ((diagEq_of_contains h.triangle_eq (polygonLayers_isWeb 0) vertex_isWeb (m := 3)
      (C := [(0, .vertex ())]) [] [] 0 0 [(2, .fromRight), (3, .fromRight), (1, .untwist),
      (0, .fromRight)] [] (by decide +kernel) (by decide +kernel) rfl rfl).smul b))

/-- The trees of the pentagon with two legs joined by an arc. -/
theorem trees_join (h : HasValues rel l b t c d e) :
    DiagEq rel (strands 0) (strands 3)
      ((∑ i ∈ Finset.range 5, (rotated 5)^[i] (layerProd K fiveTreeLayers)) *
        slices K 5 [(0, .cap ())])
      ((t + 2 * b) • slices K 0 [(0, .vertex ())]) := by
  have h₀ := diagEq_join (k := 5) (W := slicesOf fiveTreeLayers) rfl (diagEq_of_contains
    h.monogon_eq monogonLayers_isWeb monogonLayers_isWeb (m := 3) [(0, .vertex ())]
    [(0, .cap ()), (2, .vertex ()), (1, .cap ())] 0 3 [(0, .fromLeft), (4, .fromRight),
    (3, .fromRight), (2, .fromRight)] [] (by decide +kernel) rfl rfl rfl)
  have h₁ := diagEq_join (k := 5) (W := turnSlices (slicesOf fiveTreeLayers)) rfl
    (diagEq_of_contains h.bigon_eq bigonLayers_isWeb rfl (m := 3) (C := [(0, .vertex ())])
    [(0, .cup ())] [(1, .vertex ()), (0, .cap ())] 0 1 [(5, .fromRight), (4, .fromRight),
    (3, .fromRight), (2, .fromRight), (6, .fromRight), (5, .fromRight)] [(0, .untwist)]
    (by decide +kernel) (by decide +kernel) rfl rfl)
  have h₂ := diagEq_join (k := 5) (W := turnSlices (turnSlices (slicesOf fiveTreeLayers))) rfl
    (diagEq_of_contains h.bigon_eq bigonLayers_isWeb rfl (m := 3) (C := [(0, .vertex ())])
    [(0, .cup ()), (1, .cup ()), (2, .vertex ())] [(1, .cap ()), (0, .cap ())] 4 2
    [(8, .fromLeft), (7, .fromLeft)] [(1, .untwist), (0, .untwist)]
    (by decide +kernel) (by decide +kernel) rfl rfl)
  have h₃ := diagEq_join (k := 5)
    (W := turnSlices (turnSlices (turnSlices (slicesOf fiveTreeLayers)))) rfl
    (diagEq_of_contains h.monogon_eq monogonLayers_isWeb monogonLayers_isWeb (m := 3)
    [(0, .cup ()), (1, .cup ()), (2, .vertex ()), (4, .vertex ()), (3, .cap ())]
    [(4, .cap ()), (1, .cap ()), (0, .cap ())] 5 3 [(7, .fromRight), (6, .fromRight),
    (5, .fromRight), (4, .fromRight), (2, .untwist), (5, .twist ()), (6, .twist ()),
    (12, .fromLeft), (11, .fromLeft), (10, .fromLeft), (9, .fromLeft), (8, .fromLeft),
    (7, .fromLeft), (6, .straightLeft), (5, .fromLeft), (6, .straightLeft)] []
    (by decide +kernel) rfl rfl rfl)
  have h₄ := diagEq_join (k := 5)
    (W := turnSlices (turnSlices (turnSlices (turnSlices (slicesOf fiveTreeLayers))))) rfl
    (diagEq_of_contains h.triangle_eq (polygonLayers_isWeb 0) vertex_isWeb (m := 3)
    (C := [(0, .vertex ())]) [(0, .cup ()), (1, .cup ()), (2, .cup ())]
    [(2, .cap ()), (1, .cap ()), (0, .cap ())] 3 3 [(6, .fromLeft), (5, .fromLeft),
    (8, .fromRight), (7, .fromRight), (6, .fromRight), (5, .fromRight), (3, .untwist),
    (4, .twist ()), (12, .fromLeft), (11, .fromLeft), (10, .fromLeft), (9, .fromLeft),
    (8, .fromLeft), (7, .fromLeft), (6, .fromLeft), (5, .fromLeft), (4, .straightLeft)]
    [(2, .untwist), (1, .untwist), (0, .untwist)] (by decide +kernel) (by decide +kernel) rfl rfl)
  have := (((h₀.add h₁).add h₂).add h₃).add h₄
  rw [zero_smul, zero_smul, zero_add, add_zero] at this
  convert this using 1
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_succ_apply',
      Function.iterate_zero_apply, rotated_layerProd, ← add_mul]
    rfl
  · module

/-- The strands beside vertices of the pentagon with two legs joined by an arc. -/
theorem strands_join (h : HasValues rel l b t c d e) :
    DiagEq rel (strands 0) (strands 3)
      ((∑ i ∈ Finset.range 5, (rotated 5)^[i] (layerProd K strandVertexLayers)) *
        slices K 5 [(0, .cap ())])
      ((l + 2) • slices K 0 [(0, .vertex ())]) := by
  have h₀ := diagEq_join (k := 5) (W := slicesOf strandVertexLayers) rfl (diagEq_of_contains
    h.loop_eq loopLayers_isWeb rfl (m := 3) (C := [(0, .vertex ())]) [(0, .vertex ())] [] 0 3
    [(0, .fromLeft)] [] (by decide +kernel) (by decide +kernel) rfl rfl)
  have h₁ := diagEq_join (k := 5) (W := turnSlices (slicesOf strandVertexLayers)) rfl
    (diagEq_of_iso (rel := rel) (K := K) (b := [(0, .vertex ())]) (m := 3)
    (SliceIso.of_execScript (os := [(2, .fromRight), (1, .straightRight), (0, .untwist)])
    (by decide +kernel)) rfl)
  have h₂ := diagEq_join (k := 5) (W := turnSlices (turnSlices (slicesOf strandVertexLayers))) rfl
    (diagEq_of_contains h.monogon_eq monogonLayers_isWeb monogonLayers_isWeb (m := 3)
    [(0, .cup ()), (1, .cup ()), (2, .cup ()), (1, .cap ()), (0, .cap ())] [] 0 2
    [(3, .fromRight), (4, .fromRight)] [] (by decide +kernel) rfl rfl rfl)
  have h₃ := diagEq_join (k := 5)
    (W := turnSlices (turnSlices (turnSlices (slicesOf strandVertexLayers)))) rfl
    (diagEq_of_contains h.monogon_eq monogonLayers_isWeb monogonLayers_isWeb (m := 3) []
    [(0, .cup ())] 0 0 [(3, .fromLeft), (4, .straightRight), (3, .fromRight), (2, .straightRight),
    (1, .fromRight), (2, .fromRight), (0, .untwist), (1, .fromRight)] [] (by decide +kernel) rfl
    rfl rfl)
  have h₄ := diagEq_join (k := 5)
    (W := turnSlices (turnSlices (turnSlices (turnSlices (slicesOf strandVertexLayers))))) rfl
    (diagEq_of_iso (rel := rel) (K := K) (b := [(0, .vertex ())]) (m := 3)
    (SliceIso.of_execScript (os := [(4, .fromLeft), (5, .straightRight), (4, .fromRight),
    (3, .straightRight), (5, .fromLeft), (4, .fromLeft), (2, .fromRight), (3, .straightRight),
    (1, .untwist), (0, .untwist)]) (by decide +kernel)) rfl)
  have := (((h₀.add h₁).add h₂).add h₃).add h₄
  rw [zero_smul, zero_smul, add_zero, add_zero] at this
  convert this using 1
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_succ_apply',
      Function.iterate_zero_apply, rotated_layerProd, ← add_mul]
    rfl
  · module

/-- If the values of a loop, a bigon and a square do not fit together, the empty web vanishes. -/
theorem id_eq_zero (h : HasValues rel l b t c d e)
    (hr : IsUnit (l * (b * b - (c * b + d * (l + 1))))) :
    𝟙 (⟨[]⟩ : PlanarWebCategory singleSignature rel) = 0 := by
  have mem : ∀ {W : List Layer}, exec 0 W = some 4 →
      slices K 0 W ∈ webSpan K (strands 0) (strands 4) := slices_mem
  have hs := (diagEq_of_rel h.square (mem (W := slicesOf (polygonLayers 2)) rfl)
    (add_mem (Submodule.smul_mem _ _ (add_mem (mem (W := slicesOf treeLayers) rfl)
      (rotated_layerProd (K := K) 4 treeLayers ▸ mem (W := turnSlices (slicesOf treeLayers)) rfl)))
      (Submodule.smul_mem _ _ (add_mem (mem (W := [(0, .cup ()), (2, .cup ())]) rfl)
        (mem (W := [(0, .cup ()), (1, .cup ())]) rfl))))).mul
    (DiagEq.refl (rel := rel) (slices_mem (K := K) (n := 4) (m := 2) (l := [(0, .cap ())]) rfl))
  have hu := ((h.square_join.symm.trans hs).trans h.square_terms_join).mul
    (DiagEq.refl (rel := rel) (slices_mem (K := K) (n := 2) (m := 0) (l := [(0, .cap ())]) rfl))
  have hl : slices K 0 [(0, .cup ())] * slices K 2 [(0, .cap ())] = layerProd K loopLayers :=
    (slices_append (n := 0) (m := 2) rfl _).symm
  rw [smul_mul_assoc, smul_mul_assoc, hl] at hu
  have key := (((h.loop_eq.smul (b * b)).symm.trans hu).trans
    (h.loop_eq.smul (c * b + d * (l + 1)))).sub_mem
  rw [← sub_smul, smul_smul, mul_comm, Submodule.smul_mem_iff_of_isUnit _ hr] at key
  exact (Hom₂.mk_eq_mk_iff.2 (by rw [sub_zero]; exact key) :
    homMk 1 (one_mem_cells () _) = homMk 0 (zero_mem _)).trans Hom₂.mk_zero

/-- If the values of a loop, a bigon, a triangle and a pentagon do not fit together, the vertex
vanishes. -/
theorem vertex_eq_zero (h : HasValues rel l b t c d e)
    (hr : IsUnit (b * t - e * (t + 2 * b - (l + 2)))) : PlanarWebCategory.vertex rel () = 0 := by
  have cup : layer (S := singleSignature) K [] (.cup ()) [] ∈ webSpan K (strands 0) (strands 2) :=
    ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
  have cap : layer (S := singleSignature) K [] (.cap ()) (strands 5) ∈
      webSpan K (strands 7) (strands 5) := ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
  have turn : ∀ m ∈ webSpan K (strands 0) (strands 5),
      rotated 5 m ∈ webSpan K (strands 0) (strands 5) := fun m hm =>
    mul_mem_cells (mul_mem_cells cup (((DiagEq.refl (rel := rel) hm).whisk (strands 1)
      (strands 1)).cast (x' := strands 2) (y' := strands 7) rfl rfl).mem_left) cap
  have mem : ∀ m ∈ webSpan K (strands 0) (strands 5),
      ∑ i ∈ Finset.range 5, (rotated 5)^[i] m ∈ webSpan K (strands 0) (strands 5) :=
    fun m hm => sum_mem fun i hi => by
      clear hi
      induction i with
      | zero => exact hm
      | succ i ih => rw [Function.iterate_succ_apply']; exact turn _ ih
  have h₁ : layerProd K fiveTreeLayers ∈ webSpan K (strands 0) (strands 5) :=
    slices_mem (n := 0) (m := 5) (l := slicesOf fiveTreeLayers) rfl
  have h₂ : layerProd K strandVertexLayers ∈ webSpan K (strands 0) (strands 5) :=
    slices_mem (n := 0) (m := 5) (l := slicesOf strandVertexLayers) rfl
  have h₃ : layerProd K (polygonLayers 3) ∈ webSpan K (strands 0) (strands 5) :=
    slices_mem (n := 0) (m := 5) (l := slicesOf (polygonLayers 3)) rfl
  have hp := (diagEq_of_rel h.pentagon h₃ (Submodule.smul_mem _ e (mem _ (sub_mem h₁ h₂)))).mul
    (DiagEq.refl (rel := rel) (slices_mem (K := K) (n := 5) (m := 3) (l := [(0, .cap ())]) rfl))
  simp only [rotated_iterate_sub, Finset.sum_sub_distrib, smul_mul_assoc, sub_mul] at hp
  have key := ((h.pentagon_join.symm.trans hp).trans
    ((h.trees_join.sub h.strands_join).smul e)).sub_mem
  rw [← sub_smul, smul_smul, ← sub_smul, Submodule.smul_mem_iff_of_isUnit _ hr] at key
  exact (homMk_congr (by simp [layer]; rfl)).trans ((Hom₂.mk_eq_mk_iff.2
    (by rw [sub_zero]; exact key) :
    homMk _ (prod_mem_cells vertex_isWeb) = homMk 0 (zero_mem _)).trans Hom₂.mk_zero)

end HasValues

end FurtherTheory.G2Spider

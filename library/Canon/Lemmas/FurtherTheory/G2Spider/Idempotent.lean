/-
The idempotent that stands for a double strand of a G2 web.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Inclusion
import Canon.Lemmas.Skein.Spider.G2.DoubleEdge

/-!
# The idempotent of a double strand

Where the denominators of the expansion of a double edge and `q + 2 + q⁻¹` are units, a multiple
of the expansion is an idempotent on two strands; it may be moved around nested arcs, and its
closure is the value of a loop of a double edge.

* `FurtherTheory.G2Spider.idem`: the idempotent.
* `FurtherTheory.G2Spider.Inverses`: the three inverses.
-/

universe u

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature
  Skein.PlanarWebCategory Skein.G2Layers

variable {K : Type u} [CommRing K]

/-- `a`, `b` and `k` invert `q² - 1 + q⁻²`, `q + 1 + q⁻¹` and `q + 2 + q⁻¹` in `q = v ^ 2`. -/
structure Inverses (v : Kˣ) (a b k : K) : Prop where
  /-- `a` inverts `q² - 1 + q⁻²`. -/
  left : a * (power v 4 - 1 + power v (-4)) = 1
  /-- `b` inverts `q + 1 + q⁻¹`. -/
  right : b * (power v 2 + 1 + power v (-2)) = 1
  /-- `k` inverts `q + 2 + q⁻¹`. -/
  norm : k * (power v 2 + 2 + power v (-2)) = 1

/-- A multiple of the expansion of a double edge, in the middle of `i + 2 + j` strands. -/
def idem (a b k : K) (i j : ℕ) : singleSignature.Diagram K :=
  whisk K (strands i) (strands j) (k • doubleEdgeExpansion a b)

variable {v : Kˣ} {a b k : K}

/-- An idempotent beside further strands. -/
theorem whisk_idem (a b k : K) (x y i j : ℕ) :
    whisk K (strands x) (strands y) (idem a b k i j) = idem a b k (x + i) (j + y) := by
  simp [idem, whisk_whisk, List.replicate_append_replicate]

/-- The expansion is a combination of slices. -/
theorem expansion_slices (a b : K) : doubleEdgeExpansion a b =
    sliceDiagram 2 [] - sliceDiagram 2 (hPiece 0) -
      a • sliceDiagram 2 [(0, .cap ()), (0, .cup ())] - b • sliceDiagram 2 (join 0 ++ fork 0) :=
  rfl

/-- The expansion is a combination of webs on two strands. -/
theorem expansion_mem (a b : K) :
    doubleEdgeExpansion a b ∈ webSpan K (strands 2) (strands 2) := by
  rw [expansion_slices]
  exact sub_mem (sub_mem (sub_mem (sliceDiagram_mem rfl) (sliceDiagram_mem rfl))
    (Submodule.smul_mem _ _ (sliceDiagram_mem rfl))) (Submodule.smul_mem _ _ (sliceDiagram_mem rfl))

/-- The idempotent is a combination of webs. -/
theorem idem_mem (a b k : K) (i j : ℕ) :
    idem a b k i j ∈ webSpan K (strands (i + 2 + j)) (strands (i + 2 + j)) := by
  rw [strands_add, strands_add]
  exact whisk_mem_cells (a := ()) _ _ (Submodule.smul_mem _ k (expansion_mem a b))

/-- The expansion as a morphism. -/
theorem homMk_expansion (v : Kˣ) (a b : K) :
    (homMk (doubleEdgeExpansion a b) (expansion_mem a b) : strandsObj v 2 ⟶ strandsObj v 2) =
      𝟙 _ - rungHom v - a • (arcBelow v ≫ arcAbove v) - b • (joinHom v ≫ forkHom v) := by
  rw [← sliceHom_nil, show arcBelow v ≫ arcAbove v = sliceHom [(0, .cap ()), (0, .cup ())] rfl from
      sliceHom_comp v _ _,
    show joinHom v ≫ forkHom v = sliceHom (join 0 ++ fork 0) rfl from sliceHom_comp v _ _]
  rfl

/-- The multiple of the library's double edge that the expansion is. -/
theorem Inverses.homMk_expansion_eq (h : Inverses v a b k) :
    (homMk (doubleEdgeExpansion a b) (expansion_mem a b) : strandsObj v 2 ⟶ strandsObj v 2) =
      (a * b) • doubleEdge v := by
  rw [homMk_expansion, doubleEdge]
  have hl := h.left
  have hr := h.right
  match_scalars <;> grind

/-- Two idempotents at one place are one. -/
theorem Inverses.idem_idem (h : Inverses v a b k) (i j : ℕ) :
    DiagEq (singleRelations v) (strands (i + 2 + j)) (strands (i + 2 + j))
      (idem a b k i j * idem a b k i j) (idem a b k i j) := by
  have hP := expansion_mem (K := K) a b
  have hs := Submodule.smul_mem _ k hP
  have e : DiagEq (singleRelations v) (strands 2) (strands 2)
      ((k • doubleEdgeExpansion a b) * (k • doubleEdgeExpansion a b))
      (k • doubleEdgeExpansion a b) := by
    refine ⟨mul_mem_cells hs hs, hs, Hom₂.mk_eq_mk_iff.1 (?_ :
      (k • homMk _ hP : strandsObj v 2 ⟶ strandsObj v 2) ≫ (k • homMk _ hP) = k • homMk _ hP)⟩
    simp only [h.homMk_expansion_eq, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [doubleEdge_comp_doubleEdge, smul_smul]
    congr 1
    have hl := h.left
    have hr := h.right
    have hn := h.norm
    grind
  simpa [idem, List.replicate_append_replicate] using e.whisk (strands i) (strands j)

/-- Slices that fit give equal combinations when a script turns one list into the other. -/
theorem sliceDiagram_eq {n m : ℕ} {x y : List G2Layers.Layer}
    (os : List (ℕ × singleSignature.Instr)) (h : execScript (strands n) os x = some y)
    (hx : exec n x = some m) :
    DiagEq (singleRelations v) (strands n) (strands m)
      (sliceDiagram n x : singleSignature.Diagram K) (sliceDiagram n y) :=
  diagEq_of_script os h (runs_of_exec hx)

/-- The expansion moves from one end to the other of two nested arcs that close four strands. -/
theorem expansion_arcsBelow (a b : K) : DiagEq (singleRelations v) (strands 4) (strands 0)
    (whisk K [] (strands 2) (doubleEdgeExpansion a b) * sliceDiagram 4 [(1, .cap ()), (0, .cap ())])
    (whisk K (strands 2) [] (doubleEdgeExpansion a b) *
      sliceDiagram 4 [(1, .cap ()), (0, .cap ())]) := by
  have l : ∀ {x : List G2Layers.Layer}, exec 2 x = some 2 →
      whisk K [] (strands 2) (sliceDiagram 2 x) * sliceDiagram 4 [(1, .cap ()), (0, .cap ())] =
        (sliceDiagram 4 (x ++ [(1, .cap ()), (0, .cap ())]) : singleSignature.Diagram K) :=
    fun hx => by
      rw [show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_sliceDiagram hx,
        shift_zero, sliceDiagram_append (m := 4) (by simpa using exec_shift hx 0 2)]
  have r : ∀ {x : List G2Layers.Layer}, exec 2 x = some 2 →
      whisk K (strands 2) [] (sliceDiagram 2 x) * sliceDiagram 4 [(1, .cap ()), (0, .cap ())] =
        (sliceDiagram 4 (shift 2 x ++ [(1, .cap ()), (0, .cap ())]) : singleSignature.Diagram K) :=
    fun hx => by
      rw [show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_sliceDiagram hx,
        sliceDiagram_append (m := 4) (by simpa using exec_shift hx 2 0)]
  simp only [expansion_slices, map_sub, map_smul, sub_mul, smul_mul_assoc]
  rw [l rfl, l rfl, l rfl, l rfl, r rfl, r rfl, r rfl, r rfl]
  refine (((DiagEq.refl (sliceDiagram_mem (m := 0) rfl)).sub ?_).sub (DiagEq.smul a ?_)).sub
    (DiagEq.smul b ?_)
  · exact sliceDiagram_eq [(0, .twist ()), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft),
      (1, .fromLeft), (1, .twist ()), (4, .fromLeft), (3, .fromLeft), (2, .fromLeft),
      (1, .straightLeft), (0, .fromLeft), (0, .twist ()), (2, .fromLeft), (3, .fromLeft),
      (5, .fromLeft), (4, .fromLeft), (3, .fromLeft), (2, .fromLeft), (6, .fromLeft),
      (7, .fromLeft), (5, .fromLeft), (6, .fromLeft), (4, .fromLeft), (3, .fromLeft),
      (1, .fromLeft), (0, .straightLeft)] (by decide +kernel) rfl
  · exact sliceDiagram_eq [(1, .straightLeft), (0, .fromLeft), (1, .bendRight 1)]
      (by decide +kernel) rfl
  · exact sliceDiagram_eq [(0, .twist ()), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft),
      (1, .fromLeft), (2, .fromLeft), (2, .twist ()), (5, .fromLeft), (4, .fromLeft),
      (3, .fromLeft), (2, .straightLeft), (0, .twist ()), (2, .fromLeft), (3, .fromLeft),
      (6, .fromLeft), (7, .fromLeft), (4, .fromLeft), (5, .fromLeft), (6, .fromLeft),
      (4, .fromLeft), (5, .fromLeft), (1, .fromLeft), (2, .fromLeft), (3, .fromLeft),
      (4, .fromLeft), (0, .straightLeft)] (by decide +kernel) rfl

/-- The expansion moves from one end to the other of two nested arcs that open four strands. -/
theorem arcsAbove_expansion (a b : K) : DiagEq (singleRelations v) (strands 0) (strands 4)
    (sliceDiagram 0 [(0, .cup ()), (1, .cup ())] * whisk K [] (strands 2) (doubleEdgeExpansion a b))
    (sliceDiagram 0 [(0, .cup ()), (1, .cup ())] *
      whisk K (strands 2) [] (doubleEdgeExpansion a b)) := by
  have l : ∀ {x : List G2Layers.Layer}, exec 2 x = some 2 →
      sliceDiagram 0 [(0, .cup ()), (1, .cup ())] * whisk K [] (strands 2) (sliceDiagram 2 x) =
        (sliceDiagram 0 ([(0, .cup ()), (1, .cup ())] ++ x) : singleSignature.Diagram K) :=
    fun hx => by
      rw [show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_sliceDiagram hx,
        shift_zero, sliceDiagram_append (m := 4) rfl]
  have r : ∀ {x : List G2Layers.Layer}, exec 2 x = some 2 →
      sliceDiagram 0 [(0, .cup ()), (1, .cup ())] * whisk K (strands 2) [] (sliceDiagram 2 x) =
        (sliceDiagram 0 ([(0, .cup ()), (1, .cup ())] ++ shift 2 x) :
          singleSignature.Diagram K) :=
    fun hx => by
      rw [show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_sliceDiagram hx,
        sliceDiagram_append (m := 4) rfl]
  simp only [expansion_slices, map_sub, map_smul, mul_sub, mul_smul_comm]
  rw [l rfl, l rfl, l rfl, l rfl, r rfl, r rfl, r rfl, r rfl]
  refine (((DiagEq.refl (sliceDiagram_mem (m := 4) rfl)).sub ?_).sub (DiagEq.smul a ?_)).sub
    (DiagEq.smul b ?_)
  · exact sliceDiagram_eq [(1, .fromRight), (0, .fromRight), (1, .bendLeft 0), (0, .fromRight),
      (4, .fromRight), (3, .straightRight), (3, .fromRight), (4, .fromRight), (5, .straightRight),
      (1, .bendLeft 1), (2, .fromRight), (3, .fromRight), (4, .fromRight), (5, .fromRight),
      (1, .untwist), (1, .fromRight), (2, .bendLeft 3), (3, .fromRight), (4, .fromRight),
      (2, .untwist), (2, .bendLeft 1), (1, .fromRight), (2, .bendLeft 2), (3, .fromRight),
      (4, .fromRight), (2, .untwist)] (by decide +kernel) rfl
  · exact sliceDiagram_eq [(1, .straightRight), (0, .fromRight), (1, .bendLeft 1)]
      (by decide +kernel) rfl
  · exact sliceDiagram_eq [(1, .fromRight), (0, .fromRight), (2, .fromRight), (1, .straightRight),
      (1, .straightRight), (0, .fromRight), (1, .bendLeft 0), (0, .fromRight), (3, .bendLeft 2),
      (4, .fromRight), (5, .fromRight), (3, .untwist), (1, .bendLeft 1), (2, .fromRight),
      (3, .fromRight), (4, .bendLeft 1), (1, .untwist), (1, .fromRight), (2, .bendLeft 2),
      (3, .fromRight), (4, .fromRight), (2, .untwist)] (by decide +kernel) rfl

/-- The idempotent moves around nested arcs that close four strands. -/
theorem idem_arcsBelow (a b k : K) : DiagEq (singleRelations v) (strands 4) (strands 0)
    (idem a b k 0 2 * sliceDiagram 4 [(1, .cap ()), (0, .cap ())])
    (idem a b k 2 0 * sliceDiagram 4 [(1, .cap ()), (0, .cap ())]) := by
  simpa [idem, smul_mul_assoc] using (expansion_arcsBelow (v := v) a b).smul k

/-- The idempotent moves around nested arcs that open four strands. -/
theorem arcsAbove_idem (a b k : K) : DiagEq (singleRelations v) (strands 0) (strands 4)
    (sliceDiagram 0 [(0, .cup ()), (1, .cup ())] * idem a b k 0 2)
    (sliceDiagram 0 [(0, .cup ()), (1, .cup ())] * idem a b k 2 0) := by
  simpa [idem, mul_smul_comm] using (arcsAbove_expansion (v := v) a b).smul k

/-- The closed idempotent is the value of a loop of a double edge. -/
theorem Inverses.idem_closed (h : Inverses v a b k) :
    DiagEq (singleRelations v) (strands 0) (strands 0)
      (sliceDiagram 0 [(0, .cup ()), (1, .cup ())] * idem a b k 0 2 *
        sliceDiagram 4 [(1, .cap ()), (0, .cap ())])
      ((power v 18 + power v 12 + power v 10 + power v 8 + power v 6 + power v 2 + 2 +
        power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) +
        power v (-18)) • 1) := by
  have hP := expansion_mem (K := K) a b
  refine ⟨mul_mem_cells (mul_mem_cells (sliceDiagram_mem (m := 4) rfl) (idem_mem a b k 0 2))
      (sliceDiagram_mem rfl), Submodule.smul_mem _ _ (one_mem_cells () _), ?_⟩
  have e : closeStrands v (k • homMk _ hP) =
      (power v 18 + power v 12 + power v 10 + power v 8 + power v 6 + power v 2 + 2 +
        power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) +
        power v (-18)) • 𝟙 _ := by
    rw [map_smul, h.homMk_expansion_eq, map_smul, closeStrands_doubleEdge, smul_smul, smul_smul]
    congr 1
    have hl := h.left
    have hr := h.right
    have hn := h.norm
    grind
  have e' := Hom₂.mk_eq_mk_iff.1 e
  simpa [idem, mul_assoc] using e'

/-- The idempotent commutes with slices to its left. -/
theorem idem_exchange_right (a b k : K) {n m : ℕ} {l : List G2Layers.Layer}
    (hl : exec n l = some m) (o z w : ℕ) :
    DiagEq (singleRelations v) (strands (o + n + z + 2 + w)) (strands (o + m + z + 2 + w))
      (sliceDiagram (o + n + (z + 2 + w)) (shift o l) * idem a b k (o + m + z) w)
      (idem a b k (o + n + z) w * sliceDiagram (o + n + (z + 2 + w)) (shift o l)) := by
  rw [← whisk_sliceDiagram hl o (z + 2 + w)]
  have h := exchange_between (rel := singleRelations v) (strands o) (strands z) (strands w)
    (sliceDiagram_mem (K := K) hl) (Submodule.smul_mem _ k (expansion_mem a b))
  simpa [idem, List.replicate_append_replicate, Nat.add_assoc] using h

/-- The idempotent commutes with slices to its right. -/
theorem idem_exchange_left (a b k : K) {n m : ℕ} {l : List G2Layers.Layer}
    (hl : exec n l = some m) (o z w : ℕ) :
    DiagEq (singleRelations v) (strands (o + 2 + z + n + w)) (strands (o + 2 + z + m + w))
      (idem a b k o (z + n + w) * sliceDiagram (o + 2 + z + n + w) (shift (o + 2 + z) l))
      (sliceDiagram (o + 2 + z + n + w) (shift (o + 2 + z) l) * idem a b k o (z + m + w)) := by
  rw [← whisk_sliceDiagram hl (o + 2 + z) w]
  have h := exchange_between (rel := singleRelations v) (strands o) (strands z) (strands w)
    (Submodule.smul_mem _ k (expansion_mem a b)) (sliceDiagram_mem (K := K) hl)
  simpa [idem, List.replicate_append_replicate, Nat.add_assoc] using h

end FurtherTheory.G2Spider

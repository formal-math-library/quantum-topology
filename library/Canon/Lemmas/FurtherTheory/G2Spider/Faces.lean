/-
Elliptic faces of G2 webs, with their corners in a row.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Contains
import Canon.Lemmas.FurtherTheory.G2Spider.Labelling
import Canon.Lemmas.Skein.Spider.G2.BoundaryWebs
import Canon.Lemmas.WebCategory.SliceScript

/-!
# Elliptic faces of G2 webs

A face can be drawn with all of its corners in a row, or with its first and last corner joined
first.  Both drawings are isotopic, so both ways to say that a web on both kinds of strands is
non-elliptic agree.

* `FurtherTheory.G2Spider.isNonElliptic_iff_isNonEllipticWeb`: both notions agree.
* `FurtherTheory.G2Spider.isNonElliptic_single_iff`: a web of single strands is non-elliptic exactly
  when it is so among all webs.
* `FurtherTheory.G2Spider.isNonElliptic_of_directions`: a web whose strands can be given directions
  that fit at its vertices is non-elliptic.
* `FurtherTheory.G2Spider.isNonElliptic_face`: a face of a full turn is non-elliptic.
-/

namespace FurtherTheory.G2Spider

open PresentedBicategory Skein Skein.G2 Skein.G2.BoundaryWebs Skein.PlanarWebSignature
open Skein.StateSum

/-- The corners of a face after `k` edges that leave it. -/
def cornerSlices : ℕ → List Strand → List signature.Slice
  | _, [] => []
  | k, c :: w =>
      (k + 1, .vertex (cornerVertex 1 c)) :: (k, .cap Strand.single) :: cornerSlices (k + 1) w

/-- The corners are read from left to right. -/
theorem cornerSlices_append (k : ℕ) (a b : List Strand) :
    cornerSlices k (a ++ b) = cornerSlices k a ++ cornerSlices (k + a.length) b := by
  induction a generalizing k with
  | nil => rfl
  | cons c a ih => simp [cornerSlices, ih, Nat.add_assoc, Nat.add_comm 1]

/-- The corners beside further strands. -/
theorem shift_cornerSlices (i k : ℕ) (w : List Strand) :
    shift i (cornerSlices k w) = cornerSlices (i + k) w := by
  induction w generalizing k with
  | nil => rfl
  | cons c w ih =>
    have h := ih (k + 1)
    simp only [shift, cornerSlices, List.map_cons, ← Nat.add_assoc] at h ⊢
    rw [h]

/-- The corners stand on a single strand. -/
theorem cornerSlices_run (done w : List Strand) :
    run (done ++ [Strand.single]) (cornerSlices done.length w) =
      some (done ++ w ++ [Strand.single]) := by
  induction w generalizing done with
  | nil => simp [cornerSlices]
  | cons c w ih =>
    have e : (Piece.vertex (cornerVertex 1 c) : signature.Piece).cod =
        [Strand.single, c, Strand.single] := by cases c <;> rfl
    have h₁ := step_append (done ++ [Strand.single]) []
      (.vertex (cornerVertex 1 c) : signature.Piece)
    have h₂ := step_append done [c, Strand.single] (.cap Strand.single : signature.Piece)
    have h₃ := ih (done ++ [c])
    rw [e] at h₁
    simp only [Piece.dom, Piece.cod, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append, List.length_append, List.length_cons, List.length_nil, zero_add]
      at h₁ h₂ h₃ ⊢
    rw [cornerSlices, runs_cons (S := signature), h₁, Option.bind_some, runs_cons (S := signature),
      h₂, Option.bind_some, h₃]

/-- The slices of the corners with the final arc. -/
theorem slicesOf_cornerLayers (done w : List Strand) :
    slicesOf (cornerLayers done w) =
      cornerSlices done.length w ++ [(done.length + w.length, .cap Strand.single)] := by
  induction w generalizing done with
  | nil => rfl
  | cons c w ih =>
    have h := ih (done ++ [c])
    cases c <;> simp_all [slicesOf, cornerLayers, cornerSlices, cornerVertex, Nat.add_assoc,
      Nat.add_comm 1]

/-- The slices of the middle corners with the final arc. -/
theorem slicesOf_middleLayers (last : Strand) (acc w : List Strand) :
    slicesOf (middleLayers last acc w) =
      cornerSlices acc.length w ++ [(acc.length + w.length, .cap Strand.single)] := by
  induction w generalizing acc with
  | nil => rfl
  | cons c w ih =>
    have h := ih (acc ++ [c])
    simp_all [slicesOf, middleLayers, cornerSlices, Nat.add_assoc, Nat.add_comm 1]

/-- The first corner of a face is a turned vertex. -/
theorem first_corner (c : Strand) :
    SliceIso (S := signature) [] [(0, .cup Strand.single), (1, .vertex (cornerVertex 1 c)),
      (0, .cap Strand.single)] [(0, .vertex (cornerVertex 2 c))] :=
  .of_execScript (os := [(0, .untwist)]) (by cases c <;> rfl)

/-- The last corner of a face can stand to the right of its side. -/
theorem last_corner (c : Strand) :
    SliceIso (S := signature) [Strand.single, Strand.single]
      [(1, .vertex (cornerVertex 1 c)), (0, .cap Strand.single), (1, .cap Strand.single)]
      [(2, .vertex (cornerVertex 0 c)), (1, .cap Strand.single), (0, .cap Strand.single)] :=
  .of_execScript (os := [(0, .twist (cornerVertex 0 c)), (3, .fromLeft), (2, .fromLeft),
    (1, .fromLeft), (0, .straightLeft)]) (by cases c <;> rfl)

/-- A face with its corners in a row is isotopic to the one whose outer corners are joined first. -/
theorem faceLayers_sliceIso (first : Strand) (mids : List Strand) (last : Strand) :
    SliceIso [] (slicesOf (G2.faceLayers (first :: mids ++ [last])))
      (slicesOf (BoundaryWebs.faceLayers first mids last)) := by
  have hv : run (S := signature) [] [(0, .vertex (cornerVertex 2 first))] =
      some [first, Strand.single, Strand.single] := by cases first <;> rfl
  have hm : run [first, Strand.single, Strand.single] (cornerSlices 1 mids) =
      some (first :: mids ++ [Strand.single, Strand.single]) := by
    simpa using runs_shift (cornerSlices_run [first] mids) [] [Strand.single]
  have h₁ := (first_corner first).append_right (cornerSlices 1 mids ++
    shift (first :: mids).length [(1, .vertex (cornerVertex 1 last)), (0, .cap Strand.single),
      (1, .cap Strand.single)])
  have h₂ := (((last_corner last).shift (first :: mids) []).append_left
    (by simpa using hm)).append_left hv
  have h₃ := ((SliceIso.exchange_apart (S := signature) [first] [] [] (cornerSlices_run [] mids)
    (b := [(1, .vertex (cornerVertex 0 last)), (0, .cap Strand.single)])
    (v := [Strand.single]) (v' := [Strand.single, last])
    (by cases last <;> rfl)).append_right [(mids.length + 1, .cap Strand.single)]).append_left hv
  have e₁ : slicesOf (G2.faceLayers (first :: mids ++ [last])) =
      [(0, .cup Strand.single), (1, .vertex (cornerVertex 1 first)), (0, .cap Strand.single)] ++
        (cornerSlices 1 mids ++ shift (first :: mids).length [(1, .vertex (cornerVertex 1 last)),
          (0, .cap Strand.single), (1, .cap Strand.single)]) := by
    have h := slicesOf_cornerLayers [] (first :: mids ++ [last])
    change (0, .cup Strand.single) :: slicesOf (cornerLayers [] (first :: mids ++ [last])) = _
    rw [h]
    simp [cornerSlices, cornerSlices_append, shift, Nat.add_comm, Nat.add_left_comm]
  have e₂ : slicesOf (BoundaryWebs.faceLayers first mids last) =
      (0, .vertex (cornerVertex 2 first)) :: (3, .vertex (cornerVertex 0 last)) ::
        (2, .cap Strand.single) ::
          (cornerSlices 1 mids ++ [(1 + mids.length, .cap Strand.single)]) := by
    have h := slicesOf_middleLayers last [first] mids
    change _ :: _ :: _ :: slicesOf (middleLayers last [first] mids) = _
    rw [h]
    rfl
  rw [e₁, e₂]
  refine h₁.trans (h₂.trans ?_)
  rw [shift_cornerSlices] at h₃
  simpa [shift, Nat.add_comm, Nat.add_left_comm] using h₃

/-- A face with one corner can start at its vertex. -/
theorem monogon_sliceIso (c : Strand) :
    SliceIso (S := signature) [] [(0, .vertex (cornerVertex 0 c)), (0, .cap Strand.single)]
      (slicesOf (G2.faceLayers [c])) :=
  .of_execScript (os := [(1, .bendLeft 0), (0, .fromRight), (1, .bendLeft 1), (2, .fromRight),
    (3, .fromRight), (4, .fromRight), (1, .untwist)]) (by cases c <;> rfl)

/-- A face with two single legs upwards is a bigon on a strand with its lower end bent up. -/
theorem bigon_up_sliceIso :
    SliceIso [] (slicesOf (G2.faceLayers [Strand.single, Strand.single]))
      ((0, .cup Strand.single) :: shift 1 (slicesOf (embedMap.layers bigonLayers))) :=
  .of_execScript (os := [(0, .untwist), (1, .bendLeft 0), (0, .fromRight), (3, .twist none),
    (6, .fromLeft), (5, .fromLeft), (4, .fromLeft), (3, .straightLeft)]) rfl

/-- A bigon on a strand is a face with two single legs upwards, the first of them bent down. -/
theorem bigon_down_sliceIso :
    SliceIso [Strand.single] (slicesOf (embedMap.layers bigonLayers))
      (shift 1 (slicesOf (G2.faceLayers [Strand.single, Strand.single])) ++
        [(0, .cap Strand.single)]) :=
  .of_execScript (os := [(1, .fromLeft), (1, .bendLeft 3), (4, .fromLeft), (5, .fromLeft),
    (2, .fromRight), (3, .fromRight), (4, .fromRight), (1, .untwist), (0, .twist none)]) rfl

/-- The exterior angle in degrees is sixty times the one in sixths of a turn. -/
theorem sum_formalAngle (w : List Strand) :
    (w.map fun c => 180 - formalAngle c).sum = 60 * exteriorAngle w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [exteriorAngle, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases c <;> simp [formalAngle, Nat.mul_add]

/-- The faces with three, four and five single legs contain each other in both drawings. -/
theorem polygon_slices (m : Fin 3) :
    slicesOf (embedMap.layers (polygonLayers (m.1 + 1))) =
      slicesOf (BoundaryWebs.faceLayers Strand.single (List.replicate (m.1 + 1) Strand.single)
        Strand.single) := by
  fin_cases m <;> rfl

/-- A web on both kinds of strands is non-elliptic in one sense exactly when it is in the other. -/
theorem isNonElliptic_iff_isNonEllipticWeb {s t : List signature.Colour}
    (c : signature.WebClass s t) : IsNonElliptic c ↔ IsNonEllipticWeb c := by
  refine forall_congr' fun d => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have face : ∀ w : List Strand, exteriorAngle w < 6 →
        ¬ Contains d (⟨_, G2.faceLayers_isWeb w⟩ : signature.Web [] w) := fun w hw =>
      h₃ w (by rw [sum_formalAngle]; omega)
    refine ⟨h₁, h₂, fun hc => face [] (by decide) hc, fun hc => ?_, fun hc => ?_, fun m hc => ?_,
      fun hc => ?_, fun first mids last _ hlt hc => ?_⟩
    · exact face [Strand.single] (by decide)
        (contains_trans hc (contains_of_slices (monogon_sliceIso Strand.single)))
    · exact face [Strand.single, Strand.single] (by decide)
        (contains_trans hc (contains_of_sliceIso (l := [Strand.single]) (r := []) (pre := [])
          rfl bigon_down_sliceIso))
    · have hi := (faceLayers_sliceIso Strand.single (List.replicate (m.1 + 1) Strand.single)
        Strand.single).symm
      rw [← polygon_slices m] at hi
      fin_cases m <;> exact face _ (by decide) (contains_trans hc (contains_of_slices hi))
    · exact face [Strand.double] (by decide)
        (contains_trans hc (contains_of_slices (monogon_sliceIso Strand.double)))
    · exact face _ hlt (contains_trans hc (contains_of_slices (faceLayers_sliceIso _ _ _).symm))
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    refine ⟨h₁, h₂, fun w hw hc => ?_⟩
    rw [sum_formalAngle] at hw
    rcases w with _ | ⟨first, w⟩
    · exact h₃ hc
    obtain rfl | ⟨mids, last, rfl⟩ := List.eq_nil_or_concat' w
    · cases first
      · exact h₄ (contains_trans hc (contains_of_slices (monogon_sliceIso Strand.single).symm))
      · exact h₇ (contains_trans hc (contains_of_slices (monogon_sliceIso Strand.double).symm))
    have hc' := contains_trans hc (contains_of_slices (w := ⟨_, BoundaryWebs.faceLayers_isWeb
      first mids last⟩) (faceLayers_sliceIso first mids last))
    by_cases hm : Strand.double ∈ first :: mids ++ [last]
    · exact h₈ first mids last hm (by rw [List.cons_append]; omega) hc'
    · obtain ⟨k, hk⟩ : ∃ k, mids = List.replicate k Strand.single :=
        ⟨_, List.eq_replicate_of_mem fun c hc => by cases c <;> simp_all⟩
      obtain rfl : first = Strand.single := by cases first <;> simp_all
      obtain rfl : last = Strand.single := by cases last <;> simp_all
      subst hk
      have hl := length_le_exteriorAngle (Strand.single :: (List.replicate k Strand.single ++
        [Strand.single]))
      simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil] at hl
      obtain rfl | hk := k.eq_zero_or_pos
      · exact h₅ (contains_trans hc (contains_of_sliceIso (l := [Strand.single]) (r := [])
          (pre := [(0, .cup Strand.single)]) (post := []) rfl
          (by rw [List.append_nil]; exact bigon_up_sliceIso)))
      · obtain ⟨m, rfl⟩ : ∃ m : Fin 3, k = m.1 + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
        have hi := SliceIso.refl [] (slicesOf (BoundaryWebs.faceLayers Strand.single
          (List.replicate (m.1 + 1) Strand.single) Strand.single))
        conv_rhs at hi => rw [← polygon_slices m]
        refine h₆ m ?_
        fin_cases m <;> exact contains_trans hc' (contains_of_slices hi)

/-- A web of single strands is non-elliptic exactly when it is so among all webs. -/
theorem isNonElliptic_single_iff {s t : List singleSignature.Colour}
    (c : singleSignature.WebClass s t) : IsNonElliptic c ↔ IsNonElliptic (embedMap.webClass c) :=
  (isNonElliptic_iff c).trans (isNonElliptic_iff_isNonEllipticWeb _).symm

/-- The labels of a single strand are six directions.  Those of a double strand are the six
directions between them, where one of its two ends is marked. -/
def Allowed (c : Strand) (a : Fin 6 × Bool) : Prop :=
  a.2 = true → c = Strand.double

instance (c : Strand) (a : Fin 6 × Bool) : Decidable (Allowed c a) :=
  inferInstanceAs (Decidable (_ → _))

/-- Directions of the strands: opposite at the two ends of a strand, a third of a turn apart at a
vertex of single strands and a sixth of a turn apart between the single strands at a vertex with a
double one, which has its marked end there. -/
def directions : signature.Piece → List (Fin 6 × Bool) → List (ZMod 3 × List (Fin 6 × Bool))
  | .cup Strand.single, _ => (List.finRange 6).map fun a => (1, [(a, false), (a + 3, false)])
  | .cup Strand.double, _ => (List.finRange 6).flatMap fun a =>
      [(1, [(a, false), (a + 3, true)]), (1, [(a, true), (a + 3, false)])]
  | .cap Strand.single, [a, b] => if b.1 = a.1 + 3 then [(1, [])] else []
  | .cap Strand.double, [a, b] => if b.1 = a.1 + 3 ∧ b.2 ≠ a.2 then [(1, [])] else []
  | .cap _, _ => []
  | .vertex none, _ =>
      (List.finRange 6).map fun a => (1, [(a, false), (a + 2, false), (a + 4, false)])
  | .vertex (some i), _ =>
      (List.finRange 6).map fun a => (1, [(a, false), (a + 1, false), (a + 3, true)].rotate i)

/-- The directions respect isotopy. -/
theorem isLabelling_directions : IsLabelling (S := signature) Allowed directions where
  cup := by decide +kernel
  cap := by decide +kernel
  vertex := by decide +kernel
  zigzagLeft := by decide +kernel
  zigzagRight := by decide +kernel
  turn := by decide +kernel

/-- A double edge between two vertices has no directions. -/
theorem directions_doubleEdge : ∀ a b : Fin 6 × Bool,
    Vanishes (evalTerms directions [(1, doubleEdgeLayers)] [a, b]) := by
  decide +kernel

/-- The number of directions of a loop of a double strand vanishes modulo three. -/
theorem directions_doubleLoop : Vanishes (evalTerms directions [(1, doubleLoopLayers)] []) := by
  decide +kernel

/-- An elliptic face has no directions, up to a multiple of three. -/
theorem directions_face : ∀ n < 6, ∀ w : Fin n → Strand,
    ((List.ofFn w).map fun c => 180 - formalAngle c).sum < 360 →
      Vanishes (evalTerms directions [(1, G2.faceLayers (List.ofFn w))] []) := by
  decide +kernel

/-- A web with directions that close up is non-elliptic. -/
theorem isNonElliptic_of_directions {t : List signature.Colour} (d : signature.Web [] t)
    (o : List (Fin 6 × Bool)) (hd : coeffOf (evalLayers directions d.1 []) o ≠ 0) :
    IsNonElliptic (Quot.mk _ d) := by
  intro d' hd'
  have hi : Contains d d' :=
    contains_of_slices (sliceIso_of_isotopic (Quot.eqvGen_exact hd')).symm
  have key : ∀ {x y : List signature.Colour} {w : signature.Web x y},
      (∀ τ, List.Forall₂ Allowed x τ → Vanishes (evalTerms directions [(1, w.1)] τ)) →
        ¬ Contains d' w := fun h hc =>
    isLabelling_directions.not_contains .nil o hd h (contains_trans hi hc)
  refine ⟨key fun τ hτ => ?_, key fun τ hτ => ?_, fun w hw => key fun τ hτ => ?_⟩
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hτ.length_eq.symm
    exact directions_doubleEdge a b
  · obtain rfl := List.forall₂_nil_left_iff.1 hτ
    exact directions_doubleLoop
  · obtain rfl := List.forall₂_nil_left_iff.1 hτ
    have hl := BoundaryWebs.length_le_exteriorAngle w
    rw [sum_formalAngle] at hw
    have h := directions_face w.length (by omega) w.get
    rw [List.ofFn_get, sum_formalAngle] at h
    exact h hw

/-- A face whose exterior angles add up to a full turn is non-elliptic. -/
theorem isNonElliptic_face {w : List Strand}
    (hw : (w.map fun c => 180 - formalAngle c).sum = 360) :
    IsNonElliptic (Quot.mk _ (⟨_, G2.faceLayers_isWeb w⟩ : signature.Web [] w)) := by
  have key : ∀ n < 7, ∀ w : Fin n → Strand,
      ((List.ofFn w).map fun c => 180 - formalAngle c).sum = 360 →
        ∃ o ∈ (evalLayers directions (G2.faceLayers (List.ofFn w)) []).map Prod.snd,
          coeffOf (evalLayers directions (G2.faceLayers (List.ofFn w)) []) o ≠ 0 := by
    decide +kernel
  have hl := BoundaryWebs.length_le_exteriorAngle w
  have hw' := hw
  rw [sum_formalAngle] at hw'
  have h := key w.length (by omega) w.get
  rw [List.ofFn_get] at h
  obtain ⟨o, -, ho⟩ := h hw
  exact isNonElliptic_of_directions _ o ho

end FurtherTheory.G2Spider

/-
Turned faces of G2 webs.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Faces

/-!
# Turned faces of G2 webs

A face whose last leg is bent around it to the first place is the face with the turned legs.

## Main results

* `FurtherNotions.G2Spider.contains_rotate`: a face contains every face with the same legs in cyclic
  order.
-/

namespace FurtherNotions.G2Spider

open PresentedBicategory Skein Skein.G2 Skein.G2.BoundaryWebs Skein.PlanarWebSignature
open FurtherTheory.G2Spider

/-- A face whose last leg is bent around it to the first place. -/
theorem turn_sliceIso (c : Strand) (w : List Strand) :
    SliceIso [] ((0, .cup c) :: shift 1 (slicesOf (G2.faceLayers (w ++ [c]))) ++
      [(w.length + 1, .cap c)]) (slicesOf (G2.faceLayers (c :: w))) := by
  have hp : run (S := signature) [] [(0, .cup c), (1, .cup Strand.single)] =
      some [c, Strand.single, Strand.single, c] := by cases c <;> rfl
  have hw : run [c, Strand.single, Strand.single, c] (cornerSlices 1 w) =
      some (c :: w ++ [Strand.single, Strand.single, c]) := by
    simpa using runs_shift (cornerSlices_run [c] w) [] [Strand.single, c]
  have ht : SliceIso (S := signature) [Strand.single, Strand.single, c]
      [(1, .vertex (cornerVertex 1 c)), (0, .cap Strand.single), (1, .cap Strand.single),
        (0, .cap c)]
      [(1, .vertex (cornerVertex 1 c)), (3, .cap Strand.single), (2, .cap c),
        (0, .cap Strand.single)] :=
    .of_execScript (os := [(1, .fromLeft), (2, .fromLeft)]) (by cases c <;> rfl)
  have hs : SliceIso (S := signature) [] [(0, .cup c), (1, .cup Strand.single),
      (2, .vertex (cornerVertex 1 c)), (4, .cap Strand.single), (3, .cap c)]
      [(0, .vertex (cornerVertex 2 c))] :=
    .of_execScript (os := [(2, .twist (cornerVertex 0 c)), (4, .fromLeft), (3, .fromLeft),
      (2, .straightLeft), (1, .fromLeft), (1, .twist (cornerVertex 2 c)), (4, .straightLeft),
      (3, .fromLeft), (2, .fromLeft), (1, .straightLeft), (0, .fromLeft), (1, .straightLeft)])
      (by cases c <;> rfl)
  have h₁ := ((ht.shift (c :: w) []).append_left (by simpa using hw)).append_left hp
  have h₂ := ((SliceIso.exchange_apart (S := signature) [c] [] [] (cornerSlices_run [] w)
    (b := [(0, .vertex (cornerVertex 1 c)), (2, .cap Strand.single), (1, .cap c)])
    (v := [Strand.single, c]) (v' := [Strand.single])
    (by cases c <;> rfl)).append_right [(w.length + 1, .cap Strand.single)]).append_left hp
  have h₃ := hs.append_right (cornerSlices 1 w ++ [(w.length + 1, .cap Strand.single)])
  have h₄ := (first_corner c).append_right
    (cornerSlices 1 w ++ [(w.length + 1, .cap Strand.single)])
  have hc : ∀ (i : ℕ) (x : signature.Slice) (l : List signature.Slice),
      shift i (x :: l) = (i + x.1, x.2) :: shift i l := fun _ _ _ => rfl
  have e₁ := slicesOf_cornerLayers [] (w ++ [c])
  have e₂ := slicesOf_cornerLayers [] (c :: w)
  change SliceIso [] ((0, .cup c) :: shift 1 ((0, .cup Strand.single) ::
      slicesOf (cornerLayers [] (w ++ [c]))) ++ [(w.length + 1, .cap c)])
    ((0, .cup Strand.single) :: slicesOf (cornerLayers [] (c :: w)))
  rw [e₁, e₂]
  simp only [hc, shift_append, shift_nil, shift_cornerSlices, cornerSlices_append, cornerSlices,
    List.length_cons, List.length_append, List.length_nil, List.nil_append, List.cons_append,
    List.append_assoc, Nat.add_zero, Nat.zero_add, Nat.add_comm 1, Nat.add_assoc,
    Nat.reduceAdd] at h₁ h₂ h₃ h₄ ⊢
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

/-- A face contains every face with the same legs in cyclic order. -/
theorem contains_rotate (w : List Strand) (i : ℕ) :
    Contains (⟨_, G2.faceLayers_isWeb w⟩ : signature.Web [] w)
      (⟨_, G2.faceLayers_isWeb (w.rotate i)⟩ : signature.Web [] (w.rotate i)) := by
  have refl : ∀ {w u : List Strand}, u = w →
      Contains (⟨_, G2.faceLayers_isWeb w⟩ : signature.Web [] w)
        (⟨_, G2.faceLayers_isWeb u⟩ : signature.Web [] u) := by
    rintro w _ rfl
    exact contains_of_slices (.refl _ _)
  induction i generalizing w with
  | zero => exact refl w.rotate_zero
  | succ i ih =>
    cases w with
    | nil => exact refl (List.rotate_nil _)
    | cons c w =>
      rw [List.rotate_cons_succ]
      refine contains_trans (contains_of_sliceIso (l := [c]) (r := [c]) (pre := [(0, .cup c)])
        (post := [(w.length + 1, .cap c)]) ?_ ?_) (ih (w ++ [c]))
      · cases c <;> rfl
      · simpa using (turn_sliceIso c w).symm

end FurtherNotions.G2Spider

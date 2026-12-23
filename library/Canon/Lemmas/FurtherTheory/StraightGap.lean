/-
Networks left and right of a straight string without boxes.
-/
import Canon.Lemmas.PlanarAlgebra.AddStrandInjective
import Canon.Lemmas.PlanarAlgebra.Charge

/-!
# A network does not cross a straight string

Erasing the straight string recovers the network, with the shading of its surroundings changed if
it stood right of the string.  For a closed network without boxes the charges for the two
shadings are opposite, so a network of non-zero charge stands on one side only.

## Main statements

* `FurtherTheory.addStrand_ne_addStrandLeft`: the two sides are distinct.
-/
namespace FurtherTheory

open PlanarAlgebraB PlanarAlgebraB.Erase

universe u

variable {L : ℕ → Type u}

/-- Without boxes, a window of free strings right of marked strings decorates a list of slices. -/
theorem erasure_right_window [∀ k, IsEmpty (L k)] {s : Bool} {w : List (Slice L)} {m m' : ℕ}
    {A A' : List Mark} (hv : Valid s m w m') (hA : RowAdv A A') :
    Erasure (A ++ List.replicate m Mark.free) (w.map (Slice.shift A.length))
      (A' ++ List.replicate m' Mark.free) (w.map (Slice.shift (nfree A))) := by
  induction w generalizing m A with
  | nil =>
    have e : m = m' := hv
    subst e
    exact .nil (hA.append (RowAdv.replicate_free m))
  | cons g w ih =>
    obtain ⟨hg, hv⟩ := hv
    obtain ⟨A₁, hA1, hA2⟩ := hA.dense
    have hle := hg.pos_add_top_le
    obtain ⟨i, κ⟩ := g
    have hle : i + Slice.top ((i, κ) : Slice L) ≤ m := hle
    have ih' := ih hv hA2
    rw [← hA1.length_eq, ← hA1.nfree_eq] at ih'
    have hcore : Core (Slice.shift A.length ((i, κ) : Slice L))
        (A₁ ++ List.replicate m Mark.free)
        (A₁ ++ List.replicate (m - Slice.top ((i, κ) : Slice L) + Slice.bot ((i, κ) : Slice L))
          Mark.free)
        [Slice.shift (nfree A) ((i, κ) : Slice L)] := by
      refine ⟨A₁ ++ List.replicate i Mark.free,
        List.replicate (m - i - Slice.top ((i, κ) : Slice L)) Mark.free,
        List.replicate (Slice.top ((i, κ) : Slice L)) Mark.free,
        List.replicate (Slice.bot ((i, κ) : Slice L)) Mark.free, false, ?_, ?_, ?_,
        Loc.of_free κ i, ?_, ?_⟩
      · simp only [List.append_assoc, List.append_cancel_left_eq, ← List.replicate_add]
        congr 1
        omega
      · simp only [List.append_assoc, List.append_cancel_left_eq, ← List.replicate_add]
        congr 1
        omega
      · rw [List.length_append, List.length_replicate, ← hA1.length_eq]
        rfl
      · intro h
        rcases κ with b | ⟨k, x⟩
        · exact absurd h Bool.false_ne_true
        · exact isEmptyElim x
      · rw [nfree_append, nfree_replicate_free, ← hA1.nfree_eq]
        rfl
    exact .cons (hA1.append (RowAdv.replicate_free m)) hcore ih'

/-- In a list of slices from `a` to `b` end points the charges for the two shadings add up to the
number of caps less the number of cups. -/
theorem two_mul_charge_add_charge_not {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (h : Valid s a w b) (t : Bool) :
    2 * (PlanarAlgebraB.charge t w + PlanarAlgebraB.charge (!t) w) = (b : ℤ) - a := by
  induction w generalizing a with
  | nil =>
    have e : a = b := h
    subst e
    simp [PlanarAlgebraB.charge_nil]
  | cons g w ih =>
    obtain ⟨hg, hv⟩ := h
    have := ih hv
    have hle := hg.pos_add_top_le
    rw [PlanarAlgebraB.charge_cons, PlanarAlgebraB.charge_cons]
    have hs : shade (!t) (g.1 + 1) = !shade t (g.1 + 1) := by
      induction g.1 + 1 with
      | zero => rfl
      | succ n ih => simp [shade, ih]
    obtain ⟨i, (_ | _) | x⟩ := g
    · simp [Slice.charge, Slice.top, Slice.bot, hs] at *
      cases shade t (i + 1) <;> simp <;> omega
    · simp [Slice.charge, Slice.top, Slice.bot, hs] at *
      cases shade t (i + 1) <;> simp <;> omega
    · simp [Slice.charge, Slice.top, Slice.bot] at *
      omega

/-- Without boxes a closed network of non-zero charge right of a straight string is no such
network left of it. -/
theorem addStrand_ne_addStrandLeft [∀ k, IsEmpty (L k)] {x : TangleB L false 0 0}
    (hx : x.charge ≠ 0) (y : TangleB L true 0 0) : x.addStrand ≠ y.addStrandLeft := by
  intro h
  obtain ⟨⟨w, hw⟩⟩ := y
  have hv : Valid false 0 w 0 := by
    clear h
    have : ∀ (a : ℕ) (v : List (Slice L)), Valid true a v 0 → Valid false a v 0 := by
      intro a v
      induction v generalizing a with
      | nil => exact id
      | cons g v ih =>
        rintro ⟨hg, hv⟩
        refine ⟨?_, ih _ hv⟩
        obtain ⟨i, (_ | _) | ⟨k, z⟩⟩ := g
        · exact hg
        · exact hg
        · exact isEmptyElim z
    exact this 0 w hw
  have hE := erasure_right_window (A := [Mark.dn 0]) (A' := [Mark.dn 1]) hw
    (.cons (.dn zero_lt_one) .nil)
  have hmem : TangleB.ofWord w hv ∈
      (TangleB.addStrandLeft (Quot.mk _ ⟨w, hw⟩ : TangleB L true 0 0)).eraseLast := by
    refine ⟨0, 1, w, hv, ?_, rfl⟩
    simpa [List.map_id'', Slice.shift] using hE
  rw [← h, TangleB.eraseLast_addStrand, Set.mem_singleton_iff] at hmem
  have hc : x.charge = PlanarAlgebraB.charge false w := by rw [← hmem]; rfl
  have hc' : x.charge = PlanarAlgebraB.charge true w := by
    rw [← TangleB.charge_addStrand x]
    exact (congrArg TangleB.charge h).trans
      (TangleB.charge_addStrandLeft (TangleB.ofWord w hw))
  have h2 := two_mul_charge_add_charge_not hw true
  simp only [Bool.not_true] at h2
  omega

end FurtherTheory

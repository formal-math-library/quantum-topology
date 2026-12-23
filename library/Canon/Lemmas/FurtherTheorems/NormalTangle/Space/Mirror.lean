/-
Mirror images of classes of framed tangles in space.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Mirror
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Classes
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Isotopies

/-!
# Mirror images of classes of framed tangles in space

`FurtherTheorems.FramedCurves.AreMirrored g g'`: a tangle with the class `g` has a mirror image with
the class `g'`.  This is so for vertical strands, cups, caps and crossings, and it is kept by
composition and by tensor products.
-/

open Set TangleB

namespace FurtherTheorems.FramedCurves

variable {a b c d : List Bool}

/-- A tangle with the class `g` has a mirror image with the class `g'`. -/
def AreMirrored (g : FramedHom a b) (g' : FramedHom b a) : Prop :=
  ∃ (N : FramedCurves 1 a b) (M : FramedCurves 1 b a), N.HasClass g ∧ M.HasClass g' ∧ M.IsMirror N

namespace AreMirrored

variable {g : FramedHom a b} {g' : FramedHom b a}

theorem symm (h : AreMirrored g g') : AreMirrored g' g := by
  obtain ⟨N, M, hN, hM, h⟩ := h
  exact ⟨M, N, hM, hN, h.symm⟩

/-- All mirror images of tangles with the class `g` have the class `g'`. -/
theorem hasClass (h : AreMirrored g g') {N : FramedCurves 1 a b} {M : FramedCurves 1 b a}
    (hN : N.HasClass g) (hM : M.IsMirror N) : M.HasClass g' := by
  obtain ⟨N', M', hN', hM', h⟩ := h
  exact hM'.of_isIsotopic (h.isIsotopic hM (hN'.isIsotopic hN))

theorem comp (h : AreMirrored g g') {f : FramedHom b c} {f' : FramedHom c b}
    (hf : AreMirrored f f') : AreMirrored (g.comp f) (f'.comp g') := by
  obtain ⟨N, -, hN, -⟩ := id h
  obtain ⟨P, -, hP, -⟩ := id hf
  obtain ⟨L, N', P', hNN', hPP', hL⟩ := exists_isStack N P
  have hN' := hN.of_isIsotopic hNN'
  have hP' := hP.of_isIsotopic hPP'
  obtain ⟨L', hL'⟩ := exists_isMirror L
  obtain ⟨M, hM⟩ := exists_isMirror N'
  obtain ⟨Q, hQ⟩ := exists_isMirror P'
  exact ⟨L, L', hN'.isStack hP' hL, (hf.hasClass hP' hQ).isStack (h.hasClass hN' hM)
    (hL.mirror hL' hM hQ), hL'⟩

theorem tensor (h : AreMirrored g g') {f : FramedHom c d} {f' : FramedHom d c}
    (hf : AreMirrored f f') : AreMirrored (g.tensor f) (g'.tensor f') := by
  obtain ⟨N, -, hN, -⟩ := id h
  obtain ⟨P, -, hP, -⟩ := id hf
  obtain ⟨L, N', P', hNN', hPP', hL⟩ := exists_isBeside N P
  have hN' := hN.of_isIsotopic hNN'
  have hP' := hP.of_isIsotopic hPP'
  obtain ⟨L', hL'⟩ := exists_isMirror L
  obtain ⟨M, hM⟩ := exists_isMirror N'
  obtain ⟨Q, hQ⟩ := exists_isMirror P'
  exact ⟨L, L', hN'.isBeside hP' hL, (h.hasClass hN' hM).isBeside (hf.hasClass hP' hQ)
    (hL.mirror hL' hM hQ), hL'⟩

theorem strands (a : List Bool) : AreMirrored (FramedHom.strands a) (FramedHom.strands a) := by
  obtain ⟨U, hU⟩ := exists_isUpright 1 a
  obtain ⟨M, hM⟩ := exists_isMirror U
  exact ⟨U, M, hasClass_of_isUpright hU, hasClass_of_isUpright (hM.isUpright hU), hM⟩

theorem cup (s : Bool) : AreMirrored (FramedHom.cup s) (FramedHom.cap' s) := by
  obtain ⟨M, N, -, hM, h, hN⟩ := exists_isCup s
  exact ⟨M, N, hM, hN, h⟩

theorem cup' : ∀ s : Bool, AreMirrored (FramedHom.cup' s) (FramedHom.cap s)
  | true => cup false
  | false => cup true

theorem crossing (p s t : Bool) :
    AreMirrored (FramedHom.crossing p s t) (FramedHom.crossing (!p) t s) := by
  have h (s t : Bool) :
    AreMirrored (FramedHom.crossing true s t) (FramedHom.crossing false t s) := by
    obtain ⟨M, N, -, hM, h, hN⟩ := exists_isCrossing s t
    exact ⟨M, N, hM, hN, h⟩
  cases p
  exacts [(h t s).symm, h s t]

end AreMirrored

end FurtherTheorems.FramedCurves

/-
Mirror images and vertical framed tangles.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Sides

/-!
# Mirror images and vertical framed tangles

## Main statements

* `FurtherTheorems.FramedCurves.exists_isMirror`, `FurtherTheorems.FramedCurves.IsMirror.isIsotopic`
* `FurtherTheorems.FramedCurves.isIsotopic_of_isUpright`: vertical tangles with the same signs are
  isotopic.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b c d w : List Bool}

section Mirror

variable {M M' : FramedCurves k a b} {N N' : FramedCurves k b a}

theorem exists_isMirror (N : FramedCurves k b a) : ∃ M : FramedCurves k a b, M.IsMirror N := by
  have h := N.isFamily_still.mirror
  refine ⟨h.curves 0, rfl, fun x j => ?_⟩
  have hx : mapCoord height (1 - ·) x.1 ∈ N.carrier := x.2
  change coordReflection height (N.frameAt (mapCoord height (1 - ·) x.1) j) = _
  rw [N.frameAt_eq hx]

/-- **Mirror images of isotopic tangles are isotopic.** -/
theorem IsMirror.isIsotopic (h : M.IsMirror N) (h' : M'.IsMirror N') (hN : N.IsIsotopic N') :
    M.IsIsotopic M' := by
  obtain ⟨T, f, hT, h0, h1⟩ := hN.exists_isFamily
  have key : ∀ {u : ℝ} {M : FramedCurves k a b} {N : FramedCurves k b a}, M.IsMirror N →
    Has T f u N →
      Has {y | (mapCoord height (1 - ·) y.1, y.2) ∈ T}
        (fun y j => coordReflection height (f (mapCoord height (1 - ·) y.1, y.2) j)) u M := by
    rintro u M N ⟨e, hM⟩ hN
    refine ⟨fun x => (hN.1 _).trans (Set.ext_iff.1 e x).symm, fun x hx => funext fun j => ?_⟩
    rw [hM ⟨x, hx⟩ j, ← hN.2]
  exact hT.mirror.isIsotopic (key h h0) (key h' h1)

end Mirror

section Upright

variable {M M' : FramedCurves k w w} {p : Fin w.length → ℝ}

/-- Vertical lines over moving points. -/
theorem isFamily_lines {q : Fin w.length → ℝ → ℝ} (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hm : ∀ u, StrictMono fun i => q i u) (h01 : ∀ i u, q i u ∈ Ioo (0 : ℝ) 1) :
    ∃ T f, IsFamily (k := k) w w T f ∧
      ∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) univ w fun i => q i u := by
  have hq' : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => q i z.2 := fun i => (hq i).comp contDiff_snd
  have hd : ∀ i (z : ℝ × ℝ), fderiv ℝ (fun z : ℝ × ℝ => q i z.2) z (1, 0) = 0 := fun i z =>
    fderiv_eq_zero_of_eventually (r := q i z.2) (hq' i) (.of_forall fun _ => rfl)
  exact ⟨_, _, isFamily_braid (fun z => hm z.2) hq' (fun i z => h01 i z.2)
    (fun i u t _ => ⟨rfl, hd i _⟩)
    fun i u t _ => ⟨rfl, hd i _⟩, fun u =>
      runs_braid (p := fun i => q i u) (fun z => hm z.2) hq' isOpen_univ
      fun _ _ _ => rfl⟩

theorem exists_runs_univ (hp : StrictMono p) (h01 : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    ∃ U : FramedCurves k w w, Runs U.carrier U.frameAt univ w p := by
  obtain ⟨T, f, hT, hr⟩ := isFamily_lines (k := k) (q := fun i _ => p i) (fun _ => contDiff_const)
    (fun _ => hp) fun i _ => h01 i
  exact ⟨hT.curves 0, (hr 0).congr fun x _ => ⟨Iff.rfl, fun hx => hT.curves_frameAt hx⟩⟩

/-- Upright tangles exist. -/
theorem exists_isUpright (k : ℕ) (w : List Bool) :
    ∃ U : FramedCurves k w w, U.framing.IsUpright univ := by
  have hm : StrictMono fun i : Fin w.length => (i + 1 : ℝ) / (w.length + 1) := fun i j hij => by
    have : (i : ℝ) < j := by exact_mod_cast hij
    exact (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)
  obtain ⟨U, hU⟩ := exists_runs_univ (k := k) hm fun i => ⟨by positivity, by
    have : (i : ℝ) < w.length := by exact_mod_cast i.2
    exact (div_lt_one (by positivity)).2 (by linarith)⟩
  exact ⟨U, (hU.isStandard hm).isUpright fun x hx => U.frameAt_eq hx⟩

theorem exists_runs_of_isUpright (h : M.framing.IsUpright univ) :
    ∃ p : Fin w.length → ℝ, StrictMono p ∧ Runs M.carrier M.frameAt univ w p :=
  (NormalFraming.isStandard h (mem_univ 0) M.hasSigns_bottom fun _ hx =>
    M.frameAt_eq hx).exists_runs

theorem Runs.mem_Ioo' {M : FramedCurves k a b} {s : Set ℝ} (h : Runs M.carrier M.frameAt s w p)
    {t : ℝ}
    (ht : t ∈ s) (i : Fin w.length) : p i ∈ Ioo (0 : ℝ) 1 :=
  Runs.mem_Ioo (u := 0) M.isFamily_still h ht i

theorem isIsotopic_of_runs {p' : Fin w.length → ℝ} (hp : StrictMono p) (hp' : StrictMono p')
    (h : Runs M.carrier M.frameAt univ w p) (h' : Runs M'.carrier M'.frameAt univ w p') :
    M.IsIsotopic M' := by
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, s u ≤ 1 := Real.smoothTransition.le_one
  have e0 : s 0 = 0 := Real.smoothTransition.zero
  have e1 : s 1 = 1 := Real.smoothTransition.one
  have hconv : ∀ {l m : ℝ} (z : ℝ), 0 < l → 0 < m → 0 < (1 - s z) * l + s z * m :=
    fun {l m} z hl hm => by
    rcases (hs0 z).eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hl
    · have := mul_nonneg (sub_nonneg.2 (hs1 z)) hl.le
      have := mul_pos h0 hm
      linarith
  have h1 := h.mem_Ioo' (mem_univ 0)
  have h2 := h'.mem_Ioo' (mem_univ 0)
  obtain ⟨T, f, hT, hr⟩ := isFamily_lines (k := k) (q := fun i u => (1 - s u) * p i + s u * p' i)
    (fun i => ((contDiff_const.sub hs).mul contDiff_const).add (hs.mul contDiff_const))
    (fun u i j hij => by
      have := hconv u (sub_pos.2 (hp hij)) (sub_pos.2 (hp' hij))
      simp only
      linarith) fun i u => ⟨hconv u (h1 i).1 (h2 i).1, by
      have := hconv u (sub_pos.2 (h1 i).2) (sub_pos.2 (h2 i).2)
      linarith⟩
  have key : ∀ {u : ℝ} {p : Fin w.length → ℝ} {M : FramedCurves k w w},
    Runs M.carrier M.frameAt univ w p →
      Runs {x | (x, u) ∈ T} (fun x => f (x, u)) univ w p → Has T f u M := fun {u p M} hM hT =>
    ⟨fun x => (hT.agree hM (mem_univ _)).1, fun x hx => ((hT.agree hM (mem_univ _)).2
      ((hT.agree hM (mem_univ _)).1.2 hx)).trans (M.frameAt_eq hx)⟩
  exact hT.isIsotopic (key h (by simpa [e0] using hr 0)) (key h' (by simpa [e1] using hr 1))

/-- Upright tangles with the same ends are isotopic. -/
theorem isIsotopic_of_isUpright (h : M.framing.IsUpright univ) (h' : M'.framing.IsUpright univ) :
    M.IsIsotopic M' := by
  obtain ⟨p, hp, h1⟩ := exists_runs_of_isUpright h
  obtain ⟨q, hq, h2⟩ := exists_runs_of_isUpright h'
  exact isIsotopic_of_runs hp hq h1 h2

end Upright

end FurtherTheorems.FramedCurves

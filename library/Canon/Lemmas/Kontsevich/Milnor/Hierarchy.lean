/-
The relation between the Kontsevich integral of a string picture and the Wirtinger–KZ system,
from the hierarchy of the integral with marks.
-/
import Canon.Lemmas.Kontsevich.Milnor.HierarchyG
import Canon.Lemmas.Kontsevich.Milnor.KontsevichLimit
import Canon.Lemmas.Kontsevich.Milnor.WordFeet

/-!
# The Kontsevich integral with marks and the Wirtinger–KZ system

Let `N` be a string picture with `m` strings.  The Kontsevich integral of `N` *with marks* is the
integral with `d` chords between the edges and with extra chords from the marks of a list `μ` to
an extra strand `*`, met along `*` in the order of the list.  It is only used through linear
functionals `L` on the space of diagrams on the `m` strands and `*` that vanish on the diagrams
with a cycle or a connected component with two legs on `*` (`Jacobi.Forest.starPart`), so here a
*marked integral* of `N` is a family of numbers `F L d μ` with the properties of the values of
such functionals on the integral with marks:

* with all marks at the top ends of the strings it is the value of `L` on the diagram of the
  chords of the marks stacked on the part of degree `d` of the Kontsevich integral; with one mark
  at the bottom end of a string it is the value on that part stacked on the chord of the string;
* a mark at a critical point may be put on either of its two edges;
* without chords it does not depend on the heights of the marks, and when the mark `(e, t)` moves
  down to `(e, t')` the value changes by `-(2πi)⁻¹` times the integral over the heights `s`
  between `t'` and `t` of the sum, over the other edges `f` at the height `s`, of the sign of `f`
  times the form of `(e, f)` times the difference of the family with one chord less at the
  markings with a new mark `(f, s)` right after and right before `(e, s)`.

The chords of the series of the marks of a solution `Θ` of the Wirtinger–KZ system, stacked on
the Kontsevich integral (`StringPicture.markTop`), satisfy the same hierarchy and have the same
values at the top.  Hence the two families agree, and at the bottom end of a string this is the
relation `Kontsevich.Milnor.kzRelation` between the Kontsevich integral and the solution, modulo
`starPart`.

## Main definitions

* `StringPicture.IsMarkedIntegral`: the properties of the Kontsevich integral with marks.

## Main results

* `StringPicture.IsMarkedIntegral.eq_apply_markTop`: a marked integral is the value of the
  functional on the chords of the series of the marks.
* `StringPicture.IsMarkedIntegral.kzRelation_mem_starPart`: the relation at the bottom end of a
  string.
* `StringPicture.IsMarkedIntegral.kzRelation_trunc_mem_starPart`: the same for the picture of a
  Morse string link cut off near the ends of its edges.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

variable {m : ℕ}

namespace StringPicture

variable (N : StringPicture m)

open Classical in
/-- The family of numbers `F L d μ`, for the linear functionals `L` on the diagrams on the strands
and the extra strand `*`, has the properties of the values of the functionals that vanish on
`starPart` on the Kontsevich integral of the string picture `N` with `d` chords and with chords
from the marks of the list `μ` to `*`: the values for marks at the top ends of the strings and
for one mark at the bottom end of a string; a mark at a critical point may be put on either of
its two edges; without chords the heights of the marks do not matter; and the change of the
value when a mark moves down along its edge is the integral of the hierarchy. -/
structure IsMarkedIntegral
    (F : (TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) → ℕ → List (Fin N.c × ℝ) → ℂ) : Prop where
  /-- All marks at the top ends of strings. -/
  top : ∀ L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ, starPart ℂ (starKinds m) ≤ LinearMap.ker L →
    ∀ d μ, (∀ x ∈ μ, N.IsTopMark x) →
      F L d μ = L (TangleSpace.stack ℂ (starKinds m) (starKinds_free m)
        (TangleSpace.of ℂ (starKinds m) (topDiagram (μ.map fun x => N.strand x.1)))
        (emb ℂ m (N.term d)))
  /-- One mark at the bottom end of a string. -/
  bot : ∀ L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ, starPart ℂ (starKinds m) ≤ LinearMap.ker L →
    ∀ d e, ¬ N.IsTip e →
      F L d [(e, N.lo e)] = L (TangleSpace.stack ℂ (starKinds m) (starKinds_free m)
        (emb ℂ m (N.term d)) (strutClass ℂ m (N.strand e)))
  /-- A mark at a critical point may be put on either of the two edges. -/
  tip : ∀ L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ, starPart ℂ (starKinds m) ≤ LinearMap.ker L →
    ∀ d μ₁ μ₂ q, N.IsTip q → N.IsMarking μ₁ → N.IsMarking μ₂ →
      F L d (μ₁ ++ (N.next q, N.tipLevel q) :: μ₂) = F L d (μ₁ ++ (q, N.tipLevel q) :: μ₂)
  /-- Without chords nothing depends on the heights of the marks. -/
  move_zero : ∀ L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ,
    starPart ℂ (starKinds m) ≤ LinearMap.ker L → ∀ μ₁ μ₂ e, N.IsMarking μ₁ → N.IsMarking μ₂ →
      ∀ t ∈ Icc (N.lo e) (N.hi e), ∀ t' ∈ Icc (N.lo e) (N.hi e),
        F L 0 (μ₁ ++ (e, t) :: μ₂) = F L 0 (μ₁ ++ (e, t') :: μ₂)
  /-- The hierarchy: moving a mark down along its edge. -/
  move_succ : ∀ L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ,
    starPart ℂ (starKinds m) ≤ LinearMap.ker L → ∀ d μ₁ μ₂ e, N.IsMarking μ₁ → N.IsMarking μ₂ →
      ∀ t' ∈ Icc (N.lo e) (N.hi e), ∀ t ∈ Icc (N.lo e) (N.hi e), t' ≤ t →
        F L (d + 1) (μ₁ ++ (e, t') :: μ₂) - F L (d + 1) (μ₁ ++ (e, t) :: μ₂) =
          -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ s in t'..t, ∑ f : Fin N.c,
            if f ≠ e ∧ N.Alive f s then
              N.dir f * N.form (e, f) s * (F L d (μ₁ ++ (e, s) :: (f, s) :: μ₂) -
                F L d (μ₁ ++ (f, s) :: (e, s) :: μ₂))
            else 0

namespace IsMarkedIntegral

variable {N} {F : (TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) → ℕ → List (Fin N.c × ℝ) → ℂ}
  {Θ : Fin N.c → ℝ → List (Fin m) → ℂ}

open Classical in
/-- A marked integral of a string picture with integrable forms is, on all markings, the value of
the functional on the chords of the series of the marks of a solution of the Wirtinger–KZ
system, stacked on the Kontsevich integral of the picture. -/
theorem eq_apply_markTop (hF : N.IsMarkedIntegral F) (hΘ : N.IsWirtingerKZ Θ)
    (hle : ∀ e, N.lo e ≤ N.hi e)
    (hlev : ∀ q, N.IsTip q → N.tipLevel q ∈ Icc (N.lo q) (N.hi q) ∧
      N.tipLevel q ∈ Icc (N.lo (N.next q)) (N.hi (N.next q)))
    (hint : ∀ e f : Fin N.c, e ≠ f → MeasureTheory.Integrable
      (fun s => if N.Alive e s ∧ N.Alive f s then N.form (e, f) s else 0))
    (L : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (hL : starPart ℂ (starKinds m) ≤ LinearMap.ker L)
    (d : ℕ) {μ : List (Fin N.c × ℝ)} (hμ : N.IsMarking μ) :
    F L d μ = L (N.markTop Θ (fun b => emb ℂ m (N.term b)) d μ) := by
  set Z : ℕ → TangleSpace ℂ (starKinds m) := fun b => emb ℂ m (N.term b) with hZ
  refine sub_eq_zero.1 (eq_zero_of_forall_move
    (fun d μ => F L d μ - L (N.markTop Θ Z d μ)) hle hlev ?_ ?_ ?_ d μ hμ)
  · -- marks at the top
    intro d μ hμ
    rw [hF.top L hL d μ hμ, markTop_of_isTopMark hΘ.first Z d hμ, sub_self]
  · -- tips
    intro d μ₁ μ₂ q hq h₁ h₂
    rw [hF.tip L hL d μ₁ μ₂ q hq h₁ h₂, hΘ.markTop_tip Z d μ₁ μ₂ hq]
  · -- moving one mark along its edge
    intro d ih μ₁ μ₂ e h₁ h₂
    have key : ∀ t' ∈ Icc (N.lo e) (N.hi e), ∀ t ∈ Icc (N.lo e) (N.hi e), t' ≤ t →
        F L d (μ₁ ++ (e, t') :: μ₂) - L (N.markTop Θ Z d (μ₁ ++ (e, t') :: μ₂)) =
          F L d (μ₁ ++ (e, t) :: μ₂) - L (N.markTop Θ Z d (μ₁ ++ (e, t) :: μ₂)) := by
      intro t' ht' t ht htt
      rcases d with _ | d
      · rw [hF.move_zero L hL μ₁ μ₂ e h₁ h₂ t' ht' t ht,
          hΘ.apply_markTop_zero_eq L Z h₁ h₂ e ht' ht]
      · have hFm := hF.move_succ L hL d μ₁ μ₂ e h₁ h₂ t' ht' t ht htt
        have hGm := hΘ.apply_markTop_succ_sub L hint Z d μ₁ μ₂ e ht' ht htt
        have hcongr : (∫ s in t'..t, ∑ f : Fin N.c,
              if f ≠ e ∧ N.Alive f s then
                N.dir f * N.form (e, f) s * (F L d (μ₁ ++ (e, s) :: (f, s) :: μ₂) -
                  F L d (μ₁ ++ (f, s) :: (e, s) :: μ₂))
              else 0) =
            ∫ s in t'..t, ∑ f : Fin N.c,
              if f ≠ e ∧ N.Alive f s then
                N.dir f * N.form (e, f) s *
                  (L (N.markTop Θ Z d (μ₁ ++ (e, s) :: (f, s) :: μ₂)) -
                    L (N.markTop Θ Z d (μ₁ ++ (f, s) :: (e, s) :: μ₂)))
              else 0 := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le htt] at hs
          have hse : s ∈ Icc (N.lo e) (N.hi e) := ⟨ht'.1.trans hs.1, hs.2.trans ht.2⟩
          refine Finset.sum_congr rfl fun f _ => ?_
          split_ifs with hf
          · have hsf : s ∈ Icc (N.lo f) (N.hi f) := ⟨hf.2.1.le, hf.2.2.le⟩
            have e₁ := ih d (Nat.lt_succ_self d) (μ₁ ++ (e, s) :: (f, s) :: μ₂)
              (h₁.insert (isMarking_cons.2 ⟨hsf, h₂⟩) hse)
            have e₂ := ih d (Nat.lt_succ_self d) (μ₁ ++ (f, s) :: (e, s) :: μ₂)
              (h₁.insert (isMarking_cons.2 ⟨hse, h₂⟩) hsf)
            simp only [sub_eq_zero] at e₁ e₂
            rw [e₁, e₂]
          · rfl
        rw [hcongr, ← hGm] at hFm
        linear_combination hFm
    intro t ht t' ht'
    rcases le_total t t' with h | h
    · exact key t ht t' ht' h
    · exact (key t' ht' t ht h).symm

open Classical in
/-- **The relation between the Kontsevich integral of a string picture and a solution of its
Wirtinger–KZ system**, from a marked integral: for the last edge `e` of a string, the part of
degree `d` of the integral stacked on the chord from the string to `*` is, modulo the diagrams
with a cycle or a connected component with two legs on `*`, the sum of the chords of the parts
of the series of the solution at the bottom end of the string, stacked on the parts of the
integral. -/
theorem kzRelation_mem_starPart (hF : N.IsMarkedIntegral F) (hΘ : N.IsWirtingerKZ Θ)
    (hle : ∀ e, N.lo e ≤ N.hi e)
    (hlev : ∀ q, N.IsTip q → N.tipLevel q ∈ Icc (N.lo q) (N.hi q) ∧
      N.tipLevel q ∈ Icc (N.lo (N.next q)) (N.hi (N.next q)))
    (hint : ∀ e f : Fin N.c, e ≠ f → MeasureTheory.Integrable
      (fun s => if N.Alive e s ∧ N.Alive f s then N.form (e, f) s else 0))
    (d : ℕ) {e : Fin N.c} (he : ¬ N.IsTip e) :
    kzRelation (N.strand e) d N.term (Θ e (N.lo e)) ∈ starPart ℂ (starKinds m) := by
  by_contra h
  obtain ⟨L, hL0, hL⟩ := Submodule.exists_le_ker_of_notMem h
  have h₁ := hF.bot L hL d e he
  have h₂ := hF.eq_apply_markTop hΘ hle hlev hint L hL d
    (μ := [(e, N.lo e)]) (isMarking_cons.2 ⟨⟨le_rfl, hle e⟩, isMarking_nil⟩)
  have h₃ : kzRelation (N.strand e) d N.term (Θ e (N.lo e)) =
      TangleSpace.stack ℂ (starKinds m) (starKinds_free m)
          (emb ℂ m (N.term d)) (strutClass ℂ m (N.strand e)) -
        N.markTop Θ (fun b => emb ℂ m (N.term b)) d [(e, N.lo e)] := by
    rw [markTop_singleton, kzRelation]
    simp only [topDeg, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact hL0 (by rw [h₃, map_sub, ← h₁, ← h₂, sub_self])

end IsMarkedIntegral

/-- In the picture of a Morse string link cut off by `η` near the ends of its edges, every edge
still has heights when `2 η` is at most the length of each interval of heights. -/
theorem trunc_lo_le_hi (M : StringPicture m) {η : ℝ} (hη : ∀ e, 2 * η ≤ M.hi e - M.lo e)
    (e : Fin M.c) : (M.trunc η).lo e ≤ (M.trunc η).hi e := by
  have := hη e
  change M.lo e + η ≤ M.hi e - η
  linarith

/-- In the picture of a Morse string link cut off by `η` near the ends of its edges, the level of
a critical point is an end of the intervals of heights of both of its edges. -/
theorem IsMorseLike.trunc_tipLevel_mem {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}
    (hM : M.IsMorseLike h p) {η : ℝ} (hη : ∀ e, 2 * η ≤ M.hi e - M.lo e) {q : Fin M.c}
    (hq : M.IsTip q) :
    (M.trunc η).tipLevel q ∈ Icc ((M.trunc η).lo q) ((M.trunc η).hi q) ∧
      (M.trunc η).tipLevel q ∈
        Icc ((M.trunc η).lo ((M.trunc η).next q)) ((M.trunc η).hi ((M.trunc η).next q)) := by
  have h₁ := hη q
  have h₂ := hη (M.next q)
  change (if M.up q then M.hi q - η else M.lo q + η) ∈ Icc (M.lo q + η) (M.hi q - η) ∧
    (if M.up q then M.hi q - η else M.lo q + η) ∈
      Icc (M.lo (M.next q) + η) (M.hi (M.next q) - η)
  by_cases hu : M.up q = true
  · have h₃ := hM.hi_next q hq hu
    rw [if_pos hu, h₃]
    exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
  · have hu' : M.up q = false := by simpa using hu
    have h₃ := hM.lo_next q hq hu'
    rw [if_neg hu, h₃]
    exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩

open Classical in
/-- **The relation at a fixed cut-off.**  For the picture `M` of a Morse string link cut off by
`η` near the ends of its edges, with integrable forms, a solution `Θ` of the Wirtinger–KZ system
of the cut-off picture and a marked integral of the cut-off picture: for the last edge `e` of a
string, the relation `kzRelation` between the parts of the Kontsevich integral of the cut-off
picture and the series of `Θ` at the bottom end of the string holds modulo the diagrams with a
cycle or a connected component with two legs on `*`. -/
theorem IsMarkedIntegral.kzRelation_trunc_mem_starPart {M : StringPicture m} {h : ℝ}
    {p : Fin m → ℂ} (hM : M.IsMorseLike h p) {η : ℝ} (hη : ∀ e, 2 * η ≤ M.hi e - M.lo e)
    (hint : ∀ e f : Fin M.c, e ≠ f → MeasureTheory.Integrable
      (fun s => if (M.trunc η).Alive e s ∧ (M.trunc η).Alive f s then
        (M.trunc η).form (e, f) s else 0))
    {F : (TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) → ℕ → List (Fin M.c × ℝ) → ℂ}
    (hF : (M.trunc η).IsMarkedIntegral F) {Θ : Fin M.c → ℝ → List (Fin m) → ℂ}
    (hΘ : (M.trunc η).IsWirtingerKZ Θ) (d : ℕ) {e : Fin M.c} (he : ¬ M.IsTip e) :
    kzRelation (M.strand e) d (M.trunc η).term (Θ e (M.lo e + η)) ∈ starPart ℂ (starKinds m) :=
  hF.kzRelation_mem_starPart hΘ (trunc_lo_le_hi M hη)
    (fun _ hq => hM.trunc_tipLevel_mem hη hq) hint d he

end StringPicture

end Milnor

end Kontsevich

end

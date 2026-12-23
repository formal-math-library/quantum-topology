/-
The variation of the holonomy of a regular family of pictures with levels.
-/
import Canon.Lemmas.Kontsevich.Invariance.RegularSlab
import Canon.Lemmas.Kontsevich.Invariance.RegularSlabVariation

/-!
# The variation of the holonomy of a regular family

The holonomy of a picture of a regular family with levels is the ordered product of the
holonomies of the slabs between consecutive levels.  The derivative in the parameter of the
holonomy of a slab is the connection along its upper level times the holonomy minus the
holonomy times the connection along its lower level.  By the Leibniz rule the terms of two
neighbouring slabs at their common level combine, and the derivative of the holonomy of the
family is the sum over the levels of the holonomy above the level, times the jump of the
connection along the level, times the holonomy below the level.

## Main results

* `PictureFamily.IsRegularOn.holAbove_eq_mul`, `PictureFamily.IsRegularOn.holBetween_eq_mul`:
  the holonomy is multiplicative at the levels.
* `PictureFamily.IsRegularOn.dHasDerivAt_holAbove`: the variation of the holonomy above a level.
* `PictureFamily.IsRegularOn.dHasDerivAt_hol`: the variation of the holonomy.
-/

open scoped ContDiff

open MeasureTheory Set KZAssociator

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture

variable (M : Picture)

/-- Clipping below twice is clipping below the higher level. -/
theorem clipBelow_clipBelow {a b : ℝ} (hab : b ≤ a) :
    (M.clipBelow b).clipBelow a = M.clipBelow a := by
  unfold clipBelow
  congr 1
  funext e
  rw [max_assoc, max_eq_right hab]

/-- Clipping above twice is clipping above the lower level. -/
theorem clipAbove_clipAbove {a c : ℝ} (hca : c ≤ a) :
    (M.clipAbove a).clipAbove c = M.clipAbove c := by
  unfold clipAbove
  congr 1
  funext e
  rw [min_assoc, min_eq_right hca]

/-- Clipping below a level under all edges does nothing. -/
theorem clipBelow_eq_self {b : ℝ} (h : ∀ e, b ≤ M.lo e) : M.clipBelow b = M := by
  unfold clipBelow
  cases M
  congr 1
  funext e
  exact max_eq_left (h e)

/-- Equal pictures have the same holonomy. -/
theorem hol_heq {M M' : Picture} (h : M = M') : HEq M.hol M'.hol := by
  subst h
  rfl

end Picture

namespace PictureFamily

variable {Q : PictureFamily} {U : Set ℝ} {n : ℕ} {lev : Fin n → ℝ → ℝ} {top bot : Fin Q.c → Fin n}

/-- The integrands of the words of the part between two levels of a picture of a regular family
are integrable. -/
theorem IsRegularOn.integrableOn_wordIntegrand_clip (h : Q.IsRegularOn U) {x : ℝ} (hx : x ∈ U)
    (a b : ℝ) (l : List (Fin Q.c × Fin Q.c)) :
    IntegrableOn ((((Q.pic x).clipBelow b).clipAbove a).wordIntegrand l.get)
      {τ | StrictAnti τ} :=
  Picture.integrableOn_wordIntegrand_clipAbove _ _ _ (measurableSet_strictAnti _)
    (Picture.integrableOn_wordIntegrand_clipBelow _ _ _ (measurableSet_strictAnti _)
      (h.integrableOn_wordIntegrand hx _))

/-- The holonomy above a level is the holonomy above a higher level times the holonomy between
the two levels. -/
theorem IsRegularOn.holAbove_eq_mul (h : Q.IsRegularOn U) {x : ℝ} (hx : x ∈ U) {b c : ℝ}
    (hbc : b ≤ c) : Q.holAbove x b = Q.holAbove x c * Q.holBetween x c b := by
  have key := Picture.hol_eq_holAbove_mul_holBelow ((Q.pic x).clipBelow b) c fun l =>
    Picture.integrableOn_wordIntegrand_clipBelow _ _ _ (measurableSet_strictAnti _)
      (h.integrableOn_wordIntegrand hx _)
  have e1 : ((Q.pic x).clipBelow b).holAbove c = Q.holAbove x c :=
    eq_of_heq (Picture.hol_heq (Picture.clipBelow_clipBelow _ hbc))
  exact key.trans (congrArg₂ (· * ·) e1 rfl)

/-- The holonomy between two levels is the product of the holonomies above and below a level in
between. -/
theorem IsRegularOn.holBetween_eq_mul (h : Q.IsRegularOn U) {x : ℝ} (hx : x ∈ U) {a b c : ℝ}
    (hbc : b ≤ c) (hca : c ≤ a) :
    Q.holBetween x a b = Q.holBetween x a c * Q.holBetween x c b := by
  have key := Picture.hol_eq_holAbove_mul_holBelow (((Q.pic x).clipBelow b).clipAbove a) c
    fun l => h.integrableOn_wordIntegrand_clip hx a b l
  have e1 : (((Q.pic x).clipBelow b).clipAbove a).holAbove c = Q.holBetween x a c :=
    eq_of_heq (Picture.hol_heq
      (congrArg (fun P : Picture => P.clipAbove a) (Picture.clipBelow_clipBelow _ hbc)))
  have e2 : (((Q.pic x).clipBelow b).clipAbove a).holBelow c = Q.holBetween x c b :=
    eq_of_heq (Picture.hol_heq (Picture.clipAbove_clipAbove _ hca))
  exact key.trans (congrArg₂ (· * ·) e1 e2)

/-- Above the highest level the holonomy is `1`. -/
theorem HasLevelsOn.holAbove_eq_one (hl : Q.HasLevelsOn U lev top bot) {x : ℝ} (hx : x ∈ U)
    {i : Fin n} (hi : ∀ e, i ≤ top e) : Q.holAbove x (lev i x) = 1 := by
  refine Picture.hol_eq_one_of_hi_le_lo _ fun e => ?_
  have h1 : Q.hi e x ≤ lev i x := by
    rw [hl.hi_eq x hx e]
    exact hl.lev_anti x hx (hi e)
  exact h1.trans (le_max_right _ _)

/-- Below the lowest level the holonomy is `1`. -/
theorem HasLevelsOn.holBelow_eq_one (hl : Q.HasLevelsOn U lev top bot) {x : ℝ} (hx : x ∈ U)
    {i : Fin n} (hi : ∀ e, bot e ≤ i) : Q.holBelow x (lev i x) = 1 := by
  refine Picture.hol_eq_one_of_hi_le_lo _ fun e => ?_
  have h1 : lev i x ≤ Q.lo e x := by
    rw [hl.lo_eq x hx e]
    exact hl.lev_anti x hx (hi e)
  exact (min_le_right _ _).trans h1

/-- The holonomy above the lowest level is the whole holonomy. -/
theorem HasLevelsOn.holAbove_eq_hol (hl : Q.HasLevelsOn U lev top bot) {x : ℝ} (hx : x ∈ U)
    {i : Fin n} (hi : ∀ e, bot e ≤ i) : Q.holAbove x (lev i x) = Q.hol x := by
  have h1 : ∀ e, lev i x ≤ (Q.pic x).lo e := fun e => by
    show lev i x ≤ Q.lo e x
    rw [hl.lo_eq x hx e]
    exact hl.lev_anti x hx (hi e)
  exact eq_of_heq (Picture.hol_heq (Picture.clipBelow_eq_self _ h1))

/-- The holonomy between a level and the lowest level is the holonomy below the level. -/
theorem HasLevelsOn.holBetween_eq_holBelow (hl : Q.HasLevelsOn U lev top bot) {x : ℝ}
    (hx : x ∈ U) {i : Fin n} (hi : ∀ e, bot e ≤ i) (a : ℝ) :
    Q.holBetween x a (lev i x) = Q.holBelow x a := by
  have h1 : ∀ e, lev i x ≤ (Q.pic x).lo e := fun e => by
    show lev i x ≤ Q.lo e x
    rw [hl.lo_eq x hx e]
    exact hl.lev_anti x hx (hi e)
  exact eq_of_heq (Picture.hol_heq
    (congrArg (fun P : Picture => P.clipAbove a) (Picture.clipBelow_eq_self _ h1)))

/-- The variation of the holonomy of the part of a regular family above one of its levels. -/
theorem IsRegularOn.dHasDerivAt_holAbove {N : ℕ} {lev : Fin (N + 1) → ℝ → ℝ}
    {top bot : Fin Q.c → Fin (N + 1)} (h : Q.IsRegularOn U)
    (hl : Q.HasLevelsOn U lev top bot) (hU : IsOpen U) {ξ : ℝ} (hξ : ξ ∈ U) (k : Fin (N + 1)) :
    DHasDerivAt (StrandChord.ChordAlgebra.degreePart ℂ (Fin Q.c))
      (fun x => Q.holAbove x (lev k x))
      ((∑ i : Fin (N + 1), if i < k then
          Q.holAbove ξ (lev i ξ) *
            GradedCompletion.ofHomogeneous _ 1
              (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
            Q.holBetween ξ (lev i ξ) (lev k ξ) else 0) -
        Q.holAbove ξ (lev k ξ) *
          GradedCompletion.ofHomogeneous _ 1 (Q.aboveTerm lev top bot k ξ)) ξ := by
  induction k using Fin.induction with
  | zero =>
    have h0 : ∀ e, (0 : Fin (N + 1)) ≤ top e := fun e => Fin.zero_le _
    have hev : (fun x => Q.holAbove x (lev 0 x)) =ᶠ[nhds ξ] fun _ => 1 := by
      filter_upwards [hU.mem_nhds hξ] with x hx
      exact hl.holAbove_eq_one hx h0
    have hz : (∑ i : Fin (N + 1), if i < 0 then
          Q.holAbove ξ (lev i ξ) *
            GradedCompletion.ofHomogeneous _ 1
              (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
            Q.holBetween ξ (lev i ξ) (lev 0 ξ) else 0) -
        Q.holAbove ξ (lev 0 ξ) *
          GradedCompletion.ofHomogeneous _ 1 (Q.aboveTerm lev top bot 0 ξ) = 0 := by
      rw [aboveTerm_eq_zero Q lev top bot h0, map_zero, mul_zero, sub_zero]
      exact Finset.sum_eq_zero fun i _ => if_neg (Fin.not_lt_zero i)
    rw [hz]
    exact (DHasDerivAt.const 1 ξ).congr_of_eventuallyEq hev
  | succ k ih =>
    have hij : ((k.castSucc : Fin (N + 1)) : ℕ) + 1 = k.succ := by simp
    have hle : ∀ x ∈ U, lev k.succ x ≤ lev k.castSucc x := fun x hx =>
      hl.lev_anti x hx (Fin.castSucc_lt_succ (i := k)).le
    have hev : (fun x => Q.holAbove x (lev k.succ x)) =ᶠ[nhds ξ] fun x =>
        Q.holAbove x (lev k.castSucc x) *
          slabHol (chordLetter Q.c) (Q.slabForm top bot k.castSucc) (lev k.castSucc)
            (lev k.succ) x := by
      filter_upwards [hU.mem_nhds hξ] with x hx
      rw [h.holAbove_eq_mul hx (hle x hx), h.hol_clip_slab hl hx hij]
    have hS := h.dHasDerivAt_slabHol hl hU hξ hij
    have hmul := (ih.mul hS).congr_of_eventuallyEq hev
    convert hmul using 1
    have hP : Q.holAbove ξ (lev k.succ ξ) = Q.holAbove ξ (lev k.castSucc ξ) *
        slabHol (chordLetter Q.c) (Q.slabForm top bot k.castSucc) (lev k.castSucc)
          (lev k.succ) ξ := by
      rw [h.holAbove_eq_mul hξ (hle ξ hξ), h.hol_clip_slab hl hξ hij]
    have hB : ∀ i : Fin (N + 1), i ≤ k.castSucc →
        Q.holBetween ξ (lev i ξ) (lev k.succ ξ) = Q.holBetween ξ (lev i ξ) (lev k.castSucc ξ) *
          slabHol (chordLetter Q.c) (Q.slabForm top bot k.castSucc) (lev k.castSucc)
            (lev k.succ) ξ := by
      intro i hi
      rw [h.holBetween_eq_mul hξ (hle ξ hξ) (hl.lev_anti ξ hξ hi),
        h.hol_clip_slab hl hξ hij]
    have hBself : Q.holBetween ξ (lev k.castSucc ξ) (lev k.succ ξ) =
        slabHol (chordLetter Q.c) (Q.slabForm top bot k.castSucc) (lev k.castSucc)
          (lev k.succ) ξ := h.hol_clip_slab hl hξ hij
    have hsum : (∑ i : Fin (N + 1), if i < k.succ then
          Q.holAbove ξ (lev i ξ) *
            GradedCompletion.ofHomogeneous _ 1
              (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
            Q.holBetween ξ (lev i ξ) (lev k.succ ξ) else 0) =
        (∑ i : Fin (N + 1), if i < k.castSucc then
          Q.holAbove ξ (lev i ξ) *
            GradedCompletion.ofHomogeneous _ 1
              (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
            Q.holBetween ξ (lev i ξ) (lev k.castSucc ξ) else 0) *
          slabHol (chordLetter Q.c) (Q.slabForm top bot k.castSucc) (lev k.castSucc)
            (lev k.succ) ξ +
        Q.holAbove ξ (lev k.castSucc ξ) *
            GradedCompletion.ofHomogeneous _ 1
              (Q.belowTerm lev top bot k.castSucc ξ - Q.aboveTerm lev top bot k.castSucc ξ) *
          slabHol (chordLetter Q.c) (Q.slabForm top bot k.castSucc) (lev k.castSucc)
            (lev k.succ) ξ := by
      have hterm : ∀ i : Fin (N + 1), (if i < k.succ then
          Q.holAbove ξ (lev i ξ) *
            GradedCompletion.ofHomogeneous _ 1
              (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
            Q.holBetween ξ (lev i ξ) (lev k.succ ξ) else 0) =
          (if i < k.castSucc then
            Q.holAbove ξ (lev i ξ) *
              GradedCompletion.ofHomogeneous _ 1
                (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
              Q.holBetween ξ (lev i ξ) (lev k.castSucc ξ) else 0) *
            slabHol (chordLetter Q.c) (Q.slabForm top bot k.castSucc) (lev k.castSucc)
              (lev k.succ) ξ +
          if i = k.castSucc then
            Q.holAbove ξ (lev i ξ) *
              GradedCompletion.ofHomogeneous _ 1
                (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
            slabHol (chordLetter Q.c) (Q.slabForm top bot k.castSucc) (lev k.castSucc)
              (lev k.succ) ξ else 0 := by
        intro i
        rcases lt_trichotomy i k.castSucc with hlt | heq | hgt
        · rw [if_pos (hlt.trans Fin.castSucc_lt_succ), if_pos hlt, if_neg hlt.ne,
            add_zero, hB i hlt.le, mul_assoc, mul_assoc, mul_assoc]
        · subst heq
          rw [if_pos Fin.castSucc_lt_succ, if_neg (lt_irrefl _), if_pos rfl, zero_mul, zero_add,
            hBself]
        · have hnot : ¬ i < k.succ := fun hlt => absurd (Fin.le_castSucc_iff.2 hlt) (not_le.2 hgt)
          rw [if_neg hnot, if_neg (not_lt.2 hgt.le), if_neg hgt.ne', zero_mul, add_zero]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_ite_eq' Finset.univ k.castSucc, if_pos (Finset.mem_univ _)]
    rw [hsum, hP, map_sub]
    have ring_id : ∀ s₀ S P b₁ a₁ a₂ : StrandChord.CompletedChordAlgebra ℂ (Fin Q.c),
        s₀ * S + P * (b₁ - a₁) * S - P * S * a₂ =
          (s₀ - P * a₁) * S + P * (b₁ * S - S * a₂) := by
      intro s₀ S P b₁ a₁ a₂
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    exact ring_id _ _ _ _ _ _

/-- **The variation formula in the algebra of chord diagrams.**  The holonomy of a regular
family of pictures with levels is differentiable in the parameter, and its derivative is the
sum over the levels of the holonomy of the part above the level, times the jump of the
connection along the level, times the holonomy of the part below the level. -/
theorem IsRegularOn.dHasDerivAt_hol (h : Q.IsRegularOn U) (hl : Q.HasLevelsOn U lev top bot)
    (hU : IsOpen U) {ξ : ℝ} (hξ : ξ ∈ U) :
    DHasDerivAt (StrandChord.ChordAlgebra.degreePart ℂ (Fin Q.c)) Q.hol
      (∑ i : Fin n, Q.holAbove ξ (lev i ξ) *
        GradedCompletion.ofHomogeneous _ 1
          (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
        Q.holBelow ξ (lev i ξ)) ξ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no levels: no edges, the holonomy is constant
    have hE : ∀ e : Fin Q.c, False := fun e => (top e).elim0
    have hconst : Q.hol = fun _ => 1 := by
      funext x
      exact Picture.hol_eq_one_of_hi_le_lo _ fun e => (hE e).elim
    rw [hconst, Finset.univ_eq_empty, Finset.sum_empty]
    exact DHasDerivAt.const 1 ξ
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have hlast : ∀ e, bot e ≤ Fin.last N := fun e => Fin.le_last _
    have hev : Q.hol =ᶠ[nhds ξ] fun x => Q.holAbove x (lev (Fin.last N) x) := by
      filter_upwards [hU.mem_nhds hξ] with x hx
      exact (hl.holAbove_eq_hol hx hlast).symm
    have key := (h.dHasDerivAt_holAbove hl hU hξ (Fin.last N)).congr_of_eventuallyEq hev
    convert key using 1
    have hterm : ∀ i : Fin (N + 1), Q.holAbove ξ (lev i ξ) *
          GradedCompletion.ofHomogeneous _ 1
            (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
          Q.holBelow ξ (lev i ξ) =
        (if i < Fin.last N then
          Q.holAbove ξ (lev i ξ) *
            GradedCompletion.ofHomogeneous _ 1
              (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
            Q.holBetween ξ (lev i ξ) (lev (Fin.last N) ξ) else 0) +
        if i = Fin.last N then
          -(Q.holAbove ξ (lev i ξ) *
            GradedCompletion.ofHomogeneous _ 1 (Q.aboveTerm lev top bot i ξ)) else 0 := by
      intro i
      rcases (Fin.le_last i).lt_or_eq with hlt | heq
      · rw [if_pos hlt, if_neg hlt.ne, add_zero, hl.holBetween_eq_holBelow hξ hlast]
      · subst heq
        rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, hl.holBelow_eq_one hξ hlast, mul_one,
          belowTerm_eq_zero Q lev top bot hlast, zero_sub, map_neg]
        exact mul_neg (α := StrandChord.CompletedChordAlgebra ℂ (Fin Q.c)) _ _
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ (Fin.last N), if_pos (Finset.mem_univ _), sub_eq_add_neg]

end PictureFamily

end Invariance

end Kontsevich

end

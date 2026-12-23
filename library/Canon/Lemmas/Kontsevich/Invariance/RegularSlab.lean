/-
The part of a picture between two consecutive levels has the holonomy of the slab.
-/
import Canon.Lemmas.Kontsevich.Invariance.PictureHolonomy
import Canon.Lemmas.Kontsevich.Invariance.RegularIntegrable
import Canon.Lemmas.Kontsevich.Invariance.SlabVariation
import Canon.Lemmas.Kontsevich.Invariance.Levels

/-!
# The holonomy of a slab of a picture

In the part of a picture of a regular family between two consecutive levels an edge is alive
exactly when it lives throughout the slab, and then at all heights of the slab.  Peeling the
letters of a word one by one from the top identifies the iterated integrals of this part of
the picture with the iterated integrals of the forms of the slab, so that its holonomy is the
holonomy of the slab.

## Main results

* `Picture.listIntegral_cons`: peeling the highest letter of a word given as a list.
* `PictureFamily.IsRegularOn.hol_clip_slab`: the holonomy between two consecutive levels is the
  holonomy of the slab.
-/

open scoped ContDiff

open MeasureTheory Set KZAssociator

noncomputable section

namespace Kontsevich

namespace Invariance

namespace PictureFamily

variable {Q : PictureFamily} {U : Set ℝ} {n : ℕ} {lev : Fin n → ℝ → ℝ}
  {top bot : Fin Q.c → Fin n}

/-- Peeling off the first letter of a word given as a list: the iterated integral of the list
is the integral, over the common heights `t` of the two edges of its first letter, of the form
of that letter times the iterated integral of the rest of the list below `t`. -/
theorem _root_.Kontsevich.Invariance.Picture.listIntegral_cons (M : Picture)
    (q : Fin M.c × Fin M.c) (l : List (Fin M.c × Fin M.c))
    (hint : IntegrableOn (M.wordIntegrand (q :: l).get) {τ | StrictAnti τ}) :
    M.listIntegral (q :: l) = ∫ t in {t | M.Alive q.1 t ∧ M.Alive q.2 t},
      M.form q t * (M.clipAbove t).listIntegral l :=
  M.wordIntegral_succ (q :: l).get hint

/-- Cutting a picture below a height and then below a smaller height gives the iterated
integrals of the picture cut below the smaller height. -/
theorem _root_.Kontsevich.Invariance.Picture.listIntegral_clipAbove_clipAbove (M : Picture)
    {s t : ℝ} (hts : t ≤ s) (l : List (Fin M.c × Fin M.c)) :
    ((M.clipAbove s).clipAbove t).listIntegral l = (M.clipAbove t).listIntegral l := by
  have hf : (fun e => min (min (M.hi e) s) t) = fun e => min (M.hi e) t :=
    funext fun e => by rw [min_assoc, min_eq_right hts]
  show Picture.listIntegral
    (Picture.mk M.c M.up M.lo (fun e => min (min (M.hi e) s) t) M.pos) l = _
  rw [hf]
  rfl

/-- In the part of a picture between two consecutive levels and below a height `s` of the slab,
an edge has the height `t` exactly when it lives throughout the slab and `t` lies between the
lower level and `s`. -/
theorem HasLevelsOn.alive_clip_iff (hl : Q.HasLevelsOn U lev top bot) {ξ : ℝ} (hξ : ξ ∈ U)
    {i j : Fin n} (hij : (i : ℕ) + 1 = j) {s : ℝ} (hs : s ≤ lev i ξ) (e : Fin Q.c) (t : ℝ) :
    (((Q.pic ξ).clipBelow (lev j ξ)).clipAbove s).Alive e t ↔
      (top e ≤ i ∧ i < bot e) ∧ lev j ξ < t ∧ t < s := by
  have hanti := hl.lev_anti ξ hξ
  show max (Q.lo e ξ) (lev j ξ) < t ∧ t < min (Q.hi e ξ) s ↔ _
  rw [hl.lo_eq ξ hξ e, hl.hi_eq ξ hξ e, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, h2, h4⟩
    · by_contra hcon
      have hlt := Fin.lt_def.1 (not_le.1 hcon)
      have hle : j ≤ top e := Fin.le_def.2 (by omega)
      have a1 : lev (top e) ξ ≤ lev j ξ := hanti hle
      linarith
    · by_contra hcon
      have a1 : lev i ξ ≤ lev (bot e) ξ := hanti (not_lt.1 hcon)
      linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hlt := Fin.lt_def.1 h2
    have hle : j ≤ bot e := Fin.le_def.2 (by omega)
    have a1 : lev i ξ ≤ lev (top e) ξ := hanti h1
    have a2 : lev (bot e) ξ ≤ lev j ξ := hanti hle
    exact ⟨⟨by linarith, h3⟩, by linarith, h4⟩

/-- The iterated integrals of the part of a picture of a regular family between two consecutive
levels and below a height `s` of the slab are the iterated integrals, from the lower level to
`s`, of the forms of the edges that live throughout the slab. -/
theorem IsRegularOn.listIntegral_clip_slab (h : Q.IsRegularOn U)
    (hl : Q.HasLevelsOn U lev top bot) {ξ : ℝ} (hξ : ξ ∈ U) {i j : Fin n}
    (hij : (i : ℕ) + 1 = j) (l : List (Fin Q.c × Fin Q.c)) :
    ∀ s ∈ Icc (lev j ξ) (lev i ξ),
      (((Q.pic ξ).clipBelow (lev j ξ)).clipAbove s).listIntegral l =
        iterInt (fun q => Q.slabForm top bot i q ξ) l s (lev j ξ) := by
  induction l with
  | nil => exact fun s _ => Picture.listIntegral_nil _
  | cons q l ih =>
    intro s hs
    have hint : IntegrableOn ((((Q.pic ξ).clipBelow (lev j ξ)).clipAbove s).wordIntegrand
        (q :: l).get) {τ | StrictAnti τ} :=
      Picture.integrableOn_wordIntegrand_clipAbove _ _ s (measurableSet_strictAnti _)
        (Picture.integrableOn_wordIntegrand_clipBelow _ _ (lev j ξ)
          (measurableSet_strictAnti _) (h.integrableOn_wordIntegrand hξ _))
    refine (Picture.listIntegral_cons (((Q.pic ξ).clipBelow (lev j ξ)).clipAbove s) q l
      hint).trans ?_
    show _ = ∫ t in (lev j ξ)..s, Q.slabForm top bot i q ξ t *
      iterInt (fun q => Q.slabForm top bot i q ξ) l t (lev j ξ)
    by_cases hq : (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2
    · have hset : {t | (((Q.pic ξ).clipBelow (lev j ξ)).clipAbove s).Alive q.1 t ∧
          (((Q.pic ξ).clipBelow (lev j ξ)).clipAbove s).Alive q.2 t} = Ioo (lev j ξ) s := by
        ext t
        simp only [Set.mem_ofPred_eq, hl.alive_clip_iff hξ hij hs.2, mem_Ioo]
        exact ⟨fun hh => hh.1.2, fun hh => ⟨⟨hq.1, hh⟩, hq.2, hh⟩⟩
      rw [hset, intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have h1 := (Picture.listIntegral_clipAbove_clipAbove ((Q.pic ξ).clipBelow (lev j ξ))
        ht.2.le l).trans (ih t ⟨ht.1.le, ht.2.le.trans hs.2⟩)
      have h2 : Q.slabForm top bot i q ξ t = (Q.pic ξ).form q t := if_pos hq
      rw [h2]
      exact congrArg (fun x => (Q.pic ξ).form q t * x) h1
    · have hset : {t | (((Q.pic ξ).clipBelow (lev j ξ)).clipAbove s).Alive q.1 t ∧
          (((Q.pic ξ).clipBelow (lev j ξ)).clipAbove s).Alive q.2 t} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, hl.alive_clip_iff hξ hij hs.2, mem_empty_iff_false,
          iff_false]
        exact fun hh => hq ⟨hh.1.1, hh.2.1⟩
      have hφ : ∀ t, Q.slabForm top bot i q ξ t = 0 := fun t => if_neg hq
      rw [hset, Measure.restrict_empty, integral_zero_measure]
      simp only [hφ, zero_mul, intervalIntegral.integral_zero]

/-- Between two consecutive levels a picture of a regular family with levels has the holonomy
of the slab: the iterated integral of every word in the part of the picture between the level
number `i` and the next level below it is the iterated integral, from the lower level to the
upper one, of the forms of the pairs of edges that live throughout the slab. -/
theorem IsRegularOn.hol_clip_slab (h : Q.IsRegularOn U) (hl : Q.HasLevelsOn U lev top bot)
    {ξ : ℝ} (hξ : ξ ∈ U) {i j : Fin n} (hij : (i : ℕ) + 1 = j) :
    Q.holBetween ξ (lev i ξ) (lev j ξ) =
      slabHol (chordLetter Q.c) (Q.slabForm top bot i) (lev i) (lev j) ξ := by
  have hji : lev j ξ ≤ lev i ξ := hl.lev_anti ξ hξ (Fin.le_def.2 (by omega))
  exact congrArg (wordSeries (chordLetter Q.c))
    (funext fun l => h.listIntegral_clip_slab hl hξ hij l _ ⟨hji, le_rfl⟩)

end PictureFamily

end Invariance

end Kontsevich

end

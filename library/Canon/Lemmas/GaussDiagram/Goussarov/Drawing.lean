import Canon.GaussDiagram.Formula.LongGaussDiagram
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.GaussDiagram.Goussarov.Extension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Drawings of singular long knots

A drawing is a generic plane curve, equal to the line outside a compact set, with a word that
names its double points, says which of them are chords and gives over, under and signs at the
others.  The long knots over the curve with given choices of the upper branch are its lifts; all
of them are isotopic, so an invariant of long knots has a value on every drawing, the alternating
sum over the resolutions of the chords.

## Main definitions

* `GaussWord.Drawing`: the drawings.
* `GaussWord.Drawing.IsLift`: long knots over a drawing.
* `GaussWord.Drawing.value`: the value of an invariant on a drawing.

## Main results

* `GaussWord.Drawing.exists_isLift`, `GaussWord.Drawing.IsLift.isotopic`: lifts exist and are
  isotopic.
* `GaussWord.Drawing.exists_skein`: the Vassiliev skein relation at a leftward arrow.
-/

open scoped ContDiff
open Diagram Knot

namespace GaussWord

/-- The sign that the determinant of the velocities at the first and the second parameter of a
name has at the point `p` met first: the sign of a chord or rightward arrow, and the opposite
one for a leftward arrow. -/
def firstSign (p : Pt) : ℤˣ := if p.kind = some true then -p.sign else p.sign

/-- Smooth functions with bounded support interpolate any values at finitely many numbers. -/
theorem exists_smooth_interpolation (S : Finset ℝ) (c : ℝ → ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ s ∈ S, f s = c s) ∧ ∃ R, ∀ t, R ≤ |t| → f t = 0 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, contDiff_const, by simp, 0, fun _ _ => rfl⟩
  | insert a S ha ih =>
    obtain ⟨f, hf, hS, R, hR⟩ := ih
    obtain ⟨r, hr, hrS⟩ : ∃ r > 0, ∀ s ∈ S, r ≤ dist s a := by
      obtain rfl | hne := S.eq_empty_or_nonempty
      · exact ⟨1, one_pos, by simp⟩
      · refine ⟨S.inf' hne (dist · a), ?_, fun s hs => S.inf'_le _ hs⟩
        exact (Finset.lt_inf'_iff hne).2 fun s hs => dist_pos.2 fun e => ha (e ▸ hs)
    let b : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    refine ⟨fun t => f t + (c a - f a) * b t, hf.add (contDiff_const.mul b.contDiff), ?_,
      max R (|a| + r), fun t ht => ?_⟩
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      · simp [b.zero_of_le_dist (hrS s hs), hS s hs]
    · have hd : r ≤ dist t a := by
        rw [Real.dist_eq]
        linarith [abs_sub_abs_le_abs_sub t a, le_max_right R (|a| + r)]
      simp [hR t ((le_max_left _ _).trans ht), b.zero_of_le_dist hd]

/-- A drawing of a singular long knot: a generic plane curve equal to the line outside a compact
set, and the list of its parameters over double points in increasing order, each with its point
of the word. -/
structure Drawing where
  /-- The plane curve. -/
  curve : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- The parameters over double points, with their points. -/
  pts : List (ℝ × Pt)
  /-- The curve is smooth. -/
  contDiff : ContDiff ℝ ∞ curve
  /-- The curve is immersed. -/
  deriv_ne_zero : ∀ t, deriv curve t ≠ 0
  /-- Far out the curve is the line. -/
  eq_line : ∃ R, ∀ t, R ≤ |t| → curve t = !₂[t, 0]
  /-- The parameters increase. -/
  sorted : (pts.map Prod.fst).Pairwise (· < ·)
  /-- The word is valid. -/
  isValid : IsValid (pts.map Prod.snd)
  /-- The double points are those listed. -/
  meet : ∀ s t, s ≠ t → (curve s = curve t ↔
    ∃ p ∈ pts, ∃ q ∈ pts, p.1 = s ∧ q.1 = t ∧ p.2.name = q.2.name)
  /-- The signs are the local writhes. -/
  sign_det : ∀ p ∈ pts, ∀ q ∈ pts, p.2.name = q.2.name → p.1 < q.1 →
    0 < ((firstSign p.2 : ℤ) : ℝ) * planeDet (deriv curve p.1) (deriv curve q.1)

namespace Drawing

variable (d : Drawing)

/-- The word of a drawing. -/
def word : List Pt := d.pts.map Prod.snd

/-- A long knot over a drawing in which, at the name `a`, the branch met first is above exactly
if `ov a` holds. -/
def IsLift (ov : ℕ → Bool) (K : LongKnot) : Prop :=
  (∀ t, K.proj t = d.curve t) ∧ ∀ p ∈ d.pts, ∀ q ∈ d.pts, p.2.name = q.2.name → p.1 < q.1 →
    if ov p.2.name then K q.1 2 < K p.1 2 else K p.1 2 < K q.1 2

/-- The upper branches of the standard resolution: the tail of an arrow is above, and of the two
branches of a chord the one met first. -/
def stdOver (a : ℕ) : Bool :=
  !decide (((d.word.find? fun x => x.name = a).map Pt.kind) = some (some true))

variable {d}

/-- The list has one entry at each parameter. -/
theorem eq_of_fst_eq {p q : ℝ × Pt} (hp : p ∈ d.pts) (hq : q ∈ d.pts) (h : p.1 = q.1) :
    p = q := by
  exact List.inj_on_of_nodup_map d.sorted.nodup hp hq h

/-- Every listed parameter has exactly one partner, of the same name. -/
theorem eq_of_name {p q r : ℝ × Pt} (hp : p ∈ d.pts) (hq : q ∈ d.pts) (hr : r ∈ d.pts)
    (hpq : p.1 ≠ q.1) (h : p.2.name = q.2.name) (h' : p.2.name = r.2.name) :
    r = p ∨ r = q := by
  classical
  obtain ⟨u, v, huv, -⟩ := d.isValid p.2 (List.mem_map.2 ⟨p, hp, rfl⟩)
  rw [List.filter_map] at huv
  have hlen : (d.pts.filter fun z => z.2.name = p.2.name).length = 2 := by
    have := congrArg List.length huv
    simpa [Function.comp_def] using this
  by_contra hne
  push Not at hne
  have hnd : d.pts.Nodup := List.Nodup.of_map _ d.sorted.nodup
  have hsub : [p, q, r].Subperm (d.pts.filter fun z => z.2.name = p.2.name) := by
    refine List.Nodup.subperm ?_ fun z hz => ?_
    · have : p ≠ q := fun e => hpq (e ▸ rfl)
      simp [this, Ne.symm hne.1, Ne.symm hne.2]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · simp [hp]
      · simp [hq, h]
      · simp [hr, h']
  have := hsub.length_le
  simp [hlen] at this

/-- The first point of each name decides the standard resolution. -/
theorem stdOver_eq {p q : ℝ × Pt} (hp : p ∈ d.pts) (hq : q ∈ d.pts)
    (h : p.2.name = q.2.name) (hlt : p.1 < q.1) :
    d.stdOver p.2.name = !decide (p.2.kind = some true) := by
  have hfind : d.pts.find? (fun z => z.2.name = p.2.name) = some p := by
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
    have hA : A.find? (fun z => z.2.name = p.2.name) = none := by
      refine List.find?_eq_none.2 fun z hz hz' => ?_
      have hzp : z.1 < p.1 := by
        have hs := d.sorted
        rw [hAB, List.map_append, List.pairwise_append] at hs
        exact hs.2.2 z.1 (List.mem_map_of_mem hz) p.1 (by simp)
      rcases eq_of_name hp hq (hAB ▸ List.mem_append_left _ hz) hlt.ne h
        (of_decide_eq_true hz').symm with rfl | rfl <;> linarith
    simp [hAB, List.find?_append, hA]
  have : d.word.find? (fun x => x.name = p.2.name) = some p.2 := by
    simp [word, List.find?_map, hfind]
  simp [stdOver, this]

/-- A smooth space curve over a drawing is immersed. -/
theorem deriv_ne_zero_of_vertProj (d : Drawing) {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ ∞ f) (hproj : ∀ t, vertProj (f t) = d.curve t) (t : ℝ) : deriv f t ≠ 0 := by
  intro h0
  have h := vertProjL.hasFDerivAt.comp_hasDerivAt t ((hf.differentiable (by simp)) t).hasDerivAt
  have e : vertProjL ∘ f = d.curve := funext hproj
  rw [e, h0, map_zero] at h
  exact d.deriv_ne_zero t h.deriv

/-- Lifts exist. -/
theorem exists_isLift (d : Drawing) (ov : ℕ → Bool) : ∃ K, d.IsLift ov K := by
  classical
  let c : ℝ → ℝ := fun s =>
    if h : ∃ p ∈ d.pts, ∃ q ∈ d.pts, p.2.name = q.2.name ∧ p.1 < q.1 ∧ p.1 = s then
      if ov h.choose.2.name then 1 else -1
    else 0
  obtain ⟨z, hz, hzS, R, hR⟩ := exists_smooth_interpolation (d.pts.map Prod.fst).toFinset c
  have hmem : ∀ p ∈ d.pts, p.1 ∈ (d.pts.map Prod.fst).toFinset := fun p hp => by
    simpa using ⟨p.2, hp⟩
  have hval : ∀ p ∈ d.pts, ∀ q ∈ d.pts, p.2.name = q.2.name → p.1 < q.1 →
      z p.1 = (if ov p.2.name then 1 else -1) ∧ z q.1 = 0 := by
    intro p hp q hq h hlt
    constructor
    · rw [hzS _ (hmem p hp)]
      have he : ∃ p' ∈ d.pts, ∃ q' ∈ d.pts, p'.2.name = q'.2.name ∧ p'.1 < q'.1 ∧ p'.1 = p.1 :=
        ⟨p, hp, q, hq, h, hlt, rfl⟩
      obtain ⟨hm, _, _, -, -, he'⟩ := he.choose_spec
      simp only [c, dif_pos he, eq_of_fst_eq hm hp he']
    · rw [hzS _ (hmem q hq)]
      refine dif_neg ?_
      rintro ⟨p', hp', q', hq', h', hlt', e⟩
      obtain rfl := eq_of_fst_eq hp' hq e
      rcases eq_of_name hp hq hq' hlt.ne h (h.trans h') with rfl | rfl <;> linarith
  obtain ⟨R₀, hR₀⟩ := d.eq_line
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[d.curve t 0, d.curve t 1, z t]
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_euclidean.2 fun i => ?_
    have h0 := contDiff_euclidean.1 d.contDiff
    fin_cases i
    · simpa [f] using h0 0
    · simpa [f] using h0 1
    · simpa [f] using hz
  have hproj : ∀ t, vertProj (f t) = d.curve t := fun t => by
    ext i; fin_cases i <;> simp [f, vertProj]
  have hder := fun t => deriv_ne_zero_of_vertProj d hf hproj t
  have hinj : Function.Injective f := fun s t e => by
    by_contra hne
    have hc : d.curve s = d.curve t := by rw [← hproj, ← hproj, e]
    obtain ⟨p, hp, q, hq, rfl, rfl, hpq⟩ := (d.meet s t hne).1 hc
    have hz' : z p.1 = z q.1 := by simpa [f] using congrArg (fun x => x 2) e
    rcases lt_or_gt_of_ne hne with h | h
    · rw [(hval p hp q hq hpq h).1, (hval p hp q hq hpq h).2] at hz'
      split_ifs at hz' <;> norm_num at hz'
    · rw [(hval q hq p hp hpq.symm h).1, (hval q hq p hp hpq.symm h).2] at hz'
      split_ifs at hz' <;> norm_num at hz'
  refine ⟨⟨f, hf, hder, hinj, max R R₀, fun t ht => ?_⟩, hproj, fun p hp q hq h hlt => ?_⟩
  · have h0 := hR₀ t ((le_max_right _ _).trans ht)
    ext i
    fin_cases i <;> simp [f, LongKnot.line, h0, hR t ((le_max_left _ _).trans ht)]
  · obtain ⟨h₁, h₂⟩ := hval p hp q hq h hlt
    have e : ∀ s, f s 2 = z s := fun s => by simp [f]
    change if ov p.2.name then f q.1 2 < f p.1 2 else f p.1 2 < f q.1 2
    rw [e, e, h₁, h₂]
    split_ifs <;> norm_num

/-- Long knots with the same projection and, at each double point, the same upper branch are
isotopic. -/
theorem IsLift.isotopic {ov : ℕ → Bool} {K K' : LongKnot} (h : d.IsLift ov K)
    (h' : d.IsLift ov K') : K.Isotopic K' := by
  let f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t =>
    (1 - Real.smoothTransition u) • K t + Real.smoothTransition u • K' t
  have hcoord : ∀ (u t : ℝ) i, f u t i =
      (1 - Real.smoothTransition u) * K t i + Real.smoothTransition u * K' t i :=
    fun u t i => by simp [f]
  have hproj : ∀ u t, vertProj (f u t) = d.curve t := fun u t => by
    have e := h.1 t
    have e' := h'.1 t
    rw [← e] at e' ⊢
    ext i
    have := congrArg (fun x => x i) e'
    fin_cases i <;> simp [vertProj, LongKnot.proj, hcoord] at this ⊢ <;> rw [this] <;> ring
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2 := by
    have hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hτ).smul (K.contDiff'.comp contDiff_snd)).add
      (hτ.smul (K'.contDiff'.comp contDiff_snd))
  have hder := fun u t =>
    deriv_ne_zero_of_vertProj d (hf.comp (contDiff_const.prodMk contDiff_id)) (hproj u) t
  obtain ⟨R, hR⟩ := K.eq_line'
  obtain ⟨R', hR'⟩ := K'.eq_line'
  have hline : ∀ u t, max R R' ≤ |t| → f u t = LongKnot.line t := fun u t ht => by
    simp [f, hR t ((le_max_left _ _).trans ht), hR' t ((le_max_right _ _).trans ht), ← add_smul]
  have hinj : ∀ u, Function.Injective (f u) := fun u s t e => by
    by_contra hne
    obtain ⟨p, hp, q, hq, rfl, rfl, hpq⟩ :=
      (d.meet s t hne).1 (by rw [← hproj u, ← hproj u, e])
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have e2 := congrArg (fun x => x 2) e
    simp only [hcoord] at e2
    have key : ∀ a b a' b' : ℝ, a < b → a' < b' →
        (1 - Real.smoothTransition u) * a + Real.smoothTransition u * a' ≠
          (1 - Real.smoothTransition u) * b + Real.smoothTransition u * b' := by
      intro a b a' b' hab hab' he
      rcases h1.lt_or_eq with hlt | heq
      · nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hab),
          mul_nonneg h0 (sub_pos.2 hab').le]
      · rw [heq] at he
        linarith
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have a := h.2 p hp q hq hpq hlt
      have b := h'.2 p hp q hq hpq hlt
      split_ifs at a b
      · exact key _ _ _ _ a b e2.symm
      · exact key _ _ _ _ a b e2
    · have a := h.2 q hq p hp hpq.symm hlt
      have b := h'.2 q hq p hp hpq.symm hlt
      split_ifs at a b
      · exact key _ _ _ _ a b e2
      · exact key _ _ _ _ a b e2.symm
  refine ⟨fun u => ⟨f u, hf.comp (contDiff_const.prodMk contDiff_id), hder u, hinj u,
    max R R', hline u⟩, hf, ⟨max R R', hline⟩, ?_, ?_⟩ <;> ext1 t
  · simp [f]
  · simp [f]

/-- The upper branches of the resolution with the chords in `J` switched. -/
def resolveOver (d : Drawing) (J : Finset ℕ) (a : ℕ) : Bool := xor (d.stdOver a) (decide (a ∈ J))

/-- The product of the signs of the chords. -/
noncomputable def chordSign (d : Drawing) : ℤ :=
  ∏ a ∈ chd d.word, (((d.word.find? fun x => x.name = a).map Pt.sign).getD 1 : ℤ)

variable {A : Type*} [AddCommGroup A]

/-- The value of an invariant on the singular long knot of a drawing, by the skein relation: the
alternating sum over the resolutions, the positive resolution of a chord of sign `σ` having the
branch met first above exactly if `σ = 1`. -/
noncomputable def value (v : LongKnot → A) (d : Drawing) : A :=
  chordSign d •
    ∑ J ∈ (chd d.word).powerset, (-1 : ℤ) ^ J.card • v (d.exists_isLift (resolveOver d J)).choose

/-- The value may be computed with any lifts. -/
theorem value_eq_of_isLift {v : LongKnot → A}
    (hv : ∀ K K' : LongKnot, K.Isotopic K' → v K = v K') (L : Finset ℕ → LongKnot)
    (hL : ∀ J ⊆ chd d.word, d.IsLift (resolveOver d J) (L J)) :
    d.value v = chordSign d • ∑ J ∈ (chd d.word).powerset, (-1 : ℤ) ^ J.card • v (L J) := by
  rw [value]
  refine congrArg _ (Finset.sum_congr rfl fun J hJ => ?_)
  rw [hv _ _ ((d.exists_isLift _).choose_spec.isotopic (hL J (Finset.mem_powerset.1 hJ)))]

end Drawing

end GaussWord

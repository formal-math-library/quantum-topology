/-
The based Gauss diagram of a regular long knot as the code of its crossing data.
-/
import Canon.GaussDiagram.Formula.LongGaussDiagram
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.GaussDiagram.Long.Local

/-!
# The based Gauss diagram of a regular long knot

The crossings of a long knot seen from above are the pairs of an upper and a lower parameter over
one point of the plane.  All lie in one bounded interval.  A regular long knot has a based Gauss
diagram, namely the code of its crossing data, and only one.

## Main definitions

* `Knot.LongKnot.Crossing`, `Knot.LongKnot.Positive`: the crossing data of a long knot.

## Main results

* `Knot.LongKnot.exists_double_point_bound`, `Knot.LongKnot.exists_crossing_bound`: the
  crossings lie in a bounded interval.
* `Knot.LongKnot.hasGaussDiagram_iff`: the based Gauss diagram is the code of the crossing data.
* `Knot.LongKnot.existsUnique_hasGaussDiagram`: a regular long knot has exactly one.
-/

open Set Filter Topology
open scoped ContDiff
open Diagram (vertProj vertProjL planeDet)

noncomputable section

namespace Knot.LongKnot

/-- For a continuous curve that is the line of long knots outside a bounded interval, all
parameters over double points of the projection lie in one bounded interval. -/
theorem exists_double_point_bound {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c)
    (hline : ∃ R : ℝ, ∀ t, R ≤ |t| → c t = line t) :
    ∃ R : ℝ, 0 < R ∧
      ∀ s t, s ≠ t → vertProj (c s) = vertProj (c t) → s ∈ Ioo (-R) R ∧ t ∈ Ioo (-R) R := by
  obtain ⟨R₀, hR₀⟩ := hline
  have hl : ∀ t, R₀ ≤ |t| → vertProj (c t) 0 = t := fun t ht => by
    rw [hR₀ t ht]
    simp [line, Diagram.vertProj]
  have hc₀ : Continuous fun t => vertProj (c t) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (vertProjL.continuous.comp hc)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -|R₀|) (b := |R₀|)).image hc₀.abs).bddAbove
  refine ⟨|R₀| + |M| + 1, by positivity, fun s t hst h => ?_⟩
  have key : ∀ s t, s ≠ t → vertProj (c s) = vertProj (c t) → |s| < |R₀| + |M| + 1 := by
    intro s t hst h
    by_contra hs
    push Not at hs
    have hs' : R₀ ≤ |s| := by linarith [le_abs_self R₀, abs_nonneg M]
    by_cases ht : R₀ ≤ |t|
    · exact hst (by rw [← hl s hs', h, hl t ht])
    · have h1 : |vertProj (c t) 0| ≤ M := hM ⟨t,
        abs_le.1 (le_trans (le_of_not_ge ht) (le_abs_self R₀)), rfl⟩
      rw [← h, hl s hs'] at h1
      linarith [le_abs_self M, abs_nonneg R₀]
  exact ⟨abs_lt.1 (key s t hst h), abs_lt.1 (key t s hst.symm h.symm)⟩

variable (K : LongKnot)

/-- The velocity of the projection is the projection of the velocity. -/
theorem deriv_proj_eq (t : ℝ) : deriv K.proj t = vertProj (deriv K.toFun t) :=
  (vertProjL.hasFDerivAt.comp_hasDerivAt t
    (K.contDiff'.differentiable (by simp) t).hasDerivAt).deriv

/-- `s` is the upper and `t` the lower parameter of a crossing. -/
def Crossing (s t : ℝ) : Prop :=
  K.proj s = K.proj t ∧ K t 2 < K s 2

/-- The crossing with upper parameter `s` and lower parameter `t` is positive. -/
def Positive (s t : ℝ) : Prop :=
  0 < planeDet (deriv K.proj s) (deriv K.proj t)

variable {K}

/-- The two parameters of a crossing differ. -/
theorem Crossing.ne {s t : ℝ} (h : K.Crossing s t) : s ≠ t :=
  fun e => lt_irrefl (K s 2) (by
    have := h.2
    rwa [← e] at this)

/-- Two parameters over one point of the plane are a crossing in one of the two orders. -/
theorem crossing_or_crossing {s t : ℝ} (hst : s ≠ t) (h : K.proj s = K.proj t) :
    K.Crossing s t ∨ K.Crossing t s := by
  rcases lt_trichotomy (K t 2) (K s 2) with h1 | h1 | h1
  · exact Or.inl ⟨h, h1⟩
  · exact absurd (K.injective' (Diagram.eq_of_vertProj_eq_of_apply_two_eq h h1.symm)) hst
  · exact Or.inr ⟨h.symm, h1⟩

variable (K)

/-- All parameters over double points of the projection lie in one bounded interval. -/
theorem exists_crossing_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ s t, s ≠ t → K.proj s = K.proj t → s ∈ Ioo (-R) R ∧ t ∈ Ioo (-R) R :=
  exists_double_point_bound K.contDiff'.continuous K.eq_line'

variable {K}

/-- On an interval that contains all crossings, the crossings of the interval are the crossings
of the long knot. -/
theorem crossAt_eq_crossing {a b : ℝ}
    (h : ∀ s t, s ≠ t → K.proj s = K.proj t → s ∈ Ioo a b ∧ t ∈ Ioo a b) (u : ℝ) :
    LongLine.crossAt (fun _ => K.toFun) a b u = K.Crossing := by
  funext s t
  refine propext ⟨fun hc => hc.2.2, fun hc => ?_⟩
  obtain ⟨hs, ht⟩ := h s t hc.ne hc.1
  exact ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self ht, hc.1, hc.2⟩

/-- A regular long knot, as a family that does not move, is at a regular time on every interval
that contains all crossings inside. -/
theorem IsRegular.isRegularTime_const (hK : K.IsRegular) {a b : ℝ}
    (h : ∀ s t, s ≠ t → K.proj s = K.proj t → s ∈ Ioo a b ∧ t ∈ Ioo a b) (u : ℝ) :
    LongLine.IsRegularTime (fun _ => K.toFun) a b u where
  injOn := K.injective'.injOn
  interior s hs t ht h0 := by
    rcases eq_or_ne s t with rfl | hst
    · rw [dslope_same] at h0
      exact absurd h0 (hK.1 s)
    · exact h s t hst ((LongLine.dslope_eq_zero_iff_of_ne hst).1 h0)
  deriv_ne_zero t _ := hK.1 t
  transversal s t hc := by
    intro h0
    exact Diagram.planeDet_ne_zero_of_linearIndependent (hK.2.1 s t hc.ne hc.2.2.1) h0
  no_triple s _ t _ r _ := hK.2.2 s t r

/-- **The based Gauss diagram of a regular long knot is the code of its crossing data.** -/
theorem hasGaussDiagram_iff {G : BasedGaussDiagram} :
    K.HasGaussDiagram G ↔ K.IsRegular ∧ G.HasCode K.Crossing K.Positive := by
  refine ⟨fun ⟨hreg, θ, hmono, hpair, hsign, hall⟩ => ⟨hreg, ?_⟩, fun ⟨hreg, hcode⟩ => ?_⟩
  · let κ := {i : Fin (2 * G.arrows) // G.isHead i = true}
    let w : κ × Bool → ℝ := fun x => if x.2 then θ x.1.1 else θ (G.partner x.1.1)
    have hhd : ∀ i, G.isHead i = false → G.isHead (G.partner i) = true := fun i hi => by
      simp [G.isHead_partner, hi]
    let f : Fin (2 * G.arrows) ≃ κ × Bool :=
      { toFun := fun i => if h : G.isHead i = true then (⟨i, h⟩, true)
          else (⟨G.partner i, hhd i (by simpa using h)⟩, false)
        invFun := fun x => if x.2 then x.1.1 else G.partner x.1.1
        left_inv := fun i => by
          by_cases h : G.isHead i = true
          · simp [h]
          · simp [h, G.partner_partner]
        right_inv := by
          rintro ⟨⟨i, hi⟩, b⟩
          cases b
          · have : ¬ G.isHead (G.partner i) = true := by simp [G.isHead_partner, hi]
            simp [this, G.partner_partner]
          · simp [hi] }
    have hwf : ∀ i, w (f i) = θ i := fun i => by
      by_cases h : G.isHead i = true
      · simp [f, w, h]
      · simp [f, w, h, G.partner_partner]
    have hmw : StrictMono (w ∘ f) := fun i j hij => by
      simpa [hwf] using hmono hij
    have hcode : G.IsCodeOf w (fun k : κ => G.sign k.1) := by
      refine ⟨f, hmw, fun i => ?_⟩
      by_cases h : G.isHead i = true
      · have h' : ¬ G.isHead (G.partner i) = true := by simp [G.isHead_partner, h]
        simp [f, h, h', G.partner_partner]
      · simp [f, h, hhd i (by simpa using h), G.sign_partner]
    refine hcode.hasCode ⟨hcode.injective, fun k => ⟨((hpair k.1).1).symm, (hpair k.1).2.1 k.2⟩,
      fun k => hsign k.1 k.2, fun s t hst => ?_⟩
    obtain ⟨i, rfl⟩ := hall s t hst.ne hst.1
    have hne : θ i ≠ θ (G.partner i) := fun e => by
      have := G.isHead_partner i
      rw [← hmono.injective e] at this
      simp at this
    have ht : t = θ (G.partner i) := by
      rcases hreg.2.2 t (θ i) (θ (G.partner i)) hst.1.symm (hpair i).1 with h1 | h1 | h1
      · exact absurd h1.symm hst.ne
      · exact absurd h1 hne
      · exact h1
    have hi : G.isHead i = false := by
      rw [Bool.eq_false_iff]
      intro hi
      have h1 := (hpair i).2.1 hi
      rw [← ht] at h1
      exact lt_asymm h1 hst.2
    exact ⟨⟨G.partner i, hhd i hi⟩, by simp [w, G.partner_partner], by simp [w, ht]⟩
  · obtain ⟨w, ε, hr, f, hmono, hf⟩ := hcode
    refine ⟨hreg, w ∘ f, hmono, fun i => ?_, fun i hi => ?_, fun s t hst h => ?_⟩
    · obtain ⟨h1, h2, -⟩ := hf i
      have e : f i = ((f i).1, G.isHead i) := by rw [← h1]
      have e' : f (G.partner i) = ((f i).1, !G.isHead i) := by rw [h2, h1]
      have hc := hr.isCrossing (f i).1
      simp only [Function.comp]
      rw [e', e]
      dsimp only
      cases G.isHead i
      · exact ⟨hc.1, by simpa using hc.2.le⟩
      · exact ⟨hc.1.symm, by simpa using hc.2⟩
    · obtain ⟨h1, h2, h3⟩ := hf i
      rw [← h3, hr.sign_iff]
      simp only [Function.comp, Positive]
      rw [h2, h1, hi]
      have e : f i = ((f i).1, true) := by rw [← hi, ← h1]
      conv_rhs => rw [show w (f i) = w ((f i).1, true) from congrArg w e]
      simp
    · rcases crossing_or_crossing hst h with hc | hc
      · obtain ⟨k, hk, -⟩ := hr.exists_eq s t hc
        exact ⟨f.symm (k, false), by simpa using hk⟩
      · obtain ⟨k, -, hk⟩ := hr.exists_eq t s hc
        exact ⟨f.symm (k, true), by simpa using hk⟩

/-- **A regular long knot has exactly one based Gauss diagram.** -/
theorem existsUnique_hasGaussDiagram (hK : K.IsRegular) :
    ∃! G : BasedGaussDiagram, K.HasGaussDiagram G := by
  obtain ⟨R, -, hR⟩ := K.exists_crossing_bound
  obtain ⟨G, hG⟩ := (hK.isRegularTime_const hR 0).exists_hasCode (K.contDiff'.comp contDiff_snd)
  have he : LongLine.posAt (fun _ => K.toFun) 0 = K.Positive := rfl
  rw [crossAt_eq_crossing hR, he] at hG
  exact ⟨G, hasGaussDiagram_iff.2 ⟨hK, hG⟩,
    fun G' hG' => (hasGaussDiagram_iff.1 hG').2.unique hG⟩

/-- The based Gauss diagram of a long knot is unique. -/
theorem HasGaussDiagram.unique {G G' : BasedGaussDiagram} (h : K.HasGaussDiagram G)
    (h' : K.HasGaussDiagram G') : G = G' :=
  (hasGaussDiagram_iff.1 h).2.unique (hasGaussDiagram_iff.1 h').2

end Knot.LongKnot

end

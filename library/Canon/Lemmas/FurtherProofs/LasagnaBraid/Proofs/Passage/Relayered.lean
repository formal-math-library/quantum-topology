/-
Links over the shadow of a triangle whose arcs lie in layers.
-/
import Canon.Lemmas.FloerLinks.MoveStep.MoveArcs
import Canon.Lemmas.Knot.FramedKink
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Passage.Triangle
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Draws

/-!
# Layering the arcs of a triangle

Whatever the heights of two links over the two shadows of a triangle, raising them by bumps along
the arcs gives links with the same shadows and the same points outside the disc whose arcs lie in
layers, the first highest.  If the numbering is positive they carry a positive third move.

## Main result

* `FurtherProofs.LasagnaBraid.exists_relayered`: the layered links.
-/

noncomputable section

open Set Metric
open Diagram (SameParam PlaneDiagram planeDet vertProj)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem)
open GlFoam FoamCat
open FloerLinks FloerLinks.MoveStep
open Knot (Link)
open scoped Manifold ContDiff

namespace FurtherProofs.LasagnaBraid

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {D : Fin 2 → PlaneDiagram n}
  {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pt : Fin 2 → Fin 3 → Fin 3 → ℝ}
  {L : Fin 2 → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Bumps along the arcs: at all meetings on the arc `v` the sum is the weight of `v`, off the
open arcs it is zero. -/
theorem IsShadowTriangle.exists_weight (h : IsShadowTriangle D c r I lo hi pt) (K : Fin 3 → ℝ) :
    ∃ g : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (g i)) ∧
      (∀ i, Function.Periodic (g i) (2 * Real.pi)) ∧
      (∀ e v w, v ≠ w → g (I v) (pt e v w) = K v) ∧
      ∀ i θ, ¬ InArcs I lo hi i θ → g i θ = 0 := by
  classical
  have hbump : ∀ v, ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Function.Periodic β (2 * Real.pi) ∧
      (∀ e w, v ≠ w → β (pt e v w) = 1) ∧
      ∀ θ, β θ ≠ 0 → ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Ioo (lo v) (hi v) := by
    intro v
    set S : Finset ℝ := ((Finset.univ : Finset (Fin 2 × Fin 3)).filter (v ≠ ·.2)).image
      fun x => pt x.1 v x.2
    obtain ⟨w, hw⟩ : ∃ w, v ≠ w := ⟨v + 1, by revert v; decide⟩
    have hS : S.Nonempty := ⟨pt 0 v w, Finset.mem_image.2 ⟨(0, w), by simp [hw], rfl⟩⟩
    have hmem : ∀ x ∈ S, x ∈ Ioo (lo v) (hi v) := by
      intro x hx
      obtain ⟨⟨e, u⟩, hu, rfl⟩ := Finset.mem_image.1 hx
      exact h.mem_Ioo e (Finset.mem_filter.1 hu).2
    have h₁ := hmem _ (S.min'_mem hS)
    have h₂ := hmem _ (S.max'_mem hS)
    have h₃ := S.min'_le_max' hS
    obtain ⟨β, hβ, hper, -, -, hone, hsupp⟩ := Knot.FramedKink.exists_periodic_bump
      (a := lo v) (a' := (lo v + S.min' hS) / 2) (b' := (hi v + S.max' hS) / 2) (b := hi v)
      (by linarith [h₁.1]) (by linarith [h₁.1, h₂.2]) (by linarith [h₂.2]) (h.short v)
    refine ⟨β, hβ, hper, fun e u hu => hone _ ?_, hsupp⟩
    have hx : pt e v u ∈ S := Finset.mem_image.2 ⟨(e, u), by simp [hu], rfl⟩
    constructor <;> linarith [S.min'_le _ hx, S.le_max' _ hx, h₁.1, h₂.2]
  choose β hβ hper hone hsupp using hbump
  refine ⟨fun i θ => ∑ v, (if I v = i then K v else 0) * β v θ,
    fun i => ContDiff.sum fun v _ => contDiff_const.mul (hβ v), fun i θ => ?_,
    fun e v w hvw => ?_, fun i θ hθ => ?_⟩
  · simp only [hper _ θ]
  · refine (Finset.sum_eq_single v (fun u _ hu => ?_) (by simp)).trans (by simp [hone v e w hvw])
    by_contra hne
    obtain ⟨hu', hu''⟩ := mul_ne_zero_iff.1 hne
    have hI : I u = I v := by by_contra he; exact hu' (if_neg he)
    obtain ⟨k, hk⟩ := hsupp u _ hu''
    exact hu (h.disjoint (l := I v) ⟨hI.symm, k, Ioo_subset_Icc_self hk⟩
      (onArc_of_mem (h.mem_meet e hvw).1))
  · refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hne
    obtain ⟨hu', hu''⟩ := mul_ne_zero_iff.1 hne
    have hI : I u = i := by by_contra he; exact hu' (if_neg he)
    exact hθ ⟨u, hI.symm, hsupp u _ hu''⟩

variable (hP : ∀ e, (D e).IsProjectionOf (L e))
include hP

/-- A link over a shadow with its heights raised, where they separate the double points. -/
theorem exists_raised {e : Fin 2} {g : Fin n → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hper : ∀ i, Function.Periodic (g i) (2 * Real.pi))
    (hsep : ∀ i j s t, D e i s = D e j t → ¬ SameParam i j s t →
      L e i s 2 + g i s ≠ L e j t 2 + g j t) :
    ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      ∀ i s, L' i s = L e i s + g i s • EuclideanSpace.single 2 1 := by
  have hcd : ∀ i, ContDiff ℝ ∞ fun s => L e i s + g i s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    fun i => (contMDiff_iff_contDiff.1 ((L e).contMDiff i)).add ((hg i).smul contDiff_const)
  refine ⟨{ toFun := fun i s => L e i s + g i s • EuclideanSpace.single 2 1
            contMDiff' := fun i => contMDiff_iff_contDiff.2 (hcd i)
            periodic' := fun i s => by simp only [(L e).periodic i s, hper i s]
            mfderiv_ne_zero' := fun i t h0 => ?_
            injective' := fun i j s t h => ?_ }, fun i s => rfl⟩
  · rw [mfderiv_eq_fderiv] at h0
    refine (D e).deriv_ne_zero i t ?_
    have hd := ((hcd i).differentiable (by simp) t).hasDerivAt
    rw [show deriv (fun s => L e i s + g i s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) t = 0 by
      rw [← fderiv_apply_one_eq_deriv, h0]; rfl] at hd
    have hD := (((D e).contDiff i).differentiable (by simp) t).hasDerivAt
    ext k
    have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hD
    have h₂ := (EuclideanSpace.proj (𝕜 := ℝ) k.castSucc).hasFDerivAt.comp_hasDerivAt t hd
    rw [map_zero] at h₂
    refine h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun s => ?_))
    fin_cases k <;> simp [(hP e).1 i s, vertProj]
  · by_contra hne
    have hc : ∀ k : Fin 3, (L e i s + g i s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) k =
        (L e j t + g j t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) k := fun k => by rw [h]
    refine hsep i j s t ?_ hne (by simpa using hc 2)
    rw [(hP e).1, (hP e).1]
    have h₀ := hc 0
    have h₁ := hc 1
    simp at h₀ h₁
    simp [vertProj, h₀, h₁]

/-- **The layered links**: over the shadows of the two links, with their points outside the disc,
layered along the arcs; a positive numbering makes a positive third move. -/
theorem exists_relayered (h : IsShadowTriangle D c r I lo hi pt)
    (hpos : ∀ v w, v < w → 0 < planeDet (deriv (D 0 (I v)) (pt 0 v w))
      (deriv (D 0 (I w)) (pt 0 w v))) :
    ∃ (L' : Fin 2 → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (P : Fin 2 → PlaneDiagram n),
      (∀ e, (P e).IsProjectionOf (L' e)) ∧ (∀ e i s, P e i s = D e i s) ∧
      (∀ e i s, planeProj (L' e i s) = planeProj (L e i s)) ∧
      (∀ e i s, D e i s ∉ ball c r → L' e i s = L e i s) ∧
      (∀ e v w, v < w → L' e (I w) (pt e w v) 2 < L' e (I v) (pt e v w) 2) ∧
      IsMoveArcs P c r I lo hi := by
  set C : ℝ := 1 + ∑ x : Fin 2 × Fin 3 × Fin 3,
    |L x.1 (I x.2.1) (pt x.1 x.2.1 x.2.2) 2 - L x.1 (I x.2.2) (pt x.1 x.2.2 x.2.1) 2| with hC
  obtain ⟨g, hg, hper, hval, hoff⟩ := h.exists_weight fun v => C * (2 - (v : ℕ))
  have hout : ∀ e i s, D e i s ∉ ball c r → g i s = 0 := fun e i s hs =>
    hoff i s fun hin => hs (((h.meets e).2 i s).2 hin)
  have hsame : ∀ {i j : Fin n} {s t : ℝ}, SameParam i j s t → g i s = g j t := by
    rintro i j s t ⟨rfl, k, hk⟩
    rw [show s = t + k * (2 * Real.pi) by linarith]
    exact (hper i).int_mul k t
  have hlay : ∀ e v w, v < w → L e (I w) (pt e w v) 2 + g (I w) (pt e w v) <
      L e (I v) (pt e v w) 2 + g (I v) (pt e v w) := by
    intro e v w hvw
    rw [hval e v w hvw.ne, hval e w v hvw.ne']
    have hle := Finset.single_le_sum (f := fun x : Fin 2 × Fin 3 × Fin 3 =>
      |L x.1 (I x.2.1) (pt x.1 x.2.1 x.2.2) 2 - L x.1 (I x.2.2) (pt x.1 x.2.2 x.2.1) 2|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ (e, v, w))
    have h₁ : (1 : ℝ) ≤ ((w : ℕ) : ℝ) - (v : ℕ) := by
      have : ((v : ℕ) : ℝ) + 1 ≤ (w : ℕ) := by exact_mod_cast hvw
      linarith
    have h₂ := (abs_le.1 (hle.trans (show _ ≤ C - 1 by linarith))).1
    have hC0 : 0 ≤ C := by
      have := hle.trans' (abs_nonneg _)
      linarith
    nlinarith
  have hsep : ∀ e i j s t, D e i s = D e j t → ¬ SameParam i j s t →
      L e i s 2 + g i s ≠ L e j t 2 + g j t := by
    intro e i j s t heq hne
    by_cases hs : D e i s ∈ closedBall c r
    · obtain ⟨v, w, hvw, es, et⟩ := h.exists_pair hs heq hne
      rw [apply_eq_of_apply_eq (L e) es, apply_eq_of_apply_eq (L e) et, hsame es, hsame et]
      rcases hvw.lt_or_gt with hlt | hlt
      exacts [(hlay e v w hlt).ne', (hlay e w v hlt).ne]
    · rw [hout e i s fun hb => hs (ball_subset_closedBall hb),
        hout e j t fun hb => hs (ball_subset_closedBall (heq ▸ hb)), add_zero, add_zero]
      exact height_ne (L e) ((vertProj_eq_iff _ _).1 (by rw [← (hP e).1, ← (hP e).1, heq])) hne
  choose L' hL' using fun e => exists_raised hP (e := e) hg hper (hsep e)
  have hplane : ∀ e i s, planeProj (L' e i s) = planeProj (L e i s) := fun e i s => by
    simp [hL', planeProj]
  choose P hP' using fun e => exists_isProjectionOf_of_shadow (hP e) (hplane e)
  have hPD : ∀ e i s, P e i s = D e i s := fun e i s => by
    rw [(hP' e).1, (hP e).1, (vertProj_eq_iff _ _).2 (hplane e i s)]
  have hfun : ∀ e i, ⇑(P e) i = D e i := fun e i => funext (hPD e i)
  have hkeep : ∀ e i s, D e i s ∉ ball c r → L' e i s = L e i s := fun e i s hs => by
    rw [hL', hout e i s hs, zero_smul, add_zero]
  have hz : ∀ e i s, L' e i s 2 = L e i s 2 + g i s := fun e i s => by simp [hL']
  have hlay' : ∀ e v w, v < w → L' e (I w) (pt e w v) 2 < L' e (I v) (pt e v w) 2 :=
    fun e v w hvw => by simpa only [hz] using hlay e v w hvw
  refine ⟨L', P, hP', hPD, hplane, hkeep, hlay', ?_⟩
  -- the third move of the layered links
  have hover : ∀ e i s, D e i s ∉ ball c r → ((P e).IsOver i s ↔ (D e).IsOver i s) := by
    intro e i s hs
    by_cases hd : ∃ j t, D e i s = D e j t ∧ ¬ SameParam i j s t
    · obtain ⟨j, t, heq, hne⟩ := hd
      rw [(hP' e).2 i j s t (by rw [hPD, hPD, heq]) hne, (hP e).2 i j s t heq hne,
        hkeep e i s hs, hkeep e j t (heq ▸ hs)]
    · refine iff_of_false (fun ho => hd ?_) fun ho => hd ((D e).isOver_crossing ho)
      obtain ⟨j, t, heq, hne⟩ := (P e).isOver_crossing ho
      exact ⟨j, t, by rw [← hPD, ← hPD, heq], hne⟩
  have htri : ∀ e, (P e).IsTriangle c r (I 0) (I 1) (I 2) (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
      (pt e 0 1, pt e 1 0) (pt e 0 2, pt e 2 0) (pt e 1 2, pt e 2 1) := by
    intro e
    have ho : ∀ {v w : Fin 3}, v < w → (P e).IsOver (I v) (pt e v w) := fun {v w} hvw =>
      ((hP' e).2 _ _ _ _ (by rw [hPD, hPD, (h.mem_meet e hvw.ne).2.2]) (h.ne e v w hvw.ne)).2
        (hlay' e v w hvw)
    have hself := fun v => h.self e v
    have hmeet := fun v w hvw => h.meet e v w hvw
    simp only [PlaneDiagram.arcSelfMeet, PlaneDiagram.arcMeet] at hself hmeet
    refine ⟨⟨fun j u => ?_, fun j u => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ho (by decide), ho (by decide),
      ho (by decide)⟩
    · rw [hPD]
      exact ((h.meets e).1 j u).trans (by simp [OnArcs, Fin.exists_fin_succ])
    · rw [hPD]
      exact ((h.meets e).2 j u).trans (by simp [InArcs, Fin.exists_fin_succ])
    all_goals simp only [PlaneDiagram.arcSelfMeet, PlaneDiagram.arcMeet, hPD]
    exacts [hself 0, hself 1, hself 2, hmeet 0 1 (by decide), hmeet 0 2 (by decide),
      hmeet 1 2 (by decide)]
  have hs : (P 0).SlidesTriangle (P 1) c r (I 0) (I 1) (I 2) (lo 0) (hi 0) (lo 1) (hi 1)
      (lo 2) (hi 2) (pt 0 0 1, pt 0 1 0) (pt 0 0 2, pt 0 2 0) (pt 0 1 2, pt 0 2 1)
      (pt 1 0 1, pt 1 1 0) (pt 1 0 2, pt 1 2 0) (pt 1 1 2, pt 1 2 1) := by
    refine ⟨fun l u h0 h1 h2 => ?_, htri 0, htri 1, h.order 0 1 2 (by decide) (by decide)
      (by decide), h.order 1 0 2 (by decide) (by decide) (by decide), h.order 2 0 1 (by decide)
      (by decide) (by decide)⟩
    have hno : ¬ InArcs I lo hi l u := fun ⟨q, hq⟩ => by
      fin_cases q
      exacts [h0 hq, h1 hq, h2 hq]
    have hb : ∀ e, D e l u ∉ ball c r := fun e hb => hno (((h.meets e).2 l u).1 hb)
    rw [hPD, hPD, hover 1 l u (hb 1), hover 0 l u (hb 0)]
    exact h.agree l u hno
  have hA := exists_isMoveArcs_triangle hs ⟨by simpa only [hfun] using hpos 0 1 (by decide),
    by simpa only [hfun] using hpos 0 2 (by decide),
    by simpa only [hfun] using hpos 1 2 (by decide)⟩
  have e₁ : ∀ {α : Type} (f : Fin 3 → α), ![f 0, f 1, f 2] = f := fun f => by
    funext v; fin_cases v <;> rfl
  have e₂ : ![P 0, P 1] = P := by funext e; fin_cases e <;> rfl
  rwa [e₁ I, e₁ lo, e₁ hi, e₂] at hA

end FurtherProofs.LasagnaBraid

end

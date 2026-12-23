/-
A family of links that rests outside the disc of a triangle is a window.
-/
import Canon.Lemmas.FloerLinks.EventValues.Proofs.Traced
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Passage.Triangle
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Passage.WindowMap
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Passage.Switched

/-!
# Windows over a triangle

A piece of a family of links that rests outside the open disc of a triangle is a window over that
disc: at its two ends the three arcs are without double points of their own and lie in layers, so
the tangles there descend, and at all times the slices meet the rim as the first link does.

## Main definitions and results

* `KhovanovStudies.LasagnaBraid.IsStillOutside`: rest outside an open disc.
* `KhovanovStudies.LasagnaBraid.isWindowStage_triangle`: **the window.**
-/

noncomputable section

open Set Filter GlFoam FoamCat
open Diagram (SameParam PlaneDiagram vertProj)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem)
open FloerLinks FloerLinks.MoveStep FloerLinks.Sweep
open FloerLinks.Picture (toPlane)
open Knot (Link)
open FurtherProofs.LasagnaBraid
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ}

/-- The plane projection is the vertical one in the coordinates of the plane. -/
theorem toPlane_vertProj (p : EuclideanSpace ℝ (Fin 3)) : toPlane (vertProj p) = planeProj p :=
  (PlanarStep.planeHomeo_vertProj p).symm ▸ rfl

/-- The closed and the open round disc in the coordinates of the plane. -/
theorem toPlane_mem_discs {c x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    (toPlane x ∈ Canon.roundDisc (toPlane c) r ↔ dist x c ≤ r) ∧
      (toPlane x ∈ Canon.openRoundDisc (toPlane c) r ↔ dist x c < r) ∧
      (((toPlane x).1 - (toPlane c).1) ^ 2 + ((toPlane x).2 - (toPlane c).2) ^ 2 = r ^ 2 ↔
        dist x c = r) := by
  have h : ((toPlane x).1 - (toPlane c).1) ^ 2 + ((toPlane x).2 - (toPlane c).2) ^ 2 =
      dist x c ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [show ∀ y, toPlane y = (y 0, y 1) from fun _ => rfl, sq_abs]
  refine ⟨(toPlane_mem_roundDisc hr).1, ?_, ?_⟩
  · show (_ < r ^ 2) ↔ _
    rw [h]
    exact pow_lt_pow_iff_left₀ dist_nonneg hr.le two_ne_zero
  · rw [h]
    exact pow_left_inj₀ dist_nonneg hr.le two_ne_zero

/-- Between `x` and `y` what is over the outside of the open disc is at rest near its parameter. -/
def IsStillOutside (Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (x y : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∀ u ∈ uIcc x y, ∀ i θ,
    (vertProj (Q u i θ) ∉ Metric.ball c r ∨ vertProj (Q x i θ) ∉ Metric.ball c r) →
      ∀ᶠ v in 𝓝 θ, Q u i v = Q x i v

variable {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {x y : ℝ}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- What is still is equal. -/
theorem IsStillOutside.eq (h : IsStillOutside Q x y c r) {u : ℝ} (hu : u ∈ uIcc x y) {i : Fin n}
    {θ : ℝ}
    (ho : vertProj (Q u i θ) ∉ Metric.ball c r ∨ vertProj (Q x i θ) ∉ Metric.ball c r) :
    Q u i θ = Q x i θ :=
  (h u hu i θ ho).self_of_nhds

/-- Rest outside the closed disc, as the moves of a family have it. -/
theorem IsStillOutside.eq_closedBall (h : IsStillOutside Q x y c r) :
    ∀ u ∈ uIcc x y, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q x i θ) ∉ Metric.closedBall c r) → Q u i θ = Q x i θ :=
  fun _ hu _ _ ho => h.eq hu (ho.imp (fun h hb => h (Metric.ball_subset_closedBall hb))
    fun h hb => h (Metric.ball_subset_closedBall hb))

section Column

variable {X Y : DrawnLink}
  {E : Knot.LinkCobordism X.link Y.link}
  {Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents}

/-- The points of the slab at one time. -/
theorem mem_toSlab_iff (htr : IsTracedBy X Y E Φ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (z : EuclideanSpace ℝ (Fin 3)) : (z, τ) ∈ E.toSlab.carrier ↔ z ∈ (Φ τ).carrier :=
  ⟨fun h => (htr.2 τ hτ z).1 h.1, fun h => ⟨(htr.2 τ hτ z).2 h, hτ.1, hτ.2⟩⟩

open Canon Canon.LinkCobordism in
/-- **A resting column.**  A traced cobordism that rests outside the open disc, regular at both
ends, whose first link crosses the rim transversally and at simple points, is a column. -/
theorem isColumn_of_still (htr : IsTracedBy X Y E Φ) {P₀ P₁ : PlaneDiagram X.numComponents}
    (h₀ : P₀.IsProjectionOf (Φ 0)) (h₁ : P₁.IsProjectionOf (Φ 1))
    (hs : IsStillOutside Φ 0 1 c r) (hr : 0 < r)
    (hrim : ∀ i θ, dist (P₀ i θ) c = r → ⟪P₀ i θ - c, deriv (P₀ i) θ⟫ ≠ 0)
    (hsimple : ∀ i j s t, dist (P₀ i s) c = r → P₀ i s = P₀ j t → Diagram.SameParam i j s t) :
    E.toSlab.IsColumn (toPlane c) r 0 1 := by
  classical
  have hmem : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → τ ∈ uIcc (0 : ℝ) 1 := fun h => by
    rwa [uIcc_of_le zero_le_one]
  -- near a point over the outside the slices are the first link
  have key : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ∀ (q : Fin X.numComponents → Bool) i s,
      (((Φ τ).toPeriodOne.reverseComponents q).shadow i s ∉ openRoundDisc (toPlane c) r ∨
        ((Φ 0).toPeriodOne.reverseComponents q).shadow i s ∉ openRoundDisc (toPlane c) r) →
      ∀ᶠ v in 𝓝 s, ((Φ τ).toPeriodOne.reverseComponents q).curve i v =
        ((Φ 0).toPeriodOne.reverseComponents q).curve i v := by
    intro τ hτ q i s ho
    have aux : ∀ σ : ℝ → ℝ, Continuous σ →
        (planeProj (Φ τ i (σ s)) ∉ openRoundDisc (toPlane c) r ∨
          planeProj (Φ 0 i (σ s)) ∉ openRoundDisc (toPlane c) r) →
        ∀ᶠ v in 𝓝 s, Φ τ i (σ v) = Φ 0 i (σ v) := fun σ hσ ho => by
      refine hσ.continuousAt.eventually (hs τ (hmem hτ) i (σ s) ?_)
      simpa only [← toPlane_vertProj, (toPlane_mem_discs hr).2.1, Metric.mem_ball] using ho
    cases hq : q i
    · simp only [Link.reverseComponents, Link.shadow, hq,
        Bool.false_eq_true, if_false] at ho ⊢
      exact aux (fun v => 2 * Real.pi * v) (by fun_prop) ho
    · simp only [Link.reverseComponents, Link.shadow, hq,
        if_true] at ho ⊢
      exact aux (fun v => 2 * Real.pi * -v) (by fun_prop) ho
  have hsh : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ∀ (q : Fin X.numComponents → Bool) i s,
      ((Φ τ).toPeriodOne.reverseComponents q).shadow i s ∉ openRoundDisc (toPlane c) r →
      ((Φ τ).toPeriodOne.reverseComponents q).shadow i =ᶠ[𝓝 s]
        ((Φ 0).toPeriodOne.reverseComponents q).shadow i := fun hτ q i s ho => by
    filter_upwards [key hτ q i s (.inl ho)] with v hv
    simp only [Link.shadow, hv]
  have hend : ∀ {τ} {P : PlaneDiagram X.numComponents}, τ ∈ Icc (0 : ℝ) 1 →
      P.IsProjectionOf (Φ τ) → E.toSlab.IsGenericOver τ univ := fun hτ hP =>
    EventValues.isGenericOver_of_isProjectionOf htr hτ hP
  -- a horizontal tangent at a point of a slice is along its curve
  have hslice : ∀ p ∈ E.toSlab.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
      ∃ (q : Fin X.numComponents → Bool) (i : Fin X.numComponents) (s : ℝ),
      p.1 = ((Φ p.2).toPeriodOne.reverseComponents q).curve i s ∧
      ∀ v ∈ tangentSpan E.toSlab.carrier p, v.2 = 0 → ∃ l : ℝ,
        v.1 = l • deriv (((Φ p.2).toPeriodOne.reverseComponents q).curve i) s := by
    intro p hp hpt
    obtain ⟨q, hq⟩ := EventValues.exists_isSliceAt_reverseComponents htr hpt
    obtain ⟨i, s, hs'⟩ := mem_iUnion.1 (hq.1.subset (show (p.1, p.2) ∈ _ from hp))
    refine ⟨q, i, s, hs'.symm, fun v hv hv2 => ?_⟩
    obtain ⟨w, hw, hpos⟩ := hq.2 i s
    rw [show p = (((Φ p.2).toPeriodOne.reverseComponents q).curve i s, p.2) from
      Prod.ext hs'.symm rfl, ← E.toSlab.span_pair_eq_tangentSpan hpos,
      Submodule.mem_span_pair] at hv
    obtain ⟨a, b, rfl⟩ := hv
    obtain rfl : a = 0 := by simpa [hw.ne'] using hv2
    exact ⟨b, by simp⟩
  have hrim' : ∀ p : SpaceTime, (p.1 0 - (toPlane c).1) ^ 2 + (p.1 1 - (toPlane c).2) ^ 2 = r ^ 2 →
      planeProj p.1 ∉ openRoundDisc (toPlane c) r := fun p h hm => (ne_of_lt (α := ℝ) hm) h
  refine
    { radius_pos := hr
      lt := zero_lt_one
      subset := subset_rfl
      generic_start := hend (left_mem_Icc.2 zero_le_one) h₀
      generic_end := hend (right_mem_Icc.2 zero_le_one) h₁
      generic_outside := fun τ hτ => ?_
      rim_transverse := fun p hp hpt hp' v hv hv2 horth => ?_
      rim_injective := fun p hp q hq hpt hp' hpq hsh' => ?_ }
  · obtain ⟨q, hq⟩ := EventValues.exists_isSliceAt_reverseComponents htr hτ
    have hG : Canon.Link.IsGeneric ((Φ 0).toPeriodOne.reverseComponents q) :=
      h₀.isGeneric_toPeriodOne.reverseComponents _
    refine hq.isGenericOver (fun i s hi => ?_) (fun z w hzw he hz => ?_)
      fun z w o he he' hz => ?_
    · rw [(hsh hτ q i s hi).deriv_eq]
      exact hG.immersed i s
    · have e₁ := hsh hτ q z.1 z.2 hz
      have e₂ := hsh hτ q w.1 w.2 (he ▸ hz)
      rw [e₁.deriv_eq, e₂.deriv_eq]
      exact hG.planeCross_ne_zero hzw (e₁.self_of_nhds.symm.trans (he.trans e₂.self_of_nhds))
    · have e₁ := (hsh hτ q z.1 z.2 hz).self_of_nhds
      exact hG.sameParam_or (e₁.symm.trans (he.trans (hsh hτ q w.1 w.2 (he ▸ hz)).self_of_nhds))
        (e₁.symm.trans (he'.trans (hsh hτ q o.1 o.2 (he' ▸ hz)).self_of_nhds))
  · obtain ⟨q, i, s, hps, htan⟩ := hslice p hp hpt
    obtain ⟨l, hl⟩ := htan v hv hv2
    have hout := hrim' p hp'
    rw [hps] at hout hp'
    have hev := key hpt q i s (.inl hout)
    rw [Filter.EventuallyEq.deriv_eq hev] at hl
    rw [hev.self_of_nhds] at hp'
    obtain ⟨σ, β, hβ, hcurve⟩ : ∃ σ β : ℝ, β ≠ 0 ∧
        (∀ u, ((Φ 0).toPeriodOne.reverseComponents q).curve i u = Φ 0 i (σ + β * (u - s))) := by
      cases hqi : q i
      · exact ⟨2 * Real.pi * s, 2 * Real.pi, by positivity, fun u => by
          simp only [Link.reverseComponents, hqi, Bool.false_eq_true, if_false]
          show Φ 0 i (2 * Real.pi * u) = _
          congr 1
          ring⟩
      · exact ⟨2 * Real.pi * -s, -(2 * Real.pi), by simp [Real.pi_ne_zero], fun u => by
          simp only [Link.reverseComponents, hqi, if_true]
          show Φ 0 i (2 * Real.pi * -u) = _
          congr 1
          ring⟩
    have hd : HasDerivAt (((Φ 0).toPeriodOne.reverseComponents q).curve i)
        (β • deriv (Φ 0 i) σ) s := by
      rw [funext hcurve]
      have h₁ : HasDerivAt (fun u => σ + β * (u - s)) β s := by
        simpa using (((hasDerivAt_id s).sub_const s).const_mul β).const_add σ
      have h₂ := ((((Φ 0).contDiff i).differentiable (by simp)) (σ + β * (s - s))).hasDerivAt
      simpa [Function.comp_def] using h₂.scomp s h₁
    rw [hd.deriv] at hl
    rw [hcurve s, sub_self, mul_zero, add_zero] at hp'
    have hpl : ∀ z : EuclideanSpace ℝ (Fin 3),
        (z 0, z 1) = toPlane (vertProj z) := fun z => (toPlane_vertProj z).symm
    have hdist : dist (P₀ i σ) c = r := by
      rw [h₀.1]
      refine (toPlane_mem_discs hr).2.2.1 ?_
      rw [← hpl]
      exact hp'
    have hP : deriv (P₀ i) σ = vertProj (deriv (Φ 0 i) σ) := by
      rw [show (P₀ i : ℝ → EuclideanSpace ℝ (Fin 2)) = fun u => vertProj (Φ 0 i u) from
        funext (h₀.1 i)]
      exact (Diagram.vertProjL.hasFDerivAt.comp_hasDerivAt σ
        ((((Φ 0).contDiff i).differentiable (by simp)) σ).hasDerivAt).deriv
    have hne := hrim i σ hdist
    have hx : p.1 = Φ 0 i σ := by
      rw [hps, hev.self_of_nhds, hcurve, sub_self, mul_zero, add_zero]
    have hzero : l * β * ⟪P₀ i σ - c, deriv (P₀ i) σ⟫ = 0 := by
      rw [hl] at horth
      simp only [hx, PiLp.smul_apply, smul_eq_mul] at horth
      simp only [show ∀ y, toPlane y = (y 0, y 1) from fun _ => rfl] at horth
      have e : ⟪P₀ i σ - c, deriv (P₀ i) σ⟫ = (Φ 0 i σ 0 - c 0) * deriv (Φ 0 i) σ 0 +
          (Φ 0 i σ 1 - c 1) * deriv (Φ 0 i) σ 1 := by
        rw [h₀.1, hP]
        simp [vertProj, PiLp.inner_apply, Fin.sum_univ_two]
        ring
      rw [e]
      linear_combination horth
    have hl0 : l * β = 0 := (mul_eq_zero.1 hzero).resolve_right hne
    exact Prod.ext (by rw [hl, smul_smul, hl0, zero_smul]; rfl) hv2
  · have hqt : q.2 ∈ Icc (0 : ℝ) 1 := hpq ▸ hpt
    have hpc := (mem_toSlab_iff htr hpt p.1).1 hp
    have hqc := (mem_toSlab_iff htr hqt q.1).1 hq
    obtain ⟨i, s, hps⟩ := Knot.Link.mem_carrier.1 hpc
    obtain ⟨j, t, hqs⟩ := Knot.Link.mem_carrier.1 hqc
    have hd : dist (vertProj p.1) c = r := by
      refine (toPlane_mem_discs hr).2.2.1 ?_
      rw [toPlane_vertProj]
      exact hp'
    have hv : vertProj q.1 = vertProj p.1 :=
      Sweep.vertProj_eq_iff.2 hsh'.symm
    have hni : ∀ {z}, dist z c = r → z ∉ Metric.ball c r := fun h hb => (Metric.mem_ball.1 hb).ne h
    have ei := hs.eq (hmem hpt) (.inl (hps ▸ hni hd))
    have ej := hs.eq (hmem hqt) (.inl (hqs ▸ hv ▸ hni hd))
    rw [hps] at ei
    rw [hqs] at ej
    refine Prod.ext ?_ hpq
    rw [ei, ej]
    refine (apply_eq_of_apply_eq (Φ 0) (hsimple i j s t ?_ ?_))
    · rw [h₀.1, ← ei]; exact hd
    · rw [h₀.1, h₀.1, ← ei, ← ej, hv]

variable {D : Fin 2 → PlaneDiagram X.numComponents} {I : Fin 3 → Fin X.numComponents}
  {lo hi : Fin 3 → ℝ} {pt : Fin 2 → Fin 3 → Fin 3 → ℝ}

open Canon Canon.LinkCobordism in
/-- **A layered slice over a triangle descends.** -/
theorem isDescendingOver_triangle (htr : IsTracedBy X Y E Φ)
    (h : IsShadowTriangle D c r I lo hi pt) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (e : Fin 2)
    (hD : ∀ i θ, D e i θ = vertProj (Φ τ i θ)) {rk : Fin 3 → ℕ} (hrk : Function.Injective rk)
    (hh : ∀ v w, v ≠ w → rk w < rk v → Φ τ (I w) (pt e w v) 2 < Φ τ (I v) (pt e v w) 2) :
    E.toSlab.IsDescendingOver τ (toPlane c) r 0 := by
  have hr := h.pos
  let par : Fin 3 → ℝ → ℝ := fun v s => lo v + s * (hi v - lo v)
  have hpar : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, par v s ∈ Icc (lo v) (hi v) := fun v s hs => by
    have := h.lt v
    constructor <;> nlinarith [hs.1, hs.2]
  have hproj : ∀ i θ, ((Φ τ i θ) 0, (Φ τ i θ) 1) = toPlane (D e i θ) := fun i θ => by
    rw [hD, toPlane_vertProj]
    rfl
  have hpinj : ∀ v s u, par v s = par v u → s = u := fun v s u he => by
    have hv : hi v - lo v ≠ 0 := sub_ne_zero.2 (h.lt v).ne'
    exact mul_right_cancel₀ hv (add_left_cancel he)
  have hinj : ∀ v, InjOn (fun s => ((Φ τ (I v) (par v s)) 0, (Φ τ (I v) (par v s)) 1))
      (Icc 0 1) := fun v s hs u hu he => by
    simp only [hproj] at he
    by_contra hne
    exact PlaneDiagram.SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty (h.self e v)
      (hpar v s hs) (hpar v u hu) (fun h' => hne (hpinj v s u h')) (Picture.toPlane_injective he)
  have hdesc := isDescendingOver_of_pieces (T := E.toSlab) (t := τ) (centre := toPlane c)
    (radius := r) (∅ : Finset (Fin 3)) (fun v s => Φ τ (I v) (par v s)) (fun v => (rk v : ℝ))
    (fun v => (((Φ τ).contDiff (I v)).continuous.comp (by fun_prop)).continuousOn) ?_
    (fun v _ s hs u hu he => hinj v hs hu (by simp only [he]))
    (fun v hv => absurd hv (Finset.notMem_empty v)) ?_ (fun v _ => .inl (hinj v)) ?_
  · simpa using hdesc
  · ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_toSlab_iff htr hτ]
    constructor
    · rintro ⟨hz, hin⟩
      obtain ⟨l, θ, rfl⟩ := Knot.Link.mem_carrier.1 hz
      obtain ⟨v, hv⟩ := ((h.meets e).1 l θ).1 (Metric.mem_closedBall.2
        ((toPlane_mem_discs hr).1.1 (hproj l θ ▸ hin)))
      obtain ⟨θ', hθ', es⟩ := hv.exists_sameParam
      refine ⟨v, (θ' - lo v) / (hi v - lo v), ⟨div_nonneg (by linarith [hθ'.1])
        (by linarith [h.lt v]), div_le_one_of_le₀ (by linarith [hθ'.2]) (by linarith [h.lt v])⟩, ?_⟩
      rw [apply_eq_of_apply_eq (Φ τ) es, show par v ((θ' - lo v) / (hi v - lo v)) = θ' by
        simp [par, div_mul_cancel₀ _ (sub_ne_zero.2 (h.lt v).ne')]]
    · rintro ⟨v, s, hs, rfl⟩
      refine ⟨Knot.Link.mem_carrier.2 ⟨_, _, rfl⟩, ?_⟩
      rw [hproj]
      exact (toPlane_mem_discs hr).1.2 (Metric.mem_closedBall.1
        (((h.meets e).1 _ _).2 ⟨v, onArc_of_mem (hpar v s hs)⟩))
  · intro v _ s hs
    have hend : par v s = lo v ∨ par v s = hi v := by
      rcases hs with rfl | rfl
      exacts [.inl (by simp [par]), .inr (by simp [par])]
    have hin : par v s ∈ Icc (lo v) (hi v) := by
      rcases hend with e | e <;> rw [e]
      exacts [left_mem_Icc.2 (h.lt v).le, right_mem_Icc.2 (h.lt v).le]
    have hle := Metric.mem_closedBall.1 (((h.meets e).1 _ _).2 ⟨v, onArc_of_mem hin⟩)
    have hnlt : ¬ dist (D e (I v) (par v s)) c < r := fun hlt => by
      obtain ⟨v', hv'⟩ := ((h.meets e).2 _ _).1 (Metric.mem_ball.2 hlt)
      obtain rfl := h.disjoint hv'.onArc (onArc_of_mem hin)
      rcases hend with e | e <;> rw [e] at hv'
      exacts [PlaneDiagram.not_inArc_left (h.short _) hv',
        PlaneDiagram.not_inArc_right (h.short _) hv']
    rw [show (Φ τ (I v) (par v s)) 0 = (toPlane (D e (I v) (par v s))).1 by
        rw [← hproj], show (Φ τ (I v) (par v s)) 1 = (toPlane (D e (I v) (par v s))).2 by
        rw [← hproj]]
    exact (toPlane_mem_discs hr).2.2.2 (hle.antisymm (not_lt.1 hnlt))
  · intro v w hvw s hs u hu he
    simp only [hproj] at he
    have hm : (par v s, par w u) ∈
        (D e).arcMeet (I v) (lo v) (hi v) (I w) (lo w) (hi w) :=
      ⟨hpar v s hs, hpar w u hu, Picture.toPlane_injective he⟩
    rw [h.meet e v w hvw, mem_singleton_iff] at hm
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj hm
    simp only [e₁, e₂]
    rcases (hrk.ne hvw).lt_or_gt with hlt | hlt
    · exact .inl ⟨Nat.cast_lt.2 hlt, hh w v hvw.symm hlt⟩
    · exact .inr ⟨Nat.cast_lt.2 hlt, hh v w hvw hlt⟩

end Column

variable {D : Fin 2 → PlaneDiagram n} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}
  {pt : Fin 2 → Fin 3 → Fin 3 → ℝ}

/-- The rim is crossed at the ends of the arcs only, and at simple points. -/
theorem IsShadowTriangle.rim_facts (h : IsShadowTriangle D c r I lo hi pt)
    (htr : ∀ v, EntersTransversally (D 0 (I v)) c (lo v) ∧ LeavesTransversally (D 0 (I v)) c (hi v)) :
    (∀ i θ, dist (D 0 i θ) c = r → ⟪D 0 i θ - c, deriv (D 0 i) θ⟫ ≠ 0) ∧
      ∀ i j s t, dist (D 0 i s) c = r → D 0 i s = D 0 j t → SameParam i j s t := by
  refine ⟨fun i θ hθ => ?_, fun i j s t hs he => ?_⟩
  · obtain ⟨v, hv⟩ := ((h.meets 0).1 i θ).1 (Metric.mem_closedBall.2 hθ.le)
    obtain ⟨rfl, q, hq⟩ := id hv
    have hper := ((D 0).periodic (I v)).int_mul q θ
    have hend : θ + q * (2 * Real.pi) = lo v ∨ θ + q * (2 * Real.pi) = hi v := by
      by_contra hne
      obtain ⟨n₁, n₂⟩ := not_or.1 hne
      exact (Metric.mem_ball.1 (((h.meets 0).2 _ θ).2
        ⟨v, rfl, q, lt_of_le_of_ne hq.1 (Ne.symm n₁), lt_of_le_of_ne hq.2 n₂⟩)).ne hθ
    have hd : deriv (D 0 (I v)) (θ + q * (2 * Real.pi)) = deriv (D 0 (I v)) θ := by
      rw [← deriv_comp_add_const]
      exact congrFun (congrArg deriv (funext fun z => ((D 0).periodic (I v)).int_mul q z)) θ
    rw [← hper, ← hd]
    rcases hend with e | e <;> rw [e]
    exacts [(show ⟪_, _⟫ < (0 : ℝ) from (htr v).1).ne, (show (0 : ℝ) < ⟪_, _⟫ from (htr v).2).ne']
  · by_contra hne
    obtain ⟨v, w, hvw, es, -⟩ := h.exists_pair (Metric.mem_closedBall.2 hs.le) he hne
    rw [(D 0).apply_eq_of_sameParam es] at hs
    exact (Metric.mem_ball.1 (h.inside 0 v w hvw)).ne hs

variable (hQ : Link.IsLinkFamily Q)

include hQ in
/-- **A piece of a family that rests outside the disc of a triangle is a window**, for drawings of
its ends that agree outside a disc which their charts take to it. -/
theorem isWindowStage_triangle (hs : IsStillOutside Q x y c r)
    (h : IsShadowTriangle D c r I lo hi pt)
    (htr : ∀ v, EntersTransversally (D 0 (I v)) c (lo v) ∧ LeavesTransversally (D 0 (I v)) c (hi v))
    (hD : ∀ e i θ, D e i θ = vertProj (Q (![x, y] e) i θ))
    (hreg : ∀ e, ∃ P : PlaneDiagram n, P.IsProjectionOf (Q (![x, y] e)))
    {rk : Fin 2 → Fin 3 → ℕ} (hrk : ∀ e, Function.Injective (rk e))
    (hh : ∀ e v w, v ≠ w → rk e w < rk e v →
      Q (![x, y] e) (I w) (pt e w v) 2 < Q (![x, y] e) (I v) (pt e v w) 2)
    {a : SameLink.Drawing (Q x)} {b : SameLink.Drawing (Q y)} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}
    (hρ : 0 < ρ) (hag : AgreeOutside a.diagram b.diagram (Canon.roundDisc o ρ) m)
    (hra : TouchesRimAtEnds a.diagram (Canon.roundDisc o ρ))
    (hrb : TouchesRimAtEnds b.diagram (Canon.roundDisc o ρ))
    (hca : a.chart '' Canon.roundDisc o ρ = Canon.roundDisc (toPlane c) r)
    (hcb : b.chart '' Canon.roundDisc o ρ = Canon.roundDisc (toPlane c) r)
    (heq : EqOn a.chart b.chart (interior (Canon.roundDisc o ρ))ᶜ) :
    ∃ S : Knot.LinkCobordism (Q x) (Q y),
      IsWindowStage a b (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)) S
        (toPlane c) r o ρ m := by
  have hr := h.pos
  set f := Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y) with hf
  set w : ℝ → ℝ := fun t => x + Link.Isotopy.profile t • (y - x) with hw
  have hwmem : ∀ t, w t ∈ uIcc x y := fun t =>
    (convex_uIcc x y).add_smul_sub_mem left_mem_uIcc right_mem_uIcc
      (Link.Isotopy.profile_mem_Icc t)
  have hw0 : f.toFun 0 = Q x := by
    rw [Link.Isotopy.alongTo_apply, Link.Isotopy.profile_of_le (by norm_num)]
    simp
  have hw1 : f.toFun 1 = Q y := by
    rw [Link.Isotopy.alongTo_apply, Link.Isotopy.profile_of_ge (by norm_num)]
    simp
  set S := f.track (Equiv.refl _) fun _ _ => rfl
  have hS : S.IsTrackOf f := f.isTrackOf_track _ _
  have htraced : IsTracedBy a.toDrawnLink b.toDrawnLink S f.toFun :=
    ⟨fun i => f.contDiff_apply i, fun t _ z => hS.2 t z⟩
  have hstill : IsStillOutside f.toFun 0 1 c r := fun t _ i θ ho => by
    rw [hw0] at ho ⊢
    exact hs (w t) (hwmem t) i θ ho
  have hplanes : ∀ e, ∃ P : PlaneDiagram n, P.IsProjectionOf (f.toFun (![0, 1] e)) ∧
      ∀ i θ, P i θ = D e i θ := by
    intro e
    obtain ⟨P, hP⟩ := hreg e
    refine ⟨P, ?_, fun i θ => by rw [hD, hP.1]⟩
    fin_cases e
    · exact hw0.symm ▸ hP
    · exact hw1.symm ▸ hP
  choose P hP hPD using hplanes
  obtain ⟨hrim, hsimple⟩ := IsShadowTriangle.rim_facts h htr
  have hP0 : ∀ i, (P 0 i : ℝ → EuclideanSpace ℝ (Fin 2)) = D 0 i := fun i => funext (hPD 0 i)
  refine ⟨S, hS, ⟨f.toFun, htraced⟩, ?_, fun τ hτ z hz => ?_, ?_, ?_, hρ, hag, hra, hrb, hca, hcb,
    heq⟩
  · exact isColumn_of_still (X := a.toDrawnLink) (Y := b.toDrawnLink) htraced (hP 0) (hP 1) hstill
      hr (fun i θ => by rw [hP0]; exact hrim i θ)
      fun i j s t => by rw [hPD, hPD]; exact hsimple i j s t
  · rw [hS.2 τ z]
    simp only [Knot.Link.mem_carrier]
    show (∃ i s, Q (w τ) i s = z) ↔ ∃ i s, Q x i s = z
    have hout : ∀ {p}, p = z → vertProj p ∉ Metric.ball c r := fun {p} hp hb => hz <| by
      rw [← hp, ← toPlane_vertProj]
      exact (toPlane_mem_discs hr).2.1.2 (Metric.mem_ball.1 hb)
    constructor
    · rintro ⟨i, s, e⟩
      exact ⟨i, s, (hs.eq (hwmem τ) (.inl (hout e))).symm.trans e⟩
    · rintro ⟨i, s, e⟩
      exact ⟨i, s, (hs.eq (hwmem τ) (.inr (hout e))).trans e⟩
  · exact isDescendingOver_triangle (X := a.toDrawnLink) (Y := b.toDrawnLink) htraced h
      (left_mem_Icc.2 zero_le_one) 0 (fun i θ => by rw [hD, hw0]; rfl) (hrk 0)
      (by rw [hw0]; exact hh 0)
  · exact isDescendingOver_triangle (X := a.toDrawnLink) (Y := b.toDrawnLink) htraced h
      (right_mem_Icc.2 zero_le_one) 1 (fun i θ => by rw [hD, hw1]; rfl) (hrk 1)
      (by rw [hw1]; exact hh 1)

end KhovanovStudies.LasagnaBraid

end

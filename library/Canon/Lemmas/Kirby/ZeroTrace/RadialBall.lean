/-
The ball in the rounded trace of a tube as the complement of thin handles.
-/
import Canon.Lemmas.Kirby.ZeroTrace.RadialStretch
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace

/-!
# The ball beside thin handles

In the rounded trace of a tube `T` the complement of thin handles is a smooth copy of the ball, up
to and on its boundary: near the attaching regions the ball is stretched along its rays, elsewhere
it is the given ball.

## Main definitions

* `Kirby.radialBall T`: the map of the ball.

## Main results

* `Kirby.isLocalDiffeomorphWithinAt_radialBall`: it is smooth with bijective differential at every
  point of the closed ball.
* `Kirby.injOn_radialBall`, `Kirby.mem_ballSide_of_radialBall_eq`, `Kirby.exists_radialBall_eq`: it
  is a bijection onto the complement of the thin handles.
* `Kirby.radialBall_tube`: its values on the tube.
* `Kirby.preservesAt_radialBall`: it preserves the orientation of the rounded trace.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

open HandleRounding

variable {n : ℕ} [NeZero n] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube K)

/-- The ball near the `i`-th handle, stretched along its rays. -/
def stretchedHandle (i : Fin n) (q : ℂ × ℂ) : (roundedGluing T).Space :=
  (roundedGluing T).inl (i, toRegion (stretch q))

open Classical in
/-- The map of the ball onto the complement of the thin handles. -/
def radialBall (p : EuclideanSpace ℝ (Fin 4)) : (roundedGluing T).Space :=
  if h : ∃ x : Fin n × (ℂ × ℂ), x.2 ∈ shell ∧ collarMap T x.1 x.2 = p then
    stretchedHandle T h.choose.1 h.choose.2
  else (roundedGluing T).inr (toBallRegion T p)

/-- Near the attaching regions the map is the stretching in collar coordinates. -/
theorem radialBall_collarMap (i : Fin n) {q : ℂ × ℂ} (hq : q ∈ shell) :
    radialBall T (collarMap T i q) = stretchedHandle T i q := by
  have h : ∃ x : Fin n × (ℂ × ℂ), x.2 ∈ shell ∧ collarMap T x.1 x.2 = collarMap T i q :=
    ⟨(i, q), hq, rfl⟩
  rw [radialBall, dif_pos h]
  obtain ⟨h1, h2⟩ := eq_of_collarMap_eq T h.choose_spec.1 hq h.choose_spec.2
  rw [h1, h2]

/-- Off the boxes around the attaching regions the map is the inclusion. -/
theorem radialBall_eq_inr {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ ballRegion T) :
    radialBall T p = (roundedGluing T).inr (toBallRegion T p) := by
  by_cases h : ∃ x : Fin n × (ℂ × ℂ), x.2 ∈ shell ∧ collarMap T x.1 x.2 = p
  · obtain ⟨⟨i, q⟩, hq, rfl⟩ := h
    obtain ⟨hr, hU⟩ := mem_handleOverlap_of_collarMap_mem T i hq hp
    have h1 : 1 ≤ ‖q.1‖ := one_le_of_collarMap_mem T i hq hp.1
    have h2 : ‖q.1‖ < 5 / 4 := hq.2
    have hk : stretch q = q := stretch_eq_self h1 (by linarith) (hU.2.imp le_of_lt le_of_lt)
    have he : toRegion q = ⟨q, hr⟩ := Subtype.ext (val_toRegion hr)
    have hU' : (i, (⟨q, hr⟩ : region)) ∈ (handlesOverlap : TopologicalSpace.Opens _) := hU
    rw [radialBall_collarMap T i hq, stretchedHandle, hk, he, ← (roundedGluing T).inr_σ hU']
    refine congrArg (roundedGluing T).inr (Subtype.ext ?_)
    rw [val_toBallRegion T hp]
    exact val_gluingMap T hU'
  · rw [radialBall, dif_neg h]

/-- The map of the ball is a local diffeomorphism at every point, also on the boundary. -/
theorem isLocalDiffeomorphWithinAt_radialBall {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (radialBall T) (closedBall 0 1) p := by
  have hud : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) p :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) p hp
  by_cases h : p ∈ ⋃ i, collarMap T i '' shell
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    have himg := (isOpen_image_collarMap T i).mem_nhds (mem_image_of_mem (collarMap T i) hq)
    set τ := invFunOn (collarMap T i) shell with hτ
    have hτq : τ (collarMap T i q) = q := invFunOn_collarMap T i hq
    have h1 := one_le_of_collarMap_mem T i hq hp
    have h2 : ‖q.1‖ < 5 / 4 := hq.2
    have hτd := contDiffAt_invFunOn_collarMap T i (mem_image_of_mem (collarMap T i) hq)
    have hev : ∀ᶠ x in 𝓝[closedBall 0 1] collarMap T i q,
        x ∈ collarMap T i '' shell ∧ x ∈ closedBall 0 1 :=
      inter_mem (nhdsWithin_le_nhds himg) self_mem_nhdsWithin
    have hsd := contDiffAt_stretch (q := q) (by linarith) (by linarith)
    refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart finrank_euclideanSpace_fin
      (isLocalDiffeomorphAt_inl_roundedGluing T i) (G := fun x => toRegion (stretch (τ x)))
      (F := stretch ∘ τ) hud ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hev] with x ⟨⟨q', hq', hqx⟩, hx⟩
      subst hqx
      have e' : τ (collarMap T i q') = q' := invFunOn_collarMap T i hq'
      rw [radialBall_collarMap T i hq']
      show stretchedHandle T i q' = (roundedGluing T).inl (i, toRegion (stretch (τ _)))
      rw [e']
      rfl
    · rw [radialBall_collarMap T i hq, hτq]
      rfl
    · filter_upwards [hev] with x ⟨⟨q', hq', hqx⟩, hx⟩
      subst hqx
      have e' : τ (collarMap T i q') = q' := invFunOn_collarMap T i hq'
      simp only [comp_apply, e']
      exact val_toRegion (stretch_mem_ballSide (one_le_of_collarMap_mem T i hq' hx) hq'.2).1
    · simp only [comp_apply, hτq]
      exact val_toRegion (stretch_mem_ballSide h1 hq.2).1
    · exact ContDiffAt.comp _ (hτq.symm ▸ hsd) hτd
    · have hr := (hsd.differentiableAt (by simp)).hasFDerivAt
      rw [← hτq] at hr
      rw [(hr.comp _ (hτd.differentiableAt (by simp)).hasFDerivAt).fderiv, hτq]
      have hid : collarMap T i ∘ τ =ᶠ[𝓝 (collarMap T i q)] id := by
        filter_upwards [himg] with y hy using invFunOn_eq hy
      have hf := ((contDiffAt_collarMap T i (ne_zero_of_mem_shell hq)).differentiableAt
        (by simp)).hasFDerivAt
      rw [← hτq] at hf
      have he := ((hf.comp _ (hτd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        hid.symm).unique (hasFDerivAt_id _)
      intro v w hvw
      have h3 := injective_fderiv_stretch (q := q) (by linarith) (by linarith) hvw
      rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) v, ← ContinuousLinearMap.id_apply (R₁ := ℝ) w,
        ← he]
      exact congrArg (fderiv ℝ (collarMap T i) (τ (collarMap T i q))) h3
  · have hZ := notMem_boxes T h
    have hev : ∀ᶠ x in 𝓝[closedBall 0 1] p, x ∈ ballRegion T := by
      filter_upwards [nhdsWithin_le_nhds ((isClosed_boxes T).isOpen_compl.mem_nhds hZ),
        self_mem_nhdsWithin] with x hx hx' using ⟨hx', hx⟩
    refine isLocalDiffeomorphWithinAt_of_factor (exists_domainChart_ballRegion T)
      finrank_euclideanSpace_fin (isLocalDiffeomorphAt_inr_roundedGluing T)
      (G := toBallRegion T) (F := id) hud (hev.mono fun x hx => radialBall_eq_inr T hx)
      (radialBall_eq_inr T ⟨hp, hZ⟩) (hev.mono fun x hx => val_toBallRegion T hx)
      (val_toBallRegion T ⟨hp, hZ⟩) contDiffAt_id ?_
    rw [fderiv_id]
    exact fun v w e => e

/-- A value of the map of the ball is a stretched point near a handle or a point of the ball outside
the overlap. -/
theorem radialBall_cases {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall 0 1) :
    (∃ i, ∃ q ∈ shell, 1 ≤ ‖q.1‖ ∧ collarMap T i q = p ∧
        radialBall T p = stretchedHandle T i q) ∨
      ∃ h : p ∈ ballRegion T, (⟨p, h⟩ : ballRegion T) ∉ ballOverlap T ∧
        radialBall T p = (roundedGluing T).inr ⟨p, h⟩ := by
  by_cases h : p ∈ ⋃ i, collarMap T i '' shell
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    exact Or.inl ⟨i, q, hq, one_le_of_collarMap_mem T i hq hp, rfl, radialBall_collarMap T i hq⟩
  · have hb : p ∈ ballRegion T := ⟨hp, notMem_boxes T h⟩
    refine Or.inr ⟨hb, h, ?_⟩
    rw [radialBall_eq_inr T hb]
    exact congrArg _ (Subtype.ext (val_toBallRegion T hb))

/-- Off the overlap the points of the handles miss the part of the ball. -/
theorem inl_ne_inr {x : Fin n × region} {p : ballRegion T} (hp : p ∉ ballOverlap T) :
    (roundedGluing T).inl x ≠ (roundedGluing T).inr p := fun h => by
  obtain ⟨hU, hσ⟩ := (roundedGluing T).inl_eq_inr_iff.1 h
  exact hp (hσ ▸ gluingMap_mem T hU)

/-- The map of the ball is injective. -/
theorem injOn_radialBall : InjOn (radialBall T) (closedBall 0 1) := by
  intro p hp p' hp' he
  rcases radialBall_cases T hp with ⟨i, q, hq, hq1, hqp, e⟩ | ⟨hb, hV, e⟩ <;>
    rcases radialBall_cases T hp' with ⟨j, q', hq', hq1', hqp', e'⟩ | ⟨hb', hV', e'⟩
  · have h1 := (roundedGluing T).inl_injective (e.symm.trans (he.trans e'))
    have h2 := congrArg (fun x : Fin n × region => (x.2 : ℂ × ℂ)) h1
    simp only [val_toRegion (stretch_mem_ballSide hq1 hq.2).1,
      val_toRegion (stretch_mem_ballSide hq1' hq'.2).1] at h2
    have h3 : i = j := congrArg Prod.fst h1
    rw [← hqp, ← hqp', h3, injOn_stretch ⟨hq1, hq.2⟩ ⟨hq1', hq'.2⟩ h2]
  · exact absurd (e.symm.trans (he.trans e')) (inl_ne_inr T hV')
  · exact absurd (e'.symm.trans (he.symm.trans e)) (inl_ne_inr T hV)
  · exact Subtype.mk.inj ((roundedGluing T).inr_injective (e.symm.trans (he.trans e')))

/-- Near a handle the values of the map of the ball lie outside the thin handle. -/
theorem mem_ballSide_of_radialBall_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall 0 1)
    {i : Fin n} {q : region} (h : radialBall T p = (roundedGluing T).inl (i, q)) :
    (q : ℂ × ℂ) ∈ ballSide := by
  rcases radialBall_cases T hp with ⟨j, q', hq', hq1, -, e⟩ | ⟨hb, hV, e⟩
  · have h1 := (roundedGluing T).inl_injective (e.symm.trans h)
    have h2 := stretch_mem_ballSide hq1 hq'.2
    have h3 : toRegion (stretch q') = q := congrArg Prod.snd h1
    rwa [← h3, val_toRegion h2.1]
  · exact absurd (h.symm.trans e) (inl_ne_inr T hV)

/-- The map of the ball reaches every point outside the thin handles. -/
theorem exists_radialBall_eq (i : Fin n) {q : region} (hq : (q : ℂ × ℂ) ∈ ballSide) :
    ∃ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      radialBall T p = (roundedGluing T).inl (i, q) := by
  obtain ⟨q', h1, h2, e⟩ := exists_stretch_eq hq
  refine ⟨collarMap T i q', mem_closedBall_zero_iff.2 ?_, ?_⟩
  · rw [norm_collarMap T i (by linarith)]
    linarith
  · rw [radialBall_collarMap T i ⟨by linarith, h2⟩, stretchedHandle, e]
    exact congrArg (fun z => (roundedGluing T).inl (i, z)) (Subtype.ext (val_toRegion q.2))

/-- The values of the map of the ball on the tube. -/
theorem radialBall_tube (i : Fin n) (t : ℝ) (β : ℂ) :
    radialBall T (T i (t, β)) = (roundedGluing T).inl
      (i, toRegion ((2 - edge β) • (Circle.exp t : ℂ), edge β • β)) := by
  have hn : ‖(Circle.exp t : ℂ)‖ = 1 := Circle.norm_coe _
  have h : collarMap T i ((Circle.exp t : ℂ), β) = T i (t, β) := by
    rw [collarMap, hn, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    exact congrArg Subtype.val (T.apply_eq_iff.2 ⟨rfl, rfl, m, by rw [hm]; ring⟩)
  rw [← h, radialBall_collarMap T i (mem_shell_of_norm_eq_one hn), stretchedHandle,
    stretch_of_norm_eq_one hn]

/-- The map of the ball preserves the orientation that extends the one of the ball. -/
theorem preservesAt_radialBall {o : Manifold.Orientation (𝓡∂ 4) (roundedGluing T).Space}
    (ho : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o (roundedBall T) p) :
    ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o (radialBall T) p := by
  have hnh : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, closedBall 0 1 ∈ 𝓝 p := fun p hp =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  have hld := fun p (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
    isLocalDiffeomorphWithinAt_radialBall T (ball_subset_closedBall hp)
  have hbij : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Bijective (mfderiv (𝓡 4) (𝓡∂ 4) (radialBall T) p) := fun p hp => by
    obtain ⟨-, A, hA, hb⟩ := hld p hp
    rw [(hA.hasMFDerivAt (hnh p hp)).mfderiv]
    exact hb
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_ball_self one_pos
  have he : radialBall T =ᶠ[𝓝 0] roundedBall T := by
    filter_upwards [hnh 0 h0, (isClosed_boxes T).isOpen_compl.mem_nhds
      (zero_mem_ballRegion T).2] with p hp hp'
    rw [radialBall_eq_inr T ⟨hp, hp'⟩, roundedBall_eq_inr T ⟨hp, hp'⟩]
  exact fun p hp => ((ho 0 h0).congr_of_eventuallyEq he.symm).of_isPreconnected
    (convex_ball _ _).isPreconnected
    (fun p hp => ((hld p hp).1.contMDiffAt (hnh p hp)).of_le (by simp)) hbij h0 hp

end Kirby

end

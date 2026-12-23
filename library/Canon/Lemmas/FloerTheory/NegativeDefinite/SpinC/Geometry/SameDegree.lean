/-
Glued structures with one map on the incoming end and degree zero on meridian discs.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Retraction
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.TorusExtension
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.SameLower
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.TubeRadius

/-!
# Equal structures from degree zero

The outgoing end of a trace is a filling, whose core is reached from the centre alone.  For two
glued data with one map on the incoming end the homotopy over the exterior of a thin solid torus
extends with one zero, on the core, when lifts of the outgoing maps on a meridian disc carried
along it have degree zero; then the two structures are equal.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.TraceModel.gluedFields_spinC_eq_of_degree`: the criterion.
-/

open Module Set Filter Bundle Metric Function FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC.TraceModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {D : TraceModel X M N}
  {P₀ P₁ : Finset (ℝ × M)}

/-- The crossing is inverted by going back along the orbit. -/
theorem base_point_across {y : M} (hy : y ∉ D.core) :
    D.lower.base (D.upper.point 0 (D.across y)) = y := by
  have hL := (D.length_pos _ hy).le
  have h := (D.upper_point_eq hy (right_mem_Icc.2 hL)).2.2.2
  rw [sub_self] at h
  rw [h]
  exact (D.point_length _ hy _ (right_mem_Icc.2 hL)).2.1

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y}
  {T : Knot.Tube K} {p q r s : ℤ} {oN : Manifold.Orientation (𝓡 3) N}
  (Fi : Surgery.Filling oY T p q r s N oN)

/-- The meridian disc at a parameter and a radius. -/
def meridianPoint (a ρ : ℝ) (w : ℂ) : N := Fi.h (a, (ρ : ℂ) * w)

variable (F₀ : D.JoinData (P₀ : Set (ℝ × M))) (F₁ : D.JoinData (P₁ : Set (ℝ × M)))

/-- The path of the outgoing maps read over the exterior. -/
def JoinData.outerPath (τ : ℝ) (z : N) : ℝ × ℂ :=
  D.transfer (D.lower.base (D.upper.point 0 z))
    (F₀.backForth F₁ (2 * τ - 1) (D.lower.base (D.upper.point 0 z)))

/-- **Equal structures from degree zero.** -/
theorem gluedFields_spinC_eq_of_degree [T2Space X] [T1Space M] (hD : D.IsRegular)
    (hP₀ : ∀ q ∈ P₀, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))
    (hP₁ : ∀ q ∈ P₁, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))
    (ha : F₀.lowerMap = F₁.lowerMap) (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ) (a : ℝ)
    (hlines : ∀ E : Finset M, (∀ y ∈ E, y ∉ D.core) → ∃ C : Set X, IsEmbeddedOneManifold C ∧
      D.centre ∈ C ∧ (∀ x ∈ D.lower.domain, D.lower.base x ∈ E → x ∈ C) ∧
      ∀ x ∈ D.upper.domain, D.upper.base x = Fi.h (a + π, 0) → x ∈ C)
    (hdeg : ∀ ρ, 0 < ρ → ρ ≤ 1 →
      (∀ q, q ∈ P₀ ∨ q ∈ P₁ → q.2 ∉ D.core →
        D.across q.2 ∉ Fi.h '' (univ ×ˢ closedBall (0 : ℂ) ρ)) →
      ∀ (s₀ s₁ : ℂ → ℂ × ℂ) (S : ℝ × ℂ → ℂ × ℂ), ContinuousOn s₀ (closedBall 0 1) →
      (∀ w ∈ closedBall (0 : ℂ) 1,
        IsSpinor (F₀.upperMap (meridianPoint Fi a ρ w)) (s₀ w) ∧ s₀ w ≠ 0) →
      ContinuousOn s₁ (closedBall 0 1) →
      (∀ w ∈ closedBall (0 : ℂ) 1,
        IsSpinor (F₁.upperMap (meridianPoint Fi a ρ w)) (s₁ w) ∧ s₁ w ≠ 0) →
      ContinuousOn S (Icc 0 1 ×ˢ sphere 0 1) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1,
        IsSpinor (F₀.outerPath F₁ p.1 (meridianPoint Fi a ρ p.2)) (S p) ∧ S p ≠ 0) →
      (∀ w ∈ sphere (0 : ℂ) 1, S (0, w) = s₀ w) →
      Winds (fun θ => spinorFactor (s₁ (rim θ)) (S (1, rim θ))) 0) :
    (pairOfFields oX g (gluedFields F₀ hP₀)).spinC =
      (pairOfFields oX g (gluedFields F₁ hP₁)).spinC := by
  classical
  -- the feet and the thin torus
  let E : Finset M := ((P₀ ∪ P₁).filter fun q => q.2 ∉ D.core).image Prod.snd
  have hE : ∀ y ∈ E, y ∉ D.core := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 hq).2
  have hE₀ : ∀ q ∈ P₀, q.2 ∉ D.core → q.2 ∈ E := fun q hq hy => Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hq, hy⟩)
  have hE₁ : ∀ q ∈ P₁, q.2 ∉ D.core → q.2 ∈ E := fun q hq hy => Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_union_right _ hq, hy⟩)
  have hacr : ∀ {y : M}, y ∉ D.core → D.across y ∉ Fi.coreCircle := fun {y} hy =>
    hrange.subset ⟨y, hy, rfl⟩
  let back : N → M := fun z => D.lower.base (D.upper.point 0 z)
  have hback : ∀ {z : N}, z ∉ Fi.coreCircle →
      back z ∉ D.core ∧ D.across (back z) = z := fun {z} hz => by
    obtain ⟨y, hy, rfl⟩ := hrange.superset hz
    simp only [back, base_point_across hy]
    exact ⟨hy, trivial⟩
  have hbackc : ContinuousOn back Fi.coreCircleᶜ := by
    refine D.lower.continuousOn_base.comp (D.upper.continuousOn_point.comp
      (continuous_const.prodMk continuous_id).continuousOn fun z _ => ?_) fun z hz => ?_
    · obtain ⟨x, hx, rfl⟩ := D.upper.exists_foot z
      exact ⟨x, hx, rfl, left_mem_Icc.2 (D.upper.time_nonneg x hx)⟩
    · obtain ⟨y, hy, rfl⟩ := hrange.superset hz
      have hL := (D.length_pos _ hy).le
      have h := (D.upper_point_eq hy (right_mem_Icc.2 hL)).2.2.2
      rw [sub_self] at h
      rw [h]
      exact (D.point_length _ hy _ (right_mem_Icc.2 hL)).1
  obtain ⟨ρ, hρ, hρ1, hρE⟩ := Fi.exists_radius (E.image D.across) fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact hacr (hE y hy)
  obtain ⟨R, hRc, hRmap, hR0, hR1, hRin⟩ := Fi.exists_retraction_radius hρ
  set O : Set N := Fi.h '' (univ ×ˢ ball (0 : ℂ) ρ)
  set U : Set M := (D.core ∪ (E : Set M))ᶜ
  have hO : IsOpen O := Fi.isOpenMap_h _ (isOpen_univ.prod isOpen_ball)
  have hcoreO : ∀ {z : N}, z ∈ Oᶜ → z ∉ Fi.coreCircle := fun {z} hz ⟨t, ht⟩ =>
    hz ⟨(t, 0), ⟨mem_univ _, mem_ball_self hρ⟩, ht⟩
  have houtE : ∀ {z : N}, z ∉ Fi.coreCircle → z ∉ E.image D.across → back z ∈ U :=
    fun {z} hz hzE h =>
    h.elim (hback hz).1 fun h' => hzE (Finset.mem_image.2 ⟨_, h', (hback hz).2⟩)
  -- the path over the exterior
  obtain ⟨hpc, hp0⟩ := backForth_spec F₀ F₁ ha
    (fun q hq => (em (q.2 ∈ D.core)).symm.imp (hE₀ q hq) id)
    (fun q hq => (em (q.2 ∈ D.core)).symm.imp (hE₁ q hq) id)
  have hu : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → 2 * τ - 1 ∈ Icc (-1 : ℝ) 1 := fun hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let Ψ : ℝ → N → ℝ × ℂ := F₀.outerPath F₁
  have hKF : ∀ {z : N}, z ∈ Oᶜ \ (E.image D.across : Set N) → back z ∈ U := fun hz =>
    houtE (hcoreO hz.1) fun h => hz.2 h
  have hΨc : ContinuousOn (fun q : ℝ × N => Ψ q.1 q.2)
      (Icc 0 1 ×ˢ (Oᶜ \ (E.image D.across : Set N))) :=
    (D.continuousOn_transfer.comp (hbackc.comp continuous_snd.continuousOn
      fun q hq => hcoreO hq.2.1) fun q hq => (hback (hcoreO hq.2.1)).1).clm_apply
      (hpc.comp (f := fun q : ℝ × N => (2 * q.1 - 1, back q.2))
        ((by fun_prop : Continuous fun q : ℝ × N => 2 * q.1 - 1).continuousOn.prodMk
          (hbackc.comp continuous_snd.continuousOn fun q hq => hcoreO hq.2.1))
        fun q hq => ⟨hu hq.1, hKF hq.2⟩)
  have hΨ0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ Oᶜ \ (E.image D.across : Set N), Ψ τ z ≠ 0 :=
    fun τ hτ z hz h0 => by
      have hy : back z ∉ D.core := fun h => hKF hz (Or.inl h)
      refine hp0 _ (hu hτ) _ hy (fun h => hKF hz (Or.inr h)) ?_
      refine (ContinuousLinearMap.isUnit_iff_bijective.1 (D.isUnit_transfer hy)).1 ?_
      rw [map_zero]
      exact h0
  have hΨe : ∀ z ∈ Oᶜ \ (E.image D.across : Set N),
      Ψ 0 z = F₀.upperMap z ∧ Ψ 1 z = F₁.upperMap z := fun z hz => by
    obtain ⟨hy, e⟩ := hback (hcoreO hz.1)
    constructor
    · show D.transfer (back z) (F₀.backForth F₁ _ (back z)) = _
      norm_num [JoinData.backForth]
      rw [F₀.joining_one _ hy, e]
    · show D.transfer (back z) (F₀.backForth F₁ _ (back z)) = _
      norm_num [JoinData.backForth]
      rw [F₁.joining_one _ hy, e]
  -- the lifts on the disc
  have hmcont : Continuous (meridianPoint Fi a ρ) :=
    Fi.contMDiff_h.continuous.comp (by fun_prop)
  obtain ⟨s₀, hs₀, hs₀p⟩ := exists_hasPoleDegree_lift
    (f := fun w => F₀.upperMap (meridianPoint Fi a ρ w))
    (F₀.continuous_upperMap.comp hmcont).continuousOn fun w _ => F₀.upperMap_ne_zero _
  obtain ⟨s₁, hs₁, hs₁p⟩ := exists_hasPoleDegree_lift
    (f := fun w => F₁.upperMap (meridianPoint Fi a ρ w))
    (F₁.continuous_upperMap.comp hmcont).continuousOn fun w _ => F₁.upperMap_ne_zero _
  have huniq : ∀ {x x' : ℝ × ℂ}, Fi.h x = Fi.h x' → x.2 = x'.2 := fun {x x'} e =>
    (Fi.h_injective e).1
  have hEρ : ∀ t w, ‖w‖ ≤ ρ → Fi.h (t, w) ∉ (E.image D.across : Set N) := fun t w hw h =>
    hρE _ h ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
  have hmeet : ∀ t w, ‖w‖ ≤ ρ → (Fi.h (t, w) ∈ Oᶜ ↔ ‖w‖ = ρ) := fun t w hw =>
    ⟨fun h => hw.antisymm (not_lt.1 fun hlt =>
      h ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, rfl⟩), fun he => by
      rintro ⟨x, ⟨-, hx⟩, e⟩
      rw [mem_ball_zero_iff, huniq e] at hx
      exact hx.ne he⟩
  have hrim : ∀ w ∈ sphere (0 : ℂ) 1,
      meridianPoint Fi a ρ w ∈ Oᶜ \ (E.image D.across : Set N) := fun w hw => by
    have e : ‖(ρ : ℂ) * w‖ = ρ := by
      rw [norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.1 hw, mul_one,
        Real.norm_of_nonneg hρ.le]
    exact ⟨(hmeet _ _ e.le).2 e, hEρ _ _ e.le⟩
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - u) * τ ∈ Icc (0 : ℝ) 1 :=
    fun u hu τ hτ => ⟨mul_nonneg (sub_nonneg.2 hu.2) hτ.1,
      mul_le_one₀ (sub_le_self _ hu.1) hτ.1 hτ.2⟩
  obtain ⟨S, hS, hSp, hrel⟩ := exists_lift_rel
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_sphere (0 : ℂ) 1))
    (f := fun p : ℝ × (ℝ × ℂ) => Ψ ((1 - p.1) * p.2.1) (meridianPoint Fi a ρ p.2.2))
    (hΨc.comp (f := fun p : ℝ × (ℝ × ℂ) => ((1 - p.1) * p.2.1, meridianPoint Fi a ρ p.2.2))
      ((by fun_prop : Continuous fun p : ℝ × (ℝ × ℂ) => (1 - p.1) * p.2.1).prodMk
        (hmcont.comp (continuous_snd.comp continuous_snd))).continuousOn
      fun p hp => ⟨hmem _ hp.1 _ hp.2.1, hrim _ hp.2.2⟩)
    (fun p hp => hΨ0 _ (hmem _ hp.1 _ hp.2.1) _ (hrim _ hp.2.2))
    (hs₀.comp continuous_snd.continuousOn fun p hp => sphere_subset_closedBall hp.2)
    (fun p hp => by
      show IsSpinor (Ψ ((1 - 1) * p.1) _) (s₀ p.2) ∧ s₀ p.2 ≠ 0
      rw [sub_self, zero_mul, (hΨe _ (hrim _ hp.2)).1]
      exact hs₀p _ (sphere_subset_closedBall hp.2))
  have hSp' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1,
      IsSpinor (Ψ p.1 (meridianPoint Fi a ρ p.2)) (S p) ∧ S p ≠ 0 := fun p hp => by
    simpa using hSp p hp
  have hS0 : ∀ w ∈ sphere (0 : ℂ) 1, S (0, w) = s₀ w := fun w hw =>
    hrel (0, w) ⟨left_mem_Icc.2 zero_le_one, hw⟩ fun u _ => congrArg
      (fun c => Ψ c (meridianPoint Fi a ρ w)) (by ring)
  have hwinds := hdeg ρ hρ hρ1 (fun q hq hy h => hρE _ (Finset.mem_image_of_mem _
      (hq.elim (fun hq => hE₀ q hq hy) fun hq => hE₁ q hq hy)) h)
    s₀ s₁ S hs₀ hs₀p hs₁ hs₁p hS hSp' hS0
  -- the homotopy of the outgoing maps
  obtain ⟨Φ, hΦc, hΦ0, hΦe, hΦK⟩ := exists_homotopy_solidTorus Fi.contMDiff_h.continuous
    Fi.h_periodic hρ (fun {t t' w w'} _ _ e => Fi.h_injective e) hO.isClosed_compl
    (fun z hz h => hz (image_mono (prod_mono subset_rfl ball_subset_closedBall) h))
    hmeet (fun t w hw => hEρ t w hw.le) F₀.continuous_upperMap.continuousOn
    F₁.continuous_upperMap.continuousOn (fun z _ => F₀.upperMap_ne_zero z)
    (fun z _ => F₁.upperMap_ne_zero z) hΨc hΨ0 hΨe a hs₀ hs₀p hs₁ hs₁p hS hSp' hS0 hwinds
  obtain ⟨C, hC, hcC, hline, hcore⟩ := hlines E hE
  let E' : Finset N := insert (Fi.h (a + π, 0)) (E.image D.across)
  have hz₀ : Fi.h (a + π, 0) ∈ Fi.coreCircle := ⟨a + π, rfl⟩
  have hEE' : ∀ y, y ∉ D.core → y ∉ E → D.across y ∉ E' := fun y hy hyE h => by
    rcases Finset.mem_insert.1 h with e | h
    · exact hacr hy (e ▸ hz₀)
    · obtain ⟨y', hy', e⟩ := Finset.mem_image.1 h
      rw [← base_point_across hy, ← e, base_point_across (hE y' hy')] at hyE
      exact hyE hy'
  have hline' : ∀ x ∈ D.upper.domain, D.upper.base x ∈ E' → x ∈ C := fun x hx h => by
    rcases Finset.mem_insert.1 h with e | h
    · exact hcore x hx e
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      have hl : x ∈ D.lower.domain := by
        have hL := (D.length_pos _ (hE y hy)).le
        obtain ⟨hx', -, hb⟩ := D.upper.point_mem x hx 0 (left_mem_Icc.2 (D.upper.time_nonneg x hx))
        by_contra hl
        have h0 := hD.upper_only x ⟨hx, hl⟩ 0 (left_mem_Icc.2 (D.upper.time_nonneg x hx))
        rw [← e, ← sub_self (D.length y),
          (D.upper_point_eq (hE y hy) (right_mem_Icc.2 hL)).2.2.2] at h0
        exact h0 (D.point_length _ (hE y hy) _ (right_mem_Icc.2 hL)).1
      refine hline x hl ?_
      have he := D.base_eq x ⟨hl, hx⟩
      have hy' := (D.mem_upper_iff x hl).1 hx
      rwa [← base_point_across hy', ← he, ← e, base_point_across (hE y hy)]
  refine gluedFields_spinC_eq_of_retraction F₀ F₁ hP₀ hP₁ ha hE₀ hE₁ hC hcC hline hline' hEE'
    D.continuousOn_across (T' := fun y => Ring.inverse (D.transfer y)) ?_ ?_
    (K := D.across ⁻¹' Oᶜ) (r := fun p => back (R (p.1, D.across p.2))) ?_ ?_ ?_ ?_
    (hΦc.mono (prod_mono subset_rfl (compl_subset_compl.2 fun z hz => by
      simp only [E', Finset.coe_insert, mem_insert_iff]
      exact Or.inr hz))) (fun σ hσ z hz => ?_) (fun z hz => ?_) fun σ hσ y hy hyc hyE => ?_
  · intro y hy
    obtain ⟨u, hu⟩ := D.isUnit_transfer hy
    exact ((hu ▸ NormedRing.inverse_continuousAt u :
      ContinuousAt Ring.inverse (D.transfer y))).comp_continuousWithinAt
        (D.continuousOn_transfer y hy)
  · exact fun y hy w => ⟨DFunLike.congr_fun (Ring.mul_inverse_cancel _ (D.isUnit_transfer hy)) w,
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (D.isUnit_transfer hy)) w⟩
  · refine hbackc.comp (hRc.comp (continuous_fst.continuousOn.prodMk (D.continuousOn_across.comp
      continuous_snd.continuousOn fun p hp h => hp.2 (Or.inl h))) fun p hp =>
        ⟨hp.1, hacr fun h => hp.2 (Or.inl h)⟩) fun p hp =>
          hRmap (x := (p.1, D.across p.2)) ⟨hp.1, hacr fun h => hp.2 (Or.inl h)⟩
  · rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    have hyc : y ∉ D.core := fun h => hy (Or.inl h)
    refine houtE (hRmap ⟨hτ, hacr hyc⟩) fun h => ?_
    rcases hRin τ hτ _ (hacr hyc) with e | e
    · rw [e] at h
      exact hEE' y hyc (fun h' => hy (Or.inr h')) (Finset.mem_insert_of_mem h)
    · exact hρE _ h e
  · intro y hy _
    show back (R (0, D.across y)) = y
    rw [hR0 _ (hacr hy)]
    exact base_point_across hy
  · intro y hy _
    show D.across (back (R (1, D.across y))) ∈ Oᶜ
    rw [(hback (hRmap (x := ((1 : ℝ), D.across y)) ⟨right_mem_Icc.2 zero_le_one, hacr hy⟩)).2]
    exact hR1 _ (hacr hy)
  · simp only [E', Finset.mem_insert, not_or] at hz
    exact hΦ0 σ hσ z hz.2 fun e => hz.1 (Prod.ext_iff.1 e).2
  · simp only [E', Finset.mem_insert, not_or] at hz
    exact hΦe z hz.2
  · rw [hΦK σ hσ _ ⟨hy, fun h => hEE' y hyc hyE (Finset.mem_insert_of_mem h)⟩]
    show D.transfer (back _) (F₀.backForth F₁ _ (back _)) = _
    simp only [back, base_point_across hyc]

end FloerTheory.NegativeDefinite.SpinC.TraceModel

end

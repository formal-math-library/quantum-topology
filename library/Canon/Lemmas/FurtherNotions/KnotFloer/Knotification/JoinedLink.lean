/-
Two components of a link joined through the neck of a three-manifold.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.NeckCoordinates

/-!
# Joined links

A three-manifold is completed by a neck between two balls, in which two components of a link are the
first axis.  In the completed manifold the two components are joined to one: along the first
component, through the neck, along the second one, and back through the neck.

## Main results

* `FurtherNotions.KnotFloer.exists_joinedLink`: the link with two components joined.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {c : Bool → Fin n} {i : N → M}
  {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} {b : Bool → EuclideanSpace ℝ (Fin 3) → M}

/-- The two points of the unit sphere on the first axis. -/
private def axisPoint (j : Bool) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 0 (bif j then 1 else -1), by cases j <;> simp⟩

/-- In the two balls two components of the link are the first axis. -/
def IsOnAxes (b : Bool → EuclideanSpace ℝ (Fin 3) → M) (L : Knot.Link (𝓡 3) M n)
    (c : Bool → Fin n) : Prop :=
  ∀ j, ∀ s ∈ Ioo (-1 : ℝ) 1,
    b j (EuclideanSpace.single 0 s) = L (c j) ((bif j then 1 else -1) * s)

/-- The points of the first axis in the neck are points of the link. -/
private theorem apply_axis (h : IsNeck i G b) (hb : IsOnAxes b L c) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hs0 : s ≠ 0) (j : Bool) :
    i (G (s, axisPoint j)) = L (c (decide (0 < s))) ((bif j then 1 else -1) * s) := by
  have key : ∀ (k : Bool), ∀ r ∈ Ioo (-1 : ℝ) 1,
      b k (r • (axisPoint j : EuclideanSpace ℝ (Fin 3))) =
        L (c k) ((bif k then 1 else -1) * (r * bif j then 1 else -1)) := by
    intro k r hr
    rw [← hb k _ (by cases j <;> simp <;> constructor <;> linarith [hr.1, hr.2])]
    congr 1
    ext m
    simp [axisPoint]
  rcases lt_or_gt_of_ne hs0 with h' | h'
  · rw [← neg_neg s, (h.apply_neck (-s) ⟨by linarith, by linarith [hs.1]⟩ _).2,
      key _ _ ⟨by linarith, by linarith [hs.1]⟩, neg_neg, decide_eq_false h'.not_gt]
    congr 1
    cases j <;> simp
  · rw [(h.apply_neck s ⟨h', hs.2⟩ _).1, key _ _ hs, decide_eq_true h']
    congr 1
    simp [mul_comm]

/-- The lift of a regular curve that avoids the centres of the balls of a neck is regular. -/
private theorem regular_lift [T2Space M]
    (h : IsNeck i G b) {k : M → N} (hk : ∀ x ∉ range fun j => b j 0,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ k x ∧ k x ∉ G '' ({0} ×ˢ univ) ∧ i (k x) = x) {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ t) (hγ' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t ≠ 0)
    (ht : γ t ∉ range fun j => b j 0) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (k ∘ γ) t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (k ∘ γ) t ≠ 0 := by
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (k ∘ γ) t := (hk _ ht).1.comp t hγ
  refine ⟨hc, fun h0 => hγ' ?_⟩
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3) i (k (γ t)) :=
    (h.isLocalDiffeomorphOn ⟨_, (hk _ ht).2.1⟩).mdifferentiableAt (by simp)
  have he : i ∘ (k ∘ γ) =ᶠ[𝓝 t] γ := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds
      ((finite_range fun j => b j 0).isClosed.isOpen_compl.mem_nhds ht)] with t' ht'
    exact (hk _ ht').2.2
  rw [← he.mfderiv_eq, mfderiv_comp t hi (hc.mdifferentiableAt (by simp)), h0]
  exact ContinuousLinearMap.comp_zero _

open Classical in
/-- The two components joined: first along the one component, without the centre of its ball, then
through the neck, along the other one, and back through the neck. -/
private def joinedCurve (L : Knot.Link (𝓡 3) M n) (c : Bool → Fin n)
    (G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N) (k : M → N) (t : ℝ) : N :=
  if Real.sin t = 0 then G (0, axisPoint (decide (0 < Real.cos t)))
  else k (L (c (decide (0 < Real.sin t))) (2 * t))

/-- The cosine of a multiple of `π` is its sign. -/
private theorem cond_cos {t : ℝ} (ht : Real.sin t = 0) :
    (bif decide (0 < Real.cos t) then 1 else -1 : ℝ) = Real.cos t := by
  rcases Real.sin_eq_zero_iff_cos_eq.1 ht with h | h <;> rw [h] <;> norm_num

/-- The joined curve runs straight through the neck. -/
private theorem joinedCurve_eventuallyEq (h : IsNeck i G b) (hb : IsOnAxes b L c) {k : M → N}
    (hk : ∀ y ∉ G '' ({0} ×ˢ univ), k (i y) = y) {t₀ : ℝ} (ht₀ : Real.sin t₀ = 0) :
    joinedCurve L c G k =ᶠ[𝓝 t₀] fun t => G (2 * Real.cos t₀ * (t - t₀),
      axisPoint (decide (0 < Real.cos t₀))) := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 ht₀
  have hε : Real.cos t₀ = 1 ∨ Real.cos t₀ = -1 := Real.sin_eq_zero_iff_cos_eq.1 ht₀
  filter_upwards [Ioo_mem_nhds (show t₀ - 1 / 2 < t₀ by linarith)
    (show t₀ < t₀ + 1 / 2 by linarith)] with t ht
  obtain ⟨x, rfl⟩ : ∃ x, t = t₀ + x := ⟨t - t₀, by ring⟩
  have hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsin : Real.sin (t₀ + x) = Real.cos t₀ * Real.sin x := by rw [Real.sin_add, ht₀]; ring
  rw [add_sub_cancel_left]
  by_cases hx0 : x = 0
  · rw [joinedCurve, hx0, add_zero, if_pos ht₀, mul_zero]
  have hs₁ : 2 * Real.cos t₀ * x ∈ Ioo (-1 : ℝ) 1 := by
    rcases hε with h | h <;> rw [h] <;> constructor <;> linarith [hx.1, hx.2]
  have hs₂ : 2 * Real.cos t₀ * x ≠ 0 := mul_ne_zero (by rcases hε with h | h <;> simp [h]) hx0
  have hs₃ : Real.sin (t₀ + x) ≠ 0 ∧
      decide (0 < Real.sin (t₀ + x)) = decide (0 < 2 * Real.cos t₀ * x) := by
    have hc : Real.cos t₀ ≠ 0 := by rcases hε with h | h <;> simp [h]
    rw [hsin]
    rcases lt_or_gt_of_ne hx0 with h' | h'
    · have h'' := Real.sin_neg_of_neg_of_neg_pi_lt h' (by linarith [Real.two_le_pi, hx.1])
      refine ⟨mul_ne_zero hc h''.ne, decide_eq_decide.2 ?_⟩
      rcases hε with h₀ | h₀ <;> rw [h₀] <;> constructor <;> intro _ <;> linarith
    · have h'' := Real.sin_pos_of_pos_of_lt_pi h' (by linarith [Real.two_le_pi, hx.2])
      refine ⟨mul_ne_zero hc h''.ne', decide_eq_decide.2 ?_⟩
      rcases hε with h₀ | h₀ <;> rw [h₀] <;> constructor <;> intro _ <;> linarith
  have h2 : 2 * (t₀ + x) = Real.cos t₀ * (2 * Real.cos t₀ * x) + m * (2 * Real.pi) := by
    rw [← hm] at hε ⊢
    rcases hε with h₀ | h₀ <;> rw [h₀] <;> ring
  rw [joinedCurve, if_neg hs₃.1, hs₃.2, ← hk _ (h.notMem_middle hs₁ hs₂ _), apply_axis h hb hs₁ hs₂,
    cond_cos ht₀, h2, (L.periodic _).int_mul m _]

/-- A component of a link run through with double speed is regular. -/
private theorem regular_double (L : Knot.Link (𝓡 3) M n) (a : Fin n) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => L a (2 * t)) t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => L a (2 * t)) t ≠ 0 := by
  have hd : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hd' := hd.differentiableAt.mdifferentiableAt
  refine ⟨(L.contMDiff a).contMDiffAt.comp t (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt,
    fun h0 => L.mfderiv_ne_zero a (2 * t) ?_⟩
  have h1 := mfderiv_comp t ((L.contMDiff a).mdifferentiableAt (x := 2 * t) (by simp)) hd'
  rw [Manifold.mfderiv_eq_smul_id_of_hasDerivAt hd] at h1
  refine (smul_eq_zero.1 (?_ : (2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L a) (2 * t) = 0)).resolve_left
    two_ne_zero
  exact Eq.trans (ContinuousLinearMap.ext fun v => ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L a) (2 * t)).map_smul
    (2 : ℝ) v).symm) (h1.symm.trans h0)

/-- The centre of the ball about a point of a link is that point. -/
theorem IsOnAxes.apply_zero (hb : IsOnAxes b L c) (j : Bool) : b j 0 = L (c j) 0 := by
  have h0 : EuclideanSpace.single (0 : Fin 3) (0 : ℝ) = 0 := by simp
  have h := hb j 0 (by simp)
  rwa [h0, mul_zero] at h

/-- At double speed a component is at the centre of its ball only at multiples of `π`. -/
private theorem IsOnAxes.double_notMem (hb : IsOnAxes b L c) (a : Fin n) {t : ℝ}
    (ht : Real.sin t ≠ 0) : L a (2 * t) ∉ range fun j => b j 0 := by
  rintro ⟨j, hj⟩
  obtain ⟨m, hm⟩ := (L.injective ((hb.apply_zero j).symm.trans hj)).2
  exact ht (Real.sin_eq_zero_iff.2 ⟨-m, by push_cast; linarith⟩)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Off the neck the joined curve is one of the two components, at double speed. -/
private theorem joinedCurve_eventuallyEq' (k : M → N) {t : ℝ} (ht : Real.sin t ≠ 0) :
    joinedCurve L c G k =ᶠ[𝓝 t] k ∘ fun u => L (c (decide (0 < Real.sin t))) (2 * u) := by
  have hs := Real.continuous_sin.continuousAt (x := t)
  rcases lt_or_gt_of_ne ht with h | h
  · filter_upwards [hs.eventually_lt_const h] with u hu
    rw [joinedCurve, if_neg hu.ne, decide_eq_false hu.not_gt, decide_eq_false h.not_gt, comp_apply]
  · filter_upwards [hs.eventually_const_lt h] with u hu
    rw [joinedCurve, if_neg hu.ne', decide_eq_true hu, decide_eq_true h, comp_apply]

/-- The joined curve is regular. -/
private theorem regular_joinedCurve [T2Space M] [IsManifold (𝓡 3) ∞ N]
    (h : IsNeck i G b) (hb : IsOnAxes b L c) {k : M → N} (hk : ∀ x ∉ range fun j => b j 0,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ k x ∧ k x ∉ G '' ({0} ×ˢ univ) ∧ i (k x) = x)
    (hk' : ∀ y ∉ G '' ({0} ×ˢ univ), k (i y) = y) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (joinedCurve L c G k) t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (joinedCurve L c G k) t ≠ 0 := by
  by_cases ht : Real.sin t = 0
  · have he := joinedCurve_eventuallyEq h hb hk' ht
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (joinedCurve L c G k) t := by
      refine ContMDiffAt.congr_of_eventuallyEq ?_ he
      refine ContMDiffAt.comp t (g := G) (h.contMDiffAt ?_ _)
        (ContMDiffAt.prodMk ?_ contMDiffAt_const)
      · simp
      · exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt
    refine ⟨hs, fun h0 => ?_⟩
    let v := axisPoint (decide (0 < Real.cos t))
    obtain ⟨p, hp, hp'⟩ := h.exists_coordinates (s := 0) (by simp) v
    have hKt : joinedCurve L c G k t = G (0, v) := by simpa using he.self_of_nhds
    have hd : HasDerivAt (fun u : ℝ => 2 * Real.cos t * (u - t)) (2 * Real.cos t) t := by
      simpa using ((hasDerivAt_id t).sub_const t).const_mul (2 * Real.cos t)
    have hpK : (Prod.fst ∘ p) ∘ joinedCurve L c G k =ᶠ[𝓝 t] fun u => 2 * Real.cos t * (u - t) := by
      have hc : ContinuousAt (fun u => (2 * Real.cos t * (u - t), v)) t :=
        hd.continuousAt.prodMk continuousAt_const
      rw [ContinuousAt, sub_self, mul_zero] at hc
      filter_upwards [he, hc.eventually hp'] with u hu hu'
      exact congrArg Prod.fst ((congrArg p hu).trans hu')
    have hpd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (Prod.fst ∘ p) (joinedCurve L c G k t) := by
      rw [hKt]
      exact (contMDiffAt_fst.comp _ hp).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp t hpd (hs.mdifferentiableAt (by simp))
    rw [h0, hpK.mfderiv_eq, Manifold.mfderiv_eq_smul_id_of_hasDerivAt hd] at h1
    have h2 : 2 * Real.cos t * 1 = 0 := (congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h1).trans
      (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Prod.fst ∘ p) (joinedCurve L c G k t)))
    rcases Real.sin_eq_zero_iff_cos_eq.1 ht with h' | h' <;> rw [h'] at h2 <;> norm_num at h2
  · have he := joinedCurve_eventuallyEq' (L := L) (c := c) (G := G) k ht
    have hr := regular_double L (c (decide (0 < Real.sin t))) t
    have hl := regular_lift h hk hr.1 hr.2 (hb.double_notMem _ ht)
    exact ⟨hl.1.congr_of_eventuallyEq he, fun h0 => hl.2 (he.mfderiv_eq.symm.trans h0)⟩

/-- The joined curve is injective up to its period. -/
private theorem exists_int_of_joinedCurve_eq (h : IsNeck i G b) (hb : IsOnAxes b L c)
    (hc : Injective c) {k : M → N} (hk : ∀ x ∉ range fun j => b j 0,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ k x ∧ k x ∉ G '' ({0} ×ˢ univ) ∧ i (k x) = x) {s t : ℝ}
    (e : joinedCurve L c G k s = joinedCurve L c G k t) : ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  have hne : ∀ {s t : ℝ}, Real.sin s = 0 → Real.sin t ≠ 0 →
      joinedCurve L c G k s ≠ joinedCurve L c G k t := fun {s t} hs ht e => by
    rw [joinedCurve, if_pos hs, joinedCurve, if_neg ht] at e
    exact (hk _ (hb.double_notMem _ ht)).2.1 ⟨(0, _), ⟨mem_singleton 0, mem_univ _⟩, e⟩
  by_cases hs : Real.sin s = 0
  · by_cases ht : Real.sin t = 0
    · rw [joinedCurve, if_pos hs, joinedCurve, if_pos ht] at e
      have h₁ := congrArg Prod.snd (h.injOn_neck (by simp) (by simp) e)
      have h₂ : Real.cos s = Real.cos t := by
        rw [← cond_cos hs, ← cond_cos ht]
        simpa [axisPoint] using congrArg
          (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (v : EuclideanSpace ℝ (Fin 3)) 0) h₁
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj h₂ (hs.trans ht.symm))
      exact ⟨m, by linarith⟩
    · exact (hne hs ht e).elim
  · by_cases ht : Real.sin t = 0
    · exact (hne ht hs e.symm).elim
    · have e' := e
      rw [joinedCurve, if_neg hs, joinedCurve, if_neg ht] at e'
      have h₁ := (congrArg i e')
      rw [(hk _ (hb.double_notMem _ hs)).2.2, (hk _ (hb.double_notMem _ ht)).2.2] at h₁
      obtain ⟨h₂, m, hm⟩ := L.injective h₁
      have h₃ := decide_eq_decide.1 (hc h₂)
      obtain ⟨m', rfl | rfl⟩ := m.even_or_odd'
      · exact ⟨m', by push_cast at hm; linarith⟩
      · exfalso
        have h₄ : s = t + Real.pi + m' * (2 * Real.pi) := by push_cast at hm; linarith
        rw [h₄, Real.sin_add_int_mul_two_pi, Real.sin_add_pi] at h₃
        rcases lt_or_gt_of_ne ht with h' | h'
        · linarith [h₃.1 (by linarith)]
        · linarith [h₃.2 h']

/-- The first component of a link, and the second one. -/
def firstTwo {l : ℕ} (j : Bool) : Fin (l + 2) := bif j then 0 else 1

/-- The first two components of a link are distinct. -/
theorem injective_firstTwo {l : ℕ} : Injective (firstTwo (l := l)) := by
  intro j j' h
  cases j <;> cases j' <;> simp [firstTwo] at h ⊢

/-- The first two components of a link are none of the others. -/
theorem firstTwo_ne {l : ℕ} (j : Bool) (a : Fin l) : firstTwo j ≠ a.succ.succ := by
  cases j
  · exact fun h => absurd (congrArg Fin.val h) (by simp [firstTwo])
  · exact fun h => absurd (congrArg Fin.val h) (by simp [firstTwo])

/-- The first two components of a link are joined through a neck between balls about two of their
points. -/
theorem exists_joinedLink [T2Space N] [IsManifold (𝓡 3) ∞ N] {l : ℕ}
    {L : Knot.Link (𝓡 3) M (l + 2)} (h : IsNeck i G b) (hb : IsOnAxes b L firstTwo) :
    ∃ L' : Knot.Link (𝓡 3) N (l + 1),
      L'.carrier = closure (i ⁻¹' L.carrier \ G '' ({0} ×ˢ univ)) ∧
        ∀ e s, L' e s ∉ G '' ({0} ×ˢ univ) → ∃ (a : Fin (l + 2)) (φ : ℝ → ℝ),
          0 < deriv φ s ∧ ∀ᶠ t in 𝓝 s, i (L' e t) = L a (φ t) := by
  have := L.t2Space
  obtain ⟨k, hk, hk'⟩ := h.exists_smoothInverse
  have hk₂ := fun y hy => (hk' y hy).2
  let K := joinedCurve L firstTwo G k
  have hcen : ∀ (a : Fin l) (t : ℝ), L a.succ.succ t ∉ range fun j => b j 0 := by
    rintro a t ⟨j, hj⟩
    exact firstTwo_ne j a (L.injective ((hb.apply_zero j).symm.trans hj)).1
  have hper : Periodic K (2 * Real.pi) := fun t => by
    simp only [K, joinedCurve, Real.sin_add_two_pi, Real.cos_add_two_pi]
    rw [mul_add, two_mul (2 * Real.pi), ← add_assoc, L.periodic, L.periodic]
  -- the joined components are disjoint from the others
  have hK : ∀ (a : Fin l) (s t : ℝ), K s ≠ k (L a.succ.succ t) := fun a s t e => by
    by_cases hs : Real.sin s = 0
    · rw [show K s = _ from if_pos hs] at e
      exact (hk _ (hcen a t)).2.1 ⟨_, ⟨mem_singleton 0, mem_univ _⟩, e⟩
    · rw [show K s = _ from if_neg hs] at e
      have e' := congrArg i e
      rw [(hk _ (hb.double_notMem _ hs)).2.2, (hk _ (hcen a t)).2.2] at e'
      exact firstTwo_ne _ a (L.injective e').1
  let L' : Knot.Link (𝓡 3) N (l + 1) :=
    { toFun := Fin.cons K fun a => k ∘ L a.succ.succ
      contMDiff' := Fin.cases (fun t => (regular_joinedCurve h hb hk hk₂ t).1) fun a t =>
        (regular_lift h hk (L.contMDiff _ t) (L.mfderiv_ne_zero _ t) (hcen a t)).1
      periodic' := Fin.cases hper fun a t => congrArg k (L.periodic _ t)
      mfderiv_ne_zero' := Fin.cases (fun t => (regular_joinedCurve h hb hk hk₂ t).2) fun a t =>
        (regular_lift h hk (L.contMDiff _ t) (L.mfderiv_ne_zero _ t) (hcen a t)).2
      injective' := by
        refine Fin.cases (Fin.cases (fun s t e => ⟨rfl,
          exists_int_of_joinedCurve_eq h hb injective_firstTwo hk e⟩)
            fun a s t e => (hK a s t e).elim)
          fun a => Fin.cases (fun s t e => (hK a t s e.symm).elim) fun a' s t e => ?_
        have e' : i (k (L a.succ.succ s)) = i (k (L a'.succ.succ t)) := congrArg i e
        rw [(hk _ (hcen a s)).2.2, (hk _ (hcen a' t)).2.2] at e'
        exact ⟨Fin.succ_injective _ (L.injective e').1, (L.injective e').2⟩ }
  have hmem : ∀ {t : ℝ}, K t ∉ G '' ({0} ×ˢ univ) → Real.sin t ≠ 0 := fun ht h0 => ht (by
    rw [show K _ = _ from if_pos h0]
    exact ⟨_, ⟨mem_singleton 0, mem_univ _⟩, rfl⟩)
  have hKi : ∀ {t : ℝ}, Real.sin t ≠ 0 → K t ∉ G '' ({0} ×ˢ univ) ∧
      i (K t) = L (firstTwo (decide (0 < Real.sin t))) (2 * t) := fun {t} ht => by
    rw [show K t = _ from if_neg ht]
    exact (hk _ (hb.double_notMem _ ht)).2
  have hdir : ∀ e s, L' e s ∉ G '' ({0} ×ˢ univ) → ∃ (a : Fin (l + 2)) (φ : ℝ → ℝ),
      0 < deriv φ s ∧ ∀ᶠ t in 𝓝 s, i (L' e t) = L a (φ t) := by
    refine Fin.cases (fun s hs => ?_) fun a s _ => ⟨a.succ.succ, id, by simp,
      Eventually.of_forall fun t => (hk _ (hcen a t)).2.2⟩
    refine ⟨firstTwo (decide (0 < Real.sin s)), fun t => 2 * t, ?_, ?_⟩
    · rw [deriv_const_mul_field, deriv_id'']
      norm_num
    · filter_upwards [joinedCurve_eventuallyEq' k (hmem hs),
        Real.continuous_sin.continuousAt.eventually_ne (hmem hs)] with t ht ht'
      exact (congrArg i ht).trans (hk _ (hb.double_notMem _ ht')).2.2
  have hset : L'.carrier \ G '' ({0} ×ˢ univ) = i ⁻¹' L.carrier \ G '' ({0} ×ˢ univ) := by
    ext x
    refine and_congr_left fun hB => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨e, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨a, φ, -, hφ⟩ := hdir e t hB
      exact mem_iUnion.2 ⟨a, φ t, hφ.self_of_nhds.symm⟩
    · obtain ⟨a, s, hs⟩ := mem_iUnion.1 hx
      have hxk : k (L a s) = x := by rw [hs, hk₂ x hB]
      have hcs : L a s ∉ range fun j => b j 0 := hs ▸ (hk' x hB).1
      have key : ∀ j, a = firstTwo j → x ∈ L'.carrier := by
        rintro j rfl
        have h0 : Real.sin (s / 2) ≠ 0 := fun h0 => by
          obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
          refine hcs ⟨j, (hb.apply_zero j).trans ?_⟩
          rw [← (L.periodic (firstTwo j)).int_mul m 0]
          congr 1
          linarith
        have hK' : ∀ t, Real.sin t ≠ 0 → decide (0 < Real.sin t) = j →
            L (firstTwo j) (2 * t) = L (firstTwo j) s → x ∈ L'.carrier := fun t ht hj hts => by
          refine mem_iUnion.2 ⟨0, t, Eq.trans (if_neg ht) ?_⟩
          rw [hj, hts, hxk]
        by_cases hj : decide (0 < Real.sin (s / 2)) = j
        · exact hK' (s / 2) h0 hj (by rw [mul_div_cancel₀ s two_ne_zero])
        · refine hK' (s / 2 + Real.pi) (by rwa [Real.sin_add_pi, neg_ne_zero]) ?_ ?_
          · rw [Real.sin_add_pi]
            rcases lt_or_gt_of_ne h0 with h' | h' <;> cases j <;> simp [h', h'.not_gt] at hj ⊢
          · rw [mul_add, mul_div_cancel₀ s two_ne_zero, L.periodic]
      induction a using Fin.cases with
      | zero => exact key true rfl
      | succ a =>
        induction a using Fin.cases with
        | zero => exact key false rfl
        | succ a => exact mem_iUnion.2 ⟨a.succ, s, hxk⟩
  refine ⟨L', ?_, hdir⟩
  rw [← hset]
  refine subset_antisymm (fun x hx => ?_) (closure_minimal sdiff_subset L'.isClosed_carrier)
  by_cases hB : x ∈ G '' ({0} ×ˢ univ)
  swap
  · exact subset_closure ⟨hx, hB⟩
  obtain ⟨e, t, rfl⟩ := mem_iUnion.1 hx
  revert hx hB
  refine Fin.cases (fun _ hB => ?_) (fun a _ hB => ((hk _ (hcen a t)).2.1 hB).elim) e
  have ht : Real.sin t = 0 := of_not_not fun h => (hKi h).1 hB
  refine mem_closure_of_tendsto (b := 𝓝[≠] t)
    (((L'.contMDiff 0).continuous.tendsto t).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [nhdsWithin_le_nhds (joinedCurve_eventuallyEq h hb hk₂ ht), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioo_mem_nhds (show t - 1 / 2 < t by linarith)
      (show t < t + 1 / 2 by linarith))] with u hu hut hut'
  refine ⟨mem_iUnion.2 ⟨0, u, rfl⟩, ?_⟩
  rw [show L' 0 u = _ from hu]
  have h0 : u - t ≠ 0 := sub_ne_zero.2 hut
  refine h.notMem_middle ?_ ?_ _ <;>
    rcases Real.sin_eq_zero_iff_cos_eq.1 ht with h' | h' <;> rw [h']
  · constructor <;> linarith [hut'.1, hut'.2]
  · constructor <;> linarith [hut'.1, hut'.2]
  · simpa using h0
  · simpa using h0

end FurtherNotions.KnotFloer

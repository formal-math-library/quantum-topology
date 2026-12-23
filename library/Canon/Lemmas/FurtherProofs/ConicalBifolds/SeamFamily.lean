/-
Bifolds along a seam as families of homogeneous quotient maps.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ConicalFibres
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ConicalMap
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FrameChange
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamAxes

/-!
# Families of homogeneous maps along a seam

Near a seam the charts of a bifold in normal coordinates are families of homogeneous maps of space
which are conformal on spheres.  Up to isometries which change smoothly these are the standard
quotient maps by the even sign changes of three axes.

## Main definition

* `FoamBifolds.axisFrame`: space-time as the space of four coordinates.

## Main results

* `FoamBifolds.exists_family`: charts near a seam.
* `FoamBifolds.exists_eq_fold`: the maps are standard.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

/-- Space-time as the space of four coordinates of which the one with number `a` is time. -/
def axisFrame (a : Fin 4) : SpaceTime ≃L[ℝ] Coord 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (a.insertNth p.1 p.2)
      invFun := fun v => (v a, WithLp.toLp 2 fun j => v (a.succAbove j))
      map_add' := fun p q => PiLp.ext fun k => by
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove a k <;> simp
      map_smul' := fun r p => PiLp.ext fun k => by
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove a k <;> simp
      left_inv := fun p => by simp
      right_inv := fun v => PiLp.ext fun k => by
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove a k <;> simp }

@[simp]
theorem axisFrame_apply_self (a : Fin 4) (p : SpaceTime) : axisFrame a p a = p.1 := by
  simp [axisFrame]

@[simp]
theorem axisFrame_apply_succAbove (a : Fin 4) (p : SpaceTime) (j : Fin 3) :
    axisFrame a p (a.succAbove j) = p.2 j := by
  simp [axisFrame]

theorem axisFrame_symm_apply (a : Fin 4) (v : Coord 4) :
    (axisFrame a).symm v = (v a, WithLp.toLp 2 fun j => v (a.succAbove j)) := rfl

/-- Points of four coordinates are equal if time and space are. -/
theorem ext_axisFrame {a : Fin 4} {v w : Coord 4} (h : v a = w a)
    (h' : ∀ j : Fin 3, v (a.succAbove j) = w (a.succAbove j)) : v = w := PiLp.ext fun k => by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove a k
  exacts [h, h' j]

theorem inner_axisFrame (a : Fin 4) (p q : SpaceTime) :
    ⟪axisFrame a p, axisFrame a q⟫ = p.1 * q.1 + ⟪p.2, q.2⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succAbove _ a, mul_comm]

theorem norm_axisFrame (a : Fin 4) (v : Space) : ‖axisFrame a (0, v)‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_axisFrame, ← real_inner_self_eq_norm_sq]
  simp

variable {S Z : Set SpaceTime} {z : SpaceTime}

/-- Near a seam the charts of a bifold in normal coordinates are families of homogeneous maps which
are conformal on spheres. -/
theorem exists_family {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S} (hz : IsSeamAt S Z z)
    (hA : A.IsConicalAt z) :
    ∃ (i : A.Index) (a : Fin 4) (φ : SpaceTime → Coord 4) (ψ : SpaceTime → SpaceTime)
      (Q : ℝ → Space → Space), φ 0 ∈ A.domain i ∧ (∀ k, k ∈ A.axes i ∧ φ 0 k = 0 ↔ k ≠ a) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Coord 4) ∞ φ 0 ∧
      A.chart i (φ 0) = z ∧ IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0 ∧
      (∀ᶠ q in 𝓝 0, A.chart i (φ q) = ψ (q.1, Q q.1 q.2)) ∧
      (∀ s (r : ℝ) v, 0 ≤ r → Q s (r • v) = r ^ 2 • Q s v) ∧ (∀ s v, ‖Q s v‖ = ‖v‖ ^ 2) ∧
      ∀ s v, v ≠ 0 → DifferentiableAt ℝ (Q s) v ∧
        ∃ c : ℝ, ∀ w, ⟪v, w⟫ = 0 → ‖fderiv ℝ (Q s) v w‖ = c * ‖w‖ := by
  obtain ⟨i, φ, ψ, q, h0, hz', hφ, hψ, hq, hc⟩ := hA
  set J := {k ∈ A.axes i | φ 0 k = 0} with hJ
  have h3 : J.card = 3 := card_eq_three hz h0 hz'
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show Jᶜ.card = 1 by rw [Finset.card_compl, h3]; rfl)
  have haJ (k : Fin 4) : k ∈ J ↔ k ≠ a := by
    rw [ne_eq, ← Finset.mem_singleton, ← ha, Finset.mem_compl, not_not]
  obtain ⟨hq1, hq2, hq3, -, hq5⟩ := hq
  have hs (r s : ℝ) (v : Space) : stretch J r (axisFrame a (s, v)) = axisFrame a (s, r • v) :=
    ext_axisFrame (a := a) (by simp [stretch, haJ]) fun j => by simp [stretch, haJ]
  let Q (s : ℝ) (v : Space) : Space := ((axisFrame a).symm (q (axisFrame a (s, v)))).2
  have hQ (s : ℝ) (v : Space) : q (axisFrame a (s, v)) = axisFrame a (s, Q s v) := by
    refine ext_axisFrame (a := a) ?_ fun j => by simp [Q, axisFrame_symm_apply]
    have h4 := congrArg (fun v : Coord 4 => v a) (hq1 (axisFrame a (s, v)))
    simpa [stretch, haJ] using h4
  have he := (axisFrame a).toDiffeomorph.isLocalDiffeomorph 0
  refine ⟨i, a, φ ∘ axisFrame a, ψ ∘ axisFrame a, Q, by simpa using h0, fun k => ?_, ?_, ?_, ?_,
    ?_, fun s r v hr => ?_, fun s v => ?_, fun s v hv => ?_⟩
  · simpa [hJ] using haJ k
  · exact he.comp (g := φ) _ _ (by simpa using hφ)
  · simpa using hz'
  · exact he.comp (g := ψ) _ _ (by simpa using hψ)
  · have h4 := (axisFrame a).continuous.tendsto 0
    rw [map_zero] at h4
    filter_upwards [h4.eventually hc] with p hp
    exact hp.trans (congrArg ψ (hQ _ _))
  · have h4 := hq2 r hr (axisFrame a (s, v))
    rw [hs, hQ, hQ, hs] at h4
    exact congrArg Prod.snd ((axisFrame a).injective h4)
  · have h4 := hq3 (axisFrame a (s, v))
    rw [hs, hQ, ← map_sub, ← map_sub] at h4
    simpa [norm_axisFrame] using h4
  · obtain ⟨h4, c, h5⟩ := hq5 h3 (axisFrame a (s, v)) (by
      rw [hs]
      intro h
      simpa [hv.symm] using congrArg Prod.snd ((axisFrame a).injective h))
    have h6 := h4.hasFDerivAt.comp v ((axisFrame a).hasFDerivAt.comp v
      ((hasFDerivAt_const s v).prodMk (hasFDerivAt_id v)))
    have h7 : DifferentiableAt ℝ (Q s) v := ((ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp v
      ((axisFrame a).symm.hasFDerivAt.comp v h6)).differentiableAt
    refine ⟨h7, c, fun w hw => ?_⟩
    have h8 := ((axisFrame a).hasFDerivAt.comp v ((hasFDerivAt_const s v).prodMk
      h7.hasFDerivAt)).unique (h6.congr_of_eventuallyEq (.of_forall fun y => (hQ s y).symm))
    have h9 : axisFrame a (0, fderiv ℝ (Q s) v w) =
      fderiv ℝ q (axisFrame a (s, v)) (axisFrame a (0, w)) := DFunLike.congr_fun h8 w
    rw [← norm_axisFrame a, h9, h5 _ (by simp [hs]) (by simp [inner_axisFrame, hw]), norm_axisFrame]

/-- Local diffeomorphisms at a point are local diffeomorphisms near it. -/
theorem isLocalDiffeomorphAt_eventually {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {x : V}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ f x) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ f y := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  exact eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩

/-- Sign changes of four coordinates which keep time are sign changes of space. -/
theorem exists_signAct_iff {a : Fin 4} {T : Finset (Fin 4)} {y y' : Coord 4}
    (hT : ∀ k, k ≠ a → k ∈ T) (h : ∀ σ ∈ signGroup T, y' = signAct σ y → σ a = 1) :
    (∃ σ ∈ signGroup T, y' = signAct σ y) ↔ ∃ g ∈ signGroup (Finset.univ : Finset (Fin 3)),
      (axisFrame a).symm y' = turn g ((axisFrame a).symm y) := by
  constructor
  · rintro ⟨σ, hσ, e⟩
    have h1 := h σ hσ e
    refine ⟨fun j => σ (a.succAbove j), ⟨fun k hk => absurd (Finset.mem_univ k) hk, ?_⟩, ?_⟩
    · rw [← hσ.2, Fin.prod_univ_succAbove _ a, h1, one_mul]
    · refine Prod.ext ?_ (coord_ext fun j => ?_)
      · simp [e, axisFrame_symm_apply, turn, signAct, h1]
      · simp [e, axisFrame_symm_apply, turn, signAct]
  · rintro ⟨g, hg, e⟩
    refine ⟨a.insertNth 1 g, ⟨fun k hk => ?_, ?_⟩, ext_axisFrame (a := a) ?_ fun j => ?_⟩
    · rw [not_not.1 (mt (hT k) hk), Fin.insertNth_apply_same]
    · rw [Fin.prod_univ_succAbove _ a]
      simpa using hg.2
    · simpa [axisFrame_symm_apply, turn, signAct] using congrArg Prod.fst e
    · simpa [axisFrame_symm_apply, turn, signAct] using congrArg (fun p => p.2 j) e

variable {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S} {i : A.Index} {a : Fin 4}
  {φ : SpaceTime → Coord 4} {ψ : SpaceTime → SpaceTime} {Q : ℝ → Space → Space}

/-- The fibres of a chart near a seam. -/
theorem eventually_eq_iff (h0 : φ 0 ∈ A.domain i) (ha : ∀ k, k ∈ A.axes i ∧ φ 0 k = 0 ↔ k ≠ a)
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Coord 4) ∞ φ 0)
    {G k : SpaceTime → SpaceTime} (hG : ∀ᶠ q in 𝓝 0, G q = k (A.chart i (φ q)) ∧
      A.chart i (φ q) = ψ (G q)) :
    ∀ᶠ p : SpaceTime × SpaceTime in 𝓝 0, G p.1 = G p.2 ↔
      ∃ g ∈ signGroup (Finset.univ : Finset (Fin 3)),
        (axisFrame a).symm (φ p.2) = turn g ((axisFrame a).symm (φ p.1)) := by
  have hf : Tendsto (Prod.fst : SpaceTime × SpaceTime → SpaceTime) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto 0
  have hs : Tendsto (Prod.snd : SpaceTime × SpaceTime → SpaceTime) (𝓝 0) (𝓝 0) :=
    continuous_snd.tendsto 0
  have hφc := hφ.contMDiffAt.continuousAt
  have h1 := hφc.eventually ((A.isOpen_domain i).mem_nhds h0)
  have h2 : ∀ᶠ p : SpaceTime × SpaceTime in 𝓝 0, ∀ σ : Fin 4 → ℤˣ,
      φ p.2 = signAct σ (φ p.1) → signAct σ (φ 0) = φ 0 := by
    refine eventually_all.2 fun σ => ?_
    by_cases h : signAct σ (φ 0) = φ 0
    · exact .of_forall fun _ _ => h
    · have h3 : Tendsto (fun p : SpaceTime × SpaceTime => signAct σ (φ p.1) - φ p.2) (𝓝 0)
          (𝓝 (signAct σ (φ 0) - φ 0)) :=
        ((((GaugeAnalysis.continuous_signAct σ).tendsto _).comp (hφc.tendsto.comp hf)).sub
          (hφc.tendsto.comp hs))
      filter_upwards [h3.eventually_ne (sub_ne_zero.2 h)] with p hp e
      exact (hp (sub_eq_zero.2 e.symm)).elim
  filter_upwards [hf.eventually h1, hs.eventually h1, h2, hf.eventually hG, hs.eventually hG] with
    p h3 h4 h5 h6 h7
  rw [← exists_signAct_iff (fun k hk => ((ha k).2 hk).1) fun σ hσ e => ?_, ← A.chart_eq_iff i _ h3 _
    h4]
  · exact ⟨fun h => by rw [h6.2, h7.2, h], fun h => by rw [h6.1, h7.1, h]⟩
  · by_cases h8 : a ∈ A.axes i
    · have h9 : φ 0 a ≠ 0 := fun h => (ha a).1 ⟨h8, h⟩ rfl
      have h10 := congrArg (fun v : Coord 4 => v a) (h5 σ e)
      simp only [signAct] at h10
      have h11 := mul_right_cancel₀ h9 (h10.trans (one_mul _).symm)
      exact (Int.units_eq_one_or (σ a)).resolve_right fun h => by norm_num [h] at h11
    · exact hσ.1 a h8

/-- Near a point over a seam the axis of time is not one of those which vanish. -/
theorem eventually_ne_axis (ha : ∀ k, k ∈ A.axes i ∧ φ 0 k = 0 ↔ k ≠ a) (hφ : ContinuousAt φ 0) :
    ∀ᶠ q in 𝓝 0, ∀ l ∈ A.axes i, φ q l = 0 → l ≠ a := by
  refine eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hl => ?_
  by_cases hla : l = a
  · subst hla
    have h3 : φ 0 l ≠ 0 := fun h => (ha l).1 ⟨hl, h⟩ rfl
    have h4 : Tendsto (fun q => φ q l) (𝓝 0) (𝓝 (φ 0 l)) :=
      ((PiLp.continuous_apply 2 _ l).tendsto _).comp hφ
    filter_upwards [h4.eventually_ne h3] with q hq e using (hq e).elim
  · exact .of_forall fun _ _ => hla

/-- Near the free points of a seam chart the homogeneous maps are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_of_isFree (h0 : φ 0 ∈ A.domain i)
    (ha : ∀ k, k ∈ A.axes i ∧ φ 0 k = 0 ↔ k ≠ a)
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Coord 4) ∞ φ 0) {k : SpaceTime → SpaceTime}
    (hk : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ k (A.chart i (φ 0)))
    (hG : ∀ᶠ q : SpaceTime in 𝓝 0, (q.1, Q q.1 q.2) = k (A.chart i (φ q)))
    (hQs : ∀ s (r : ℝ) v, 0 ≤ r → Q s (r • v) = r ^ 2 • Q s v) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ v : Space, (∀ᶠ r : ℝ in atTop, IsFree (Finset.univ : Finset (Fin 3))
      ((axisFrame a).symm (φ (s, r⁻¹ • v))).2) → IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime)
        𝓘(ℝ, SpaceTime) ∞ (fun q : SpaceTime => (q.1, Q q.1 q.2)) (s, v) := by
  have hφc := hφ.contMDiffAt.continuousAt
  have h1 : ∀ᶠ q in 𝓝 0, φ q ∈ A.domain i ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Coord 4) ∞ φ q ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ k (A.chart i (φ q)) ∧
      (∀ᶠ q : SpaceTime in 𝓝 q, (q.1, Q q.1 q.2) = k (A.chart i (φ q))) ∧
      ∀ l ∈ A.axes i, φ q l = 0 → l ≠ a := by
    filter_upwards [hφc.eventually ((A.isOpen_domain i).mem_nhds h0),
      isLocalDiffeomorphAt_eventually hφ, ((BifoldAtlas.continuousAt_chart h0).comp hφc).eventually
        (isLocalDiffeomorphAt_eventually hk), hG.eventually_nhds, eventually_ne_axis ha hφc] with
          q h3 h4 h5 h6 h7
    exact ⟨h3, h4, h5, h6, h7⟩
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  filter_upwards [hs.eventually h1.eventually_nhds] with s h2 v hv
  have h3 : Tendsto (fun r : ℝ => (s, r⁻¹ • v)) atTop (𝓝 (s, 0)) := by
    simpa using (tendsto_const_nhds (x := s)).prodMk_nhds
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v)
  obtain ⟨r, h4, ⟨h5, h6, h7, h8, h9⟩, hr⟩ :=
    (hv.and ((h3.eventually h2).and (eventually_gt_atTop 0))).exists
  have h10 : IsFree (A.axes i) (φ (s, r⁻¹ • v)) := by
    by_contra h
    obtain ⟨l, hl, l', hl', hll'⟩ := Finset.one_lt_card.1
      (StatementNotions.ConicalBifold.two_le_card_of_not_isFree h)
    rw [Finset.mem_filter] at hl hl'
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (h9 l hl.1 hl.2)
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (h9 l' hl'.1 hl'.2)
    exact hll' (congrArg _ (isFree_iff.1 h4 j (Finset.mem_univ _) j' (Finset.mem_univ _) hl.2
      hl'.2))
  have h11 := (h6.comp (g := A.chart i) _ _
    (BifoldAtlas.isLocalDiffeomorphAt_chart ⟨h5, h10⟩)).comp (g := k) _ _ h7
  have h12 := Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h11
    (h8.mono fun q hq => hq.symm)
  let T (c : ℝ) (hc : c ≠ 0) : SpaceTime ≃L[ℝ] SpaceTime :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (LinearEquiv.smulOfNeZero ℝ Space c hc).toContinuousLinearEquiv
  have h13 := (((T r⁻¹ (inv_ne_zero hr.ne')).toDiffeomorph.isLocalDiffeomorph (s, v)).comp
    (g := fun q : SpaceTime => (q.1, Q q.1 q.2)) _ _ h12).comp (g := T (r ^ 2) (by positivity)) _ _
      ((T (r ^ 2) (by positivity)).toDiffeomorph.isLocalDiffeomorph _)
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h13 (.of_forall fun q => ?_)
  refine Prod.ext rfl ((hQs q.1 r (r⁻¹ • q.2) hr.le).symm.trans ?_)
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- The slices of a local diffeomorphism which keeps time are local diffeomorphisms. -/
theorem isDiffeoAt_slice {s : ℝ} {v : Space} (h : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime)
    𝓘(ℝ, SpaceTime) ∞ (fun q : SpaceTime => (q.1, Q q.1 q.2)) (s, v)) : IsDiffeoAt (Q s) v := by
  obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt h
  have h1 := (Continuous.prodMk_right s).continuousAt.eventually hk
  refine .of_leftInverse (g := fun y => (k (s, y)).2) ?_ ?_ ?_
  · filter_upwards [h1] with w hw
    exact (hw.1.comp w (contDiffAt_const.prodMk contDiffAt_id)).snd
  · exact ((h1.self_of_nhds.2.1.differentiableAt (by simp)).comp (Q s v)
      ((differentiableAt_const s).prodMk differentiableAt_id)).snd
  · filter_upwards [h1] with w hw using congrArg Prod.snd hw.2.2.1

/-- **Families of homogeneous maps along seams** are the standard quotient maps up to isometries
which change smoothly. -/
theorem exists_eq_fold (h0 : φ 0 ∈ A.domain i) (ha : ∀ k, k ∈ A.axes i ∧ φ 0 k = 0 ↔ k ≠ a)
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Coord 4) ∞ φ 0)
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0)
    (hc : ∀ᶠ q in 𝓝 0, A.chart i (φ q) = ψ (q.1, Q q.1 q.2))
    (hQs : ∀ s (r : ℝ) v, 0 ≤ r → Q s (r • v) = r ^ 2 • Q s v) (hQn : ∀ s v, ‖Q s v‖ = ‖v‖ ^ 2)
    (hQd : ∀ s v, v ≠ 0 → DifferentiableAt ℝ (Q s) v ∧
      ∃ c : ℝ, ∀ w, ⟪v, w⟫ = 0 → ‖fderiv ℝ (Q s) v w‖ = c * ‖w‖) :
    ∃ (B : ℝ → Space →L[ℝ] Space) (m : ℝ → Fin 3 → Space), ∀ᶠ s in 𝓝 0,
      (∀ k, k ≠ a → φ (s, 0) k = 0) ∧ ContDiffAt ℝ ∞ B s ∧ Function.Injective (B s) ∧
      ContDiffAt ℝ ∞ m s ∧ (∀ i, ‖m s i‖ = 1) ∧ (∀ i j, i ≠ j → m s i ≠ m s j) ∧
      ∀ v, Q s (B s v) = fold (m s) v := by
  have hG0 : Tendsto (fun q : SpaceTime => (q.1, Q q.1 q.2)) (𝓝 0) (𝓝 0) := by
    refine (continuous_fst.tendsto (0 : SpaceTime)).prodMk_nhds
      (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    simp only [hQn]
    exact (show Continuous fun q : SpaceTime => ‖q.2‖ ^ 2 by fun_prop).tendsto' _ _ (by simp)
  have hG : ∀ᶠ q : SpaceTime in 𝓝 0, (q.1, Q q.1 q.2) = hψ.localInverse (A.chart i (φ q)) := by
    filter_upwards [hc, hG0.eventually hψ.localInverse_eventuallyEq_left] with q h1 h2
    rw [h1]
    exact h2.symm
  have hQ0 (s : ℝ) : Q s 0 = 0 := by simpa using hQn s 0
  have hQc (s : ℝ) : Continuous (Q s) := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    obtain rfl | hv := eq_or_ne v 0
    · rw [ContinuousAt, hQ0]
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      simp only [hQn]
      exact (show Continuous fun v : Space => ‖v‖ ^ 2 by fun_prop).tendsto' _ _ (by simp)
    · exact (hQd s v hv).1.continuousAt
  have hψ0 : A.chart i (φ 0) = ψ 0 := by
    rw [hc.self_of_nhds]
    exact congrArg ψ (Prod.ext rfl (hQ0 0))
  obtain ⟨B, hB⟩ := exists_isometry_orbits (F := (axisFrame a).symm ∘ φ) (Q := Q)
    (hφ.comp (g := (axisFrame a).symm) _ _ ((axisFrame a).symm.toDiffeomorph.isLocalDiffeomorph _))
    (coord_ext fun j => ((ha (a.succAbove j)).2 (Fin.succAbove_ne a j)).2) hQc hQs hQn (by
      filter_upwards [eventually_eq_iff h0 ha hφ (hG.and hc)] with p hp
      rw [Prod.mk.injEq] at hp
      exact hp)
  have hd := isLocalDiffeomorphAt_of_isFree h0 ha hφ (hψ0 ▸ hψ.localInverse_isLocalDiffeomorphAt)
    hG hQs
  let R (s : ℝ) (v : Space) : Space := Q s (B s v)
  let m (s : ℝ) (i : Fin 3) : Space := R s (EuclideanSpace.single i 1)
  have hR : ∀ᶠ s in 𝓝 0, (∀ i, ‖m s i‖ = 1) ∧ (∀ i j, i ≠ j → m s i ≠ m s j) ∧
      ((∀ v, R s v = fold (m s) v) ∨ ∀ v, R s v = fold (m s) (-v)) := by
    filter_upwards [hB, hd] with s ⟨h1, h2, h3, h4, h5⟩ h6
    let L : Space →ₗᵢ[ℝ] Space := ⟨(B s).toLinearMap, h3⟩
    refine eq_fold_or_eq_fold_neg (R := R s) ((hQc s).comp (B s).continuous)
      (fun r v hr => ?_) (fun v => ?_) h4 (fun v hv => ?_) fun i => rfl
    · simp only [R, map_smul, hQs _ _ _ hr]
    · simp only [R, hQn, h3]
    · have h7 := isDiffeoAt_slice (h6 _ (h5 v hv))
      have h8 : IsDiffeoAt (B s) v :=
        .of_linear (equivOfBijective (B s) (bijective_of_injective L.injective))
      have hv0 : B s v ≠ 0 := fun h => by
        have h9 : v = 0 := L.injective (h.trans L.map_zero.symm)
        simpa [h9] using isFree_iff.1 hv 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
      obtain ⟨-, c, h9⟩ := hQd s (B s v) hv0
      refine ⟨h7.comp h8, c, fun w hw => ?_⟩
      have h10 : fderiv ℝ (R s) v w = fderiv ℝ (Q s) (B s v) (B s w) := by
        rw [show R s = Q s ∘ B s from rfl, fderiv_comp _ h7.differentiableAt h8.differentiableAt,
          (B s).fderiv]
        rfl
      rw [h10, h9 (B s w) ((L.inner_map_map v w).trans hw), h3]
  have hm : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ m s := by
    filter_upwards [hR.eventually_nhds, hB, hd] with s h1 ⟨_, h2, _, _, h3⟩ h4
    refine contDiffAt_of_eq_fold h1 fun v hv => ?_
    obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt (h4 _ (h3 v hv))
    exact (hk.self_of_nhds.1.comp s (contDiffAt_id.prodMk (h2.clm_apply contDiffAt_const))).snd
  -- the sign
  let w : Space := pt 1 1 1
  have hwk (k : Fin 3) : w k = 1 := by fin_cases k <;> simp [w]
  have hw0 : w ≠ 0 := fun h => by simpa [hwk] using congrArg (fun x : Space => x 0) h
  have hw {s : ℝ} (h : (∀ i, ‖m s i‖ = 1) ∧ ∀ i j, i ≠ j → m s i ≠ m s j) :
      fold (m s) w ≠ fold (m s) (-w) := (fold_neg_ne h.1 h.2 fun k => by simp [hwk]).symm
  have hfc (x : Space) (hx : x ≠ 0) : ContinuousAt (fun s => fold (m s) x) 0 :=
    ContinuousAt.comp (f := fun s => (m s, x)) (contDiffAt_fold hR.self_of_nhds.1
      hR.self_of_nhds.2.1 hx).continuousAt (hm.self_of_nhds.continuousAt.prodMk continuousAt_const)
  have hRc : ContinuousAt (fun s => R s w) 0 := by
    obtain ⟨_, h2, _, _, h3⟩ := hB.self_of_nhds
    obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt (hd.self_of_nhds _ (h3 w
      (isFree_of_ne_zero fun k => by simp [hwk])))
    exact (hk.self_of_nhds.1.comp (0 : ℝ) (contDiffAt_id.prodMk
      (h2.clm_apply contDiffAt_const))).snd.continuousAt
  obtain ⟨ε, hε, hRε⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ᶠ s in 𝓝 0, ∀ v, R s v = fold (m s) (ε • v) := by
    obtain ⟨h1, h2, h3 | h3⟩ := hR.self_of_nhds
    · refine ⟨1, one_mul 1, ?_⟩
      filter_upwards [hR, (hRc.sub (hfc (-w) (neg_ne_zero.2 hw0))).eventually_ne (sub_ne_zero.2
        fun h => hw ⟨h1, h2⟩ ((h3 w).symm.trans h))] with s h4 h5 v
      rw [one_smul]
      exact h4.2.2.resolve_right (fun h6 => h5 (sub_eq_zero.2 (h6 w))) v
    · refine ⟨-1, by norm_num, ?_⟩
      filter_upwards [hR, (hRc.sub (hfc w hw0)).eventually_ne (sub_ne_zero.2
        fun h => hw ⟨h1, h2⟩ (h.symm.trans (h3 w)))] with s h4 h5 v
      rw [neg_one_smul]
      exact h4.2.2.resolve_left (fun h6 => h5 (sub_eq_zero.2 (h6 w))) v
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  refine ⟨fun s => ε • B s, m, ?_⟩
  filter_upwards [hB, hR, hm, hRε] with s h1 h2 h3 h4
  refine ⟨fun k hk => ?_, h1.2.1.const_smul ε, ?_, h3, h2.1, h2.2.1, fun v => ?_⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    exact congrArg (fun v : Space => v j) h1.1
  · exact (smul_right_injective _ hε0).comp
      (⟨(B s).toLinearMap, h1.2.2.1⟩ : Space →ₗᵢ[ℝ] Space).injective
  · rw [smul_apply, ← map_smul, show Q s _ = R s (ε • v) from rfl, h4, smul_smul, hε, one_smul]

end FoamBifolds

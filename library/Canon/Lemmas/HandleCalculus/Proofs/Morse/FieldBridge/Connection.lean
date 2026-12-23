/-
Orbits between zeros of index two in families of pseudo-gradients of an ordered function.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.MovingTubes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Ordered
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepLevels

/-!
# Connections in families of pseudo-gradients

For a family of pseudo-gradients of a function ordered by the index, with common boxes at the
zeros of index two, the only orbits which can keep a member from having a node are connections:
orbits from the second axis of one box to the centre of another.  Near a connection the normal
coordinate in the box of its end is a smooth function of the parameter and of the direction which
vanishes exactly at the connections; a connection is transverse when the derivative of this
coordinate is bijective.  Members without connections form an open set, and an interval of them is
one step between generic fields.

## Main definitions

* `HandleCalculus.Cerf.IsOrderedFamily g a b W ψ c`: the families;
* `HandleCalculus.Cerf.IsConnection ψ cl ck e`: the orbit out along `e` ends at the other centre;
* `HandleCalculus.Cerf.IsTransverseConnection ψ cl ck p`: it crosses transversely.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.eventually_isConnection_iff`;
* `HandleCalculus.Cerf.IsOrderedFamily.exists_connection_coord`: the normal coordinate;
* `HandleCalculus.Cerf.IsOrderedFamily.eventually_no_connection`: openness;
* `HandleCalculus.Cerf.IsOrderedFamily.isFieldStep`: an interval without connections is one step.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition Rechart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The orbit out of the centre of the box `cl` in the direction `e` ends at that of `ck`. -/
def IsConnection (ψ : ℝ → M → M) (cl ck : ℂ × ℂ → M) (e : ℂ) : Prop :=
  ‖e‖ = 1 ∧ Tendsto (fun t => ψ t (cl (0, e))) atTop (𝓝 (ck 0))

/-- In the box of the end the normal coordinate of the orbits out of the first box has bijective
derivative at the parameter and angle `p`, where it vanishes. -/
def IsTransverseConnection (ψ : ℝ → ℝ → M → M) (cl ck : ℂ × ℂ → M) (p : ℝ × ℝ) : Prop :=
  ∃ (t : ℝ) (γ : ℝ × ℝ → ℂ × ℂ), ContDiffAt ℝ ∞ γ p ∧ γ p ∈ boxDomain ∧ (γ p).2 = 0 ∧
    (∀ᶠ q in 𝓝 p, ck (γ q) = ψ q.1 t (cl (0, (Circle.exp q.2 : ℂ)))) ∧
    Bijective (fderiv ℝ (fun q => (γ q).2) p)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ}

/-- Smoothness of a family in the bundle of the product gives that in the bundle of the manifold. -/
theorem contMDiff_family_field {W : P → M → EuclideanSpace ℝ (Fin 4)}
    (hW : IsSmoothFieldFamily W) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 4)) (𝓡 4).tangent ∞
      fun q : P × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 4) M) :=
  contMDiff_snd.comp ((contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, P)) (I' := 𝓡 4) (M := P)
    (M' := M) (n := ∞)).comp hW)

/-- A smooth family of pseudo-gradients of a function with values ordered by the index, all equal
near the critical points, with common boxes at the zeros of index two. -/
structure IsOrderedFamily (g : M → ℝ) (a b : ℝ) (W : P → M → EuclideanSpace ℝ (Fin 4))
    (ψ : P → ℝ → M → M) (c : Fin m → ℂ × ℂ → M) : Prop where
  /-- The function is a Morse function. -/
  isMorse : IsMorseFunction (𝓡 4) g
  /-- The family is smooth. -/
  smooth : IsSmoothFieldFamily W
  /-- The flows. -/
  isFlow : ∀ u, IsFlowOf (ψ u) (W u)
  /-- All members are pseudo-gradients. -/
  pseudo : ∀ u, IsPseudoGradient g (W u)
  /-- The critical points are linear zeros with values ordered by the index. -/
  exists_index : ∃ i : {p // IsCriticalPoint (𝓡 4) g p} → ℕ,
    (∀ u q, IsLinearZero (W u) q.1 (i q)) ∧ HasOrderedValues (fun q => g q.1) i a b
  /-- Near the critical points the members agree. -/
  eventuallyEq : ∀ p, IsCriticalPoint (𝓡 4) g p → ∀ᶠ x in 𝓝 p, ∀ u, W u x = W 0 x
  /-- The boxes are boxes of all members. -/
  isFlowBox : ∀ u i, IsFlowBox (ψ u) (c i)
  /-- They are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain)
  /-- Their centres are the zeros of index two. -/
  centre : ∀ p, IsLinearZero (W 0) p 2 ↔ ∃ i, c i 0 = p

namespace IsOrderedFamily

variable {g : M → ℝ} {a b : ℝ} {W : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M}
  {c : Fin m → ℂ × ℂ → M} (F : IsOrderedFamily g a b W ψ c)
include F

/-- The centres in every member. -/
theorem centre' (u : P) (p : M) : IsLinearZero (W u) p 2 ↔ ∃ i, c i 0 = p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp := (F.pseudo u).eq_zero_iff.1 h.field_eq_zero
    exact (F.centre p).1 (h.congr ((F.eventuallyEq p hp).mono fun x hx => (hx u).symm))
  · have h0 := (F.centre p).2 h
    have hp := (F.pseudo 0).eq_zero_iff.1 h0.field_eq_zero
    exact h0.congr ((F.eventuallyEq p hp).mono fun x hx => hx u)

/-- The centres are critical. -/
theorem critical (i : Fin m) : IsCriticalPoint (𝓡 4) g (c i 0) :=
  (F.pseudo 0).eq_zero_iff.1 ((F.centre _).2 ⟨i, rfl⟩).field_eq_zero

/-- The values at the centres are between the two levels. -/
theorem middle (i : Fin m) : a < g (c i 0) ∧ g (c i 0) < b := by
  obtain ⟨_, hj, hv⟩ := F.exists_index
  exact hv.middle ⟨_, F.critical i⟩ ((hj 0 _).unique ((F.centre _).2 ⟨i, rfl⟩))

/-- A critical point between the levels is a centre. -/
theorem exists_centre {p : M} (hp : IsCriticalPoint (𝓡 4) g p) (ha : a < g p) (hb : g p < b) :
    ∃ i, c i 0 = p := by
  obtain ⟨j, hj, hv⟩ := F.exists_index
  refine (F.centre p).1 ?_
  have h : j ⟨p, hp⟩ = 2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact lt_asymm ha (hv.low ⟨p, hp⟩ (by omega))
    · exact lt_asymm hb (hv.high ⟨p, hp⟩ (by omega))
  exact h ▸ hj 0 ⟨p, hp⟩

/-- The level `a` is regular. -/
theorem ne_left {p : M} (hp : IsCriticalPoint (𝓡 4) g p) : g p ≠ a := by
  obtain ⟨j, -, hv⟩ := F.exists_index
  rcases Nat.lt_trichotomy (j ⟨p, hp⟩) 2 with h | h | h
  · exact (hv.low ⟨p, hp⟩ (by omega)).ne
  · exact (hv.middle ⟨p, hp⟩ h).1.ne'
  · exact (hv.lt.trans (hv.high ⟨p, hp⟩ h)).ne'

/-- The level `b` is regular. -/
theorem ne_right {p : M} (hp : IsCriticalPoint (𝓡 4) g p) : g p ≠ b := by
  obtain ⟨j, -, hv⟩ := F.exists_index
  rcases Nat.lt_trichotomy (j ⟨p, hp⟩) 2 with h | h | h
  · exact ((hv.low ⟨p, hp⟩ (by omega)).trans hv.lt).ne
  · exact (hv.middle ⟨p, hp⟩ h).2.ne
  · exact (hv.high ⟨p, hp⟩ h).ne'

/-- The two levels separate the zeros by the index. -/
theorem neg_iff {u : P} {p : M} {i : ℕ} (h : IsLinearZero (W u) p i) :
    (g p - a < 0 ↔ i ≤ 1) ∧ (g p - b < 0 ↔ i ≤ 2) := by
  obtain ⟨j, hj, hv⟩ := F.exists_index
  set q : {p // IsCriticalPoint (𝓡 4) g p} := ⟨p, (F.pseudo u).eq_zero_iff.1 h.field_eq_zero⟩
  rw [← (hj u q).unique h]
  simp only [sub_neg]
  rcases Nat.lt_trichotomy (j q) 2 with h2 | h2 | h2
  · have := hv.low q (by omega)
    exact ⟨iff_of_true this (by omega), iff_of_true (this.trans hv.lt) (by omega)⟩
  · have := hv.middle q h2
    exact ⟨iff_of_false (not_lt.2 this.1.le) (by omega), iff_of_true this.2 (by omega)⟩
  · have := hv.high q h2
    exact ⟨iff_of_false (not_lt.2 (hv.lt.trans this).le) (by omega),
      iff_of_false (not_lt.2 this.le) (by omega)⟩

/-- All zeros are linear. -/
theorem isLinearZero (u : P) (p : M) (hp : W u p = 0) : ∃ i, IsLinearZero (W u) p i :=
  let ⟨_, hj, _⟩ := F.exists_index
  ⟨_, hj u ⟨p, (F.pseudo u).eq_zero_iff.1 hp⟩⟩

/-- The lower level is a cut of every member. -/
theorem isFlowCut (u : P) : IsFlowCut (W u) fun x => g x - a :=
  isFlowCut_sub_const F.isMorse.1 (F.pseudo u) fun _ => F.ne_left

/-- A family pulled back by a smooth map of the parameters is one. -/
theorem comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {σ : Q → P}
    (hσ : ContDiff ℝ ∞ σ) :
    IsOrderedFamily g a b (fun q => W (σ q)) (fun q => ψ (σ q)) c where
  isMorse := F.isMorse
  smooth := by
    have hs : ContMDiff (𝓘(ℝ, Q).prod (𝓡 4)) (𝓘(ℝ, P).prod (𝓡 4)) ∞
        fun q : Q × M => (σ q.1, q.2) :=
      (hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have h : ContMDiff (𝓘(ℝ, Q).prod (𝓡 4)) (𝓡 4).tangent ∞
        fun q : Q × M => (⟨q.2, W (σ q.1) q.2⟩ : TangentBundle (𝓡 4) M) :=
      (contMDiff_family_field F.smooth).comp hs
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, Q)) (I' := 𝓡 4) (M := Q) (M' := M)
      (n := ∞)).comp (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Q) : Q → Type _)).comp
        contMDiff_fst).prodMk h)
  isFlow q := F.isFlow (σ q)
  pseudo q := F.pseudo (σ q)
  exists_index :=
    let ⟨i, hi, hv⟩ := F.exists_index
    ⟨i, fun q => hi (σ q), hv⟩
  eventuallyEq p hp := (F.eventuallyEq p hp).mono fun _ hx q => (hx (σ q)).trans (hx (σ 0)).symm
  isFlowBox q := F.isFlowBox (σ q)
  disjoint := F.disjoint
  centre := F.centre' (σ 0)

variable [T2Space M]

/-- The centres are fixed. -/
theorem flow_centre (u : P) (i : Fin m) (t : ℝ) : ψ u t (c i 0) = c i 0 :=
  (F.pseudo u).flow_eq_self (F.isFlow u) (F.critical i) t

omit [T2Space M] in
/-- Centres with one value are one. -/
theorem eq_of_value {i j : Fin m} (h : g (c i 0) = g (c j 0)) : i = j := by
  obtain ⟨k, -, hv⟩ := F.exists_index
  have e : c i 0 = c j 0 := congrArg Subtype.val
    (@hv.injective ⟨_, F.critical i⟩ ⟨_, F.critical j⟩ h)
  by_contra hij
  have h0 : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  exact (F.disjoint hij).notMem_of_mem_left (mem_image_of_mem _ h0) (e ▸ mem_image_of_mem _ h0)

/-- A point of an axis of a box other than the centre is not critical. -/
theorem not_critical_snd (i : Fin m) {e : ℂ} (he : ‖e‖ = 1) :
    ¬IsCriticalPoint (𝓡 4) g (c i (0, e)) := fun hc => by
  have h := (F.isFlowBox 0 i).tendsto_snd (he.trans_lt one_lt_two)
  have e' : c i (0, e) = c i 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun t => ((F.pseudo 0).flow_eq_self (F.isFlow 0) hc t).symm) h
  have h2 := congrArg Prod.snd ((F.isFlowBox 0 i).injOn
    (show ((0 : ℂ), e) ∈ boxDomain from ⟨by simp, he.trans_lt one_lt_two⟩) (by simp [boxDomain]) e')
  simp only [Prod.snd_zero] at h2
  simp [h2] at he

/-- A connection raises the value. -/
theorem lt_of_isConnection {u : P} {l k : Fin m} {e : ℂ}
    (h : IsConnection (ψ u) (c l) (c k) e) : g (c l 0) < g (c k 0) :=
  (lt_of_tendsto_atBot F.isMorse.1 (F.pseudo u) (F.isFlow u) (F.not_critical_snd l h.1)
    ((F.isFlowBox u l).tendsto_snd (h.1.trans_lt one_lt_two))).trans
    (lt_of_tendsto_atTop F.isMorse.1 (F.pseudo u) (F.isFlow u) (F.not_critical_snd l h.1) h.2)

/-- Near the first axis only that axis runs into the centre. -/
theorem exists_radius_stable (k : Fin m) :
    ∃ r, 0 < r ∧ ∀ u, ∀ p ∈ (boxDomain : Set (ℂ × ℂ)), ‖p.2‖ ≤ 1 → ‖p.1‖ * ‖p.2‖ < r →
      (Tendsto (fun t => ψ u t (c k p)) atTop (𝓝 (c k 0)) ↔ p.2 = 0) := by
  have hd : ∀ e : ℂ, ‖e‖ = 1 → ((0 : ℂ), e) ∈ boxDomain := fun e he =>
    ⟨by simp, he.trans_lt one_lt_two⟩
  have hup : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ e ∈ sphere (0 : ℂ) 1, g (c k 0) < g (c k (x, e)) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun e he => ?_
    rw [mem_sphere_zero_iff_norm] at he
    have hlt : g (c k 0) < g (c k (0, e)) := lt_of_tendsto_atBot F.isMorse.1 (F.pseudo 0)
      (F.isFlow 0) (F.not_critical_snd k he)
      ((F.isFlowBox 0 k).tendsto_snd (he.trans_lt one_lt_two))
    exact (F.isMorse.1.continuous.continuousAt.comp ((F.isFlowBox 0 k).isLocalDiffeomorphAt _
      (hd e he)).contMDiffAt.continuousAt).eventually (lt_mem_nhds hlt)
  obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 hup
  refine ⟨min r₀ 1, lt_min hr₀ one_pos, fun u p hp h2 hpr => ⟨fun hlim => ?_, fun h0 => ?_⟩⟩
  · by_contra h0
    have hn : 0 < ‖p.2‖ := norm_pos_iff.2 h0
    set t := -Real.log ‖p.2‖
    have e : boxFlow t p = (‖p.2‖ • p.1, ‖p.2‖⁻¹ • p.2) := by
      rw [boxFlow_apply, Real.exp_neg t, show Real.exp t = ‖p.2‖⁻¹ by
        rw [Real.exp_neg, Real.exp_log hn], inv_inv]
    have h1 : ‖‖p.2‖ • p.1‖ < min r₀ 1 := by
      rwa [norm_smul, norm_norm, mul_comm]
    have he : ‖‖p.2‖⁻¹ • p.2‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hm : boxFlow t p ∈ boxDomain := by
      rw [e]
      exact ⟨h1.trans_le ((min_le_right _ _).trans one_le_two), he.trans_lt one_lt_two⟩
    have hlt := hr (‖p.2‖ • p.1) (mem_ball_zero_iff.2 (h1.trans_le (min_le_left _ _))) _
      (mem_sphere_zero_iff_norm.2 he)
    rw [← e, ← (F.isFlowBox u k).flow_eq p hp t hm] at hlt
    exact hlt.not_ge (((F.pseudo u).monotone_height (F.isFlow u) F.isMorse.1 _).ge_of_tendsto
      ((F.isMorse.1.continuous.tendsto _).comp hlim) t)
  · rw [show p = (p.1, 0) from Prod.ext rfl h0]
    exact box_tendsto_center (F.isFlowBox u k) hp.1

variable [CompactSpace M]

/-- A point of a first unit circle which does not come from the lower level lies on a
connection. -/
theorem exists_connection_of_notMem {u : P} {k : Fin m} {v : ℂ} (hv : ‖v‖ = 1)
    (h : c k (v, 0) ∉ IsFlowCut.crossed (ψ u) fun x => g x - a) :
    ∃ (l : Fin m) (e : ℂ) (t : ℝ), IsConnection (ψ u) (c l) (c k) e ∧
      ψ u t (c l (0, e)) = c k (v, 0) := by
  set x := c k (v, 0)
  obtain ⟨⟨p, hp, hbot⟩, -⟩ := exists_limits F.isMorse (F.pseudo u) (F.isFlow u) x
  have htop := box_tendsto_center (F.isFlowBox u k) (hv.trans_lt one_lt_two)
  have hx : ¬IsCriticalPoint (𝓡 4) g x := fun hc => by
    have e' : x = c k 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun t => ((F.pseudo u).flow_eq_self (F.isFlow u) hc t).symm) htop
    have h1 := congrArg Prod.fst ((F.isFlowBox u k).injOn
      (show (v, (0 : ℂ)) ∈ boxDomain from ⟨hv.trans_lt one_lt_two, by simp⟩) (by simp [boxDomain])
      e')
    simp only [Prod.fst_zero] at h1
    simp [h1] at hv
  have hpc := (F.pseudo u).eq_zero_iff.1 hp
  rw [mem_crossed_sub_iff (F.isFlowCut u) (F.isFlow u) hp
    ((F.pseudo u).eq_zero_iff.2 (F.critical k)) hbot htop, not_and_or] at h
  have hpa : a < g p := (not_lt.1 (h.resolve_right (not_not.2 (F.middle k).1))).lt_of_ne
    (F.ne_left hpc).symm
  have hpk : g p < g (c k 0) := (lt_of_tendsto_atBot F.isMorse.1 (F.pseudo u) (F.isFlow u) hx
    hbot).trans (lt_of_tendsto_atTop F.isMorse.1 (F.pseudo u) (F.isFlow u) hx htop)
  obtain ⟨l, rfl⟩ := F.exists_centre hpc hpa (hpk.trans (F.middle k).2)
  obtain ⟨t, e, he, ht⟩ := exists_flow_eq_axis (F.isFlowBox u l) (F.isFlow u) (F.flow_centre u l)
    (fun e' : x = c l 0 => hx (e' ▸ hpc)) hbot
  refine ⟨l, e, -t, ⟨he, ?_⟩, ?_⟩
  · rw [← ht, (tendsto_flow_iff (F.isFlow u) t).1]
    exact htop
  · rw [← ht, (F.isFlow u).neg_apply]

omit [CompactSpace M] in
/-- A connection passes through the first unit circle of the box of its end. -/
theorem exists_flow_eq_circle {u : P} {l k : Fin m} {e : ℂ}
    (h : IsConnection (ψ u) (c l) (c k) e) :
    ∃ (t : ℝ) (v : ℂ), ‖v‖ = 1 ∧ ψ u t (c l (0, e)) = c k (v, 0) ∧
      c k (v, 0) ∉ IsFlowCut.crossed (ψ u) fun x => g x - a := by
  obtain ⟨t, v, hv, ht⟩ := exists_flow_eq_core (F.isFlowBox u k) (F.isFlow u) (F.flow_centre u k)
    (x := c l (0, e)) (fun e' => F.not_critical_snd l h.1 (by rw [e']; exact F.critical k)) h.2
  refine ⟨t, v, hv, ht, fun hc => ?_⟩
  have hbot : Tendsto (fun s => ψ u s (c k (v, 0))) atBot (𝓝 (c l 0)) := by
    rw [← ht, (tendsto_flow_iff (F.isFlow u) t).2]
    exact (F.isFlowBox u l).tendsto_snd (h.1.trans_lt one_lt_two)
  exact lt_asymm ((mem_crossed_sub_iff (F.isFlowCut u) (F.isFlow u)
    ((F.pseudo u).eq_zero_iff.2 (F.critical l)) ((F.pseudo u).eq_zero_iff.2 (F.critical k))
    hbot (box_tendsto_center (F.isFlowBox u k) (hv.trans_lt one_lt_two))).1 hc).1 (F.middle l).1

omit [CompactSpace M] in
/-- Without connections a member has no orbit from a zero of index at least two into one of
index two. -/
theorem noConnection {u : P} (hno : ∀ l k e, ¬IsConnection (ψ u) (c l) (c k) e) {x p q : M}
    {i : ℕ} (hp : IsLinearZero (W u) p i) (hi : 2 ≤ i) (hq : IsLinearZero (W u) q 2)
    (hta : Tendsto (fun t => ψ u t x) atBot (𝓝 p)) (htb : Tendsto (fun t => ψ u t x) atTop (𝓝 q)) :
    x = q := by
  by_cases hx : IsCriticalPoint (𝓡 4) g x
  · exact tendsto_nhds_unique
      (tendsto_const_nhds.congr fun t => ((F.pseudo u).flow_eq_self (F.isFlow u) hx t).symm) htb
  exfalso
  obtain ⟨k, rfl⟩ := (F.centre' u q).1 hq
  have hpc := (F.pseudo u).eq_zero_iff.1 hp.field_eq_zero
  have hpa : a < g p := (not_lt.1 fun h => absurd ((F.neg_iff hp).1.1 (sub_neg.2 h))
    (by omega)).lt_of_ne (F.ne_left hpc).symm
  have hpk : g p < g (c k 0) := (lt_of_tendsto_atBot F.isMorse.1 (F.pseudo u) (F.isFlow u) hx
    hta).trans (lt_of_tendsto_atTop F.isMorse.1 (F.pseudo u) (F.isFlow u) hx htb)
  obtain ⟨l, rfl⟩ := F.exists_centre hpc hpa (hpk.trans (F.middle k).2)
  obtain ⟨t, e, he, ht⟩ := exists_flow_eq_axis (F.isFlowBox u l) (F.isFlow u) (F.flow_centre u l)
    (fun e' : x = c l 0 => hx (e' ▸ hpc)) hta
  exact hno l k e ⟨he, by rw [← ht, (tendsto_flow_iff (F.isFlow u) t).1]; exact htb⟩

variable [FiniteDimensional ℝ P]

omit [CompactSpace M] [FiniteDimensional ℝ P] in
/-- Near a point at which the orbits out of a box meet another one on its first axis, they end at
its centre exactly where the normal coordinate vanishes. -/
theorem eventually_isConnection_iff {l k : Fin m} {t : ℝ} {γ : P × ℝ → ℂ × ℂ} {p₀ : P × ℝ}
    (hγ : ContinuousAt γ p₀) (hγ0 : γ p₀ ∈ boxDomain) (hγ2 : (γ p₀).2 = 0)
    (hev : ∀ᶠ q in 𝓝 p₀, c k (γ q) = ψ q.1 t (c l (0, (Circle.exp q.2 : ℂ)))) :
    ∀ᶠ q in 𝓝 p₀, IsConnection (ψ q.1) (c l) (c k) (Circle.exp q.2 : ℂ) ↔ (γ q).2 = 0 := by
  obtain ⟨r, hr, hiff⟩ := F.exists_radius_stable k
  have h1 : ∀ᶠ q in 𝓝 p₀, ‖(γ q).2‖ ≤ 1 :=
    hγ.snd.norm.eventually (eventually_le_nhds (by simp [hγ2]))
  have h2 : ∀ᶠ q in 𝓝 p₀, ‖(γ q).1‖ * ‖(γ q).2‖ < r :=
    (hγ.fst.norm.mul hγ.snd.norm).eventually (eventually_lt_nhds (by simp [hγ2, hr]))
  filter_upwards [hγ.eventually (isOpen_boxDomain.mem_nhds hγ0), h1, h2, hev] with q hq0 hq1 hq2 hq
  rw [← hiff q.1 _ hq0 hq1 hq2, hq, IsConnection]
  simp only [Circle.norm_coe, true_and]
  exact (tendsto_flow_iff (F.isFlow q.1) t).1.symm

/-- About every connection there is a normal coordinate. -/
theorem exists_connection_coord {u₀ : P} {θ₀ : ℝ} {l k : Fin m}
    (h : IsConnection (ψ u₀) (c l) (c k) (Circle.exp θ₀ : ℂ)) :
    ∃ (t : ℝ) (γ : P × ℝ → ℂ × ℂ), ContDiffAt ℝ ∞ γ (u₀, θ₀) ∧ γ (u₀, θ₀) ∈ boxDomain ∧
      (γ (u₀, θ₀)).2 = 0 ∧ ‖(γ (u₀, θ₀)).1‖ = 1 ∧
      (∀ᶠ q in 𝓝 (u₀, θ₀), c k (γ q) = ψ q.1 t (c l (0, (Circle.exp q.2 : ℂ)))) ∧
      ∀ᶠ q in 𝓝 (u₀, θ₀),
        (IsConnection (ψ q.1) (c l) (c k) (Circle.exp q.2 : ℂ) ↔ (γ q).2 = 0) := by
  obtain ⟨t, v, hv, ht, -⟩ := F.exists_flow_eq_circle h
  have hvd : ((v, 0) : ℂ × ℂ) ∈ boxDomain := ⟨hv.trans_lt one_lt_two, by simp⟩
  have hd := (F.isFlowBox u₀ k).isLocalDiffeomorphAt _ hvd
  set G : P × ℝ → M := fun q => ψ q.1 t (c l (0, (Circle.exp q.2 : ℂ)))
  have hin : ContMDiffAt 𝓘(ℝ, P × ℝ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : P × ℝ => ((0 : ℂ), (Circle.exp q.2 : ℂ))) (u₀, θ₀) := by
    refine ContDiff.contMDiff ?_ |>.contMDiffAt
    refine contDiff_const.prodMk ?_
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  have hG : ContMDiffAt 𝓘(ℝ, P × ℝ) (𝓡 4) ∞ G (u₀, θ₀) :=
    ((F.smooth.contMDiff_flow F.isFlow).contMDiffAt).comp (u₀, θ₀)
      (f := fun q : P × ℝ => (q.1, t, c l (0, (Circle.exp q.2 : ℂ))))
      (contDiff_fst.contMDiff.contMDiffAt.prodMk (contMDiffAt_const.prodMk
        ((((F.isFlowBox u₀ l).isLocalDiffeomorphAt _
          (show ((0 : ℂ), (Circle.exp θ₀ : ℂ)) ∈ boxDomain from
            ⟨by simp, by simp⟩)).contMDiffAt).comp (u₀, θ₀) hin)))
  have hG0 : G (u₀, θ₀) = c k (v, 0) := ht
  have hsrc : G (u₀, θ₀) ∈ hd.localInverse.source := hG0 ▸ hd.localInverse_mem_source
  have hγ : ContDiffAt ℝ ∞ (hd.localInverse ∘ G) (u₀, θ₀) :=
    ((hd.contmdiffOn_localInverse.contMDiffAt
      (hd.localInverse.open_source.mem_nhds hsrc)).comp (u₀, θ₀) hG).contDiffAt
  have he : (hd.localInverse ∘ G) (u₀, θ₀) = (v, 0) := by
    rw [comp_apply, hG0, hd.localInverse_left_inv hd.localInverse_mem_target]
  have hev : ∀ᶠ q in 𝓝 (u₀, θ₀), c k ((hd.localInverse ∘ G) q) = G q :=
    (hG.continuousAt.eventually (hd.localInverse.open_source.mem_nhds hsrc)).mono fun q hq =>
      hd.localInverse_right_inv hq
  exact ⟨t, hd.localInverse ∘ G, hγ, by rw [he]; exact hvd, by rw [he], by rw [he]; exact hv, hev,
    F.eventually_isConnection_iff hγ.continuousAt (by rw [he]; exact hvd) (by rw [he]) hev⟩

/-- The members without connections into one centre form an open set. -/
theorem eventually_no_connection_into {u₀ : P} {k : Fin m}
    (hno : ∀ l e, ¬IsConnection (ψ u₀) (c l) (c k) e) :
    ∀ᶠ u in 𝓝 u₀, ∀ l e, ¬IsConnection (ψ u) (c l) (c k) e := by
  have hc : Continuous fun q : P × ℝ × M => ψ q.1 q.2.1 q.2.2 :=
    (F.smooth.contMDiff_flow F.isFlow).continuous
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ v ∈ sphere (0 : ℂ) 1,
      c k (v, 0) ∈ IsFlowCut.crossed (ψ u) fun x => g x - a := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      (P := fun u v => c k (v, 0) ∈ IsFlowCut.crossed (ψ u) fun x => g x - a) fun v hv => ?_
    rw [mem_sphere_zero_iff_norm] at hv
    obtain ⟨t, ht⟩ : ∃ t, g (ψ u₀ t (c k (v, 0))) < a := by
      by_contra! hle
      have hx : c k (v, 0) ∈ IsFlowCut.crossed (ψ u₀) fun x => g x - a := by
        by_contra h
        obtain ⟨l, e, t, hl, -⟩ := F.exists_connection_of_notMem hv h
        exact hno l e hl
      obtain ⟨⟨p, hp, hbot⟩, -⟩ := exists_limits F.isMorse (F.pseudo u₀) (F.isFlow u₀) (c k (v, 0))
      have h := ((mem_crossed_sub_iff (F.isFlowCut u₀) (F.isFlow u₀) hp
        ((F.pseudo u₀).eq_zero_iff.2 (F.critical k)) hbot
        (box_tendsto_center (F.isFlowBox u₀ k) (hv.trans_lt one_lt_two))).1 hx).1
      exact h.not_ge (ge_of_tendsto ((F.isMorse.1.continuous.tendsto p).comp hbot)
        (Eventually.of_forall hle))
    have hcv : ContinuousAt (fun v : ℂ => c k (v, 0)) v :=
      ((F.isFlowBox u₀ k).isLocalDiffeomorphAt _ (show (v, (0 : ℂ)) ∈ boxDomain from
        ⟨hv.trans_lt one_lt_two, by simp⟩)).contMDiffAt.continuousAt.comp
        (f := fun v : ℂ => (v, (0 : ℂ))) (continuousAt_id.prodMk continuousAt_const)
    have h1 : ContinuousAt (fun z : P × ℂ => g (ψ z.1 t (c k (z.2, 0)))) (u₀, v) :=
      F.isMorse.1.continuous.continuousAt.comp (hc.continuousAt.comp
        (f := fun z : P × ℂ => (z.1, t, c k (z.2, 0)))
        (continuousAt_fst.prodMk (continuousAt_const.prodMk
          (ContinuousAt.comp (g := fun v : ℂ => c k (v, 0)) (f := Prod.snd) (x := (u₀, v)) hcv
            continuousAt_snd))))
    have h2 : ∀ᶠ z : P × ℂ in 𝓝 (u₀, v), ‖z.2‖ < 2 :=
      continuousAt_snd.norm.eventually (eventually_lt_nhds (by simp [hv]))
    filter_upwards [h1.eventually (eventually_lt_nhds ht), h2] with z hz hz2
    obtain ⟨⟨p, hp, hbot⟩, -⟩ := exists_limits F.isMorse (F.pseudo z.1) (F.isFlow z.1)
      (c k (z.2, 0))
    refine (mem_crossed_sub_iff (F.isFlowCut z.1) (F.isFlow z.1) hp
      ((F.pseudo z.1).eq_zero_iff.2 (F.critical k)) hbot
      (box_tendsto_center (F.isFlowBox z.1 k) hz2)).2 ⟨?_, (F.middle k).1⟩
    exact (((F.pseudo z.1).monotone_height (F.isFlow z.1) F.isMorse.1 _).le_of_tendsto
      ((F.isMorse.1.continuous.tendsto _).comp hbot) t).trans_lt hz
  filter_upwards [hev] with u hu l e he
  obtain ⟨t, v, hv, -, hnc⟩ := F.exists_flow_eq_circle he
  exact hnc (hu v (mem_sphere_zero_iff_norm.2 hv))

/-- The members without connections form an open set. -/
theorem eventually_no_connection {u₀ : P} (hno : ∀ l k e, ¬IsConnection (ψ u₀) (c l) (c k) e) :
    ∀ᶠ u in 𝓝 u₀, ∀ l k e, ¬IsConnection (ψ u) (c l) (c k) e :=
  (eventually_all.2 fun k => F.eventually_no_connection_into fun l => hno l k).mono
    fun _ h l k => h k l

end IsOrderedFamily

variable [T2Space M] [CompactSpace M]

/-- An interval of parameters without connections is one step between generic fields. -/
theorem IsOrderedFamily.isFieldStep {g : M → ℝ} {a b : ℝ}
    {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → ℝ → M → M} {c : Fin m → ℂ × ℂ → M}
    (F : IsOrderedFamily g a b W ψ c)
    (hno : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l k e, ¬IsConnection (ψ u) (c l) (c k) e) :
    IsFieldStep (W 0) (W 1) := by
  refine (exists_isFieldFamily (h := fun x => g x - a) (k := fun x => g x - b) (ψ := ψ)
    (contMDiff_family_field F.smooth) F.isFlow (fun u _ => ?_) (fun p hp => ?_)
    fun u hu x p q i hp hi hq => F.noConnection (hno u hu) hp hi hq).1
  · refine ⟨⟨g, F.isMorse, F.pseudo u⟩, F.isFlowCut u,
      isFlowCut_sub_const F.isMorse.1 (F.pseudo u) (fun _ => F.ne_right), F.isLinearZero u,
      fun p i => ⟨?_, fun h => F.neg_iff h⟩⟩
    constructor <;> intro h
    · exact h.congr ((F.eventuallyEq p ((F.pseudo u).eq_zero_iff.1 h.field_eq_zero)).mono
        fun x hx => (hx u).symm)
    · exact h.congr ((F.eventuallyEq p ((F.pseudo 0).eq_zero_iff.1 h.field_eq_zero)).mono
        fun x hx => hx u)
  · exact (F.eventuallyEq p ((F.pseudo 0).eq_zero_iff.1 hp.field_eq_zero)).mono
      fun x hx u _ => hx u

end HandleCalculus.Cerf

end

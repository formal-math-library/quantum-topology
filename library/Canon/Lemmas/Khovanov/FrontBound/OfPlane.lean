import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.Raw.Relabel
import Canon.Lemmas.Khovanov.FrontBound.Data
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Front data of a plane diagram in front position

A plane diagram is in front position when the first coordinate `x` of its curves has only
nondegenerate critical points, the cusps, none of which is at a crossing, and at every crossing
the overcrossing branch leaves to the lower right.  Numbering the crossings by increasing `x`
gives a code with front data, the weight of an arc being the number of cusps on it.

## Main results

* `Diagram.finite_zeros_Icc`: simple zeros are finitely many in a bounded interval.
* `Diagram.odd_ncard_zeros_iff`: a function with simple zeros changes sign at each of them.
* `Diagram.PD.exists_isIsoVia_monotone`: the crossings of a code can be numbered by increasing
  key.
* `Diagram.PlaneDiagram.exists_presents_frontData`: the code with front data.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

/-- A function with simple zeros has finitely many of them in a bounded closed interval. -/
theorem finite_zeros_Icc {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hsimple : ∀ t, g t = 0 → g' t ≠ 0) (u v : ℝ) : {τ | τ ∈ Icc u v ∧ g τ = 0}.Finite := by
  have hloc : ∀ τ : ℝ, {t : ℝ | g t = 0 → t = τ} ∈ 𝓝 τ := by
    intro τ
    rcases eq_or_ne (g τ) 0 with h0 | h0
    · have := (hg τ).eventually_ne (c := (0 : ℝ)) (hsimple τ h0)
      rw [eventually_nhdsWithin_iff] at this
      filter_upwards [this] with t ht h
      by_contra hne
      exact ht hne h
    · filter_upwards [(hg τ).continuousAt.eventually_ne h0] with t ht h
      exact absurd h ht
  obtain ⟨S, -, hS⟩ := isCompact_Icc.elim_nhds_subcover
    (fun τ : ℝ => {t : ℝ | g t = 0 → t = τ}) fun τ (_ : τ ∈ Icc u v) => hloc τ
  refine S.finite_toSet.subset fun t ht => ?_
  obtain ⟨τ, hτ, htτ⟩ := mem_iUnion₂.1 (hS ht.1)
  rw [htτ ht.2]
  exact hτ

/-- A function whose zeros in an interval are finitely many and simple has an odd number of them
exactly when its signs at the two ends differ. -/
theorem odd_ncard_zeros_iff {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hsimple : ∀ t, g t = 0 → g' t ≠ 0) {u v : ℝ} (huv : u < v) (hu : g u ≠ 0) (hv : g v ≠ 0)
    (hfin : {τ | τ ∈ Ioo u v ∧ g τ = 0}.Finite) :
    Odd {τ | τ ∈ Ioo u v ∧ g τ = 0}.ncard ↔ g u * g v < 0 := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hsign : ∀ {a b : ℝ}, a ≤ b → (∀ t ∈ Icc a b, g t ≠ 0) → 0 < g a * g b := by
    intro a b hab h0
    rcases lt_or_ge 0 (g a * g b) with h | h
    · exact h
    obtain ⟨τ, hτ, hτ0⟩ : ∃ τ ∈ Icc a b, g τ = 0 := by
      rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact intermediate_value_Icc' hab hc.continuousOn ⟨h2, h1⟩
      · exact intermediate_value_Icc hab hc.continuousOn ⟨h1, h2⟩
    exact absurd hτ0 (h0 τ hτ)
  generalize hm : {τ | τ ∈ Ioo u v ∧ g τ = 0}.ncard = m
  induction m generalizing u with
  | zero =>
    have h0 : ∀ t ∈ Icc u v, g t ≠ 0 := by
      intro t ht h
      rcases ht.1.lt_or_eq with h1 | rfl
      · rcases ht.2.lt_or_eq with h2 | rfl
        · have : t ∈ {τ | τ ∈ Ioo u v ∧ g τ = 0} := ⟨⟨h1, h2⟩, h⟩
          rw [(Set.ncard_eq_zero hfin).1 hm] at this
          exact this
        · exact hv h
      · exact hu h
    exact iff_of_false (by decide) (hsign huv.le h0).le.not_gt
  | succ m ih =>
    have hne : hfin.toFinset.Nonempty := by
      rw [← Finset.card_pos, ← Set.ncard_eq_toFinset_card _ hfin, hm]
      omega
    obtain ⟨τ, hτm, hmin⟩ := hfin.toFinset.exists_min_image id hne
    rw [Set.Finite.mem_toFinset] at hτm
    obtain ⟨⟨huτ, hτv⟩, hτ⟩ := hτm
    -- near `τ` the function has the sign of `g' τ * (t - τ)`
    have hslope := (hasDerivAt_iff_tendsto_slope.1 (hg τ))
    have hpos : ∀ᶠ t in 𝓝[≠] τ, 0 < g' τ * slope g τ t :=
      (tendsto_const_nhds.mul hslope).eventually_const_lt (mul_self_pos.2 (hsimple τ hτ))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hpos
    obtain ⟨δ, hδ, hδpos⟩ := hpos
    obtain ⟨η, hη, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η < δ ∧ τ + η < v ∧ u < τ - η :=
      ⟨min (δ / 2) (min ((v - τ) / 2) ((τ - u) / 2)),
        lt_min (div_pos hδ zero_lt_two)
            (lt_min (by linarith) (div_pos (sub_pos.2 huτ) zero_lt_two)),
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ),
        by linarith [(min_le_right (δ / 2) _).trans (min_le_left ((v - τ) / 2) ((τ - u) / 2))],
        by linarith [(min_le_right (δ / 2) _).trans (min_le_right ((v - τ) / 2) ((τ - u) / 2))]⟩
    have hval : ∀ t, |t - τ| < δ → t ≠ τ → 0 < g' τ * g t * (t - τ) := by
      intro t ht hne'
      have h1 := hδpos t (by rw [Metric.mem_ball, Real.dist_eq]; exact ht) hne'
      rw [slope_def_field, hτ, sub_zero] at h1
      calc (0 : ℝ) < g' τ * (g t / (t - τ)) * (t - τ) ^ 2 :=
            mul_pos h1 (pow_two_pos_of_ne_zero (sub_ne_zero.2 hne'))
        _ = _ := by field_simp [sub_ne_zero.2 hne']
    have hr := hval (τ + η) (by rw [add_sub_cancel_left, abs_of_pos hη]; exact hη1)
        ((lt_add_of_pos_right _ hη).ne')
    have hl := hval (τ - η) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]; exact hη1)
      ((sub_lt_self _ hη).ne)
    have hflip : g (τ - η) * g (τ + η) < 0 := by
      by_contra hcon
      have h1 := mul_pos hr hl
      rw [add_sub_cancel_left, sub_sub_cancel_left] at h1
      nlinarith [mul_nonneg (sq_nonneg (g' τ * η)) (not_lt.1 hcon)]
    have hleft : 0 < g u * g (τ - η) := by
      refine hsign hη3.le fun t ht h0 => ?_
      rcases ht.1.lt_or_eq with h1 | rfl
      · have : τ ≤ t := hmin t (hfin.mem_toFinset.2 ⟨⟨h1, by linarith [ht.2]⟩, h0⟩)
        exact ht.2.not_gt (sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos this hη))
      · exact hu h0
    have hu' : g (τ + η) ≠ 0 := fun h => by simp [h] at hflip
    have hset : {t | t ∈ Ioo u v ∧ g t = 0} =
        insert τ {t | t ∈ Ioo (τ + η) v ∧ g t = 0} := by
      ext t
      constructor
      · rintro ⟨⟨h1, h2⟩, h0⟩
        rcases eq_or_ne t τ with rfl | hne'
        · exact mem_insert _ _
        refine mem_insert_of_mem _ ⟨⟨?_, h2⟩, h0⟩
        by_contra hcon
        have hle : τ ≤ t := hmin t (hfin.mem_toFinset.2 ⟨⟨h1, h2⟩, h0⟩)
        have := hval t (by rw [abs_of_nonneg (sub_nonneg.2 hle)]; exact
            (sub_le_iff_le_add'.2 (not_lt.1 hcon)).trans_lt hη1) hne'
        simp [h0] at this
      · rintro (rfl | ⟨⟨h1, h2⟩, h0⟩)
        · exact ⟨⟨huτ, hτv⟩, hτ⟩
        · exact ⟨⟨by linarith, h2⟩, h0⟩
    have hfin' : {t | t ∈ Ioo (τ + η) v ∧ g t = 0}.Finite :=
      hfin.subset fun t ht => ⟨⟨by linarith [ht.1.1], ht.1.2⟩, ht.2⟩
    rw [hset, Set.ncard_insert_of_notMem (fun h => h.1.1.not_ge (le_add_of_nonneg_right hη.le))
        hfin',
      Nat.add_right_cancel_iff] at hm
    have hih : Odd m ↔ g (τ + η) * g v < 0 := ih hη2 hu' hfin' hm
    rw [Nat.odd_add_one, hih]
    have hneg : g u * g (τ + η) < 0 := by
      by_contra hcon
      nlinarith [mul_nonneg (not_lt.1 hcon) (sq_nonneg (g (τ - η))),
        mul_neg_of_pos_of_neg hleft hflip]
    constructor
    · intro h
      have h1 : 0 < g (τ + η) * g v := lt_of_le_of_ne (not_lt.1 h) (mul_ne_zero hu' hv).symm
      by_contra hcon
      nlinarith [mul_nonneg (not_lt.1 hcon) (sq_nonneg (g (τ + η))), mul_neg_of_neg_of_pos hneg h1]
    · intro h h1
      nlinarith [mul_pos_of_neg_of_neg hneg h1, mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero hu') h]

namespace PD

/-- The crossings of a code can be numbered so that a given key increases. -/
theorem exists_isIsoVia_monotone (P : PD) (key : P.Crossing → ℝ) :
    ∃ (P' : PD) (e : P.Crossing ≃ P'.Crossing), P.IsIsoVia P' e (fun _ => 0) ∧
      Monotone (key ∘ e.symm) := by
  refine ⟨{
    numCrossings := P.numCrossings
    edge := fun d => ((Tuple.sort key).symm (P.edge (Tuple.sort key d.1, d.2)).1,
      (P.edge (Tuple.sort key d.1, d.2)).2)
    edge_edge := fun d => by simp [P.edge_edge]
    edge_ne := fun d h => P.edge_ne (Tuple.sort key d.1, d.2) (Prod.ext
      (by simpa using congrArg (Tuple.sort key) (congrArg Prod.fst h))
      (congrArg Prod.snd h :))
    isOver := fun d => P.isOver (Tuple.sort key d.1, d.2)
    isOver_rot := fun c i => P.isOver_rot (Tuple.sort key c) i
    loops := P.loops
    planar := ⟨⟨fun d => by simp [P.edge_edge], planar_of_relabel P.edge_edge _
      (Tuple.sort key).symm (fun _ => 0) (fun c i => by simp)
      ((isPlanarPairing_iff P.edge_edge).1 P.planar.out)⟩⟩ },
    (Tuple.sort key).symm, ⟨rfl, fun c i => ?_, fun c i => ?_⟩, ?_⟩
  · simp
  · simp
  · exact Tuple.monotone_sort key

end PD

namespace PlaneDiagram

variable {n : ℕ}

/-- The first coordinate of a curve of a plane diagram has the first coordinate of the velocity
as derivative. -/
theorem hasDerivAt_apply_zero (D : PlaneDiagram n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun u => D i u 0) (deriv (D i) t 0) t :=
  (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    ((D.contDiff i).differentiable (by simp) t).hasDerivAt

/-- The velocity of a curve of a plane diagram is periodic. -/
theorem periodic_velocity (D : PlaneDiagram n) (i : Fin n) :
    Function.Periodic (deriv (D i)) (2 * Real.pi) := fun t => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f t) (funext (D.periodic i))

/-- Along an interval without cusps the first coordinate moves in the direction of either
horizontal end velocity. -/
theorem apply_zero_lt_of_forall_deriv_ne_zero (D : PlaneDiagram n) {i : Fin n} {u v : ℝ}
    (huv : u < v) (h0 : ∀ t ∈ Ioo u v, deriv (D i) t 0 ≠ 0) :
    (0 < deriv (D i) u 0 ∨ 0 < deriv (D i) v 0 → D i u 0 < D i v 0) ∧
    (deriv (D i) u 0 < 0 ∨ deriv (D i) v 0 < 0 → D i v 0 < D i u 0) := by
  have ha : Continuous fun t => deriv (D i) t 0 :=
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      (contDiff_infty_iff_deriv.1 (D.contDiff i)).2).continuous
  have hxc : Continuous fun t => D i t 0 :=
    continuous_iff_continuousAt.2 fun t => (D.hasDerivAt_apply_zero i t).continuousAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t => D i t 0)
    (fun t => deriv (D i) t 0) huv hxc.continuousOn fun t _ => D.hasDerivAt_apply_zero i t
  have hc' : deriv (D i) c 0 * (v - u) = D i v 0 - D i u 0 := by
    rw [hceq, div_mul_cancel₀ _ (sub_pos.2 huv).ne']
  constructor
  · intro h
    have : 0 < deriv (D i) c 0 := by
      by_contra hcon
      have hcneg : deriv (D i) c 0 < 0 := lt_of_le_of_ne (not_lt.1 hcon) (h0 c hc)
      rcases h with h | h
      · obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Ioo' hc.1.le ha.continuousOn
          (⟨hcneg, h⟩ : (0 : ℝ) ∈ Ioo _ _)
        exact h0 τ ⟨hτ.1, hτ.2.trans hc.2⟩ hτ0
      · obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Ioo hc.2.le ha.continuousOn
          (⟨hcneg, h⟩ : (0 : ℝ) ∈ Ioo _ _)
        exact h0 τ ⟨hc.1.trans hτ.1, hτ.2⟩ hτ0
    exact sub_pos.1 ((mul_pos this (sub_pos.2 huv)).trans_le hc'.le)
  · intro h
    have : deriv (D i) c 0 < 0 := by
      by_contra hcon
      have hcpos : 0 < deriv (D i) c 0 := lt_of_le_of_ne (not_lt.1 hcon) (h0 c hc).symm
      rcases h with h | h
      · obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Ioo hc.1.le ha.continuousOn
          (⟨h, hcpos⟩ : (0 : ℝ) ∈ Ioo _ _)
        exact h0 τ ⟨hτ.1, hτ.2.trans hc.2⟩ hτ0
      · obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Ioo' hc.2.le ha.continuousOn
          (⟨h, hcpos⟩ : (0 : ℝ) ∈ Ioo _ _)
        exact h0 τ ⟨hc.1.trans hτ.1, hτ.2⟩ hτ0
    nlinarith [mul_neg_of_neg_of_pos this (sub_pos.2 huv)]

/-- A curve with nondegenerate cusps has at least two of them in a period. -/
theorem exists_two_cusps (D : PlaneDiagram n) (i : Fin n)
    (hcusp : ∀ t, deriv (D i) t 0 = 0 → deriv (fun u => deriv (D i) u 0) t ≠ 0) :
    ∃ s ∈ Ico 0 (2 * Real.pi), ∃ t ∈ Ico 0 (2 * Real.pi), s ≠ t ∧
      deriv (D i) s 0 = 0 ∧ deriv (D i) t 0 = 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hxp : Function.Periodic (fun t => D i t 0) (2 * Real.pi) := fun t => by
    simp only [D.periodic i t]
  have hxc : Continuous fun t => D i t 0 :=
    continuous_iff_continuousAt.2 fun t => (D.hasDerivAt_apply_zero i t).continuousAt
  obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hpi.le) hxc.continuousOn
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpi.le) hxc.continuousOn
  have hall : ∀ u, D i u 0 ≤ D i s 0 ∧ D i t 0 ≤ D i u 0 := by
    intro u
    obtain ⟨u', hu', he⟩ := hxp.exists_mem_Ico₀ hpi u
    exact ⟨he.trans_le (hs (Ico_subset_Icc_self hu')),
      (ht (Ico_subset_Icc_self hu')).trans_eq he.symm⟩
  have hs0 : deriv (D i) s 0 = 0 := (IsLocalMax.hasDerivAt_eq_zero
    (Eventually.of_forall fun u => (hall u).1) (D.hasDerivAt_apply_zero i s))
  have ht0 : deriv (D i) t 0 = 0 := (IsLocalMin.hasDerivAt_eq_zero
    (Eventually.of_forall fun u => (hall u).2) (D.hasDerivAt_apply_zero i t))
  have hper0 : ∀ v, ∃ v' ∈ Ico 0 (2 * Real.pi), D i v' = D i v ∧
      deriv (D i) v' = deriv (D i) v := fun v =>
    ⟨toIcoMod hpi 0 v, by simpa using toIcoMod_mem_Ico hpi 0 v,
      by rw [toIcoMod, (D.periodic i).sub_zsmul_eq],
      by rw [toIcoMod, (D.periodic_velocity i).sub_zsmul_eq]⟩
  obtain ⟨s', hs', es, es'⟩ := hper0 s
  obtain ⟨t', ht', et, et'⟩ := hper0 t
  refine ⟨s', hs', t', ht', fun he => ?_, by rw [es']; exact hs0, by rw [et']; exact ht0⟩
  have heq : D i s 0 = D i t 0 := by rw [← es, ← et, he]
  have hconst : (fun u => D i u 0) = fun _ => D i s 0 := funext fun u =>
    le_antisymm (hall u).1 (heq.trans_le (hall u).2)
  have hz : (fun u => deriv (D i) u 0) = fun _ => 0 := funext fun u => by
    have h := (D.hasDerivAt_apply_zero i u).deriv
    rw [hconst, deriv_const] at h
    exact h.symm
  refine hcusp s hs0 ?_
  rw [hz, deriv_const]

/-- **The code of a diagram in front position has front data.**  If the first coordinate of the
curves has only nondegenerate critical points, none at a crossing, and at every crossing the
overcrossing branch leaves to the lower right, then some code of the diagram has front data whose
total weight is twice the number of critical points. -/
theorem exists_presents_frontData (D : PlaneDiagram n)
    (hcusp : ∀ i t, deriv (D i) t 0 = 0 → deriv (fun u => deriv (D i) u 0) t ≠ 0)
    (hcross : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      deriv (D i) s 0 ≠ 0 ∧ (D.IsOver i s →
        0 < deriv (D i) s 0 * deriv (D j) t 0 * planeDet (deriv (D i) s) (deriv (D j) t))) :
    ∃ (P : PD) (o : P.Orientation) (F : P.FrontData), P.Presents o D ∧
      F.totalWeight =
        2 * {q : Fin n × ℝ | q.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (D q.1) q.2 0 = 0}.ncard := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨P₀, o₀, comp₀, par₀, hm₀⟩ := PD.exists_presents D
  obtain ⟨P, e, hv, hmono₀⟩ :=
    P₀.exists_isIsoVia_monotone fun c => D (comp₀ (c, 0)) (par₀ (c, 0)) 0
  obtain ⟨o, comp, par, hm, hmono⟩ : ∃ (o : P.Orientation) (comp : P.Dart → Fin n)
      (par : P.Dart → ℝ), P.IsMarking o D comp par ∧
        Monotone fun c : P.Crossing => D (comp (c, 0)) (par (c, 0)) 0 := by
    refine ⟨hv.mapOrientation o₀, _, _, hv.isMarking hm₀, ?_⟩
    have : (fun c : P.Crossing => D (comp₀ (hv.dartEquiv.symm (c, 0)))
        (par₀ (hv.dartEquiv.symm (c, 0))) 0) =
        (fun c => D (comp₀ (c, 0)) (par₀ (c, 0)) 0) ∘ e.symm := by
      funext c
      simp [PD.IsIsoVia.dartEquiv_symm_apply]
    rw [this]
    exact hmono₀
  -- the horizontal velocity
  have ha : ∀ i, ContDiff ℝ ∞ fun u => deriv (D i) u 0 := fun i =>
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      (contDiff_infty_iff_deriv.1 (D.contDiff i)).2
  have hda : ∀ i t,
      HasDerivAt (fun u => deriv (D i) u 0) (deriv (fun u => deriv (D i) u 0) t) t :=
    fun i t => ((ha i).differentiable (by simp) t).hasDerivAt
  have hfin : ∀ i u v, {τ : ℝ | τ ∈ Icc u v ∧ deriv (D i) τ 0 = 0}.Finite := fun i =>
    finite_zeros_Icc (hda i) (hcusp i)
  -- the darts that leave to the right
  let a : P.Dart → ℝ := fun d => deriv (D (comp d)) (par d) 0
  let R : P.Dart → Prop := fun d => 0 < o.sgn d * a d
  have hsgn : ∀ d, o.sgn d = 1 ∨ o.sgn d = -1 := fun d => by
    unfold PD.Orientation.sgn
    cases o.out d <;> simp
  have ha0 : ∀ d, a d ≠ 0 := by
    rintro ⟨c, x⟩
    exact (hcross _ _ _ _ ((hm.apply_dart_eq (c, x)).trans (hm.apply_dart_eq (c, x + 1)).symm)
      (PD.marking_not_sameParam hm.1 hm.2.1 c x)).1
  have hopp : ∀ c x, R (c, x + 2) ↔ ¬ R (c, x) := by
    intro c x
    have e1 : ((c, x + 2) : P.Dart) = P.opp (c, x) := rfl
    have hs : o.sgn (P.opp (c, x)) = -o.sgn (c, x) := by
      unfold PD.Orientation.sgn
      rw [o.out_opp]
      cases o.out (c, x) <;> simp
    have hne : o.sgn (c, x) * a (c, x) ≠ 0 :=
      mul_ne_zero (by rcases hsgn (c, x) with h | h <;> simp [h]) (ha0 _)
    simp only [R, a, e1, hm.comp_opp, hm.par_opp, hs, neg_mul, Left.neg_pos_iff, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hne⟩
  have hrot : ∀ c x, P.isOver (c, x) = true → (R (c, x + 1) ↔ R (c, x)) := by
    intro c x hov
    have h1 := (hcross _ _ _ _ ((hm.apply_dart_eq (c, x)).trans (hm.apply_dart_eq (c, x + 1)).symm)
      (PD.marking_not_sameParam hm.1 hm.2.1 c x)).2
      ((PD.marking_isOver_iff hm.1 hm.2.1 hm.2.2.1 _).1 hov)
    have h2 := hm.planeDet_rot_pos (c, x)
    have h3 : 0 < o.sgn (c, x) * o.sgn (c, x + 1) *
        planeDet (deriv (D (comp (c, x))) (par (c, x)))
          (deriv (D (comp (c, x + 1))) (par (c, x + 1))) := by
      simp only [PD.rot, planeDet, PiLp.smul_apply, smul_eq_mul] at h2 ⊢
      linarith
    have h4 : 0 < (o.sgn (c, x) * a (c, x)) * (o.sgn (c, x + 1) * a (c, x + 1)) := by
      refine pos_of_mul_pos_left (b := planeDet (deriv (D (comp (c, x))) (par (c, x)))
        (deriv (D (comp (c, x + 1))) (par (c, x + 1))) ^ 2) ?_ (sq_nonneg _)
      calc (0 : ℝ) < _ := mul_pos h3 h1
        _ = _ := by simp only [a]; ring
    exact ⟨fun h => pos_of_mul_pos_left (b := o.sgn (c, x + 1) * a (c, x + 1)) h4 h.le,
      fun h => pos_of_mul_pos_right h4 h.le⟩
  have hex : ∀ c, ∃ r, P.isOver (c, r) = true ∧ R (c, r) := by
    intro c
    obtain ⟨x, hx⟩ : ∃ x, P.isOver (c, x) = true := by
      cases h : P.isOver (c, 0)
      · exact ⟨0 + 1, by rw [P.isOver_rot, h]; rfl⟩
      · exact ⟨0, h⟩
    by_cases hR : R (c, x)
    · exact ⟨x, hx, hR⟩
    · refine ⟨x + 2, ?_, (hopp c x).2 hR⟩
      rw [show x + 2 = x + 1 + 1 by ring, P.isOver_rot, P.isOver_rot, hx]
      rfl
  choose lr hlr hlrR using hex
  have hright : ∀ d : P.Dart, (d.2 = lr d.1 ∨ d.2 = lr d.1 + 1) ↔ R d := by
    rintro ⟨c, x⟩
    have hk : x = lr c ∨ x = lr c + 1 ∨ x = lr c + 2 ∨ x = lr c + 1 + 2 :=
      (by decide : ∀ y z : ZMod 4, y = z ∨ y = z + 1 ∨ y = z + 2 ∨ y = z + 1 + 2) x (lr c)
    have hdis : ∀ z : ZMod 4, z + 2 ≠ z ∧ z + 2 ≠ z + 1 ∧ z + 1 + 2 ≠ z ∧ z + 1 + 2 ≠ z + 1 := by
      decide
    rcases hk with rfl | rfl | rfl | rfl
    · exact iff_of_true (Or.inl rfl) (hlrR c)
    · exact iff_of_true (Or.inr rfl) ((hrot c _ (hlr c)).2 (hlrR c))
    · exact iff_of_false (not_or.2 ⟨(hdis _).1, (hdis _).2.1⟩)
        fun h => (hopp c _).1 h (hlrR c)
    · exact iff_of_false (not_or.2 ⟨(hdis _).2.2.1, (hdis _).2.2.2⟩)
        fun h => (hopp c _).1 h ((hrot c _ (hlr c)).2 (hlrR c))
  -- the arcs
  have harc : ∀ d, o.out d = true → ∃ b, par d < b ∧ b ≤ par d + 2 * Real.pi ∧
      SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) b ∧
      ∀ t ∈ Ioo (par d) b, D (comp d) t ∉ D.crossings := by
    intro d hd
    obtain ⟨b, hb, hs, hfree⟩ := hm.exists_free_of_out hd
    refine ⟨b, hb, ?_, hs, hfree⟩
    by_contra hcon
    refine hfree (par d + 2 * Real.pi) ⟨lt_add_of_pos_right _ hpi, not_le.1 hcon⟩ ?_
    rw [D.periodic]
    exact hm.mem_crossings d
  choose B hB hB2 hBs hBfree using harc
  let Z : {d : P.Dart // o.out d = true} → Set ℝ := fun d =>
    {τ | τ ∈ Ioo (par d.1) (B d.1 d.2) ∧ deriv (D (comp d.1)) τ 0 = 0}
  have hZfin : ∀ d, (Z d).Finite := fun d =>
    (hfin _ _ _).subset fun τ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩
  let W : P.Dart → ℕ := fun d => if h : o.out d = true then (Z ⟨d, h⟩).ncard else 0
  have hedgeout : ∀ d, o.out (P.edge d) = !o.out d := o.out_edge
  let w : P.Dart → ℕ := fun d => if o.out d = true then W d else W (P.edge d)
  -- the end of the arc that leaves
  have hend : ∀ d (hd : o.out d = true), a (P.edge d) = deriv (D (comp d)) (B d hd) 0 ∧
      D (comp d) (B d hd) = D (comp (P.edge d)) (par (P.edge d)) := fun d hd =>
    ⟨by simp only [a, D.deriv_eq_of_sameParam (hBs d hd)],
      (D.apply_eq_of_sameParam (hBs d hd)).symm⟩
  have hRout : ∀ d (hd : o.out d = true), (R d ↔ 0 < deriv (D (comp d)) (par d) 0) ∧
      (R (P.edge d) ↔ deriv (D (comp d)) (B d hd) 0 < 0) := by
    intro d hd
    constructor
    · simp [R, a, PD.Orientation.sgn, hd]
    · simp [R, (hend d hd).1, PD.Orientation.sgn, hedgeout, hd]
  have hodd : ∀ d, o.out d = true → (Odd (W d) ↔ (R d ↔ R (P.edge d))) := by
    intro d hd
    have hu : deriv (D (comp d)) (par d) 0 ≠ 0 := ha0 d
    have hv : deriv (D (comp d)) (B d hd) 0 ≠ 0 := (hend d hd).1 ▸ ha0 _
    simp only [W, dif_pos hd, Z]
    rw [odd_ncard_zeros_iff (hda (comp d)) (hcusp (comp d)) (hB d hd) hu hv (hZfin ⟨d, hd⟩),
      (hRout d hd).1, (hRout d hd).2, mul_neg_iff]
    rcases lt_or_gt_of_ne hu with h | h <;> rcases lt_or_gt_of_ne hv with h' | h' <;>
      simp [h, h', h.not_gt, h'.not_gt]
  have hlt : ∀ d (hd : o.out d = true), W d = 0 →
      (R d → D (comp d) (par d) 0 < D (comp (P.edge d)) (par (P.edge d)) 0) ∧
      (R (P.edge d) → D (comp (P.edge d)) (par (P.edge d)) 0 < D (comp d) (par d) 0) := by
    intro d hd h0
    simp only [W, dif_pos hd] at h0
    have hne : ∀ t ∈ Ioo (par d) (B d hd), deriv (D (comp d)) t 0 ≠ 0 := fun t ht h => by
      have : t ∈ Z ⟨d, hd⟩ := ⟨ht, h⟩
      rw [(Set.ncard_eq_zero (hZfin _)).1 h0] at this
      exact this
    rw [← (hend d hd).2]
    exact ⟨fun h => (D.apply_zero_lt_of_forall_deriv_ne_zero (hB d hd) hne).1
        (Or.inl ((hRout d hd).1.1 h)),
      fun h => (D.apply_zero_lt_of_forall_deriv_ne_zero (hB d hd) hne).2
        (Or.inr ((hRout d hd).2.1 h))⟩
  have hlt' : ∀ d d' : P.Dart, D (comp d) (par d) 0 < D (comp d') (par d') 0 → d.1 < d'.1 := by
    intro d d' h
    rw [hm.apply_dart_eq d, hm.apply_dart_eq d'] at h
    exact hmono.reflect_lt h
  -- the components without crossings
  let Free : Fin n → Prop := fun i => ∀ t, D i t ∉ D.crossings
  let L : Set (Fin n × ℝ) :=
    {q | q.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (D q.1) q.2 0 = 0 ∧ Free q.1}
  have hcfin : {q : Fin n × ℝ | q.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (D q.1) q.2 0 = 0}.Finite :=
    (Set.finite_iUnion fun i => (hfin i 0 (2 * Real.pi)).image (Prod.mk i)).subset fun q hq =>
      mem_iUnion.2 ⟨q.1, q.2, ⟨Ico_subset_Icc_self hq.1, hq.2⟩, rfl⟩
  have hLfin : L.Finite := hcfin.subset fun q hq => ⟨hq.1, hq.2.1⟩
  have htwo : 2 * P.loops ≤ L.ncard := by
    have hext := fun i => D.exists_two_cusps i (hcusp i)
    choose s hs t ht hst hs0 ht0 using hext
    have := hLfin.to_subtype
    rw [hm.loops_eq, ← Nat.card_coe_set_eq]
    have hinj : Function.Injective fun x : {i : Fin n // Free i} × Bool =>
        (⟨(x.1.1, if x.2 then s x.1.1 else t x.1.1), by split <;> simp [hs, ht], by
          split <;> simp [hs0, ht0], x.1.2⟩ : L) := by
      rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨j, hj⟩, b'⟩ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases b <;> cases b' <;> simp_all [(hst i).symm]
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
    linarith
  let F : P.FrontData :=
    { lowerRight := lr
      isOver_lowerRight := hlr
      weight := w
      weight_edge := fun d => by
        simp only [w, hedgeout, P.edge_edge]
        cases o.out d <;> simp
      loopWeight := L.ncard
      two_mul_loops_le := htwo
      odd_weight_iff := fun d => by
        rw [hright, hright]
        simp only [w]
        by_cases hd : o.out d = true
        · rw [if_pos hd, hodd d hd]
        · rw [if_neg hd, hodd _ (by simp [hedgeout, hd]), P.edge_edge]
          exact ⟨Iff.symm, Iff.symm⟩
      lt_of_weight_eq_zero := fun d hr h0 => by
        rw [hright] at hr
        simp only [w] at h0
        by_cases hd : o.out d = true
        · rw [if_pos hd] at h0
          exact hlt' _ _ ((hlt d hd h0).1 hr)
        · rw [if_neg hd] at h0
          have h := (hlt _ (by simp [hedgeout, hd] : o.out (P.edge d) = true) h0).2
          rw [P.edge_edge] at h
          exact hlt' _ _ (h hr) }
  refine ⟨P, o, F, ⟨comp, par, hm⟩, ?_⟩
  -- every cusp is on exactly one arc, or on a component without crossings
  have hsum : ∑ d, w d = 2 * ∑ d : {d : P.Dart // o.out d = true}, (Z d).ncard := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d => o.out d = true) w, two_mul]
    congr 1
    · rw [Finset.sum_subtype _ (p := fun d => o.out d = true) (by simp)]
      exact Finset.sum_congr rfl fun d _ => by simp [w, W, d.2]
    · refine Finset.sum_bij' (fun d hd => ⟨P.edge d, by simpa [hedgeout] using hd⟩)
        (fun d _ => P.edge d.1) (fun d hd => Finset.mem_univ _) (fun d _ => by simp [hedgeout, d.2])
        (fun d _ => by simp [P.edge_edge]) (fun d _ => by simp [P.edge_edge]) fun d hd => ?_
      have hd' : o.out d = false := by simpa using hd
      simp [w, W, hd', hedgeout]
  have hbij : Nat.card ((Σ d : {d : P.Dart // o.out d = true}, Z d) ⊕ L) =
      Nat.card {q : Fin n × ℝ | q.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (D q.1) q.2 0 = 0} := by
    have hc : ∀ (i : Fin n) (τ : ℝ), deriv (D i) τ 0 = 0 →
        deriv (D i) (toIcoMod hpi 0 τ) 0 = 0 := fun i τ h => by
      rwa [toIcoMod, (D.periodic_velocity i).sub_zsmul_eq]
    refine Nat.card_eq_of_bijective (Sum.elim
      (fun x => ⟨(comp x.1.1, toIcoMod hpi 0 x.2.1), by simpa using toIcoMod_mem_Ico hpi 0 x.2.1,
        hc _ _ x.2.2.2⟩)
      fun x => ⟨x.1, x.2.1, x.2.2.1⟩) ⟨?_, ?_⟩
    · rintro (⟨⟨d, hd⟩, τ, hτ, hτ0⟩ | ⟨q, hq⟩) (⟨⟨d', hd'⟩, τ', hτ', hτ0'⟩ | ⟨q', hq'⟩) he <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at he
      · obtain ⟨hc', hτeq⟩ := Prod.ext_iff.1 he
        simp only at hc' hτeq
        obtain ⟨m, hm'⟩ : ∃ m : ℤ, τ = τ' + m * (2 * Real.pi) :=
          ⟨toIcoDiv hpi 0 τ - toIcoDiv hpi 0 τ', by
            simp only [toIcoMod, zsmul_eq_mul] at hτeq
            push_cast
            linarith⟩
        -- the two free intervals begin at the same parameter point
        have hs : par d = par d' + m * (2 * Real.pi) := by
          rcases lt_trichotomy (par d) (par d' + m * (2 * Real.pi)) with h | h | h
          · refine absurd ?_ (hBfree d hd (par d' + m * (2 * Real.pi))
              ⟨h, by linarith [hτ'.1, hτ.2]⟩)
            rw [hc', (D.periodic _).int_mul m]
            exact hm.mem_crossings d'
          · exact h
          · refine absurd ?_ (hBfree d' hd' (par d - m * (2 * Real.pi))
              ⟨lt_sub_iff_add_lt.2 h, by linarith [hτ'.2, hτ.1]⟩)
            rw [← hc', (D.periodic _).sub_int_mul_eq]
            exact hm.mem_crossings d
        obtain rfl : d = d' := hm.dart_ext ⟨hc', m, sub_eq_iff_eq_add'.2 hs⟩ (hd.trans hd'.symm)
        have hm0 : (m : ℝ) = 0 := by
          have : (m : ℝ) * (2 * Real.pi) = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right hpi.ne'
        obtain rfl : τ = τ' := by rw [hm', hm0]; ring
        rfl
      · refine absurd ?_ (hq'.2.2 (par d))
        rw [← he]
        exact hm.mem_crossings d
      · refine absurd ?_ (hq.2.2 (par d'))
        rw [he]
        exact hm.mem_crossings d'
      · subst he
        rfl
    · rintro ⟨⟨i, τ⟩, hτ, hτ0⟩
      by_cases hfree : Free i
      · exact ⟨Sum.inr ⟨(i, τ), hτ, hτ0, hfree⟩, rfl⟩
      · have hnc : D i τ ∉ D.crossings := by
          rintro ⟨i', j', s', t', h1, h2, hne⟩
          rcases D.sameParam_or_sameParam (h1.trans h2.symm) h1.symm hne with h | h
          · exact (hcross i' j' s' t' (h1.trans h2.symm) hne).1
              (by rw [← D.deriv_eq_of_sameParam h]; exact hτ0)
          · exact (hcross j' i' t' s' (h2.trans h1.symm) fun h' => hne h'.symm).1
              (by rw [← D.deriv_eq_of_sameParam h]; exact hτ0)
        obtain ⟨d, a', b', ha', hb', hd, hsa, -, hfr⟩ :=
          hm.exists_free_Ioo hnc (by simpa [Free] using hfree)
        obtain ⟨rfl, m, hm'⟩ := hsa
        refine ⟨Sum.inl ⟨⟨d, hd⟩, τ + m * (2 * Real.pi), ⟨by linarith, ?_⟩,
          by rw [(D.periodic_velocity _).int_mul m]; exact hτ0⟩, Subtype.ext (Prod.ext rfl ?_)⟩
        · by_contra hcon
          refine hfr (B d hd - m * (2 * Real.pi)) ⟨?_, ?_⟩ ?_
          · linarith [hB d hd]
          · exact (sub_le_iff_le_add.2 (not_lt.1 hcon)).trans_lt hb'
          · rw [(D.periodic _).sub_int_mul_eq, (hend d hd).2]
            exact hm.mem_crossings _
        · show toIcoMod hpi 0 (τ + m * (2 * Real.pi)) = τ
          rw [← zsmul_eq_mul, toIcoMod_add_zsmul, (toIcoMod_eq_self hpi).2 (by simpa using hτ)]
  have := fun d => (hZfin d).to_subtype
  have := hLfin.to_subtype
  rw [Nat.card_sum, Nat.card_sigma, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hbij
  simp only [Nat.card_coe_set_eq] at hbij
  rw [← hbij, PD.FrontData.totalWeight, hsum]
  simp only [F]
  ring

end PlaneDiagram

end Diagram

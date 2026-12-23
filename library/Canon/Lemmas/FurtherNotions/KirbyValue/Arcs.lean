/-
The arcs into which a cut divides the cores of a straight family of bands.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Outer
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The arcs of a cut

The balls of a cut hide parts of the cores of a straight family of bands; what remains are arcs.
Every arc is drawn by a smooth curve in space, with a smooth vector field along it for the framing.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsArcPoint`: the position, the velocity and the
  framing vector of an arc.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.exists_arc`: the curve of an arc.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.exists_closed_arc`: the curve of a core
  that is visible everywhere.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A function on a closed interval which is locally the restriction of smooth functions is the
restriction of a smooth function. -/
theorem exists_contDiff_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    {P : ℝ → E} (h : ∀ x ∈ Icc a b, ∃ U ∈ 𝓝 x, ∃ f : ℝ → E, ContDiffOn ℝ ∞ f U ∧
      ∀ y ∈ U, y ∈ Icc a b → P y = f y) :
    ∃ F : ℝ → E, ContDiff ℝ ∞ F ∧ EqOn F P (Icc a b) := by
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ) (M := ℝ)
    (t := fun x => {y | x ∈ Icc a b → y = P x}) (fun x => by
      by_cases hx : x ∈ Icc a b
      · simp only [hx, forall_const]
        exact convex_singleton _
      · simp only [hx, false_implies]
        exact convex_univ) (fun x => by
      by_cases hx : x ∈ Icc a b
      · obtain ⟨U, hU, f, hf, hfP⟩ := h x hx
        exact ⟨U, hU, f, hf.contMDiffOn, fun y hy hy' => (hfP y hy hy').symm⟩
      · exact ⟨(Icc a b)ᶜ, isClosed_Icc.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
          fun y hy hy' => absurd hy' hy⟩)
  exact ⟨F, F.contMDiff.contDiff, fun x hx => hF x hx⟩

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {n : ℕ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {i : Fin n} {x : ℝ} {e : Bool} {k : ℝ × ℝ → Space}

/-- An outer lift at a parameter is an outer lift at the next parameters. -/
theorem IsOuterLift.eventually_isOuterLift (h : V.IsOuterLift ρ g i x e k) :
    ∀ᶠ y in side e x, ∀ e', V.IsOuterLift ρ g i y e' k := by
  have hline : Tendsto (fun y : ℝ => ((y, 0) : ℝ × ℝ)) (side e x) (𝓝 (x, 0)) :=
    (show ContinuousAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) x by fun_prop).tendsto.mono_left
      (side_le e x)
  filter_upwards [h.eventually_mem_cut, hline.eventually h.eventually_lift.eventually_nhds]
    with y h1 h2
  exact isOuterLift_of_mem_cut h2 h1

/-- On the side of an outer lift a core is visible. -/
theorem IsOuterLift.eventually_notMem_hidden (h : V.IsOuterLift ρ g i x e k) :
    ∀ᶠ y in side e x, y ∉ V.hidden ρ g i := by
  filter_upwards [h.eventually_mem_cut, h.eventually_isOuterLift] with y h1 h2 h3
  exact h3 _ (h2 e).eventually_lift.self_of_nhds.2 h1

/-- On the side on which it is visible, a core has an outer lift. -/
theorem IsStraight.exists_isOuterLift (hg : V.IsStraight ρ g)
    (h : ∃ᶠ y in side e x, y ∉ V.hidden ρ g i) : ∃ k, V.IsOuterLift ρ g i x e k :=
  (hg.exists_isOuterLift_or i x e).elim (fun ⟨k, hk, _⟩ => ⟨k, hk⟩) fun h' =>
    absurd h' (not_eventually.2 h)

/-- The point of an outer lift at the parameter itself lies outside the open balls of the cut. -/
theorem IsOuterLift.isOuter (hg : V.IsStraight ρ g) (h : V.IsOuterLift ρ g i x e k) :
    V.IsOuter ρ (k (x, 0)) := by
  obtain ⟨k', hk', h'⟩ | h' := hg.exists_isOuterLift_or i x e
  · rwa [(h.eventuallyEq hg.isCut hk').eq_of_nhds]
  · obtain ⟨y, h1, h2⟩ := (h'.and h.eventually_notMem_hidden).exists
    exact absurd h1 h2

/-- A core that is drawn outside the spheres on both sides of a parameter does not meet them
there. -/
theorem IsOuterLift.mem_cut (hg : V.IsStraight ρ g) (h : V.IsOuterLift ρ g i x false k)
    (h' : V.IsOuterLift ρ g i x true k) : k (x, 0) ∈ V.cut ρ := by
  obtain h1 | ⟨φ, hφ, b, v, hv, hkv⟩ := h.isOuter hg
  · exact h1
  obtain ⟨-, -, -, -, -, -, ⟨a, ha, -, ha'⟩, -⟩ := hg.exists_radial_lift hφ hv h.eventually_lift hkv
  obtain ⟨y, hy1, hy2, hy3⟩ := ((ha'.filter_mono (side_le false x)).and
    (h.eventually_mem_cut.and (self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x))).exists
  obtain ⟨z, hz1, hz2, hz3⟩ := ((ha'.filter_mono (side_le true x)).and
    (h'.eventually_mem_cut.and (self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x))).exists
  have hy4 := hy1.1 hy2
  have hz4 := hz1.1 hz2
  have hy5 : x < y := hy3
  have hz5 : z < x := hz3
  have h2 := (pos_iff_pos_of_mul_pos hz4).1 ((pos_iff_pos_of_mul_pos hy4).2 (sub_pos.2 hy5))
  linarith

/-- Where a core is visible, an outer lift is one on both sides. -/
theorem IsOuterLift.of_notMem_hidden (hg : V.IsStraight ρ g) (h : V.IsOuterLift ρ g i x e k)
    (hx : x ∉ V.hidden ρ g i) (e' : Bool) : V.IsOuterLift ρ g i x e' k := by
  obtain ⟨p, hp, hpc⟩ : ∃ p ∈ V.region.trace {g i (x, 0)}, p ∈ V.cut ρ := by
    simpa [hidden] using hx
  obtain ⟨k', rfl, hk'⟩ := Region.exists_lift (hg.isBandGerm.1 i) hp
  have h1 := (isOuterLift_of_mem_cut hk' hpc e).eventuallyEq hg.isCut h
  rw [h1.eq_of_nhds] at hpc
  exact isOuterLift_of_mem_cut h.eventually_lift hpc e'

variable (V ρ g) in
/-- At the parameter `x`, on the side on which an interval with the end `e` lies, the core `i` is
drawn outside the spheres of the cut with position `p`, velocity `τ` and framing vector `ν`. -/
def IsArcPoint (i : Fin n) (x : ℝ) (e : Bool) (p τ ν : Space) : Prop :=
  ∃ k, V.IsOuterLift ρ g i x e k ∧ k (x, 0) = p ∧ fderiv ℝ k (x, 0) (1, 0) = τ ∧
    fderiv ℝ k (x, 0) (0, 1) = ν

/-- The position, the velocity and the framing vector of an arc at a parameter are unique. -/
theorem IsArcPoint.eq (hg : V.IsStraight ρ g) {p p' τ τ' ν ν' : Space}
    (h : V.IsArcPoint ρ g i x e p τ ν) (h' : V.IsArcPoint ρ g i x e p' τ' ν') :
    p = p' ∧ τ = τ' ∧ ν = ν' := by
  obtain ⟨k, hk, rfl, rfl, rfl⟩ := h
  obtain ⟨k', hk', rfl, rfl, rfl⟩ := h'
  have h := hk.eventuallyEq hg.isCut hk'
  rw [h.eq_of_nhds, h.fderiv_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- A function that is locally given by outer lifts has the derivative given by them. -/
theorem hasDerivAt_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ × ℝ → E}
    (hk : DifferentiableAt ℝ k (x, 0)) :
    HasDerivAt (fun y => k (y, 0)) (fderiv ℝ k (x, 0) (1, 0)) x :=
  HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) x hk.hasFDerivAt
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0))

/-- Near a parameter the position and the framing vector of a lift are smooth. -/
theorem exists_contDiffOn_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ × ℝ → E} (hk : ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ k z) :
    ∃ U ∈ 𝓝 x, ContDiffOn ℝ ∞ (fun y : ℝ => (k (y, 0), fderiv ℝ k (y, 0) (0, 1))) U := by
  obtain ⟨O, hOK, hO, hxO⟩ := _root_.eventually_nhds_iff.1 hk
  have hline : ContDiff ℝ ∞ fun y : ℝ => ((y, 0) : ℝ × ℝ) := by fun_prop
  have h1 : ContDiffOn ℝ ∞ k O := fun z hz => (hOK z hz).contDiffWithinAt
  have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ k z (0, 1)) O :=
    (h1.fderiv_of_isOpen hO (m := ∞) le_rfl).clm_apply contDiffOn_const
  exact ⟨_, hline.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hxO),
    (h1.prodMk h2).comp hline.contDiffOn fun _ h => h⟩

/-- **The curve of an arc.**  An interval of parameters at which a core is visible is drawn outside
the spheres of the cut by a smooth curve `F` with a smooth framing `N`. -/
theorem IsStraight.exists_arc (hg : V.IsStraight ρ g) (i : Fin n) {a b : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, x ∉ V.hidden ρ g i) :
    ∃ F N : ℝ → Space, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ N ∧ ∀ x ∈ Icc a b,
      (x < b → V.IsArcPoint ρ g i x false (F x) (deriv F x) (N x)) ∧
      (a < x → V.IsArcPoint ρ g i x true (F x) (deriv F x) (N x)) := by
  -- the lift at every parameter
  have hL : ∀ x, ∃ k, x ∈ Icc a b → V.IsOuterLift ρ g i x (decide (b ≤ x)) k := by
    intro x
    by_cases hx : x ∈ Icc a b
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    suffices h' : ∀ᶠ y in side (decide (b ≤ x)) x, y ∉ V.hidden ρ g i by
      obtain ⟨k, hk⟩ := hg.exists_isOuterLift h'.frequently
      exact ⟨k, fun _ => hk⟩
    rcases hx.2.lt_or_eq with hxb | rfl
    · rw [decide_eq_false hxb.not_ge]
      filter_upwards [(Ioo_mem_nhdsGT hxb : Ioo x b ∈ 𝓝[>] x)] with y hy
      exact h y ⟨hx.1.trans_lt hy.1, hy.2⟩
    · rw [decide_eq_true le_rfl]
      filter_upwards [(Ioo_mem_nhdsLT hab : Ioo a x ∈ 𝓝[<] x)] with y hy
      exact h y hy
  choose K hK' using hL
  have hK : ∀ x ∈ Icc a b, (x < b → V.IsOuterLift ρ g i x false (K x)) ∧
      (a < x → V.IsOuterLift ρ g i x true (K x)) := by
    intro x hx
    have h1 := hK' x hx
    rcases hx.2.lt_or_eq with hxb | rfl
    · refine ⟨fun _ => ?_, fun hxa => h1.of_notMem_hidden hg (h x ⟨hxa, hxb⟩) true⟩
      rwa [decide_eq_false hxb.not_ge] at h1
    · refine ⟨fun h => absurd h (lt_irrefl _), fun _ => ?_⟩
      rwa [decide_eq_true le_rfl] at h1
  -- near a parameter its lift draws the whole arc
  have hnear : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, y ∈ Icc a b → K y =ᶠ[𝓝 (y, 0)] K x := by
    intro x hx
    have h1 : ∀ᶠ y in 𝓝[>] x, y ∈ Icc a b → K y =ᶠ[𝓝 (y, 0)] K x := by
      by_cases hxb : x < b
      · filter_upwards [((hK x hx).1 hxb).eventually_isOuterLift,
          (self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x)] with y h1 h2 h3
        exact ((hK y h3).2 (hx.1.trans_lt h2)).eventuallyEq hg.isCut (h1 true)
      · filter_upwards [(self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x)] with y h2 h3
        exact absurd (lt_of_lt_of_le h2 h3.2) hxb
    have h2 : ∀ᶠ y in 𝓝[<] x, y ∈ Icc a b → K y =ᶠ[𝓝 (y, 0)] K x := by
      by_cases hxa : a < x
      · filter_upwards [((hK x hx).2 hxa).eventually_isOuterLift,
          (self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x)] with y h1 h2 h3
        exact ((hK y h3).1 (lt_of_lt_of_le h2 hx.2)).eventuallyEq hg.isCut (h1 false)
      · filter_upwards [(self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x)] with y h2 h3
        exact absurd (lt_of_le_of_lt h3.1 h2) hxa
    rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup]
    exact ⟨⟨h2, h1⟩, fun _ => EventuallyEq.rfl⟩
  -- the curve and the framing
  have hlift : ∀ x ∈ Icc a b, ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ (K x) z := fun x hx =>
    (hK' x hx).eventually_lift.mono fun _ h => h.1
  obtain ⟨G, hG, hGP⟩ := exists_contDiff_eqOn_Icc (a := a) (b := b)
    (P := fun x => (K x (x, 0), fderiv ℝ (K x) (x, 0) (0, 1))) fun x hx => by
      obtain ⟨U, hU, h1⟩ := exists_contDiffOn_lift (hlift x hx)
      refine ⟨U ∩ {y | y ∈ Icc a b → K y =ᶠ[𝓝 (y, 0)] K x}, inter_mem hU (hnear x hx), _,
        h1.mono inter_subset_left, ?_⟩
      rintro y ⟨-, hy⟩ hy'
      simp only [(hy hy').eq_of_nhds, (hy hy').fderiv_eq]
  have key : ∀ x ∈ Icc a b, K x (x, 0) = (G x).1 ∧
      fderiv ℝ (K x) (x, 0) (1, 0) = deriv (fun x => (G x).1) x ∧
      fderiv ℝ (K x) (x, 0) (0, 1) = (G x).2 := by
    intro x hx
    refine ⟨(congrArg Prod.fst (hGP hx)).symm, ?_, (congrArg Prod.snd (hGP hx)).symm⟩
    have h1 := hasDerivAt_lift ((hlift x hx).self_of_nhds.differentiableAt (by simp))
    have h2 : HasDerivWithinAt (fun y => (G y).1) (fderiv ℝ (K x) (x, 0) (1, 0)) (Icc a b) x := by
      refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (congrArg Prod.fst (hGP hx))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hnear x hx)] with y hy hy'
      exact (congrArg Prod.fst (hGP hy)).trans (hy' hy).eq_of_nhds
    exact (uniqueDiffOn_Icc hab x hx).eq_deriv _ h2
      ((hG.fst.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt)
  refine ⟨fun x => (G x).1, fun x => (G x).2, hG.fst, hG.snd, fun x hx => ⟨fun hxb => ?_,
    fun hxa => ?_⟩⟩
  exacts [⟨K x, (hK x hx).1 hxb, key x hx⟩, ⟨K x, (hK x hx).2 hxa, key x hx⟩]

/-- Outer lifts are carried along by integers. -/
theorem IsOuterLift.comp_sub (hg : V.IsStraight ρ g) (h : V.IsOuterLift ρ g i x e k) (m : ℤ) :
    V.IsOuterLift ρ g i (x + m) e fun z => k (z - ((m : ℝ), 0)) := by
  have h1 : Tendsto (fun z : ℝ × ℝ => z - ((m : ℝ), 0)) (𝓝 (x + m, 0)) (𝓝 (x, 0)) := by
    have : ContinuousAt (fun z : ℝ × ℝ => z - ((m : ℝ), 0)) (x + m, 0) := by fun_prop
    simpa [ContinuousAt] using this
  have hper : ∀ z : ℝ × ℝ, g i (z - ((m : ℝ), 0)) = g i z := by
    intro z
    have h2 : Periodic (fun s => g i (s, z.2)) 1 := fun s => hg.isBandGerm.2.1 i s z.2
    rw [show z - ((m : ℝ), 0) = (z.1 - m * 1, z.2) by ext <;> simp]
    exact h2.sub_int_mul_eq m
  refine ⟨?_, ?_⟩
  · filter_upwards [h1.eventually h.eventually_lift] with z hz
    rw [← hper z]
    exact ⟨hz.1.comp z (by fun_prop), hz.2⟩
  · have h2 : Tendsto (fun y : ℝ => y - m) (side e (x + m)) (side e x) := by
      have h3 : Tendsto (fun y : ℝ => y - m) (𝓝 (x + m)) (𝓝 x) := by
        have : ContinuousAt (fun y : ℝ => y - m) (x + m) := by fun_prop
        simpa [ContinuousAt] using this
      cases e
      · refine tendsto_nhdsWithin_iff.2 ⟨h3.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [(self_mem_nhdsWithin : Ioi (x + m) ∈ 𝓝[>] (x + m))] with y hy
        exact lt_sub_iff_add_lt.2 (mem_Ioi.1 hy)
      · refine tendsto_nhdsWithin_iff.2 ⟨h3.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [(self_mem_nhdsWithin : Iio (x + m) ∈ 𝓝[<] (x + m))] with y hy
        exact sub_lt_iff_lt_add.2 (mem_Iio.1 hy)
    filter_upwards [h2.eventually h.eventually_mem_cut] with y hy
    simpa using hy

/-- A core is drawn in the same way at parameters that differ by an integer. -/
theorem IsArcPoint.add_int (hg : V.IsStraight ρ g) {p τ ν : Space}
    (h : V.IsArcPoint ρ g i x e p τ ν) (m : ℤ) : V.IsArcPoint ρ g i (x + m) e p τ ν := by
  obtain ⟨k, hk, rfl, rfl, rfl⟩ := h
  refine ⟨_, hk.comp_sub hg m, by simp, ?_, ?_⟩ <;>
  · rw [fderiv_comp_sub]
    simp

/-- The parameters at which a core is hidden are periodic. -/
theorem IsStraight.add_int_mem_hidden_iff (hg : V.IsStraight ρ g) (m : ℤ) :
    x + m ∈ V.hidden ρ g i ↔ x ∈ V.hidden ρ g i := by
  have h2 : Periodic (fun s => g i (s, 0)) 1 := fun s => hg.isBandGerm.2.1 i s 0
  have h3 : g i (x + m, 0) = g i (x, 0) := by simpa using h2.int_mul m x
  simp only [hidden, mem_ofPred_eq, h3]

/-- **The curve of a core that is visible everywhere.** -/
theorem IsStraight.exists_closed_arc (hg : V.IsStraight ρ g) (h : V.hidden ρ g i = ∅) :
    ∃ F N : ℝ → Space, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ N ∧ Periodic F 1 ∧ Periodic N 1 ∧
      ∀ x e, V.IsArcPoint ρ g i x e (F x) (deriv F x) (N x) := by
  choose K hK' using fun x => hg.exists_isOuterLift (i := i) (x := x) (e := false)
    (Eventually.of_forall (by simp [h])).frequently
  have hK : ∀ x e, V.IsOuterLift ρ g i x e (K x) := fun x =>
    (hK' x).of_notMem_hidden hg (by simp [h])
  have hnear : ∀ x, ∀ᶠ y in 𝓝 x, K y =ᶠ[𝓝 (y, 0)] K x := by
    intro x
    rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup]
    refine ⟨⟨?_, ?_⟩, EventuallyEq.rfl⟩
    · filter_upwards [(hK x true).eventually_isOuterLift] with y hy
      exact (hK y true).eventuallyEq hg.isCut (hy true)
    · filter_upwards [(hK x false).eventually_isOuterLift] with y hy
      exact (hK y true).eventuallyEq hg.isCut (hy true)
  have hlift : ∀ x, ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ (K x) z := fun x =>
    (hK' x).eventually_lift.mono fun _ h => h.1
  let G : ℝ → Space × Space := fun x => (K x (x, 0), fderiv ℝ (K x) (x, 0) (0, 1))
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun x => by
    obtain ⟨U, hU, h1⟩ := exists_contDiffOn_lift (hlift x)
    refine (h1.contDiffAt hU).congr_of_eventuallyEq ?_
    filter_upwards [hnear x] with y hy
    simp only [G, hy.eq_of_nhds, hy.fderiv_eq]
  have hd : ∀ x, fderiv ℝ (K x) (x, 0) (1, 0) = deriv (fun x => (G x).1) x := by
    intro x
    refine ((hasDerivAt_lift ((hlift x).self_of_nhds.differentiableAt
      (by simp))).congr_of_eventuallyEq ?_).deriv.symm
    filter_upwards [hnear x] with y hy
    exact hy.eq_of_nhds
  have hpoint : ∀ x e, V.IsArcPoint ρ g i x e (G x).1 (deriv (fun x => (G x).1) x) (G x).2 :=
    fun x e => ⟨K x, hK x e, rfl, hd x, rfl⟩
  have hper : ∀ x, (G (x + 1)).1 = (G x).1 ∧ (G (x + 1)).2 = (G x).2 := fun x => by
    have h1 := (hpoint x false).add_int hg 1
    rw [Int.cast_one] at h1
    obtain ⟨h2, -, h3⟩ := (hpoint (x + 1) false).eq hg h1
    exact ⟨h2, h3⟩
  exact ⟨fun x => (G x).1, fun x => (G x).2, hG.fst, hG.snd, fun x => (hper x).1,
    fun x => (hper x).2, hpoint⟩

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end

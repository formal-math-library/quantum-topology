/-
The side of a bicollared surface along paths and the parity of crossings.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Lemmas.InstantonFloer.TransverseSurface
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Homotopy.Lifting

/-!
# Crossings of a bicollared surface

A compact bicollared surface `S` of a Hausdorff space is the level of half a turn of a map to the
circle that runs once around across the collar and is constant off it.  Pulled back along a map of
a simply connected space it has a real lift `Γ`, and `cos (Γ / 2)` is a function that vanishes
exactly over `S`.  Along a path that runs, near each of its meetings with `S`, in a collar line,
this function changes sign at every meeting, so the signs at the two ends give the parity of the
number of meetings.

## Main results

* `GaugeAnalysis.SurfaceParity.neg_one_pow_card_mul_pos`: sign changes count the zeros modulo two.
* `GaugeAnalysis.SurfaceParity.exists_int_eq`: continuous integer values are constant.
* `GaugeAnalysis.SurfaceParity.exists_sideMap`: the map to the circle.
* `GaugeAnalysis.SurfaceParity.exists_side`: the function on a simply connected source.
* `GaugeAnalysis.SurfaceParity.exists_crossings`: the parity of the meetings along a path.
-/

open Set Filter Topology InstantonFloer

noncomputable section

namespace GaugeAnalysis.SurfaceParity

/-- A continuous function with finitely many zeros in the interior of an interval, with a sign
change at each, has at the two ends signs that differ by the parity of the number of zeros. -/
theorem neg_one_pow_card_mul_pos {h : ℝ → ℝ} (hc : Continuous h) {a : ℝ} (Z : Finset ℝ) :
    ∀ b, a < b → (∀ t ∈ Icc a b, h t = 0 ↔ t ∈ Z) → (∀ t ∈ Z, t ∈ Ioo a b) →
      (∀ t ∈ Z, ∀ᶠ ε in 𝓝[>] (0 : ℝ), h (t - ε) * h (t + ε) < 0) →
      0 < (-1 : ℝ) ^ Z.card * (h a * h b) := by
  classical
  -- without a zero the sign is constant
  have base : ∀ x y, x ≤ y → (∀ t ∈ Icc x y, h t ≠ 0) → 0 < h x * h y := by
    intro x y hxy hne
    rcases lt_or_gt_of_ne (hne x (left_mem_Icc.2 hxy)) with hx | hx <;>
      rcases lt_or_gt_of_ne (hne y (right_mem_Icc.2 hxy)) with hy | hy
    · exact mul_pos_of_neg_of_neg hx hy
    · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hxy hc.continuousOn ⟨hx.le, hy.le⟩
      exact absurd h0 (hne t ht)
    · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hxy hc.continuousOn ⟨hy.le, hx.le⟩
      exact absurd h0 (hne t ht)
    · exact mul_pos hx hy
  induction Z using Finset.induction_on_max with
  | empty =>
    intro b hab hz _ _
    simpa using base a b hab.le fun t ht h0 => absurd ((hz t ht).1 h0) (Finset.notMem_empty _)
  | insert z Z hlt ih =>
    intro b hab hz hin hs
    have hzZ : z ∉ Z := fun h => lt_irrefl z (hlt z h)
    obtain ⟨haz, hzb⟩ := hin z (Finset.mem_insert_self _ _)
    have hlow : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a < z - ε ∧ z + ε < b ∧ ∀ t ∈ Z, t < z - ε := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      refine (((continuous_const.sub continuous_id).tendsto' 0 z (by simp)).eventually
        (eventually_gt_nhds haz)).and ((((continuous_const.add continuous_id).tendsto' 0 z
          (by simp)).eventually (eventually_lt_nhds hzb)).and ?_)
      exact (Finset.eventually_all Z).2 fun t ht =>
        ((continuous_const.sub continuous_id).tendsto' 0 z (by simp)).eventually
          (eventually_gt_nhds (hlt t ht))
    obtain ⟨ε, ⟨⟨hε1, hε2, hεZ⟩, hε⟩, hε0⟩ :=
      ((hlow.and (hs z (Finset.mem_insert_self _ _))).and self_mem_nhdsWithin).exists
    have hε0 : (0 : ℝ) < ε := hε0
    have hleft := ih (z - ε) hε1
      (fun t ht => by
        rw [hz t ⟨ht.1, by linarith [ht.2]⟩, Finset.mem_insert]
        exact or_iff_right (by linarith [ht.2]))
      (fun t ht => ⟨(hin t (Finset.mem_insert_of_mem ht)).1, hεZ t ht⟩)
      fun t ht => hs t (Finset.mem_insert_of_mem ht)
    have hright : 0 < h (z + ε) * h b := base _ _ hε2.le fun t ht h0 => by
      rcases Finset.mem_insert.1 ((hz t ⟨by linarith [ht.1], ht.2⟩).1 h0) with rfl | ht'
      · linarith [ht.1]
      · linarith [ht.1, hlt t ht']
    rw [Finset.card_insert_of_notMem hzZ, pow_succ]
    refine pos_of_mul_pos_left (b := -(h (z - ε) * h (z + ε))) ?_ (by linarith)
    calc (0 : ℝ) < ((-1) ^ Z.card * (h a * h (z - ε))) * (h (z + ε) * h b) := mul_pos hleft hright
      _ = _ := by ring

/-- A continuous function on a connected set with integer values is one integer. -/
theorem exists_int_eq {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {D : X → ℝ} (hD : ContinuousOn D s) (hk : MapsTo D s (range fun k : ℤ => (k : ℝ))) :
    ∃ k : ℤ, ∀ x ∈ s, D x = k := by
  have key : ∀ x ∈ D '' s, ∀ y ∈ D '' s, ¬x < y := by
    intro x hx y hy hlt
    obtain ⟨m, rfl⟩ := hk.image_subset hx
    obtain ⟨n, rfl⟩ := hk.image_subset hy
    have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 (Int.cast_lt.1 hlt)
    have hmid : (m : ℝ) + 1 / 2 ∈ Icc (m : ℝ) n := ⟨by linarith, by linarith⟩
    obtain ⟨j, hj⟩ := hk.image_subset ((hs.image D hD).Icc_subset hx hy hmid)
    have hj : (j : ℝ) = (m : ℝ) + 1 / 2 := hj
    have h2 : ((2 * (j - m) : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    norm_cast at h2
    omega
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => absurd hx (notMem_empty x)⟩
  · obtain ⟨k, hk₀⟩ := hk hx₀
    exact ⟨k, fun x hx => (le_antisymm (not_lt.1 (key _ ⟨_, hx₀, rfl⟩ _ ⟨_, hx, rfl⟩))
      (not_lt.1 (key _ ⟨_, hx, rfl⟩ _ ⟨_, hx₀, rfl⟩))).trans hk₀.symm⟩

variable {Y : Type} [TopologicalSpace Y]

/-- A compact bicollared surface of a Hausdorff space is the level of half a turn of a map to the
circle, which reads the height of the collar. -/
theorem exists_sideMap [T2Space Y] {S : Set Y} (hS : IsCompact S) {c : S × ℝ → Y}
    (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) :
    ∃ f : C(Y, Circle), (∀ y, f y = Circle.exp Real.pi ↔ y ∈ S) ∧
      ∀ q, f (c q) = Circle.exp (Real.pi + 2 * Real.arctan q.2) := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let f : Y → Circle :=
    Function.extend c (fun q => Circle.exp (Real.pi + 2 * Real.arctan q.2)) fun _ => 1
  have hin : ∀ q, f (c q) = Circle.exp (Real.pi + 2 * Real.arctan q.2) := fun q =>
    hc.injective.extend_apply _ _ q
  have hout : ∀ y ∉ range c, f y = 1 := fun y hy =>
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hy ⟨q, hq⟩
  have hpi : Circle.exp Real.pi ≠ 1 := fun h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
    have h2 : ((2 * k : ℤ) : ℝ) = 1 := by
      push_cast
      nlinarith [Real.pi_pos]
    norm_cast at h2
    omega
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      rw [← hc.continuousAt_iff]
      have : f ∘ c = fun q => Circle.exp (Real.pi + 2 * Real.arctan q.2) := funext hin
      rw [this]
      exact (Circle.exp.continuous.comp (continuous_const.add
        (continuous_const.mul (Real.continuous_arctan.comp continuous_snd)))).continuousAt
    · rw [ContinuousAt, hout y hy, tendsto_def]
      intro V hV
      have htop : Tendsto (fun s => Circle.exp (Real.pi + 2 * Real.arctan s)) atTop (𝓝 1) := by
        refine (Circle.exp.continuous.tendsto' (2 * Real.pi) 1 Circle.exp_two_pi).comp ?_
        have := (((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2).const_add
          Real.pi)
        rwa [show Real.pi + 2 * (Real.pi / 2) = 2 * Real.pi by ring] at this
      have hbot : Tendsto (fun s => Circle.exp (Real.pi + 2 * Real.arctan s)) atBot (𝓝 1) := by
        refine (Circle.exp.continuous.tendsto' 0 1 Circle.exp_zero).comp ?_
        have := (((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul 2).const_add
          Real.pi)
        rwa [show Real.pi + 2 * (-(Real.pi / 2)) = 0 by ring] at this
      obtain ⟨M, hM⟩ := eventually_atTop.1 (htop.eventually_mem hV)
      obtain ⟨m, hm⟩ := eventually_atBot.1 (hbot.eventually_mem hV)
      have hcl : IsClosed (c '' (univ ×ˢ Icc m M)) :=
        ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
      refine mem_of_superset (hcl.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => hy ⟨q, hq⟩)
        fun z hz => ?_
      by_cases hzc : z ∈ range c
      · obtain ⟨q, rfl⟩ := hzc
        show f (c q) ∈ V
        rw [hin]
        by_cases hq : m ≤ q.2
        · exact hM _ (le_of_not_ge fun hq' => hz ⟨q, ⟨trivial, hq, hq'⟩, rfl⟩)
        · exact hm _ (le_of_not_ge hq)
      · show f z ∈ V
        rw [hout z hzc]
        exact mem_of_mem_nhds hV
  refine ⟨⟨f, hcont⟩, fun y => ⟨fun h => ?_, fun h => ?_⟩, hin⟩
  · by_cases hy : y ∈ range c
    · obtain ⟨⟨x, s⟩, rfl⟩ := hy
      rw [show (⟨f, hcont⟩ : C(Y, Circle)) (c (x, s)) = f (c (x, s)) from rfl, hin] at h
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
      have h1 := Real.arctan_lt_pi_div_two s
      have h2 := Real.neg_pi_div_two_lt_arctan s
      have hk1 : |(k : ℝ)| < ((1 : ℤ) : ℝ) := by
        rw [abs_lt, Int.cast_one]
        constructor <;> nlinarith [Real.pi_pos]
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
      subst hk0
      have hs : Real.arctan s = 0 := by
        simp only [Int.cast_zero, zero_mul, add_zero] at hk
        linarith
      rw [Real.arctan_eq_zero_iff.1 hs, h0]
      exact x.2
    · exact absurd ((hout y hy).symm.trans h).symm hpi
  · show f y = _
    conv_lhs => rw [show y = c (⟨y, h⟩, 0) from (h0 ⟨y, h⟩).symm]
    rw [hin]
    simp

/-- Along a map of a simply connected space the side map has a real lift. -/
theorem exists_side {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(Y, Circle)) (g : C(X, Y)) :
    ∃ Γ : C(X, ℝ), ∀ x, Circle.exp (Γ x) = f (g x) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = f (g x₀) := ⟨_, Circle.exp_arg _⟩
  obtain ⟨Γ, ⟨-, hΓ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (f.comp g) x₀ a ha
  exact ⟨Γ, congrFun hΓ⟩

/-- Half the lift has cosine zero exactly over the half turn. -/
theorem cos_half_eq_zero_iff (a : ℝ) :
    Real.cos (a / 2) = 0 ↔ Circle.exp a = Circle.exp Real.pi := by
  rw [Real.cos_eq_zero_iff, Circle.exp_eq_exp]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, by linarith⟩, fun ⟨k, hk⟩ => ⟨k, by linarith⟩⟩

/-- A full turn more changes the sign of the cosine of the half by the parity of the turns. -/
theorem cos_half_add_int_mul (a : ℝ) (k : ℤ) :
    Real.cos ((a + k * (2 * Real.pi)) / 2) = (-1 : ℝ) ^ k * Real.cos (a / 2) := by
  rw [show (a + k * (2 * Real.pi)) / 2 = a / 2 + k * Real.pi by ring,
    Real.cos_add_int_mul_pi]

variable {S C : Set Y} {F : Finset S} {c : S × ℝ → Y} {f : C(Y, Circle)}

/-- Where a path runs injectively in a collar line across the surface, half the lift changes
sign. -/
theorem eventually_cos_half_neg [T2Space Y] (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x)
    (hC : c ⁻¹' C = (F : Set S) ×ˢ univ) (hf : ∀ q, f (c q) = Circle.exp (Real.pi + 2 * Real.arctan q.2))
    {g : ℝ → Y} (hg : Continuous g) {Γ : ℝ → ℝ} (hΓ : Continuous Γ)
    (hlift : ∀ t, Circle.exp (Γ t) = f (g t)) {t₀ : ℝ} (ht : g t₀ ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (hinj : InjOn g (Icc (t₀ - δ) (t₀ + δ)))
    (hgC : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), g t ∈ C) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.cos (Γ (t₀ - ε) / 2) * Real.cos (Γ (t₀ + ε) / 2) < 0 := by
  classical
  -- near the meeting the path stays in the collar line of the meeting point
  have hx₀ : g t₀ = c (⟨g t₀, ht⟩, 0) := (h0 ⟨g t₀, ht⟩).symm
  have : Nonempty (S × ℝ) := ⟨(⟨g t₀, ht⟩, 0)⟩
  let c' := hc.toOpenPartialHomeomorph c
  have hat : ContinuousAt (fun t => c'.symm (g t)) t₀ :=
    (c'.continuousAt_symm ⟨(⟨g t₀, ht⟩, 0), trivial, hx₀.symm⟩).comp hg.continuousAt
  have hval : c'.symm (g t₀) = (⟨g t₀, ht⟩, 0) :=
    (congrArg c'.symm hx₀).trans (c'.left_inv trivial)
  have hrange : ∀ᶠ t in 𝓝 t₀, g t ∈ range c :=
    hg.continuousAt.preimage_mem_nhds (hc.isOpen_range.mem_nhds ⟨_, hx₀.symm⟩)
  -- the other points of the finite set are avoided
  have hother : ∀ᶠ t in 𝓝 t₀, (c'.symm (g t)).1 ∉ F.erase ⟨g t₀, ht⟩ := by
    have hopen : IsClosed (↑(F.erase ⟨g t₀, ht⟩) : Set S) :=
      (F.erase _).finite_toSet.isClosed
    refine (continuousAt_fst.comp hat).preimage_mem_nhds (hopen.isOpen_compl.mem_nhds ?_)
    show (c'.symm (g t₀)).1 ∉ (↑(F.erase ⟨g t₀, ht⟩) : Set S)
    rw [hval]
    simp
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hrange.and hother)
  let ρ := min δ η / 2
  have hρ : 0 < ρ := half_pos (lt_min hδ hη)
  have hρI : Icc (t₀ - ρ) (t₀ + ρ) ⊆ Icc (t₀ - δ) (t₀ + δ) := by
    have : ρ ≤ δ := by
      have := min_le_left δ η
      simp only [ρ]
      linarith
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hline : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      g t = c (⟨g t₀, ht⟩, (c'.symm (g t)).2) := by
    intro t htI
    obtain ⟨hr, ho⟩ := hball (y := t) (by
      have := min_le_right δ η
      rw [Real.dist_eq, abs_lt]
      constructor <;> simp only [ρ] at htI <;> linarith [htI.1, htI.2])
    have hci : c (c'.symm (g t)) = g t := c'.right_inv (by simpa [c'] using hr)
    have hmem : c'.symm (g t) ∈ c ⁻¹' C := by
      rw [mem_preimage, hci]
      exact hgC t (hρI htI)
    rw [hC] at hmem
    have h1 : (c'.symm (g t)).1 = ⟨g t₀, ht⟩ :=
      by_contra fun h => ho (Finset.mem_erase.2 ⟨h, hmem.1⟩)
    conv_lhs => rw [← hci]
    rw [← h1]
  let σ : ℝ → ℝ := fun t => (c'.symm (g t)).2
  have hσc : ContinuousOn σ (Icc (t₀ - ρ) (t₀ + ρ)) := fun t htI => by
    refine (continuousAt_snd.comp ?_).continuousWithinAt
    refine (c'.continuousAt_symm ?_).comp hg.continuousAt
    exact ⟨_, trivial, (hline t htI).symm⟩
  have hσi : InjOn σ (Icc (t₀ - ρ) (t₀ + ρ)) := fun s hs t htI h =>
    hinj (hρI hs) (hρI htI) (by rw [hline s hs, hline t htI]; exact congrArg (fun u => c (_, u)) h)
  -- there the lift is half a turn plus the height, up to whole turns
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      Γ t = Real.pi + 2 * Real.arctan (σ t) + k * (2 * Real.pi) := by
    let D : ℝ → ℝ := fun t => (Γ t - (Real.pi + 2 * Real.arctan (σ t))) / (2 * Real.pi)
    have hDc : ContinuousOn D (Icc (t₀ - ρ) (t₀ + ρ)) := (hΓ.continuousOn.sub
      (continuousOn_const.add (continuousOn_const.mul
        (Real.continuous_arctan.comp_continuousOn hσc)))).div_const _
    have hDk : MapsTo D (Icc (t₀ - ρ) (t₀ + ρ)) (range fun k : ℤ => (k : ℝ)) := fun t htI => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
        ((hlift t).trans ((congrArg f (hline t htI)).trans (hf _)))
      refine ⟨k, ?_⟩
      simp only [D, σ, hk]
      field_simp
      ring
    obtain ⟨k, hk⟩ := exists_int_eq isPreconnected_Icc hDc hDk
    refine ⟨k, fun t htI => ?_⟩
    have := hk t htI
    simp only [D] at this
    field_simp at this
    linarith
  have hcos : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      Real.cos (Γ t / 2) = -((-1 : ℝ) ^ k * Real.sin (Real.arctan (σ t))) := fun t htI => by
    rw [hk t htI, cos_half_add_int_mul,
      show (Real.pi + 2 * Real.arctan (σ t)) / 2 = Real.arctan (σ t) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two]
    ring
  have hσ0 : σ t₀ = 0 := by simp [σ, hval]
  have hsign : ∀ ε ∈ Ioc 0 ρ, σ (t₀ - ε) * σ (t₀ + ε) < 0 := by
    intro ε hε
    rcases hσc.strictMonoOn_of_injOn_Icc' (by linarith) hσi with hm | hm
    · have h1 := hm ⟨by linarith [hε.2], by linarith [hε.1]⟩ ⟨by linarith, by linarith⟩
        (by linarith [hε.1] : t₀ - ε < t₀)
      have h2 := hm ⟨by linarith, by linarith⟩ ⟨by linarith [hε.1], by linarith [hε.2]⟩
        (by linarith [hε.1] : t₀ < t₀ + ε)
      rw [hσ0] at h1 h2
      exact mul_neg_of_neg_of_pos h1 h2
    · have h1 := hm ⟨by linarith [hε.2], by linarith [hε.1]⟩ ⟨by linarith, by linarith⟩
        (by linarith [hε.1] : t₀ - ε < t₀)
      have h2 := hm ⟨by linarith, by linarith⟩ ⟨by linarith [hε.1], by linarith [hε.2]⟩
        (by linarith [hε.1] : t₀ < t₀ + ε)
      rw [hσ0] at h1 h2
      exact mul_neg_of_pos_of_neg h1 h2
  filter_upwards [Ioc_mem_nhdsGT hρ] with ε hε
  rw [hcos _ ⟨by linarith [hε.2], by linarith [hε.1]⟩, hcos _ ⟨by linarith [hε.1], by linarith [hε.2]⟩,
    Real.sin_arctan, Real.sin_arctan]
  have hk2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num), (Even.add_self k).neg_one_zpow]
  set d₁ := Real.sqrt (1 + σ (t₀ - ε) ^ 2)
  set d₂ := Real.sqrt (1 + σ (t₀ + ε) ^ 2)
  have hd : 0 < d₁ * d₂ := by positivity
  calc -((-1 : ℝ) ^ k * (σ (t₀ - ε) / d₁)) * -((-1 : ℝ) ^ k * (σ (t₀ + ε) / d₂))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (σ (t₀ - ε) * σ (t₀ + ε) / (d₁ * d₂)) := by
        field_simp
    _ < 0 := by
        rw [hk2, one_mul]
        exact div_neg_of_neg_of_pos (hsign ε hε) hd

/-- **The parity of the meetings along a path.**  A path that runs injectively in `C` from and to
points off the surface meets it in finitely many points of the collar lines of `C`, and the parity
of their number is read from the signs of half the lift at the two ends. -/
theorem exists_crossings [T2Space Y] (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x)
    (hC : c ⁻¹' C = (F : Set S) ×ˢ univ) (hfS : ∀ y, f y = Circle.exp Real.pi ↔ y ∈ S)
    (hf : ∀ q, f (c q) = Circle.exp (Real.pi + 2 * Real.arctan q.2))
    {g : ℝ → Y} (hg : Continuous g) {Γ : ℝ → ℝ} (hΓ : Continuous Γ)
    (hlift : ∀ t, Circle.exp (Γ t) = f (g t)) {a b : ℝ} (hab : a < b)
    (ha : g a ∉ S) (hb : g b ∉ S) (hgC : ∀ t ∈ Icc a b, g t ∈ C) (hinj : InjOn g (Ioo a b)) :
    ∃ F' : Finset S, (∀ x : S, x ∈ F' ↔ x ∈ F ∧ (x : Y) ∈ g '' Icc a b) ∧
      0 < (-1 : ℝ) ^ F'.card * (Real.cos (Γ a / 2) * Real.cos (Γ b / 2)) := by
  classical
  have hmem : ∀ x : S, (x : Y) ∈ C → x ∈ F := fun x hx => by
    have h : (x, (0 : ℝ)) ∈ c ⁻¹' C := by rwa [mem_preimage, h0]
    rw [hC] at h
    exact h.1
  have hIoo : ∀ t ∈ Icc a b, g t ∈ S → t ∈ Ioo a b := fun t ht hS =>
    ⟨lt_of_le_of_ne ht.1 fun h => ha (h ▸ hS), lt_of_le_of_ne ht.2 fun h => hb (h ▸ hS)⟩
  let Z : Set ℝ := {t | t ∈ Icc a b ∧ g t ∈ S}
  have hfin : Z.Finite := by
    refine Set.Finite.of_finite_image (f := g) ((F.finite_toSet.image Subtype.val).subset ?_)
      (hinj.mono fun t ht => hIoo t ht.1 ht.2)
    rintro _ ⟨t, ⟨ht, hS⟩, rfl⟩
    exact ⟨⟨g t, hS⟩, hmem ⟨g t, hS⟩ (hgC t ht), rfl⟩
  let F' : Finset S := F.filter fun x : S => (x : Y) ∈ g '' Icc a b
  refine ⟨F', fun x => Finset.mem_filter, ?_⟩
  have hcard : hfin.toFinset.card = F'.card := by
    refine Finset.card_bij (fun t ht => ⟨g t, (hfin.mem_toFinset.1 ht).2⟩)
      (fun t ht => ?_) (fun s hs t ht h => ?_) fun x hx => ?_
    · obtain ⟨hI, hS⟩ := hfin.mem_toFinset.1 ht
      exact Finset.mem_filter.2 ⟨hmem _ (hgC t hI), t, hI, rfl⟩
    · obtain ⟨hsI, hsS⟩ := hfin.mem_toFinset.1 hs
      obtain ⟨htI, htS⟩ := hfin.mem_toFinset.1 ht
      exact hinj (hIoo s hsI hsS) (hIoo t htI htS) (congrArg Subtype.val h)
    · obtain ⟨t, ht, he⟩ := (Finset.mem_filter.1 hx).2
      exact ⟨t, hfin.mem_toFinset.2 ⟨ht, he ▸ x.2⟩, Subtype.ext he⟩
  rw [← hcard]
  refine neg_one_pow_card_mul_pos (Real.continuous_cos.comp (hΓ.div_const 2)) _ b hab
    (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · rw [Function.comp_apply, cos_half_eq_zero_iff, hlift, hfS, hfin.mem_toFinset]
    exact ⟨fun h => ⟨ht, h⟩, And.right⟩
  · exact hIoo t (hfin.mem_toFinset.1 ht).1 (hfin.mem_toFinset.1 ht).2
  · obtain ⟨hI, hS⟩ := hfin.mem_toFinset.1 ht
    obtain ⟨h1, h2⟩ := hIoo t hI hS
    have hsub : Icc (t - min (t - a) (b - t) / 2) (t + min (t - a) (b - t) / 2) ⊆ Ioo a b := by
      intro s hs
      have h3 := min_le_left (t - a) (b - t)
      have h4 := min_le_right (t - a) (b - t)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact eventually_cos_half_neg hc h0 hC hf hg hΓ hlift hS
      (half_pos (lt_min (by linarith) (by linarith))) (hinj.mono hsub)
      fun s hs => hgC s (Ioo_subset_Icc_self (hsub hs))

end GaugeAnalysis.SurfaceParity

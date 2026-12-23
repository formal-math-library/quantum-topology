/-
The loop of an oriented based parametrisation of the standard circle.
-/
import Canon.Lemmas.HQFT.Loop.StdParam
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The class of a parametrisation of the standard circle

The circle `ℝ/ℤ` with a characteristic map `g` that sends `0` to the base point is a circle
X-manifold `HQFT.Model.circleX g hg`.  Every oriented based parametrisation `c` of it draws in
the target a loop of one and the same class, that of the loop `s ↦ g s`.

The parametrisation lifts on `[0, 1]` through the covering `ℝ → ℝ/ℤ` to a path `Γ` of the line
that starts at `0`.  Its end point is an integer, since `c 1 = c 0 = 0`.  It is positive, since
`Γ` increases at `0` and `c` is injective on `[0, 1)`, and it is less than `2` for the second
reason: it is `1`.  The straight-line homotopy from `Γ` to the inclusion of `[0, 1]` then joins
the loop drawn by `c` to the loop of `g`.

## Main statements

* `HQFT.Model.exists_lift_circleParam`: a parametrisation of the standard circle lifts on
  `[0, 1]` to a path of the line from `0` to `1`.
* `HQFT.Model.loopClass_eq_of_circleX`: the class of a parametrisation of the standard circle
  with characteristic map `g` is the class of the loop of `g`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus Bordism.HQFTBridge FundamentalGroup

universe u v

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The coordinate of a differentiable map `f` of the line to the circle `ℝ/ℤ`, read in the chart
of the circle at `f t`, has at `t` the derivative that the manifold derivative of `f` gives. -/
theorem hasDerivAt_L_comp {f : ℝ → Circ} {t : ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) f t) :
    HasDerivAt (fun s => L (base (f t)) (f s))
      ((show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f t) 1 0) t := by
  have h : HasFDerivWithinAt
      (fun s : ℝ => (WithLp.toLp 2 fun _ => L (base (f t)) (f s) : EuclideanSpace ℝ (Fin 1)))
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f t)
      (range 𝓘(ℝ, ℝ)) t :=
    hf.hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  exact ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.comp
    t h).hasDerivAt

/-- A function of a real variable with a positive derivative at `t` takes larger values just to
the right of `t`. -/
theorem eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t)
    (hd : 0 < d) : ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have h1 : ∀ᶠ s in 𝓝[≠] t, 0 < slope f t s :=
    (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hd)
  filter_upwards [nhdsWithin_mono t (fun s (hs : t < s) => hs.ne') h1, self_mem_nhdsWithin]
    with s hs hts
  rw [slope_def_field] at hs
  exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hts)).1 hs)

/-- A continuous function `F` on `[0, 1]` that starts at `0`, ends at an integer, is positive
somewhere in between and takes on `[0, 1)` values that are pairwise distinct modulo `1` ends
at `1`. -/
theorem eq_one_of_injOn_coe {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) (h0 : F 0 = 0) {n : ℤ}
    (h1 : F 1 = n) (hinj : InjOn (fun t => ((F t : ℝ) : Circ)) (Ico 0 1)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hpos : 0 < F t₀) : F 1 = 1 := by
  have hge : (1 : ℤ) ≤ n := by
    by_contra hn
    have hle : F 1 ≤ 0 := by
      rw [h1]
      exact_mod_cast Int.lt_add_one_iff.1 (not_le.1 hn)
    obtain ⟨s₂, hs₂, hv₂⟩ := intermediate_value_Icc ht₀.1.le
      (hF.mono (Icc_subset_Icc_right ht₀.2.le))
      (show F t₀ / 2 ∈ Icc (F 0) (F t₀) from ⟨by rw [h0]; linarith, by linarith⟩)
    obtain ⟨s₁, hs₁, hv₁⟩ := intermediate_value_Icc' ht₀.2.le
      (hF.mono (Icc_subset_Icc_left ht₀.1.le))
      (show F t₀ / 2 ∈ Icc (F 1) (F t₀) from ⟨by linarith, by linarith⟩)
    have h21 : s₂ < t₀ := lt_of_le_of_ne hs₂.2 fun h => by rw [h] at hv₂; linarith
    have h12 : t₀ < s₁ := lt_of_le_of_ne hs₁.1 fun h => by rw [← h] at hv₁; linarith
    have h11 : s₁ < 1 := lt_of_le_of_ne hs₁.2 fun h => by rw [h] at hv₁; linarith
    have h := hinj ⟨hs₂.1, h21.trans (h12.trans h11)⟩ ⟨ht₀.1.le.trans h12.le, h11⟩
      (show ((F s₂ : ℝ) : Circ) = (F s₁ : ℝ) by rw [hv₂, hv₁])
    exact (h21.trans h12).ne h
  have hle : n ≤ (1 : ℤ) := by
    by_contra hn
    have hge2 : (2 : ℝ) ≤ F 1 := by
      rw [h1]
      exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hn)
    obtain ⟨s, hs, hv⟩ := intermediate_value_Icc zero_le_one hF
      (show (1 : ℝ) ∈ Icc (F 0) (F 1) from ⟨by rw [h0]; exact zero_le_one, by linarith⟩)
    have hs0 : s ≠ 0 := fun h => by rw [h, h0] at hv; exact zero_ne_one hv
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h => by rw [h] at hv; linarith
    exact hs0 (hinj ⟨hs.1, hs1⟩ ⟨le_rfl, zero_lt_one⟩
      (show ((F s : ℝ) : Circ) = (F 0 : ℝ) by
        rw [hv, h0, AddCircle.coe_period, AddCircle.coe_zero]))
  rw [h1, le_antisymm hle hge, Int.cast_one]

/-- An oriented based parametrisation `c` of the standard circle `ℝ/ℤ` lifts on `[0, 1]`, through
the quotient map of the line, to a path of the line from `0` to `1`: it goes once around the
circle, in the positive direction. -/
theorem exists_lift_circleParam (g : C(Circ, X)) (hg : g 0 = x)
    (c : (circleX g hg).CircleParam) :
    ∃ Γ : C(unitInterval, ℝ),
      (∀ s : unitInterval, ((Γ s : ℝ) : Circ) = c.toFun s) ∧ Γ 0 = 0 ∧ Γ 1 = 1 := by
  have cov := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  have hc0 : c.toFun 0 = (0 : Circ) := c.basepoint_mem
  obtain ⟨Γ, hΓ, hΓ0⟩ := cov.exists_path_lifts
    (⟨fun s : unitInterval => c.toFun s, c.contMDiff.continuous.comp continuous_subtype_val⟩ :
      C(unitInterval, Circ)) 0
    (show c.toFun ((0 : unitInterval) : ℝ) = ((0 : ℝ) : Circ) by
      rw [Set.Icc.coe_zero, hc0, coe_zero_circ])
  have hΓ' : ∀ s : unitInterval, ((Γ s : ℝ) : Circ) = c.toFun s := fun s => congrFun hΓ s
  refine ⟨Γ, hΓ', hΓ0, ?_⟩
  have hFc : Continuous fun t : ℝ => Γ (projIcc 0 1 zero_le_one t) :=
    Γ.continuous.comp continuous_projIcc
  have hFt : ∀ t ∈ Icc (0 : ℝ) 1,
      ((Γ (projIcc 0 1 zero_le_one t) : ℝ) : Circ) = c.toFun t := fun t ht => by
    rw [hΓ', projIcc_of_mem zero_le_one ht]
  have hF0 : Γ (projIcc 0 1 zero_le_one 0) = 0 := by
    rw [projIcc_left]
    exact hΓ0
  have hF1 : Γ (projIcc 0 1 zero_le_one 1) = Γ 1 := by
    rw [projIcc_right]
    rfl
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Γ (projIcc 0 1 zero_le_one 1) = n := by
    have h : ((Γ (projIcc 0 1 zero_le_one 1) : ℝ) : Circ) = 0 := by
      rw [hFt 1 ⟨zero_le_one, le_rfl⟩, ← hc0, ← c.periodic 0, zero_add]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
    exact ⟨n, by rw [← hn, zsmul_eq_mul, mul_one]⟩
  have hinj : InjOn (fun t : ℝ => ((Γ (projIcc 0 1 zero_le_one t) : ℝ) : Circ)) (Ico 0 1) :=
    fun s hs t ht h => c.injOn hs ht (by
      rw [← hFt s (Ico_subset_Icc_self hs), ← hFt t (Ico_subset_Icc_self ht)]
      exact h)
  obtain ⟨t₀, ht₀, hpos⟩ : ∃ t₀ ∈ Ioo (0 : ℝ) 1, 0 < Γ (projIcc 0 1 zero_le_one t₀) := by
    have hd := hasDerivAt_L_comp ((c.contMDiff 0).mdifferentiableAt (by simp))
    have hdpos : 0 < (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c.toFun 0) 1 0 := by
      have h := c.orientation 0
      change 0 < (((1 : ℤˣ) : ℤ) : ℝ) * _ at h
      simpa using h
    obtain ⟨k, hk⟩ := L_eventually (a := base (c.toFun 0)) (r₀ := 0)
      (by rw [coe_zero_circ, ← hc0]; exact ne_base _)
    have hk' : ∀ᶠ t in 𝓝 (0 : ℝ), L (base (c.toFun 0))
        ((Γ (projIcc 0 1 zero_le_one t) : ℝ) : Circ) = Γ (projIcc 0 1 zero_le_one t) - k := by
      have h := hFc.continuousAt (x := 0)
      rw [ContinuousAt, hF0] at h
      exact h.eventually hk
    have h0k : L (base (c.toFun 0)) (c.toFun 0) = -k := by
      have h := hk'.self_of_nhds
      rw [hFt 0 ⟨le_rfl, zero_le_one⟩, hF0, zero_sub] at h
      exact h
    obtain ⟨t₀, h1, h2, h3, h4⟩ := ((eventually_lt_of_hasDerivAt_pos hd hdpos).and
      ((hk'.filter_mono nhdsWithin_le_nhds).and
        (((eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds).and
          self_mem_nhdsWithin))).exists
    refine ⟨t₀, ⟨h4, h3⟩, ?_⟩
    rw [← hFt t₀ ⟨le_of_lt h4, le_of_lt h3⟩, h2, h0k] at h1
    linarith
  rw [← hF1]
  exact eq_one_of_injOn_coe hFc.continuousOn hF0 hn hinj ht₀ hpos

/-- The loop `s ↦ g (Γ s)` of a path `Γ` of the line from `0` to `1` is homotopic to the loop
`s ↦ g s` of `g`, by the straight-line homotopy from `Γ` to the inclusion of `[0, 1]`. -/
theorem homotopic_stdLoop_of_lift (g : C(Circ, X)) (hg : g 0 = x) (Γ : C(unitInterval, ℝ))
    (h0 : Γ 0 = 0) (h1 : Γ 1 = 1) (γ : Path x x)
    (hγ : ∀ s : unitInterval, γ s = g ((Γ s : ℝ) : Circ)) : γ.Homotopic (stdLoop g hg) := by
  refine ⟨{
    toFun := fun p => g (((1 - (p.1 : ℝ)) * Γ p.2 + (p.1 : ℝ) * (p.2 : ℝ) : ℝ) : Circ)
    continuous_toFun := g.continuous.comp ((AddCircle.continuous_mk' 1).comp (by fun_prop))
    map_zero_left := fun s => ?_
    map_one_left := fun s => ?_
    prop' := fun u s hs => ?_ }⟩
  · show g (((1 - ((0 : unitInterval) : ℝ)) * Γ s + ((0 : unitInterval) : ℝ) * (s : ℝ) : ℝ) :
      Circ) = γ s
    rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, hγ]
  · show g (((1 - ((1 : unitInterval) : ℝ)) * Γ s + ((1 : unitInterval) : ℝ) * (s : ℝ) : ℝ) :
      Circ) = stdLoop g hg s
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, stdLoop_apply]
  · show g (((1 - (u : ℝ)) * Γ s + (u : ℝ) * (s : ℝ) : ℝ) : Circ) = γ s
    rw [hγ]
    rcases hs with rfl | rfl
    · rw [h0, Set.Icc.coe_zero, mul_zero, mul_zero, add_zero]
    · rw [h1, Set.Icc.coe_one, mul_one, mul_one, sub_add_cancel]

/-- Every oriented based parametrisation of the standard circle `ℝ/ℤ` with characteristic map `g`
draws in the target a loop of the class of `s ↦ g s`: the class does not depend on the
parametrisation. -/
theorem loopClass_eq_of_circleX (g : C(Circ, X)) (hg : g 0 = x)
    (c : (circleX g hg).CircleParam) : c.loopClass = Concat.mk (stdLoop g hg) := by
  obtain ⟨Γ, hΓ, hΓ0, hΓ1⟩ := exists_lift_circleParam g hg c
  have hsrc : g ((Γ 0 : ℝ) : Circ) = x := by rw [hΓ0, coe_zero_circ, hg]
  have htgt : g ((Γ 1 : ℝ) : Circ) = x := by rw [hΓ1, AddCircle.coe_period, hg]
  rw [loopClass_eq_mk c
    ⟨⟨fun s => g ((Γ s : ℝ) : Circ),
      g.continuous.comp ((AddCircle.continuous_mk' 1).comp Γ.continuous)⟩, hsrc, htgt⟩
    fun s => congrArg g (hΓ s).symm, mk_eq_mk_iff]
  exact homotopic_stdLoop_of_lift g hg Γ hΓ0 hΓ1 _ fun _ => rfl

end HQFT.Model

end

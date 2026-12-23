/-
Frames over convex sets which are given near each point.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Affine
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Frames over convex sets

Near each point of a convex open set let rotations be given at the points of a dense set, and let
those of neighbouring points differ by smooth factors.  Then there are rotations on the whole set
which differ from all of them by smooth factors: a bundle over a convex set is trivial.  The dense
set consists of the points at which the local group of an orbifold chart acts freely.

## Main definitions

* `FurtherProofs.Orbifold.Official.IsSmoothChange D x T T'`: near `x` the functions differ by a
  smooth factor.
* `FurtherProofs.Orbifold.Official.IsFrameOn D T W V`: rotations which differ on the set `W` by
  smooth factors from those which are given near its points.

## Main results

* `FurtherProofs.Orbifold.Official.exists_smoothFactor`: the smooth factor on an open set.
* `FurtherProofs.Orbifold.Official.exists_isFrameOn`: the rotations on a convex set.
-/

open scoped ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open InstantonWeb.FlatModel (isRotation_one)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {D : Set (Coord n)} {x : Coord n} {T T' T'' : Coord n → End3}

/-- Near `x` the functions `T` and `T'` differ by a smooth factor at the points of `D`. -/
def IsSmoothChange (D : Set (Coord n)) (x : Coord n) (T T' : Coord n → End3) : Prop :=
  ∃ (U : Set (Coord n)) (k : Coord n → End3), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ k U ∧
    ∀ y ∈ U ∩ D, k y * T y = T' y

theorem IsSmoothChange.refl (D : Set (Coord n)) (x : Coord n) (T : Coord n → End3) :
    IsSmoothChange D x T T :=
  ⟨univ, 1, isOpen_univ, mem_univ x, contDiffOn_const, fun _ _ => one_mul _⟩

theorem IsSmoothChange.trans (h : IsSmoothChange D x T T') (h' : IsSmoothChange D x T' T'') :
    IsSmoothChange D x T T'' := by
  obtain ⟨U, k, hU, hx, hk, h⟩ := h
  obtain ⟨U', k', hU', hx', hk', h'⟩ := h'
  exact ⟨U ∩ U', k' * k, hU.inter hU', ⟨hx, hx'⟩, (hk'.mono inter_subset_right).mul
    (hk.mono inter_subset_left), fun y hy => by
      rw [Pi.mul_apply, mul_assoc, h y ⟨hy.1.1, hy.2⟩, h' y ⟨hy.1.2, hy.2⟩]⟩

variable (hT : ∀ y, IsRotation (T y)) (hT' : ∀ y, IsRotation (T' y))
include hT hT'

private theorem isRotation_of_mul_eq {k : End3} {y : Coord n} (h : k * T y = T' y) :
    IsRotation k := by
  have h1 : k = T' y * star (T y) := by
    rw [← h, mul_assoc, mul_star_of_isRotation (hT y), mul_one]
  exact h1 ▸ isRotation_mul (hT' y) (isRotation_star (hT y))

theorem IsSmoothChange.symm (h : IsSmoothChange D x T T') : IsSmoothChange D x T' T := by
  obtain ⟨U, k, hU, hx, hk, h⟩ := h
  refine ⟨U, fun y => star (k y), hU, hx, BifoldConnection.contDiff_star.comp_contDiffOn hk,
    fun y hy => ?_⟩
  rw [← h y hy, ← mul_assoc, (isRotation_of_mul_eq hT hT' (h y hy)).1, one_mul]

/-- **The factor on an open set**, if the functions differ by smooth factors near its points. -/
theorem exists_smoothFactor (hD : Dense D) {W : Set (Coord n)} (hW : IsOpen W)
    (h : ∀ x ∈ W, IsSmoothChange D x T T') : ∃ k : Coord n → End3, ContDiffOn ℝ ∞ k W ∧
      (∀ y, IsRotation (k y)) ∧ ∀ y ∈ W ∩ D, k y * T y = T' y := by
  classical
  choose! U k hU hx hk he using h
  let K (y : Coord n) : End3 := if y ∈ W then k y y else 1
  have hKk {x y} (hxW : x ∈ W) (hy : y ∈ W) (hyU : y ∈ U x) : K y = k x y := by
    have h1 : EqOn (k y) (k x) (U y ∩ U x) := by
      refine EqOn.of_subset_closure (s := U y ∩ U x ∩ D) (fun z hz => ?_)
        ((hk y hy).continuousOn.mono inter_subset_left)
        ((hk x hxW).continuousOn.mono inter_subset_right) inter_subset_left
        (hD.open_subset_closure_inter ((hU y hy).inter (hU x hxW)))
      have h2 := (he y hy z ⟨hz.1.1, hz.2⟩).trans (he x hxW z ⟨hz.1.2, hz.2⟩).symm
      have h3 := congrArg (· * star (T z)) h2
      simpa only [mul_assoc, mul_star_of_isRotation (hT z), mul_one] using h3
    exact (if_pos hy).trans (h1 ⟨hx y hy, hyU⟩)
  have hK : ContDiffOn ℝ ∞ K W := fun x hxW => by
    refine (((hk x hxW).contDiffAt ((hU x hxW).mem_nhds (hx x hxW))).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [hW.mem_nhds hxW, (hU x hxW).mem_nhds (hx x hxW)] with y hy hyU
      using hKk hxW hy hyU
  have hKT {y} (hy : y ∈ W ∩ D) : K y * T y = T' y := by
    rw [hKk hy.1 hy.1 (hx y hy.1)]
    exact he y hy.1 y ⟨hx y hy.1, hy.2⟩
  refine ⟨K, hK, fun y => ?_, fun y => hKT⟩
  by_cases hy : y ∈ W
  · have h1 (z) (hz : z ∈ W ∩ D) : IsRotation (K z) := isRotation_of_mul_eq hT hT' (hKT hz)
    have h2 := hD.open_subset_closure_inter hW
    exact ⟨EqOn.of_subset_closure (fun z hz => (h1 z hz).1)
      ((BifoldConnection.contDiff_star.continuous.comp_continuousOn hK.continuousOn).mul
        hK.continuousOn) continuousOn_const inter_subset_left h2 hy,
      EqOn.of_subset_closure (fun z hz => (h1 z hz).2)
        (ContinuousLinearMap.continuous_det.comp_continuousOn hK.continuousOn) continuousOn_const
          inter_subset_left h2 hy⟩
  · rw [show K y = 1 from if_neg hy]
    exact isRotation_one

omit hT hT'

/-- The function `V` differs near the points of `W` by smooth factors from those which are given
there. -/
def IsFrameOn (D : Set (Coord n)) (T : Coord n → Coord n → End3) (W : Set (Coord n))
    (V : Coord n → End3) : Prop :=
  (∀ y, IsRotation (V y)) ∧ ∀ x ∈ W, IsSmoothChange D x (T x) V

variable {Ω W W₁ W₂ : Set (Coord n)} {T : Coord n → Coord n → End3} {V₁ V₂ : Coord n → End3}

/-- **Frames on two open sets** agree where a smooth map to the intersection is the identity, after
a change of the second one. -/
theorem IsFrameOn.exists_eqOn (hD : Dense D) (hT : ∀ x y, IsRotation (T x y)) (hW₁ : IsOpen W₁)
    (hW₂ : IsOpen W₂) (h₁ : IsFrameOn D T W₁ V₁) (h₂ : IsFrameOn D T W₂ V₂) {ρ : Coord n → Coord n}
    (hρ : ContDiffOn ℝ ∞ ρ W₂) (hm : MapsTo ρ W₂ (W₁ ∩ W₂)) :
    ∃ V, IsFrameOn D T W₂ V ∧ ∀ y ∈ W₁ ∩ W₂ ∩ D, ρ y = y → V y = V₁ y := by
  obtain ⟨k, hk, hk', he⟩ := exists_smoothFactor h₂.1 h₁.1 hD (hW₁.inter hW₂) fun x hx =>
    ((h₂.2 x hx.2).symm (hT x) h₂.1).trans (h₁.2 x hx.1)
  refine ⟨fun y => k (ρ y) * V₂ y, ⟨fun y => isRotation_mul (hk' _) (h₂.1 y), fun x hx =>
    (h₂.2 x hx).trans ⟨W₂, k ∘ ρ, hW₂, hx, hk.comp hρ hm, fun _ _ => rfl⟩⟩, fun y hy h => ?_⟩
  show k (ρ y) * V₂ y = V₁ y
  rw [h, he y hy]

/-- Functions which agree near a point. -/
private theorem IsSmoothChange.of_eqOn {V V' : Coord n → End3} (hW : IsOpen W) (hx : x ∈ W)
    (h : ∀ y ∈ W ∩ D, V y = V' y) : IsSmoothChange D x V V' :=
  ⟨W, 1, hW, hx, contDiffOn_const, fun y hy => (one_mul _).trans (h y hy)⟩

private theorem IsFrameOn.mono (h : IsFrameOn D T W₂ V₁) (h' : W₁ ⊆ W₂) : IsFrameOn D T W₁ V₁ :=
  ⟨h.1, fun x hx => h.2 x (h' hx)⟩

/-- A smooth function of one variable which is one up to `c` and zero from `d` on. -/
private theorem exists_cutoff {c d : ℝ} (hcd : c < d) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ t, θ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ c, θ t = 1) ∧ ∀ t, d ≤ t → θ t = 0 := by
  have h0 := sub_pos.2 hcd
  refine ⟨fun t => Real.smoothTransition ((d - t) / (d - c)),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t ht => Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (by linarith)),
    fun t ht => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      h0.le)⟩

/-- **Gluing**: frames on the two parts of a convex set where a coordinate is small and large. -/
private theorem exists_isFrameOn_of_halves (hD : Dense D) (hT : ∀ x y, IsRotation (T x y))
    (hW : IsOpen W) (hc : Convex ℝ W) (j : Fin n) {a b : ℝ} (hab : a < b)
    (h₁ : ∃ V, IsFrameOn D T (W ∩ {y | y j < b}) V)
    (h₂ : ∃ V, IsFrameOn D T (W ∩ {y | a < y j}) V) : ∃ V, IsFrameOn D T W V := by
  have hj : Continuous fun y : Coord n => y j := by fun_prop
  by_cases hx : ∃ x ∈ W, x j ≤ a
  swap
  · push Not at hx
    exact h₂.imp fun V hV => hV.mono fun y hy => ⟨hy, hx y hy⟩
  by_cases hy : ∃ y ∈ W, b ≤ y j
  swap
  · push Not at hy
    exact h₁.imp fun V hV => hV.mono fun y h => ⟨h, hy y h⟩
  obtain ⟨⟨x, hxW, hx⟩, y, hyW, hy⟩ := And.intro hx hy
  obtain ⟨p, hpW, hp⟩ := hc.isPreconnected.intermediate_value hxW hyW hj.continuousOn
    (show (a + b) / 2 ∈ Icc (x j) (y j) from ⟨by linarith, by linarith⟩)
  obtain ⟨V₁, hV₁⟩ := h₁
  obtain ⟨V₂, hV₂⟩ := h₂
  obtain ⟨θ, hθ, hθ01, hθ1, hθ0⟩ := exists_cutoff (c := (2 * a + b) / 3) (d := (a + 2 * b) / 3)
    (by linarith)
  have hW₁ : IsOpen (W ∩ {y | y j < b}) := hW.inter (isOpen_lt hj continuous_const)
  have hW₂ : IsOpen (W ∩ {y | a < y j}) := hW.inter (isOpen_lt continuous_const hj)
  obtain ⟨V, hV, hVV₁⟩ := hV₁.exists_eqOn hD hT hW₁ hW₂ hV₂
    (ρ := fun y => p + θ (y j) • (y - p)) (by fun_prop) (by
      rintro y ⟨hy, hya⟩
      have h1 : (p + θ (y j) • (y - p)) j = p j + θ (y j) * (y j - p j) := by simp
      have hp : p j = (a + b) / 2 := hp
      have hya : a < y j := hya
      refine ⟨⟨hc.add_smul_sub_mem hpW hy (hθ01 _), ?_⟩, hc.add_smul_sub_mem hpW hy (hθ01 _), ?_⟩
      · show (p + θ (y j) • (y - p)) j < b
        rw [h1]
        rcases le_or_gt ((a + 2 * b) / 3) (y j) with h | h
        · rw [hθ0 _ h]
          linarith
        · exact (convex_Iio b).add_smul_sub_mem (show p j < b by linarith)
            (show y j < b by linarith) (hθ01 _)
      · show a < (p + θ (y j) • (y - p)) j
        rw [h1]
        exact (convex_Ioi a).add_smul_sub_mem (show a < p j by linarith) hya (hθ01 _))
  classical
  refine ⟨fun y => if y j < (2 * a + b) / 3 then V₁ y else V y, fun y => ?_, fun x hx => ?_⟩
  · beta_reduce
    split_ifs
    exacts [hV₁.1 y, hV.1 y]
  · rcases lt_or_ge (x j) ((2 * a + b) / 3) with h | h
    · refine (hV₁.2 x ⟨hx, show x j < b by linarith⟩).trans (.of_eqOn
        (isOpen_lt hj continuous_const) h fun y hy => (if_pos hy.1).symm)
    · refine (hV.2 x ⟨hx, show a < x j by linarith⟩).trans (.of_eqOn hW₂
        ⟨hx, show a < x j by linarith⟩ fun y hy => ?_)
      split_ifs with h1
      · refine hVV₁ y ⟨⟨⟨hy.1.1, show y j < b by linarith⟩, hy.1⟩, hy.2⟩ ?_
        beta_reduce
        rw [hθ1 _ h1.le, one_smul, add_sub_cancel]
      · rfl

/-- **Frames on bounded convex sets**, away from the boundary. -/
theorem exists_isFrameOn_of_isCompact (hD : Dense D) (hT : ∀ x y, IsRotation (T x y))
    (h : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, IsSmoothChange D y (T x) (T y)) (hW : IsOpen W) (hc : Convex ℝ W)
    {K : Set (Coord n)} (hK : IsCompact K) (hWK : W ⊆ K) (hKΩ : K ⊆ Ω) :
    ∃ V, IsFrameOn D T W V := by
  -- small sets
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε > 0, ∀ W' ⊆ W, (∀ k, ∀ y ∈ W', ∀ z ∈ W', y k < z k + ε) →
      ∃ V, IsFrameOn D T W' V := by
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (ι := K) hK
      (c := fun x => interior {y | IsSmoothChange D y (T x) (T y)}) (fun _ => isOpen_interior)
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (h x (hKΩ hx))⟩
    obtain ⟨ε, hε, hδε⟩ := Metric.uniformContinuous_iff.1 ((EuclideanSpace.equiv (Fin n) ℝ).symm :
      (Fin n → ℝ) →L[ℝ] Coord n).uniformContinuous δ hδ
    refine ⟨ε, hε, fun W' hW' hv => ?_⟩
    rcases W'.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨1, fun _ => isRotation_one, fun x hx => hx.elim⟩
    obtain ⟨x, hx⟩ := hball p (hWK (hW' hp))
    refine ⟨T x, hT x, fun y hy => (interior_subset (hx ?_)).symm (hT x) (hT y)⟩
    refine hδε (a := ⇑y) (b := ⇑p) ((dist_pi_lt_iff hε).2 fun k => abs_lt.2 ⟨?_, ?_⟩)
    exacts [by linarith [hv k p hp y hy], by linarith [hv k y hy p hp]]
  -- wide sets
  have key (s : Finset (Fin n)) : ∀ W' ⊆ W, IsOpen W' → Convex ℝ W' →
      (∀ k ∉ s, ∀ y ∈ W', ∀ z ∈ W', y k < z k + ε) → ∃ V, IsFrameOn D T W' V := by
    induction s using Finset.induction_on with
    | empty => exact fun W' hW' _ _ hv => hsmall W' hW' fun k => hv k (Finset.notMem_empty k)
    | insert j s hj ih =>
      intro W' hW' ho hc' hv
      have hj' : Continuous fun y : Coord n => y j := by fun_prop
      have hl : IsLinearMap ℝ fun y : Coord n => y j := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      have h0 : ∀ W'' ⊆ W', IsOpen W'' → Convex ℝ W'' →
          (∀ y ∈ W'', ∀ z ∈ W'', y j < z j + ε) → ∃ V, IsFrameOn D T W'' V := by
        refine fun W'' h1 h2 h3 h4 => ih W'' (h1.trans hW') h2 h3 fun k hk y hy z hz => ?_
        rcases eq_or_ne k j with rfl | hkj
        exacts [h4 y hy z hz, hv k (by simp [hk, hkj]) y (h1 hy) z (h1 hz)]
      have hN (N : ℕ) : ∀ c, ∀ W'' ⊆ W', IsOpen W'' → Convex ℝ W'' →
          (∀ y ∈ W'', c < y j ∧ y j < c + (N + 2) * (ε / 3)) → ∃ V, IsFrameOn D T W'' V := by
        induction N with
        | zero =>
          refine fun c W'' h1 h2 h3 hc => h0 W'' h1 h2 h3 fun y hy z hz => ?_
          have h4 := (hc y hy).2
          have h5 := (hc z hz).1
          norm_num at h4
          linarith
        | succ N ihN =>
          intro c W'' h1 h2 h3 hc
          push_cast at hc
          refine exists_isFrameOn_of_halves hD hT h2 h3 j (a := c + (N + 1) * (ε / 3))
            (b := c + (N + 2) * (ε / 3)) (by linarith) ?_ ?_
          · exact ihN c _ (inter_subset_left.trans h1) (h2.inter (isOpen_lt hj' continuous_const))
              (h3.inter (convex_halfSpace_lt hl _)) fun y hy => ⟨(hc y hy.1).1, hy.2⟩
          · refine h0 _ (inter_subset_left.trans h1) (h2.inter (isOpen_lt continuous_const hj'))
              (h3.inter (convex_halfSpace_gt hl _)) fun y hy z hz => ?_
            have h4 := (hc y hy.1).2
            have h5 : c + (N + 1) * (ε / 3) < z j := hz.2
            linarith
      obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
      obtain ⟨N, hN'⟩ := exists_nat_gt ((2 * R + 2) / (ε / 3))
      rw [div_lt_iff₀ (by positivity)] at hN'
      refine hN N (-R - 1) W' subset_rfl ho hc' fun y hy => ?_
      have h1 := abs_le.1 ((PiLp.norm_apply_le y j).trans (hR y (hWK (hW' hy))))
      constructor <;> linarith
  exact key Finset.univ W subset_rfl hW hc fun k hk => absurd (Finset.mem_univ k) hk

/-- An open convex set is the union of a sequence of bounded ones. -/
private theorem exists_exhaustion (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hx : x ∈ Ω) :
    ∃ W K : ℕ → Set (Coord n), (∀ m, IsOpen (W m) ∧ Convex ℝ (W m) ∧ x ∈ W m) ∧
      (∀ m, IsCompact (K m) ∧ W m ⊆ K m ∧ K m ⊆ W (m + 1) ∧ K m ⊆ Ω) ∧ ∀ y ∈ Ω, ∃ m, y ∈ W m := by
  let f (s : ℝ) : Coord n →ᵃ[ℝ] Coord n := AffineMap.homothety x s
  have hf (s) : Continuous (f s) := AffineMap.homothety_continuous x s
  have h0 {s t : ℝ} (ht : 0 ≤ t) (hts : t < s) {y : Coord n} (hy : f s y ∈ closure Ω) :
      f t y ∈ Ω := by
    have h1 := hc.add_smul_sub_mem_interior' hy (hΩ.interior_eq.symm ▸ hx) (t := 1 - t / s)
      ⟨sub_pos.2 ((div_lt_one (ht.trans_lt hts)).2 hts), by
        linarith [div_nonneg ht (ht.trans hts.le)]⟩
    rw [hΩ.interior_eq] at h1
    convert h1 using 1
    have h2 : s ≠ 0 := (ht.trans_lt hts).ne'
    simp only [f, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    match_scalars <;> field_simp <;> ring
  have hs (m : ℕ) : 1 + 1 / ((m + 1 : ℕ) + 1 : ℝ) < 1 + 1 / ((m : ℝ) + 1) := by
    push_cast
    gcongr
    linarith
  refine ⟨fun m => f (1 + 1 / ((m : ℝ) + 1)) ⁻¹' Ω ∩ Metric.ball x (m + 1),
    fun m => f (1 + 1 / ((m : ℝ) + 1)) ⁻¹' closure Ω ∩ Metric.closedBall x (m + 1),
    fun m => ⟨(hΩ.preimage (hf _)).inter Metric.isOpen_ball,
      (hc.affine_preimage _).inter (convex_ball _ _), by simpa [f] using hx,
      Metric.mem_ball_self (by positivity)⟩,
    fun m => ⟨(isCompact_closedBall _ _).inter_left (isClosed_closure.preimage (hf _)),
      fun y hy => ⟨subset_closure hy.1, Metric.ball_subset_closedBall hy.2⟩,
      fun y hy => ⟨h0 (by positivity) (hs m) hy.1, Metric.closedBall_subset_ball (by simp) hy.2⟩,
      fun y hy => ?_⟩, fun y hy => ?_⟩
  · simpa [f] using h0 zero_le_one (lt_add_of_pos_right 1 (by positivity)) hy.1
  · have h1 : Tendsto (fun m : ℕ => f (1 + 1 / ((m : ℝ) + 1)) y) atTop (𝓝 y) := by
      have h2 : Continuous fun s => f s y := by
        simp only [f, AffineMap.homothety_apply]
        fun_prop
      simpa [f, Function.comp_def] using
        (h2.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ))
    obtain ⟨m, hm, hm'⟩ := ((h1.eventually_mem (hΩ.mem_nhds hy)).and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop (dist y x))).exists
    exact ⟨m, hm, by simpa using hm'.trans (lt_add_one _)⟩

/-- **Frames over convex sets** which are given near each point. -/
theorem exists_isFrameOn (hD : Dense D) (hT : ∀ x y, IsRotation (T x y))
    (h : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, IsSmoothChange D y (T x) (T y)) (hΩ : IsOpen Ω)
    (hc : Convex ℝ Ω) : ∃ V, IsFrameOn D T Ω V := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨1, fun _ => isRotation_one, fun x hx => hx.elim⟩
  obtain ⟨W, K, hW, hK, hΩW⟩ := exists_exhaustion hΩ hc hp
  have hWW (m) : W m ⊆ W (m + 1) := (hK m).2.1.trans (hK m).2.2.1
  have hfr (m) : ∃ V, IsFrameOn D T (W m) V := exists_isFrameOn_of_isCompact hD hT h (hW m).1
    (hW m).2.1 (hK m).1 (hK m).2.1 (hK m).2.2.2
  have step (m) (F : {V // IsFrameOn D T (W (m + 1)) V}) :
      ∃ F' : {V // IsFrameOn D T (W (m + 1 + 1)) V}, ∀ y ∈ W m ∩ D, F'.1 y = F.1 y := by
    obtain ⟨V', hV'⟩ := hfr (m + 1 + 1)
    obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
      (modelWithCornersSelf ℝ (Coord n)) (hW (m + 1)).1.isClosed_compl (hK m).1.isClosed
      (disjoint_compl_left_iff_subset.2 (hK m).2.2.1)
    obtain ⟨V, hV, he⟩ := F.2.exists_eqOn hD hT (hW _).1 (hW _).1 hV'
      (ρ := fun y => p + θ y • (y - p)) (by
        have := θ.contMDiff.contDiff
        fun_prop) fun y _ => by
        have h1 : p + θ y • (y - p) ∈ W (m + 1) := by
          by_cases hy : y ∈ W (m + 1)
          · exact (hW _).2.1.add_smul_sub_mem (hW _).2.2 hy (hθ y)
          · simpa [hθ0 hy] using (hW (m + 1)).2.2
        exact ⟨h1, hWW _ h1⟩
    refine ⟨⟨V, hV⟩, fun y hy => he y ⟨⟨hWW _ hy.1, hWW _ (hWW _ hy.1)⟩, hy.2⟩ ?_⟩
    simp [hθ1 ((hK m).2.1 hy.1)]
  choose next hnext using step
  obtain ⟨V₀, hV₀⟩ := hfr 1
  let F (m : ℕ) : {V // IsFrameOn D T (W (m + 1)) V} := Nat.rec ⟨V₀, hV₀⟩ next m
  have hF {m k} (hmk : m ≤ k) : ∀ y ∈ W m ∩ D, (F k).1 y = (F m).1 y := by
    induction k, hmk using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k hk ih =>
      exact fun y hy =>
        (hnext k (F k) y ⟨monotone_nat_of_le_succ hWW hk hy.1, hy.2⟩).trans (ih y hy)
  classical
  refine ⟨fun y => if h : ∃ m, y ∈ W m then (F (Nat.find h)).1 y else 1, fun y => ?_,
    fun x hx => ?_⟩
  · beta_reduce
    split_ifs
    exacts [(F _).2.1 y, isRotation_one]
  · obtain ⟨m, hm⟩ := hΩW x hx
    refine ((F m).2.2 x (hWW m hm)).trans (.of_eqOn (hW m).1 hm fun y hy => ?_)
    have h1 : ∃ m, y ∈ W m := ⟨m, hy.1⟩
    rw [dif_pos h1]
    exact hF (Nat.find_min' h1 hy.1) y ⟨Nat.find_spec h1, hy.2⟩

end FurtherProofs.Orbifold.Official

import Canon.Lemmas.LatticeConjectures.Skein.Loop.PlanarWord
import Canon.Lemmas.RibbonGraph.OpenCube
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Critical points at different heights

In a planar diagram with at most one critical point of the height on each ribbon, critical points
at the same height are moved to different heights by lifting a small ball round each of them by a
small amount of its own. The second derivatives of the height at these points stay the same, so a
diagram with minima alone, or with maxima alone, stays one.

## Main results

* `LatticeConjectures.Skein.exists_isotopicB_distinct_heights`: the moved diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- Space lifted by `a` times the function `g`. -/
def heightShift (g : ℝ × ℝ × ℝ → ℝ) (a : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 + a * g p)

variable {g : ℝ × ℝ × ℝ → ℝ}

/-- Lifting is smooth in the amount and the point together. -/
theorem contDiff_heightShift (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => heightShift g z.1 z.2 :=
  contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
    (contDiff_snd.snd.snd.add (contDiff_fst.mul (hg.comp contDiff_snd))))

/-- The derivative of lifting. -/
theorem fderiv_heightShift (hg : ContDiff ℝ ∞ g) (a : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (heightShift g a) p v = (v.1, v.2.1, v.2.2 + a * fderiv ℝ g p v) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2 + a * g q)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        a • fderiv ℝ g p) p :=
    (hasFDerivAt_snd.comp p hasFDerivAt_snd).add
      (((hg.differentiable (by simp)) p).hasFDerivAt.const_mul a)
  have h' : HasFDerivAt (heightShift g a) _ p :=
    HasFDerivAt.prodMk hasFDerivAt_fst
      (HasFDerivAt.prodMk (hasFDerivAt_fst.comp p hasFDerivAt_snd) h)
  rw [h'.fderiv]
  rfl

/-- A small lift is injective. -/
theorem injective_heightShift {K : NNReal} (hK : LipschitzWith K g) {a : ℝ}
    (ha : |a| * K < 1) : Function.Injective (heightShift g a) := by
  intro p q h
  simp only [heightShift, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hd : dist p q = |p.2.2 - q.2.2| := by
    obtain ⟨x, y, z⟩ := p
    obtain ⟨x', y', z'⟩ := q
    simp only at h1 h2
    subst h1 h2
    simp [Prod.dist_eq, Real.dist_eq]
  have h4 : |p.2.2 - q.2.2| ≤ |a| * K * |p.2.2 - q.2.2| := by
    have e : p.2.2 - q.2.2 = -(a * (g p - g q)) := by linarith
    calc |p.2.2 - q.2.2| = |a| * |g p - g q| := by rw [e, abs_neg, abs_mul]
      _ ≤ |a| * (K * dist p q) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
          simpa [Real.dist_eq] using hK.dist_le_mul p q
      _ = |a| * K * |p.2.2 - q.2.2| := by rw [hd]; ring
  have h5 : |p.2.2 - q.2.2| = 0 := by nlinarith [abs_nonneg (p.2.2 - q.2.2)]
  exact Prod.ext h1 (Prod.ext h2 (sub_eq_zero.1 (abs_eq_zero.1 h5)))

/-- The derivative of a small lift is injective. -/
theorem injective_fderiv_heightShift (hg : ContDiff ℝ ∞ g) {K : NNReal} (hK : LipschitzWith K g)
    {a : ℝ} (ha : |a| * K < 1) (p : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (heightShift g a) p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_heightShift hg] at hv
  simp only [Prod.mk_eq_zero] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  have hn : ‖v‖ = |v.2.2| := by
    obtain ⟨x, y, z⟩ := v
    simp only at h1 h2
    subst h1 h2
    simp [Prod.norm_def]
  have h4 : |v.2.2| ≤ |a| * K * |v.2.2| := by
    have e : v.2.2 = -(a * fderiv ℝ g p v) := by linarith
    calc |v.2.2| = |a| * ‖fderiv ℝ g p v‖ := by
          rw [e, abs_neg, abs_mul, Real.norm_eq_abs]
      _ ≤ |a| * (K * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (((fderiv ℝ g p).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg v)))
            (abs_nonneg a)
      _ = |a| * K * |v.2.2| := by rw [hn]; ring
  have h5 : |v.2.2| = 0 := by nlinarith [abs_nonneg v.2.2]
  exact Prod.ext h1 (Prod.ext h2 (abs_eq_zero.1 h5))

/-- Finitely many points of the open cube carry given values of a smooth function that is constant
near each of them and vanishes outside the cube and near its bottom and top. -/
theorem exists_locallyConstant_cutoff {ι : Type*} [Fintype ι] {p : ι → ℝ × ℝ × ℝ}
    (hp : Function.Injective p) (hmem : ∀ r, p r ∈ openCube) (c : ι → ℝ) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ r, ∀ᶠ q in 𝓝 (p r), g q = c r) ∧ (∀ q ∉ openCube, g q = 0) ∧
      ∃ δ > (0 : ℝ), ∀ q : ℝ × ℝ × ℝ, (q.2.2 ≤ δ ∨ 1 - δ ≤ q.2.2) → g q = 0 := by
  classical
  have h1 : ∀ r : ι, ∀ᶠ ρ in 𝓝 (0 : ℝ), Metric.closedBall (p r) ρ ⊆ openCube := fun r => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 RibbonGraphB.isOpen_openCube _ (hmem r)
    filter_upwards [Iio_mem_nhds hδ] with ρ hρ
    exact (Metric.closedBall_subset_ball hρ).trans hsub
  have h2 : ∀ q : ι × ι, ∀ᶠ ρ in 𝓝 (0 : ℝ), q.1 ≠ q.2 → ρ < dist (p q.1) (p q.2) := fun q => by
    by_cases h : q.1 = q.2
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · filter_upwards [Iio_mem_nhds (dist_pos.2 (hp.ne h))] with ρ hρ _ using hρ
  obtain ⟨ρ, ⟨hcube, hsep⟩, hρ : 0 < ρ⟩ :=
    (((eventually_all.2 h1).and (eventually_all.2 h2)).filter_mono nhdsWithin_le_nhds |>.and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  let f : (r : ι) → ContDiffBump (p r) := fun r => ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let g : ℝ × ℝ × ℝ → ℝ := fun q => ∑ r, c r * f r q
  have hgout : ∀ q, (∀ r, q ∉ Metric.closedBall (p r) ρ) → g q = 0 := fun q hq =>
    Finset.sum_eq_zero fun r _ => by
      rw [(f r).zero_of_le_dist (le_of_lt (not_le.1 fun h => hq r (Metric.mem_closedBall.2 h))),
        mul_zero]
  refine ⟨g, ContDiff.sum fun r _ => contDiff_const.mul (f r).contDiff,
    HasCompactSupport.intro (isCompact_iUnion fun r => isCompact_closedBall (p r) ρ)
      fun q hq => hgout q fun r hr => hq (mem_iUnion.2 ⟨r, hr⟩),
    fun r => ?_, fun q hq => hgout q fun r hr => hq (hcube r hr), ?_⟩
  · have h1 := (f r).eventuallyEq_one_of_mem_ball (Metric.mem_ball_self (half_pos hρ))
    have h2 : ∀ r' : ι, ∀ᶠ q in 𝓝 (p r), r' ≠ r → f r' q = 0 := fun r' => by
      by_cases h : r' = r
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
          (Ioi_mem_nhds (hsep (r, r') (Ne.symm h)))] with q hq _
        exact (f r').zero_of_le_dist (le_of_lt hq)
    filter_upwards [h1, eventually_all.2 h2] with q hq hq'
    simp only [g]
    rw [Finset.sum_eq_single r (fun r' _ h => by rw [hq' r' h, mul_zero])
      (fun h => absurd (Finset.mem_univ r) h), hq, Pi.one_apply, mul_one]
  · have h : ∀ r : ι, ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ Metric.closedBall (p r) ρ,
        δ < q.2.2 ∧ q.2.2 < 1 - δ := fun r => by
      have hne : (Metric.closedBall (p r) ρ).Nonempty := ⟨p r, Metric.mem_closedBall_self hρ.le⟩
      have hc := isCompact_closedBall (p r) ρ
      obtain ⟨q₀, hq₀, hmin⟩ := hc.exists_isMinOn hne
        (continuous_snd.comp continuous_snd).continuousOn
      obtain ⟨q₁, hq₁, hmax⟩ := hc.exists_isMaxOn hne
        (continuous_snd.comp continuous_snd).continuousOn
      filter_upwards [Iio_mem_nhds (hcube r hq₀).2.1,
        Iio_mem_nhds (sub_pos.2 (hcube r hq₁).2.2)] with δ h1 h2 q hq
      have h3 := isMinOn_iff.1 hmin q hq
      have h4 := isMaxOn_iff.1 hmax q hq
      simp only [Function.comp_apply] at h1 h2 h3 h4
      exact ⟨by linarith [Set.mem_Iio.1 h1], by linarith [Set.mem_Iio.1 h2]⟩
    obtain ⟨δ, hδ1, hδ⟩ := (((eventually_all.2 h).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨δ, hδ, fun q hq => hgout q fun r hr => ?_⟩
    have := hδ1 r q hr
    rcases hq with hq | hq <;> linarith

/-- A small lift by a function that is constant near the critical points of the height of a curve
creates no new critical point. -/
theorem eventually_critical_of_heightShift (hg : ContDiff ℝ ∞ g) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ)
    (hflat : ∀ s ∈ Icc (0 : ℝ) 1, (deriv γ s).2.2 = 0 → ∀ᶠ q in 𝓝 (γ s), g q = g (γ s)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      (deriv γ s).2.2 + ε * fderiv ℝ g (γ s) (deriv γ s) = 0 → (deriv γ s).2.2 = 0 := by
  let N : Set ℝ := γ ⁻¹' interior {q | fderiv ℝ g q = 0}
  have hN : ∀ s ∈ N, fderiv ℝ g (γ s) (deriv γ s) = 0 := fun s hs => by
    have h : γ s ∈ {q | fderiv ℝ g q = 0} := interior_subset hs
    rw [mem_ofPred_eq] at h
    simp [h]
  have hcN : ∀ s ∈ Icc (0 : ℝ) 1, (deriv γ s).2.2 = 0 → s ∈ N := fun s hs h =>
    mem_interior_iff_mem_nhds.2 ((hflat s hs h).eventually_nhds.mono fun q hq => by
      show fderiv ℝ g q = 0
      rw [(show g =ᶠ[𝓝 q] fun _ => g (γ s) from hq).fderiv_eq]
      simp)
  have hd : Continuous fun s => (deriv γ s).2.2 := (hγ.continuous_deriv (by simp)).snd.snd
  have hgd : Continuous fun s => fderiv ℝ g (γ s) (deriv γ s) :=
    ((hg.continuous_fderiv (by simp)).comp hγ.continuous).clm_apply
      (hγ.continuous_deriv (by simp))
  have hopen : IsOpen {z : ℝ × ℝ | (deriv γ z.2).2.2 +
      z.1 * fderiv ℝ g (γ z.2) (deriv γ z.2) ≠ 0 ∨ z.2 ∈ N} :=
    (isOpen_ne_fun ((hd.comp continuous_snd).add
      (continuous_fst.mul (hgd.comp continuous_snd))) continuous_const).union
      ((isOpen_interior.preimage hγ.continuous).preimage continuous_snd)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((0 : ℝ), s) ∈ {z : ℝ × ℝ | (deriv γ z.2).2.2 +
      z.1 * fderiv ℝ g (γ z.2) (deriv γ z.2) ≠ 0 ∨ z.2 ∈ N} := fun s hs => by
    by_cases h : (deriv γ s).2.2 = 0
    · exact Or.inr (hcN s hs h)
    · exact Or.inl (by simpa using h)
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun ε s => (deriv γ s).2.2 + ε * fderiv ℝ g (γ s) (deriv γ s) ≠ 0 ∨ s ∈ N)
    (fun s hs => hopen.mem_nhds (hmem s hs))] with ε hε s hs h
  rcases hε s hs with h' | h'
  · exact absurd h h'
  · simpa [hN s h'] using h

/-- Small amounts of different velocities make finitely many heights different. -/
theorem eventually_shift_ne {ι : Type*} [Finite ι] (z : ι → ℝ) {c : ι → ℝ}
    (hc : Function.Injective c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q q' : ι, q ≠ q' → z q + ε * c q ≠ z q' + ε * c q' := by
  refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
  by_cases h : q = q'
  · exact Eventually.of_forall fun _ h' => absurd h h'
  have hne : c q - c q' ≠ 0 := sub_ne_zero.2 (hc.ne h)
  by_cases hz : z q = z q'
  · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε) _ e
    exact mul_ne_zero hε.ne' hne (by linarith)
  · have hcont : Continuous fun ε : ℝ => z q - z q' + ε * (c q - c q') := by fun_prop
    filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.eventually_ne
      (show z q - z q' + (0 : ℝ) * (c q - c q') ≠ 0 by simpa [sub_eq_zero] using hz))]
      with ε hε _ e
    exact hε (by linarith)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **The lifted diagram.** A small lift by a function that vanishes outside the cube and near its
bottom and top carries a diagram without coupons to an isotopic one. -/
theorem exists_isotopicB_heightShift (D : Diagram A B) (h0 : D.graph.coupons = 0)
    (hann : ∀ r, D.graph.annular r = false) (hg : ContDiff ℝ ∞ g) {K : NNReal}
    (hK : LipschitzWith K g) (hout : ∀ q ∉ openCube, g q = 0) {δ : ℝ} (hδ : 0 < δ)
    (hface : ∀ q : ℝ × ℝ × ℝ, (q.2.2 ≤ δ ∨ 1 - δ ≤ q.2.2) → g q = 0) {ε : ℝ}
    (hε : |ε| * K < 1) :
    ∃ D' : Diagram A B, D.IsotopicB D' ∧ D'.graph.coupons = 0 ∧
      (∀ r, D'.graph.annular r = false) ∧
      ∃ q : Fin D.graph.ribbons ≃ Fin D'.graph.ribbons, ∀ r s,
        D'.strand (q r) s = heightShift g ε (D.strand r s) ∧
          D'.framing (q r) s = fderiv ℝ (heightShift g ε) (D.strand r s) (D.framing r s) := by
  have hfix : ∀ a q, g q = 0 → heightShift g a q = q := fun a q h => by simp [heightShift, h]
  have hlift : ∀ a : ℝ, |a| * K < 1 → InjOn (heightShift g a) D.support ∧
      (∀ q ∈ D.support, q ∈ openCube → heightShift g a q ∈ openCube) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![fderiv ℝ (heightShift g a) (D.strand r s) (deriv (D.strand r) s),
          fderiv ℝ (heightShift g a) (D.strand r s) (D.framing r s)] := fun a ha => by
    have hinj := injective_heightShift hK ha
    refine ⟨hinj.injOn, fun q _ hq => ?_, fun r s hs => ?_⟩
    · by_contra h
      exact h ((hinj (hfix a _ (hout _ h))).symm ▸ hq)
    · refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      rw [← map_smul, ← map_smul, ← map_add, ← map_zero (fderiv ℝ (heightShift g a) (D.strand r s))]
        at hxy
      exact LinearIndependent.pair_iff.1 (D.framing_independent r s hs) x y
        (injective_fderiv_heightShift hg hK ha _ hxy)
  have hE : IsEmpty (Fin D.graph.coupons) := by rw [h0]; infer_instance
  have hH : ∀ t ∈ Icc (0 : ℝ) 1, |t * ε| * K < 1 := fun t ht => by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ K.2) hε
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg ε) ht.2
  obtain ⟨hinj, hin, hind⟩ := hlift ε hε
  let D' := D.mapSpace ((contDiff_heightShift hg).comp (contDiff_prodMk_right ε)) hinj hin
    (fun top a _ => by
      have : ∀ᶠ q in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ),
          q.2.2 ≤ δ ∨ 1 - δ ≤ q.2.2 := by
        cases top
        · exact ((continuous_snd.comp continuous_snd).continuousAt.eventually
            (Iio_mem_nhds (show level false < δ by simpa [level] using hδ))).mono
              fun q h => Or.inl (le_of_lt h)
        · exact ((continuous_snd.comp continuous_snd).continuousAt.eventually
            (Ioi_mem_nhds (show 1 - δ < level true by simpa [level] using hδ))).mono
              fun q h => Or.inr (le_of_lt h)
      exact this.mono fun q hq => hfix ε q (hface q hq))
    hind (fun c => hE.elim c) fun c => hE.elim c
  refine ⟨D', ?_, h0, hann, Equiv.refl _, fun r s => ⟨rfl, rfl⟩⟩
  refine Diagram.isotopic_of_maps_of_no_coupon (H := fun t => heightShift g (t * ε))
    (Set.range_eq_empty _) ((contDiff_heightShift hg).comp
      ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd))
    (fun q => by simp [heightShift]) (fun t q hq => by simp [heightShift, hout q hq])
    (fun t ht => ?_) ?_
  · obtain ⟨a, c, d⟩ := hlift (t * ε) (hH t ht)
    refine ⟨a, ⟨δ, hδ, fun q hq => hfix _ q (hface q hq)⟩, c, fun z hz => ?_⟩
    obtain ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩ := hz
    simp only [map_add, map_smul]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (d r s hs)
      (x * (α * outward (D.graph.dir r)) + y * γ) (y * β) (by
        rw [← hxy]
        module)
    obtain rfl : y = 0 := (mul_eq_zero.1 h2).resolve_right hβ.ne'
    simp only [zero_mul, add_zero, mul_eq_zero, hα.ne', outward_ne_zero, or_false] at h1
    exact ⟨h1, rfl⟩
  · rw [show heightShift g (1 * ε) = heightShift g ε by rw [one_mul]]
    exact Diagram.figure_mapSpace ..

/-- **Critical points at different heights.** A planar diagram without coupons and annular
ribbons, with at most one critical point of the height on each ribbon, at each of which the second
derivative has the property `Q` (say, is positive), is isotopic to one of the same kind whose
critical points have different heights and whose ribbons have the same ends. -/
theorem exists_isotopicB_distinct_heights (D : Diagram A B) (h0 : D.graph.coupons = 0)
    (hann : ∀ r, D.graph.annular r = false) (hplane : D.InCentrePlane) (Q : ℝ → Prop)
    (hcrit : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 = 0 →
      Q (iteratedDeriv 2 (fun s => (D.strand r s).2.2) s))
    (hone : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (deriv (D.strand r) s).2.2 = 0 → (deriv (D.strand r) s').2.2 = 0 → s = s') :
    ∃ D' : Diagram A B, D.IsotopicB D' ∧ D'.graph.coupons = 0 ∧
      (∀ r, D'.graph.annular r = false) ∧ D'.InCentrePlane ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D'.strand r) s).2.2 = 0 →
        Q (iteratedDeriv 2 (fun s => (D'.strand r s).2.2) s)) ∧
      (∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        (deriv (D'.strand r) s).2.2 = 0 → (deriv (D'.strand r') s').2.2 = 0 →
        (D'.strand r s).2.2 = (D'.strand r' s').2.2 → r = r' ∧ s = s') ∧
      ∃ q : Fin D.graph.ribbons ≃ Fin D'.graph.ribbons,
        ∀ r e, D'.strand (q r) (level e) = D.strand r (level e) := by
  classical
  -- the critical points
  let ι := {r : Fin D.graph.ribbons //
    ∃ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 = 0}
  choose σ hσI hσ0 using fun r : ι => r.2
  let p : ι → ℝ × ℝ × ℝ := fun r => D.strand r.1 (σ r)
  obtain ⟨g, hg, hsupp, hgc, hout, δ, hδ, hface⟩ := exists_locallyConstant_cutoff (p := p)
    (fun r r' h => Subtype.ext (D.strand_injective r.1 r'.1 _ _ (hσI r) (hσI r') h).1)
    (fun r => strand_mem_openCube_of_horizontal h0 (hann _) (hσI r) (hσ0 r))
    fun r => (r.1.val : ℝ)
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  have hflat : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 = 0 →
      ∀ᶠ q in 𝓝 (D.strand r s), g q = g (D.strand r s) := fun r s hs h => by
    rw [hone r s hs (σ ⟨r, s, hs, h⟩) (hσI _) h (hσ0 ⟨r, s, hs, h⟩)]
    have e := hgc ⟨r, s, hs, h⟩
    exact e.mono fun q hq => hq.trans e.self_of_nhds.symm
  -- the amount
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, |ε| * (K : ℝ) < 1 :=
    nhdsWithin_le_nhds ((continuous_abs.mul continuous_const).continuousAt.eventually
      (Iio_mem_nhds (show |(0 : ℝ)| * (K : ℝ) < 1 by simp)))
  obtain ⟨ε, ⟨hεK, hεc⟩, hεh⟩ := ((h1.and (nhdsWithin_le_nhds (eventually_all.2 fun r =>
    eventually_critical_of_heightShift hg (D.strand_contDiff r) (hflat r)))).and
      (eventually_shift_ne (fun q : ι => (p q).2.2) (c := fun q : ι => (q.1.val : ℝ))
        fun q q' h => Subtype.ext (Fin.ext (Nat.cast_injective h)))).exists
  obtain ⟨D', hiso, h0', hann', e, he⟩ :=
    exists_isotopicB_heightShift D h0 hann hg hK hout hδ hface hεK
  have hstrand : ∀ r, D'.strand (e r) = fun s => heightShift g ε (D.strand r s) :=
    fun r => funext fun s => (he r s).1
  have hder : ∀ r s, (deriv (D'.strand (e r)) s).2.2 =
      (deriv (D.strand r) s).2.2 + ε * fderiv ℝ g (D.strand r s) (deriv (D.strand r) s) :=
    fun r s => by
      have h : HasDerivAt (fun τ => (D'.strand (e r) τ).2.2) (deriv (D'.strand (e r)) s).2.2 s :=
        (((D'.strand_contDiff (e r)).differentiable (by simp)) s).hasDerivAt.snd.snd
      have h₁ : HasDerivAt (fun τ => (D.strand r τ).2.2) (deriv (D.strand r) s).2.2 s :=
        (((D.strand_contDiff r).differentiable (by simp)) s).hasDerivAt.snd.snd
      have h₂ : HasDerivAt (fun τ => g (D.strand r τ))
          (fderiv ℝ g (D.strand r s) (deriv (D.strand r) s)) s :=
        ((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s
          (((D.strand_contDiff r).differentiable (by simp)) s).hasDerivAt
      rw [hstrand r] at h ⊢
      exact h.unique (h₁.add (h₂.const_mul ε))
  have hnear : ∀ r : ι, (fun τ => (D'.strand (e r.1) τ).2.2) =ᶠ[𝓝 (σ r)]
      fun τ => (D.strand r.1 τ).2.2 + ε * ((r.1 : ℕ) : ℝ) := fun r => by
    rw [hstrand r.1]
    filter_upwards [(D.strand_contDiff r.1).continuous.continuousAt.eventually (hgc r)] with τ hτ
    change (D.strand r.1 τ).2.2 + ε * g (D.strand r.1 τ) = _
    rw [hτ]
  refine ⟨D', hiso, h0', hann', fun n s hs => ?_, fun n s hs h => ?_,
    fun n n' s hs s' hs' h h' hz => ?_, e, fun r b => ?_⟩
  · obtain ⟨r, rfl⟩ := e.surjective n
    rw [(he r s).1, (he r s).2, fderiv_heightShift hg]
    exact ⟨(hplane r s hs).1, (hplane r s hs).2⟩
  · obtain ⟨r, rfl⟩ := e.surjective n
    have hd := hεc r s hs ((hder r s).symm.trans h)
    rw [hone r s hs _ (hσI _) hd (hσ0 ⟨r, s, hs, hd⟩),
      (hnear ⟨r, s, hs, hd⟩).iteratedDeriv_eq 2,
      show (fun τ => (D.strand r τ).2.2 + ε * ((r : ℕ) : ℝ)) =
        fun τ => ε * ((r : ℕ) : ℝ) + (D.strand r τ).2.2 from funext fun _ => add_comm _ _,
      iteratedDeriv_const_add two_pos]
    exact hcrit r _ (hσI _) (hσ0 ⟨r, s, hs, hd⟩)
  · obtain ⟨r, rfl⟩ := e.surjective n
    obtain ⟨r', rfl⟩ := e.surjective n'
    have hd := hεc r s hs ((hder r s).symm.trans h)
    have hd' := hεc r' s' hs' ((hder r' s').symm.trans h')
    rw [hone r s hs _ (hσI _) hd (hσ0 ⟨r, s, hs, hd⟩),
      hone r' s' hs' _ (hσI _) hd' (hσ0 ⟨r', s', hs', hd'⟩)] at hz
    replace hz := ((hnear ⟨r, s, hs, hd⟩).self_of_nhds.symm.trans hz).trans
      (hnear ⟨r', s', hs', hd'⟩).self_of_nhds
    by_cases hq : (⟨r, s, hs, hd⟩ : ι) = ⟨r', s', hs', hd'⟩
    · obtain rfl : r = r' := congrArg Subtype.val hq
      exact ⟨rfl, hone r s hs s' hs' hd hd'⟩
    · exact absurd hz (hεh _ _ hq)
  · obtain ⟨top, a, -, -, -, hv⟩ := D.free_end (r, b) (D.isFree_of_coupons_eq_zero h0 (hann r) b)
    rw [(he r _).1]
    have hz : g (D.strand r (level b)) = 0 := by
      refine hface _ ?_
      rw [hv.1]
      cases top
      · exact Or.inl hδ.le
      · exact Or.inr (by simp [level]; linarith)
    simp [heightShift, hz]

end LatticeConjectures.Skein

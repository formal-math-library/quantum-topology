/-
Framed links that follow the legs of the standard form are isotopic to framed links in standard
form.
-/
import Canon.Lemmas.EulerStructure.TorusTransition
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.SameSides
import Canon.Lemmas.FurtherNotions.KirbySlide.FrontOrientation
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.LegTangle
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardLink
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Thin

/-!
# From bands to the standard form

The cores of a framed link that follows the legs of the standard form are those of a framed link in
standard form, and the two framed links have the same tangent planes along the cores.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.FollowsLegs.exists_isBuiltFrom`
-/

open Set Function Metric Topology Skein Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Differentials of bands, read in space -/

namespace Region

variable {R : Region} {x₀ : R.Front} {g : ℝ × ℝ → R.Front}

/-- The differential of a band that is drawn by a map to space. -/
theorem mfderiv_eq_of_lift {k : ℝ × ℝ → Space} {q : ℝ × ℝ} (hk : DifferentiableAt ℝ k q)
    (h : ∀ᶠ z in 𝓝 q, k z ∈ R.trace {g z}) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g q v = mfderiv (𝓡 3) (𝓡 3) (R.point x₀) (k q) (fderiv ℝ k q v) := by
  have e : R.point x₀ ∘ k =ᶠ[𝓝 q] g := h.mono fun z hz => (point_of_mem hz.1).trans hz.2
  rw [← e.mfderiv_eq, mfderiv_comp q ((contMDiffAt_point h.self_of_nhds.1).mdifferentiableAt
    (by simp)) hk.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- The transversal vector of a band whose transversal is drawn by a curve in space. -/
theorem mfderiv_eq_of_transversal (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ g) {γ : ℝ → Space}
    {v : Space} {y : ℝ} (hγ : HasDerivAt γ v 0) (h0 : γ 0 ∈ R.outside)
    (h : ∀ r, |r| ≤ 1 → g (y, r) = R.point x₀ (γ r)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g (y, 0) (0, 1) =
      mfderiv (𝓡 3) (𝓡 3) (R.point x₀) (γ 0) v := by
  have e : (fun r => g (y, r)) =ᶠ[𝓝 0] R.point x₀ ∘ γ := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with r hr
    exact h r (abs_le.2 hr)
  have h1 : HasDerivAt (fun r : ℝ => ((y, r) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have h2 := HasMFDerivAt.comp (0 : ℝ) (hg.mdifferentiable (by simp) (y, 0)).hasMFDerivAt
    h1.hasFDerivAt.hasMFDerivAt
  have h3 := HasMFDerivAt.comp (0 : ℝ)
    ((contMDiffAt_point (x₀ := x₀) h0).mdifferentiableAt (by simp)).hasMFDerivAt
    hγ.hasFDerivAt.hasMFDerivAt
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2 (h3.congr_of_eventuallyEq e)) (1 : ℝ)
  have h5 : ∀ (D : ℝ × ℝ →L[ℝ] Space) (v : ℝ × ℝ),
      (D.comp (ContinuousLinearMap.toSpanSingleton ℝ v)) 1 = D v := fun D v => by simp
  have h6 : ∀ (D : Space →L[ℝ] Space) (v : Space),
      (D.comp (ContinuousLinearMap.toSpanSingleton ℝ v)) 1 = D v := fun D v => by simp
  exact (h5 _ _).symm.trans (h4.trans (h6 _ _))

end Region

/-! ### The transversals of the strands -/

variable {s m t : ℕ} {k : ℕ → ℕ} {h w ε : ℝ}

/-- Across a cable the height does not change to first order. -/
theorem hasDerivAt_cableHeight_zero (x u ε : ℝ) :
    HasDerivAt (fun r => cableHeight ((x, -(ε * r)), u)) 0 0 := by
  have hc : ContDiff ℝ ∞ fun r : ℝ => cableHeight ((x, -(ε * r)), u) :=
    contDiff_cableHeight.comp (by fun_prop)
  have hd := (hc.differentiable (by simp) 0).hasDerivAt
  have h1 := deriv_comp_neg (fun r => cableHeight ((x, -(ε * r)), u)) 0
  have h2 : (fun r => cableHeight ((x, -(ε * -r)), u)) =
      fun r => cableHeight ((x, -(ε * r)), u) := by
    funext r
    simp only [cableHeight, coneLength, mul_neg, neg_neg, neg_sq]
  rw [h2, neg_zero] at h1
  rwa [show deriv (fun r => cableHeight ((x, -(ε * r)), u)) 0 = 0 by linarith] at hd

/-- The points of a cable move to the viewer when its second coordinate falls. -/
theorem hasDerivAt_standCable (e : Stand s m t) (b : Bool) (x u ε : ℝ) :
    HasDerivAt (fun r => standCable h e b ((x, -(ε * r)), u))
      (-EuclideanSpace.single 1 (ε * spread (cableHeight ((x, 0), u)))) 0 := by
  have hq : ContDiff ℝ ∞ fun r : ℝ => (((x, -(ε * r)), u) : (ℝ × ℝ) × ℝ) := by fun_prop
  have hc : ContDiff ℝ ∞ fun r => standCable h e b ((x, -(ε * r)), u) :=
    (contDiff_standardFoot _ _ b).comp ((contDiff_cableRay _).comp hq)
  have h1 : ∀ (i : Fin 3) (d : ℝ), HasDerivAt (fun r => standCable h e b ((x, -(ε * r)), u) i) d 0 →
      deriv (fun r => standCable h e b ((x, -(ε * r)), u)) 0 i = d := fun i d hd =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hc.differentiable (by simp) 0).hasDerivAt).unique hd
  have h2 := hasDerivAt_cableHeight_zero x u ε
  have h3 : HasDerivAt (fun r => spread (cableHeight ((x, -(ε * r)), u))) 0 0 := by
    have := (contDiff_spread.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ) h2
    rwa [mul_zero] at this
  refine (hc.differentiable (by simp) 0).hasDerivAt.congr_deriv ?_
  ext i
  fin_cases i
  · refine (h1 0 0 ?_).trans (by simp)
    have h5 := ((h3.const_mul x).const_mul (if b then -1 else 1)).const_add
      (((2 * e.number + b.toNat : ℕ) : ℝ) + 1 / 2)
    rw [mul_zero, mul_zero] at h5
    exact h5.congr_of_eventuallyEq (Eventually.of_forall fun r => (standCable_apply e b _).2.2)
  · refine (h1 1 (-(ε * spread (cableHeight ((x, 0), u)))) ?_).trans (by simp)
    have h5 := ((hasDerivAt_id (0 : ℝ)).const_mul ε).neg.mul h3
    simp only [id, mul_one, mul_zero, neg_zero, add_zero, neg_mul] at h5
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    exact (standCable_apply e b _).2.1.trans (neg_mul _ _)
  · refine (h1 2 0 ?_).trans (by simp)
    have h5 := (h2.const_mul e.side).const_add (e.level h)
    rw [mul_zero] at h5
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    have h6 := (standCable_apply (h := h) e b ((x, -(ε * r)), u)).1
    have h7 := e.sq_side
    show standCable h e b ((x, -(ε * r)), u) 2 = e.level h + e.side * cableHeight _
    rw [← h6, Stand.rise]
    linear_combination (-(standCable h e b ((x, -(ε * r)), u) 2 - e.level h)) * h7

/-- On the legs the band contains the direction to the viewer. -/
theorem Region.FollowsLegs.exists_eq_mfderiv {R : Region} {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front}
    (hL : R.FollowsLegs s m t k h w b) (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b i))
    (x₀ : R.Front) {i : Fin n} {u : ℝ} {p : Space} (hp : p ∈ R.trace {b i (u, 0)})
    (hleg : p ∈ lowerLegs s m k 0 ∪ upperLegs t h 0) (z : ℝ) : ∃ x y : ℝ,
      mfderiv (𝓡 3) (𝓡 3) (R.point x₀) p (-EuclideanSpace.single 1 z) =
        x • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b i) (u, 0) (1, 0) +
          y • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b i) (u, 0) (0, 1) := by
  obtain ⟨f, rfl, hf⟩ := Region.exists_lift (hb i) hp
  have hd := hf.self_of_nhds.1.differentiableAt (by simp)
  have hf' := hf.mono fun z hz => hz.2
  have h1 := hL.of_isFrame _ _ _ ⟨i, u, f, hf.self_of_nhds.1, hf', rfl, rfl, rfl⟩
  have h2 : ∃ x y : ℝ, 0 < y ∧ fderiv ℝ f (u, 0) (0, 1) =
      x • fderiv ℝ f (u, 0) (1, 0) - EuclideanSpace.single 1 y := by
    rcases h1 with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨-, -, -, h1, h3⟩
    · exact h1
    · exact h1
    · rcases hleg with h4 | h4
      · linarith [h4.1]
      · linarith [h4.1]
  obtain ⟨x, y, hy, h3⟩ := h2
  have h4 : -EuclideanSpace.single 1 z = (-(z / y * x)) • fderiv ℝ f (u, 0) (1, 0) +
      (z / y) • fderiv ℝ f (u, 0) (0, 1) := by
    have h5 : EuclideanSpace.single (1 : Fin 3) z = (z / y) • EuclideanSpace.single 1 y := by
      ext j
      fin_cases j <;> simp [hy.ne']
    rw [h3, h5]
    module
  refine ⟨-(z / y * x), z / y, ?_⟩
  rw [Region.mfderiv_eq_of_lift (x₀ := x₀) hd hf', Region.mfderiv_eq_of_lift (x₀ := x₀) hd hf', h4]
  have h5 : ∀ (D : Space →L[ℝ] Space) (x y : ℝ) (v v' : Space),
      D (x • v + y • v') = x • D v + y • D v' := fun D x y v v' => by simp
  exact h5 _ _ _ _ _

/-- The transversals of the strands are drawn by curves that leave the legs to the viewer. -/
theorem exists_transversal_strand (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front) (ε : ℝ)
    (σ : Strand s m t k) {x : ℝ} (hx : x ∈ Icc 0 (2 * σ.1.depth)) : ∃ (γ : ℝ → Space) (y : ℝ),
      HasDerivAt γ (-EuclideanSpace.single 1 y) 0 ∧
      γ 0 ∈ (standingBase s m t hh).region.outside ∧ γ 0 ∈ lowerLegs s m k 0 ∪ upperLegs t h 0 ∧
      ∀ r, strandStrip hh x₀ ε σ (x, r) = (standingBase s m t hh).region.point x₀ (γ r) := by
  have hd := σ.1.depth_mem
  obtain ⟨b, u, hu, hu', h1⟩ : ∃ (b : Bool) (u : ℝ), -1 < u ∧ u ≤ σ.1.depth ∧
      ∀ r, strandStrip hh x₀ ε σ (x, r) = (standingBase s m t hh).region.point x₀
        (standCable h σ.1 b ((σ.shift, -(ε * r)), u)) := by
    by_cases h0 : 0 ≤ σ.1.depth - x
    · refine ⟨false, σ.1.depth - x, by linarith, by linarith [hx.1], fun r => ?_⟩
      rw [strandStrip, Region.cableChart, if_pos h0]
    · refine ⟨true, -(σ.1.depth - x), by linarith, by linarith [hx.2], fun r => ?_⟩
      rw [strandStrip, Region.cableChart, if_neg h0]
  have h2 : -(ε * (0 : ℝ)) = 0 := by rw [mul_zero, neg_zero]
  have h3 : standCable h σ.1 b ((σ.shift, -(ε * (0 : ℝ))), u) ∈
      (standingBase s m t hh).region.outside := by
    rw [h2]
    exact (isCable_stand hh σ.1).mem_outside b _ (σ.mem_cableDomain _ hu hu')
  have h4 : standCable h σ.1 b ((σ.shift, -(ε * (0 : ℝ))), u) ∈
      lowerLegs s m k 0 ∪ upperLegs t h 0 := by
    rw [h2]
    exact mem_legs_union_iff.2 ⟨σ, b, standCable_mem_strandLeg σ b (by simp) hu hu'⟩
  exact ⟨fun r => standCable h σ.1 b ((σ.shift, -(ε * r)), u), _,
    hasDerivAt_standCable σ.1 b _ u ε, h3, h4, h1⟩

/-- The points of the legs are points of the strands. -/
theorem exists_strandStrip_eq_of_mem_legs (hh : 2 < h)
    (x₀ : (standingBase s m t hh).region.Front) (ε : ℝ) {p : Space}
    (hp : p ∈ (standingBase s m t hh).region.outside)
    (hleg : p ∈ lowerLegs s m k 0 ∪ upperLegs t h 0) : ∃ σ : Strand s m t k,
      ∃ x ∈ Icc 0 (2 * σ.1.depth),
        strandStrip hh x₀ ε σ (x, 0) = (standingBase s m t hh).region.point x₀ p := by
  obtain ⟨σ, b, hb⟩ := mem_legs_union_iff.1 hleg
  obtain ⟨y, u, hy, hu, hu', rfl⟩ := exists_standCable_eq hh hp hb
  obtain rfl := abs_nonpos_iff.1 hy
  have hd := σ.1.depth_mem
  have h1 := (isCable_stand hh σ.1).cableChart_cableTurn x₀ b (σ.mem_cableDomain 0 hu hu')
  refine ⟨σ, σ.1.depth - (Region.cableTurn b ((σ.shift, 0), u)).2, ?_, ?_⟩
  · cases b <;> constructor <;> simp only [Region.cableTurn] <;> linarith [hd.1]
  · refine Eq.trans ?_ h1
    rw [strandStrip, sub_sub_cancel]
    cases b <;> simp only [mul_zero, neg_zero, Region.cableTurn] <;> rfl

/-! ### The bands of the standard form -/

variable {n a c : ℕ} {hh : 2 < h} {b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front}
  {S : FramedTangleB a c}

/-- The transversals of the standard form lie in the tangent planes of the bands. -/
theorem Region.FollowsLegs.exists_transversal
    (hL : (standingBase s m t hh).region.FollowsLegs s m t k h w b) (hb : IsBandFamily (𝓡 3) b)
    (hS : S.framing = {q | ∃ i u,
      coreHeight b i u ∈ Icc 0 (h - 2) ∧ q = (coreCurve b i u, coreField b i u)})
    (x₀ : (standingBase s m t hh).region.Front) {g : ℝ → (standingBase s m t hh).region.Front}
    (hg : g ∈ transversals hh x₀ ε k S) : ∃ (γ : ℝ → Space) (v : Space) (i : Fin n) (u x y : ℝ),
      HasDerivAt γ v 0 ∧ γ 0 ∈ (standingBase s m t hh).region.trace {b i (u, 0)} ∧
      (∀ r, g r = (standingBase s m t hh).region.point x₀ (γ r)) ∧
      mfderiv (𝓡 3) (𝓡 3) ((standingBase s m t hh).region.point x₀) (γ 0) v =
        x • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b i) (u, 0) (1, 0) +
          y • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b i) (u, 0) (0, 1) := by
  obtain ⟨q, hq, rfl⟩ | ⟨σ, x, hx, rfl⟩ := hg
  · rw [hS] at hq
    obtain ⟨i, u, hu, rfl⟩ := hq
    obtain ⟨x, y, -, h1⟩ := exists_coreField_eq hb hL hu
    have hu' : coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hd := (eventually_contDiffAt_drawn hb hu').self_of_nhds.differentiableAt (by simp)
    have h2 := fun v => Region.mfderiv_eq_of_lift (x₀ := x₀) hd
      (Eventually.of_forall fun _ => Region.draw_mem_trace _) v
    set τ := fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (1, 0)
    set ν := fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (0, 1)
    have h3 : HasDerivAt (fun r : ℝ => (standingBase s m t hh).region.draw (b i (u, 0)) +
        (ε * r) • (x • τ + y • ν)) (ε • (x • τ + y • ν)) 0 := by
      have h4 := ((hasDerivAt_id (0 : ℝ)).const_mul ε).smul_const (x • τ + y • ν)
      rw [mul_one] at h4
      exact h4.const_add _
    refine ⟨_, _, i, u, ε * x, ε * y, h3, ?_, fun r => ?_, ?_⟩
    · rw [mul_zero, zero_smul, add_zero]
      exact Region.draw_mem_trace _
    · rw [← boxPoint_triple_sub (_ + _), map_add, map_smul, ← h1, add_sub_right_comm]
      rfl
    · rw [mul_zero, zero_smul, add_zero, h2, h2]
      have h5 : ∀ D : Space →L[ℝ] Space,
          D (ε • (x • τ + y • ν)) = (ε * x) • D τ + (ε * y) • D ν := fun D => by simp [mul_smul]
      exact h5 _
  · obtain ⟨γ, y, h1, h2, h3, h4⟩ := exists_transversal_strand hh x₀ ε σ hx
    obtain ⟨i, u, h5⟩ := hL.exists_core _ h2 h3
    obtain ⟨x', y', h6⟩ := hL.exists_eq_mfderiv hb.1 x₀ h5 h3 y
    exact ⟨γ, _, i, u, x', y', h1, h5, h4, h6⟩

/-- The cores of the bands are cores of the standard form. -/
theorem Region.FollowsLegs.exists_apply_zero_eq
    (hL : (standingBase s m t hh).region.FollowsLegs s m t k h w b) (hb : IsBandFamily (𝓡 3) b)
    (hS : S.framing = {q | ∃ i u,
      coreHeight b i u ∈ Icc 0 (h - 2) ∧ q = (coreCurve b i u, coreField b i u)})
    (h4 : 4 ≤ h) (x₀ : (standingBase s m t hh).region.Front) (ε : ℝ) (i : Fin n) (u : ℝ) :
    ∃ g ∈ transversals hh x₀ ε k S, g 0 = b i (u, 0) := by
  have hp := Region.draw_mem_trace (b i (u, 0))
  have h0 := (Region.point_of_mem (x₀ := x₀) hp.1).trans hp.2
  by_cases hu : coreHeight b i u ∈ Icc 0 (h - 2)
  · have hq : (coreCurve b i u, coreField b i u) ∈ S.framing := by
      rw [hS]
      exact ⟨i, u, hu, rfl⟩
    refine ⟨_, Or.inl ⟨_, hq, rfl⟩, ?_⟩
    rwa [mul_zero, zero_smul, add_zero, coreCurve, boxPoint_triple_sub]
  · obtain ⟨f, hf, hf'⟩ := Region.exists_lift (hb.1 i) hp
    have h1 := hL.of_isFrame _ _ _
      ⟨i, u, f, hf'.self_of_nhds.1, hf'.mono fun z hz => hz.2, hf, rfl, rfl⟩
    rw [coreHeight, frontHeight_eq hp] at hu
    set p := (standingBase s m t hh).region.draw (b i (u, 0))
    have hp' : !₂[p 0, p 1, p 2] = p := by
      ext j
      fin_cases j <;> rfl
    have hleg : p ∈ lowerLegs s m k 0 ∪ upperLegs t h 0 := by
      have h5 : ¬(1 ≤ p 2 ∧ p 2 ≤ h - 1) := fun h5 => hu <| by
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        constructor <;> linarith
      rcases h1 with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩ | ⟨-, -, -, h2, h3⟩
      · rw [min_eq_left (not_lt.1 fun h6 => h5 ⟨h6.le, by linarith⟩), hp'] at h3
        exact Or.inl h3
      · rw [max_eq_left (not_lt.1 fun h6 => h5 ⟨by linarith, h6.le⟩), hp'] at h3
        exact Or.inr h3
      · exact absurd ⟨by linarith, by linarith⟩ h5
    obtain ⟨σ, x, hx, h2⟩ := exists_strandStrip_eq_of_mem_legs hh x₀ ε hp.1 hleg
    exact ⟨_, Or.inr ⟨σ, x, hx, rfl⟩, h2.trans h0⟩

/-- **Bands that follow the legs sweep out a framed link of the standard form, up to isotopy.**  The
isotopy keeps the cores. -/
theorem Region.FollowsLegs.exists_isBuiltFrom
    (hL : (standingBase s m t hh).region.FollowsLegs s m t k h w b) (hb : IsBandFamily (𝓡 3) b)
    (h4 : 4 ≤ h) {L : FramedLink (𝓡 3) (standingBase s m t hh).region.Front}
    (hLb : (L : Set (standingBase s m t hh).region.Front) = bandSet b) :
    ∃ (a c : ℕ) (S : FramedTangleB a c) (L' : FramedLink (𝓡 3) _) (n' : ℕ)
      (b' : Fin n' → ℝ × ℝ → (standingBase s m t hh).region.Front), L.IsotopicB L' ∧
      Handlebody.IsBuiltFrom ⟨standingBase s m t hh, L'⟩ m k S ∧ IsBandFamily (𝓡 3) b' ∧
      (L' : Set (standingBase s m t hh).region.Front) = bandSet b' ∧
      (⋃ i, range fun u => b i (u, 0)) = ⋃ j, range fun u => b' j (u, 0) := by
  obtain ⟨a, c, S, hS, hSh, hfr⟩ := exists_isPlaced hb hL h4
  obtain ⟨ε, hε, hthin⟩ := exists_isThin hS.hasBlackboardEnds
  replace hε := hthin ε hε le_rfl
  have hx₀ : boxPoint 0 ∈ (standingBase s m t hh).region.outside :=
    mem_outside_of_between hh (show 3 / 4 < (0 : ℝ) + 1 by norm_num)
      (show (0 : ℝ) + 1 < h - 1 / 4 by linarith)
  set x₀ := (standingBase s m t hh).region.toFront ⟨_, hx₀⟩
  obtain ⟨n', b', hb', h1, h2⟩ := hS.exists_transversals hε hSh hh x₀
  obtain ⟨o, -⟩ := exists_orientation (R := (standingBase s m t hh).region)
    (Module.finBasis ℝ Space).orientation
  have h3 := trace_bandSet_thinBand hε hSh h1 h2 one_pos le_rfl
  rw [thinBand_one, mul_one] at h3
  have hcore : (⋃ i, range fun u => b i (u, 0)) = ⋃ j, range fun u => b' j (u, 0) := by
    refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_)
    · rintro _ ⟨u, rfl⟩
      obtain ⟨g, hg, h5⟩ := hL.exists_apply_zero_eq hb hfr h4 x₀ ε i u
      obtain ⟨j, y, h6⟩ := h2 g hg 0 (by simp)
      exact mem_iUnion.2 ⟨j, y, h6.trans h5⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨g, hg, h5⟩ := h1 j y
      obtain ⟨γ, v, i, u, -, -, -, h6, h7, -⟩ := hL.exists_transversal hb hfr x₀ hg
      refine mem_iUnion.2 ⟨i, u, ?_⟩
      show b i (u, 0) = b' j (y, 0)
      rw [h5 0 (by simp), h7]
      exact ((Region.point_of_mem h6.1).trans h6.2).symm
  refine ⟨a, c, S, ⟨bandSet b', n', b', hb', rfl⟩, n', b',
    KirbyIsotopy.isotopicB_of_sides o (by simp) hb hb' hcore ?_ hLb rfl,
    ⟨hS, hSh.symm, rfl, ε, hε, h3⟩, hb', rfl, hcore⟩
  intro i j u y e
  obtain ⟨g, hg, h5⟩ := h1 j y
  obtain ⟨γ, v, i', u', x', y', h6, h7, h8, h9⟩ := hL.exists_transversal hb hfr x₀ hg
  have h10 : b i (u, 0) = b i' (u', 0) := by
    rw [e, h5 0 (by simp), h8]
    exact (Region.point_of_mem h7.1).trans h7.2
  obtain ⟨rfl, -, l, rfl⟩ := hb.2.2.2.1 i i' u 0 u' 0 (by norm_num) (by norm_num) h10
  have h11 := SmoothEulerStructure.mfderiv_add_eq_of_periodic (a := (↑l, 0))
    ((hb.1 i).of_le (by simp)) (fun p => by
      rw [← apply_add_int_of_periodic (hb.2.1 i) l p.1 p.2, Prod.add_def, add_zero]) (u, 0)
  rw [Prod.mk_add_mk, add_zero] at h11
  refine ⟨x', y', (Region.mfderiv_eq_of_transversal (hb'.1 j) h6 h7.1 fun r hr =>
    (h5 r hr).trans (h8 r)).trans (h9.trans ?_)⟩
  have h12 : ∀ D D' : ℝ × ℝ →L[ℝ] Space, D = D' →
    x' • D (1, 0) + y' • D (0, 1) = x' • D' (1, 0) + y' • D' (0, 1) := fun _ _ e => by rw [e]
  exact h12 _ _ h11

end FurtherNotions.RelativeHandlebody

end

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Hausdorff

/-!
# Periodic functions with given germs

Finitely many functions are given along disjoint arcs of the circle, in coordinates on the arcs.
They continue to one smooth periodic function with the same bound.

## Main results

* `FurtherProofs.ContactClass.exists_periodic_germ`
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace FurtherProofs.ContactClass

/-- A derivative that does not vanish at a point does not vanish near it. -/
private theorem eventually_deriv_ne_zero {E : ℝ → ℝ} {x : ℝ} (hE : ContDiffAt ℝ ∞ E x)
    (h : deriv E x ≠ 0) : ∀ᶠ y in 𝓝 x, deriv E y ≠ 0 :=
  ((hE.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).eventually_ne h

/-- A phase with nonzero derivative is recovered from its point of the circle. -/
private theorem exists_phase_inverse {E : ℝ → ℝ} {x : ℝ} (hE : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ E y)
    (h : deriv E x ≠ 0) : ∃ r : ℂ → ℝ, r (Complex.exp (E x * Complex.I)) = x ∧
      (∀ᶠ z in 𝓝 (Complex.exp (E x * Complex.I)), ContDiffAt ℝ ∞ r z) ∧
      ∀ᶠ y in 𝓝 x, r (Complex.exp (E y * Complex.I)) = y := by
  have hx : ContDiffAt ℝ ∞ E x := hE.self_of_nhds
  have hs : HasStrictDerivAt E (deriv E x) x := hx.hasStrictDerivAt (by simp)
  let e := (hs.hasStrictFDerivAt_equiv h).toOpenPartialHomeomorph E
  have hxe : x ∈ e.source := (hs.hasStrictFDerivAt_equiv h).mem_toOpenPartialHomeomorph_source
  have hd := eventually_deriv_ne_zero hx h
  -- the inverse is smooth near the value
  have he : ∀ᶠ t in 𝓝 (E x), ContDiffAt ℝ ∞ e.symm t := by
    have h1 : ContinuousAt e.symm (E x) := e.continuousAt_symm (e.map_source hxe)
    have h2 : e.symm (E x) = x := e.left_inv hxe
    rw [ContinuousAt, h2] at h1
    filter_upwards [e.open_target.mem_nhds (e.map_source hxe), h1.eventually hE, h1.eventually hd]
      with t ht h3 h4
    exact e.contDiffAt_symm_deriv h4 ht (h3.differentiableAt (by simp)).hasDerivAt h3
  let z₀ := Complex.exp (E x * Complex.I)
  let τ : ℂ → ℝ := fun z => E x + (Complex.log (z / z₀)).im
  have hz : z₀ ≠ 0 := Complex.exp_ne_zero _
  have hτ₀ : τ z₀ = E x := by simp [τ, hz]
  have hτ : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ τ z := by
    have h1 : ContinuousAt (fun z : ℂ => z / z₀) z₀ := by fun_prop
    have h2 : ∀ᶠ z in 𝓝 z₀, z / z₀ ∈ Complex.slitPlane :=
      h1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [hz]))
    filter_upwards [h2] with z h3
    exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp z
      (((Complex.contDiffAt_log h3).restrict_scalars ℝ).comp z
        (contDiff_id.div_const z₀).contDiffAt))
  have hτc : Tendsto τ (𝓝 z₀) (𝓝 (E x)) := hτ₀ ▸ hτ.self_of_nhds.continuousAt
  refine ⟨fun z => e.symm (τ z), ?_, ?_, ?_⟩
  · exact (congrArg e.symm hτ₀).trans (e.left_inv hxe)
  · filter_upwards [hτ, hτc.eventually he] with z h1 h2
    exact h2.comp z h1
  · have h1 : ∀ᶠ y in 𝓝 x, E y - E x ∈ Ioo (-Real.pi) Real.pi := by
      have h2 : ContinuousAt (fun y => E y - E x) x := hx.continuousAt.sub continuousAt_const
      exact h2.eventually_mem (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
    filter_upwards [h1, e.open_source.mem_nhds hxe] with y hy hye
    have h2 : τ (Complex.exp (E y * Complex.I)) = E y := by
      have h3 : Complex.exp (E y * Complex.I) / z₀ =
          Complex.exp (((E y - E x : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_sub]
        push_cast
        ring_nf
      simp only [τ, h3]
      rw [Complex.log_exp (by simpa using hy.1) (by simpa using hy.2.le)]
      simp
    exact (congrArg e.symm h2).trans (e.left_inv hye)

/-- **Periodic functions with given germs.**  The phases `E k` parametrise disjoint arcs of the
circle, and functions `g k` on them with absolute value less than `c` extend to the circle. -/
theorem exists_periodic_germ {κ : Type*} [Finite κ] {a b : κ → ℝ} {E g : κ → ℝ → ℝ}
    (hE : ∀ k, ∀ x ∈ Icc (a k) (b k), (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (E k) y) ∧ deriv (E k) x ≠ 0)
    (hg : ∀ k, ∀ x ∈ Icc (a k) (b k), ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (g k) y)
    (hinj : ∀ k l, ∀ x ∈ Icc (a k) (b k), ∀ y ∈ Icc (a l) (b l),
      (E k x : Real.Angle) = E l y → k = l ∧ x = y) {c : ℝ} (hc : 0 < c)
    (hgc : ∀ k, ∀ x ∈ Icc (a k) (b k), |g k x| < c) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, ψ (t + 2 * Real.pi) = ψ t) ∧ (∀ t, |ψ t| < c) ∧
      ∀ k, ∀ x ∈ Icc (a k) (b k), ∀ᶠ y in 𝓝 x, ψ (E k y) = g k y := by
  let : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  let S : Set (κ × ℝ) := {q | q.2 ∈ Icc (a q.1) (b q.1)}
  let f : κ × ℝ → ℂ := fun q => Complex.exp (E q.1 q.2 * Complex.I)
  have hnhds : ∀ q : κ × ℝ, 𝓝 q = map (Prod.mk q.1) (𝓝 q.2) := fun q => by
    rw [nhds_prod_eq, nhds_discrete, pure_prod]
  have hS : IsCompact S := by
    have h1 : S = ⋃ k, Prod.mk k '' Icc (a k) (b k) := by
      ext ⟨k, x⟩
      simp [S]
    rw [h1]
    exact isCompact_iUnion fun k => isCompact_Icc.image (by fun_prop)
  -- what holds on the intervals holds near them
  let P : κ × ℝ → Prop := fun q => (∀ᶠ y in 𝓝 q.2, ContDiffAt ℝ ∞ (E q.1) y) ∧
    deriv (E q.1) q.2 ≠ 0 ∧ (∀ᶠ y in 𝓝 q.2, ContDiffAt ℝ ∞ (g q.1) y) ∧ |g q.1 q.2| < c
  have hP : ∀ᶠ q in 𝓝ˢ S, P q := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨k, x⟩ hx
    rw [hnhds, eventually_map]
    have hx' := (hE k x hx).1
    have hg' := hg k x hx
    filter_upwards [hx'.eventually_nhds, eventually_deriv_ne_zero hx'.self_of_nhds (hE k x hx).2,
      hg'.eventually_nhds, hg'.self_of_nhds.continuousAt.abs.eventually_lt_const (hgc k x hx)]
      with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hfc : ∀ q, P q → ContinuousAt f q := fun q hq => by
    rw [ContinuousAt, hnhds, tendsto_map'_iff]
    exact Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
      hq.1.self_of_nhds.continuousAt).mul continuousAt_const)
  have hang : ∀ s t : ℝ, Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) →
      (s : Real.Angle) = t := fun s t h => by
    rw [← Real.Angle.arg_toCircle s, ← Real.Angle.arg_toCircle t, Real.Angle.toCircle_coe,
      Real.Angle.toCircle_coe, Circle.coe_exp, Circle.coe_exp, h]
  -- near each point the phase determines the position
  have hloc : ∀ q, P q → ∃ r : ℂ → ℝ, r (f q) = q.2 ∧ (∀ᶠ z in 𝓝 (f q), ContDiffAt ℝ ∞ r z) ∧
      ∀ᶠ q' in 𝓝 q, q'.1 = q.1 ∧ r (f q') = q'.2 := fun q hq => by
    obtain ⟨r, h1, h2, h3⟩ := exists_phase_inverse hq.1 hq.2.1
    refine ⟨r, h1, h2, ?_⟩
    rw [hnhds, eventually_map]
    exact h3.mono fun y hy => ⟨rfl, hy⟩
  have hPS : ∀ q ∈ S, P q := fun q hq => hP.self_of_nhdsSet q hq
  obtain ⟨O, hO, hSO, hfO⟩ := InjOn.exists_isOpen_superset (f := f) (s := S)
    (fun q hq q' hq' h => Prod.ext_iff.2 (hinj _ _ _ hq _ hq' (hang _ _ h))) hS
    (fun q hq => hfc q (hPS q hq)) fun q hq => by
      obtain ⟨r, -, -, h3⟩ := hloc q (hPS q hq)
      exact ⟨_, h3, fun q₁ h₁ q₂ h₂ h => Prod.ext (h₁.1.trans h₂.1.symm)
        (h₁.2.symm.trans ((congrArg r h).trans h₂.2))⟩
  obtain ⟨C, hC, hSC, hCO⟩ := exists_compact_between hS (hO.inter isOpen_interior)
    (subset_inter hSO (subset_interior_iff_mem_nhdsSet.2 hP))
  have hCP : ∀ q ∈ C, P q := fun q hq => (interior_subset (hCO hq).2 : q ∈ {q | P q})
  have hfC : ContinuousOn f C := fun q hq => (hfc q (hCP q hq)).continuousWithinAt
  let T : ℂ → Set ℝ := fun z => {v | |v| < c ∧ ∀ q ∈ C, f q = z → v = g q.1 q.2}
  have hT : ∀ z, Convex ℝ (T z) := fun z v hv w hw s t hs ht hst => by
    refine ⟨?_, fun q hq h => ?_⟩
    · have := convex_ball (0 : ℝ) c (by simpa using hv.1) (by simpa using hw.1) hs ht hst
      simpa using this
    · rw [hv.2 q hq h, hw.2 q hq h, ← add_smul, hst, one_smul]
  obtain ⟨h, hh⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ)
    (F := ℝ) hT fun z => by
      by_cases hz : z ∈ f '' C
      · obtain ⟨q, hq, rfl⟩ := hz
        obtain ⟨r, h1, h2, h3⟩ := hloc q (hCP q hq)
        have hr : Tendsto r (𝓝 (f q)) (𝓝 q.2) := h1 ▸ h2.self_of_nhds.continuousAt
        let W := interior {q' : κ × ℝ | q'.1 = q.1 ∧ r (f q') = q'.2}
        have hW : IsClosed (f '' (C \ W)) :=
          ((hC.diff isOpen_interior).image_of_continuousOn (hfC.mono sdiff_subset)).isClosed
        have hqW : f q ∉ f '' (C \ W) := fun ⟨q', hq', h⟩ =>
          hq'.2 (hfO (hCO hq'.1).1 (hCO hq).1 h ▸ mem_interior_iff_mem_nhds.2 h3)
        obtain ⟨-, -, h4, h5⟩ := hCP q hq
        refine ⟨_, ((h2.and (hr.eventually h4)).and ((hr.eventually
          (h4.self_of_nhds.continuousAt.abs.eventually_lt_const h5)).and
            (hW.isOpen_compl.mem_nhds hqW))), fun z => g q.1 (r z), fun z hz =>
              (hz.1.2.comp z hz.1.1).contMDiffAt.contMDiffWithinAt, fun z hz => ⟨hz.2.1,
              fun q' hq' h => ?_⟩⟩
        have h6 : q' ∈ W := by
          by_contra h6
          exact hz.2.2 ⟨q', ⟨hq', h6⟩, h⟩
        obtain ⟨h7, h8⟩ := interior_subset h6
        change g q.1 (r z) = _
        rw [← h, h8, h7]
      · exact ⟨(f '' C)ᶜ, (hC.image_of_continuousOn hfC).isClosed.isOpen_compl.mem_nhds hz,
          fun _ => 0, contMDiffOn_const, fun w hw => ⟨by simpa using hc, fun q hq h =>
            absurd ⟨q, hq, h⟩ hw⟩⟩
  refine ⟨fun t => h (Complex.exp (t * Complex.I)), ?_, fun t => ?_, fun t => (hh _).1,
    fun k x hx => ?_⟩
  · exact h.contMDiff.contDiff.comp (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const))
  · simp only [Complex.ofReal_add, add_mul, Complex.exp_add]
    simp
  · have h1 : Tendsto (Prod.mk k) (𝓝 x) (𝓝 (k, x)) := (Continuous.prodMk_right k).tendsto x
    filter_upwards [h1.eventually (mem_interior_iff_mem_nhds.1 (hSC (show (k, x) ∈ S from hx)))]
      with y hy
    exact (hh _).2 (k, y) hy rfl

end FurtherProofs.ContactClass

/-
Parametrisations of oriented framed links in manifolds.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Knot.OrientedImage
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Parametrisations of oriented framed links

An oriented framed link in a manifold is kept as two sets of tangent vectors.  Parametrised links
with a field along them give the same two sets exactly if they differ by a numbering of the
components and by changes of parameter that preserve the orientation.  So the sets are the classes
of parametrised oriented framed links.

## Main results

* `Knot.Link.exists_reparam_manifold`: closed curves with the same image and direction.
* `Lasagna.OrientedFramedLink.sets_eq_iff`: the comparison.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n n' : ℕ}

namespace Knot.Link

/-- At every point of a link some smooth function on the manifold has a non-vanishing derivative
along the link. -/
theorem exists_fun_deriv_ne_zero (L : Link I M n) (i : Fin n) (t : ℝ) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ deriv (f ∘ L i) t ≠ 0 := by
  have := L.t2Space
  set x₀ := L i t with hx₀
  set e := extChartAt I x₀ with he
  have heD : MDifferentiableAt I 𝓘(ℝ, E) e x₀ :=
    mdifferentiableAt_extChartAt (mem_chart_source H x₀)
  have hw : mfderiv I 𝓘(ℝ, E) e x₀ (mfderiv 𝓘(ℝ, ℝ) I (L i) t (1 : ℝ)) ≠ 0 := by
    intro h
    refine L.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring ?_)
    exact (isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x₀)).injective
      (h.trans (map_zero _).symm)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ,
      ℓ (mfderiv I 𝓘(ℝ, E) e x₀ (mfderiv 𝓘(ℝ, ℝ) I (L i) t (1 : ℝ))) ≠ 0 :=
    SeparatingDual.exists_ne_zero (R := ℝ) (V := E) hw
  let φ : SmoothBumpFunction I x₀ := Classical.arbitrary _
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => φ x • ℓ (e x) :=
    φ.contMDiff_smul (ℓ.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (n := ∞)))
  refine ⟨_, hf, ?_⟩
  have hev : (fun x => φ x • ℓ (e x)) =ᶠ[𝓝 x₀] fun x => ℓ (e x) := by
    filter_upwards [φ.eventuallyEq_one] with x hx
    rw [hx]
    exact one_smul ℝ _
  have hcomp := mfderiv_comp t
    (hf.mdifferentiableAt (by simp) : MDifferentiableAt I 𝓘(ℝ, ℝ) _ (L i t))
    ((L.contMDiff i).mdifferentiableAt (by simp))
  have hℓe : mfderiv I 𝓘(ℝ, ℝ) (fun x => ℓ (e x)) x₀ = ℓ.comp (mfderiv I 𝓘(ℝ, E) e x₀) := by
    have h := mfderiv_comp x₀ (g := (ℓ : E → ℝ)) ℓ.differentiableAt.mdifferentiableAt heD
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
    exact h
  rw [mfderiv_eq_fderiv, ← hx₀, hev.mfderiv_eq, hℓe] at hcomp
  rw [← fderiv_apply_one_eq_deriv]
  exact fun h => hℓ ((DFunLike.congr_fun hcomp (1 : ℝ)).symm.trans h)

/-- A smooth curve in the image of a component of a link is this component after a smooth change of
parameter. -/
theorem exists_contDiff_lift (L : Link I M n) (i : Fin n) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h : range γ ⊆ range (L i)) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ t, γ t = L i (φ t) := by
  have := L.t2Space
  obtain ⟨φ, hφ, hφγ⟩ := exists_continuous_lift_of_range_subset (L.contMDiff i).continuous
    (L.periodic i) (fun s t h => (L.injective h).2) hγ.continuous h
  refine ⟨φ, contDiff_iff_contDiffAt.2 fun t₀ => ?_, hφγ⟩
  obtain ⟨f, hf, hf'⟩ := L.exists_fun_deriv_ne_zero i (φ t₀)
  have hg : ContDiff ℝ ∞ (f ∘ L i) := (hf.comp (L.contMDiff i)).contDiff
  have hgd := (hg.differentiable (by simp) (φ t₀)).hasDerivAt.hasFDerivAt_equiv hf'
  have hleft : ∀ᶠ s in 𝓝 (φ t₀), hg.contDiffAt.localInverse hgd (by simp) ((f ∘ L i) s) = s :=
    (hg.contDiffAt.hasStrictFDerivAt' hgd (by simp)).eventually_left_inverse
  have hinv : ContDiffAt ℝ ∞ (hg.contDiffAt.localInverse hgd (by simp)) ((f ∘ γ) t₀) := by
    rw [comp_apply, hφγ t₀]
    exact hg.contDiffAt.to_localInverse hgd (by simp)
  refine (ContDiffAt.comp t₀ hinv (hf.comp hγ).contDiff.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hφ.continuousAt.eventually hleft] with t ht
  rw [comp_apply, comp_apply, hφγ t]
  exact ht.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The derivative of a function along a link, from its velocity. -/
theorem deriv_comp_eq (L : Link I M n) (i : Fin n) (t : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    deriv (f ∘ L i) t = mfderiv I 𝓘(ℝ, ℝ) f (L i t) (mfderiv 𝓘(ℝ, ℝ) I (L i) t (1 : ℝ)) := by
  have h := mfderiv_comp t
    (hf.mdifferentiableAt (by simp) : MDifferentiableAt I 𝓘(ℝ, ℝ) _ (L i t))
    ((L.contMDiff i).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  rw [← fderiv_apply_one_eq_deriv]
  exact DFunLike.congr_fun h (1 : ℝ)

/-- A component of a link that lies in a component of another link, with the same direction at each
point, is this component after a change of parameter that preserves the orientation. -/
theorem exists_reparam_manifold (L : Link I M n) (i : Fin n) (L' : Link I M n') (j : Fin n')
    (h : ∀ t, ∃ s, ∃ a : ℝ, 0 < a ∧
      (⟨L' j t, mfderiv 𝓘(ℝ, ℝ) I (L' j) t (1 : ℝ)⟩ : TangentBundle I M) =
        ⟨L i s, a • mfderiv 𝓘(ℝ, ℝ) I (L i) s (1 : ℝ)⟩) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, L' j t = L i (φ t) := by
  obtain ⟨φ, hφ, hφL⟩ := L.exists_contDiff_lift i (L'.contMDiff j) (range_subset_iff.2 fun t => by
    obtain ⟨s, a, -, hs⟩ := h t
    exact ⟨s, (congrArg Bundle.TotalSpace.proj hs).symm⟩)
  have hpos : ∀ t, 0 < deriv φ t := fun t => by
    obtain ⟨s, a, ha, hs⟩ := h t
    obtain ⟨f, hf, hf'⟩ := L.exists_fun_deriv_ne_zero i (φ t)
    have hper : deriv (f ∘ L i) s = deriv (f ∘ L i) (φ t) := by
      obtain ⟨-, k, hk⟩ := L.injective (i := i) (j := i)
        ((congrArg Bundle.TotalSpace.proj hs).symm.trans (hφL t))
      rw [show s = φ t + k * (2 * Real.pi) by linarith]
      exact (deriv_periodic_of_periodic ((L.periodic i).comp f)).int_mul k (φ t)
    have h1 : deriv (f ∘ L' j) t = deriv (f ∘ L i) (φ t) * deriv φ t := by
      have hc : f ∘ L' j = (f ∘ L i) ∘ φ := funext fun t => congrArg f (hφL t)
      rw [hc]
      exact deriv_comp t ((hf.comp (L.contMDiff i)).contDiff.differentiable (by simp) _)
        (hφ.differentiable (by simp) t)
    have h2 : deriv (f ∘ L' j) t = a * deriv (f ∘ L i) (φ t) := by
      have := congrArg (fun v : TangentBundle I M => (mfderiv I 𝓘(ℝ, ℝ) f v.1 v.2 : ℝ)) hs
      rw [L'.deriv_comp_eq j t hf, ← hper, L.deriv_comp_eq i s hf]
      exact this.trans (by
        change mfderiv I 𝓘(ℝ, ℝ) f (L i s) (a • _) = _
        rw [map_smul]
        rfl)
    have h3 : deriv φ t = a := mul_left_cancel₀ hf' (by rw [← h1, h2, mul_comm])
    rwa [h3]
  -- the shift by the period, from the circle
  have hexp : ∀ s t : ℝ, Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t hst => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hst
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  have hc : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hcd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (t * Complex.I) * (1 * Complex.I)) t := fun t =>
    ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have hcφ : ∀ t : ℝ, HasDerivAt ((fun t : ℝ => Complex.exp (t * Complex.I)) ∘ φ)
      (deriv φ t • (Complex.exp (φ t * Complex.I) * (1 * Complex.I))) t := fun t =>
    (hcd (φ t)).scomp t (hφ.differentiable (by simp) t).hasDerivAt
  have hn : ∀ t : ℝ, Complex.exp (t * Complex.I) * (1 * Complex.I) ≠ 0 := fun t =>
    mul_ne_zero (Complex.exp_ne_zero _) (by simp)
  obtain ⟨ψ, hψ, hψ0, hψp, hψe⟩ := exists_reparam_of_range_subset hc
    (fun t => by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      simp [Complex.exp_two_pi_mul_I])
    (fun t => by rw [(hcd t).deriv]; exact hn t) hexp (hc.comp hφ)
    (fun t => by
      obtain ⟨-, k, hk⟩ := L.injective (i := i) (j := i)
        (((hφL _).symm.trans (L'.periodic j t)).trans (hφL t))
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
      rw [show φ (t + 2 * Real.pi) = φ t + k * (2 * Real.pi) by linarith]
      push_cast
      ring)
    (fun t => by
      rw [(hcφ t).deriv]
      exact smul_ne_zero (hpos t).ne' (hn _))
    (fun s t hst => by
      obtain ⟨k, hk⟩ := hexp _ _ hst
      refine (L'.injective (i := j) (j := j) ?_).2
      rw [hφL, hφL, show φ s = φ t + k * (2 * Real.pi) by linarith]
      exact (L.periodic i).int_mul k (φ t))
    (range_subset_iff.2 fun t => ⟨φ t, rfl⟩)
    ⟨0, φ 0, rfl, deriv φ 0, hpos 0, by rw [(hcφ 0).deriv, (hcd (φ 0)).deriv]⟩
  refine ⟨ψ, hψ, hψ0, hψp, fun t => ?_⟩
  obtain ⟨k, hk⟩ := hexp _ _ (hψe t)
  rw [hφL, show φ t = ψ t + k * (2 * Real.pi) by linarith]
  exact (L.periodic i).int_mul k (ψ t)

end Knot.Link

namespace Lasagna.OrientedFramedLink

/-- **The sets of an oriented framed link determine its parametrisation** up to a numbering of the
components and changes of parameter that preserve the orientation: two parametrised links `L`, `L'`
with the fields `ν`, `ν'` along them have the same directions and the same vectors of the fields
exactly if they differ by these. -/
theorem sets_eq_iff {L : Knot.Link I M n} {ν : Fin n → ℝ → TangentBundle I M}
    {L' : Knot.Link I M n'} {ν' : Fin n' → ℝ → TangentBundle I M}
    (hν : ∀ i, Periodic (ν i) (2 * Real.pi)) (hL : ∀ i t, (ν i t).proj = L i t)
    (hL' : ∀ i t, (ν' i t).proj = L' i t) :
    ({v : TangentBundle I M | ∃ i t, ∃ a : ℝ, 0 < a ∧
          v = ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) I (L i) t (1 : ℝ)⟩} =
        {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨L' i t, a • mfderiv 𝓘(ℝ, ℝ) I (L' i) t (1 : ℝ)⟩} ∧
      {v | ∃ i t, v = ν i t} = {v | ∃ i t, v = ν' i t}) ↔
    ∃ σ : Fin n' ≃ Fin n, ∀ j, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
      ∀ t, L' j t = L (σ j) (φ t) ∧ ν' j t = ν (σ j) (φ t) := by
  have := L.t2Space
  constructor
  · rintro ⟨ht, hf⟩
    -- every component of one link lies in one of the other
    have key : ∀ {m m' : ℕ} (K : Knot.Link I M m) (K' : Knot.Link I M m'),
        {v : TangentBundle I M | ∃ i t, ∃ a : ℝ, 0 < a ∧
          v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩} =
        {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨K' i t, a • mfderiv 𝓘(ℝ, ℝ) I (K' i) t (1 : ℝ)⟩} →
        ∀ j, ∃ i, ∀ t, ∃ s, ∃ a : ℝ, 0 < a ∧
          (⟨K' j t, mfderiv 𝓘(ℝ, ℝ) I (K' j) t (1 : ℝ)⟩ : TangentBundle I M) =
            ⟨K i s, a • mfderiv 𝓘(ℝ, ℝ) I (K i) s (1 : ℝ)⟩ := fun {m m'} K K' h j => by
      have hex : ∀ t, ∃ i s, ∃ a : ℝ, 0 < a ∧
          (⟨K' j t, mfderiv 𝓘(ℝ, ℝ) I (K' j) t (1 : ℝ)⟩ : TangentBundle I M) =
            ⟨K i s, a • mfderiv 𝓘(ℝ, ℝ) I (K i) s (1 : ℝ)⟩ := fun t =>
        h.symm.subset ⟨j, t, 1, one_pos, by rw [one_smul]⟩
      have hcl : ∀ i, IsClosed (K' j ⁻¹' range (K i)) := fun i =>
        (((K.periodic i).compact_of_continuous Real.two_pi_pos.ne'
          (K.contMDiff i).continuous).isClosed).preimage (K'.contMDiff j).continuous
      obtain ⟨i, s₀, a₀, -, h₀⟩ := hex 0
      have hcompl : (K' j ⁻¹' range (K i))ᶜ = ⋃ k : {k // k ≠ i}, K' j ⁻¹' range (K k) := by
        ext t
        simp only [mem_compl_iff, mem_preimage, mem_iUnion]
        constructor
        · intro ht
          obtain ⟨k, s, a, -, hs⟩ := hex t
          have hs' : K' j t = K k s := congrArg Bundle.TotalSpace.proj hs
          exact ⟨⟨k, fun hk => ht (hk ▸ ⟨s, hs'.symm⟩)⟩, s, hs'.symm⟩
        · rintro ⟨⟨k, hk⟩, s, hs⟩ ⟨r, hr⟩
          exact hk (K.injective (hs.trans hr.symm)).1
      have huniv : K' j ⁻¹' range (K i) = univ := IsClopen.eq_univ
        ⟨hcl i, isClosed_compl_iff.1 (hcompl ▸ isClosed_iUnion_of_finite fun k => hcl k)⟩
        ⟨0, s₀, (congrArg Bundle.TotalSpace.proj h₀).symm⟩
      refine ⟨i, fun t => ?_⟩
      obtain ⟨k, s, a, ha, hs⟩ := hex t
      obtain ⟨r, hr⟩ : K' j t ∈ range (K i) := huniv.symm.subset (mem_univ t)
      obtain rfl := (K.injective (hr.trans (congrArg Bundle.TotalSpace.proj hs))).1
      exact ⟨s, a, ha, hs⟩
    choose τ hτ using key L L' ht
    choose τ' hτ' using key L' L ht.symm
    have h₁ : ∀ j, τ' (τ j) = j := fun j => by
      obtain ⟨s, a, -, hs⟩ := hτ j 0
      obtain ⟨r, b, -, hr⟩ := hτ' (τ j) s
      exact (L'.injective ((congrArg Bundle.TotalSpace.proj hs).trans
        (congrArg Bundle.TotalSpace.proj hr) : L' j 0 = L' (τ' (τ j)) r)).1.symm
    have h₂ : ∀ i, τ (τ' i) = i := fun i => by
      obtain ⟨s, a, -, hs⟩ := hτ' i 0
      obtain ⟨r, b, -, hr⟩ := hτ (τ' i) s
      exact (L.injective ((congrArg Bundle.TotalSpace.proj hs).trans
        (congrArg Bundle.TotalSpace.proj hr) : L i 0 = L (τ (τ' i)) r)).1.symm
    refine ⟨⟨τ, τ', h₁, h₂⟩, fun j => ?_⟩
    obtain ⟨φ, hφ, hφ0, hφp, hφL⟩ := L.exists_reparam_manifold (τ j) L' j (hτ j)
    refine ⟨φ, hφ, hφ0, hφp, fun t => ⟨hφL t, ?_⟩⟩
    obtain ⟨i, s, hs⟩ := hf.symm.subset ⟨j, t, rfl⟩
    obtain ⟨rfl, k, hk⟩ := L.injective (i := i) (j := τ j) (s := s) (t := φ t)
      (by rw [← hL, ← hs, hL', hφL])
    rw [hs, show s = φ t + k * (2 * Real.pi) by linarith]
    exact (hν _).int_mul k (φ t)
  · rintro ⟨σ, hσ⟩
    choose φ hφ hφ0 hφp hφL using hσ
    have hsurj : ∀ j, Surjective (φ j) := fun j s => by
      have hadd : ∀ (k : ℕ), φ j (k * (2 * Real.pi)) = φ j 0 + k * (2 * Real.pi) ∧
          φ j (-(k * (2 * Real.pi))) = φ j 0 - k * (2 * Real.pi) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          constructor
          · have := hφp j (k * (2 * Real.pi))
            rw [ih.1] at this
            rw [show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = k * (2 * Real.pi) + 2 * Real.pi by
              push_cast; ring, this]
            ring
          · have := hφp j (-((k + 1 : ℕ) * (2 * Real.pi)))
            rw [show -(((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = -(k * (2 * Real.pi)) by
              push_cast; ring, ih.2] at this
            push_cast at this ⊢
            linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (|s - φ j 0| / (2 * Real.pi))
      rw [div_lt_iff₀ Real.two_pi_pos, abs_lt] at hk
      have hle : -(k * (2 * Real.pi)) ≤ k * (2 * Real.pi) := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) Real.two_pi_pos.le
        linarith
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc hle (hφ j).continuous.continuousOn
        (show s ∈ Icc _ _ by
          rw [(hadd k).1, (hadd k).2]
          constructor <;> linarith [hk.1, hk.2])
      exact ⟨t, ht⟩
    have hvel : ∀ j t (a : ℝ),
        (⟨L' j t, a • mfderiv 𝓘(ℝ, ℝ) I (L' j) t (1 : ℝ)⟩ : TangentBundle I M) =
          ⟨L (σ j) (φ j t),
            (a * deriv (φ j) t) • mfderiv 𝓘(ℝ, ℝ) I (L (σ j)) (φ j t) (1 : ℝ)⟩ := fun j t a => by
      have h : (L' j : ℝ → M) = L (σ j) ∘ φ j := funext fun t => (hφL j t).1
      have hd := mfderiv_comp t (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (g := L (σ j)) (f := φ j)
        ((L.contMDiff (σ j)).mdifferentiableAt (by simp))
        ((hφ j).differentiable (by simp) t).mdifferentiableAt
      have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (φ j) t (1 : ℝ) : ℝ) = deriv (φ j) t • (1 : ℝ) := by
        rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]
        exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := φ j) (x := t)
      have h2 := (DFunLike.congr_fun hd (1 : ℝ)).trans
        ((congrArg (mfderiv 𝓘(ℝ, ℝ) I (L (σ j)) (φ j t)) h1).trans (map_smul _ _ _))
      rw [h, mul_smul]
      exact congrArg (fun v => (⟨L (σ j) (φ j t), a • v⟩ : TangentBundle I M)) h2
    constructor
    · ext v
      constructor
      · rintro ⟨i, s, a, ha, rfl⟩
        obtain ⟨j, rfl⟩ := σ.surjective i
        obtain ⟨t, rfl⟩ := hsurj j s
        refine ⟨j, t, a / deriv (φ j) t, div_pos ha (hφ0 j t), ?_⟩
        rw [hvel, div_mul_cancel₀ _ (hφ0 j t).ne']
      · rintro ⟨j, t, a, ha, rfl⟩
        exact ⟨σ j, φ j t, a * deriv (φ j) t, mul_pos ha (hφ0 j t), hvel j t a⟩
    · ext v
      constructor
      · rintro ⟨i, s, rfl⟩
        obtain ⟨j, rfl⟩ := σ.surjective i
        obtain ⟨t, rfl⟩ := hsurj j s
        exact ⟨j, t, (hφL j t).2.symm⟩
      · rintro ⟨j, t, rfl⟩
        exact ⟨σ j, φ j t, (hφL j t).2⟩

end Lasagna.OrientedFramedLink

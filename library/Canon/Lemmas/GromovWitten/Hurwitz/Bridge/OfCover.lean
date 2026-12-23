/-
Every framed cover is a solution of the branch equation.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Bridge.Solution
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Genus
import Canon.Lemmas.GromovWitten.LocalDegree.CurvePoles
import Canon.Lemmas.GromovWitten.LocalDegree.PrincipalParts

/-!
# Framed covers are solutions

Every framed cover of the right genus is isomorphic to that of a solution of the branch equation.

## Main results

* `GromovWitten.FramedCover.exists_isBranchSolution`.
-/

open Set Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- The quotient of two functions with simple zeros has a limit, which is not zero. -/
theorem exists_tendsto_div {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {f f' : X → ℂ} {x : X} (h : RiemannSurface.order f x = 1) (h' : RiemannSurface.order f' x = 1) :
    ∃ c ≠ 0, Tendsto (fun y => f y / f' y) (𝓝[≠] x) (𝓝 c) := by
  set χ := chartAt ℂ x
  have hx : x ∈ χ.source := mem_chart_source ℂ x
  have h1 : meromorphicOrderAt (f ∘ χ.symm) (χ x) = 1 := h
  have h1' : meromorphicOrderAt (f' ∘ χ.symm) (χ x) = 1 := h'
  have hm := meromorphicAt_of_meromorphicOrderAt_ne_zero (h1.trans_ne one_ne_zero)
  have hm' := meromorphicAt_of_meromorphicOrderAt_ne_zero (h1'.trans_ne one_ne_zero)
  have h0 : meromorphicOrderAt ((f ∘ χ.symm) / (f' ∘ χ.symm)) (χ x) = 0 := by
    rw [div_eq_mul_inv, meromorphicOrderAt_mul hm hm'.inv, meromorphicOrderAt_inv, h1, h1']
    rfl
  obtain ⟨c, hc, hlim⟩ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hm.div hm')).2 h0
  refine ⟨c, hc, (hlim.comp (tendsto_chartAt_nhdsNE x)).congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (χ.open_source.mem_nhds hx)] with y hys
  exact congrArg (fun w => f w / f' w) (χ.left_inv hys)

/-- The first coefficient of principal parts. -/
theorem tendsto_principalParts_mul_pow {n : ℕ} {μ : Fin n → ℕ} {X : Type*} {l : Filter X}
    (hμ : ∀ i, 0 < μ i) (p : ∀ i, Fin (μ i) → ℂ) {z : Fin n → X → ℂ} {i : Fin n}
    (hz : Tendsto (z i) l (𝓝[≠] 0)) :
    Tendsto (fun y => principalParts p z i y * z i y ^ μ i) l
      (𝓝 (p i ⟨μ i - 1, Nat.sub_lt (hμ i) one_pos⟩)) := by
  have h0 : Tendsto (z i) l (𝓝 0) := hz.mono_right nhdsWithin_le_nhds
  have h1 : Tendsto (fun y => ∑ j : Fin (μ i), p i j * z i y ^ (μ i - (j.1 + 1))) l
      (𝓝 (∑ j : Fin (μ i), p i j * 0 ^ (μ i - (j.1 + 1)))) :=
    tendsto_finsetSum _ fun j _ => (h0.pow _).const_mul _
  rw [Finset.sum_eq_single ⟨μ i - 1, Nat.sub_lt (hμ i) one_pos⟩ (fun j _ hj => by
    have : μ i - (j.1 + 1) ≠ 0 := fun h => hj (Fin.ext (by
      have := j.2
      simp only
      omega))
    rw [zero_pow this, mul_zero]) fun h => absurd (Finset.mem_univ _) h] at h1
  have hμi := hμ i
  rw [show μ i - (μ i - 1 + 1) = 0 by omega, pow_zero, mul_one] at h1
  refine h1.congr' ((tendsto_nhdsWithin_iff.1 hz).2.mono fun y (hy : z i y ≠ 0) => ?_)
  simp only [principalParts, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ hy j.2, mul_assoc, mul_comm (z i y ^ μ i)]

variable {g n r N : ℕ} {μ : Fin n → ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}
  {β : Fin r → ℂ}

/-- **Every framed cover is a solution** of the branch equation. -/
theorem FramedCover.exists_isBranchSolution (K : FramedCover β μ) (hz : IsMarkCoordinates N z)
    (hμ : ∀ i, 0 < μ i) (hβ : Injective β) (hr : r + 2 = 2 * g + n + ∑ i, μ i)
    (hg : 2 < 2 * g + n) :
    ∃ (D : StableNodalCurve g n) (v : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (f : D.carrier → ℂ)
      (h : IsBranchSolution D (z D) β v f) (e : RiemannSurface.Biholomorph K.carrier D.carrier),
        K.IsIso (h.cover hz hμ hβ) e := by
  obtain ⟨D, e, hD, hm⟩ := K.exists_stableNodalCurve hr hg
  -- the function on the curve
  have hF : IsSimpleCover D.mark μ (K.toFun ∘ e.toEquiv.symm) fun j => e.toEquiv (K.crit j) := by
    refine IsSimpleCover.of_comp e (m := K.pole) ?_ hm
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using K.isSimpleCover
  obtain ⟨p, f, hf, hpol⟩ := hF.exists_isPolarFunction hD (hz.mdifferentiableAt D)
    (hz.apply_mark D) fun i => by
      rw [hz.curveDeriv_mark]
      exact one_ne_zero
  -- the tangent vectors
  have hu : ∀ i, ∃ u ≠ 0, Tendsto (fun x => z D i (e.toEquiv x) / K.coord i x) (𝓝[≠] K.pole i)
      (𝓝 u) := fun i => exists_tendsto_div (by
        rw [order_comp_biholomorph e (z D i), ← hm, hz.order_mark]) (K.order_coord i)
  choose u hu0 hu using hu
  have he : ∀ i, Tendsto e.toEquiv (𝓝[≠] K.pole i) (𝓝[≠] D.mark i) := fun i => by
    rw [hm]
    exact tendsto_nhdsWithin_iff.2 ⟨((biholHomeomorph e).continuous.tendsto _).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x hx h => hx (e.toEquiv.injective h)⟩
  have hfK : ∀ x ∉ range K.pole, f (e.toEquiv x) = K.toFun x := fun x hx => by
    rw [hf _ fun i hi => hx ⟨i, e.toEquiv.injective ((hm i).symm.trans hi)⟩, Function.comp_apply,
      Equiv.symm_apply_apply]
  have hoff : ∀ i, ∀ᶠ x in 𝓝[≠] K.pole i, x ∉ range K.pole := fun i => by
    have hfin : (range K.pole \ {K.pole i}).Finite := (finite_range _).sdiff
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with x hx hx' h
    exact hx' ⟨h, hx⟩
  have hlead : ∀ i, p i ⟨μ i - 1, Nat.sub_lt (hμ i) one_pos⟩ = u i ^ μ i := fun i => by
    have hne := neBot_nhdsNE (K.pole i)
    have h1 := tendsto_principalParts_mul_pow hμ p (hz.tendsto_mark D i)
    have h2 := ((hpol.sub i).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {D.mark i}ᶜ))).mul
        (((hz.tendsto_mark D i).mono_right nhdsWithin_le_nhds).pow (μ i))
    rw [zero_pow (hμ i).ne', mul_zero] at h2
    have h3 := (h1.add h2).comp (he i)
    rw [add_zero] at h3
    have h4 := (K.tendsto_coord i).mul ((hu i).pow (μ i))
    rw [one_mul] at h4
    refine tendsto_nhds_unique h3 (h4.congr' ?_)
    filter_upwards [hoff i, (hu i).eventually_ne (hu0 i)] with x hx hx0
    have hc : K.coord i x ≠ 0 := fun h => hx0 (by rw [h, div_zero])
    rw [Function.comp_apply, ← add_mul, add_sub_cancel, hfK x hx, mul_assoc, ← mul_pow,
      mul_div_cancel₀ _ hc]
  set v : ∀ i, ℂ × (Fin (μ i - 1) → ℂ) := fun i =>
    (u i, fun j => p i ⟨j, by omega⟩ / u i ^ (j.1 + 1))
  have hv : polarCoordinates v = p := by
    funext i j
    have hj := j.2
    unfold polarCoordinates
    split_ifs with h
    · exact div_mul_cancel₀ _ (pow_ne_zero _ (hu0 i))
    · obtain rfl : j = ⟨μ i - 1, Nat.sub_lt (hμ i) one_pos⟩ := Fin.ext (by simp only; omega)
      rw [one_mul, hlead]
      exact congrArg (u i ^ ·) (Nat.sub_add_cancel (hμ i))
  have hpol' : IsPolarFunction D (polarParts v (z D)) f := by
    rwa [polarParts_eq_principalParts hμ, hv]
  have hcrit : ∀ j, f (e.toEquiv (K.crit j)) = β j := fun j => by
    rw [hfK _ fun ⟨i, hi⟩ => K.isSimpleCover.mark_ne i j hi, K.apply_crit]
  have h : IsBranchSolution D (z D) β v f := ⟨hpol', by
    refine ((hF.congr hf).branchDivisor_eq hD hu0).trans ?_
    simp only [hcrit]⟩
  refine ⟨D, v, f, h, e, fun i => (hm i).symm, hfK, fun i => ?_⟩
  have h1 := (hu i).div_const (u i)
  rw [div_self (hu0 i)] at h1
  exact h1.congr fun x => div_right_comm _ _ _

end GromovWitten

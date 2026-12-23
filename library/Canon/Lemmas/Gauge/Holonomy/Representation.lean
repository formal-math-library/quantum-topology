/-
The holonomy of a flat connection is its transport along smooth paths.
-/
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.Gauge.Holonomy.Existence
import Canon.Lemmas.Gauge.WilsonLoop
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Subpath

/-!
# The transport of a flat connection and its holonomy

If `τ` is the transport of a flat `SU(2)`-connection `A`, then along a smooth path `Γ` the map
`t ↦ τ(Γ|[0, t])` solves `k' = k A (Γ')`, and it is the only solution with the initial value `1`;
its inverse solves the equation of parallel transport of `d + A`.  So `τ.holonomyHom`, which takes
a class to the inverse of the transport, is the holonomy representation of `A`.

## Main results

* `Gauge.IsTransport.hasHolonomyAlong`: the holonomy along a smooth path.
* `Gauge.IsTransport.hasHolonomy`: the holonomy representation.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set Filter

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- Along a smooth path, the inverses of the transports of its initial pieces solve the equation
of parallel transport. -/
theorem IsTransport.hasDerivWithinAt_inv_subpath (hA : A.IsFlat) (hτ : IsTransport A τ) {x y : M}
    (γ : Path x y) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ => star ((τ.toFun (γ.subpath 0 (Set.projIcc 0 1 zero_le_one t)) :
        specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
      (-(A (γ.extend t₀) ![mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) t₀ (1 : ℝ)]) *
        star ((τ.toFun (γ.subpath 0 (Set.projIcc 0 1 zero_le_one t₀)) :
          specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) (Icc 0 1) t₀ := by
  obtain ⟨U, u, hU, -, hxU, hu⟩ := exists_isPrimitiveOn A hA (γ.extend t₀)
  set s₀ := Set.projIcc 0 1 zero_le_one t₀ with hs₀
  have hext : ∀ t ∈ Icc (0 : ℝ) 1, γ.extend t = γ (Set.projIcc 0 1 zero_le_one t) :=
    fun t _ => rfl
  set C : specialUnitaryGroup (Fin 2) ℂ := u (γ s₀) * (τ.toFun (γ.subpath 0 s₀))⁻¹ with hC
  have hnhds : γ.extend ⁻¹' U ∈ 𝓝 t₀ :=
    γ.continuous_extend.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, dist t t₀ < ε →
      star ((τ.toFun (γ.subpath 0 (Set.projIcc 0 1 zero_le_one t)) :
          specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        star (u (γ.extend t) : Matrix (Fin 2) (Fin 2) ℂ) *
          (C : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro t ht htε
    set s := Set.projIcc 0 1 zero_le_one t with hs
    have hsub : ∀ r, γ.subpath s₀ s r ∈ U := fun r => by
      have hr : γ.subpath s₀ s r ∈ range (γ.subpath s₀ s) := mem_range_self r
      rw [γ.range_subpath] at hr
      obtain ⟨w, hw, hw'⟩ := hr
      rw [← hw', ← Path.extend_extends' γ w]
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      rw [Real.dist_eq] at htε
      have h1 : (s₀ : ℝ) = t₀ := by simp [hs₀, Set.projIcc_of_mem _ ht₀]
      have h2 : (s : ℝ) = t := by simp [hs, Set.projIcc_of_mem _ ht]
      have hw2 : (w : ℝ) ∈ uIcc (s₀ : ℝ) (s : ℝ) := by
        simp only [mem_uIcc] at hw ⊢
        exact_mod_cast hw
      rw [h1, h2] at hw2
      exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hw2) htε
    have hτt : τ.toFun (γ.subpath 0 s) = C⁻¹ * u (γ s) := by
      rw [← τ.map_homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 s₀ s⟩, τ.map_trans,
        hτ hU hu _ hsub, hC, mul_inv_rev, inv_inv]
      group
    rw [hτt, hext t ht, Submonoid.coe_mul, star_mul, coe_inv_specialUnitaryGroup, star_star]
  have hud : HasDerivWithinAt (fun t => (u (γ.extend t) : Matrix (Fin 2) (Fin 2) ℂ))
      ((u (γ.extend t₀) : Matrix (Fin 2) (Fin 2) ℂ) *
        A (γ.extend t₀) ![mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) t₀ (1 : ℝ)])
      (Icc 0 1) t₀ := by
    have h := hasDerivWithinAt_comp_path (u := fun y => (u y : Matrix (Fin 2) (Fin 2) ℂ))
      ((hu.contMDiffAt _ hxU).mdifferentiableAt (by simp))
      ((hγ t₀ ht₀).mdifferentiableWithinAt (by simp))
    rwa [hu.deriv_eq _ hxU] at h
  have hd := (hud.star.mul_const (C : Matrix (Fin 2) (Fin 2) ℂ))
  have hev : (fun t : ℝ => star ((τ.toFun (γ.subpath 0 (Set.projIcc 0 1 zero_le_one t)) :
        specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝[Icc 0 1] t₀]
      fun t => star (u (γ.extend t) : Matrix (Fin 2) (Fin 2) ℂ) *
        (C : Matrix (Fin 2) (Fin 2) ℂ) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hε)]
      with t ht htε
    exact hloc t ht htε
  have h0 := hloc t₀ ht₀ (by simpa using hε)
  refine (hd.congr_of_eventuallyEq hev h0).congr_deriv ?_
  rw [star_mul, star_connection_apply, ← hs₀] at *
  rw [h0, mul_assoc]

/-- **The holonomy along a smooth path** is the transport of the path. -/
theorem IsTransport.hasHolonomyAlong (hA : A.IsFlat) (hτ : IsTransport A τ) {x y : M}
    (γ : Path x y) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) :
    A.HasHolonomyAlong γ.extend
      ((τ.toFun γ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  set k : ℝ → specialUnitaryGroup (Fin 2) ℂ :=
    fun t => τ.toFun (γ.subpath 0 (Set.projIcc 0 1 zero_le_one t)) with hk
  have hd := fun t (ht : t ∈ Icc (0 : ℝ) 1) => hτ.hasDerivWithinAt_inv_subpath hA γ hγ ht
  have hcast : ∀ {a b a' b' : M} (p : Path a b) (ha : a' = a) (hb : b' = b),
      τ.toFun (p.cast ha hb) = τ.toFun p := by
    intro a b a' b' p ha hb
    subst ha hb
    rfl
  have hk0 : k 0 = 1 := by
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) :=
      Set.projIcc_left _
    simp only [hk]
    rw [h0, Path.subpath_self, τ.map_refl]
  have hk1 : k 1 = τ.toFun γ := by
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) :=
      Set.projIcc_right _
    simp only [hk]
    rw [h1, Path.subpath_zero_one, hcast]
  set v := fun s => A (γ.extend s) ![mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) s (1 : ℝ)]
  have hd' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => (k r : Matrix (Fin 2) (Fin 2) ℂ))
      ((k t : Matrix (Fin 2) (Fin 2) ℂ) * v t) (Icc 0 1) t := fun t ht => by
    have h2 := (hd t ht).star
    simp only [star_star, star_mul, star_neg, star_connection_apply, neg_neg] at h2
    exact h2
  refine ⟨hγ, fun t => (k t : Matrix (Fin 2) (Fin 2) ℂ), by simp [hk0], hd',
    fun g hg0 hg t ht => ?_, by simp only [hk1]⟩
  have hconst : g t * star (k t : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    have hk' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun r => g r * star (k r : Matrix (Fin 2) (Fin 2) ℂ)) 0 (Icc 0 1) s := by
      intro s hs
      refine ((hg s hs).mul (hd s hs)).congr_deriv ?_
      simp only [neg_mul, mul_neg, mul_assoc]
      abel
    have h := constant_of_derivWithin_zero
      (fun s hs => (hk' s hs).differentiableWithinAt)
      (fun s hs => (hk' s (Ico_subset_Icc_self hs)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s (Ico_subset_Icc_self hs))) t ht
    rw [h, hg0, hk0]
    simp
  have hkk : star (k t : Matrix (Fin 2) (Fin 2) ℂ) * (k t : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (k t).2.1
  calc g t = g t * (star (k t : Matrix (Fin 2) (Fin 2) ℂ) * (k t : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [hkk, mul_one]
    _ = (k t : Matrix (Fin 2) (Fin 2) ℂ) := by rw [← mul_assoc, hconst, one_mul]

/-- **The holonomy representation of a flat connection** is that of its transport. -/
theorem IsTransport.hasHolonomy (hA : A.IsFlat) (hτ : IsTransport A τ) (x₀ : M) :
    A.HasHolonomy x₀ (τ.holonomyHom x₀) :=
  fun γ hγ => by
    rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm) =
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ from rfl, map_inv,
      PathTransport.holonomyHom_mk, inv_inv]
    exact hτ.hasHolonomyAlong hA γ hγ

end

end Gauge

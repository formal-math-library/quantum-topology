/-
Gauge transformations conjugate holonomy.
-/
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Gauge.GaugeEquivalence
import Canon.Lemmas.Gauge.WilsonLoop
import Canon.Lemmas.Manifold.SmoothLoopRepresentative

/-!
# Gauge transformations conjugate holonomy

If the gauge transformation `g` carries `A` to `A'` and `A` has holonomy `h` along a path, then
`A'` has holonomy `g(start)⁻¹ h g(end)` along it.  So gauge equivalent connections have conjugate
holonomy representations.  The group of matrices is arbitrary.

## Main statements

* `Gauge.Connection.HasHolonomyAlong.of_carries`
* `Gauge.Connection.HasHolonomy.of_carries`
* `Gauge.Connection.HasHolonomy.exists_conj`
* `Gauge.Connection.HasHolonomy.eq_of_hasHolonomy`
-/

open scoped Manifold ContDiff

open Set Manifold

noncomputable section

namespace Gauge.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}
  {A A' : Connection I M G}

/-- A gauge transformation conjugates the holonomy along a path by its values at the ends. -/
theorem HasHolonomyAlong.of_carries {g : GaugeTransformation I M G} (hA : g.Carries A A')
    {Γ : ℝ → M} {h : 𝔸} (hh : A.HasHolonomyAlong Γ h) :
    A'.HasHolonomyAlong Γ (Ring.inverse (g (Γ 0)) * h * g (Γ 1)) := by
  obtain ⟨hΓ, k, hk0, hkd, hku, rfl⟩ := hh
  set v := fun t => mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)
  set D : ℝ → 𝔸 := fun t =>
    NormedSpace.fromTangentSpace (g (Γ t)) (mfderiv I 𝓘(ℝ, 𝔸) g (Γ t) (v t))
  set a : ℝ → 𝔸 := fun t => A (Γ t) ![v t]
  set R : ℝ → 𝔸 := fun t => Ring.inverse (g (Γ t)) with hR
  have ha' : ∀ t, A' (Γ t) ![v t] = R t * a t * g (Γ t) + R t * D t := fun t => hA (Γ t) (v t)
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => g (Γ s)) (D t) (Icc 0 1) t :=
    fun t ht => hasDerivWithinAt_comp_path ((g.smooth' _).mdifferentiableAt (by simp))
      ((hΓ t ht).mdifferentiableWithinAt (by simp))
  have hRd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt R (-(R t * D t * R t)) (Icc 0 1) t := fun t ht => by
    obtain ⟨u, hu⟩ := g.isUnit' (Γ t)
    have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu] at hi
    refine (hi.comp_hasDerivWithinAt t (hgd t ht)).congr_deriv ?_
    simp [hR, ← hu]
  have hl : ∀ t, R t * g (Γ t) = 1 := fun t => Ring.inverse_mul_cancel _ (g.isUnit' _)
  have hr : ∀ t, g (Γ t) * R t = 1 := fun t => Ring.mul_inverse_cancel _ (g.isUnit' _)
  refine ⟨hΓ, fun t => R 0 * k t * g (Γ t), ?_, fun t ht => ?_, fun l hl0 hld t ht => ?_, rfl⟩
  · simpa [hk0] using hl 0
  · refine (((hkd t ht).const_mul (R 0)).mul (hgd t ht)).congr_deriv ?_
    rw [ha' t]
    calc R 0 * (k t * a t) * g (Γ t) + R 0 * k t * D t
        = R 0 * k t * ((g (Γ t) * R t) * a t * g (Γ t) + (g (Γ t) * R t) * D t) := by
          rw [hr]; noncomm_ring
      _ = R 0 * k t * g (Γ t) * (R t * a t * g (Γ t) + R t * D t) := by noncomm_ring
  · have hc : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => g (Γ 0) * l r * R r)
        (g (Γ 0) * l s * R s * a s) (Icc 0 1) s := fun s hs => by
      have hl' := hld s hs
      rw [ha' s] at hl'
      refine ((hl'.const_mul (g (Γ 0))).mul (hRd s hs)).congr_deriv ?_
      calc g (Γ 0) * (l s * (R s * a s * g (Γ s) + R s * D s)) * R s +
            g (Γ 0) * l s * -(R s * D s * R s)
          = g (Γ 0) * l s * R s * a s * (g (Γ s) * R s) := by noncomm_ring
        _ = g (Γ 0) * l s * R s * a s := by rw [hr, mul_one]
    have heq : g (Γ 0) * l t * R t = k t := hku _ (by simpa [hl0] using hr 0) hc ht
    calc l t = (R 0 * g (Γ 0)) * l t * (R t * g (Γ t)) := by rw [hl, hl, one_mul, mul_one]
      _ = R 0 * (g (Γ 0) * l t * R t) * g (Γ t) := by noncomm_ring
      _ = R 0 * k t * g (Γ t) := by rw [heq]

/-- If `ρ` is the holonomy representation of `A`, then any homomorphism with the values
`g(x₀)⁻¹ ρ c g(x₀)` is that of the transformed connection. -/
theorem HasHolonomy.of_carries {g : GaugeTransformation I M G} (hA : g.Carries A A') {x₀ : M}
    {ρ ρ' : FundamentalGroup M x₀ →* G} (h : A.HasHolonomy x₀ ρ)
    (hρ : ∀ c, (ρ' c : 𝔸) = Ring.inverse (g x₀) * ρ c * g x₀) : A'.HasHolonomy x₀ ρ' :=
  fun γ hγ => by
    have := (h γ hγ).of_carries hA
    rwa [γ.extend_one, γ.extend_zero, ← hρ] at this

/-- Gauge equivalent connections have conjugate holonomy representations. -/
theorem HasHolonomy.exists_conj (hA : GaugeEquivalent A A') {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* G} (h : A.HasHolonomy x₀ ρ) :
    ∃ c ∈ G, IsUnit c ∧ Ring.inverse c ∈ G ∧ ∃ ρ' : FundamentalGroup M x₀ →* G,
      A'.HasHolonomy x₀ ρ' ∧ ∀ x, (ρ' x : 𝔸) = Ring.inverse c * ρ x * c := by
  obtain ⟨g, hg⟩ := hA
  have hr : g x₀ * Ring.inverse (g x₀) = 1 := Ring.mul_inverse_cancel _ (g.isUnit' x₀)
  have hl : Ring.inverse (g x₀) * g x₀ = 1 := Ring.inverse_mul_cancel _ (g.isUnit' x₀)
  let ρ' : FundamentalGroup M x₀ →* G :=
    { toFun := fun x => ⟨Ring.inverse (g x₀) * ρ x * g x₀,
        G.mul_mem (G.mul_mem (g.inverse_mem' x₀) (ρ x).2) (g.mem' x₀)⟩
      map_one' := Subtype.ext <| by
        change Ring.inverse (g x₀) * ((ρ 1 : G) : 𝔸) * g x₀ = 1
        rw [map_one, Submonoid.coe_one, mul_one, hl]
      map_mul' := fun x y => Subtype.ext <| by
        simp only [map_mul, Submonoid.coe_mul]
        calc Ring.inverse (g x₀) * ((ρ x : 𝔸) * ρ y) * g x₀
            = Ring.inverse (g x₀) * ρ x * (g x₀ * Ring.inverse (g x₀)) * ρ y * g x₀ := by
              rw [hr, mul_one]; noncomm_ring
          _ = _ := by noncomm_ring }
  exact ⟨g x₀, g.mem' x₀, g.isUnit' x₀, g.inverse_mem' x₀, ρ', h.of_carries hg fun _ => rfl,
    fun _ => rfl⟩

omit [CompleteSpace 𝔸] in
/-- A connection has at most one holonomy representation at a point: every class of loops has a
smooth representative. -/
theorem HasHolonomy.eq_of_hasHolonomy {x₀ : M} {ρ ρ' : FundamentalGroup M x₀ →* G}
    (h : A.HasHolonomy x₀ ρ) (h' : A.HasHolonomy x₀ ρ') : ρ = ρ' := by
  refine MonoidHom.ext fun c => Subtype.ext ?_
  obtain ⟨δ, hδ, hc⟩ := exists_contMDiffOn_loop_homotopic (I := I) c⁻¹
  have e : c = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ.symm) :=
    inv_injective <| hc.symm.trans (inv_inv _).symm
  rw [e]
  exact (h δ hδ).unique (h' δ hδ)

end Gauge.Connection

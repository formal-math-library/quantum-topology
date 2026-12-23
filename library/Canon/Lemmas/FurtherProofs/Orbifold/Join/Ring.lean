/-
Products of closed two-orbifolds and the circle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.PlaneMap

/-!
# Products of two-orbifolds and the circle

In polar coordinates the product of a closed two-orbifold `S` and the punctured plane is a cylinder
over the product of `S` and the circle.

## Main definitions

* `FurtherProofs.Orbifold.Join.IsRing K G k n`: the slices `K` are the product of `S` and the
  circle.
* `FurtherProofs.Orbifold.Join.ring k`: polar coordinates.

## Main results

* `FurtherProofs.Orbifold.Join.eq_of_ring_eq`: polar coordinates are unique.
* `FurtherProofs.Orbifold.Join.isCoveredAt_ring`: polar coordinates keep bundles which come from
  `S`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Function Real

noncomputable section

namespace FurtherProofs.Orbifold.Join

open SliceType

variable {S : Type*}

/-- Polar coordinates of the plane: the circle of radius `exp (2 * π * t)` belongs to the time
`t`. -/
def ring {X : Type*} (k : X → S × Circle) (p : ℝ × X) : ℝ × ℝ × S :=
  (((exp (2 * π * p.1) : ℝ) * (k p.2).2 : ℂ).im, ((exp (2 * π * p.1) : ℝ) * (k p.2).2 : ℂ).re,
    (k p.2).1)

variable {X : Type*} {k : X → S × Circle} {p : ℝ × X}

theorem toPlane_ring : toPlane (ring k p) = (exp (2 * π * p.1) : ℝ) * (k p.2).2 := rfl

theorem norm_toPlane_ring : ‖toPlane (ring k p)‖ = exp (2 * π * p.1) := by
  rw [toPlane_ring, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    norm_of_nonneg (exp_pos _).le]

theorem toPlane_ring_ne_zero : toPlane (ring k p) ≠ 0 :=
  norm_pos_iff.1 ((exp_pos _).trans_eq norm_toPlane_ring.symm)

/-- Polar coordinates are unique. -/
theorem eq_of_ring_eq {X' : Type*} {k' : X' → S × Circle} {p' : ℝ × X'}
    (h : ring k p = ring k' p') : p.1 = p'.1 ∧ k p.2 = k' p'.2 := by
  have h1 : exp (2 * π * p.1) = exp (2 * π * p'.1) :=
    norm_toPlane_ring.symm.trans ((congrArg (‖toPlane ·‖) h).trans norm_toPlane_ring)
  have h2 : ((exp (2 * π * p.1) : ℝ) * (k p.2).2 : ℂ) = (exp (2 * π * p'.1) : ℝ) * (k' p'.2).2 :=
    congrArg toPlane h
  rw [← h1] at h2
  exact ⟨mul_left_cancel₀ two_pi_pos.ne' (exp_injective h1), Prod.ext (congrArg (fun p => p.2.2) h)
    (Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (exp_pos _).ne') h2))⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace S]
  [OrbifoldSpace J S] {T : MetricFrame J S 2}

/-- **Polar coordinates** keep bundles which come from the two-orbifold. -/
theorem isCoveredAt_ring {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [OrbifoldSpace I' X] {T' : MetricFrame I' X 3} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V}
    {F : MetricBundle T' V} {U : X → V ≃ₗᵢ[ℝ] V} {θ : X → ℝ}
    (h1 : ∀ᶠ z in 𝓝 p.2, (k z).2 = Circle.exp (-(2 * π * θ z)))
    (h2 : F.IsCoveredAt G.cylinder (fun z => (θ z, (k z).1)) U p.2) :
    F.cylinder.IsCoveredAt G.cylinder.cylinder (ring k) (fun p => U p.2) p := by
  obtain ⟨t, x⟩ := p
  let g (w : ℂ) : ℂ := Complex.exp (-(2 * π * Complex.I) * w)
  have hg (w : ℂ) : HasDerivAt g (g w * (-(2 * π * Complex.I) * 1)) w :=
    ((hasDerivAt_id w).const_mul _).cexp
  have h3 := G.agreesAt_planeMap_of_analyticAt (f := g) (p := (t, θ x, (k x).1))
    (by fun_prop) (by
      rw [(hg _).deriv]
      exact mul_ne_zero (Complex.exp_ne_zero _) (by simp [pi_ne_zero]))
  refine (MetricBundle.AgreesAt.comp_isCoveredAt (a := Prod.map id fun z => (θ z, (k z).1))
    (w := (t, x)) h3 (h2.prodMap t)).congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually h1] with q hq
  have h4 : toPlane (ring k q) = g ⟨θ q.2, q.1⟩ := by
    rw [toPlane_ring, hq, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
    refine congrArg Complex.exp (Complex.ext ?_ ?_) <;> simp
  exact Prod.ext (congrArg Complex.im h4) (Prod.ext (congrArg Complex.re h4) rfl)

variable {𝒮 : Type*} [SliceType 𝒮] {η : Type}

/-- The slices `K` are the product of the closed two-orbifold `S` and the circle, by the maps `k`,
with the bundle which comes from `S`, by the isomorphisms `n` of the fibres. -/
structure IsRing (K : η → 𝒮) (G : QuaternionBundle T) (k : ∀ j, (datum (K j)).Slice → S × Circle)
    (n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  isCoveredAt (j : η) (x : (datum (K j)).Slice) : ∃ θ : (datum (K j)).Slice → ℝ,
    (∀ᶠ z in 𝓝 x, (k j z).2 = Circle.exp (-(2 * π * θ z))) ∧
      (datum (K j)).bundle.IsCoveredAt G.cylinder.toMetricBundle (fun z => (θ z, (k j z).1)) (n j) x
  map_mul (j : η) (x : (datum (K j)).Slice) (p q : ℍ[ℝ]) : n j x (p * q) = n j x p * n j x q
  bijective : Bijective fun p : Σ j, (datum (K j)).Slice => k p.1 p.2

namespace IsRing

variable {K : η → 𝒮} {G : QuaternionBundle T} {k : ∀ j, (datum (K j)).Slice → S × Circle}
  {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsRing K G k n)
include h

theorem injective_ring :
    Injective fun p : Σ j, ℝ × (datum (K j)).Slice => ring (k p.1) p.2 := by
  rintro ⟨j, t, x⟩ ⟨j', t', x'⟩ h1
  obtain ⟨h2, h3⟩ := eq_of_ring_eq h1
  obtain rfl : t = t' := h2
  obtain ⟨⟩ := @h.bijective.1 ⟨j, x⟩ ⟨j', x'⟩ h3
  rfl

theorem exists_ring_eq {q : ℝ × ℝ × S} (hq : toPlane q ≠ 0) : ∃ j p, ring (k j) p = q := by
  have h0 : 0 < ‖toPlane q‖ := norm_pos_iff.2 hq
  have h1 : ‖toPlane q / ‖toPlane q‖‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self h0.ne']
  obtain ⟨⟨j, x⟩, hx⟩ := h.bijective.2 (q.2.2, ⟨_, mem_sphere_zero_iff_norm.2 h1⟩)
  have hx : k j x = _ := hx
  have h2 : toPlane (ring (k j) (log ‖toPlane q‖ / (2 * π), x)) = toPlane q := by
    rw [toPlane_ring, hx, mul_div_cancel₀ _ two_pi_pos.ne', exp_log h0]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')
  exact ⟨j, _, Prod.ext (congrArg Complex.im h2) (Prod.ext (congrArg Complex.re h2)
    (congrArg Prod.fst hx))⟩

/-- Polar coordinates of the slices keep the bundles. -/
theorem isCoveredAt_ring (j : η) (p : ℝ × (datum (K j)).Slice) :
    (datum (K j)).bundle.cylinder.IsCoveredAt G.cylinder.cylinder.toMetricBundle (ring (k j))
      (fun p => n j p.2) p := by
  obtain ⟨θ, h1, h2⟩ := h.isCoveredAt j p.2
  exact Join.isCoveredAt_ring h1 h2

end IsRing

end FurtherProofs.Orbifold.Join

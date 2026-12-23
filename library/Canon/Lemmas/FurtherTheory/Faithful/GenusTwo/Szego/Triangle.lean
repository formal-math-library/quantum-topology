/-
Compositions of the Szegő kernel along a triangle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Extension
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Symmetry

/-!
# Triangles of the Szegő kernel

The composition `S(p, q) S(q, r) S(r, p)` of the Szegő kernel along a triangle is an invariant form
in `q`, with values in the endomorphisms of the fibre at `p`, whose poles are scalars.

## Main definitions

* `FurtherTheory.Faithful.Szego.triangle`.

## Main results

* `FurtherTheory.Faithful.Szego.exists_differential_triangle`: the part without poles is a
  holomorphic differential.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S S' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q r z : ℂ}

/-- The composition of the Szegő kernel along a triangle. -/
def triangle (S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (p r q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  S p q * S q r * S r p

/-- The product of two matrices with holomorphic entries has holomorphic entries. -/
theorem analyticAt_mul {M N : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) z) (hN : ∀ i j, AnalyticAt ℂ (fun z => N z i j) z)
    (i j : Fin 2) : AnalyticAt ℂ (fun z => (M z * N z) i j) z := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hM i 0).mul (hN 0 j)).add ((hM i 1).mul (hN 1 j))

/-- A linear function of a matrix with holomorphic entries is holomorphic. -/
theorem analyticAt_linear {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) z) (l : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) :
    AnalyticAt ℂ (fun z => l (M z)) z := by
  have e : (fun z => l (M z)) = fun z => ∑ i, ∑ j, M z i j * l (Matrix.single i j 1) :=
    funext fun z => by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (M z)]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  simp only [Fin.sum_univ_two]
  exact (((hM 0 0).mul analyticAt_const).add ((hM 0 1).mul analyticAt_const)).add
    (((hM 1 0).mul analyticAt_const).add ((hM 1 1).mul analyticAt_const))

/-- The composition along a triangle is an invariant form. -/
theorem triangle_moebius (hS : IsSzegoKernel ι ρ S) (hp : p ∈ upperHalfPlaneSet)
    (hr : r ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet) (γ : Γ) :
    triangle S p r (moebius (ι γ) q) = automorphyFactor (ι γ) q ^ 2 • triangle S p r q := by
  have hu : star (ρ γ).1 * (ρ γ).1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).1
  rw [triangle, triangle, hS.right γ p hp q hq, hS.left γ q hq r hr, smul_mul_smul_comm, ← sq,
    mul_assoc (S p q), ← mul_assoc (star _), hu, one_mul, smul_mul_assoc]

/-- The Szegő kernel composed with itself in the other direction is a scalar. -/
theorem mul_swap (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) :
    S p r * S r p = -(S p r).det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [hS.swap h hfree hp hr, mul_neg, Matrix.mul_adjugate, neg_smul]

/-- The pole of the composition at the first point is a scalar. -/
theorem exists_pole_triangle (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hpr : ∀ γ, moebius (ι γ) r ≠ p)
    (l : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) :
    ∃ s, AnalyticAt ℂ s p ∧
      ∀ᶠ q in 𝓝[≠] p, l (triangle S p r q) = (S p r).det * l 1 / (q - p) + s q := by
  obtain ⟨B, hB, hBS⟩ := hS.exists_pole_right hp
  have hSr : ∀ i j, AnalyticAt ℂ (fun q => S q r i j) p := hS.analyticAt_left h hp hr hpr
  have hc : ∀ i j, AnalyticAt ℂ (fun _ => S r p i j) p := fun i j => analyticAt_const
  obtain ⟨s, hs, hs'⟩ := exists_simplePole (w := p) (q := fun q => l (triangle S p r q))
    (g := fun q => -l (S q r * S r p)) (k := fun q => l (B q * S q r * S r p))
    (analyticAt_linear (analyticAt_mul hSr hc) l).neg
    (analyticAt_linear (analyticAt_mul (analyticAt_mul hB hSr) hc) l) (hBS.mono fun q hq => by
      rw [triangle, hq, add_mul, add_mul, map_add, smul_mul_assoc, smul_mul_assoc, one_mul,
        map_smul, smul_eq_mul, ← neg_sub q p, inv_neg]
      ring)
  refine ⟨s, hs, hs'.mono fun q hq => hq.trans ?_⟩
  rw [mul_swap hS h hfree hp hr, map_smul, smul_eq_mul, neg_mul, neg_neg]

/-- The pole of the composition at the second point is a scalar. -/
theorem exists_pole_triangle' (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hpr : ∀ γ, moebius (ι γ) r ≠ p)
    (l : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) :
    ∃ s, AnalyticAt ℂ s r ∧
      ∀ᶠ q in 𝓝[≠] r, l (triangle S p r q) = -((S p r).det * l 1) / (q - r) + s q := by
  obtain ⟨B, hB, hBS⟩ := hS.exists_pole_left hr
  have hSp : ∀ i j, AnalyticAt ℂ (fun q => S p q i j) r := hS.analyticAt_right h hp hr hpr
  have hc : ∀ i j, AnalyticAt ℂ (fun _ => S r p i j) r := fun i j => analyticAt_const
  obtain ⟨s, hs, hs'⟩ := exists_simplePole (w := r) (q := fun q => l (triangle S p r q))
    (g := fun q => l (S p q * S r p)) (k := fun q => l (S p q * B q * S r p))
    (analyticAt_linear (analyticAt_mul hSp hc) l)
    (analyticAt_linear (analyticAt_mul (analyticAt_mul hSp hB) hc) l) (hBS.mono fun q hq => by
      rw [triangle, hq, mul_add, add_mul, map_add, mul_smul_comm, smul_mul_assoc, mul_one, map_smul,
        smul_eq_mul])
  refine ⟨s, hs, hs'.mono fun q hq => hq.trans ?_⟩
  rw [mul_swap hS h hfree hp hr, map_smul, smul_eq_mul, neg_mul]

/-- The composition along a triangle is holomorphic off the poles. -/
theorem analyticAt_triangle (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (hn : ∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) (i j : Fin 2) :
    AnalyticAt ℂ (fun q => triangle S p r q i j) q :=
  analyticAt_mul (N := fun _ => S r p) (analyticAt_mul
    (hS.analyticAt_right h hp hq (forall_moebius_ne_comm hq (hn p (by simp))))
    (hS.analyticAt_left h hq hr (hn r (by simp)))) (fun _ _ => analyticAt_const) i j

/-- Two points of the half-plane. -/
theorem forall_mem_pair (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) :
    ∀ x ∈ ({p, r} : Finset ℂ), x ∈ upperHalfPlaneSet := fun x hx => by
  rcases Finset.mem_insert.1 hx with rfl | hx
  exacts [hp, Finset.mem_singleton.1 hx ▸ hr]

/-- **The part without poles is a holomorphic differential.** -/
theorem exists_differential_triangle (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hpr : ∀ γ, moebius (ι γ) r ≠ p)
    (l l' : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hl : (S p r).det * l 1 + (S' p r).det * l' 1 = 0) :
    ∃ w ∈ differentials ι, ∀ q ∈ upperHalfPlaneSet,
      Tendsto (fun q => l (triangle S p r q) + l' (triangle S' p r q)) (𝓝[≠] q) (𝓝 (w q)) ∧
        ((∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
          w q = l (triangle S p r q) + l' (triangle S' p r q)) := by
  refine exists_differential h (F := {p, r}) (forall_mem_pair hp hr) (fun q hq hn =>
    (analyticAt_linear (analyticAt_triangle hS h hp hr hq hn) l).add
      (analyticAt_linear (analyticAt_triangle hS' h hp hr hq hn) l'))
      (fun γ q hq _ => ?_) fun x hx => ?_
  · rw [triangle_moebius hS hp hr hq, triangle_moebius hS' hp hr hq, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_add]
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · obtain ⟨s, hs, hs1⟩ := exists_pole_triangle hS h hfree hp hr hpr l
      obtain ⟨s', hs', hs1'⟩ := exists_pole_triangle hS' h hfree hp hr hpr l'
      refine ⟨fun q => s q + s' q, hs.add hs', ?_⟩
      filter_upwards [hs1, hs1'] with q hq hq'
      rw [hq, hq', eq_neg_of_add_eq_zero_right hl]
      ring
    · obtain rfl := Finset.mem_singleton.1 hx
      obtain ⟨s, hs, hs1⟩ := exists_pole_triangle' hS h hfree hp hr hpr l
      obtain ⟨s', hs', hs1'⟩ := exists_pole_triangle' hS' h hfree hp hr hpr l'
      refine ⟨fun q => s q + s' q, hs.add hs', ?_⟩
      filter_upwards [hs1, hs1'] with q hq hq'
      rw [hq, hq', eq_neg_of_add_eq_zero_right hl]
      ring

end FurtherTheory.Faithful.Szego

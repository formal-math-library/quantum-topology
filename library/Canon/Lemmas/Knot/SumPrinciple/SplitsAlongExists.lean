/-
Existence of a cut of a knot along a sphere that it crosses twice.
-/
import Canon.Lemmas.Knot.SumPrinciple.FramedChartExists
import Canon.Lemmas.Knot.SumPrinciple.Crossing
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlong
import Canon.Lemmas.Knot.SumPrinciple.Transport
import Canon.Lemmas.Knot.SumPrinciple.ReparamCrossings
import Canon.Lemmas.Knot.SphereParametrisation

/-!
# Existence of a cut along a sphere crossed twice

A knot `j` that meets a smooth sphere `S` only at two parameters `a < b < a + 2π` and their
translates by the period, and crosses it there (`Knot.CrossesAt`), is cut by `S` at `a` and `b`
(`Knot.SplitsAlong`).  Moreover the framed chart of the cut, and with it the closing circle, can
be found inside any open set `V` that contains the two crossing points and in which the sphere
is connected.

## Main statements

* `Knot.CrossesAt.comp`: a crossing of a reparametrised curve.
* `Knot.IsPresentedSphere.exists_witness_of_crossesAt`, `Knot.exists_witness_of_crossesAt`: the
  data of the cut, with the framed chart inside `V`, for a presented sphere and for a smooth
  sphere.
* `Knot.exists_splitsAlong_of_crossesAt`: the sphere cuts the knot.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {S V : Set (EuclideanSpace ℝ (Fin 3))}

/-- A curve that crosses a set at the parameter `φ t₀` crosses it, after the change of parameter
`φ`, at the parameter `t₀`, when the derivative of `φ` at `t₀` is not zero. -/
theorem CrossesAt.comp {c : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} {t₀ d : ℝ}
    (h : CrossesAt S c (φ t₀)) (hφ : HasDerivAt φ d t₀) (hd : d ≠ 0) :
    CrossesAt S (c ∘ φ) t₀ := by
  have hc : HasDerivAt c (deriv c (φ t₀)) (φ t₀) := h.differentiableAt.hasDerivAt
  obtain ⟨κ, x, v, hκ, hx0, hx, hv, hv0⟩ := h
  have hcomp : HasDerivAt (c ∘ φ) (d • deriv c (φ t₀)) t₀ := hc.scomp t₀ hφ
  refine ⟨κ, x, d • v, hκ, hx0, hx, ?_, ?_⟩
  · rw [map_smul, hv, hcomp.deriv]
  · rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero hd hv0

/-- **Existence of a cut inside a prescribed open set, for a presented sphere.**  Let `S` be a
presented sphere and `V` an open set such that `S ∩ V` is a connected piece of surface.  Let
the knot `j` meet `S` only at the parameters `a < b < a + 2π` and their translates by multiples
of `2π`, and cross it at `a` and `b`, at points of `V`.  Then there are a change of parameter
`φ` that moves `π / 2` and `3π / 2` to `a` and `b`, a framed chart `τ` at `S` of the
reparametrised knot with image in `V`, and the two closures of the reparametrised knot along
`τ`. -/
theorem IsPresentedSphere.exists_witness_of_crossesAt (hS : IsPresentedSphere S) (hV : IsOpen V)
    (hsurf : ∀ p ∈ S ∩ V, IsSurfaceAt S p) (hconn : IsPreconnected (S ∩ V))
    {j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ} (hab : a < b)
    (hba : b < a + 2 * Real.pi)
    (hmem : ∀ t, j 0 t ∈ S → ∃ n : ℤ, t = a + n * (2 * Real.pi) ∨ t = b + n * (2 * Real.pi))
    (haV : j 0 a ∈ V) (hbV : j 0 b ∈ V) (ha : CrossesAt S (j 0) a) (hb : CrossesAt S (j 0) b) :
    ∃ (φ : ℝ → ℝ) (j' κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsCrossingReparam φ a b ∧ (∀ t, j' 0 t = j 0 (φ t)) ∧ IsFramedChart S (j' 0) τ ∧
        range τ ⊆ V ∧
        (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j' 0 t else τ (unknotCurve t)) ∧
        ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j' 0 t := by
  obtain ⟨φ, j', hφs, hφd, hφper, hφ₁, hφ₂, hj', -⟩ := j.exists_reparam_crossings hab hba
  have hφ : IsCrossingReparam φ a b := ⟨hφs, hφd, hφper, hφ₁, hφ₂⟩
  have hfun : j' 0 = j 0 ∘ φ := funext hj'
  -- the reparametrised knot meets the sphere only where the cosine vanishes
  have hj'S : ∀ t, j' 0 t ∈ S → Real.cos t = 0 := fun t ht => by
    rw [hj'] at ht
    obtain ⟨n, hn⟩ := hmem _ ht
    exact hφ.cos_eq_zero_of_apply_eq hn
  -- and crosses it at the parameters `π / 2` and `3π / 2`
  have hcross : ∀ t₀, CrossesAt S (j 0) (φ t₀) → CrossesAt S (j' 0) t₀ := fun t₀ h => by
    rw [hfun]
    exact h.comp ((hφs.differentiable (by simp)) t₀).hasDerivAt (hφd t₀).ne'
  obtain ⟨κa, ca, va, hκa, hca0, hca, hva, hva0⟩ := hcross (Real.pi / 2) (by rw [hφ₁]; exact ha)
  obtain ⟨κb, cb, vb, hκb, hcb0, hcb, hvb, hvb0⟩ :=
    hcross (3 * Real.pi / 2) (by rw [hφ₂]; exact hb)
  -- the framed chart inside `V`
  obtain ⟨τ, hτ, hτV⟩ := exists_isFramedChart_subset hS hV hsurf hconn j' hj'S
    (by rw [hj', hφ₁]; exact haV) (by rw [hj', hφ₂]; exact hbV) hκa.contDiff hκa.injective
    hκa.det_pos hκa.mem_iff hca hca0 hva hva0 hκb.contDiff hκb.injective hκb.det_pos hκb.mem_iff
    hcb hcb0 hvb hvb0
  -- the closing circle and the two closures
  obtain ⟨w, hw, -⟩ := Link.exists_comp_isotopic_of_det_pos hτ.1 hτ.2.1 hτ.2.2.1 unknot
  have hw' : ∀ t, w 0 t = τ (unknotCurve t) := fun t => hw 0 t
  obtain ⟨η, hη, hjτ⟩ := hτ.2.2.2.2.1
  obtain ⟨κ₁, κ₂, h₁, h₂⟩ := exists_closures_of_isPresentedSphere hS hτ hη
    (fun t ht => by rw [hw', hjτ t ht]) (fun t ht => by
      rw [hw', hτ.2.2.2.1] at ht
      simpa [unknotCurve] using ht)
  exact ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, hτV, fun t => by rw [h₁, hw'], fun t => by rw [h₂, hw']⟩

/-- **Existence of a cut inside a prescribed open set.**  Let `S` be a smooth sphere and `V` an
open set in which `S` is connected.  Let the knot `j` meet `S` only at the parameters
`a < b < a + 2π` and their translates by multiples of `2π`, and cross it at `a` and `b`, at
points of `V`.  Then there are a change of parameter `φ` that moves `π / 2` and `3π / 2` to `a`
and `b`, a framed chart `τ` at `S` of the reparametrised knot with image in `V`, and the two
closures of the reparametrised knot along `τ`. -/
theorem exists_witness_of_crossesAt (hS : IsSmoothSphere S) (hV : IsOpen V)
    (hconn : IsPreconnected (S ∩ V)) {j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}
    (hab : a < b) (hba : b < a + 2 * Real.pi)
    (hmem : ∀ t, j 0 t ∈ S → ∃ n : ℤ, t = a + n * (2 * Real.pi) ∨ t = b + n * (2 * Real.pi))
    (haV : j 0 a ∈ V) (hbV : j 0 b ∈ V) (ha : CrossesAt S (j 0) a) (hb : CrossesAt S (j 0) b) :
    ∃ (φ : ℝ → ℝ) (j' κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsCrossingReparam φ a b ∧ (∀ t, j' 0 t = j 0 (φ t)) ∧ IsFramedChart S (j' 0) τ ∧
        range τ ⊆ V ∧
        (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j' 0 t else τ (unknotCurve t)) ∧
        ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j' 0 t :=
  hS.isPresentedSphere.exists_witness_of_crossesAt hV (fun _ hp => hS.isSurfaceAt hp.1) hconn hab
    hba hmem haV hbV ha hb

/-- **A sphere crossed twice cuts the knot.**  A knot that meets a smooth sphere `S` only at the
parameters `a < b < a + 2π` and their translates by multiples of `2π`, and crosses it at `a` and
`b`, is cut by `S` at `a` and `b` into two knots. -/
theorem exists_splitsAlong_of_crossesAt (hS : IsSmoothSphere S)
    {j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ} (hab : a < b)
    (hba : b < a + 2 * Real.pi)
    (hmem : ∀ t, j 0 t ∈ S → ∃ n : ℤ, t = a + n * (2 * Real.pi) ∨ t = b + n * (2 * Real.pi))
    (ha : CrossesAt S (j 0) a) (hb : CrossesAt S (j 0) b) :
    ∃ X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, SplitsAlong S j a b X Y := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, -, h₁, h₂⟩ :=
    exists_witness_of_crossesAt hS isOpen_univ
      (by rw [inter_univ]; exact hS.isConnected.isPreconnected) hab hba hmem (mem_univ _)
      (mem_univ _) ha hb
  exact ⟨κ₁, κ₂, φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, .refl _, .refl _⟩

end Knot

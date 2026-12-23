/-
Maps to the circle with one domain are homotopic.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.Laws
import Mathlib.Topology.Homotopy.Lifting

/-!
# Domains and homotopy classes

Two maps of the one-point compactification of the interior of a sutured manifold to the circle have
one domain on a balanced diagram exactly when they are homotopic.  So the maps dual to a class of
disks are one homotopy class.

## Main results

* `FurtherNotions.SuturedTransfer.IsMapDomain.eq_zero_of_lift`: maps that lift to the line have domain
  zero.
* `FurtherNotions.SuturedTransfer.IsMapDomain.homotopic`: maps with one domain are homotopic.
* `FurtherNotions.SuturedTransfer.isDual_iff_homotopic`: the maps dual to a class.
-/

open scoped Manifold ContDiff Topology Real
open Set Sutured Manifold3 HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {η ζ : C(OnePoint ((𝓡∂ 3).interior M), Circle)} {P Q : D.Surface → ℤ}

/-- A map that lifts to the line has domain zero, as it is divisible by all powers of two. -/
theorem IsMapDomain.eq_zero_of_lift {f : C(OnePoint ((𝓡∂ 3).interior M), ℝ)}
    (hP : IsMapDomain D (Circle.exp.comp f) P) {z : D.Surface}
    (hz : z ∉ circleSet D.lower ∪ circleSet D.upper) : P z = 0 := by
  have key : ∀ (n : ℕ) (f : C(OnePoint ((𝓡∂ 3).interior M), ℝ)) (P : D.Surface → ℤ),
      IsMapDomain D (Circle.exp.comp f) P → (2 : ℤ) ^ n ∣ P z := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => by simp
    | succ n ih =>
      intro f P hP
      obtain ⟨Q, hQ⟩ := exists_isMapDomain D (Circle.exp.comp ((1 / 2 : ℝ) • f))
      have he : Circle.exp.comp ((1 / 2 : ℝ) • f) * Circle.exp.comp ((1 / 2 : ℝ) • f) =
          Circle.exp.comp f := by
        ext1 q
        simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.smul_apply,
          smul_eq_mul, ← Circle.exp_add]
        exact congrArg Circle.exp (by ring)
      have h := hP.eq (he ▸ hQ.mul hQ) hz
      rw [h, Pi.add_apply, ← two_mul, pow_succ']
      exact mul_dvd_mul_left 2 (ih _ _ hQ)
  refine Int.eq_zero_of_abs_lt_dvd (key (P z).natAbs f P hP) ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_two_pow_self

/-- **Maps with one domain are homotopic.** -/
theorem IsMapDomain.homotopic (hP : IsMapDomain D η P) (hQ : IsMapDomain D ζ Q)
    (h : ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, P z = Q z) : η.Homotopic ζ := by
  obtain ⟨R, hR⟩ := exists_isMapDomain D (ζ * η⁻¹)
  have h0 : ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, R z = 0 := fun z hz => by
    have h1 := hR.mul hP
    rw [inv_mul_cancel_right] at h1
    have := h1.eq hQ hz
    rw [Pi.add_apply, h z hz] at this
    linarith
  obtain ⟨θ, hb, hθ, hR⟩ := hR
  obtain ⟨k, hk, hkb⟩ := exists_lift_of_isDualDomain hb hR h0
  obtain ⟨l, hl0, hl⟩ := exists_onePoint_of_map (U := (𝓡∂ 3).interior M) k fun q hq => hkb q <| by
    rwa [← mem_compl_iff, ModelWithCorners.compl_interior] at hq
  obtain ⟨c, hc⟩ := Circle.exp_surjective ((ζ * η⁻¹) OnePoint.infty)
  have hζ : ∀ q, ζ q = η q * Circle.exp (l q + c) := fun q => by
    have : (ζ * η⁻¹) q = Circle.exp (l q + c) := by
      rw [Circle.exp_add, hc]
      induction q using OnePoint.rec with
      | infty => rw [hl0, Circle.exp_zero, one_mul]
      | coe q => rw [hl, hk, hθ, div_mul_cancel]
    rw [← this]
    exact (mul_inv_cancel_comm_assoc (η q) (ζ q)).symm
  refine ⟨⟨⟨fun a => η a.2 * Circle.exp (a.1 * (l a.2 + c)), by fun_prop⟩, fun q => ?_,
    fun q => ?_⟩⟩
  · simp
  · simp [hζ q]

/-- Homotopic maps have one domain. -/
theorem IsMapDomain.of_homotopic (hP : IsMapDomain D η P) (h : η.Homotopic ζ) :
    IsMapDomain D ζ P := by
  obtain ⟨H⟩ := h
  let K : C(unitInterval × OnePoint ((𝓡∂ 3).interior M), Circle) :=
    ⟨fun a => H a * (η a.2)⁻¹, by fun_prop⟩
  have h0 : ∀ a, K (0, a) = Circle.exp ((0 : C(OnePoint ((𝓡∂ 3).interior M), ℝ)) a) := fun a => by
    simp [K]
  let L := Circle.isCoveringMap_exp.liftHomotopy K 0 h0
  let f : C(OnePoint ((𝓡∂ 3).interior M), ℝ) :=
    L.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have hf : ζ * η⁻¹ = Circle.exp.comp f := by
    ext1 x
    have := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K 0 h0) (1, x)
    simpa [f, L, K] using this.symm
  obtain ⟨R, hR⟩ := exists_isMapDomain D (Circle.exp.comp f)
  have h1 := hR.mul hP
  rw [← hf, inv_mul_cancel_right] at h1
  exact h1.congr fun z hz => by rw [Pi.add_apply, hR.eq_zero_of_lift hz, zero_add]

/-- **The maps dual to a class** are one homotopy class. -/
theorem isDual_iff_homotopic {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {D : BalancedDiagram γ}
    [Nonempty D.Surface] {η ζ : C(OnePoint ((𝓡∂ 3).interior M), Circle)} {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    (h : D.IsDual φ η) : D.IsDual φ ζ ↔ η.Homotopic ζ := by
  obtain ⟨P, hP⟩ := exists_isDomain φ
  exact ⟨fun h' => ((isDual_iff hP).1 h).homotopic ((isDual_iff hP).1 h') fun _ _ => rfl,
    fun h' => (isDual_iff hP).2 (((isDual_iff hP).1 h).of_homotopic h')⟩

end FurtherNotions.SuturedTransfer

end

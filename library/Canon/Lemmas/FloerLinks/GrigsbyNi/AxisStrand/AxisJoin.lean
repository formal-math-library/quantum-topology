/-
A link of `ℝ³` together with a further closed curve of the 3-sphere.
-/
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Stereographic

/-!
# A link with an axis in the 3-sphere

An axis is an embedded closed curve of the sphere, possibly through the pole.  A link of `ℝ³`
that misses it gives with it a link of the sphere, the axis being the component `0`; families of
both that never meet give isotopic links.

## Main definitions and results

* `FloerLinks.GrigsbyNi.axisCurve`: the vertical axis of `ℝ³` with the pole.
* `FloerLinks.GrigsbyNi.IsJoin`: a link of the sphere made of an axis and a link of `ℝ³`.
* `FloerLinks.GrigsbyNi.exists_isJoin`, `isotopicB_of_joinFamily`.
-/

noncomputable section

open Knot Metric Real
open scoped ContDiff Manifold

namespace FloerLinks.GrigsbyNi

/-- The vertical axis completed by the pole, run upwards. -/
def axisCurve (t : ℝ) : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, cos t, sin t]

/-- An embedded closed curve of the unit sphere of `ℝ⁴`. -/
structure IsAxis (A : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop where
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ A
  /-- It lies on the sphere. -/
  norm_eq : ∀ t, ‖A t‖ = 1
  /-- It has period `2π`. -/
  periodic : Function.Periodic A (2 * π)
  /-- It is immersed. -/
  deriv_ne : ∀ t, deriv A t ≠ 0
  /-- It passes once through each of its points. -/
  eq_imp : ∀ s t, A s = A t → ∃ k : ℤ, s - t = k * (2 * π)

variable {l : ℕ}

/-- The link `J` of the sphere is made of the axis `A` and the link `L` of `ℝ³`. -/
def IsJoin (A : ℝ → EuclideanSpace ℝ (Fin 4))
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l)
    (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)) : Prop :=
  (∀ t, (J 0 t : EuclideanSpace ℝ (Fin 4)) = A t) ∧ ∀ j t, J j.succ t = stereoInv (L j t)

/-- An axis and a family of curves of `ℝ³` that miss it, as curves of `ℝ⁴`. -/
def joinCurve (A : ℝ → EuclideanSpace ℝ (Fin 4)) (Q : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin 4) :=
  Fin.cases A fun j t => (stereoInv (Q j t) : EuclideanSpace ℝ (Fin 4))

/-- The closed curves of a join form a link. -/
theorem joinCurve_spec {A : ℝ → EuclideanSpace ℝ (Fin 4)} (hA : IsAxis A)
    {Q : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)} (hQ : ∀ j, ContDiff ℝ ∞ (Q j))
    (hper : ∀ j, Function.Periodic (Q j) (2 * π)) (hd : ∀ j t, deriv (Q j) t ≠ 0)
    (hinj : ∀ i j s t, Q i s = Q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π))
    (hsep : ∀ j s t, (stereoInv (Q j s) : EuclideanSpace ℝ (Fin 4)) ≠ A t) :
    (∀ i t, joinCurve A Q i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      (∀ i, Function.Periodic (joinCurve A Q i) (2 * π)) ∧
      (∀ i t, deriv (joinCurve A Q i) t ≠ 0) ∧
      ∀ i j s t, joinCurve A Q i s = joinCurve A Q j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  refine ⟨fun i t => ?_, fun i => ?_, fun i t => ?_, fun i j s t h => ?_⟩
  · cases i using Fin.cases with
    | zero => simpa [joinCurve] using hA.norm_eq t
    | succ j => exact (stereoInv (Q j t)).2
  · cases i using Fin.cases with
    | zero => exact hA.periodic
    | succ j => exact fun t => by simp [joinCurve, hper j t]
  · cases i using Fin.cases with
    | zero => exact hA.deriv_ne t
    | succ j =>
      intro h
      have hq : HasDerivAt (Q j) (deriv (Q j) t) t :=
        (((hQ j).differentiable (by simp)) t).hasDerivAt
      have hc := ((contDiff_coe_stereoInv.differentiable (by simp)) (Q j t)).hasFDerivAt
        |>.comp_hasDerivAt t hq
      have h0 : deriv (joinCurve A Q j.succ) t = _ := hc.deriv
      rw [h] at h0
      exact hd j t (fderiv_coe_stereoInv_injective _ (h0.symm.trans (map_zero _).symm))
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact ⟨rfl, hA.eq_imp s t h⟩
      | succ j => exact absurd h.symm (hsep j t s)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd h (hsep i s t)
      | succ j =>
        obtain ⟨rfl, hk⟩ := hinj i j s t (stereoInv_injective (Subtype.ext h))
        exact ⟨rfl, hk⟩

/-- An axis and a link that misses it make a link of the sphere. -/
theorem exists_isJoin {A : ℝ → EuclideanSpace ℝ (Fin 4)} (hA : IsAxis A)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l)
    (hsep : ∀ j s t, (stereoInv (L j s) : EuclideanSpace ℝ (Fin 4)) ≠ A t) :
    ∃ J, IsJoin A L J := by
  have h := joinCurve_spec hA (Q := fun j => L j) L.contDiff L.periodic L.deriv_ne_zero
    (fun i j s t => L.injective) hsep
  have hc : ∀ i, ContDiff ℝ ∞ (joinCurve A (fun j => L j) i) := fun i => by
    cases i using Fin.cases with
    | zero => exact hA.smooth
    | succ j => exact contDiff_coe_stereoInv.comp (L.contDiff j)
  exact ⟨Knot.Link.ofSphereCurve _ hc h.1 h.2.1 h.2.2.1 h.2.2.2, fun t => rfl,
    fun j t => Subtype.ext rfl⟩

/-- Families of an axis and of a link that never meet give isotopic links of the sphere. -/
theorem isotopicB_of_joinFamily (A : ℝ → ℝ → EuclideanSpace ℝ (Fin 4))
    (Q : ℝ → Fin l → ℝ → EuclideanSpace ℝ (Fin 3))
    (hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 p.2)
    (hQ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Q p.1 j p.2)
    (hAx : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsAxis (A u))
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j, Function.Periodic (Q u j) (2 * π))
    (hd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j t, deriv (Q u j) t ≠ 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Q u i s = Q u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π))
    (hsep : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j s t,
      (stereoInv (Q u j s) : EuclideanSpace ℝ (Fin 4)) ≠ A u t)
    {A₀ A₁ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {L₀ L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    {J₀ J₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)}
    (h₀ : IsJoin A₀ L₀ J₀) (h₁ : IsJoin A₁ L₁ J₁)
    (hA0 : ∀ t, A 0 t = A₀ t) (hA1 : ∀ t, A 1 t = A₁ t)
    (hQ0 : ∀ j t, Q 0 j t = L₀ j t) (hQ1 : ∀ j t, Q 1 j t = L₁ j t) : J₀.IsotopicB J₁ := by
  have hu : ∀ u, ∀ j, ContDiff ℝ ∞ (Q u j) := fun u j =>
    (hQ j).comp (contDiff_const.prodMk contDiff_id)
  have hspec := fun u hu' =>
    joinCurve_spec (hAx u hu') (hu u) (hper u hu') (hd u hu') (hinj u hu') (hsep u hu')
  refine Knot.Link.isotopic_of_sphereCurveFamily J₀ J₁ (fun u => joinCurve (A u) (Q u))
    (fun i => ?_) (fun u hu' => (hspec u hu').1) (fun u hu' => (hspec u hu').2.1)
    (fun u hu' => (hspec u hu').2.2.1) (fun u hu' => (hspec u hu').2.2.2)
    (fun i t => ?_) fun i t => ?_
  · cases i using Fin.cases with
    | zero => exact hA
    | succ j => exact contDiff_coe_stereoInv.comp (hQ j)
  · cases i using Fin.cases with
    | zero => exact (hA0 t).trans (h₀.1 t).symm
    | succ j => simp [joinCurve, hQ0, h₀.2]
  · cases i using Fin.cases with
    | zero => exact (hA1 t).trans (h₁.1 t).symm
    | succ j => simp [joinCurve, hQ1, h₁.2]

end FloerLinks.GrigsbyNi

/-
Isomorphisms of bundles over orbifolds which are conjugations by unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap

/-!
# Conjugations

An isomorphism of two bundles of quaternion algebras is at each point the conjugation by a unit
quaternion, which is unique up to its sign.  A conjugation is an isomorphism with a choice of these
quaternions over a part of the orbifold.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsConjugation F F' j V g`: the isomorphism over `j`
  which is the conjugation by `g` over `V`.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isConjugation_of_dense`: conjugations over a dense set.
-/

open scoped Quaternion

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n}

/-- An isomorphism of `F` with `F'` over `j` is the conjugation by the unit quaternions `g` over the
set `V`. -/
structure QuaternionBundle.IsConjugation (F : QuaternionBundle T) (F' : QuaternionBundle T')
    (j : OpenPartialHomeomorph X X') (V : Set X) (g : X → ℍ[ℝ]) : Prop where
  norm_eq_one (x : X) : ‖g x‖ = 1
  exists_isCovered : ∃ U, F.IsCovered F'.toMetricBundle j U ∧
    (∀ x p q, U x (p * q) = U x p * U x q) ∧
    ∀ x ∈ j.source ∩ V, ∀ q, U x q = g x * q * (g x)⁻¹

/-- Conjugations by unit quaternions are isometries. -/
theorem exists_forall_eq_mul_mul_inv {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    ∃ U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ p, U p = q * p * q⁻¹ :=
  ⟨LinearIsometry.toLinearIsometryEquiv ⟨(LinearMap.mulRight ℝ q⁻¹).comp (LinearMap.mulLeft ℝ q),
    fun p => by simp [hq]⟩ rfl, fun _ => rfl⟩

/-- **Conjugations over a dense set** are isomorphisms, if they extend near each point. -/
theorem QuaternionBundle.isConjugation_of_dense [I.Boundaryless] {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X X'} {V : Set X}
    (hV : Dense (proj ⁻¹' V : Set (Cover I X))) {g : X → ℍ[ℝ]} (hg : ∀ x, ‖g x‖ = 1)
    (h : ∀ x ∈ j.source, ∃ e W, OrbifoldSpace.IsLift (I := I') (I' := I) j x e ∧
      F.cover.IsCovered F'.cover e W ∧
        ∀ y ∈ e.source, proj y ∈ V → ∀ q, W y q = g (proj y) * q * (g (proj y))⁻¹) :
    F.IsConjugation F' j V g := by
  classical
  choose U₀ hU₀ using fun x => exists_forall_eq_mul_mul_inv (hg x)
  obtain ⟨U, hU, hUj⟩ := MetricBundle.exists_isCovered_of_dense (F := F'.toMetricBundle)
    (F' := F.toMetricBundle) (U := U₀) hV fun x hx => by
      obtain ⟨e, W, he, hW, hWe⟩ := h x hx
      exact ⟨e, W, he, hW, fun y hy hyV => LinearIsometryEquiv.ext fun q => by
        rw [hWe y hy hyV, hU₀]⟩
  have h0 (x : X) : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg])
  refine ⟨hg, fun x => if x ∈ j.source then U x else .refl ℝ ℍ[ℝ], fun x hx => ?_, fun x p q => ?_,
    fun x hx q => by simp [if_pos hx.1, hU x hx.1 hx.2, hU₀]⟩
  · obtain ⟨e, W, he⟩ := hUj x hx
    exact ⟨e, W, he.toIsLift, he.isCovered, fun hy hy' => (he.apply_eq hy hy').trans
      (if_pos (he.proj_mem_source hy)).symm⟩
  · beta_reduce
    split_ifs with hx
    exacts [map_mul_of_dense hV hUj (fun x hx hxV p q => by
      simp [hU x hx hxV, hU₀, mul_assoc, h0]) hx p q, rfl]

end FurtherProofs.Orbifold

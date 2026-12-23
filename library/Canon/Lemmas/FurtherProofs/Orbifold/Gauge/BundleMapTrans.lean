/-
Composites of maps of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap

/-!
# Composites of maps of bundles over orbifolds

Maps of bundles of quaternion algebras over orbifolds compose.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.trans`
-/

open scoped Manifold ContDiff Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {j : OpenPartialHomeomorph X' X}
  {i : OpenPartialHomeomorph X'' X'} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {R : X'' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B : X' → Matrix (Fin n) (Fin n) ℝ} {D : X'' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {d : X'' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- Lifts of maps of bundles compose. -/
theorem IsBundleMapLift.trans {x : X''} {e' : OpenPartialHomeomorph (Cover I'' X'') (Cover I' X')}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {W' : Cover I'' X'' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {W : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C' : Cover I'' X'' → Matrix (Fin n) (Fin n) ℝ}
    {C : Cover I' X' → Matrix (Fin n) (Fin n) ℝ}
    {c' : Cover I'' X'' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {c : Cover I' X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h' : F''.IsBundleMapLift F' i R D d x e' W' C' c')
    (h : F'.IsBundleMapLift F j U B b (i x) e W C c) :
    F''.IsBundleMapLift F (i.trans j) (fun x => (R x).trans (U (i x))) (fun x => D x * B (i x))
      (fun x => d x + formMap (D x) (R x).symm (b (i x))) x (e'.trans e)
      (fun y => (W' y).trans (W (e' y))) (fun y => C' y * C (e' y))
      fun y => c' y + formMap (C' y) (W' y).symm (c (e' y)) where
  toIsLift := h'.toIsLift.trans h.toIsLift
  isBundleMap := h'.isBundleMap.trans h.isBundleMap
  apply_eq {y} hy hy' := by
    obtain ⟨h1, h2, h3⟩ := h'.apply_eq hy.1 hy'
    obtain ⟨h4, h5, h6⟩ := h.apply_eq (y := e' y) hy.2
      (hy'.imp (fun h2 : y = lift x => by rw [h2, h'.apply_lift]) (h'.mem_regular_iff hy.1).2)
    simp only [h1, h2, h3, h4, h5, h6, h'.proj_apply hy.1, and_self]

/-- **Composites** of maps of bundles. -/
theorem IsBundleMap.trans (h' : F''.IsBundleMap F' i R D d) (h : F'.IsBundleMap F j U B b) :
    F''.IsBundleMap F (i.trans j) (fun x => (R x).trans (U (i x))) (fun x => D x * B (i x))
      fun x => d x + formMap (D x) (R x).symm (b (i x)) where
  exists_lift {x} hx := by
    obtain ⟨e', W', C', c', he'⟩ := h'.exists_lift hx.1
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx.2
    exact ⟨_, _, _, _, he'.trans he⟩
  map_mul x p q := by simp [h.map_mul, h'.map_mul]
  re_eq_zero x k := by
    rw [PiLp.add_apply, InstantonKnot.formMap_apply_eq, Quaternion.re_add, h'.re_eq_zero, zero_add,
      InstantonKnot.re_apply_of_map_mul fun p q => (R x).injective (by simp [h'.map_mul])]
    exact InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [h.re_eq_zero]

end FurtherProofs.Orbifold.QuaternionBundle

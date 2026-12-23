/-
The frames of the orbifold of a cobordism, prescribed over the surface and the sheet.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GivenFrames
import Canon.Lemmas.FurtherProofs.SingularCobordism.Identification
import Canon.Lemmas.FurtherProofs.SingularCobordism.OrthonormalOver

/-!
# Prescribed frames over a surface and a sheet

The orbifold of a cobordism has given frames and fibres over the complement of the surface and the
sheet.  The other ones do not matter.  So they may be chosen to fit to an isometric orbifold.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isGivenOver`: the given frames.
* `FurtherProofs.Orbifold.IsCobordism.exists_isIdentification`: prescribed frames.
-/

open scoped Manifold ContDiff Quaternion MeasureTheory
open Set SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {S : Set (ℝ × ℍ[ℝ])} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A : PairPath}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

/-- **The frames of a cobordism** are the given ones over the complement of surface and sheet. -/
theorem IsCobordism.isGivenOver (hF : IsCobordism W G A R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) :
    T.IsGivenOver sphereFrame.cylinder (fun p => R p.1 (toQuaternion p.2)) (fun p => p)
      {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion p.2 ∈ W p.1} :=
  fun _ _ hy => hF.derivMatrix_eq hy

/-- **The frames of a cobordism can be prescribed** on an isometric orbifold, if they are the given
ones over the complement of surface and sheet. -/
theorem IsCobordism.exists_isIdentification (hD : IsStructureOf D S G)
    (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S) (hF : IsCobordism W G A R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
    [TopologicalSpace X] [OrbifoldSpace I X] {T' : MetricFrame I X 4}
    {j : OpenPartialHomeomorph X (ConeManifold D)} (hj : T'.IsIsometry T j)
    {r : X → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hr : ∀ x ∈ j.source, j x = r x)
    (hT' : T'.IsGivenOver sphereFrame.cylinder (fun p => R p.1 (toQuaternion p.2)) r
      {x | x ∈ j.source ∧ toQuaternion (r x).2 ∈ W (r x).1}) :
    ∃ (T₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F₁ : QuaternionBundle T₁), IsCobordism W G A R F₁
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      T'.IsIdentification T₁ j := by
  obtain ⟨U, hU, hm, h1, h2⟩ := hF.isGivenOver.exists_regauge hT'
    (fun y _ => ConeManifold.contMDiff_toManifold.mdifferentiable (by simp) y) hj hr
    fun x hx => (Matrix.isUnit_iff_isUnit_det _).2 (hF.isReading.det_pos hx).ne'.isUnit
  refine ⟨T.regauge U hU hm, F.regauge hU hm (fun _ => .refl ℝ ℍ[ℝ]) F.cover.measurable_turn
    fun _ _ _ => rfl, hF.regauge fun y hy => ⟨h2 y fun x hx hxy => ⟨?_, ⟨hx, ?_⟩, hy⟩, rfl⟩, h1⟩
  · obtain ⟨e, he, -⟩ := hj x hx
    have h3 : ConeManifold.toManifold (e (lift x)) = y :=
      (he.proj_apply he.lift_mem_source).trans ((congrArg j (proj_lift x)).trans hxy)
    refine (he.mem_regular_iff he.lift_mem_source).1 (hD.mem_regular_iff.2 ?_)
    rw [h3]
    exact hW _ _ hy
  · have h3 : r x = y := (hr x hx).symm.trans hxy
    rw [h3]
    exact hy

end FurtherProofs.Orbifold

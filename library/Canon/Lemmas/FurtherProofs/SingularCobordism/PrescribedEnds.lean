/-
The frames of the orbifold of a cobordism with ends, prescribed over the surface and the sheet.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugeIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TurnedFrames
import Canon.Lemmas.FurtherProofs.SingularCobordism.PrescribedFrames

/-!
# Prescribed frames of a cobordism with ends

The frames of the orbifold of a cobordism do not matter over the surface and the sheet.  So they may
be chosen to fit to an isometric orbifold with the same ends, and nothing changes on the ends.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.exists_ends_isIdentification`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {S : Set (ℝ × ℍ[ℝ])} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A : PairPath}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {T' : MetricFrame I X 4}

/-- **The frames of a cobordism with ends can be prescribed** off the set `C`, on an isometric
orbifold with the same ends, if they are the given ones over the complement of surface and sheet. -/
theorem IsCobordism.exists_ends_isIdentification (hD : IsStructureOf D S G)
    (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S) (hF : IsCobordism W G A R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (Z : F.Ends N ε) {j : X ≃ₜ ConeManifold D} (hj : T'.IsIsometry T j.toOpenPartialHomeomorph)
    (hjZ : ∀ k, (N k).frame.cylinder.IsIdentification T'
      ((Z.endAt k).map.trans j.symm.toOpenPartialHomeomorph))
    {C : Set X} (hC : IsClosed C) {r : X → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hr : ∀ x, j x = r x)
    (hT' : T'.IsGivenOver sphereFrame.cylinder (fun p => R p.1 (toQuaternion p.2)) r
      {x | x ∉ C ∧ toQuaternion (r x).2 ∈ W (r x).1}) :
    ∃ (T₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F₁ : QuaternionBundle T₁) (Z₁ : F₁.Ends N ε), IsCobordism W G A R F₁
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      T'.IsIdentification T₁ (j.toOpenPartialHomeomorph.restr Cᶜ) ∧
      T'.IsIsometry T₁ j.toOpenPartialHomeomorph ∧ Z₁.time = Z.time ∧
      ∀ k, (Z₁.endAt k).map = (Z.endAt k).map := by
  have hiC {x : X} : x ∈ (j.toOpenPartialHomeomorph.restr Cᶜ).source ↔ x ∉ C := by
    rw [OpenPartialHomeomorph.restr_source, hC.isOpen_compl.interior_eq]
    exact and_iff_right trivial
  obtain ⟨U, hU, hm, h1, h2⟩ := hF.isGivenOver.exists_regauge hT'
    (fun y _ => ConeManifold.contMDiff_toManifold.mdifferentiable (by simp) y)
    (j := j.toOpenPartialHomeomorph.restr Cᶜ)
    (MetricFrame.IsIsometry.of_forall fun x _ => ⟨j.toOpenPartialHomeomorph, mem_univ x, .rfl, hj⟩)
    (fun x _ => hr x)
    fun x hx => (Matrix.isUnit_iff_isUnit_det _).2 (hF.isReading.det_pos hx).ne'.isUnit
  -- on the ends the frames agree
  have h3 : IsOpen {y | 0 < Z.time y} := isOpen_lt continuous_const
    Z.isEndSystem.contMDiff.continuous
  have h4 (x : X) (hx : 0 < Z.time (j x)) : T'.AgreesAt T j x := by
    obtain ⟨k, p, hp, hpx⟩ := Z.isEndSystem.exists_map_eq hx
    obtain rfl : j.symm ((Z.endAt k).map p) = x :=
      (congrArg j.symm hpx).trans (j.symm_apply_apply x)
    have hp' : p ∈ ((Z.endAt k).map.trans j.symm.toOpenPartialHomeomorph).source := ⟨hp, trivial⟩
    refine .congr ((hjZ k).symm.trans (Z.endAt k).isIdentification.toIsIdentification |>.agreesAt
      ⟨OpenPartialHomeomorph.map_source _ hp', ?_⟩) ?_
    · exact (congrArg (· ∈ (Z.endAt k).map.source)
        (OpenPartialHomeomorph.left_inv _ hp')).mpr hp
    · filter_upwards [OpenPartialHomeomorph.open_target _ |>.mem_nhds
        (OpenPartialHomeomorph.map_source _ hp')] with y hy
      exact ((Z.endAt k).map.right_inv hy.2).symm
  obtain ⟨U', hU', hm', h5, h6, h7⟩ := h1.exists_regauge_of_agreesAt h3 fun x _ hx =>
    (h4 x hx).congr .rfl
  let F₁ := F.regauge hU' hm' (fun _ => .refl ℝ ℍ[ℝ]) F.cover.measurable_turn fun _ _ _ => rfl
  have h8 (k : κ) : (N k).bundle.toMetricBundle.cylinder.IsIdentification F₁.toMetricBundle
      (Z.endAt k).map := by
    refine ((Z.endAt k).isIdentification.trans (MetricBundle.isIdentification_regauge h3
      fun y hy => ⟨h6 y hy, rfl⟩)).of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    ext p
    refine ⟨fun hp => ⟨hp, ?_⟩, fun hp => hp.1⟩
    exact (((Z.endAt k).mem_source_map p).1 hp).trans_eq (Z.isEndSystem.apply_map k p hp).symm
  let Z₁ : F₁.Ends N ε :=
    { endAt k := ⟨(Z.endAt k).map, (Z.endAt k).mem_source_map, h8 k⟩
      sign_mul_self := Z.sign_mul_self
      time := Z.time
      isEndSystem := ⟨Z.isEndSystem.contMDiff, Z.isEndSystem.isCompact_le, Z.isEndSystem.apply_map,
        Z.isEndSystem.iUnion_target, Z.isEndSystem.disjoint⟩ }
  refine ⟨_, F₁, Z₁, hF.regauge fun y hy => ⟨?_, rfl⟩, h5, ?_, rfl, fun _ => rfl⟩
  · by_cases hyZ : 0 < Z.time y
    · exact h6 y hyZ
    · refine (h7 y hyZ).trans (h2 y fun x hx hxy => ⟨?_, ⟨hiC.1 hx, ?_⟩, hy⟩)
      · obtain ⟨e, he, -⟩ := hj x (mem_univ x)
        have h9 : ConeManifold.toManifold (e (lift x)) = y :=
          (he.proj_apply he.lift_mem_source).trans ((congrArg j (proj_lift x)).trans hxy)
        refine (he.mem_regular_iff he.lift_mem_source).1 (hD.mem_regular_iff.2 ?_)
        rw [h9]
        exact hW _ _ hy
      · have h9 : r x = y := (hr x).symm.trans hxy
        rw [h9]
        exact hy
  · have h9 := hj.trans (MetricFrame.isIsometry_regauge (T := T) hU' hm')
    rwa [OpenPartialHomeomorph.trans_refl] at h9

end FurtherProofs.Orbifold

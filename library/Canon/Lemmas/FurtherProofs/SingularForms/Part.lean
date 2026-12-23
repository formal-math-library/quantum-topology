/-
The complement of a link and an arc as a trivial part of the orbifold.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Part
import Canon.Lemmas.FurtherProofs.SingularForms.CylinderTerm
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The trivial part of the three-sphere

Over the complement of a link and an arc the left-invariant frame, made orthonormal, is smooth, and
the bundle of the singular connections is trivial.

## Main result

* `FurtherProofs.Orbifold.IsSphere.exists_isPart`: the trivial part.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Manifold TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]}

section Frame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- A local frame is a frame of the open subset. -/
private theorem isLocalFrameOn_restrict {U : Opens M}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e U) :
    IsLocalFrameOn (V := fun x : U => TangentSpace (𝓡 3) x) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i (x : U) => (e i x.1 : EuclideanSpace ℝ (Fin 3))) univ where
  linearIndependent {x} _ := he.linearIndependent x.2
  generating {x} _ := he.generating x.2
  contMDiffOn i := by
    refine contMDiffOn_univ.2 fun x => ?_
    have h := ContMDiffAt.mpullback_vectorField_preimage (I := 𝓡 3) (I' := 𝓡 3) (n := ∞) (m := ∞)
      (f := (Subtype.val : U → M)) (x₀ := x) ((he.contMDiffOn i).contMDiffAt (U.2.mem_nhds x.2))
      (contMDiff_subtype_val x) (by
        rw [mfderiv_opens_subtype_val]
        exact ⟨.refl ℝ _, rfl⟩) (by simp)
    refine h.congr_of_eventuallyEq (.of_forall fun y => ?_)
    have hy : VectorField.mpullback (𝓡 3) (𝓡 3) (Subtype.val : U → M) (e i) y = e i y.1 := by
      rw [VectorField.mpullback_apply, mfderiv_opens_subtype_val]
      exact congrFun (congrArg DFunLike.coe ContinuousLinearMap.inverse_id) (e i y.1)
    simp only [hy]

/-- A frame is positive for one orientation. -/
private theorem exists_orientedFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ (o : Manifold.Orientation (𝓡 3) M) (f : OrientedFrame o), f.toFun = e :=
  ⟨⟨fun x => ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation,
      Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
        (fun x => he.toBasisAt (mem_univ x)) fun i => by
          simp only [IsLocalFrameOn.toBasisAt_coe]
          exact (contMDiffOn_univ.1 (he.contMDiffOn i)).continuous⟩,
    ⟨e, he, fun _ => rfl⟩, rfl⟩

end Frame

/-- **The trivial part** of the sphere, with the connection form in the orthonormal frame. -/
theorem exists_isPart (h : IsSphere V G A₀ R F r)
    (hr : ∀ y : Cover (𝓡 3) X, r (proj y) ∈ V → y ∈ regular) :
    ∃ (U : Opens (RegularPart (𝓡 3) X)) (o : Manifold.Orientation (𝓡 3) U) (e : OrientedFrame o),
      (∀ x, x ∈ U ↔ r x.1 ∈ V) ∧
        F.IsPart e fun i x => ∑ a, R (r x.1.1) i a • A₀ a (r x.1.1) := by
  have h1 := h.isReading_onRegular
  have h2 {x : RegularPart (𝓡 3) X} (hx : r x.1 ∈ V) : ∃ k, x ∈ T.onRegular.source k ∧
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ T.onRegular.frame
        (T.onRegular.source k) := by
    obtain ⟨k, hk, hz⟩ := h1.exists_gauge (y := x) hx
    refine ⟨k, hk, (T.onRegular.isLocalFrameOn k).congr fun i z h => ?_⟩
    simp [(hz z h).2.1, Matrix.one_apply]
  let U : Opens (RegularPart (𝓡 3) X) := ⟨{x | r x.1 ∈ V}, isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨k, hk, hz⟩ := h1.exists_gauge (y := x) hx
    exact Filter.mem_of_superset ((T.onRegular.isOpen_source k).mem_nhds hk) fun z h => (hz z h).1⟩
  have he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ T.onRegular.frame U := by
    refine ⟨fun {x} hx => ?_, fun {x} hx => ?_, fun i x hx => ?_⟩ <;> obtain ⟨k, hk, h3⟩ := h2 hx
    exacts [h3.linearIndependent hk, h3.generating hk, ((h3.contMDiffOn i).contMDiffAt
      ((T.onRegular.isOpen_source k).mem_nhds hk)).contMDiffWithinAt]
  obtain ⟨o, f, hf⟩ := exists_orientedFrame (isLocalFrameOn_restrict he)
  refine ⟨U, o, f, fun x => .rfl, fun i x => congrFun (congrFun hf i) x, fun x => ?_, ?_⟩
  · obtain ⟨k, hk, hz⟩ := h1.exists_gauge x.2
    exact ⟨k, hk, fun z h => ⟨(hz z h).2.1, (hz z h).2.2.1, (hz z h).1, (hz z h).2.2.2⟩⟩
  · convert h.isThin using 1
    ext y
    exact ⟨fun h3 hy => h3 (hr y hy) hy, fun h3 hy => h3⟩

end FurtherProofs.Orbifold.IsSphere

/-
The bundles of the resolutions and those of the model connections are isomorphic.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.HasMetrics
import Canon.Lemmas.FurtherProofs.SingularForms.LinkIsomorphism

/-!
# The bundles of the resolutions

The bundle of a resolution in the orbifold of all changes is isomorphic to that of the model
connection of the data, if the orbifold has the metrics of the data.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_isConjugation_slice`
-/

open scoped Manifold ContDiff Quaternion
open Metric Set SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {f : R.ground.Space → ℍ[ℝ]}

/-- The diffeomorphisms of the slices move no point of the arc, and no point to it. -/
theorem SaddleCube.Realization.HasMetrics.apply_mem_iff (h : R.HasMetrics X Ψ χ)
    (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w) (v : P.Crossing → Fin 2)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : χ v y ∈ w ↔ y ∈ w := by
  set t : ℝ := R.graph (embed (raise _ v)) y
  have ht : Ψ (t, y) = (t, χ v y) :=
    h.apply_of_mem_stillRegion v (R.mem_stillRegion _ (t, y) (by simp [t]))
  have hb {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ w) (i : P.Crossing) :
      y ∉ Z.ball i '' closedBall 0 1 := fun hi =>
    (R.disjoint_region i).le_bot ⟨subset_closure (R.ground.core_subset (interior_subset
      (R.image_arc_subset (raise _ v) (by rwa [hw])))),
      image_mono (closedBall_subset_closedBall one_le_two) hi⟩
  have key (hy : ∀ i, y ∉ Z.ball i '' closedBall 0 1) : χ v y = y := by
    have h1 := h.apply_eq (p := (t, y)) (by simpa using hy)
    exact congrArg Prod.snd (ht.symm.trans h1)
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rwa [← key fun i hi => hb hy i ?_]
    have h1 := (h.mem_ball_iff (t, y) i).2 hi
    rwa [ht] at h1
  · rwa [key (hb hy)]

/-- **The bundles of the resolutions** are isomorphic to those of the model connections. -/
theorem SaddleCube.Realization.HasMetrics.exists_isConjugation_slice (h : R.HasMetrics X Ψ χ)
    (hf : R.ground.IsMarkedBy w f) (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w)
    (v : P.Crossing → Fin 2) {s : P.Crossing → Fin 3} (hs : s = raise _ v) {ζ : SimpleFunction}
    (hζ : IsDefiningFunction (X.ball v).arcLink ζ.toFun) {g₀ : ConeMetric ζ}
    (hg₀ : g₀.gram = (X.aux v).metric) {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3}
    {F : QuaternionBundle T} {B : Gram}
    (hF : IsSphere (X.ball v).arcLink.complement (X.aux v).metric (X.model v) B F fun x => x.1)
    {q : (R.slice s).Space ≃ₜ ConeSphere ζ} (hq : ∀ x, (q x).1 = toQuaternion (χ v (R.homeo s x))) :
    ∃ g : ConeSphere ζ → ℍ[ℝ], F.IsConjugation (R.slice s).bundle q.symm.toOpenPartialHomeomorph
        {x | x.1 ∈ (X.ball v).arcLink.complement} g ∧
      ∀ k, ContinuousOn (fun x => (R.ground.liftFrame f (R.slice s).frame (R.homeo s) k
        (q.symm x))⁻¹ * g x) (q.symm ⁻¹' R.ground.liftSet w (R.homeo s) k) := by
  subst hs
  obtain ⟨S, E, hE, hSE⟩ := R.isSlice (raise _ v)
  obtain ⟨-, -, -, -, -, hM, -⟩ := (X.aux v).isAdmissible
  have hqx (x) : χ v (R.homeo (raise _ v) (q.symm x)) = (toConeSphere ζ).symm x :=
    (toConeSphere ζ).eq_symm_apply.2 (Subtype.ext ((hq (q.symm x)).symm.trans
      (congrArg Subtype.val (q.apply_symm_apply x))))
  obtain rfl : q = ((R.homeo (raise _ v)).trans (χ v).toHomeomorph).trans (toConeSphere ζ) :=
    Homeomorph.ext fun x => Subtype.ext (hq x)
  have hi := (h.isIsometry_slice v hζ hg₀ hF).symm
  refine hE.exists_isConjugation R.base_ground hf hSE hζ hM hF (fun x => ?_) fun x => ?_
  · obtain ⟨e, he⟩ := hi x trivial
    exact ⟨e, he.1⟩
  · rw [← h.apply_mem_iff hw v, hqx, ← (h.isCubeOfData.eq_arcLink v).2, hw]

end FurtherProofs.SingularCube

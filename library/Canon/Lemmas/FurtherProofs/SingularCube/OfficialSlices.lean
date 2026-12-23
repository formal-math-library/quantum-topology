/-
The orbifold of all changes with the official complexes of the resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.LinkSlices
import Canon.Lemmas.FurtherProofs.SingularCube.ReplacedSlices
import Canon.Lemmas.FurtherProofs.SingularCube.SliceIsomorphism
import Canon.Lemmas.FurtherProofs.SingularCube.VertexSlice
import Canon.Lemmas.FurtherProofs.SingularForms.PrescribedFrames

/-!
# The official complexes of the resolutions

The slices of the orbifold of all changes of a cube of resolutions can be chosen such that they have
the instanton complexes of the resolutions.

## Main definition

* `FurtherProofs.SingularCube.VertexSlice.IsLiftedBy`: the isomorphism of the bundles fits to the
  lift of the ground.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_vertexSlice`
-/

open Metric Set Manifold SingularInstanton
open scoped Manifold ContDiff MatrixOrder Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

section

variable {N N' : Type*} [TopologicalSpace N] [OrbifoldSpace (𝓡 3) N] [TopologicalSpace N']
  [OrbifoldSpace (𝓡 3) N'] {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {w : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {f : G.Space → ℍ[ℝ]}
  {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {S : MetricFrame (𝓡 3) (ConeManifold C) 3} {T : MetricFrame (𝓡 3) N 3}
  {T' : MetricFrame (𝓡 3) N' 3} {q : N → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {i : N' ≃ₜ N}
  {j : N ≃ₜ ConeManifold C}

/-- The lifts for a copy of a slice. -/
private theorem continuousOn_liftFrame (hS : S.IsPositiveOver sphereFrame)
    (hj : T.IsIdentification S j.toOpenPartialHomeomorph)
    (hi : T'.IsIdentification T i.toOpenPartialHomeomorph) {g : N → ℍ[ℝ]} {k : Unit ⊕ Unit}
    (hg : ContinuousOn (fun x => (G.liftFrame f T j k x)⁻¹ * g x) (G.liftSet w j k)) :
    ContinuousOn (fun x => (G.liftFrame f T' (j ∘ i) k x)⁻¹ * g (i x)) (G.liftSet w (j ∘ i) k) := by
  have hr : S.IsOverSphere fun x => x := fun y hy => ⟨ConeManifold.contMDiff_proj y, hS y hy⟩
  have hreg {x : N} (hx : x ∉ singularSet (𝓡 3) N) : (lift x : Cover (𝓡 3) N) ∈ regular := by
    obtain ⟨e, he⟩ := hj x trivial
    rw [← he.mem_regular_iff he.lift_mem_source, he.apply_lift, ConeManifold.mem_regular_iff,
      proj_lift, ← ConeManifold.singularSet_eq]
    exact mt he.toIsLift.mem_singularSet_iff.1 hx
  have hs (x : N') : i x ∈ singularSet (𝓡 3) N ↔ x ∈ singularSet (𝓡 3) N' := by
    obtain ⟨e, he⟩ := hi x trivial
    exact he.toIsLift.mem_singularSet_iff
  have h1 : MapsTo i (G.liftSet w (j ∘ i) k) (G.liftSet w j k) := by
    rcases k with _ | _
    exacts [fun x hx => ⟨hx.1, mt (hs x).1 hx.2⟩, fun x hx => ⟨hx.1, mt (hs x).1 hx.2⟩]
  refine (hg.comp i.continuous.continuousOn h1).congr fun x hx => ?_
  rcases k with _ | _
  · rfl
  · have h1 := hreg (h1 hx).2
    have h2 : (lift x : Cover (𝓡 3) N') ∈ regular := by
      obtain ⟨e, he⟩ := hi x trivial
      exact (he.mem_regular_iff he.lift_mem_source).1 (he.apply_lift ▸ h1)
    have h3 := sphereRotor_eq hr (hi.trans hj) (r' := j ∘ i) (fun _ _ => rfl) (x := x)
      ⟨trivial, trivial⟩ h2
    have h4 := sphereRotor_eq hr hj (r' := j) (fun _ _ => rfl) (x := i x) trivial h1
    exact congrArg (fun r => r⁻¹ * g (i x)) (h3.symm.trans h4)

end

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}

/-- The slice `K` lies over the 3-sphere along `q`, and the metric of the vertex is carried to it by
`χ`.  The isomorphism of the bundles is the conjugation by unit quaternions `g` which fit to the
lift `f` of the ground. -/
structure VertexSlice.IsLiftedBy {K : FloerSlice} {s : P.Crossing → Fin 2} (S : VertexSlice X K s)
    {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (w : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : G.Space → ℍ[ℝ])
    (q : K.Space → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (χ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (g : K.Space → ℍ[ℝ]) : Prop where
  point_eq (x : K.Space) : S.point x = toQuaternion (χ (q x))
  matrix_eq (x : ℍ[ℝ]) : S.matrix x = CFC.sqrt ((X.aux s).metric x)⁻¹
  isConjugation : S.bundle.IsConjugation K.bundle (.refl _)
    {x | toQuaternion (χ (q x)) ∈ (X.ball s).arcLink.complement} g
  turn_eq {x : K.Space} : toQuaternion (χ (q x)) ∈ (X.ball s).arcLink.complement → ∀ p,
    S.turn x p = (g x)⁻¹ * p * g x
  continuousOn (k : Unit ⊕ Unit) :
    ContinuousOn (fun x => (G.liftFrame f K.frame q k x)⁻¹ * g x) (G.liftSet w q k)

variable {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {f : R.ground.Space → ℍ[ℝ]}

/-- A copy of the slice of a resolution has the singular connections of the vertex. -/
private theorem exists_slice (h : R.HasMetrics X Ψ χ)
    (hf : R.ground.IsMarkedBy w f) (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w)
    (v : P.Crossing → Fin 2) : ∃ (K : FloerSlice) (i : K.Space ≃ₜ (R.slice (raise _ v)).Space),
      K.bundle.toMetricBundle.IsIdentification (R.slice (raise _ v)).bundle.toMetricBundle
        i.toOpenPartialHomeomorph ∧
      ∃ (S : VertexSlice X K v) (g : K.Space → ℍ[ℝ]), S.IsLiftedBy w f (R.homeo _ ∘ i) (χ v) g := by
  obtain ⟨-, -, hG, -, -, hA, -⟩ := (X.aux v).isAdmissible
  obtain ⟨ζ, hζ, g, hg⟩ := hG.exists_coneMetric
  obtain ⟨T, F, hF⟩ := DoubleCover.exists_isSphere (hζ := hζ) g (hg ▸ hG) hA
  have hgR : g.frameMatrix = fun x => CFC.sqrt ((X.aux v).metric x)⁻¹ := by
    rw [← hg]
    rfl
  rw [hg, hgR] at hF
  set S := R.slice (raise _ v)
  set q := R.homeo (raise _ v)
  let j : S.Space ≃ₜ ConeSphere hζ.simpleFunction :=
    (q.trans (χ v).toHomeomorph).trans (toConeSphere _)
  obtain ⟨T₁, F₁, hF₁, hT₁⟩ := hF.exists_isIdentification (ζ := hζ.simpleFunction) hζ
    (h.isIsometry_slice v hζ hg hF) (by
      have h2 : ⇑(toConeSphere hζ.simpleFunction).symm ∘ ⇑j.toOpenPartialHomeomorph = χ v ∘ q :=
        funext fun x => (toConeSphere hζ.simpleFunction).symm_apply_apply _
      refine (congrArg (fun r => S.frame.IsGivenOver sphereFrame
        (fun y => CFC.sqrt ((X.aux v).metric (toQuaternion y))⁻¹) r
          {x | x ∈ j.toOpenPartialHomeomorph.source ∧ (j x).1 ∈ (X.ball v).arcLink.complement})
            h2).mpr fun y hy hO => ?_
      have h1 := h.isGivenOver_slice v y hy hO.2
      exact h1)
  obtain ⟨g₀, hg₀, hgc⟩ := h.exists_isConjugation_slice hf hw v rfl (ζ := hζ.simpleFunction) hζ hg
    hF₁
    (q := j) fun _ => rfl
  obtain ⟨K, i, hi, hc, hreg, F₀, U, b, hU, Q, o, hUg, hK, hcls⟩ :=
    IsSphere.exists_isCarriedComplexOf (X.aux v) (X.isTame v) (X.field v)
      (ζ := hζ.simpleFunction) hζ hF₁ (S := S) (q := j.symm) hT₁.symm hg₀
  have h0 (x : K.Space) : g₀ (j (i x)) ≠ 0 := norm_ne_zero_iff.1 (by simp [hg₀.norm_eq_one])
  refine ⟨K, i, hi, ⟨F₀, U, b, hU, Q, o, _, _, hreg, hK, hcls⟩, fun x => g₀ (j (i x)), fun _ => rfl,
    fun _ => rfl, ⟨fun x => hg₀.norm_eq_one _, fun x => (U x).symm, hU.isBundleMap.isCovered.symm,
      fun x p p' => (U x).injective (by simp [hU.isBundleMap.map_mul]), fun x hx p => ?_⟩,
        fun {x} => hUg x, fun k => ?_⟩
  · refine (LinearIsometryEquiv.symm_apply_eq _).2 ((hUg x hx.2 _).trans ?_).symm
    show (g₀ (j (i x)))⁻¹ * (g₀ (j (i x)) * p * (g₀ (j (i x)))⁻¹) * g₀ (j (i x)) = p
    simp [mul_assoc, h0]
  · obtain ⟨S', B, hB, h1⟩ := R.isSlice (raise _ v)
    refine continuousOn_liftFrame (j := q) (R.base_ground ▸ hB.isPositiveOver)
      (.of_forall fun x _ => (h1 x).1) hi.toIsIdentification (g := fun x => g₀ (j x)) ?_
    refine ((hgc k).comp j.continuous.continuousOn fun x hx => ?_).congr fun x hx => ?_
    · exact (congrArg (· ∈ R.ground.liftSet w q k) (j.symm_apply_apply x)).mpr hx
    · exact (congrArg (fun y => (R.ground.liftFrame f S.frame q k y)⁻¹ * g₀ (j x))
        (j.symm_apply_apply x)).symm

/-- **The orbifold of all changes whose slices at the resolutions have the official complexes.** -/
theorem SaddleCube.Realization.HasMetrics.exists_vertexSlice (h : R.HasMetrics X Ψ χ)
    (hf : R.ground.IsMarkedBy w f) (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w) :
    ∃ (R' : Z.Realization 5) (f' : R'.ground.Space → ℍ[ℝ]), R'.saddles = R.saddles ∧
      R'.ground.core = R.ground.core ∧ (R.HasModels → R'.HasModels) ∧ R'.ground.IsMarkedBy w f' ∧
      R'.HasMetrics X Ψ χ ∧ ∀ (v : P.Crossing → Fin 2) {s}, s = raise _ v →
        ∃ (S : VertexSlice X (R'.slice s) v) (g : (R'.slice s).Space → ℍ[ℝ]),
          S.IsLiftedBy w f' (R'.homeo s) (χ v) g := by
  have h1 (s : P.Crossing → Fin 3) : ∃ (K : FloerSlice) (i : K.Space ≃ₜ (R.slice s).Space),
      K.bundle.toMetricBundle.IsIdentification (R.slice s).bundle.toMetricBundle
        i.toOpenPartialHomeomorph ∧ ∀ v, s = raise _ v →
      ∃ (S : VertexSlice X K v) (g : K.Space → ℍ[ℝ]), S.IsLiftedBy w f (R.homeo s ∘ i) (χ v) g := by
    by_cases hs : ∃ v, s = raise _ v
    · obtain ⟨v, rfl⟩ := hs
      obtain ⟨K, i, hi, hK⟩ := exists_slice h hf hw v
      refine ⟨K, i, hi, fun u hu => ?_⟩
      obtain rfl := (raise _).injective hu
      exact hK
    · exact ⟨R.slice s, .refl _, (R.slice s).bundle.toMetricBundle.isIdentification_refl,
        fun v hv => (hs ⟨v, hv⟩).elim⟩
  choose K i hi hK using h1
  refine ⟨R.withSlices K i hi, f, rfl, rfl, id, hf, ?_, fun v s hs => hK s v hs⟩
  refine ⟨h.toIsDataMap, h.isCubeOfData, fun v => ?_, h.isOrthonormalOver⟩
  have h1 := (h.isGivenOver_slice v).of_isIdentification (r' := χ v ∘ R.homeo (raise _ v) ∘ i _)
    (fun y hy => ?_) (hi (raise _ v)).toIsIdentification fun _ _ => rfl
  · exact fun y hy hO => h1 y hy ⟨trivial, hO⟩
  · obtain ⟨g, hyg, -, hg, -, h2⟩ := (R.isLocalDiffeomorphAt (raise _ v) (proj y)).exists_lift
      (w := (lift (R.homeo (raise _ v) (proj y) : ConeManifold (R.equations.cone (raise _ v))) :
        Cover (𝓡 3) (ConeManifold (R.equations.cone (raise _ v))))) (proj_lift _)
    refine MDifferentiableAt.comp (f := R.homeo (raise _ v) ∘ proj) y
      ((χ v).contMDiff.mdifferentiable (by simp) _) ?_
    refine (((ConeManifold.contMDiff_proj _).comp y
      (hg.contMDiffAt (g.open_source.mem_nhds hyg))).congr_of_eventuallyEq ?_).mdifferentiableAt
        (by simp)
    filter_upwards [g.open_source.mem_nhds hyg] with z hz using (h2 z hz).1.symm

end FurtherProofs.SingularCube

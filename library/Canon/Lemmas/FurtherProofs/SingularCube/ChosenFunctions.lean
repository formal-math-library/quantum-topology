/-
Regular solutions over the families of a cube for two choices of the functions that move the pieces.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.FurtherProofs.SingularCube.PairGeometry
import Canon.Lemmas.FurtherProofs.SingularCube.RegularPairs
import Canon.Lemmas.Skein.CrossingChange
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The choice of the functions that move the pieces

Between two vertices of a cube of resolutions the pieces of the cobordism are moved in time by
functions on the sphere, each of which is `1` on the ball of a piece.  Away from the balls the
functions can be chosen.  The regular solutions do not depend on this choice.

## Main results

* `FurtherProofs.SingularCube.PairMember.isFamilyReading_of_isPieceFunctions`: the equations over
  the orbifold are those for all choices.
* `FurtherProofs.SingularCube.PairMember.isRegular_iff_isRegular`: **regular solutions.**
-/

open Set SingularInstanton TranslationFamily Manifold MeasureTheory
open scoped ContDiff Quaternion Manifold Topology
open Metric (sphere ball closedBall)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

/-- The image of a null set of space in the three-sphere is a null set. -/
private theorem toSphere_image_eq_zero
    {c : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : Differentiable ℝ fun p => (c p : EuclideanSpace ℝ (Fin 4)))
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : volume s = 0) (hcs : MeasurableSet (c '' s)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere (c '' s) = 0 := by
  let L : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 : volume (L.symm ⁻¹' (univ ×ˢ s)) = 0 := by
    have h2 : (volume.map L.symm) (univ ×ˢ s) = 0 :=
      Measure.absolutelyContinuous_isAddHaarMeasure (volume.map L.symm) (volume.prod volume)
        (by rw [Measure.prod_prod, hs, mul_zero])
    exact (L.symm.toHomeomorph.toMeasurableEquiv.map_apply _).symm.trans h2
  rw [Measure.toSphere_apply' _ hcs]
  refine mul_eq_zero_of_right _ (measure_mono_null (fun q hq => ?_)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (f := fun q => (L.symm q).1 • (c (L.symm q).2 : EuclideanSpace ℝ (Fin 4))) ?_ h1))
  · obtain ⟨t, ht, _, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩ := hq
    exact ⟨L (t, p), by simp [hp], by simp⟩
  · have := L.symm.differentiable
    exact (this.fst.smul (hc.comp this.snd)).differentiableOn

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}

variable (X) in
/-- Almost all points of the ball of a crossing lie in an open set which is contained in it. -/
private theorem exists_isOpen_ae_mem (i : P.Crossing) :
    ∃ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen U ∧
      (∀ y ∈ U, toQuaternion y ∈ pieceBall X i) ∧
      ∀ᵐ p ∂cylinderMeasure, ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        p.2 = (y : EuclideanSpace ℝ (Fin 4)) → toQuaternion y ∈ pieceBall X i → y ∈ U := by
  obtain ⟨D, comp, par, T, -, -, -, hφ, -⟩ := X.isDirectedCube.1
  have h1 : ContDiff ℝ ∞ (X.chart i) := (hφ i).1.1.contDiff
  have h2 : IsOpenMap (X.chart i) := isOpenMap_iff_nhds_le.2 fun p =>
    ((h1.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 <| by
        have h3 := ((hφ i).1.bijective_mfderiv p).surjective
        rwa [mfderiv_eq_fderiv] at h3)).ge
  let c (p : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Knot.stereoInv (X.chart i p)
  have hc : Differentiable ℝ fun p => (c p : EuclideanSpace ℝ (Fin 4)) :=
    (Knot.contDiff_coe_stereoInv.comp h1).differentiable (by simp)
  have hmem (p) (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      toQuaternion (c p) ∈ pieceBall X i := by
    rw [pieceBall, crossingBalls, biUnion_singleton]
    exact ⟨p, hp, rfl⟩
  have hs : MeasurableSet (c '' sphere 0 1) := ((isCompact_sphere _ _).image
    (Knot.continuous_stereoInv.comp h1.continuous)).isClosed.measurableSet
  have h4 : ∀ᵐ p ∂cylinderMeasure, p.2 ∉ Subtype.val '' (c '' sphere 0 1) := by
    refine Measure.quasiMeasurePreserving_snd.ae
      (p := fun q => q ∉ Subtype.val '' (c '' sphere 0 1))
      ((MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).ae_map_iff.2 ?_)
    refine (measure_eq_zero_iff_ae_notMem.1
      (toSphere_image_eq_zero hc (Measure.addHaar_sphere _ _ _) hs)).mono fun x hx hx' => hx ?_
    obtain ⟨y, hy, e⟩ := hx'
    exact Subtype.ext e ▸ hy
  refine ⟨c '' ball 0 1, (Knot.isOpenMap_stereoInv.comp h2) _ Metric.isOpen_ball, ?_,
    h4.mono fun p hp y hy hyi => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hmem p (Metric.ball_subset_closedBall hp)
  · rw [pieceBall, crossingBalls, biUnion_singleton] at hyi
    obtain ⟨q, hq, e⟩ := hyi
    have e' : c q = y := Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective e)
    refine ⟨q, (lt_or_eq_of_le (Metric.mem_closedBall.1 hq)).resolve_right fun h5 => hp ?_, e'⟩
    exact ⟨_, ⟨q, h5, rfl⟩, by rw [hy, e']⟩

variable {v u : P.Crossing → Fin 2} {K₁ K₀ : FloerSlice} {S₁ : VertexSlice X K₁ v}
  {S₀ : VertexSlice X K₀ u} {h : u < v} {f : (P.Crossing → ℝ) → ℝ → Form → ℝ}
  {χ φ ψ : P.Crossing → ℍ[ℝ] → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit)}
  {Q : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  {τ : parameterSpace (differing v u)}

namespace PairMember

attribute [local instance] measurableSpace borelSpace

variable (m : PairMember S₁ S₀ h f χ ψ W Q τ)

/-- The equations over the orbifold belong to the families of cobordisms for all functions that move
the pieces. -/
theorem isFamilyReading_of_isPieceFunctions (hχ : IsPieceFunctions (pieceBall X) χ)
    (hφ : IsPieceFunctions (pieceBall X) φ) :
    IsFamilyReading (pairSlices X h) (pairMetrics X h) (pairTerms X v u f) φ τ
      (fun q : ConeManifold m.cone => (q.1, toQuaternion q.2)) (pieceTimes h.le) m.family
      m.time := by
  have hQ := m.isFamilyReading
  refine ⟨isTrivialisation_pair X hφ h τ, fun hx => .of_forall fun _ =>
    pairMetrics_add X hφ h τ _ hx, hQ.time_eq, hQ.contMDiff, hQ.metric_eq_one, hQ.isClock, ?_,
    hQ.isStaticTerm⟩
  choose U hU hUX hUm using exists_isOpen_ae_mem X
  have h1 : ∀ᵐ x : ConeManifold m.cone ∂m.frame.volume, ∀ i, toQuaternion x.2 ∈ pieceBall X i →
      x.2 ∈ U i := by
    filter_upwards [m.isCobordism.isVolume.quasiMeasurePreserving.ae (ae_all_iff.2 hUm)] with x hx i
    exact hx i x.2 (Quaternion.linearIsometryEquivTuple.apply_symm_apply _)
  have h2 {g : P.Crossing → ℍ[ℝ] → ℝ} (hg : IsPieceFunctions (pieceBall X) g) {i : P.Crossing}
      {y : ℍ[ℝ]} (hy : y ∈ pieceBall X i) (j) : g j y = (Pi.single j 1 : P.Crossing → ℝ) i := by
    rw [← hg.displacement_eq hy (Pi.single j 1), displacement, Finset.sum_eq_single j
      (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]) (by simp), Pi.single_eq_same, one_mul]
  filter_upwards [hQ.ae_moves_or_static, h1] with x hx hxU
  by_cases hi : ∃ i, toQuaternion x.2 ∈ pieceBall X i
  · obtain ⟨i, hi⟩ := hi
    refine hx.imp_left fun hx => ?_
    have h3 : ∀ᶠ z : parameterSpace (differing v u) × ConeManifold m.cone in 𝓝 (τ, x),
        z.2.2 ∈ U i := (continuous_snd.comp continuous_snd).continuousAt.eventually
      ((hU i).mem_nhds (hxU i hi))
    filter_upwards [hx, h3] with z hz hzU
    have h4 := hUX i _ hzU
    exact ⟨by rw [hz.1, hχ.displacement_eq h4, hφ.displacement_eq h4], fun j => by
      rw [h2 hφ h4, h2 hφ hi]⟩
  · exact .inr (exists_pairMetrics_eq X h τ (q := x) fun i _ hxi => absurd ⟨i, hxi⟩ hi)

include m in
/-- **Regular solutions** over the family of cobordisms between two vertices do not depend on the
choice of the functions that move the pieces. -/
theorem isRegular_iff_isRegular (hχ : IsPieceFunctions (pieceBall X) χ)
    (hφ : IsPieceFunctions (pieceBall X) φ) {β₁ β₀ : Form} {A : PairPath} :
    IsRegular (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
        (pairTerms X v u f) (movedModel X h ψ) χ (X.aux v) (X.aux u) τ β₁ β₀ A ↔
      IsRegular (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
        (pairTerms X v u f) (movedModel X h ψ) φ (X.aux v) (X.aux u) τ β₁ β₀ A := by
  by_cases hC : (τ, cobordismGaugeOrbit (pairSlices X h τ) A) ∈ moduliSpace (differing v u)
      (differing_nonempty h) (pairSlices X h) (pairMetrics X h) (pairTerms X v u f)
      (movedModel X h ψ) (X.aux v) (X.aux u) β₁ β₀ ∧
    IsSolution (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u) τ β₁ β₀ A
  swap
  · exact iff_of_false (fun h => hC ⟨h.1, h.2.1⟩) fun h => hC ⟨h.1, h.2.1⟩
  obtain ⟨⟨hf, -, ⟨hβ₁, -⟩, -, ⟨hβ₀, -⟩, -⟩, hS⟩ := hC
  have := S₁.compactSpace
  have := S₀.compactSpace
  obtain ⟨a, ha, har, X₁, X₀, -, -, hX⟩ := m.exists_isSolution hf hβ₁ hβ₀ hS
  have hx := m.mem_between hX
  have hc := m.isCobordism.isClock m.isReadAt₁ m.isReadAt₀
  have hN (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ : Fin 1 => S₁.datum) (fun _ : Fin 1 => S₀.datum) k).term.IsRegular := by
    rcases k with k | k
    exacts [S₁.isRegular, S₀.isRegular]
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  have : ConnectedSpace (ConeManifold m.cone) :=
    inferInstanceAs (ConnectedSpace (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace
      (Sum.elim (fun _ : Fin 1 => S₁.datum) (fun _ : Fin 1 => S₀.datum) k).Slice := by
    rcases k with k | k
    exacts [K₁.connectedSpace, K₀.connectedSpace]
  obtain ⟨𝒮⟩ := m.isCobordism.nonempty_bordismSpaces
  have key {g : P.Crossing → ℍ[ℝ] → ℝ} (hg : IsPieceFunctions (pieceBall X) g) :=
    have hQ := m.isFamilyReading_of_isPieceFunctions hχ hg
    have hv := hQ.exists_variation m.isCobordism m.isCylindrical hc hN ha hx har 𝒮
    hQ.isRegular_iff m.isCobordism hc (hQ.isPathTermOf m.isCobordism) har m.isCylindrical hN hx ha
      hv.1 hv.2.1 (fun v => (hv.2.2 v).2) hf hβ₁ hβ₀ hS
  exact (key hχ).trans (key hφ).symm

end PairMember

end FurtherProofs.SingularCube

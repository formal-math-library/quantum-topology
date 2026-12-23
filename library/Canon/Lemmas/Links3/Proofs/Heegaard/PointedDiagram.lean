import Canon.Bridge.Proofs.Surface.OfType
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Handleslide
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.Links3.Proofs.Heegaard.CurveSystem
import Canon.Lemmas.Links3.Proofs.Heegaard.RiemannSurface
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface

/-!
# Pointed Heegaard diagrams on smooth surfaces and on Riemann surfaces

A pointed Heegaard diagram lives on a closed surface, which is either an oriented smooth surface
(`Canon.Floer.Heegaard.PointedHeegaardDiagram`, here a smooth diagram) or a Riemann surface
(`FloerAnalysis.PointedDiagram`). Forgetting the complex structure makes the second kind into the
first. Up to diffeomorphism this is a bijection onto the smooth diagrams with at least one circle of
each kind, and it respects admissible diagrams and nice ones.

## Main definitions

* `Published3.Links.Heegaard.smoothDiagram`: the smooth diagram of a pointed diagram.
* `Published3.Links.Heegaard.IsIsomorphism`: isomorphisms of smooth diagrams.
* `Published3.Links.Heegaard.complexDiagram`: the pointed diagram of a smooth diagram.

## Main results

* `Published3.Links.Heegaard.exists_isIsomorphism`: every smooth diagram with circles comes from a
  pointed diagram.
* `Published3.Links.Heegaard.exists_isIsomorphism_iff`: two pointed diagrams give isomorphic smooth
  diagrams exactly when they are diffeomorphic.
* `Published3.Links.Heegaard.IsIsomorphism.isAdmissible_iff`,
  `Published3.Links.Heegaard.IsIsomorphism.isNice_iff`: admissible and nice diagrams correspond.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Heegaard

open Canon Canon.Floer.Heegaard Sutured.Nice

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

section Orientation

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [PreconnectedSpace S] [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [CompactSpace T]
  [PreconnectedSpace T]

/-- The derivative of the change of charts is the identification of the complex numbers with the
plane. -/
theorem hasMFDerivAt_toPlane (x : S) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) (toPlane S) x
      (Frame.toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨(toPlane S).continuous.continuousAt, ?_⟩
  simp only [mfld_simps]
  refine (Frame.toPlane.hasFDerivAt.congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with v hv
  exact congrArg Frame.toPlane ((chartAt ℂ x).right_inv hv)

/-- A diffeomorphism of Riemann surfaces preserves orientation for the charts in the plane exactly
when its derivatives have positive determinant. -/
theorem isOrientationPreserving_iff {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
    {Φ : (wholeFrame S).Closed ≃ₘ⟮𝓡 2, 𝓡 2⟯ (wholeFrame T).Closed}
    (h : Φ ∘ toPlane S = toPlane T ∘ e) :
    IsOrientationPreserving (wholeFrame S).orientation (wholeFrame T).orientation Φ ↔
      FloerAnalysis.IsOrientationPreservingOn e univ := by
  have key : ∀ x : S, (differential (𝓡 2) (𝓡 2) Φ (toPlane S x)).det =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det := fun x => by
    have h1 := (hasMFDerivAt_toPlane (e x)).comp x
      (e.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
    have h2 := (Φ.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp x
      (hasMFDerivAt_toPlane x)
    rw [h] at h2
    have h3 := hasMFDerivAt_unique h2 h1
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      differential (𝓡 2) (𝓡 2) Φ (toPlane S x)
    let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x
    have hAB : A.toLinearMap = Frame.toPlane.toLinearEquiv.toLinearMap ∘ₗ B.toLinearMap ∘ₗ
        Frame.toPlane.toLinearEquiv.symm.toLinearMap := LinearMap.ext fun v =>
      (congrArg A (Frame.toPlane.apply_symm_apply v)).symm.trans
        (DFunLike.congr_fun h3 (Frame.toPlane.symm v))
    exact (congrArg LinearMap.det hAB).trans (LinearMap.det_conj _ _)
  refine ⟨fun hΦ x _ => (key x).symm ▸ ?_, fun he x => ?_⟩
  · exact (preservesOrientation_self_iff_det_pos _ _).1 (hΦ (toPlane S x))
  · exact (preservesOrientation_self_iff_det_pos _ _).2 ((he x trivial).trans_eq (key x).symm)

end Orientation

variable (D : FloerAnalysis.PointedDiagram)

/-- The circles and base points of a pointed diagram. -/
def curves : CurveSystem (wholeFrame D.Surface).Closed (D.genus + D.k - 1) D.k :=
  ⟨fun i => range (D.lower (i.cast D.genus_add_k_sub_one)),
    fun i => range (D.upper (i.cast D.genus_add_k_sub_one)), D.w⟩

/-- The points of the lower circles. -/
theorem alphaUnion_curves : (curves D).alphaUnion = ⋃ i, range (D.lower i) :=
  (finCongr D.genus_add_k_sub_one).surjective.iUnion_comp fun i => range (D.lower i)

/-- The points of the upper circles. -/
theorem betaUnion_curves : (curves D).betaUnion = ⋃ i, range (D.upper i) :=
  (finCongr D.genus_add_k_sub_one).surjective.iUnion_comp fun i => range (D.upper i)

/-- The circles of a pointed diagram cross. -/
theorem isTransverse_curves : (curves D).IsTransverse (wholeFrame D.Surface).orientation := by
  have h := isTransverse_pairSystem (F := wholeFrame D.Surface) (FloerAnalysis.Cells.cellPair D)
    D.w fun c i => by
      cases c
      exacts [((D.lower_isSmoothEmbedding i).comp_circleExp (by simp)).1,
        ((D.upper_isSmoothEmbedding i).comp_circleExp (by simp)).1]
  refine isTransverse_map h (Ψ := Diffeomorph.refl (𝓡 2) _ ∞) (isOrientationPreserving_id _) ?_ ?_
  · rw [alphaUnion_curves]
    exact image_id _
  · rw [betaUnion_curves]
    exact image_id _

/-- **A pointed diagram as a smooth diagram**: the oriented smooth surface that underlies its
Riemann surface, with the same circles and base points. -/
def smoothDiagram : PointedHeegaardDiagram where
  surface := (wholeFrame D.Surface).Closed
  orientation := (wholeFrame D.Surface).orientation
  genus := D.genus
  numBasepoints := D.k
  isSurfaceOfGenus := D.isOfType.isSurfaceOfType
  numBasepoints_pos := by
    obtain ⟨x, hx⟩ := (FloerAnalysis.dense_compl_iUnion_range D.isCurveFamily_lower).nonempty
    exact Fin.pos (D.lower_component x hx).choose
  curves := curves D
  alpha_circle i := ⟨_, isSmoothEmbedding_comp (toPlane D.Surface) (D.lower_isSmoothEmbedding _),
    rfl⟩
  beta_circle i := ⟨_, isSmoothEmbedding_comp (toPlane D.Surface) (D.upper_isSmoothEmbedding _),
    rfl⟩
  alpha_disjoint _ _ h := D.lower_disjoint ((Fin.cast_injective _).ne h)
  beta_disjoint _ _ h := D.upper_disjoint ((Fin.cast_injective _).ne h)
  isTransverse := isTransverse_curves D
  base_mem_complement i := by
    rw [CurveSystem.complement, alphaUnion_curves, betaUnion_curves]
    exact D.w_notMem i
  existsUnique_base_alpha := by
    rw [alphaUnion_curves]
    exact D.lower_component
  existsUnique_base_beta := by
    rw [betaUnion_curves]
    exact D.upper_component

/-- The alpha circles of the smooth diagram are the lower circles. -/
theorem range_alpha_smoothDiagram :
    range (smoothDiagram D).curves.alpha = range fun i => range (D.lower i) :=
  (finCongr D.genus_add_k_sub_one).surjective.range_comp fun i => range (D.lower i)

/-- The beta circles of the smooth diagram are the upper circles. -/
theorem range_beta_smoothDiagram :
    range (smoothDiagram D).curves.beta = range fun i => range (D.upper i) :=
  (finCongr D.genus_add_k_sub_one).surjective.range_comp fun i => range (D.upper i)

/-- The base points of the smooth diagram are those of the pointed diagram. -/
theorem base_smoothDiagram : (smoothDiagram D).curves.base = D.w :=
  rfl

/-- The diffeomorphism `Φ` is an *isomorphism* of pointed diagrams: it preserves the orientation of
the surfaces and carries the alpha circles, the beta circles and the base points to those of the
other diagram, up to their numbering. -/
structure IsIsomorphism {H H' : PointedHeegaardDiagram} (Φ : H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ H'.surface) :
    Prop where
  isOrientationPreserving : IsOrientationPreserving H.orientation H'.orientation Φ
  range_alpha : (range fun i => Φ '' H.curves.alpha i) = range H'.curves.alpha
  range_beta : (range fun i => Φ '' H.curves.beta i) = range H'.curves.beta
  image_base : Φ '' range H.curves.base = range H'.curves.base

section Isomorphism

variable {H K L : PointedHeegaardDiagram} {Φ : H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ K.surface}
  {Ψ : K.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ L.surface}

/-- The images of a family of sets under two maps. -/
theorem range_image_comp {ι X Y Z : Type*} (g : Y → Z) (f : X → Y) (a : ι → Set X) :
    (range fun i => (g ∘ f) '' a i) = image g '' range fun i => f '' a i := by
  rw [← range_comp]
  exact congrArg range (funext fun i => image_comp g f (a i))

/-- Isomorphisms compose. -/
theorem IsIsomorphism.trans (hΦ : IsIsomorphism Φ) (hΨ : IsIsomorphism Ψ) :
    IsIsomorphism (Φ.trans Ψ) where
  isOrientationPreserving := hΨ.isOrientationPreserving.comp hΦ.isOrientationPreserving
    (Ψ.contMDiff.mdifferentiable (by simp)) (Φ.contMDiff.mdifferentiable (by simp))
  range_alpha := (range_image_comp Ψ Φ _).trans <| by
    rw [hΦ.range_alpha, ← range_comp]
    exact hΨ.range_alpha
  range_beta := (range_image_comp Ψ Φ _).trans <| by
    rw [hΦ.range_beta, ← range_comp]
    exact hΨ.range_beta
  image_base := (image_comp Ψ Φ _).trans <| by rw [hΦ.image_base, hΨ.image_base]

/-- The inverse of an isomorphism is one. -/
theorem IsIsomorphism.symm (hΦ : IsIsomorphism Φ) : IsIsomorphism Φ.symm where
  isOrientationPreserving := hΦ.isOrientationPreserving.symm_diffeomorph
  range_alpha := by
    rw [show (fun i => Φ.symm '' K.curves.alpha i) = image Φ.symm ∘ K.curves.alpha from rfl,
      range_comp, ← hΦ.range_alpha, ← range_comp]
    simp [comp_def, image_image]
  range_beta := by
    rw [show (fun i => Φ.symm '' K.curves.beta i) = image Φ.symm ∘ K.curves.beta from rfl,
      range_comp, ← hΦ.range_beta, ← range_comp]
    simp [comp_def, image_image]
  image_base := by
    rw [← hΦ.image_base, image_image]
    simp

end Isomorphism

section Complex

variable (H : PointedHeegaardDiagram) {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] (Φ : H.surface ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ S)

/-- The alpha circles of a smooth diagram, on a Riemann surface. -/
def alphaCircle (i : Fin (H.genus + H.numBasepoints - 1)) : Circle → S :=
  Φ ∘ (H.alpha_circle i).choose

/-- The beta circles of a smooth diagram, on a Riemann surface. -/
def betaCircle (i : Fin (H.genus + H.numBasepoints - 1)) : Circle → S :=
  Φ ∘ (H.beta_circle i).choose

omit [RiemannSurface S] in
theorem range_alphaCircle (i : Fin (H.genus + H.numBasepoints - 1)) :
    range (alphaCircle H Φ i) = Φ '' H.curves.alpha i := by
  rw [alphaCircle, range_comp, (H.alpha_circle i).choose_spec.2]

omit [RiemannSurface S] in
theorem range_betaCircle (i : Fin (H.genus + H.numBasepoints - 1)) :
    range (betaCircle H Φ i) = Φ '' H.curves.beta i := by
  rw [betaCircle, range_comp, (H.beta_circle i).choose_spec.2]

theorem isSmoothEmbedding_alphaCircle (i : Fin (H.genus + H.numBasepoints - 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (alphaCircle H Φ i) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  exact isSmoothEmbedding_comp Φ (H.alpha_circle i).choose_spec.1

theorem isSmoothEmbedding_betaCircle (i : Fin (H.genus + H.numBasepoints - 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (betaCircle H Φ i) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  exact isSmoothEmbedding_comp Φ (H.beta_circle i).choose_spec.1

omit [RiemannSurface S] in
theorem pairwise_disjoint_alphaCircle :
    Pairwise fun i j => Disjoint (range (alphaCircle H Φ i)) (range (alphaCircle H Φ j)) :=
  fun i j hij => by
    simpa only [range_alphaCircle] using
      (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (H.alpha_disjoint hij)

omit [RiemannSurface S] in
theorem pairwise_disjoint_betaCircle :
    Pairwise fun i j => Disjoint (range (betaCircle H Φ i)) (range (betaCircle H Φ j)) :=
  fun i j hij => by
    simpa only [range_betaCircle] using
      (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (H.beta_disjoint hij)

/-- The base points of a smooth diagram are distinct. -/
theorem injective_base : Injective H.curves.base := fun i j hij => by
  have hi : H.curves.base i ∈ H.curves.alphaUnionᶜ := fun h => H.base_mem_complement i (Or.inl h)
  have hm := mem_connectedComponentIn hi
  exact (H.existsUnique_base_alpha _ hi).unique hm (hij ▸ hm)

variable {H Φ}

omit [RiemannSurface S] in
/-- The condition on the base points, carried to the Riemann surface. -/
theorem existsUnique_mem_image {A : Set H.surface}
    (h : ∀ z ∈ Aᶜ, ∃! i, H.curves.base i ∈ connectedComponentIn Aᶜ z) {B : Set S}
    (hB : B = Φ '' A) (p : S) (hp : p ∉ B) :
    ∃! i, (Φ ∘ H.curves.base) i ∈ connectedComponentIn Bᶜ p := by
  obtain ⟨z, rfl⟩ := Φ.toHomeomorph.surjective p
  have hz : z ∈ Aᶜ := fun hz => hp (hB ▸ mem_image_of_mem Φ hz)
  have hAB : Bᶜ = Φ.toHomeomorph '' Aᶜ := by
    rw [hB, image_compl_eq Φ.toHomeomorph.bijective]
    rfl
  rw [hAB, ← Φ.toHomeomorph.image_connectedComponentIn hz]
  exact (existsUnique_congr fun i => Φ.toHomeomorph.injective.mem_set_image).2 (h z hz)

variable [CompactSpace S] [PreconnectedSpace S]

/-- Smooth circles on the Riemann surface over the alpha and the beta circles meet at independent
velocities. -/
theorem crosses_circles (hΦ : IsOrientationPreserving H.orientation (wholeFrame S).orientation
    (Φ.trans (toPlane S))) {a b : Fin (H.genus + H.numBasepoints - 1) → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (haα : ∀ i, range (a i) = Φ '' H.curves.alpha i)
    (hbβ : ∀ i, range (b i) = Φ '' H.curves.beta i) :
    HeegaardFloer.CurveFamily.Crosses a b := by
  let c : CurveSystem (wholeFrame S).Closed (H.genus + H.numBasepoints - 1) H.numBasepoints :=
    ⟨fun i => Φ '' H.curves.alpha i, fun i => Φ '' H.curves.beta i, Φ ∘ H.curves.base⟩
  have hc : c.IsTransverse (wholeFrame S).orientation :=
    isTransverse_map H.isTransverse hΦ image_iUnion image_iUnion
  have hd : ∀ {s : Fin (H.genus + H.numBasepoints - 1) → Set H.surface}
      {c : Fin (H.genus + H.numBasepoints - 1) → Circle → S}, Pairwise (Disjoint on s) →
      (∀ i, range (c i) = Φ '' s i) →
        Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := fun hs hc i j hij => by
    simpa only [hc] using (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (hs hij)
  exact FloerAnalysis.MOV.crosses_symm (crosses_of_isTransverse (F := wholeFrame S) hc
    (FloerAnalysis.TorusChart.isCurveFamily hb (hd H.beta_disjoint hbβ))
    (FloerAnalysis.TorusChart.isCurveFamily ha (hd H.alpha_disjoint haα))
    (fun i => (hbβ i).trans_subset (subset_iUnion c.beta i))
    fun i => (haα i).trans_subset (subset_iUnion c.alpha i))

/-- **A smooth diagram as a pointed diagram** on a Riemann surface diffeomorphic to its surface. -/
def complexDiagram (hd : 0 < H.genus + H.numBasepoints - 1)
    (hΦ : IsOrientationPreserving H.orientation (wholeFrame S).orientation
      (Φ.trans (toPlane S))) : FloerAnalysis.PointedDiagram where
  genus := H.genus
  k := H.numBasepoints
  d := H.genus + H.numBasepoints - 1
  d_add_one := by omega
  d_pos := hd
  Surface := S
  nonemptySurface := ⟨Φ (H.curves.base ⟨0, H.numBasepoints_pos⟩)⟩
  isOfType := by
    have : ConnectedSpace S := ⟨⟨Φ (H.curves.base ⟨0, H.numBasepoints_pos⟩)⟩⟩
    obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType S
    rwa [((H.isSurfaceOfGenus.of_homeomorph Φ.toHomeomorph).unique hg.isSurfaceOfType).1]
  lower := alphaCircle H Φ
  upper := betaCircle H Φ
  w := Φ ∘ H.curves.base
  lower_isSmoothEmbedding := isSmoothEmbedding_alphaCircle H Φ
  upper_isSmoothEmbedding := isSmoothEmbedding_betaCircle H Φ
  lower_disjoint := pairwise_disjoint_alphaCircle H Φ
  upper_disjoint := pairwise_disjoint_betaCircle H Φ
  transverse := crosses_circles hΦ (isSmoothEmbedding_alphaCircle H Φ)
    (isSmoothEmbedding_betaCircle H Φ) (range_alphaCircle H Φ) (range_betaCircle H Φ)
  w_injective := Φ.injective.comp (injective_base H)
  w_notMem m h := H.base_mem_complement m <| by
    simp only [range_alphaCircle, range_betaCircle, ← image_iUnion, ← image_union] at h
    exact (Injective.mem_set_image (f := Φ) Φ.injective).1 h
  lower_component := existsUnique_mem_image H.existsUnique_base_alpha (by
    rw [CurveSystem.alphaUnion, image_iUnion]
    exact iUnion_congr (range_alphaCircle H Φ))
  upper_component := existsUnique_mem_image H.existsUnique_base_beta (by
    rw [CurveSystem.betaUnion, image_iUnion]
    exact iUnion_congr (range_betaCircle H Φ))

/-- The pointed diagram of a smooth diagram is isomorphic to it. -/
theorem isIsomorphism_complexDiagram (hd : 0 < H.genus + H.numBasepoints - 1)
    (hΦ : IsOrientationPreserving H.orientation (wholeFrame S).orientation (Φ.trans (toPlane S))) :
    IsIsomorphism (H := H) (H' := smoothDiagram (complexDiagram hd hΦ)) (Φ.trans (toPlane S)) where
  isOrientationPreserving := hΦ
  range_alpha := by
    rw [range_alpha_smoothDiagram]
    exact congrArg range (funext fun i => (range_alphaCircle H Φ i).symm)
  range_beta := by
    rw [range_beta_smoothDiagram]
    exact congrArg range (funext fun i => (range_betaCircle H Φ i).symm)
  image_base := (range_comp _ _).symm

end Complex

/-- **Every smooth diagram with circles is a pointed diagram** on a Riemann surface, up to an
isomorphism. -/
theorem exists_isIsomorphism (H : PointedHeegaardDiagram)
    (hd : 0 < H.genus + H.numBasepoints - 1) :
    ∃ (D : FloerAnalysis.PointedDiagram)
      (Φ : H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D).surface), IsIsomorphism Φ := by
  have := H.isSurfaceOfGenus.connectedSpace
  obtain ⟨cs, hR, Ψ, -, hΨ⟩ := exists_riemannSurface H.orientation
  exact ⟨_, _, isIsomorphism_complexDiagram (Φ := Ψ.trans (toPlane H.surface).symm) hd hΨ⟩

/-- The images of the alpha circles. -/
theorem range_image_alpha (D : FloerAnalysis.PointedDiagram) {Y : Type*} (f : D.Surface → Y) :
    (range fun i => f '' (smoothDiagram D).curves.alpha i) = range fun i => range (f ∘ D.lower i) :=
  (range_comp (image f) _).trans <| (congrArg (image (image f)) (range_alpha_smoothDiagram D)).trans
    <| (range_comp _ _).symm.trans (congrArg range (funext fun _ => (range_comp _ _).symm))

/-- The images of the beta circles. -/
theorem range_image_beta (D : FloerAnalysis.PointedDiagram) {Y : Type*} (f : D.Surface → Y) :
    (range fun i => f '' (smoothDiagram D).curves.beta i) = range fun i => range (f ∘ D.upper i) :=
  (range_comp (image f) _).trans <| (congrArg (image (image f)) (range_beta_smoothDiagram D)).trans
    <| (range_comp _ _).symm.trans (congrArg range (funext fun _ => (range_comp _ _).symm))

/-- **Pointed diagrams are isomorphic exactly when they are diffeomorphic.** -/
theorem exists_isIsomorphism_iff {D D' : FloerAnalysis.PointedDiagram} :
    (∃ Φ : (smoothDiagram D).surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D').surface, IsIsomorphism Φ) ↔
      D.AreDiffeomorphic ∅ D' ∅ := by
  constructor
  · rintro ⟨Φ, hΦ, hα, hβ, hw⟩
    refine ⟨(toPlane D.Surface).trans (Φ.trans (toPlane D'.Surface).symm),
      ⟨(isOrientationPreserving_iff rfl).1 hΦ, ?_, ?_, hw⟩, image_empty _⟩
    · exact (range_image_alpha D Φ).symm.trans (hα.trans (range_alpha_smoothDiagram D'))
    · exact (range_image_beta D Φ).symm.trans (hβ.trans (range_beta_smoothDiagram D'))
  · rintro ⟨e, ⟨he, hα, hβ, hw⟩, -⟩
    refine ⟨(toPlane D.Surface).symm.trans (e.trans (toPlane D'.Surface)),
      ⟨(isOrientationPreserving_iff rfl).2 he, ?_, ?_, hw⟩⟩
    · exact (range_image_alpha D e).trans (hα.trans (range_alpha_smoothDiagram D').symm)
    · exact (range_image_beta D e).trans (hβ.trans (range_beta_smoothDiagram D').symm)

section Isomorphism

variable {H : PointedHeegaardDiagram} {D : FloerAnalysis.PointedDiagram}
  {Φ : H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D).surface}

/-- An isomorphism carries the alpha circles to the lower circles. -/
theorem IsIsomorphism.circleSet_lower (hΦ : IsIsomorphism Φ) :
    Manifold3.circleSet D.lower = Φ '' H.curves.alphaUnion :=
  (sUnion_range _).symm.trans <| (congrArg sUnion
    (hΦ.range_alpha.trans (range_alpha_smoothDiagram D))).symm.trans <|
      (sUnion_range _).trans image_iUnion.symm

/-- An isomorphism carries the beta circles to the upper circles. -/
theorem IsIsomorphism.circleSet_upper (hΦ : IsIsomorphism Φ) :
    Manifold3.circleSet D.upper = Φ '' H.curves.betaUnion :=
  (sUnion_range _).symm.trans <| (congrArg sUnion
    (hΦ.range_beta.trans (range_beta_smoothDiagram D))).symm.trans <|
      (sUnion_range _).trans image_iUnion.symm

/-- **Admissible diagrams.** A smooth diagram is admissible exactly when the pointed diagram
isomorphic to it is. -/
theorem IsIsomorphism.isAdmissible_iff (hΦ : IsIsomorphism Φ) :
    H.IsAdmissible ↔ D.IsAdmissible := by
  let ι : H.surface → D.Surface := Φ
  have hι : IsEmbedding ι := Φ.toHomeomorph.isEmbedding
  have h := Heegaard.isAdmissible_iff hι H.isTransverse hΦ.circleSet_lower hΦ.circleSet_upper
  rw [show range ι = univ from Φ.toHomeomorph.surjective.range_eq,
    show ι '' range H.curves.base = range D.w from hΦ.image_base] at h
  exact h

/-- **Nice diagrams.** A smooth diagram is nice exactly when the circles of the pointed diagram
isomorphic to it form a nice diagram. -/
theorem IsIsomorphism.isNice_iff (hΦ : IsIsomorphism Φ) :
    H.IsNice ↔ Manifold3.IsNiceDiagram univ D.lower D.upper (range D.w) := by
  let ι : H.surface → D.Surface := Φ
  have hι : IsEmbedding ι := Φ.toHomeomorph.isEmbedding
  have h := Heegaard.isNice_iff hι H.isTransverse H.finite_crossings hΦ.circleSet_lower
    hΦ.circleSet_upper
  rw [show range ι = univ from Φ.toHomeomorph.surjective.range_eq,
    show ι '' range H.curves.base = range D.w from hΦ.image_base] at h
  exact h

end Isomorphism

end Published3.Links.Heegaard

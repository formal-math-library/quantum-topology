/-
The number of a closed diagram drawn in the 3-sphere by any chart.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Closed diagrams in the 3-sphere

Any two charts of the 3-sphere defined on all of space agree on the cube up to a diffeomorphism, by
the disc theorem.  So a closed diagram drawn by any of them is presented by the empty link, and in
every Reshetikhin–Turaev theory its number is `D⁻¹` times the value of the diagram.

## Main results

* `FurtherTheory.FRSCorrelator.exists_diffeomorph_sphereChart`: the diffeomorphism.
* `FurtherTheory.FRSCorrelator.closedValue_sphere_weight`,
  `FurtherTheory.FRSCorrelator.closedValue_sphere`: the number.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Function Metric Filter
open DefectTQFT ReshetikhinTuraev
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSCorrelator

/-- A smooth map of Euclidean space that preserves orientation is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_preserves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {o : Manifold.Orientation I M} {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → M}
    (hf : ContMDiff (𝓡 n) I ∞ f) (ho : (Manifold.Orientation.euclidean n).Preserves o f) :
    IsLocalDiffeomorph (𝓡 n) I ∞ f := fun x => by
  obtain ⟨A, hA, -⟩ := ho x
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall hf)
    ((funext hA : ⇑A = _) ▸ A.bijective)

/-- The image of a figure depends on the map near its ribbons and on its coupons only. -/
theorem image_congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {C : Type*} [Category* C] {f h : ℝ × ℝ × ℝ → M} {F : Figure C}
    (h₁ : ∀ z ∈ F.1, f =ᶠ[𝓝 z.1] h) (h₂ : ∀ w ∈ F.2, ∀ q, f (w.1 q) = h (w.1 q)) :
    Figure.image I f F = Figure.image I h F := by
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_)
  · refine Sigma.ext (h₁ z hz).self_of_nhds (heq_of_eq ?_)
    rw [(h₁ z hz).mfderiv_eq]
    rfl
  · refine exists_congr fun w₀ => and_congr_right fun hw₀ => and_congr_right fun _ => ?_
    rw [show f ∘ w₀.1 = h ∘ w₀.1 from funext (h₂ w₀ hw₀)]

/-- Euclidean space as a ball around the centre of the cube. -/
def cubeBall (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, 1 / 2) + Knot.coords3 v

theorem contDiff_cubeBall : ContDiff ℝ ∞ cubeBall :=
  contDiff_const.add Knot.coords3.contDiff

theorem cubeBall_injective : Function.Injective cubeBall := fun v w h => by
  have := congrArg Skein.ofCoords3 (add_left_cancel h)
  rwa [Skein.ofCoords3_coords3, Skein.ofCoords3_coords3] at this

theorem preserves_cubeBall : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) cubeBall := fun v => by
  obtain ⟨q, rfl⟩ : ∃ q, Skein.ofCoords3 q = v := ⟨_, Skein.ofCoords3_coords3 v⟩
  refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_ofCoords3 q) ?_
    (contDiff_cubeBall.differentiable (by simp) _).mdifferentiableAt
    Skein.ofCoords3.differentiableAt.mdifferentiableAt
  have he : cubeBall ∘ Skein.ofCoords3 = fun p => ((1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + p :=
    funext fun p => by rw [comp_apply, cubeBall, Skein.coords3_ofCoords3]
  rw [he]
  refine preservesAt_space_of_det3_pos ?_
  rw [fderiv_const_add, fderiv_fun_id]
  simp [det3]

theorem mem_closedBall_of_mem_openCube {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    ∃ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, cubeBall v = p := by
  refine ⟨Skein.ofCoords3 (p - (1 / 2, 1 / 2, 1 / 2)), ?_, ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hp
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Skein.ofCoords3_apply] at *
    nlinarith
  · rw [cubeBall, Skein.coords3_ofCoords3, add_sub_cancel]

theorem connectedSpace_sphere_carrier : ConnectedSpace (BordismB.sphere 2).carrier := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact inferInstanceAs (ConnectedSpace
    (Manifold.OverHalfSpace 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))

variable {χ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier}

/-- **A chart of the 3-sphere defined on all of space** is the inverse stereographic projection on
the open cube, up to a diffeomorphism. -/
theorem exists_diffeomorph_sphereChart (hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ)
    (hinj : Function.Injective χ)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (BordismB.sphere 2).orientation χ) :
    ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯
        (BordismB.sphere 2).carrier,
      (Manifold.sphereOrientation 3).Preserves (BordismB.sphere 2).orientation ψ ∧
        ∀ p ∈ openCube, ψ (CGP.sphereChart p) = χ p := by
  let ψ₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯
      (BordismB.sphere 2).carrier :=
    Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  have hψ₀ : (Manifold.sphereOrientation 3).Preserves (BordismB.sphere 2).orientation ψ₀ :=
    CGP.preserves_diffeomorph_overHalfSpace_sphere
  let χ₀ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier :=
    fun p => ψ₀ (Knot.stereoInv (Skein.ofCoords3 p))
  have hχ₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ₀ :=
    ψ₀.contMDiff.comp contMDiff_stereoInv_ofCoords3
  have ho₀ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (BordismB.sphere 2).orientation χ₀ := fun p =>
    (hψ₀ _).comp (preserves_stereoInv_ofCoords3 p) (ψ₀.mdifferentiable (by simp) _)
      (contMDiff_stereoInv_ofCoords3.mdifferentiableAt (by simp))
  have key : ∀ χ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
        (BordismB.sphere 2).orientation χ →
      ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ (χ ∘ cubeBall) ∧
        (Manifold.Orientation.euclidean 3).Preserves (BordismB.sphere 2).orientation
          (χ ∘ cubeBall) := fun χ h h' =>
    ⟨h.comp contDiff_cubeBall.contMDiff, fun v => (h' _).comp (preserves_cubeBall v)
      (h.mdifferentiableAt (by simp))
      (contDiff_cubeBall.differentiable (by simp) _).mdifferentiableAt⟩
  obtain ⟨h1, h1'⟩ := key χ₀ hχ₀ ho₀
  obtain ⟨h2, h2'⟩ := key χ hχ ho
  have := connectedSpace_sphere_carrier
  obtain ⟨g, hg, -, he⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (BordismB.sphere 2).orientation isOpen_univ isPreconnected_univ
    (fun _ _ => have : BoundarylessManifold (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier :=
      inferInstanceAs (BoundarylessManifold (𝓡∂ 3)
        (Manifold.OverHalfSpace 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      BoundarylessManifold.isInteriorPoint)
    (isLocalDiffeomorph_of_preserves h1 h1') ((ψ₀.injective.comp
      injective_stereoInv_ofCoords3).comp cubeBall_injective) h1' (fun _ => mem_univ _)
    (isLocalDiffeomorph_of_preserves h2 h2') (hinj.comp cubeBall_injective) h2' fun _ => mem_univ _
  refine ⟨ψ₀.trans g, fun x => (hg _ _).comp (hψ₀ x) (g.mdifferentiable (by simp) _)
    (ψ₀.mdifferentiable (by simp) _), fun p hp => ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_closedBall_of_mem_openCube hp
  rw [CGP.sphereChart_eq]
  exact he v hv

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- A graph presented by the empty link and an expression of value `a` has the invariant
`D⁻¹ a`, times the factor of its weight. -/
theorem isGraphInvariant_of_emptyTube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (hθ : TensorCat.IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) {T : InManifold C o}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 0 → Fin Λ.graph.ribbons}
    (hP : CGP.IsSurgeryPresentation CGP.emptyTube φ Λ κ T)
    {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : Λ.IsPresentedBy G) {a : k} (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) (n : ℤ) :
    IsGraphInvariant k θ D T n (anomalyFactor k θ D n * (D⁻¹ * a)) := by
  obtain ⟨hfin, -⟩ := hθ.1.2
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  refine ⟨hθ, hD, inferInstance, 0, _, CGP.emptyTube, φ, Λ, κ, fun _ => a, hP,
    fun _ => ⟨Λ, G, ⟨rfl, ?_⟩, hG, ha⟩, ?_⟩
  · ext ⟨p, t, f, X⟩
    refine ⟨fun h => ⟨X, h, Or.inl ⟨fun i => i.elim0, rfl⟩⟩, ?_⟩
    rintro ⟨Y, h, ⟨-, rfl⟩ | ⟨i, -⟩⟩
    · exact h
    · exact i.elim0
  · simp [surgeryFactor, Matrix.signature_of_isEmpty]

/-- **A closed diagram drawn in the 3-sphere** by any chart defined on all of space has, in every
theory, the number `D⁻¹` times the value of the diagram, times the factor of its weight. -/
theorem closedValue_sphere_weight (Z : RTTheory k θ D)
    (hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ) (hinj : Function.Injective χ)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (BordismB.sphere 2).orientation χ)
    (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) (BordismB.sphere 2))
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hT : T.figure = Figure.image (𝓡∂ (2 + 1)) χ Λ.figure)
    {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : Λ.IsPresentedBy G) {a : k} (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) (n : ℤ) :
    closedValue Z.map Z.unit ⟨BordismB.sphere 2, T, n⟩ = anomalyFactor k θ D n * (D⁻¹ * a) := by
  obtain ⟨T₀, hT₀, ⟨_, hz, hD, -⟩, hall⟩ :=
    Z.isGraphTQFT.2.2 ⟨BordismB.sphere 2, T, n⟩ connectedSpace_sphere_carrier
  obtain ⟨ψ, hψ, he⟩ := exists_diffeomorph_sphereChart hχ hinj ho
  have hΛ := RibbonGraphB.support_subset_openCube_of_pts_eq_empty Λ rfl rfl
  rw [Λ.support_eq_figure] at hΛ
  obtain rfl : T₀ = (sphereGraph Λ).mapDiffeomorph ψ hψ := by
    refine InManifold.ext_figure ((hT₀.trans hT).trans ?_)
    refine (image_congr_of_eventuallyEq (fun z hz => ?_) fun w hw q => ?_).trans
      (InManifold.mapDiffeomorph_figure_eq_image (f := CGP.sphereChart) (F := Λ.figure)
        rfl ψ hψ).symm
    · filter_upwards [isOpen_openCube.mem_nhds (hΛ (Or.inl ⟨z, hz, rfl⟩))] with p hp
      exact (he p hp).symm
    · exact (he _ (hΛ (Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)))).symm
  have h := hall _ (isGraphInvariant_of_emptyTube hz hD
    ((CGP.isSurgeryPresentation_sphereGraph Λ fun i => i.elim0).comp_diffeomorph ψ hψ) hG ha n)
  exact (congrArg (fun f => f.hom (1 : k)) h).trans (mul_one _)

/-- The number of a closed diagram drawn in the 3-sphere, without weight. -/
theorem closedValue_sphere (Z : RTTheory k θ D)
    (hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ) (hinj : Function.Injective χ)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (BordismB.sphere 2).orientation χ)
    (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) (BordismB.sphere 2))
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hT : T.figure = Figure.image (𝓡∂ (2 + 1)) χ Λ.figure)
    {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hG : Λ.IsPresentedBy G) {a : k} (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) :
    closedValue Z.map Z.unit ⟨BordismB.sphere 2, T, 0⟩ = D⁻¹ * a :=
  (closedValue_sphere_weight Z hχ hinj ho T hT hG ha 0).trans (by simp [anomalyFactor])

end FurtherTheory.FRSCorrelator

end

/-
The cube of links of the data of a cube of resolutions.
-/
import Canon.Lemmas.Manifold.GrowingBalls
import Canon.Lemmas.FurtherProofs.SingularCube.CubeSurface
import Canon.Lemmas.FurtherProofs.SingularCube.GivenEquations
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCubeOfResolutions

/-!
# The cube of links of the data of a cube of resolutions

The links of the data of a cube of resolutions, each with the Hopf link and its arc, are a cube of
links in the 3-sphere.  Off its balls the equations of the links may be a given equation of one
resolution.  The balls first grow, so that they contain those of the data, and then they are moved
near their spheres.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.IsCubeOfData`: the cube consists of the links of data.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.IsCubeOfData.eq_arcLink`: the links of the resolutions.
* `FurtherProofs.SingularCube.exists_isCubeOfData`: the cube, with equations.
-/

open Manifold Metric Set SingularInstanton
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : Diagram.PD} {o : P.Orientation}

/-- The cube `Z` consists of the links of the data `X` of a cube of resolutions, each with the Hopf
link and its arc.  Its balls contain those of the crossings, and agree with them except near their
spheres, where the pictures are rays. -/
structure SaddleCube.IsCubeOfData (Z : SaddleCube P.numCrossings) (X : ResolutionCubeData P o) :
    Prop where
  ball_apply (i : P.Crossing) (q : EuclideanSpace ℝ (Fin 3)) : ‖q‖ ^ 2 ≤ 7 / 8 →
    Z.ball i q = Knot.stereoInv (X.chart i q)
  image_subset (i : P.Crossing) :
    Knot.stereoInv '' (X.chart i '' closedBall 0 1) ⊆ Z.ball i '' Metric.ball 0 1
  carrier_link (v : P.Crossing → Fin 3) : (Z.link v).link.carrier =
    (X.link (cubeIndex v)).toSphere.carrier ∪
      ((range fun θ => X.ball 0 (ballCircle θ)) ∪ (fun w => X.ball 0 (ballDisk w)) '' sphere 0 1)
  image_arc (v : P.Crossing → Fin 3) :
    (Z.link v).arc '' Icc 0 1 = (fun s : ℝ => X.ball 0 (ballDisk s)) '' Icc 0 1

/-- The links of the resolutions are those of the data. -/
theorem SaddleCube.IsCubeOfData.eq_arcLink {Z : SaddleCube P.numCrossings}
    {X : ResolutionCubeData P o} (h : Z.IsCubeOfData X) (v : P.Crossing → Fin 2) :
    (Z.link (raise _ v)).link.carrier = (X.ball v).arcLink.link.carrier ∧
      (Z.link (raise _ v)).arc '' Icc 0 1 = (X.ball v).arcLink.arc '' Icc 0 1 := by
  have h0 : ⇑(X.ball 0) = ⇑(X.ball v) := X.ball_eq 0 v
  refine ⟨?_, ?_⟩
  · rw [h.carrier_link, carrier_arcLink_hopfBall, h0]
    rfl
  · rw [h.image_arc, h0]
    rfl

/-- The image of a cube shows the same diagram. -/
private theorem SaddleCube.IsPlanarAt.image {N : ℕ} {Z : SaddleCube N} {p : P.mirror.Edge}
    {C : PlanarCube P p} {c : P.Crossing → Fin N} {w : (P.Crossing → Fin 3) → Fin N → Fin 3}
    {Φ Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : Z.IsPlanarAt C c w Φ)
    (hΨ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ψ) :
    (Z.image Ψ hΨ).IsPlanarAt C c w (Φ.trans Ψ) where
  preserves := hΨ.comp h.preserves (Ψ.contMDiff.mdifferentiable (by simp))
    (Φ.contMDiff.mdifferentiable (by simp))
  ball_apply i q hq := congrArg Ψ (h.ball_apply i q hq)
  carrier_link v := (ArcLink.carrier_image _ _).trans
    ((congrArg (Ψ '' ·) (h.carrier_link v)).trans (image_comp Ψ Φ _).symm)
  image_arc v := (ArcLink.image_arc_image _ _ _).trans
    ((congrArg (Ψ '' ·) (h.image_arc v)).trans (image_image _ _ _))

/-- A map which keeps one link of a cube and the points of smaller balls keeps all links. -/
private theorem IsSaddleCube.image_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {N : ℕ} {L : (Fin N → Fin 3) → Set Y}
    {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y} (h : IsSaddleCube L φ) {r : ℝ} (hr : 0 < r)
    (hr2 : 7 / 8 ≤ r ^ 2) {v : Fin N → Fin 3} {θ : Y ≃ Y}
    (hθ : ∀ x ∈ ⋃ i, φ i '' closedBall 0 r, θ x = x) (hθv : ∀ x, θ x ∈ L v ↔ x ∈ L v)
    (w : Fin N → Fin 3) : θ '' L w = L w := by
  have h1 (x) : θ x ∈ L w ↔ x ∈ L w := by
    by_cases hx : x ∈ ⋃ i, φ i '' closedBall 0 r
    · rw [hθ x hx]
    have hx' : θ x ∉ ⋃ i, φ i '' closedBall 0 r := fun h1 => hx (θ.injective (hθ _ h1) ▸ h1)
    exact ⟨fun h1 => h.mem_of_notMem hr hr2 ((hθv x).1 (h.mem_of_notMem hr hr2 h1 hx')) hx,
      fun h1 => h.mem_of_notMem hr hr2 ((hθv x).2 (h.mem_of_notMem hr hr2 h1 hx)) hx'⟩
  ext x
  rw [Equiv.image_eq_preimage_symm, mem_preimage, ← h1, Equiv.apply_symm_apply]

section

variable (X : ResolutionCubeData P o)

/-- In the balls of the crossings the links are the pictures. -/
private theorem isStandard : IsStandard X.link X.chart := fun v i => (X.link_standard v i).trans
  (congrArg (X.chart i '' ·) (Set.ext fun p =>
    (InstantonFloer.CubeExample.mem_image_innerArcs (v i) p).symm))

private theorem isOrientedBall_chart (i : P.Crossing) :
    Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) (X.chart i) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := X.isDirectedCube.1
  exact (h i).1

private theorem injOn_chart (i : P.Crossing) : InjOn (X.chart i) (closedBall 0 2) := by
  have h : closedBall 0 2 ⊆ Skein.standardBall := fun q hq k =>
    ((PiLp.norm_apply_le q k).trans (mem_closedBall_zero_iff.1 hq)).trans (by norm_num)
  exact (isOrientedBall_chart X i).2.2.mono h

/-- The links in the 3-sphere show the pictures in the balls. -/
private theorem stereoInv_mem_iff (v : P.Crossing → Fin 2) (i : P.Crossing)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 1) :
    Knot.stereoInv (X.chart i q) ∈ (X.ball v).arcLink.link.carrier ↔
      InstantonFloer.CubeExample.turnEquation (vertexIndex v i) (0, q) = 0 := by
  refine Iff.trans ?_ ((isStandard X).mem_iff ((injOn_chart X i).mono
    (closedBall_subset_closedBall one_le_two)) (vertexIndex v) hq)
  have h1 {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) :
      X.ball v p ≠ Knot.stereoInv (X.chart i q) := fun h1 =>
    disjoint_left.1 (X.ball_disjoint v i) ⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩
      ⟨_, ⟨q, mem_closedBall_zero_iff.2 hq, rfl⟩, h1.symm⟩
  rw [carrier_arcLink_hopfBall, Knot.Link.carrier_toSphere]
  refine ⟨?_, fun h => .inl (mem_image_of_mem _ h)⟩
  rintro (h | ⟨θ, h⟩ | ⟨w, hw, h⟩)
  · exact Knot.stereoInv_injective.mem_set_image.1 h
  · exact (h1 (norm_ballCircle θ) h).elim
  · exact (h1 (norm_ballDisk (mem_sphere_zero_iff_norm.1 hw).le) h).elim

/-- The arc of the Hopf link is closed. -/
private theorem isClosed_arc :
    IsClosed ((fun s : ℝ => X.ball 0 (ballDisk s)) '' Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image ((X.ball 0).contMDiff'.continuous.comp
    (contDiff_ballDisk.continuous.comp Complex.continuous_ofReal))).isClosed

/-- Near the spheres the pictures are rays. -/
private theorem stereoInv_smul_mem (v : P.Crossing → Fin 2) (i : P.Crossing)
    (q : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (hc : 0 < c) (hq : √(7 / 8) ≤ ‖q‖) (hq' : ‖q‖ ≤ 1)
    (hcq : √(7 / 8) ≤ ‖c • q‖) (hcq' : ‖c • q‖ ≤ 1)
    (h : Knot.stereoInv (X.chart i q) ∈ (X.ball v).arcLink.link.carrier) :
    Knot.stereoInv (X.chart i (c • q)) ∈ (X.ball v).arcLink.link.carrier := by
  have h1 {q : EuclideanSpace ℝ (Fin 3)} (hq : √(7 / 8) ≤ ‖q‖) :=
    InstantonFloer.CubeExample.turnEquation_eq_zero_iff_ray (vertexIndex v i) (x := (0, q))
      (Real.sqrt_le_iff.1 hq).2
  exact (stereoInv_mem_iff X v i hcq').2 ((h1 hcq).2 ((InstantonFloer.CubeExample.isRayPoint_smul
    hc _).2 ((h1 hq).1 ((stereoInv_mem_iff X v i hq').1 h))))

/-- The balls of the crossings grow along the links. -/
private theorem exists_isotopy_grow {v : P.Crossing → Fin 2}
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
    (hf : IsEquation (𝓡 3) (X.ball v).arcLink.link.carrier f) :
    ∃ θ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsCompactlySupportedIsotopy (𝓡 3) θ ∧
      (∀ t, ∀ x ∈ (fun s : ℝ => X.ball 0 (ballDisk s)) '' Icc (0 : ℝ) 1, θ t x = x) ∧
      (∀ t i q, ‖q‖ ≤ √(7 / 8) → θ t (Knot.stereoInv (X.chart i q)) =
        Knot.stereoInv (X.chart i q)) ∧
      (∀ t x, θ t x ∈ (X.ball v).arcLink.link.carrier ↔ x ∈ (X.ball v).arcLink.link.carrier) ∧
      ∀ i, Knot.stereoInv '' (X.chart i '' closedBall 0 1) ⊆
        (fun q => θ 1 (Knot.stereoInv (X.chart i q))) '' ball 0 (15 / 16) := by
  let β (i : P.Crossing) : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Knot.stereoInv ∘ X.chart i
  have hβ (i) : Skein.IsOrientedBall (Manifold.sphereOrientation 3) (β i) :=
    (isOrientedBall_chart X i).comp Knot.contMDiff_stereoInv Knot.stereoInv_injective
      Knot.preserves_stereoInv
  have hd : Pairwise fun i j => Disjoint (β i '' closedBall 0 1) (β j '' closedBall 0 1) := by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := X.isDirectedCube.1
    intro i j hij
    simp only [β, image_comp]
    exact (disjoint_image_iff Knot.stereoInv_injective).2 (h hij)
  have hr : √(7 / 8) < (15 / 16 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  obtain ⟨θ, hθ, hθ1, hθS, hθβ⟩ := hf.exists_isotopy_grow (β := β)
    (fun i q => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun _ => (hβ i).1.contMDiffAt)
        ((hβ i).bijective_mfderiv q))
    (fun i => Knot.stereoInv_injective.comp_injOn (injOn_chart X i)) hd
    (isClosed_arc X).isOpen_compl (fun i => by
      rintro _ ⟨q, hq, rfl⟩ ⟨s, hs, h⟩
      refine disjoint_left.1 (X.ball_disjoint 0 i) ⟨_, mem_closedBall_zero_iff.2
        (norm_ballDisk ?_), h⟩ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2) (r := √(7 / 8)) (s := 15 / 16) (by positivity) hr (by norm_num)
    (stereoInv_smul_mem X v)
  refine ⟨θ, hθ, fun t x hx => hθ1 t x (.inl (not_not.2 hx)),
    fun t i q hq => hθ1 t _ (.inr ⟨i, q, mem_closedBall_zero_iff.2 hq, rfl⟩),
    fun t x => (hθS t x).1, fun i => ?_⟩
  have h := hθβ i
  rwa [image_image, image_comp] at h

end

/-- **The cube of links of the data of a cube of resolutions**, with equations of its links which
off the balls are a given one of one resolution. -/
theorem exists_isCubeOfData (X : ResolutionCubeData P o) (Q : SaddleEquations)
    {v : P.Crossing → Fin 2} {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
    (hf : IsEquation (𝓡 3) (X.ball v).arcLink.link.carrier f) :
    ∃ Z : SaddleCube P.numCrossings, Z.IsCubeOfData X ∧ Z.ShowsResolutions P id id ∧
      ∃ E : CubeEquations Q (fun w => (Z.link w).link.carrier) Z.ball,
        ∀ w, ∀ y ∉ ⋃ i, Z.ball i '' ball 0 1, IsConformalAt (𝓡 3) (E.equation w) f y := by
  obtain ⟨Z₀, hZ₀, C, Φ, hC⟩ :=
    exists_isCubeOf X.isDirectedCube.1 (isStandard X) (X.ball 0) (X.ball_disjoint 0)
  have hv : (Z₀.link (raise _ v)).link.carrier = (X.ball v).arcLink.link.carrier := by
    have h0 : ⇑(X.ball v) = (X.ball 0).toFun := X.ball_eq v 0
    rw [hZ₀.carrier_link, carrier_arcLink_hopfBall, h0]
    rfl
  -- the balls grow
  obtain ⟨θ, hθ, hθA, hθβ, hθS, hθ1⟩ := exists_isotopy_grow X hf
  have hθo := (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family θ hθ.1 hθ.2.1 1
  have hr : √(7 / 8) ≤ (15 / 16 : ℝ) := by
    rw [Real.sqrt_le_iff]
    norm_num
  let Z₁ := Z₀.image (θ 1) hθo
  have hL₁ (w) : (Z₁.link w).link.carrier = (Z₀.link w).link.carrier :=
    (ArcLink.carrier_image _ _).trans (Z₀.isSaddleCube.image_eq (r := √(7 / 8)) (by positivity)
      (by rw [Real.sq_sqrt (by norm_num)]) (v := raise _ v) (θ := (θ 1).toEquiv) (fun x hx => by
        obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
        have hq := mem_closedBall_zero_iff.1 hq
        rw [hZ₀.ball_apply i q (hq.trans hr)]
        exact hθβ 1 i q hq)
      (fun x => by rw [hv]; exact hθS 1 x) w)
  have hA₁ (w) : (Z₁.link w).arc '' Icc 0 1 = (fun s : ℝ => X.ball 0 (ballDisk s)) '' Icc 0 1 :=
    (ArcLink.image_arc_image _ _ _).trans ((congrArg (θ 1 '' ·) (hZ₀.image_arc w)).trans
      ((image_congr (hθA 1)).trans (image_id' _)))
  have h₁ : IsSaddleCube (fun w => (Z₀.link w).link.carrier) Z₁.ball := by
    have h := Z₁.isSaddleCube
    simp only [hL₁] at h
    exact h
  -- near their spheres they are moved
  obtain ⟨ψ, hψ, hψ1, E, hE⟩ := h₁.exists_isotopy_cubeEquations Q (v₀ := raise _ v) (f := f)
    (by rw [hv]; exact hf) (isClosed_arc X).isOpen_compl (fun i => by
      rw [← hA₁ 0]
      exact (Z₁.disjoint_arc 0 i).subset_compl_left) (r := 15 / 16) (by norm_num) (by norm_num)
        (by norm_num)
  have hψo := (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1
  have hL (w) : ((Z₁.image (ψ 1) hψo).link w).link.carrier = (Z₀.link w).link.carrier :=
    (ArcLink.carrier_image _ _).trans ((congrArg (ψ 1 '' ·) (hL₁ w)).trans
      ((image_congr fun x hx => hψ1 1 x (.inr (.inr ⟨w, hx⟩))).trans (image_id' _)))
  have hψβ (i) {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 15 / 16) :
      (Z₁.image (ψ 1) hψo).ball i q = θ 1 (Knot.stereoInv (X.chart i q)) :=
    (hψ1 1 _ (.inr (.inl ⟨i, q, mem_closedBall_zero_iff.2 hq, rfl⟩))).trans
      (congrArg (θ 1) (hZ₀.ball_apply i q hq))
  refine ⟨Z₁.image (ψ 1) hψo, ⟨fun i q hq => ?_, fun i => (hθ1 i).trans ?_, fun w => (hL w).trans
    (hZ₀.carrier_link w), fun w => ?_⟩, ⟨C, _, (hC.image hθo).image hψo⟩, ?_⟩
  · have hq' : ‖q‖ ≤ √(7 / 8) := Real.le_sqrt_of_sq_le hq
    exact (hψβ i (hq'.trans hr)).trans (hθβ 1 i q hq')
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ball_subset_ball (by norm_num) hq, hψβ i (mem_ball_zero_iff.1 hq).le⟩
  · exact (ArcLink.image_arc_image _ _ _).trans ((congrArg (ψ 1 '' ·) (hA₁ w)).trans
      ((image_congr fun x hx => hψ1 1 x (.inl (not_not.2 hx))).trans (image_id' _)))
  · rw [funext hL]
    exact ⟨E, fun w y hy => hE w y (by simp only [← image_comp]; exact hy)⟩

end FurtherProofs.SingularCube

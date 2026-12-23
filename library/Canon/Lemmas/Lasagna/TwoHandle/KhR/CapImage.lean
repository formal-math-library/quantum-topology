/-
Diagrams with empty output moved by diffeomorphisms of the unit ball.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Moving diagrams with empty output

A diffeomorphism of the closed unit ball which preserves orientation carries a diagram with empty
output link to another.  If it is a linear isometry on the sphere the value is transported by that
isometry, and this transport is the identity when the value of the empty diagram spans the module
of the empty link.

## Main results

* `Lasagna.Diagram.exists_image_emptyOutput`: the image diagram.
* `Lasagna.Theory.of_evaluate_image`: its value.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Bundle

noncomputable section

namespace Lasagna

universe v w

variable {ι : Type}

/-- A surface without points has no frames and no normal vectors. -/
theorem Surface.frames_normal_eq_empty {S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (h : S.carrier = ∅) : S.frames = ∅ ∧ S.normal = ∅ := by
  obtain ⟨X, _, _, _, _, _, o, i, ν, -, -, -, -, -, -, hc, -, hf, hn⟩ := S.exists_parametrization'
  have : IsEmpty X := range_eq_empty_iff.1 (hc.symm.trans h)
  exact ⟨hf.trans (eq_empty_of_forall_notMem fun p ⟨s, _⟩ => isEmptyElim s),
    hn.trans (range_eq_empty _)⟩

/-- **The image of a diagram with empty output** under a diffeomorphism of the closed ball. -/
theorem Diagram.exists_image_emptyOutput [Finite ι] {L : ι → SphereLink}
    (D : Diagram L emptySphereLink)
    (F : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4))
    (hb : F '' closedBall 0 1 = closedBall 0 1)
    (ho : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) F) :
    ∃ D' : Diagram L emptySphereLink,
      (∀ i, (D'.ball i).toFun = F ∘ (D.ball i).toFun) ∧
      D'.surface.carrier = F '' D.surface.carrier ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) F) (tangentMap (𝓡 4) (𝓡 4) F) '' D.surface.frames =
        D'.surface.frames ∧
      tangentMap (𝓡 4) (𝓡 4) F '' D.surface.normal = D'.surface.normal := by
  have hFi : Injective F := F.injective
  have hinj : InjOn F univ := hFi.injOn
  have hmd : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) F x := F.contMDiff.mdifferentiable (by simp)
  have hball : F '' Metric.ball 0 1 = Metric.ball 0 1 := by
    rw [← interior_closedBall (0 : EuclideanSpace ℝ (Fin 4)) one_ne_zero]
    exact (F.toHomeomorph.image_interior _).trans (congrArg interior hb)
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := D.surface.exists_image uniqueMDiffOn_univ (subset_univ _)
    F.contMDiff.contMDiffOn (hinj.mono (subset_univ _)) fun x _ => by
      rw [mfderivWithin_univ]
      exact (F.mfderivToContinuousLinearEquiv (by simp) x).injective
  rw [tangentMapWithin_univ] at hSf hSn
  choose b hbe using fun i => (D.ball i).exists_image (o' := Manifold.Orientation.euclidean 4)
    isOpen_univ (subset_univ _) F.contMDiff.contMDiffOn hinj (fun x _ _ => ho x)
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  have himg : ∀ i, (b i).image = F '' (D.ball i).image := fun i => by
    rw [Ball.image, Ball.image, hbe, image_comp]
  have hsph : ∀ i, (b i).sphereMap = F ∘ (D.ball i).sphereMap := fun i => by
    funext p
    show (b i).toFun p = _
    rw [hbe]
    rfl
  have htan : ∀ i (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      tangentMap (𝓡 3) (𝓡 4) (b i).sphereMap v =
        tangentMap (𝓡 4) (𝓡 4) F (tangentMap (𝓡 3) (𝓡 4) (D.ball i).sphereMap v) :=
    fun i v => by
    rw [hsph]
    exact tangentMap_comp_at v (hmd _) ((D.ball i).mdifferentiableAt_sphereMap v.proj)
  have hT : (emptySphereLink.carrier : Set _) = ∅ := by
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier]
  refine ⟨{
    ball := b
    surface := S
    disjoint' := fun i k h => by
      show Disjoint (b i).image (b k).image
      rw [himg, himg, disjoint_image_iff hFi]
      exact D.disjoint' h
    inter_image' := fun i => by
      rw [hSc, himg, ← image_inter hFi, D.inter_image' i, hsph, image_comp]
    crosses' := fun i => ⟨?_, fun v hv => ?_, ?_⟩
    image_subset' := fun i => by
      rw [himg, ← hball]
      exact image_mono (D.image_subset' i)
    carrier_subset' := by
      rw [hSc, ← hb]
      exact image_mono D.carrier_subset'
    crosses_standard' := ⟨?_, fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩
    boundary_eq' := ?_ }, hbe, hSc, hSf.symm, hSn.symm⟩
  · rw [hSc, hsph, range_comp, ← image_inter hFi, (D.crosses' i).1, image_comp]
  · obtain ⟨a, ha, hfr⟩ := (D.crosses' i).2.1 v hv
    refine ⟨a, ha, hSf ▸ ⟨_, hfr, Prod.ext ?_ (htan i v).symm⟩⟩
    rw [hbe]
    exact (tangentMap_comp_at (I := 𝓡 4)
      (⟨(v.proj : EuclideanSpace ℝ (Fin 4)), a⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (hmd _) ((D.ball i).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))).symm
  · rintro _ ⟨v, hv, rfl⟩
    rw [htan, hSn]
    exact ⟨_, (D.crosses' i).2.2 ⟨v, hv, rfl⟩, rfl⟩
  · rw [hT, image_empty]
    have h := D.crosses_standard'.1
    rw [hT, image_empty] at h
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨hx1, q, hq⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hSc.subset hx1
    have hyn : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun hyb => by
      have hm := hball.subset (mem_image_of_mem F hyb)
      rw [← hq, mem_ball_zero_iff, show ‖Ball.standard.sphereMap q‖ = 1 from
        mem_sphere_zero_iff_norm.1 q.2] at hm
      exact lt_irrefl _ hm
    have hys : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_sphere_zero_iff_norm.2
      ((mem_closedBall_zero_iff.1 (D.carrier_subset' hy)).antisymm
        (not_lt.1 fun h => hyn (mem_ball_zero_iff.2 h)))
    exact h.subset ⟨hy, ⟨y, hys⟩, rfl⟩
  · rw [hSb, D.boundary_eq', image_union, image_iUnion, hT, image_empty, image_empty,
      iUnion_congr fun i => by rw [← image_comp, ← hsph]]

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- A linear isometry with positive determinant fixes the value of the empty diagram. -/
theorem transport_evaluate_empty
    (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink)
    (hZ : Z.surface.carrier = ∅) (L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hL : 0 < LinearMap.det (L.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hgL : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, L p = g p)
    (hT : emptySphereLink.IsMappedTo g emptySphereLink) :
    A.transport g hg emptySphereLink emptySphereLink hT _
        (A.evaluate Z (fun e : Empty => e.elim) fun e => e.elim) =
      A.evaluate Z (fun e : Empty => e.elim) fun e => e.elim := by
  have hfn := Surface.frames_normal_eq_empty hZ
  have h := A.evaluate_natural' Z Z L.toContinuousLinearEquiv.toDiffeomorph (Equiv.refl Empty)
    (fun e => e.elim) g
    ⟨by simp [hZ], by simp [hfn.1], by simp [hfn.2], fun e => e.elim, fun e => e.elim,
      fun e => e.elim, fun e => e.elim⟩
    ((Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff _).2 hL)
    (by
      show L '' closedBall 0 1 = _
      rw [L.image_closedBall, map_zero])
    hgL hg hT (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    fun e => e.elim
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul] at h
  exact (DirectSum.of_injective _ h).symm

variable [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}

/-- **The value of an image diagram**, when the value of the empty diagram spans the module of
the empty link: it is the value of the diagram. -/
theorem of_evaluate_image
    (hspan : ∀ Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink,
      Z.surface.carrier = ∅ → ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), ∃ c : R,
        DirectSum.of (fun q => A.space emptySphereLink q) p y =
          c • DirectSum.of (fun q => A.space emptySphereLink q)
            (Z.surface.degree N fun e : Empty => e.elim)
            (A.evaluate Z (fun e : Empty => e.elim) fun e => e.elim))
    (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink)
    (hZ : Z.surface.carrier = ∅) (D D' : Diagram L emptySphereLink)
    {F : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)}
    (hball : F '' closedBall 0 1 = closedBall 0 1)
    (ho : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) F)
    (U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hU : 0 < LinearMap.det (U.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
    (hsphere : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, F p = U p)
    (hb : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D'.ball i).toFun p = F ((D.ball i).toFun p))
    (hc : F '' D.surface.carrier = D'.surface.carrier)
    (hfr : Prod.map (tangentMap (𝓡 4) (𝓡 4) F) (tangentMap (𝓡 4) (𝓡 4) F) '' D.surface.frames =
      D'.surface.frames)
    (hn : tangentMap (𝓡 4) (𝓡 4) F '' D.surface.normal = D'.surface.normal)
    (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun p => A.space emptySphereLink p) (D'.surface.degree N d) (A.evaluate D' d v) =
      DirectSum.of (fun p => A.space emptySphereLink p) (D.surface.degree N d)
        (A.evaluate D d v) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv U
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv U).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv U.symm).of_le le_top }
  have hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g :=
    (Manifold.preserves_sphereEquiv_iff 3 U).2 hU
  have hT : emptySphereLink.IsMappedTo g emptySphereLink := by
    simp [OrientedFramedLink.IsMappedTo, OrientedFramedLink.empty]
  have h := A.evaluate_natural' D D' F (Equiv.refl ι) (fun _ => Diffeomorph.refl _ _ ∞) g
    ⟨hc, hfr, hn, fun i => ?_, fun i p => (hb i p (sphere_subset_closedBall p.2)).symm,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => (L i).isMappedTo_refl⟩
    ho hball (fun p => hsphere p p.2) hg hT d d v v
    fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm
  · have key : ∀ p (y : A.space emptySphereLink p),
        A.transport g hg emptySphereLink emptySphereLink hT p y = y := by
      intro p y
      obtain ⟨c, hy⟩ := hspan Z hZ p y
      by_cases hp : p = Z.surface.degree N fun e : Empty => e.elim
      · subst hp
        rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, ← map_smul] at hy
        have hy' := DirectSum.of_injective
          (β := fun q => A.space emptySphereLink q) _ hy
        rw [hy', map_smul, A.transport_evaluate_empty Z hZ U hU g hg (fun p => rfl) hT]
      · have h0 := congrArg (fun x : ⨁ q, A.space emptySphereLink q => x p) hy
        simp only [DirectSum.of_eq_same, DirectSum.smul_apply,
          DirectSum.of_eq_of_ne _ _ _ hp, smul_zero] at h0
        rw [h0, map_zero]
    rw [h, key, koszulSign_refl, Units.val_one, one_smul]
  · rw [Ball.image, Ball.image, ← image_comp]
    exact (image_congr fun p hp => (hb i p hp).symm)

end Theory

end Lasagna

end

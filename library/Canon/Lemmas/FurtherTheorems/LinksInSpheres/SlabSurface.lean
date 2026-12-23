/-
The surfaces of link cobordisms of Euclidean space in the product of the segment and the 3-sphere.
-/
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.Isotopy
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.FramedShell
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CollarFrames
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.NearEnd

/-!
# Surfaces over the slab

Inverse stereographic projection carries the surface of a link cobordism of `ℝ³ × [0, 1]` to an
oriented surface in the product of the segment and the 3-sphere, which is a product near the ends.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_slabSurface`: this surface.
* `FurtherTheorems.LinksInSpheres.isProductNearEnd_of_level`: it is a product near the ends.
-/

open scoped Manifold ContDiff EuclideanSpace Topology
open Set Function Metric Manifold Module FoamCat Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The unit sphere of `ℝ⁴` with its standard orientation. -/
def standardSphere : ClosedOrientedManifold 3 where
  carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The point of the thickened sphere for a point of space at a height in the slab. -/
def slabPoint (q : E31) : (cylinder standardSphere).carrier :=
  (cylinderDiffeomorph standardSphere).symm (projIcc 0 1 zero_le_one q.2, Knot.stereoInv q.1)

/-- The height in the slab is the height in the thickened sphere. -/
theorem height_slabPoint {q : E31} (h : q.2 ∈ Icc (0 : ℝ) 1) :
    height (cylinderDiffeomorph standardSphere) (slabPoint q) = q.2 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one h)

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {S : Knot.LinkCobordism L L'}
  [ChartedSpace (EuclideanHalfSpace 2) S.surface]

/-- The surface of the cobordism in the thickened sphere. -/
def slabMap (S : Knot.LinkCobordism L L') (s : S.surface) : (cylinder standardSphere).carrier :=
  slabPoint s

/-- The surface in the thickened sphere is smooth. -/
theorem contMDiff_slabMap
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31)) :
    ContMDiff (𝓡∂ 2) (𝓡∂ (3 + 1)) ∞ (slabMap S) := by
  have h1 : ContMDiff (𝓡∂ 2) (𝓡∂ 1) ∞ fun s : S.surface =>
      projIcc (0 : ℝ) 1 zero_le_one (s : E31).2 :=
    contMDiffOn_projIcc.comp_contMDiff (contDiff_snd.contMDiff.comp hι) fun s => s.2.2
  have h2 : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ fun s : S.surface => Knot.stereoInv (s : E31).1 :=
    Knot.contMDiff_stereoInv.comp (contDiff_fst.contMDiff.comp hι)
  exact (cylinderDiffeomorph standardSphere).symm.contMDiff.comp (h1.prodMk h2)

/-- The height along the surface changes as the time in the slab. -/
theorem mvfderiv_height_slabMap
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31)) (s : S.surface)
    (w : TangentSpace (𝓡∂ 2) s) :
    mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) (slabMap S s)
        (mfderiv (𝓡∂ 2) (𝓡∂ (3 + 1)) (slabMap S) s w) =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) s w : E31).2 := by
  rw [← mvfderiv_comp_vec ((contMDiff_height _ _).mdifferentiableAt (by simp))
      ((contMDiff_slabMap hι s).mdifferentiableAt (by simp)),
    show height (cylinderDiffeomorph standardSphere) ∘ slabMap S = Prod.snd ∘ Subtype.val from
      funext fun s => height_slabPoint s.2.2]
  refine (mvfderiv_comp_vec (contDiff_snd.contMDiff.mdifferentiable (n := ∞) (by simp) _)
    ((hι s).mdifferentiableAt (by simp)) w).trans ?_
  exact (DFunLike.congr_fun mfderiv_eq_fderiv _).trans (by rw [fderiv_snd]; rfl)

/-- The projection of the surface to the sphere is the image of its projection to the space. -/
theorem tangentMap_foot_slabMap
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31)) (s : S.surface)
    (w : TangentSpace (𝓡∂ 2) s) :
    tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere))
        ⟨slabMap S s, mfderiv (𝓡∂ 2) (𝓡∂ (3 + 1)) (slabMap S) s w⟩ =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨(s : E31).1,
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) s w : E31).1⟩ := by
  have h1 := tangentMap_comp_at (⟨s, w⟩ : TangentBundle (𝓡∂ 2) S.surface)
    ((contMDiff_foot (cylinderDiffeomorph standardSphere) _).mdifferentiableAt (n := ∞) (by simp))
    ((contMDiff_slabMap hι s).mdifferentiableAt (by simp))
  have h2 := tangentMap_comp_at (⟨s, w⟩ : TangentBundle (𝓡∂ 2) S.surface)
    (Knot.contMDiff_stereoInv.mdifferentiableAt (n := ∞) (by simp))
    ((contDiff_fst.contMDiff.comp hι s).mdifferentiableAt (n := ∞) (by simp))
  refine h1.symm.trans (h2.trans (congrArg (fun v => tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
    (⟨(s : E31).1, v⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) ?_))
  refine (mvfderiv_comp_vec (contDiff_fst.contMDiff.mdifferentiable (n := ∞) (by simp) _)
    ((hι s).mdifferentiableAt (by simp)) w).trans ?_
  exact (DFunLike.congr_fun mfderiv_eq_fderiv _).trans (by rw [fderiv_fst]; rfl)

/-- The differential of inverse stereographic projection, base points included, is injective. -/
theorem injective_tangentMap_stereoInv :
    Injective (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  obtain rfl : x = y := Knot.stereoInv_injective (congrArg Bundle.TotalSpace.proj h)
  exact congrArg _ (Knot.mfderiv_stereoInv_injective x (Bundle.TotalSpace.mk_inj.1 h))

/-- A vector of space is known from its image in the sphere. -/
theorem eq_of_tangentMap_stereoInv {x v w : EuclideanSpace ℝ (Fin 3)}
    (h : tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨x, v⟩ =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨x, w⟩) : v = w :=
  Knot.mfderiv_stereoInv_injective x (Bundle.TotalSpace.mk_inj.1 h)

/-- **The surface in the thickened sphere.**  Its points are those of the cobordism; a pair of
vectors of a map of the plane into the cobordism gives a positive basis exactly if, reversed, it is
positive for the cobordism. -/
theorem exists_slabSurface (S : Knot.LinkCobordism L L') :
    ∃ T : OrientedSurface (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier,
      (∀ w, w ∈ T.carrier ↔ ∃ x, Knot.stereoInv x = foot (cylinderDiffeomorph standardSphere) w ∧
        (x, height (cylinderDiffeomorph standardSphere) w) ∈ S.carrier) ∧
      T.boundary = T.carrier ∩ (𝓡∂ (3 + 1)).boundary (cylinder standardSphere).carrier ∧
      (∀ p ∈ T.frames, ∀ q q' : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere)) p.1 =
          tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv q →
        tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere)) p.2 =
          tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv q' →
        0 < Knot.wedge (S.coframe (q.proj, height (cylinderDiffeomorph standardSphere) p.1.proj))
          (q'.2, mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) p.2.proj p.2.2)
          (q.2, mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere))
            p.1.proj p.1.2)) ∧
      ∀ (Φ : ℝ × ℝ → E31) (r : ℝ × ℝ) (v v' : ℝ × ℝ), DifferentiableAt ℝ Φ r →
        (∀ᶠ y in 𝓝 r, Φ y ∈ S.carrier) → (Φ r).2 ∈ Icc (0 : ℝ) 1 →
        0 < Knot.wedge (S.coframe (Φ r)) (fderiv ℝ Φ r v') (fderiv ℝ Φ r v) →
        ∀ (w : (cylinder standardSphere).carrier) (u u' : TangentSpace (𝓡∂ (3 + 1)) w),
          tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere)) ⟨w, u⟩ =
            tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨(Φ r).1, (fderiv ℝ Φ r v).1⟩ →
          tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere)) ⟨w, u'⟩ =
            tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨(Φ r).1, (fderiv ℝ Φ r v').1⟩ →
          height (cylinderDiffeomorph standardSphere) w = (Φ r).2 →
          mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) w u =
            (fderiv ℝ Φ r v).2 →
          mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) w u' =
            (fderiv ℝ Φ r v').2 →
          ((⟨w, u⟩, ⟨w, u'⟩) : TangentBundle (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier ×
            TangentBundle (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier) ∈ T.frames := by
  obtain ⟨cs, hman, hsd, hinj, hbd⟩ := S.exists_chartedSpace
  let _ := cs
  have := hman
  have hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31) := hsd.contMDiff
  obtain ⟨o, ho⟩ := Knot.exists_orientation_of_wedge_neg (S := S.carrier) (c := S.coframe)
    (F := S.surface) (fun _ hy => hy.1) hι hinj fun x => S.exists_chart' x.1 x.2.1
  have : CompactSpace S.surface := isCompact_iff_compactSpace.1 S.isCompact'
  have hdinj : ∀ s : S.surface, Injective (mfderiv (𝓡∂ 2) (𝓡∂ (3 + 1)) (slabMap S) s) :=
    fun s w w' h => hinj s (Prod.ext
      (eq_of_tangentMap_stereoInv ((tangentMap_foot_slabMap hι s w).symm.trans
        ((congrArg (fun u => tangentMap (𝓡∂ (3 + 1)) (𝓡 3)
          (foot (cylinderDiffeomorph standardSphere)) ⟨slabMap S s, u⟩) h).trans
            (tangentMap_foot_slabMap hι s w'))))
      ((mvfderiv_height_slabMap hι s w).symm.trans ((congrArg _ h).trans
        (mvfderiv_height_slabMap hι s w'))))
  have hsinj : Injective (slabMap S) := fun s s' h => Subtype.ext (Prod.ext
    (Knot.stereoInv_injective (congrArg (foot (cylinderDiffeomorph standardSphere)) h))
    ((height_slabPoint s.2.2).symm.trans ((congrArg _ h).trans (height_slabPoint s'.2.2))))
  let T : OrientedSurface (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier :=
    { carrier := range (slabMap S)
      boundary := slabMap S '' (𝓡∂ 2).boundary S.surface
      frames := {p | ∃ (s : S.surface) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s) ∧
        p = (⟨slabMap S s, mfderiv (𝓡∂ 2) (𝓡∂ (3 + 1)) (slabMap S) s (b 0)⟩,
          ⟨slabMap S s, mfderiv (𝓡∂ 2) (𝓡∂ (3 + 1)) (slabMap S) s (b 1)⟩)}
      exists_parametrization' := ⟨S.surface, _, inferInstance, inferInstance, cs, hman, o,
        slabMap S, contMDiff_slabMap hι, hsinj, hdinj, rfl, rfl, rfl⟩ }
  refine ⟨T, fun w => ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(s : E31).1, rfl, (height_slabPoint s.2.2).symm ▸ s.2.1⟩
    · rintro ⟨x, hx, hw⟩
      have h01 := (cylinderDiffeomorph standardSphere w).1.2
      refine ⟨⟨_, hw, h01⟩, (cylinderDiffeomorph standardSphere).injective (Prod.ext ?_ hx)⟩
      exact projIcc_of_mem zero_le_one h01
  · ext w
    rw [mem_inter_iff, mem_boundary_iff_height (cylinderDiffeomorph standardSphere)]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [hbd] at hs
      exact ⟨⟨s, rfl⟩, (height_slabPoint s.2.2).symm ▸ hs⟩
    · rintro ⟨⟨s, rfl⟩, hs⟩
      rw [show height (cylinderDiffeomorph standardSphere) (slabMap S s) = (s : E31).2 from
        height_slabPoint s.2.2] at hs
      exact ⟨s, by rw [hbd]; exact hs, rfl⟩
  · rintro _ ⟨s, b, hb, rfl⟩ q q' h h'
    obtain rfl := injective_tangentMap_stereoInv
      ((tangentMap_foot_slabMap hι s (b 0)).symm.trans h)
    obtain rfl := injective_tangentMap_stereoInv
      ((tangentMap_foot_slabMap hι s (b 1)).symm.trans h')
    have key : ∀ (P Q : E31) (τ a a' : ℝ), Knot.wedge (S.coframe s) P Q < 0 → τ = (s : E31).2 →
        a = Q.2 → a' = P.2 → 0 < Knot.wedge (S.coframe ((s : E31).1, τ)) (Q.1, a) (P.1, a') := by
      rintro P Q _ _ _ hw rfl rfl rfl
      simp only [Knot.wedge, Prod.mk.eta] at hw ⊢
      linarith
    exact key _ _ _ _ _ ((ho s b).1 hb) (height_slabPoint s.2.2)
      (mvfderiv_height_slabMap hι s (b 1)) (mvfderiv_height_slabMap hι s (b 0))
  · intro Φ r v v' hΦ hev h01 hpos w u u' hu hu' hh hd hd'
    let x : S.surface := ⟨Φ r, hev.self_of_nhds, h01⟩
    obtain ⟨dv, hdv⟩ : ∃ dv : EuclideanSpace ℝ (Fin 2) →L[ℝ] E31,
        dv = mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x := ⟨_, rfl⟩
    obtain ⟨u₀, hu₀⟩ : ∃ u, dv u = fderiv ℝ Φ r v :=
      hdv ▸ mem_range_mfderiv_val hι hinj hΦ hev (x := x) rfl v
    obtain ⟨u₁, hu₁⟩ : ∃ u, dv u = fderiv ℝ Φ r v' :=
      hdv ▸ mem_range_mfderiv_val hι hinj hΦ hev (x := x) rfl v'
    obtain rfl : slabMap S x = w := (cylinderDiffeomorph standardSphere).injective
      (Prod.ext (Subtype.ext ((height_slabPoint x.2.2).trans hh.symm))
        (congrArg Bundle.TotalSpace.proj hu).symm)
    have hli : LinearIndependent ℝ (![u₀, u₁] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
      rw [LinearIndependent.pair_iff]
      intro c d hcd
      have h := congrArg dv hcd
      rw [map_add, map_smul, map_smul, hu₀, hu₁, map_zero] at h
      have h₁ := congrArg (S.coframe (Φ r)).1 h
      have h₂ := congrArg (S.coframe (Φ r)).2 h
      simp only [map_add, map_smul, map_zero, smul_eq_mul] at h₁ h₂
      simp only [Knot.wedge] at hpos
      constructor <;> by_contra hne <;> refine hne ((mul_eq_zero.1 ?_).resolve_right hpos.ne')
      · linear_combination ((S.coframe (Φ r)).1 (fderiv ℝ Φ r v')) * h₂ -
          ((S.coframe (Φ r)).2 (fderiv ℝ Φ r v')) * h₁
      · linear_combination ((S.coframe (Φ r)).2 (fderiv ℝ Φ r v)) * h₁ -
          ((S.coframe (Φ r)).1 (fderiv ℝ Φ r v)) * h₂
    let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hb0 : b 0 = u₀ := by simp [b]
    have hb1 : b 1 = u₁ := by simp [b]
    have hw : Knot.wedge (S.coframe (x : E31)) (dv (b 0)) (dv (b 1)) < 0 := by
      rw [hb0, hb1, hu₀, hu₁]
      simp only [Knot.wedge] at hpos ⊢
      linarith
    have key : ∀ (z : TangentSpace (𝓡∂ (3 + 1)) (slabMap S x)) (y : EuclideanSpace ℝ (Fin 2))
        (P : E31), dv y = P →
        tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere))
          ⟨slabMap S x, z⟩ = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨(Φ r).1, P.1⟩ →
        mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) (slabMap S x) z =
          P.2 → z = mfderiv (𝓡∂ 2) (𝓡∂ (3 + 1)) (slabMap S) x y := by
      rintro z y _ rfl h1 h2
      subst hdv
      refine tangent_ext (cylinderDiffeomorph standardSphere) (Diffeomorph.refl _ _ _)
        (h2.trans (mvfderiv_height_slabMap hι x y).symm) ?_
      exact Bundle.TotalSpace.mk_inj.1 (h1.trans (tangentMap_foot_slabMap hι x y).symm)
    exact ⟨x, b, (ho x b).2 (hdv ▸ hw), Prod.ext
      (congrArg (Bundle.TotalSpace.mk (slabMap S x))
        (key u (b 0) _ ((congrArg dv hb0).trans hu₀) hu hd))
      (congrArg (Bundle.TotalSpace.mk (slabMap S x))
        (key u' (b 1) _ ((congrArg dv hb1).trans hu₁) hu' hd'))⟩

/-- The points of a vertical link. -/
theorem mem_carrier_of_isVerticalLink {k : ℕ} {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {K : SphereLink} (hK : IsVerticalLink K M) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ K.carrier ↔ ∃ y ∈ M.carrier, Knot.stereoInv y = x := by
  rw [OrientedFramedLink.carrier, hK.1]
  constructor
  · rintro ⟨_, ⟨i, t, a, -, rfl⟩, rfl⟩
    exact ⟨M i t, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S.surface] in
/-- Where the cobordism is the cylinder over a link, a vector that raises the height, followed by
one in the direction of the link, is a positive basis of the surface. -/
theorem mem_frames_of_level {k : ℕ} {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {K : SphereLink} (hK : IsVerticalLink K M)
    {T : OrientedSurface (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier}
    (hf : ∀ (Φ : ℝ × ℝ → E31) (r : ℝ × ℝ) (v v' : ℝ × ℝ), DifferentiableAt ℝ Φ r →
      (∀ᶠ y in 𝓝 r, Φ y ∈ S.carrier) → (Φ r).2 ∈ Icc (0 : ℝ) 1 →
      0 < Knot.wedge (S.coframe (Φ r)) (fderiv ℝ Φ r v') (fderiv ℝ Φ r v) →
      ∀ (w : (cylinder standardSphere).carrier) (u u' : TangentSpace (𝓡∂ (3 + 1)) w),
        tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere)) ⟨w, u⟩ =
          tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨(Φ r).1, (fderiv ℝ Φ r v).1⟩ →
        tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere)) ⟨w, u'⟩ =
          tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨(Φ r).1, (fderiv ℝ Φ r v').1⟩ →
        height (cylinderDiffeomorph standardSphere) w = (Φ r).2 →
        mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) w u =
          (fderiv ℝ Φ r v).2 →
        mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) w u' =
          (fderiv ℝ Φ r v').2 →
        ((⟨w, u⟩, ⟨w, u'⟩) : TangentBundle (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier ×
          TangentBundle (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier) ∈ T.frames)
    {w : (cylinder standardSphere).carrier} {u v : TangentSpace (𝓡∂ (3 + 1)) w}
    (hu : mfderiv (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere)) w u = 0)
    (hu' : 0 < mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) w u)
    (hv : mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) w v = 0)
    (hv' : (⟨foot (cylinderDiffeomorph standardSphere) w,
      mfderiv (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere)) w v⟩ :
        TangentBundle (𝓡 3) standardSphere.carrier) ∈ K.tangents)
    (hl : ∀ᶠ τ in 𝓝 (height (cylinderDiffeomorph standardSphere) w),
      (∀ x, (x, τ) ∈ S.carrier ↔ x ∈ M.carrier) ∧
        ∀ i s, S.coframe (M i s, τ) = Knot.collarCoframe (deriv (M i) s)) :
    ((⟨w, u⟩, ⟨w, v⟩) : TangentBundle (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier ×
      TangentBundle (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier) ∈ T.frames := by
  rw [hK.1] at hv'
  obtain ⟨i, t, a, ha, hv'⟩ := hv'
  set b := mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) w u
  set h := height (cylinderDiffeomorph standardSphere) w with hh
  have e0 : fderiv ℝ (fun r : ℝ × ℝ => (M i r.1, r.2)) (t, h) (0, b) = (0, b) := by
    rw [show ((0, b) : ℝ × ℝ) = b • (0, 1) by simp, map_smul, M.fderiv_cylinderMap_snd]
    simp
  have e1 : fderiv ℝ (fun r : ℝ × ℝ => (M i r.1, r.2)) (t, h) (a, 0) = (a • deriv (M i) t, 0) := by
    rw [show ((a, 0) : ℝ × ℝ) = a • (1, 0) by simp, map_smul, M.fderiv_cylinderMap_fst]
    simp
  refine hf (fun r => (M i r.1, r.2)) (t, h) (0, b) (a, 0)
    ((M.contDiff_cylinderMap i).differentiable (by simp) _)
    (((continuous_snd.tendsto (t, h)).eventually hl).mono fun r hr =>
      (hr.1 _).2 (mem_iUnion.2 ⟨i, r.1, rfl⟩)) (cylinderDiffeomorph standardSphere w).1.2 ?_ _ _ _
    ?_ ?_ hh.symm ?_ ?_
  · rw [e0, e1, hl.self_of_nhds.2]
    have := mul_pos (mul_pos ha (pow_pos (norm_pos_iff.2 (M.deriv_ne_zero i t)) 2)) hu'
    simp [Knot.wedge, Knot.collarCoframe]
    linarith
  · have key : ∀ (f : EuclideanSpace ℝ (Fin 3) → standardSphere.carrier)
        (y : EuclideanSpace ℝ (Fin 3)) (q : standardSphere.carrier) (z : TangentSpace (𝓡 3) q),
        q = f y → z = 0 → (⟨q, z⟩ : TangentBundle (𝓡 3) standardSphere.carrier) =
          tangentMap (𝓡 3) (𝓡 3) f ⟨y, (0 : EuclideanSpace ℝ (Fin 3))⟩ := by
      rintro f y _ _ rfl rfl
      exact congrArg (Bundle.TotalSpace.mk _) (map_zero _).symm
    rw [e0]
    exact key _ _ _ _ (congrArg Bundle.TotalSpace.proj hv') hu
  · rw [e1]
    exact hv'.trans (toSphere_velocity M i t a)
  · rw [e0]
  · rw [e1, hv]

omit [ChartedSpace (EuclideanHalfSpace 2) S.surface] in
/-- **The ends of the surface.**  In a collar in which the cobordism is the cylinder over a link the
surface is the product over the vertical copy of the link. -/
theorem isProductNearEnd_of_level {k : ℕ} {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {K : SphereLink} (hK : IsVerticalLink K M)
    {T : OrientedSurface (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier}
    (hT : ∀ w, w ∈ T.carrier ↔ ∃ x, Knot.stereoInv x = foot (cylinderDiffeomorph standardSphere) w ∧
      (x, height (cylinderDiffeomorph standardSphere) w) ∈ S.carrier)
    (hf : ∀ (Φ : ℝ × ℝ → E31) (r : ℝ × ℝ) (v v' : ℝ × ℝ), DifferentiableAt ℝ Φ r →
      (∀ᶠ y in 𝓝 r, Φ y ∈ S.carrier) → (Φ r).2 ∈ Icc (0 : ℝ) 1 →
      0 < Knot.wedge (S.coframe (Φ r)) (fderiv ℝ Φ r v') (fderiv ℝ Φ r v) →
      ∀ (w : (cylinder standardSphere).carrier) (u u' : TangentSpace (𝓡∂ (3 + 1)) w),
        tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere)) ⟨w, u⟩ =
          tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨(Φ r).1, (fderiv ℝ Φ r v).1⟩ →
        tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot (cylinderDiffeomorph standardSphere)) ⟨w, u'⟩ =
          tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨(Φ r).1, (fderiv ℝ Φ r v').1⟩ →
        height (cylinderDiffeomorph standardSphere) w = (Φ r).2 →
        mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) w u =
          (fderiv ℝ Φ r v).2 →
        mvfderiv (𝓡∂ (3 + 1)) (height (cylinderDiffeomorph standardSphere)) w u' =
          (fderiv ℝ Φ r v').2 →
        ((⟨w, u⟩, ⟨w, u'⟩) : TangentBundle (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier ×
          TangentBundle (𝓡∂ (3 + 1)) (cylinder standardSphere).carrier) ∈ T.frames)
    {c : EuclideanHalfSpace 1 × standardSphere.carrier → (cylinder standardSphere).carrier}
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c)
    (hfoot : ∀ p, foot (cylinderDiffeomorph standardSphere) (c p) = p.2) {κ κ' : ℝ → ℝ}
    (hκ : ∀ p, height (cylinderDiffeomorph standardSphere) (c p) = κ (halfLineCoord p.1)) {s : ℝ}
    (hκ' : ∀ t, 0 ≤ t → HasDerivAt κ (κ' t) t ∧ 0 < s * κ' t) {ε : ℝ} (hε : 0 < ε)
    (hlev : ∀ t, 0 ≤ t → t < ε → ∀ᶠ τ in 𝓝 (κ t), (∀ x, (x, τ) ∈ S.carrier ↔ x ∈ M.carrier) ∧
      ∀ i u, S.coframe (M i u, τ) = Knot.collarCoframe (deriv (M i) u)) :
    IsProductNearEnd K c s T := by
  refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun v hv => ?_⟩⟩
  · have h := (hlev _ (halfLineCoord_nonneg t) ht).self_of_nhds
    rw [hT, mem_carrier_of_isVerticalLink hK]
    constructor
    · rintro ⟨y, hy, hy'⟩
      exact ⟨y, (h.1 y).1 ((hκ (t, x)) ▸ hy'), hy.trans (hfoot _)⟩
    · rintro ⟨y, hy, hy'⟩
      exact ⟨y, hy'.trans (hfoot (t, x)).symm, (hκ (t, x)).symm ▸ (h.1 y).2 hy⟩
  · have h0 := halfLineCoord_nonneg t
    have hd := hκ' _ h0
    have h1 := mfderiv_collar (cylinderDiffeomorph standardSphere) hc hfoot hκ (t, v.proj) hd.1
      ((EuclideanSpace.single (0 : Fin 1) s, (0 : EuclideanSpace ℝ (Fin 3))))
    have h2 := mfderiv_collar (cylinderDiffeomorph standardSphere) hc hfoot hκ (t, v.proj) hd.1
      (((0 : EuclideanSpace ℝ (Fin 1)), v.2))
    have key : ∀ (x y : standardSphere.carrier) (u : TangentSpace (𝓡 3) x),
        (⟨x, u⟩ : TangentBundle (𝓡 3) standardSphere.carrier) =
          ⟨y, (0 : EuclideanSpace ℝ (Fin 3))⟩ → u = 0 := by
      intro x y u h
      cases h
      rfl
    refine mem_frames_of_level hK hf (key _ _ _ h1.2) (h1.1.symm ▸ ?_) (h2.1.trans ?_)
      (h2.2 ▸ hv) ((hκ (t, v.proj)).symm ▸ hlev _ h0 ht)
    · simpa using hd.2
    · simp

end FurtherTheorems.LinksInSpheres

end

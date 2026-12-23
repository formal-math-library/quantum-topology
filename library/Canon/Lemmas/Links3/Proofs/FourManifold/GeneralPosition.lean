import Canon.Lemmas.DiscEmbedding.Dual.GenericPosition
import Canon.Lemmas.DiscEmbedding.SubdomainDisc
import Canon.Lemmas.Links3.FourManifold.DisjointSurfaces
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Published3.FourManifold.GeneralPosition

/-!
# Surfaces in general position in a 4-manifold

The proofs about dual spheres use three forms of general position: of a family of maps of one
surface, of a set of points with a tangent plane at each of them, and of a family of discs with a
family of spheres.

The first two are conditions on the double points of a surface, which for a family is the disjoint
union of the members.  For the discs and the spheres of the proofs they say that the discs together,
and the spheres together, are generically immersed (`TopologicalFour.IsGenericImmersion`).  The
third says that smooth discs and spheres meet in simple points.

## Main results

* `Published3.Links.GeneralPosition.isGenericFamilyOn_closedBall_iff`,
  `Published3.Links.GeneralPosition.isGenericFamilyOn_univ_iff`: discs and spheres are generic
  exactly when their disjoint union is generically immersed.
* `Published3.Links.GeneralPosition.meetInSimplePoints_iff`: discs which meet spheres.
* `Published3.Links.GeneralPosition.isInGeneralPosition_openPoints_iff`: the points of discs and
  spheres, with their tangent planes.
* `Published3.Links.GeneralPosition.isGenericFamilyOn_iff`,
  `Published3.Links.GeneralPosition.isInGeneralPosition_iff`: families and points in general, in
  terms of `Manifold.HasTransverseDoublePointsOn`.
-/

open Set Function Metric FieldTheoryResults.RTDefect
open scoped Manifold ContDiff

namespace Published3.Links.GeneralPosition

open Published3.Links.FourManifold DiscEmbedding
open Manifold (ClosedBall)

attribute [local instance] sigmaChartedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

section Double

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]

/-- **Families of maps of one surface.**  A family of maps has only transverse double points on a
part `s` of the surface exactly when the map of the disjoint union has only transverse double points
on the part of the disjoint union that lies over `s`. -/
theorem isGenericFamilyOn_iff {ι : Type*} {f : ι → A → M} {s : Set A} :
    IsGenericFamilyOn I f s ↔ Manifold.HasTransverseDoublePointsOn I
      (fun x : Σ _ : ι, A => f x.1 x.2) {x | x.2 ∈ s} := by
  rw [hasTransverseDoublePointsOn_sigma_iff (f := fun i => f i)]
  have hcard : ∀ p, {x : Σ _ : ι, A | x ∈ {x : Σ _ : ι, A | x.2 ∈ s} ∧ f x.1 x.2 = p}.encard =
      {z : ι × A | z.2 ∈ s ∧ f z.1 z.2 = p}.encard := fun p => by
    rw [← (Equiv.sigmaEquivProd ι A).injective.encard_image, Equiv.image_eq_preimage_symm]
    rfl
  constructor
  · intro h
    refine ⟨fun p => (hcard p).trans_le (h.encard_le p), fun x hx y hy hxy => ?_⟩
    exact h.transverse x.1 x.2 hx y.1 y.2 hy fun h0 =>
      hxy ((Equiv.sigmaEquivProd ι A).injective h0)
  · intro h
    refine ⟨fun p => (hcard p).symm.trans_le (h.1 p), fun a x hx a' x' hx' hne => ?_⟩
    exact h.2 ⟨a, x⟩ hx ⟨a', x'⟩ hx' fun h0 => hne (congrArg (Equiv.sigmaEquivProd ι A) h0)

/-- **Points with tangent planes.**  The points `T` of a surface are in general position with
respect to the images of linear maps `D` exactly when the surface has only transverse double points
on `T`, if `D` gives the tangent planes. -/
theorem isInGeneralPosition_iff {f : A → M} {T : Set A}
    {D : A → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hD : ∀ x ∈ T, LinearMap.range (D x) = LinearMap.range
      (show E →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) from (mfderiv I (𝓡∂ 4) f x).toLinearMap)) :
    IsInGeneralPosition f D T ↔ Manifold.HasTransverseDoublePointsOn I f T := by
  have hsurj : ∀ x ∈ T, ∀ y ∈ T, (Surjective (LinearMap.coprod (D x) (D y)) ↔
      Surjective (Manifold.sumDeriv I I (𝓡∂ 4) f f x y)) := fun x hx y hy => by
    rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top, Manifold.sumDeriv,
      LinearMap.range_coprod, LinearMap.range_coprod, hD x hx, hD y hy]
  constructor
  · intro h
    refine ⟨fun p => ?_,
      fun x hx y hy hxy h0 => (hsurj x hx y hy).1 (h.transverse x hx y hy hxy h0)⟩
    by_contra hlt
    obtain ⟨t, ht, hcard⟩ := exists_subset_encard_eq (k := 3)
      (Order.add_one_le_of_lt (not_le.1 hlt) : (2 + 1 : ℕ∞) ≤ _)
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := encard_eq_three.1 hcard
    have hu := ht (mem_insert u _)
    have hv := ht (mem_insert_of_mem u (mem_insert v _))
    have hw := ht (mem_insert_of_mem u (mem_insert_of_mem v (mem_singleton w)))
    exact h.no_triple u hu.1 v hv.1 w hw.1 huv huw hvw (hu.2.trans hv.2.symm) (hu.2.trans hw.2.symm)
  · intro h
    refine ⟨fun u hu v hv w hw huv huw hvw h1 h2 => ?_,
      fun x hx y hy hxy h0 => (hsurj x hx y hy).2 (h.2 x hx y hy hxy h0)⟩
    have hsub : ({u, v, w} : Set A) ⊆ T ∩ f ⁻¹' {f u} := by
      rintro x (rfl | rfl | rfl)
      exacts [⟨hu, rfl⟩, ⟨hv, h1.symm⟩, ⟨hw, h2.symm⟩]
    have h3 := (encard_le_encard hsub).trans (h.1 _)
    rw [encard_eq_three.2 ⟨u, v, w, huv, huw, hvw, rfl⟩] at h3
    exact absurd h3 (by decide)

end Double

/-- The differential of a disc as a surface with boundary. -/
theorem mfderiv_comp_val {D : Plane → M} (hD : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ D (closedBall 0 1))
    (x : ClosedBall 2) : mfderiv (𝓡∂ 2) (𝓡∂ 4) (fun x : ClosedBall 2 => D x.val) x =
      (mfderivWithin (𝓡 2) (𝓡∂ 4) D (closedBall 0 1) x.val).comp
        (mfderiv (𝓡∂ 2) (𝓡 2) ClosedBall.val x) := by
  have h1 := ((hD x.val x.2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h2 := ((ClosedBall.contMDiff_val (n := 2) x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (hasMFDerivWithinAt_univ.1 (h1.comp x h2.hasMFDerivWithinAt fun y _ => y.2)).mfderiv

/-- At interior points two discs are transverse as surfaces with boundary exactly when they are
transverse as maps of the plane. -/
theorem surjective_sumDeriv_comp_val_iff {D D' : Plane → M}
    (hD : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ D (closedBall 0 1))
    (hD' : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ D' (closedBall 0 1)) {x y : ClosedBall 2}
    (hx : x.val ∈ ball (0 : Plane) 1) (hy : y.val ∈ ball (0 : Plane) 1) :
    Surjective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 2) (𝓡∂ 4) (fun x : ClosedBall 2 => D x.val)
      (fun x : ClosedBall 2 => D' x.val) x y) ↔
        Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) D D' x.val y.val) := by
  have h : ∀ {D : Plane → M} (_ : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ D (closedBall 0 1))
      {x : ClosedBall 2} (_ : x.val ∈ ball (0 : Plane) 1) (v : Plane),
      (show EuclideanSpace ℝ (Fin 4) from
        mfderiv (𝓡∂ 2) (𝓡∂ 4) (fun x : ClosedBall 2 => D x.val) x v) =
      mfderiv (𝓡 2) (𝓡∂ 4) D x.val (mfderiv (𝓡∂ 2) (𝓡 2) ClosedBall.val x v) :=
    fun {D} hD {x} hx v => by
      rw [mfderiv_comp_val hD x, mfderivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)]
      rfl
  constructor
  · intro hs w
    obtain ⟨v, hv⟩ := hs w
    exact ⟨(mfderiv (𝓡∂ 2) (𝓡 2) ClosedBall.val x v.1, mfderiv (𝓡∂ 2) (𝓡 2) ClosedBall.val y v.2),
      (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 4) => a + b) (h hD hx v.1)
        (h hD' hy v.2)).symm.trans hv⟩
  · intro hs w
    obtain ⟨v, hv⟩ := hs w
    obtain ⟨a, ha⟩ := (ClosedBall.bijective_mfderiv_val x).2 v.1
    obtain ⟨b, hb⟩ := (ClosedBall.bijective_mfderiv_val y).2 v.2
    refine ⟨(a, b), (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 4) => a + b) (h hD hx a)
      (h hD' hy b)).trans (Eq.trans ?_ hv)⟩
    exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 4) => a + b)
      (congrArg (mfderiv (𝓡 2) (𝓡∂ 4) D x.val) ha) (congrArg (mfderiv (𝓡 2) (𝓡∂ 4) D' y.val) hb)

variable [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] {ι κ : Type*} {f : ι → Plane → M}
  {F : ι → Plane × Plane → M} {g : κ → TwoSphere → M} {G : κ → TwoSphere × Plane → M}

/-- **Spheres.**  Finitely many spheres with immersed tubes have only transverse double points
exactly when together they are generically immersed. -/
theorem isGenericFamilyOn_univ_iff [Finite κ] (h : IsTubeFamily f F g G) :
    IsGenericFamilyOn (𝓡 2) g univ ↔
      TopologicalFour.IsGenericImmersion (𝓡 2) fun x : Σ _ : κ, TwoSphere => g x.1 x.2 := by
  have hT : ∀ j, IsTubeOn univ (g j) (G j) := fun j =>
    isTubeOn_of_isSphereTube (h.sphere j) (h.core j)
  have hs : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ fun x : Σ _ : κ, TwoSphere => g x.1 x.2 :=
    (contMDiff_sigma_iff (f := fun j => g j)).2 fun j => contMDiffOn_univ.1 (hT j).contMDiffOn_core
  have hb : ∀ x : Σ _ : κ, TwoSphere, ¬ (𝓡 2).IsBoundaryPoint x := fun x hx =>
    ((𝓡 2).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx BoundarylessManifold.isInteriorPoint
  rw [isGenericFamilyOn_iff, isGenericImmersion_iff]
  refine ⟨fun hd => ⟨hs.continuous.isProperMap, hs, fun x => ?_, fun x => ?_,
    fun x hx => absurd hx (hb x), fun x _ hx => absurd hx (hb x), by simpa using hd⟩,
    fun hd => by simpa using hd.2.2.2.2.2.2⟩
  · rw [mfderiv_sigma (f := fun j => g j)]
    have h1 := (hT x.1).injective_mfderivWithin_core (uniqueMDiffOn_univ) (mem_univ x.2)
    rwa [mfderivWithin_univ] at h1
  · refine iff_of_false (fun hx => ?_) (hb x)
    exact ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _).1 hx
      ((h.core x.1 x.2) ▸ (h.sphere x.1).mem_interior (x.2, 0))

/-- **Discs.**  Finitely many thickened discs with embedded and disjoint rims have only transverse
double points exactly when together they are generically immersed, as surfaces with boundary. -/
theorem isGenericFamilyOn_closedBall_iff [Finite ι] (h : IsTubeFamily f F g G) :
    IsGenericFamilyOn (𝓡 2) f (closedBall 0 1) ↔ TopologicalFour.IsGenericImmersion (𝓡∂ 2)
      fun x : Σ _ : ι, ClosedBall 2 => f x.1 x.2.val := by
  have hf : ∀ i, ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ (f i) (closedBall 0 1) := fun i =>
    (isTubeOn_of_isNormalThickening (h.disc i)).contMDiffOn_core
  have hrim : ∀ i, ∀ x ∈ sphere (0 : Plane) 1, ∀ j, ∀ y ∈ closedBall (0 : Plane) 1,
      f i x = f j y → i = j ∧ x = y := fun i x hx j y hy he => by
    have h1 := h.eq_of_notMem_openPoints (u := discPoint i x) (v := discPoint j y)
      (sphere_subset_closedBall hx) hy (fun hlt => (mem_ball.1 hlt).ne (mem_sphere.1 hx)) he
    simpa [discPoint] using h1
  have hball : ∀ i, ∀ x ∈ closedBall (0 : Plane) 1, ∀ j, ∀ y ∈ closedBall (0 : Plane) 1,
      (i, x) ≠ (j, y) → f i x = f j y → x ∈ ball (0 : Plane) 1 := fun i x hx j y hy hne he => by
    by_contra hlt
    have hx' : x ∈ sphere (0 : Plane) 1 :=
      mem_sphere.2 (le_antisymm (mem_closedBall.1 hx) (not_lt.1 hlt))
    obtain ⟨rfl, rfl⟩ := hrim i x hx' j y hy he
    exact hne rfl
  rw [isGenericImmersion_iff]
  constructor
  · intro hd
    have hdisc : ∀ i, Manifold.IsGenericDiscImmersion (f i) := fun i => by
      refine isGenericDiscImmersion_of_isNormalThickening (h.disc i)
        (fun x hx y hy he => (hrim i x hx i y (sphere_subset_closedBall hy) he).2)
        ⟨fun p => ?_, fun x hx y hy hne => hd.transverse i x (ball_subset_closedBall hx) i y
          (ball_subset_closedBall hy) fun h0 => hne (congrArg Prod.snd h0)⟩
      refine (encard_le_encard_of_injOn (f := fun x => (i, x)) (fun x hx => ?_)
        fun x _ y _ h0 => congrArg Prod.snd h0).trans (hd.encard_le p)
      exact ⟨ball_subset_closedBall hx.1, hx.2⟩
    have hb : ∀ x : Σ _ : ι, ClosedBall 2, (𝓡∂ 2).IsBoundaryPoint x ↔
        x.2.val ∈ sphere (0 : Plane) 1 := fun x => by
      rw [isBoundaryPoint_sigma_iff, ClosedBall.isBoundaryPoint_iff, mem_sphere_zero_iff_norm]
    have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ fun x : Σ _ : ι, ClosedBall 2 => f x.1 x.2.val :=
      (contMDiff_sigma_iff (f := fun i (x : ClosedBall 2) => f i x.val)).2 fun i =>
        (hf i).comp_contMDiff ClosedBall.contMDiff_val fun x => x.2
    refine ⟨hs.continuous.isProperMap, hs, fun x => ?_, fun x => ?_, fun x hx => ?_,
      fun x y hx he => ?_, ?_⟩
    · rw [mfderiv_sigma (f := fun i (x : ClosedBall 2) => f i x.val), mfderiv_comp_val (hf x.1) x.2]
      exact ((hdisc x.1).injective_mfderivWithin _ x.2.2).comp
        (ClosedBall.injective_mfderiv_val x.2)
    · exact ((hdisc x.1).mem_boundary_iff x.2.val x.2.2).trans (hb x).symm
    · obtain ⟨v, hv⟩ := (hdisc x.1).transverse_boundary x.2.val ((hb x).1 hx)
      obtain ⟨u, rfl⟩ := (ClosedBall.bijective_mfderiv_val x.2).2 v
      refine ⟨u, ?_⟩
      rw [mfderiv_sigma (f := fun i (x : ClosedBall 2) => f i x.val), mfderiv_comp_val (hf x.1) x.2]
      exact hv
    · obtain ⟨h1, h2⟩ := hrim _ _ ((hb x).1 hx) _ _ y.2.2 he
      exact Sigma.ext h1 (heq_of_eq (ClosedBall.ext h2))
    · refine (hasTransverseDoublePointsOn_sigma_iff (f := fun i (x : ClosedBall 2) => f i x.val)).2
        ⟨fun p => ?_, fun x _ y _ hne he => ?_⟩
      · refine (encard_le_encard_of_injOn
          (t := {z : ι × Plane | z.2 ∈ closedBall 0 1 ∧ f z.1 z.2 = p})
          (f := fun x : Σ _ : ι, ClosedBall 2 => (x.1, x.2.val))
          (fun x hx => ⟨x.2.2, hx.2⟩) fun x _ y _ h0 => ?_).trans (hd.encard_le p)
        exact Sigma.ext (congrArg Prod.fst h0) (heq_of_eq (ClosedBall.ext (congrArg Prod.snd h0)))
      · have hne' : (x.1, x.2.val) ≠ (y.1, y.2.val) := fun h0 => hne <|
          Sigma.ext (congrArg Prod.fst h0) (heq_of_eq (ClosedBall.ext (congrArg Prod.snd h0)))
        exact (surjective_sumDeriv_comp_val_iff (hf x.1) (hf y.1)
          (hball _ _ x.2.2 _ _ y.2.2 hne' he) (hball _ _ y.2.2 _ _ x.2.2 hne'.symm he.symm)).2
            (hd.transverse _ _ x.2.2 _ _ y.2.2 hne' he)
  · rintro ⟨-, -, -, -, -, -, hd⟩
    obtain ⟨h1, h2⟩ :=
      (hasTransverseDoublePointsOn_sigma_iff (f := fun i (x : ClosedBall 2) => f i x.val)).1 hd
    refine ⟨fun p => ?_, fun i x hx j y hy hne he => ?_⟩
    · refine (encard_le_encard fun z hz => ?_).trans
        ((encard_image_le (fun x : Σ _ : ι, ClosedBall 2 => (x.1, x.2.val)) _).trans (h1 p))
      exact ⟨⟨z.1, ⟨z.2, hz.1⟩⟩, ⟨trivial, hz.2⟩, rfl⟩
    · exact (surjective_sumDeriv_comp_val_iff (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (hf i) (hf j)
        (hball _ _ hx _ _ hy hne he) (hball _ _ hy _ _ hx hne.symm he.symm)).1
          (h2 ⟨i, ⟨x, hx⟩⟩ trivial ⟨j, ⟨y, hy⟩⟩ trivial (fun h0 => hne <|
            congrArg (fun z : Σ _ : ι, ClosedBall 2 => (z.1, z.2.val)) h0) he)

/-- **Points of discs and spheres.**  For thickened discs with embedded and disjoint rims and for
sphere tubes the points of the open discs and of the spheres are in general position exactly when
the discs and the spheres have only transverse double points and cross simply. -/
theorem isInGeneralPosition_openPoints_iff [Finite ι] [Finite κ] (h : IsTubeFamily f F g G) :
    IsInGeneralPosition (familyPoints f g) (familyPlanes f g) (openPoints ι κ) ↔
      IsGenericFamilyOn (𝓡 2) f (closedBall 0 1) ∧ IsGenericFamilyOn (𝓡 2) g univ ∧
        HasSimpleCrossings f g := by
  have hdinj : Injective fun z : ι × Plane => (discPoint z.1 z.2 : FamilyPoint ι κ) := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    simpa [discPoint] using h
  have hsinj : Injective fun z : κ × TwoSphere => (spherePoint z.1 z.2 : FamilyPoint ι κ) := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    simpa [spherePoint] using h
  have hne : ∀ (z : ι × Plane) (w : κ × TwoSphere),
      (discPoint z.1 z.2 : FamilyPoint ι κ) ≠ spherePoint w.1 w.2 := fun _ _ => Sum.inl_ne_inr
  have hopen : ∀ u ∈ closedPoints ι κ, ∀ v ∈ closedPoints ι κ, u ≠ v →
      familyPoints f g u = familyPoints f g v → u ∈ openPoints ι κ :=
    fun u hu v hv => h.mem_openPoints hu hv
  constructor
  · intro hgen
    have htr : ∀ u ∈ closedPoints ι κ, ∀ v ∈ closedPoints ι κ, u ≠ v →
        familyPoints f g u = familyPoints f g v →
        Surjective (LinearMap.coprod (familyPlanes f g u) (familyPlanes f g v)) :=
      fun u hu v hv huv he => hgen.transverse u (hopen u hu v hv huv he) v
        (hopen v hv u hu huv.symm he.symm) huv he
    have htriple : ∀ u ∈ closedPoints ι κ, ∀ v ∈ closedPoints ι κ, ∀ w ∈ closedPoints ι κ,
        u ≠ v → u ≠ w → v ≠ w → familyPoints f g u = familyPoints f g v →
        familyPoints f g u ≠ familyPoints f g w := fun u hu v hv w hw huv huw hvw h1 h2 =>
      hgen.no_triple u (hopen u hu v hv huv h1) v (hopen v hv u hu huv.symm h1.symm) w
        (hopen w hw u hu huw.symm h2.symm) huv huw hvw h1 h2
    refine ⟨⟨fun p => encard_le_two_of_forall ?_, fun a x hx b y hy hab =>
        htr (discPoint a x) hx (discPoint b y) hy (hdinj.ne hab)⟩,
      ⟨fun p => encard_le_two_of_forall ?_, fun a x _ b y _ hab =>
        htr (spherePoint a x) trivial (spherePoint b y) trivial (hsinj.ne hab)⟩,
      ⟨?_, fun c hc => hopen (discPoint c.1.1 c.1.2) hc.1 (spherePoint c.2.1 c.2.2) trivial
          (hne _ _) hc.2,
        fun c hc => htr (discPoint c.1.1 c.1.2) hc.1 (spherePoint c.2.1 c.2.2) trivial (hne _ _)
          hc.2, fun c hc a x hx he => ?_, fun c hc b y he => ?_⟩⟩
    · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ huv huw hvw
      exact htriple (discPoint u.1 u.2) hu (discPoint v.1 v.2) hv (discPoint w.1 w.2) hw
        (hdinj.ne huv) (hdinj.ne huw) (hdinj.ne hvw) (hu'.trans hv'.symm) (hu'.trans hw'.symm)
    · rintro u ⟨-, hu'⟩ v ⟨-, hv'⟩ w ⟨-, hw'⟩ huv huw hvw
      exact htriple (spherePoint u.1 u.2) trivial (spherePoint v.1 v.2) trivial
        (spherePoint w.1 w.2) trivial (hsinj.ne huv) (hsinj.ne huw) (hsinj.ne hvw)
        (hu'.trans hv'.symm) (hu'.trans hw'.symm)
    · refine ((h.finite_doublePairs htr).preimage (f := crossingPair) ?_).subset fun c hc =>
        ⟨hc.1, trivial, hne _ _, hc.2⟩
      rintro c - d - hcd
      exact Prod.ext (hdinj (congrArg Prod.fst hcd)) (hsinj (congrArg Prod.snd hcd))
    · by_contra hne'
      exact htriple (discPoint c.1.1 c.1.2) hc.1 (spherePoint c.2.1 c.2.2) trivial
        (discPoint a x) hx (hne _ _) (hdinj.ne (Ne.symm hne')) (hne (a, x) c.2).symm hc.2 he.symm
    · by_contra hne'
      exact htriple (spherePoint c.2.1 c.2.2) trivial (discPoint c.1.1 c.1.2) hc.1
        (spherePoint b y) trivial (hne _ _).symm (hsinj.ne (Ne.symm hne')) (hne c.1 (b, y))
        hc.2.symm he.symm
  · rintro ⟨hf, hg, hc⟩
    have hball : ∀ z : Σ _ : ι, Plane, (Sum.inl z : FamilyPoint ι κ) ∈ openPoints ι κ →
        z.2 ∈ closedBall (0 : Plane) 1 := fun z hz => ball_subset_closedBall hz
    have hd : ∀ {z w : Σ _ : ι, Plane}, (z.1, z.2) = (w.1, w.2) →
        (Sum.inl w : FamilyPoint ι κ) = Sum.inl z := fun h0 =>
      congrArg Sum.inl ((Equiv.sigmaEquivProd ι Plane).injective h0.symm)
    have hs : ∀ {z w : Σ _ : κ, TwoSphere}, (z.1, z.2) = (w.1, w.2) →
        (Sum.inr w : FamilyPoint ι κ) = Sum.inr z := fun h0 =>
      congrArg Sum.inr ((Equiv.sigmaEquivProd κ TwoSphere).injective h0.symm)
    -- over a common point of a disc and a sphere there is no third point
    have key : ∀ (u : Σ _ : ι, Plane) (v : Σ _ : κ, TwoSphere), Sum.inl u ∈ openPoints ι κ →
        f u.1 u.2 = g v.1 v.2 → ∀ w ∈ openPoints ι κ, familyPoints f g w = f u.1 u.2 →
          Sum.inl u = w ∨ Sum.inr v = w := fun u v hu huv w hw he => by
      have hcr : ((u.1, u.2), (v.1, v.2)) ∈ crossings f g := ⟨hball u hu, huv⟩
      rcases w with w | w
      · exact Or.inl (hd (hc.disc_unique _ hcr w.1 w.2 (hball w hw) he))
      · exact Or.inr (hs (hc.sphere_unique _ hcr w.1 w.2 (he.trans huv)))
    refine ⟨?_, ?_⟩
    · rintro (u | u) hu (v | v) hv (w | w) hw huv huw hvw h1 h2
      · exact (eq_or_eq_of_encard_le (hf.encard_le (f u.1 u.2)) (u := (u.1, u.2)) (v := (v.1, v.2))
          (w := (w.1, w.2)) ⟨hball u hu, rfl⟩ ⟨hball v hv, h1.symm⟩ ⟨hball w hw, h2.symm⟩
          fun h0 => huv (hd h0).symm).elim (fun h0 => huw (hd h0)) fun h0 => hvw (hd h0)
      · exact (key u w hu h2 _ hv h1.symm).elim huv hvw.symm
      · exact (key u v hu h1 _ hw h2.symm).elim huw hvw
      · exact (key u v hu h1 _ hw h2.symm).elim huw hvw
      · exact (key v u hv h1.symm _ hw (h2.symm.trans h1)).elim hvw huw
      · exact (key v u hv h1.symm _ hw (h2.symm.trans h1)).elim hvw huw
      · exact (key w u hw h2.symm _ hv (h1.symm.trans h2)).elim hvw.symm huv
      · exact (eq_or_eq_of_encard_le (hg.encard_le (g u.1 u.2)) (u := (u.1, u.2)) (v := (v.1, v.2))
          (w := (w.1, w.2)) ⟨trivial, rfl⟩ ⟨trivial, h1.symm⟩ ⟨trivial, h2.symm⟩
          fun h0 => huv (hs h0).symm).elim (fun h0 => huw (hs h0)) fun h0 => hvw (hs h0)
    · rintro (u | u) hu (v | v) hv huv he
      · exact hf.transverse u.1 u.2 (hball u hu) v.1 v.2 (hball v hv)
          (fun h0 => huv (hd h0).symm) he
      · exact hc.transverse ((u.1, u.2), (v.1, v.2)) ⟨hball u hu, he⟩
      · intro y
        obtain ⟨x, hx⟩ := hc.transverse ((v.1, v.2), (u.1, u.2)) ⟨hball v hv, he.symm⟩ y
        exact ⟨x.swap, (add_comm _ _).trans hx⟩
      · exact hg.transverse u.1 u.2 trivial v.1 v.2 trivial (fun h0 => huv (hs h0).symm) he

omit [T2Space M] in
/-- **Discs and spheres.**  A family of discs and a family of spheres meet in simple points exactly
when they are smooth and cross simply and transversely in the sense of the proofs. -/
theorem meetInSimplePoints_iff : FourManifold.MeetInSimplePoints f g ↔
    (∀ i, ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ (f i) (closedBall 0 1)) ∧
      (∀ j, ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (g j)) ∧ HasSimpleCrossings f g := by
  constructor
  · intro h
    have hmem : ∀ c ∈ crossings f g, f c.1.1 c.1.2 ∈ FourManifold.commonPoints f g := fun c hc =>
      ⟨mem_iUnion.2 ⟨c.1.1, c.1.2, hc.1, rfl⟩, mem_iUnion.2 ⟨c.2.1, c.2.2, hc.2.symm⟩⟩
    refine ⟨h.contMDiffOn_disc, h.contMDiff_sphere,
      Finite.of_finite_image (h.finite.subset (image_subset_iff.2 hmem)) (fun c hc c' hc' h0 => ?_),
      fun c hc => h.mem_ball _ _ hc.1 _ _ hc.2, fun c hc => h.transverse _ _ hc.1 _ _ hc.2,
      fun c hc a x hx h0 => ?_, fun c hc b y h0 => ?_⟩
    · have h0' : f c.1.1 c.1.2 = f c'.1.1 c'.1.2 := h0
      exact Prod.ext ((h.existsUnique_disc _ (hmem c hc)).unique ⟨hc.1, rfl⟩ ⟨hc'.1, h0'.symm⟩)
        ((h.existsUnique_sphere _ (hmem c hc)).unique hc.2.symm (hc'.2.symm.trans h0'.symm))
    · exact (h.existsUnique_disc _ (hmem c hc)).unique (y₁ := (a, x)) ⟨hx, h0⟩ ⟨hc.1, rfl⟩
    · exact (h.existsUnique_sphere _ (hmem c hc)).unique (y₁ := (b, y)) (h0.trans hc.2.symm)
        hc.2.symm
  · rintro ⟨hf, hg, h⟩
    have hmem : ∀ p ∈ FourManifold.commonPoints f g, ∃ c ∈ crossings f g, f c.1.1 c.1.2 = p :=
      fun p hp => by
        obtain ⟨h1, h2⟩ := hp
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 h1
        obtain ⟨j, y, hy⟩ := mem_iUnion.1 h2
        exact ⟨((i, x), (j, y)), ⟨hx, hy.symm⟩, rfl⟩
    refine ⟨hf, hg, (h.finite.image fun c : (ι × Plane) × κ × TwoSphere => f c.1.1 c.1.2).subset
      hmem, fun p hp => ?_, fun p hp => ?_,
      fun i x hx j y hxy => h.mem_ball ((i, x), (j, y)) ⟨hx, hxy⟩,
      fun i x hx j y hxy => h.transverse ((i, x), (j, y)) ⟨hx, hxy⟩⟩
    · obtain ⟨c, hc, rfl⟩ := hmem p hp
      exact ⟨c.1, ⟨hc.1, rfl⟩, fun x hx => h.disc_unique c hc x.1 x.2 hx.1 hx.2⟩
    · obtain ⟨c, hc, rfl⟩ := hmem p hp
      exact ⟨c.2, hc.2.symm, fun y hy => h.sphere_unique c hc y.1 y.2 (hy.trans hc.2)⟩

end Published3.Links.GeneralPosition

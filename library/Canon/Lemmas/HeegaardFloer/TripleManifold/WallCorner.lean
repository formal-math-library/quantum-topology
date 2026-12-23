/-
The orientation of the four-manifold of a Heegaard triple at a point of the wall.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Wall
import Canon.Lemmas.FurtherNotions.PantsBundle.Corner

/-!
# The orientation of the four-manifold of a Heegaard triple at the wall

Near a point of the wall over the interior of the triangle, the four-manifold of a Heegaard triple
has as coordinates the distance from the wall, the height and a point of the surface.  They carry
the class of the product orientation to that of the manifold.

## Main definitions

* `FloerAnalysis.TripleManifold.wallCoord`: the distance from the median and the height.
* `FloerAnalysis.TripleManifold.height h`: the height of a point of the manifold.
* `FloerAnalysis.TripleManifold.inner h`: the product of the open triangle and the surface.

## Main results

* `FloerAnalysis.TripleManifold.isLocalCycleAt_push_cornerProd`: the coordinates.
* `FloerAnalysis.TripleManifold.isLocalCycleAt_push_inner`: the inclusion of the product.
-/

open Set Topology Function AlgebraicTopology
open Manifold (halfLineCoord halfLineMk)
open PlanarDomain (planeOrientation)
open FurtherNotions.PantsBundle
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

/-! ### The triangle -/

/-- The affine coordinate of the plane in which the median of the triangle is vertical. -/
def wallCoord (t : ℂ) : ℂ := ⟨2 * (coord 0 t - coord 1 t) + 1 / 8, 4 * coord 2 t - 2⟩

/-- A point with positive barycentric coordinates lies in the interior of the triangle. -/
theorem mem_openTriangle {t : ℂ} (ht : ∀ i, 0 < coord i t) : t ∈ openTriangle :=
  mem_interior.2 ⟨{t | ∀ i, 0 < coord i t}, fun _ ht i => (ht i).le, by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (contDiff_coord i).continuous,
      ht⟩

/-- The point of the triangle with two decreasing coordinates. -/
def corner : C(EuclideanHalfSpace 1 × EuclideanHalfSpace 1, openTriangle) where
  toFun q := ⟨⟨fall 1 (halfLineCoord q.2) / 4 + 1 / 2,
    9 / 32 - fall 1 (halfLineCoord q.2) / 8 - fall (1 / 8) (halfLineCoord q.1) / 4⟩,
    mem_openTriangle fun i => by
      have h1 := abs_le.1 (abs_fall_le (s := 1 / 8) (by norm_num)
        (Manifold.halfLineCoord_nonneg q.1))
      have h2 := abs_le.1 (abs_fall_le (s := 1) (by norm_num) (Manifold.halfLineCoord_nonneg q.2))
      fin_cases i
      · show 0 < 1 - (_ / 4 + 1 / 2) - (9 / 32 - _ / 8 - _ / 4)
        linarith
      · show 0 < 9 / 32 - _ / 8 - _ / 4
        linarith
      · show 0 < _ / 4 + 1 / 2
        linarith⟩
  continuous_toFun := by
    have h : ∀ s : ℝ, Continuous fun t : EuclideanHalfSpace 1 => fall s (halfLineCoord t) :=
      fun s => continuous_const.sub (Manifold.continuous_halfLineCoord.min continuous_const)
    have h1 := (h (1 / 8)).comp (continuous_fst (X := EuclideanHalfSpace 1)
      (Y := EuclideanHalfSpace 1))
    have h2 := (h 1).comp (continuous_snd (X := EuclideanHalfSpace 1) (Y := EuclideanHalfSpace 1))
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (((h2.div_const 4).add_const (1 / 2)).prodMk
        ((continuous_const.sub (h2.div_const 8)).sub (h1.div_const 4)))).subtype_mk _

/-- The affine coordinate of the point. -/
theorem wallCoord_corner (q : EuclideanHalfSpace 1 × EuclideanHalfSpace 1) :
    wallCoord (corner q) = Complex.equivRealProdCLM.symm
      (fall (1 / 8) (halfLineCoord q.1), fall 1 (halfLineCoord q.2)) := by
  refine Complex.ext ?_ ?_
  · show 2 * ((1 - (_ / 4 + 1 / 2) - (9 / 32 - _ / 8 - _ / 4)) - (9 / 32 - _ / 8 - _ / 4)) + 1 / 8 =
      fall (1 / 8) (halfLineCoord q.1)
    ring
  · show 4 * (_ / 4 + 1 / 2) - 2 = fall 1 (halfLineCoord q.2)
    ring

/-- The affine coordinate preserves orientation. -/
theorem hasFDerivAt_wallCoord (t : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt wallCoord L t ∧ 0 < L.det := by
  let L : ℂ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((-(2 • Complex.reCLM + 4 • Complex.imCLM)).prod (4 • Complex.reCLM))
  have hL : ∀ t, wallCoord t = L t + ⟨17 / 8, -2⟩ := fun t => Complex.ext
    (show 2 * (1 - t.re - t.im - t.im) + 1 / 8 = -(2 • t.re + 4 • t.im) + 17 / 8 by
      simp only [nsmul_eq_mul]
      push_cast
      ring)
    (show 4 * t.re - 2 = 4 • t.re + -2 by
      simp only [nsmul_eq_mul]
      push_cast
      ring)
  refine ⟨L, (L.hasFDerivAt.add_const _).congr_of_eventuallyEq (.of_forall hL), ?_⟩
  show 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, L]

/-- The affine coordinate is continuous. -/
theorem continuous_wallCoord : Continuous wallCoord := continuous_iff_continuousAt.2 fun t => by
  obtain ⟨L, hL, -⟩ := hasFDerivAt_wallCoord t
  exact hL.continuousAt

/-- The affine coordinate determines the point. -/
theorem wallCoord_injective : Injective wallCoord := fun s t hst => by
  have h1 := congrArg Complex.re hst
  have h2 := congrArg Complex.im hst
  change 2 * (1 - s.re - s.im - s.im) + 1 / 8 = 2 * (1 - t.re - t.im - t.im) + 1 / 8 at h1
  change 4 * s.re - 2 = 4 * t.re - 2 at h2
  exact Complex.ext (by linarith) (by linarith)

/-! ### The wall and the height -/

section

variable {S : Type} [TopologicalSpace S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] {h : Space ι ≃ₜ X} {Y : Set (Manifold3.handlebody d)}
  {ρ : C(Manifold3.handlebody d, ℝ)}
  {G : C(I × Manifold3.handlebody d, Manifold3.handlebody d)} {W : C(X, ℝ)} {H : C(I × X, X)}

/-- The height of a point of the manifold over the middle of the triangle. -/
def height (h : Space ι ≃ₜ X) (x : X) : ℝ := (wallCoord (shadow h x)).im

/-- The height is continuous. -/
theorem continuous_height : Continuous (height h) :=
  Complex.continuous_im.comp (continuous_wallCoord.comp (continuous_shadow h))

/-- Over the last vertex the height is two. -/
theorem height_eq_two {x : X} (hx : shadow h x = vertex 2) : height h x = 2 := by
  show 4 * coord 2 (shadow h x) - 2 = 2
  rw [hx, coord_vertex, if_pos rfl]
  norm_num

/-- No vertex has height zero. -/
theorem height_ne_zero {x : X} (hx : shadow h x ∈ vertices) : height h x ≠ 0 := fun h0 => by
  change 4 * coord 2 (shadow h x) - 2 = 0 at h0
  obtain ⟨j, hj⟩ := mem_vertices_iff_exists.1 hx
  rw [hj, coord_vertex] at h0
  split_ifs at h0 <;> norm_num at h0

/-- The part near the wall on which the point of the surface is a coordinate. -/
def strip (h : Space ι ≃ₜ X) (W : C(X, ℝ)) : Set X :=
  {x | 0 < W x} ∩ {x | W x < 1 / 4} ∩ {x | -(3 / 2) < height h x}

/-- On the product the wall and the height are the affine coordinate. -/
theorem IsWall.wallCoord_shadow (hw : IsWall h ρ G W H) (q : triangle × S) :
    wallCoord (shadow h (base h q)) = ⟨W (base h q), height h (base h q)⟩ := by
  refine Complex.ext ?_ rfl
  rw [shadow_base]
  exact (hw.wall_base q).symm

/-- Near the wall the points of height zero lie in the product. -/
theorem IsWall.exists_base_eq (hw : IsWall h ρ G W H) (hρ : TopManifold.IsCollarSqueeze Y ρ G)
    {x : X} (h0 : 0 < W x) (h1 : W x < 1 / 4) (hx : height h x = 0) : ∃ q, base h q = x := by
  rcases (part_univ h).symm ▸ mem_univ x with hx' | hx'
  · exact hx'
  obtain ⟨i, -, q, rfl⟩ := mem_iUnion₂.1 hx'
  have h2 : 4 * coord 2 q.1 - 2 = 0 := by
    rw [← shadow_handle h i q]
    exact hx
  have h3 : coord 0 q.1 + coord 1 q.1 + coord 2 q.1 = 1 := coord_add_coord_add_coord 0 q.1
  have h4 := hρ.nonneg q.2
  have h5 := q.1.2.2
  fin_cases i
  · have h6 : 0 < W (handle h 0 q) := h0
    rw [hw.wall_handle_zero] at h6
    change coord 0 q.1 = 0 at h5
    linarith
  · have h6 : W (handle h 1 q) < 1 / 4 := h1
    rw [hw.wall_handle_one] at h6
    change coord 1 q.1 = 0 at h5
    linarith
  · change coord 2 q.1 = 0 at h5
    linarith

/-- The product of the open triangle and the surface in the manifold. -/
def inner (h : Space ι ≃ₜ X) : C(openTriangle × S, X) :=
  (base h).comp ⟨fun q => (⟨q.1, interior_subset q.1.2⟩, q.2), by fun_prop⟩

/-- The point of the triangle with two decreasing coordinates, and a point of the surface. -/
def cornerProd : C(EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × S), openTriangle × S) where
  toFun q := (corner (q.1, q.2.1), q.2.2)

/-- The wall and the height in the corner coordinates. -/
theorem IsWall.wall_corner (hw : IsWall h ρ G W H)
    (p : EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × S)) :
    W (inner h (cornerProd p)) = fall (1 / 8) (halfLineCoord p.1) ∧
      height h (inner h (cornerProd p)) = fall 1 (halfLineCoord p.2.1) := by
  let q : triangle × S := (⟨corner (p.1, p.2.1), interior_subset (corner (p.1, p.2.1)).2⟩, p.2.2)
  have h1 := (hw.wallCoord_shadow q).symm.trans ((congrArg wallCoord (shadow_base h q)).trans
    (wallCoord_corner (p.1, p.2.1)))
  exact ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩

end

/-! ### The orientation -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- The corner coordinates carry the class of the product orientation to that of the product of the
open triangle and the surface. -/
theorem isLocalCycleAt_push_cornerProd (y : S)
    {a : singularChain (EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × S)) (3 + 1)}
    (ha : Manifold.IsLocalCycleAt (BordismB.halfLine.prod (BordismB.halfLine.prod oS)) a
      (halfLineMk (1 / 8), (halfLineMk 1, y))) :
    Manifold.IsLocalCycleAt ((planeOrientation.restrictOpens openTriangle).prod oS)
      (singularChainPush (3 + 1) cornerProd a)
      (cornerProd (halfLineMk (1 / 8), (halfLineMk 1, y))) := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  let f : C(openTriangle × S, ℂ × S) := ⟨fun q => (wallCoord q.1, q.2),
    (continuous_wallCoord.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd⟩
  have hfc : ⇑(f.comp cornerProd) = cornerMap := funext fun q =>
    Prod.ext (wallCoord_corner (q.1, q.2.1)) rfl
  have hd : ∀ t : openTriangle, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (wallCoord ∘ Subtype.val) t ∧
      (planeOrientation.restrictOpens openTriangle).PreservesAt planeOrientation
        (wallCoord ∘ Subtype.val) t := fun t => by
    obtain ⟨L, hL, hdet⟩ := hasFDerivAt_wallCoord t
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : openTriangle → ℂ) t :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have h2 := hL.differentiableAt.mdifferentiableAt
    exact ⟨h2.comp t h1, Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by rwa [hL.fderiv]))
      (planeOrientation.restrictOpens_preserves openTriangle t) h2 h1⟩
  refine isLocalCycleAt_push_of_comp (o₃ := planeOrientation.prod oS) (d := 3) (by simp) (by simp)
    (by simp) cornerProd f (isInteriorPoint_halfLineMk (by norm_num)
      (isInteriorPoint_halfLineMk one_pos BoundarylessManifold.isInteriorPoint))
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    ((hd _).1.prodMap mdifferentiableAt_id) (Manifold.Orientation.PreservesAt.prodMap (hd _).2
      (Manifold.Orientation.preservesAt_id oS _) (hd _).1 mdifferentiableAt_id)
    (fun q hq => ?_) ?_ ?_ (fun q hq => ?_) ha
  · have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    exact Prod.ext (Subtype.ext (wallCoord_injective h1)) h2
  · rw [hfc]
    exact (preservesAt_cornerMap (oF := oS) y).1
  · rw [hfc]
    exact (preservesAt_cornerMap y).2
  · have h1 := congrArg (fun q : openTriangle × S => wallCoord q.1) hq
    have h2 := congrArg Prod.snd hq
    have h3 := Complex.equivRealProdCLM.symm.injective
      ((wallCoord_corner (q.1, q.2.1)).symm.trans (h1.trans (wallCoord_corner _)))
    have h4 : ∀ {s : ℝ} (hs : 0 < s) {t : EuclideanHalfSpace 1},
        fall s (halfLineCoord t) = fall s (halfLineCoord (halfLineMk s)) → t = halfLineMk s := by
      intro s hs t ht
      rw [Manifold.halfLineCoord_mk_of_nonneg hs.le, (fall_eq_zero_iff hs).2 rfl,
        fall_eq_zero_iff hs] at ht
      exact Manifold.halfLine_ext (ht.trans (Manifold.halfLineCoord_mk_of_nonneg hs.le).symm)
    exact Prod.ext (h4 (by norm_num) (congrArg Prod.fst h3)) (Prod.ext
      (h4 one_pos (congrArg Prod.snd h3)) h2)

variable {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d} {X : Type} [TopologicalSpace X]
  [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X] {h : Space ι ≃ₜ X}
  {o : Manifold.Orientation (𝓡∂ 4) X}

/-- The product of the open triangle and the surface carries the classes of its orientation to those
of the orientation of the manifold. -/
theorem isLocalCycleAt_push_inner [CompactSpace S] (hι : ∀ i, Injective (ι i))
    (hb : ∀ x ∈ (𝓡∂ 4).boundary X, shadow h x ∈ vertices)
    (ho : ((planeOrientation.restrictOpens openTriangle).prod oS).Preserves o (inner h))
    {q : openTriangle × S} (hq : (q.1 : ℂ) ∉ vertices)
    {a : singularChain (openTriangle × S) (3 + 1)}
    (ha : Manifold.IsLocalCycleAt ((planeOrientation.restrictOpens openTriangle).prod oS) a q) :
    Manifold.IsLocalCycleAt o (singularChainPush (3 + 1) (inner h) a) (inner h q) := by
  have : Nonempty S := ⟨q.2⟩
  obtain ⟨R, -, hR⟩ := exists_fibreCoord h hι
  refine ha.push (by simp) (inner h) BoundarylessManifold.isInteriorPoint ?_ ?_ (ho q)
    fun q' hq' => ?_
  · refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h1 => hq ?_
    have h2 := hb _ h1
    rwa [inner, ContinuousMap.comp_apply, shadow_base] at h2
  · obtain ⟨A, hA, -⟩ := ho q
    exact mdifferentiableAt_of_mfderiv_injective ((funext hA : ⇑A = _) ▸ A.injective)
  · refine Prod.ext (Subtype.ext ?_) ?_
    · exact (shadow_base h _).symm.trans ((congrArg (shadow h) hq').trans (shadow_base h _))
    · exact (hR _).symm.trans ((congrArg R hq').trans (hR _))

end FloerAnalysis.TripleManifold

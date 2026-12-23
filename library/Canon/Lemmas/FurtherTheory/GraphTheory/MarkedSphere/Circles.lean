/-
The circles over the marked points of a sphere in its product with the circle.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.CGP.Keychain.Halves
import Canon.Lemmas.CGP.SphereFrame

/-!
# The circles over the marked points of a sphere

Over every marked point of a sphere the product `S² × S¹` has a circle, a ribbon directed along
increasing angle exactly when the point is positive and framed by the vector of the point.  The two
halves of `S² × S¹` carry the vertical ribbons of the cylinder to the arcs of these circles.

## Main definitions and results

* `FurtherTheory.GraphTheory.MarkedSphere.markedSphere`: a sphere with marked points.
* `FurtherTheory.GraphTheory.MarkedSphere.circlesFigure`: the figure of the circles over the slices
  of a set of parameters.
* `FurtherTheory.GraphTheory.MarkedSphere.map_halfMap_verticalFigure`: the image of the vertical
  ribbons of a half.
* `FurtherTheory.GraphTheory.MarkedSphere.circlesFigure_off_seam`: off the seam the circles are the
  arcs of the halves.
-/

open scoped Manifold ContDiff Topology
open BordismB CGP CGP.Keychain DGGPR Manifold Set Filter

noncomputable section

universe v u

namespace FurtherTheory.GraphTheory.MarkedSphere

/-- The sphere with its only Lagrangian subspace and the marked points `P`. -/
def markedSphere {C : Type u} (P : Set (DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2)))
    (hP : P.Finite) (hpt : InjOn DGGPR.MarkedPoint.pt P) : DGGPR.DecoratedSurface C where
  toExtendedSurface := extendedSphere
  marks := P
  finite_marks := hP
  injOn_pt := hpt

/-- **The gluing of the two halves**, with the ends as the bent cylinders have them. -/
theorem isGluing_halfMap {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    BordismB.IsGluing (cylinder (ClosedOrientedManifold.sphere 2)).bendIn
      ((cylinder (ClosedOrientedManifold.sphere 2)).bendOut.relabelIn
        (ClosedOrientedManifold.sumComm (ClosedOrientedManifold.sphere 2)
          (ClosedOrientedManifold.sphere 2).reverse)
        (ClosedOrientedManifold.preserves_sumComm _ _))
      closedBordism (halfMap β 0) (halfMap β 1) := by
  have h := isGluing_bentCylinder_loop (X := closedBordism) (M := ClosedOrientedManifold.sphere 2)
    isLocalDiffeomorph_slice preserves_slice slice_eq_slice_iff surjective_slice hβ
  unfold halfMap
  simp only [zero_add]
  exact h

/-- The slices over a point depend smoothly on the parameter. -/
theorem mdifferentiableAt_slice_left (x : (ClosedOrientedManifold.sphere 2).carrier) (s : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, x)) s :=
  ((isLocalDiffeomorph_slice _).mdifferentiableAt (by simp)).comp s
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)

variable {C : Type u}

/-- The decorated point at the parameter `s` of the circle over the marked point `p`, with the
positive factors `a`, `b` and the shear `c`. -/
def circlePoint (p : DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2)) (s a b c : ℝ) :
    Σ y : Space, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C :=
  ⟨slice (s, p.pt),
    (a * if p.positive then 1 else -1) •
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) s 1,
    b • mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun x : (ClosedOrientedManifold.sphere 2).carrier => slice (s, x)) p.pt p.vec +
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) s 1,
    p.colour⟩

/-- The decorated points of the circles over the marked points `P` whose parameters are in `I`. -/
def circlesFigure (P : Set (DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2))) (I : Set ℝ) :
    Set (Σ y : Space, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) :=
  {z | ∃ p ∈ P, ∃ s ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = circlePoint p s a b c}

/-- The points of the circles over the marked points `P`. -/
def circlesSupport (P : Set (DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2))) : Set Space :=
  {y | (ofProd.symm y).1 ∈ DGGPR.MarkedPoint.pt '' P}

/-- The point of a slice over `x` lies over `x`. -/
theorem fst_ofProd_symm_slice (s : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (ofProd.symm (slice (s, x))).1 = x :=
  congrArg Prod.fst (ofProd.symm_apply_apply (x, Circle.exp (Real.pi * s)))

variable (P : Set (DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2)))

/-- The positions of the decorated points of all circles are the points of the circles. -/
theorem fst_image_circlesFigure : Sigma.fst '' circlesFigure P univ = circlesSupport P := by
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, s, -, a, -, b, -, c, rfl⟩, rfl⟩
    exact ⟨p, hp, (fst_ofProd_symm_slice s p.pt).symm⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨⟨s, x⟩, rfl⟩ := surjective_slice y
    rw [fst_ofProd_symm_slice] at h
    subst h
    exact ⟨_, ⟨p, hp, s, mem_univ s, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The decorated points of a circle at parameters which differ by an even integer are the same. -/
theorem circlePoint_add_two_mul (p : DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2)) (k : ℤ)
    (s a b c : ℝ) : circlePoint p (s + 2 * k) a b c = circlePoint p s a b c := by
  have hsl : ∀ (u : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier),
      slice (u + 2 * k, x) = slice (u, x) := fun u x =>
    (slice_eq_slice_iff _ _ _ _).2 ⟨rfl, k, by ring⟩
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (s + 2 * k) 1 =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) s 1 :
        EuclideanSpace ℝ (Fin (2 + 1))) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + 2 * (k : ℝ)) s
        (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id s).add_const (2 * (k : ℝ))).hasMFDerivAt
    have h2 := ((mdifferentiableAt_slice_left p.pt _).hasMFDerivAt.comp s h1).mfderiv
    rw [show (fun u : ℝ => slice (u, p.pt)) ∘ (fun u : ℝ => u + 2 * (k : ℝ)) =
      fun u : ℝ => slice (u, p.pt) from funext fun u => hsl u p.pt] at h2
    rw [h2]
    rfl
  simp only [circlePoint]
  rw [show (fun x : (ClosedOrientedManifold.sphere 2).carrier => slice (s + 2 * k, x)) =
    fun x => slice (s, x) from funext fun x => hsl s x, Sigma.mk.injEq]
  refine ⟨hsl s p.pt, heq_of_eq ?_⟩
  rw [hv]
  rfl

variable {P} in
/-- The circles over a set of parameters are among those over the set shifted by even integers. -/
theorem circlesFigure_subset_of_shift {I J : Set ℝ} (h : ∀ s ∈ I, ∃ j : ℤ, s + 2 * j ∈ J) :
    circlesFigure P I ⊆ circlesFigure P J := by
  rintro _ ⟨p, hp, s, hs, a, ha, b, hb, c, rfl⟩
  obtain ⟨j, hj⟩ := h s hs
  exact ⟨p, hp, _, hj, a, ha, b, hb, c, (circlePoint_add_two_mul p j s a b c).symm⟩

/-- The image of a decorated point of a vertical ribbon under a half. -/
theorem image_verticalPoint {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (e : ℝ)
    (p : DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (a b c : ℝ) :
    (⟨halfMap β e (cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (halfMap β e)
        (cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt)
        ((a * if p.positive then 1 else -1) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u p.pt) t 1),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (halfMap β e)
        (cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt)
        (b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint (ClosedOrientedManifold.sphere 2) t) p.pt
            p.vec +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
            (fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u p.pt) t 1),
      p.colour⟩ : Σ y : Space, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) =
      circlePoint p (e + β t) (a * deriv β t) b (c * deriv β t) := by
  have hy : ∀ x : (ClosedOrientedManifold.sphere 2).carrier, ∀ u ∈ Icc (0 : ℝ) 1,
      halfMap β e (cylinderPoint (ClosedOrientedManifold.sphere 2) u x) = slice (e + β u, x) :=
    fun x u hu => by rw [halfMap, cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ hu]
  have hJ : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (halfMap β e)
      (cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt) := by
    have hq : ((cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)
        (cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt)).1 : ℝ) = t := by
      rw [cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
    exact (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      ((cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)).isLocalDiffeomorph _)
      (isLocalDiffeomorphAt_heightMap (M := ClosedOrientedManifold.sphere 2)
        (contDiff_const.add hβ.contDiff) (φ := fun u => e + β u)
        (fun u => by rw [deriv_const_add]; exact hβ.deriv_pos u)
        (by rw [hq]; exact ht.1) (by rw [hq]; exact ht.2)))
      (isLocalDiffeomorph_slice _)).mdifferentiableAt (by simp)
  have hcu : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u p.pt) t :=
    ((contMDiffOn_cylinderPoint (ClosedOrientedManifold.sphere 2)).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t, p.pt) ∈ Ioo (0 : ℝ) 1 ×ˢ univ from ⟨ht, mem_univ _⟩)) |>.comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hcx : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1))
      (cylinderPoint (ClosedOrientedManifold.sphere 2) t) p.pt :=
    (contMDiff_cylinderPoint_right (ClosedOrientedManifold.sphere 2) ht).mdifferentiableAt (by simp)
  have e1 : mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (halfMap β e)
        (cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u p.pt) t 1) =
      (deriv β t • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (e + β t) 1 :
        EuclideanSpace ℝ (Fin (2 + 1))) := by
    have h1 := mfderiv_comp t (g := halfMap β e)
      (f := fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u p.pt) hJ hcu
    have hev : (halfMap β e ∘ fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u p.pt) =ᶠ[𝓝
        t] ((fun u : ℝ => slice (u, p.pt)) ∘ fun u => e + β u) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      exact hy _ u hu
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => e + β u) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv β t)) :=
      (((hβ.contDiff.differentiable (by simp) t).hasDerivAt.const_add e).hasFDerivAt).hasMFDerivAt
    rw [hev.mfderiv_eq,
      ((mdifferentiableAt_slice_left p.pt _).hasMFDerivAt.comp t h2).mfderiv] at h1
    refine Eq.trans (DFunLike.congr_fun h1.symm (1 : ℝ)) ?_
    show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (e + β t)
      ((1 : ℝ) • deriv β t) = _
    rw [show (1 : ℝ) • deriv β t = deriv β t • (1 : ℝ) by simp]
    exact map_smul _ _ _
  have e2 : ∀ v, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (halfMap β e)
        (cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt)
        (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint (ClosedOrientedManifold.sphere 2) t) p.pt v) =
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun x : (ClosedOrientedManifold.sphere 2).carrier => slice (e + β t, x)) p.pt v :
        EuclideanSpace ℝ (Fin (2 + 1))) := fun v => by
    have h1 := mfderiv_comp p.pt (g := halfMap β e)
      (f := cylinderPoint (ClosedOrientedManifold.sphere 2) t) hJ hcx
    rw [show halfMap β e ∘ cylinderPoint (ClosedOrientedManifold.sphere 2) t =
      fun x => slice (e + β t, x) from funext fun x => hy x t (Ioo_subset_Icc_self ht)] at h1
    exact (DFunLike.congr_fun h1 v).symm
  rw [circlePoint, Sigma.mk.injEq]
  refine ⟨hy _ t (Ioo_subset_Icc_self ht), heq_of_eq ?_⟩
  rw [map_smul, map_add, map_smul, map_smul]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) =>
      (a * if p.positive then (1 : ℝ) else -1) • v) e1).trans
        ((smul_smul _ _ _).trans (congrArg (· • _) (by ring)))
  · exact congrArg₂ (fun u v : EuclideanSpace ℝ (Fin (2 + 1)) => u + v)
      (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => b • v) (e2 p.vec))
      ((congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => c • v) e1).trans (smul_smul _ _ _))

variable [CategoryTheory.Category.{v} C] in
/-- **The arcs of a half.**  A half carries the vertical ribbons over the marked points to the arcs
of the circles strictly between its two slices. -/
theorem map_halfMap_verticalFigure (hP : P.Finite) (hpt : InjOn DGGPR.MarkedPoint.pt P) {β : ℝ → ℝ}
    (hβ : IsCylinderReparam β) (e : ℝ) :
    ((verticalFigure (markedSphere P hP hpt)
      (cylinderPoint (ClosedOrientedManifold.sphere 2))).map (halfMap β e)).1 =
        circlesFigure P (Ioo e (e + 1)) := by
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨p, hp, e + β t, ⟨by linarith [hβ.pos ht.1], by linarith [hβ.lt_one ht.2]⟩,
      a * deriv β t, mul_pos ha (hβ.deriv_pos t), b, hb, c * deriv β t,
      image_verticalPoint hβ e p ht a b c⟩
  · rintro ⟨p, hp, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨t, ht, hβt⟩ := hβ.exists_eq (s := s - e) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
      · rw [← h, hβ.apply_zero] at hβt
        linarith [hs.1]
      · rw [h, hβ.apply_one] at hβt
        linarith [hs.2]
    have hd := hβ.deriv_pos t
    refine ⟨_, ⟨p, hp, t, ht', a / deriv β t, div_pos ha hd, b, hb, c / deriv β t, rfl⟩, ?_⟩
    refine (image_verticalPoint hβ e p ht' _ b _).trans ?_
    rw [div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne', hβt, add_sub_cancel]

/-- A half carries the lower end of the cylinder to the slice of its lower parameter. -/
theorem halfMap_inEnd {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (e : ℝ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    halfMap β e ((cylinder (ClosedOrientedManifold.sphere 2)).inEnd x) = slice (e, x) := by
  rw [halfMap, cylinder_inEnd_eq, cylinderDiffeomorph_cylinderPoint,
    projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩, hβ.apply_zero, add_zero]

/-- A half carries the upper end of the cylinder to the slice of its upper parameter. -/
theorem halfMap_outEnd {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (e : ℝ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    halfMap β e ((cylinder (ClosedOrientedManifold.sphere 2)).outEnd x) = slice (e + 1, x) := by
  rw [halfMap, cylinder_outEnd_eq, cylinderDiffeomorph_cylinderPoint,
    projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩, hβ.apply_one]

/-- A slice is on the seam of the two halves exactly when its parameter is an integer. -/
theorem slice_mem_seam_iff {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (s : ℝ)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    slice (s, x) ∈ range (halfMap β 0 ∘
      (cylinder (ClosedOrientedManifold.sphere 2)).bendIn.outEnd) ↔ ∃ k : ℤ, s = k := by
  constructor
  · rintro ⟨y, hy⟩
    have key : ∀ u : ℝ, u = 0 ∨ u = 1 → ∀ x', slice (u, x') = slice (s, x) → ∃ k : ℤ, s = k := by
      intro u hu x' h
      obtain ⟨-, j, hj⟩ := (slice_eq_slice_iff _ _ _ _).1 h
      rcases hu with rfl | rfl
      · exact ⟨-2 * j, by push_cast; linarith⟩
      · exact ⟨1 - 2 * j, by push_cast; linarith⟩
    rcases y with y | y
    · exact key 1 (Or.inr rfl) y (((halfMap_outEnd hβ 0 y).trans (by rw [zero_add])).symm.trans hy)
    · exact key 0 (Or.inl rfl) y ((halfMap_inEnd hβ 0 y).symm.trans hy)
  · rintro ⟨k, rfl⟩
    rcases k.even_or_odd with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨Sum.inr x, (halfMap_inEnd hβ 0 x).trans
        ((slice_eq_slice_iff _ _ _ _).2 ⟨rfl, -j, by push_cast; ring⟩)⟩
    · exact ⟨Sum.inl x, (halfMap_outEnd hβ 0 x).trans
        ((slice_eq_slice_iff _ _ _ _).2 ⟨rfl, -j, by push_cast; ring⟩)⟩

/-- **The circles off the seam.**  Off the seam the circles are the arcs of the two halves. -/
theorem circlesFigure_off_seam {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    {z ∈ circlesFigure P univ | z.1 ∉ range (halfMap β 0 ∘
      (cylinder (ClosedOrientedManifold.sphere 2)).bendIn.outEnd)} =
      circlesFigure P (Ioo 0 (0 + 1)) ∪ circlesFigure P (Ioo 1 (1 + 1)) := by
  ext z
  constructor
  · rintro ⟨⟨p, hp, s, -, a, ha, b, hb, c, rfl⟩, hz⟩
    have hne : ∀ i : ℤ, s ≠ i := fun i hi => hz ((slice_mem_seam_iff hβ s p.pt).2 ⟨i, hi⟩)
    set i : ℤ := ⌊s / 2⌋
    have h1 : (i : ℝ) ≤ s / 2 := Int.floor_le _
    have h2 : s / 2 < i + 1 := Int.lt_floor_add_one _
    have h0 : s + 2 * ((-i : ℤ) : ℝ) ≠ 0 := fun h => hne (2 * i) (by push_cast at h ⊢; linarith)
    have h3 : s + 2 * ((-i : ℤ) : ℝ) ≠ 1 := fun h => hne (1 + 2 * i) (by push_cast at h ⊢; linarith)
    push_cast at h0 h3
    by_cases h : s + 2 * -(i : ℝ) < 1
    · exact Or.inl (circlesFigure_subset_of_shift (I := {s}) (fun u hu => ⟨-i, by
        rw [mem_singleton_iff.1 hu]; push_cast
        exact ⟨lt_of_le_of_ne (by linarith) h0.symm, by linarith⟩⟩)
        ⟨p, hp, s, rfl, a, ha, b, hb, c, rfl⟩)
    · exact Or.inr (circlesFigure_subset_of_shift (I := {s}) (fun u hu => ⟨-i, by
        rw [mem_singleton_iff.1 hu]; push_cast
        exact ⟨lt_of_le_of_ne (le_of_not_gt h) h3.symm, by linarith⟩⟩)
        ⟨p, hp, s, rfl, a, ha, b, hb, c, rfl⟩)
  · rintro (⟨p, hp, s, hs, a, ha, b, hb, c, rfl⟩ | ⟨p, hp, s, hs, a, ha, b, hb, c, rfl⟩) <;>
      refine ⟨⟨p, hp, s, mem_univ _, a, ha, b, hb, c, rfl⟩, fun hz => ?_⟩ <;>
      obtain ⟨i, hi⟩ := (slice_mem_seam_iff hβ s p.pt).1 hz <;> subst hi
    · have h1 : (0 : ℤ) < i := by exact_mod_cast hs.1
      have h2 : (i : ℝ) < 1 := by linarith [hs.2]
      have h3 : i < (1 : ℤ) := by exact_mod_cast h2
      omega
    · have h1 : (1 : ℤ) < i := by exact_mod_cast hs.1
      have h2 : (i : ℝ) < 2 := by linarith [hs.2]
      have h3 : i < (2 : ℤ) := by exact_mod_cast h2
      omega

/-- The points of the two halves over the marked points are the circles. -/
theorem image_halfMap_union {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    halfMap β 0 '' {w | cylinderProj (ClosedOrientedManifold.sphere 2) w ∈
        DGGPR.MarkedPoint.pt '' P} ∪
      halfMap β 1 '' {w | cylinderProj (ClosedOrientedManifold.sphere 2) w ∈
        DGGPR.MarkedPoint.pt '' P} = circlesSupport P := by
  have hmem : ∀ (e : ℝ) (w : (cylinder (ClosedOrientedManifold.sphere 2)).carrier),
      halfMap β e w ∈ circlesSupport P ↔
        cylinderProj (ClosedOrientedManifold.sphere 2) w ∈ DGGPR.MarkedPoint.pt '' P := fun e w =>
    iff_of_eq (congrArg (· ∈ DGGPR.MarkedPoint.pt '' P)
      (fst_ofProd_symm_slice (e + β (cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).1)
        (cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).2))
  ext y
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    exacts [(hmem 0 w).2 hw, (hmem 1 w).2 hw]
  · intro hy
    rcases ((isGluing_halfMap hβ).range_union.symm ▸ mem_univ y :
        y ∈ range (halfMap β 0) ∪ range (halfMap β 1)) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [Or.inl ⟨w, (hmem 0 w).1 hy, rfl⟩, Or.inr ⟨w, (hmem 1 w).1 hy, rfl⟩]

end FurtherTheory.GraphTheory.MarkedSphere

end

/-
The cylinder over the disc, with its side collapsed, as one tetrahedron.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherNotions.TuraevViro.ConeDisc
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.SignTool
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.CollapsedGluing
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumComplex
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.CollapsedWhisker
import Canon.Lemmas.TuraevViro.BallTriangulation

/-!
# The cylinder over the disc with one tetrahedron

The cylinder over the standard disc, with its side collapsed onto the circle, is triangulated by one
tetrahedron.  The triangle of the first three vertices is the source, and the other three triangles,
which join its sides to the last vertex, are the target.  Both the tetrahedron and the collapsed
cylinder are the wedge over the triangle between the heights zero and the product of the barycentric
coordinates.

## Main definitions

* `FurtherNotions.RoundTriangle.cylinderTriangulation`: the triangulation.

## Main results

* `FurtherNotions.RoundTriangle.cylinderTriangulation_source`, `cylinderTriangulation_target`: its ends.
* `FurtherNotions.RoundTriangle.isSmoothlyOrientable_cylinderTriangulation`: it is smooth inside.
-/

open Set Complex Module Function Manifold AbstractSimplicialComplex TuraevViro
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace FurtherNotions.RoundTriangle

/-! ### The tetrahedron over the triangle -/

/-- The product of the coordinates at the corners of the triangle. -/
def cornerProduct (g : Fin 3 → ℝ) : ℝ :=
  g 0 * g 1 * g 2

/-- The tetrahedron as a wedge over the triangle: the lower side is the triangle of its first three
vertices, and the upper side consists of the other three. -/
def wedge (x : Fin 4 → ℝ) : ℝ × (Fin 3 → ℝ) :=
  (cornerProduct (flatten x) - cornerProduct fun i => x i.castSucc, flatten x)

/-- The coordinates of the projection. -/
theorem flatten_apply (x : Fin 4 → ℝ) (i : Fin 3) : flatten x i = x i.castSucc + x 3 / 3 := by
  fin_cases i <;> rfl

/-- The product of the coordinates increases with them. -/
theorem cornerProduct_le {g k : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ g i) (h : ∀ i, g i ≤ k i) :
    cornerProduct g ≤ cornerProduct k :=
  mul_le_mul (mul_le_mul (h 0) (h 1) (h0 1) ((h0 0).trans (h 0))) (h 2) (h0 2)
    (mul_nonneg ((h0 0).trans (h 0)) ((h0 1).trans (h 1)))

/-- It increases strictly when all of them do. -/
theorem cornerProduct_lt {g k : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ g i) (h : ∀ i, g i < k i) :
    cornerProduct g < cornerProduct k :=
  mul_lt_mul'' (mul_lt_mul'' (h 0) (h 1) (h0 0) (h0 1)) (h 2) (mul_nonneg (h0 0) (h0 1)) (h0 2)

/-- It vanishes with one of them. -/
theorem cornerProduct_eq_zero {g : Fin 3 → ℝ} {i : Fin 3} (h : g i = 0) : cornerProduct g = 0 := by
  fin_cases i
  exacts [mul_eq_zero_of_left (mul_eq_zero_of_left h _) _,
    mul_eq_zero_of_left (mul_eq_zero_of_right _ h) _, mul_eq_zero_of_right _ h]

/-- The wedge has the tetrahedron once. -/
theorem eq_of_wedge_eq {x y : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hy : y ∈ stdSimplex ℝ (Fin 4)) (h : wedge x = wedge y) : x = y := by
  have hf : flatten x = flatten y := congrArg Prod.snd h
  have hp : cornerProduct (fun i => x i.castSucc) = cornerProduct fun i => y i.castSucc := by
    have := congrArg Prod.fst h
    simp only [wedge, hf] at this
    linarith
  have key : ∀ {x y : Fin 4 → ℝ}, y ∈ stdSimplex ℝ (Fin 4) → flatten x = flatten y →
      cornerProduct (fun i => x i.castSucc) = cornerProduct (fun i => y i.castSucc) →
        ¬ x 3 < y 3 := by
    intro x y hy hf hp hlt
    refine (cornerProduct_lt (fun i => hy.1 i.castSucc) fun i => ?_).ne hp.symm
    have := congrFun hf i
    rw [flatten_apply, flatten_apply] at this
    linarith
  have h3 : x 3 = y 3 := le_antisymm (not_lt.1 (key hx hf.symm hp.symm)) (not_lt.1 (key hy hf hp))
  rw [← lift_flatten x, ← lift_flatten y, hf, h3]

/-- The height of a point of the wedge is between the two sides. -/
theorem wedge_fst_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    (wedge x).1 ∈ Icc 0 (cornerProduct (flatten x)) := by
  refine ⟨sub_nonneg.2 (cornerProduct_le (fun i => hx.1 _) fun i => ?_), sub_le_self _ ?_⟩
  · rw [flatten_apply]
    have := hx.1 3
    linarith
  · exact mul_nonneg (mul_nonneg (hx.1 _) (hx.1 _)) (hx.1 _)

/-- Every point between the two sides is in the wedge. -/
theorem exists_wedge_eq {g : Fin 3 → ℝ} (hg : g ∈ stdSimplex ℝ (Fin 3)) {v : ℝ}
    (hv : v ∈ Icc 0 (cornerProduct g)) : ∃ x ∈ stdSimplex ℝ (Fin 4), wedge x = (v, g) := by
  obtain ⟨i, hi⟩ := Finite.exists_min g
  let f : ℝ → ℝ := fun s => cornerProduct fun j => lift g s j.castSucc
  have hc : Continuous f := by
    have : ∀ j : Fin 3, Continuous fun s => lift g s j.castSucc := fun j => by
      fin_cases j <;> simp only [lift] <;> fun_prop
    exact ((this 0).mul (this 1)).mul (this 2)
  have h0 : f 0 = cornerProduct g := by simp [f, cornerProduct, lift]
  have h1 : f (3 * g i) = 0 := cornerProduct_eq_zero (i := i) (by fin_cases i <;> simp [lift])
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' (mul_nonneg zero_le_three (hg.1 i)) hc.continuousOn
    (show cornerProduct g - v ∈ Icc (f (3 * g i)) (f 0) from
      ⟨h1.trans_le (sub_nonneg.2 hv.2), (sub_le_self _ hv.1).trans_eq h0.symm⟩)
  refine ⟨lift g s, lift_mem hg hs.1 fun j => ?_, ?_⟩
  · have := hi j
    have := hs.2
    linarith
  · rw [wedge, flatten_lift]
    exact Prod.ext ((congrArg (cornerProduct g - ·) he).trans (sub_sub_cancel _ _)) rfl

/-! ### The collapsed cylinder -/

open BordismB (TwoBordism)

variable {W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle}
  {ι : W.carrier → ℂ} (h : BordismB.IsStandardDisc W ι)

/-- The points of the circle are those of the triangle with a vanishing coordinate. -/
theorem cornerProduct_eq_zero_iff (x : realisation) :
    cornerProduct x = 0 ↔ ∃ y : Circle, W.outCollar (⟨0, le_rfl⟩, y) = discHomeomorph h x := by
  have hx := mem_stdSimplex x
  have hw := weight_point_pos hx
  have key : cornerProduct x = 0 ↔ ‖ι (discHomeomorph h x)‖ = 1 := by
    rw [discHomeomorph_apply h x, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      ← normSq_eq_norm_sq, roundFace, normSq_round hx, div_eq_one_iff_eq hw.ne', weight_point hx.2,
      left_eq_add, mul_eq_zero, or_iff_right (by norm_num)]
    rfl
  refine key.trans ⟨fun hn => ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, h.1.1 (outCollar_zero h _)⟩, ?_⟩
  rintro ⟨y, hy⟩
  rw [← hy, outCollar_zero h]
  exact Circle.norm_coe y

/-- The points of the cylinder in the wedge over the triangle. -/
def slab (q : Icc (0 : ℝ) 1 × W.carrier) : ℝ × (Fin 3 → ℝ) :=
  (q.1.1 * cornerProduct ((discHomeomorph h).symm q.2), ((discHomeomorph h).symm q.2).1)

/-- A collapsed segment is one point of the wedge. -/
theorem slab_eq_of_sameSegment (a b : (TwoBordism.cylinder W).carrier)
    (hab : (TwoBordism.cylinder W).SameSegment a b) : slab h a = slab h b := by
  obtain ⟨u, v, y, rfl, rfl⟩ := hab
  have hout := ShortProofs.TuraevViroExtended.cylinder_outCollar_apply W ⟨0, le_rfl⟩
  have h0 := (cornerProduct_eq_zero_iff h ((discHomeomorph h).symm _)).2
    ⟨y, ((discHomeomorph h).apply_symm_apply (W.outCollar (⟨0, le_rfl⟩, y))).symm⟩
  refine (congrArg (slab h) (hout u y)).trans (Eq.trans ?_ (congrArg (slab h) (hout v y)).symm)
  exact Prod.ext ((mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm) rfl

/-- The collapsed cylinder in the wedge over the triangle. -/
def collapsedSlab : (TwoBordism.cylinder W).Collapsed → ℝ × (Fin 3 → ℝ) :=
  Quot.lift (slab h) (slab_eq_of_sameSegment h)

/-- The wedge has the collapsed cylinder once. -/
theorem injective_collapsedSlab : Injective (collapsedSlab h) := by
  rintro ⟨u, p⟩ ⟨v, q⟩ he
  obtain rfl : p = q := (discHomeomorph h).symm.injective (Subtype.ext (congrArg Prod.snd he))
  by_cases h0 : cornerProduct ((discHomeomorph h).symm p) = 0
  · have hout := ShortProofs.TuraevViroExtended.cylinder_outCollar_apply W ⟨0, le_rfl⟩
    obtain ⟨y, hy⟩ := (cornerProduct_eq_zero_iff h _).1 h0
    rw [Homeomorph.apply_symm_apply] at hy
    subst hy
    exact Quot.sound ⟨u, v, y, (hout u y).symm, (hout v y).symm⟩
  · obtain rfl : u = v := Subtype.ext (mul_right_cancel₀ h0 (congrArg Prod.fst he))
    rfl

/-- The map to the wedge is continuous. -/
theorem continuous_collapsedSlab : Continuous (collapsedSlab h) := by
  refine continuous_quot_lift (slab_eq_of_sameSegment h) ?_
  have hg : Continuous fun q : Icc (0 : ℝ) 1 × W.carrier => ((discHomeomorph h).symm q.2).1 :=
    continuous_subtype_val.comp ((discHomeomorph h).symm.continuous.comp continuous_snd)
  have hi : ∀ i, Continuous fun q : Icc (0 : ℝ) 1 × W.carrier =>
      ((discHomeomorph h).symm q.2).1 i := fun i => (continuous_apply i).comp hg
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (((hi 0).mul (hi 1)).mul (hi 2))).prodMk hg

/-- The height in the cylinder of a point of the tetrahedron. -/
def height (x : Fin 4 → ℝ) : ℝ :=
  (wedge x).1 / cornerProduct (flatten x)

/-- The height is between those of the two ends. -/
theorem height_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) : height x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := wedge_fst_mem hx
  exact ⟨div_nonneg h0 (h0.trans h1), div_le_one_of_le₀ h1 (h0.trans h1)⟩

/-- A point of the tetrahedron is the point of the wedge over its height in the cylinder. -/
theorem slab_height {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    slab h (⟨height x, height_mem hx⟩, discHomeomorph h ⟨flatten x,
      realisation_eq.symm.subset (flatten_mem hx)⟩) = wedge x := by
  obtain ⟨h0, h1⟩ := wedge_fst_mem hx
  refine Prod.ext ?_ (congrArg Subtype.val ((discHomeomorph h).symm_apply_apply _))
  rw [slab, Homeomorph.symm_apply_apply]
  exact div_mul_cancel_of_imp fun h => le_antisymm (h1.trans_eq h) h0

/-- The tetrahedron and the collapsed cylinder are the same part of the wedge. -/
theorem range_wedge :
    (range fun x : BallTriangulation.realisation => wedge x) =
      range (collapsedSlab h) := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Quot.mk _ _, slab_height h (BallTriangulation.mem_stdSimplex x)⟩
  · rintro ⟨⟨u, p⟩, rfl⟩
    have hg := mem_stdSimplex ((discHomeomorph h).symm p)
    have h0 : 0 ≤ cornerProduct ((discHomeomorph h).symm p) :=
      mul_nonneg (mul_nonneg (hg.1 _) (hg.1 _)) (hg.1 _)
    obtain ⟨x, hx, he⟩ := exists_wedge_eq hg
      (v := u.1 * cornerProduct ((discHomeomorph h).symm p))
      ⟨mul_nonneg u.2.1 h0, mul_le_of_le_one_left h0 u.2.2⟩
    exact ⟨⟨x, BallTriangulation.realisation_eq.symm.subset hx⟩, he⟩

/-- The tetrahedron is closed in the wedge. -/
theorem isClosedEmbedding_wedge :
    Topology.IsClosedEmbedding fun x : BallTriangulation.realisation => wedge x := by
  refine Continuous.isClosedEmbedding ?_ fun x y he => Subtype.ext
    (eq_of_wedge_eq (BallTriangulation.mem_stdSimplex x)
      (BallTriangulation.mem_stdSimplex y) he)
  have hx : ∀ i, Continuous fun x : BallTriangulation.realisation => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hg : ∀ i, Continuous fun x : BallTriangulation.realisation => flatten x i :=
    fun i => ((hx _).add ((hx 3).div_const 3)).congr fun x => (flatten_apply x i).symm
  exact ((((hg 0).mul (hg 1)).mul (hg 2)).sub (((hx _).mul (hx _)).mul (hx _))).prodMk
    (continuous_pi hg)

/-- The collapsed cylinder over the disc as one tetrahedron. -/
def tetrahedronHomeomorph :
    BallTriangulation.realisation ≃ₜ (TwoBordism.cylinder W).Collapsed :=
  (isClosedEmbedding_wedge.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_wedge h))).trans
      ((continuous_collapsedSlab h).isClosedEmbedding
        (injective_collapsedSlab h)).isEmbedding.toHomeomorph.symm

/-- The point of the cylinder is the one at the same place of the wedge. -/
theorem tetrahedronHomeomorph_eq {x : BallTriangulation.realisation}
    {q : (TwoBordism.cylinder W).carrier} (hq : slab h q = wedge x) :
    tetrahedronHomeomorph h x = Quot.mk _ q :=
  injective_collapsedSlab h (Eq.trans (congrArg Subtype.val (((continuous_collapsedSlab h
    ).isClosedEmbedding (injective_collapsedSlab h)).isEmbedding.toHomeomorph.apply_symm_apply _))
      hq.symm)

/-- The cylinder over the disc triangulated by one tetrahedron, after its side is collapsed. -/
def cylinderTriangulation : TriangulationB (TwoBordism.cylinder W).Collapsed where
  numVertices := 4
  faces := {s | s.Nonempty}
  nonempty_of_mem _ hs := hs
  down_closed _ _ _ _ ht := ht
  singleton_mem := Finset.singleton_nonempty
  toHomeomorph := tetrahedronHomeomorph h

/-- The source of the cylinder is its end at the height zero, in the wedge. -/
theorem slab_sourceCollar (x : realisation) :
    slab h ((TwoBordism.cylinder W).sourceCollar (⟨0, le_rfl⟩, discHomeomorph h x)) = (0, x.1) := by
  rw [ShortProofs.TuraevViroExtended.zero_eq_halfLineMk]
  refine (congrArg (slab h)
    (ShortProofs.TuraevViroExtended.cylinder_sourceCollar_zero W (discHomeomorph h x))).trans ?_
  rw [slab, Homeomorph.symm_apply_apply]
  exact Prod.ext (zero_mul _) rfl

/-- The target of the cylinder is its end at the height one. -/
theorem slab_targetCollar (x : realisation) :
    slab h ((TwoBordism.cylinder W).targetCollar (⟨0, le_rfl⟩, discHomeomorph h x)) =
      (cornerProduct x, x.1) := by
  rw [ShortProofs.TuraevViroExtended.zero_eq_halfLineMk]
  refine (congrArg (slab h)
    (ShortProofs.TuraevViroExtended.cylinder_targetCollar_zero W (discHomeomorph h x))).trans ?_
  rw [slab, Homeomorph.symm_apply_apply]
  exact Prod.ext (one_mul _) rfl

/-- The triangle of the first three vertices is the source. -/
theorem cylinderTriangulation_source (x : stdSimplex ℝ (Fin 3))
    (hx : (x : Fin 3 → ℝ) ∈ (discTriangulation h).complex.stdRealization) :
    ∃ hy : (stdSimplex.map Fin.castSucc x : Fin 4 → ℝ) ∈
        (cylinderTriangulation h).complex.stdRealization,
      (cylinderTriangulation h).toHomeomorph ⟨_, hy⟩ =
        Quot.mk _ ((TwoBordism.cylinder W).sourceCollar
          (⟨0, le_rfl⟩, (discTriangulation h).toHomeomorph ⟨_, hx⟩)) := by
  refine ⟨BallTriangulation.realisation_eq.symm.subset (stdSimplex.map _ x).2,
    tetrahedronHomeomorph_eq h ((slab_sourceCollar h _).trans ?_)⟩
  have h0 : ∀ i, stdSimplex.map Fin.castSucc x (i.castSucc : Fin 4) = x i := fun i =>
    ShortProofs.TuraevViro.map_coordinate (Fin.castSucc_injective 3) x i
  have h3 : stdSimplex.map Fin.castSucc x (3 : Fin 4) = 0 :=
    ShortProofs.TuraevViro.map_coordinate_eq_zero x (by decide)
  have hf : flatten (stdSimplex.map Fin.castSucc x) = x := funext fun i => by
    rw [flatten_apply, h0, h3, zero_div, add_zero]
  rw [wedge, hf]
  exact Prod.ext (sub_eq_zero.2 (congrArg cornerProduct (funext h0)).symm).symm rfl

/-- On the three triangles at the last vertex the tetrahedron is at the top of the wedge. -/
theorem slab_targetCollar_cone (x : cone.stdRealization) :
    slab h ((TwoBordism.cylinder W).targetCollar (⟨0, le_rfl⟩, coneHomeomorph h x)) =
      wedge x.1 := by
  obtain ⟨hs, i, hi⟩ := mem_cone.1 x.2
  let y : realisation := ⟨flatten x, realisation_eq.symm.subset (flatten_mem hs)⟩
  have hc : coneHomeomorph h x = discHomeomorph h y :=
    h.1.1 ((coneHomeomorph_apply h x).trans (discHomeomorph_apply h y).symm)
  rw [hc, slab_targetCollar, wedge, cornerProduct_eq_zero (g := fun i => x.1 i.castSucc) hi,
    sub_zero]

/-- The other three triangles are the target. -/
theorem cylinderTriangulation_target (x : stdSimplex ℝ (Fin 4))
    (hx : (x : Fin 4 → ℝ) ∈ (coneTriangulation h).complex.stdRealization) :
    ∃ hy : (stdSimplex.map id x : Fin 4 → ℝ) ∈ (cylinderTriangulation h).complex.stdRealization,
      (cylinderTriangulation h).toHomeomorph ⟨_, hy⟩ =
        Quot.mk _ ((TwoBordism.cylinder W).targetCollar
          (⟨0, le_rfl⟩, (coneTriangulation h).toHomeomorph ⟨_, hx⟩)) :=
  ⟨BallTriangulation.realisation_eq.symm.subset (stdSimplex.map _ x).2,
    tetrahedronHomeomorph_eq h ((slab_targetCollar_cone h ⟨_, hx⟩).trans
      (congrArg (fun y : stdSimplex ℝ (Fin 4) => wedge y) (stdSimplex.map_id_apply x).symm))⟩

/-! ### Smoothness -/

/-- The barycentric coordinates of a point of the plane of the tetrahedron. -/
def coordinates (t : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  Fin.cons (1 - ∑ i, t i) fun i => t i

/-- They are smooth. -/
theorem contDiff_coordinates {n : WithTop ℕ∞} : ContDiff ℝ n coordinates := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_const.sub (ContDiff.sum fun j _ => contDiff_piLp_apply 2)
  · exact contDiff_piLp_apply 2

/-- So is the projection. -/
theorem contDiff_flatten {n : WithTop ℕ∞} : ContDiff ℝ n flatten := by
  refine contDiff_pi.2 fun i => ?_
  simp only [flatten_apply]
  fun_prop

/-- The product of the coordinates is smooth. -/
theorem contDiff_cornerProduct {n : WithTop ℕ∞} : ContDiff ℝ n cornerProduct := by
  unfold cornerProduct
  fun_prop

/-- The direction of the last vertex from the centre of the triangle. -/
def vertical : EuclideanSpace ℝ (Fin 3) :=
  !₂[-1 / 3, -1 / 3, 1]

/-- The coordinates along the vertical direction. -/
theorem coordinates_vertical (t : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (∀ i : Fin 3, coordinates (t + c • vertical) i.castSucc = coordinates t i.castSucc - c / 3) ∧
      coordinates (t + c • vertical) 3 = coordinates t 3 + c := by
  have h3 : coordinates (t + c • vertical) 3 = t 2 + c * 1 := rfl
  refine ⟨fun i => ?_, h3.trans (by rw [mul_one]; rfl)⟩
  fin_cases i
  · simp [coordinates, vertical, Fin.sum_univ_three]
    ring
  · exact (rfl : _ = t 0 + c * (-1 / 3)).trans (by rw [mul_div_assoc', mul_neg_one, neg_div]; rfl)
  · exact (rfl : _ = t 1 + c * (-1 / 3)).trans (by rw [mul_div_assoc', mul_neg_one, neg_div]; rfl)

/-- Inside the tetrahedron the height is smooth. -/
theorem contDiffAt_height {n : WithTop ℕ∞} {t : EuclideanSpace ℝ (Fin 3)}
    (h0 : cornerProduct (flatten (coordinates t)) ≠ 0) :
    ContDiffAt ℝ n (fun t => height (coordinates t)) t := by
  have hg := (contDiff_cornerProduct (n := n)).comp (contDiff_flatten.comp contDiff_coordinates)
  have hx : ContDiff ℝ n fun t => cornerProduct fun i => coordinates t i.castSucc :=
    contDiff_cornerProduct.comp (contDiff_pi.2 fun i => contDiff_pi.1 contDiff_coordinates _)
  exact (hg.sub hx).contDiffAt.div hg.contDiffAt h0

/-- Inside the tetrahedron the height increases in the vertical direction. -/
theorem fderiv_height_pos {t : EuclideanSpace ℝ (Fin 3)} (ht : ∀ i, 0 < coordinates t i) :
    0 < fderiv ℝ (fun t => height (coordinates t)) t vertical := by
  set x := fun i : Fin 3 => coordinates t i.castSucc
  have hg : ∀ i, 0 < flatten (coordinates t) i := fun i => by
    rw [flatten_apply]
    exact add_pos (ht _) (div_pos (ht _) three_pos)
  have h0 : 0 < cornerProduct (flatten (coordinates t)) := mul_pos (mul_pos (hg 0) (hg 1)) (hg 2)
  have hf : ∀ c : ℝ, flatten (coordinates (t + c • vertical)) = flatten (coordinates t) := fun c =>
    funext fun i => by
      rw [flatten_apply, flatten_apply, (coordinates_vertical t c).1, (coordinates_vertical t c).2]
      ring
  have h1 : HasDerivAt (fun c : ℝ => height (coordinates (t + c • vertical)))
      (fderiv ℝ (fun t => height (coordinates t)) t vertical) 0 := by
    have hd := ((contDiffAt_height (n := 1) h0.ne').differentiableAt one_ne_zero).hasFDerivAt
    have hl : HasDerivAt (fun c : ℝ => t + c • vertical) vertical 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add t
    exact hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by rw [zero_smul, add_zero])
  have h2 : HasDerivAt (fun c : ℝ => height (coordinates (t + c • vertical)))
      ((x 1 * x 2 + x 0 * x 2 + x 0 * x 1) / 3 / cornerProduct (flatten (coordinates t))) 0 := by
    have hl : ∀ i, HasDerivAt (fun c : ℝ => x i - c / 3) (-(1 / 3)) 0 := fun i =>
      ((hasDerivAt_id (0 : ℝ)).div_const 3).const_sub (x i)
    have hp := ((((hl 0).mul (hl 1)).mul (hl 2)).const_sub
      (cornerProduct (flatten (coordinates t)))).div_const (cornerProduct (flatten (coordinates t)))
    refine (hp.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun c => ?_)
    · simp
      ring
    · simp only [height, wedge, hf c, (coordinates_vertical t c).1]
      rfl
  rw [h1.unique h2]
  have h0' := ht 0
  have h1' := ht 1
  have h2' := ht 2
  exact div_pos (div_pos (add_pos (add_pos (mul_pos h1' h2') (mul_pos h0' h2'))
    (mul_pos h0' h1')) three_pos) h0

/-- The projection of a point of space to the plane. -/
theorem point_flatten_coordinates (t : EuclideanSpace ℝ (Fin 3)) :
    point (flatten (coordinates t)) = corner 0 + t 0 • (corner 1 - corner 0) +
      t 1 • (corner 2 - corner 0) - t 2 • corner 0 := by
  rw [point_flatten, Fin.sum_univ_four]
  show (1 - ∑ i, t i) • corner 0 + t 0 • corner 1 + t 1 • corner 2 + t 2 • (0 : ℂ) = _
  rw [Fin.sum_univ_three]
  module

/-- Inside the tetrahedron only vertical vectors are lost in the projection to the disc. -/
theorem eq_smul_vertical {t w : EuclideanSpace ℝ (Fin 3)}
    (hs : flatten (coordinates t) ∈ stdSimplex ℝ (Fin 3))
    (hpos : ∀ i, 0 < flatten (coordinates t) i)
    (hw : fderiv ℝ (fun t => round (point (flatten (coordinates t)))) t w = 0) :
    w = w 2 • vertical := by
  have hl : HasFDerivAt (fun t => point (flatten (coordinates t)))
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (corner 1 - corner 0) +
        (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (corner 2 - corner 0) -
        (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (corner 0)) t := by
    simp only [point_flatten_coordinates]
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.smul_const _).const_add _).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.smul_const _)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.smul_const _)
  have hd := ((im_conj_fderiv_round (weight_point_pos hs) 0 0).1.hasFDerivAt.comp t hl).fderiv
  have h0 := eq_zero_of_fderiv_round_eq_zero hs hpos ((DFunLike.congr_fun hd w).symm.trans hw)
  have hre := congrArg re h0
  have him := congrArg im h0
  simp [corner] at hre him
  have h01 : w 0 = w 1 := by
    refine mul_right_cancel₀ (b := √3 / 2) (by positivity) ?_
    linarith
  ext i
  fin_cases i
  · show w 0 = w 2 * (-1 / 3)
    linarith
  · show w 1 = w 2 * (-1 / 3)
    linarith
  · exact (mul_one _).symm

/-- The open tetrahedron in the cylinder. -/
def openTetrahedron (t : TriangulationB.openSimplex 3) : Icc (0 : ℝ) 1 × W.carrier :=
  (⟨height (coordinates t), height_mem (TriangulationB.barycentric t).2⟩, discHomeomorph h
    ⟨flatten (coordinates t), realisation_eq.symm.subset
      (flatten_mem (TriangulationB.barycentric t).2)⟩)

/-- The coordinates inside the tetrahedron are positive. -/
theorem coordinates_pos (t : TriangulationB.openSimplex 3) (i : Fin 4) : 0 < coordinates t i :=
  Fin.cases (sub_pos.2 t.2.2) t.2.1 i

/-- Those of the projection too. -/
theorem flatten_coordinates_pos (t : TriangulationB.openSimplex 3) (i : Fin 3) :
    0 < flatten (coordinates t) i := by
  rw [flatten_apply]
  exact add_pos (coordinates_pos t _) (div_pos (coordinates_pos t _) three_pos)

/-- Inside the tetrahedron the projection to the disc is smooth. -/
theorem contDiffAt_round_flatten (t : TriangulationB.openSimplex 3) :
    ContDiffAt ℝ ∞ (fun t => round (point (flatten (coordinates t)))) t.1 := by
  have hA : ContDiff ℝ ∞ fun t => point (flatten (coordinates t)) := by
    simp only [point_flatten_coordinates]
    fun_prop
  exact ContDiffAt.comp (g := round) t.1 (contDiffAt_round (weight_point_pos
    (flatten_mem (TriangulationB.barycentric t).2))) hA.contDiffAt

/-- The open tetrahedron is smooth in the cylinder. -/
theorem contMDiff_openTetrahedron :
    ContMDiff (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞ (openTetrahedron h) := by
  intro t
  have hx := coordinates_pos t
  have hg := flatten_coordinates_pos t
  have hP : 0 < cornerProduct (flatten (coordinates t)) := mul_pos (mul_pos (hg 0) (hg 1)) (hg 2)
  have h0 : 0 < height (coordinates t) := by
    refine div_pos (sub_pos.2 (cornerProduct_lt (fun i => (hx _).le) fun i => ?_)) hP
    rw [flatten_apply]
    exact lt_add_of_pos_right _ (div_pos (hx 3) three_pos)
  have h1 : height (coordinates t) < 1 :=
    (div_lt_one hP).2 (sub_lt_self _ (mul_pos (mul_pos (hx _) (hx _)) (hx _)))
  have hv := contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := TriangulationB.openSimplex 3)
  refine ContMDiffAt.prodMk ?_ (h.1.2.2.1 (𝓡 3) _ t ?_)
  · refine (((contMDiffOn_projIcc _ ⟨h0.le, h1.le⟩).contMDiffAt (Icc_mem_nhds h0 h1)).comp t
      ((contDiffAt_height hP.ne').contMDiffAt.comp t hv.contMDiffAt)).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
    exact (projIcc_of_mem _ (height_mem (TriangulationB.barycentric s).2)).symm
  · refine ((contDiffAt_round_flatten t).contMDiffAt.comp t hv.contMDiffAt).congr_of_eventuallyEq
      (.of_forall fun s => discHomeomorph_apply h _)

/-- Its derivative is bijective. -/
theorem bijective_mfderiv_openTetrahedron (t : TriangulationB.openSimplex 3) :
    Bijective (mfderiv (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ 2)) (openTetrahedron h) t) := by
  have hF := (contMDiff_openTetrahedron h t).mdifferentiableAt (by simp)
  have hval := isLocalDiffeomorph_subtype_val (n := 1) (I := 𝓡 3) (TriangulationB.openSimplex 3) t
  have hinj : Injective (mfderiv (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ 2)) (openTetrahedron h) t) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    -- a function on the cylinder that is given by coordinates
    have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {f : Icc (0 : ℝ) 1 × W.carrier → E} {g : EuclideanSpace ℝ (Fin 3) → E},
        MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 2)) 𝓘(ℝ, E) f (openTetrahedron h t) →
        DifferentiableAt ℝ g t.1 → (∀ s, f (openTetrahedron h s) = g s.1) →
        fderiv ℝ g t.1 (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : TriangulationB.openSimplex 3 → _) t v) =
          0 := by
      intro E _ _ f g hf hg hfg
      have h1 := mfderiv_comp t hf hF
      have h2 := mfderiv_comp t hg.mdifferentiableAt (hval.mdifferentiableAt one_ne_zero)
      rw [show f ∘ openTetrahedron h = g ∘ Subtype.val from funext hfg, h2, mfderiv_eq_fderiv] at h1
      refine (DFunLike.congr_fun h1 v).trans ?_
      show mfderiv _ _ f (openTetrahedron h t) (mfderiv _ _ (openTetrahedron h) t v) = 0
      rw [hv, map_zero]
    have hg := flatten_coordinates_pos t
    have hw := key (f := fun q => ι q.2) ((h.1.2.1.mdifferentiable (by simp) _).comp _
      mdifferentiableAt_snd) ((contDiffAt_round_flatten t).differentiableAt (by simp))
        fun s => discHomeomorph_apply h _
    have hu := key (f := fun q => (q.1 : ℝ)) (g := fun t => height (coordinates t))
      ((contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero _).comp _ mdifferentiableAt_fst)
      ((contDiffAt_height (n := 1) (mul_pos (mul_pos (hg 0) (hg 1)) (hg 2)).ne').differentiableAt
        one_ne_zero) fun s => rfl
    have hc := eq_smul_vertical (flatten_mem (TriangulationB.barycentric t).2) hg hw
    rw [hc, map_smul, smul_eq_mul, mul_eq_zero,
      or_iff_left (fderiv_height_pos (coordinates_pos t)).ne'] at hu
    rw [hu, zero_smul] at hc
    exact (hval.mfderivToContinuousLinearEquiv one_ne_zero).injective
      (hc.trans (map_zero _).symm)
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := by simp
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
    (mfderiv (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ 2)) (openTetrahedron h) t).toLinearMap
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := L)).1 hinj⟩

/-- **The triangulation is smooth on the open tetrahedron.** -/
theorem isSmoothlyOrientable_cylinderTriangulation :
    (cylinderTriangulation h).IsSmoothlyOrientable (TwoBordism.cylinder W).orientation
      (Quot.mk _) 3 := by
  let F : TriangulationB.openSimplex 3 → (TwoBordism.cylinder W).carrier :=
    openTetrahedron h
  have hpos : ∀ o : Orientation ((𝓡∂ 1).prod (𝓡∂ 2)) (TwoBordism.cylinder W).carrier,
      ((Orientation.euclidean 3).restrictOpens (TriangulationB.openSimplex 3)).Preserves o F →
        (cylinderTriangulation h).IsPositiveOrderingOver o (Quot.mk _) (id : Fin 4 → Fin 4) :=
    fun o ho => ⟨injective_id, Finset.univ_nonempty.image _, F, fun t => by
      refine (tetrahedronHomeomorph_eq h ?_).symm
      refine (slab_height h (TriangulationB.barycentric t).2).trans ?_
      exact congrArg (fun y : stdSimplex ℝ (Fin 4) => wedge y) (stdSimplex.map_id_apply _).symm, ho⟩
  have hconn : IsPreconnected (univ : Set (TriangulationB.openSimplex 3)) :=
    have := Subtype.preconnectedSpace
      (ShortProofs.TuraevViroExtended.convex_openSimplex_space 3).isPreconnected
    isPreconnected_univ
  have hF : ∀ (o : Orientation ((𝓡∂ 1).prod (𝓡∂ 2)) (TwoBordism.cylinder W).carrier) t₀,
      ((Orientation.euclidean 3).restrictOpens (TriangulationB.openSimplex 3)).PreservesAt o F t₀ →
        ((Orientation.euclidean 3).restrictOpens (TriangulationB.openSimplex 3)).Preserves o F :=
    fun o t₀ h₀ t => h₀.of_isPreconnected hconn
      (fun t _ => (contMDiff_openTetrahedron h t).of_le (by simp))
      (fun t _ => bijective_mfderiv_openTetrahedron h t) (mem_univ t₀) (mem_univ t)
  have hor : ∃ v : Equiv.Perm (Fin 4), (cylinderTriangulation h).IsPositiveOrderingOver
      (TwoBordism.cylinder W).orientation (Quot.mk _) v := by
    let t₀ : TriangulationB.openSimplex 3 := ⟨WithLp.toLp 2 fun _ => 1 / 4, fun i => by
      show (0 : ℝ) < 1 / 4
      norm_num, by simp; norm_num⟩
    rcases Orientation.preservesAt_or_neg _ (TwoBordism.cylinder W).orientation
      (bijective_mfderiv_openTetrahedron h t₀) with h₀ | h₀
    · exact ⟨1, hpos _ (hF _ t₀ h₀)⟩
    · refine ⟨Equiv.swap 0 1, ?_⟩
      have := (TriangulationB.IsPositiveOrderingOver.comp_perm (hpos _ (hF _ t₀ h₀))
        (Equiv.swap 0 1)).2 (Equiv.Perm.sign_swap (by decide))
      rwa [Orientation.neg_neg] at this
  obtain ⟨v, hv⟩ := hor
  refine fun s _ => ⟨Finset.card_le_univ (α := Fin 4) s, fun hs => ⟨v, ?_, hv⟩⟩
  exact (Finset.image_univ_equiv v).trans (Finset.eq_univ_of_card (α := Fin 4) s hs).symm

end FurtherNotions.RoundTriangle

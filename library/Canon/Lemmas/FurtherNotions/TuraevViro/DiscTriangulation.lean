/-
The closed disc triangulated by one triangle.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherNotions.TuraevViro.RoundTriangle
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering
import Canon.Triangulation.PositiveOrdering

/-!
# The disc with one triangle

The standard disc is triangulated by one triangle, whose three sides lie on the circle: the
rounding of the regular triangle is smooth with invertible derivative on the open triangle, so the
triangulation is compatible with the smooth structure, and the positive orderings of the triangle
are the cyclic ones.

## Main definitions

* `FurtherNotions.RoundTriangle.discTriangulation`: the triangulation.
* `FurtherNotions.RoundTriangle.circleCorner`: its vertices, as points of the circle.

## Main results

* `FurtherNotions.RoundTriangle.isPositiveOrdering_iff_area_pos`: the positive orderings of a planar
  surface with vertices at given points of the triangle.
* `FurtherNotions.RoundTriangle.setOf_isPositiveOrdering`: the positive orderings.
* `FurtherNotions.RoundTriangle.isSmoothlyOrientable_discTriangulation`: the triangulation is smooth.
* `FurtherNotions.RoundTriangle.simplex_discTriangulation`: the vertices.
* `FurtherNotions.RoundTriangle.eq_circleCorner_of_simplex`: no other point of the circle is a vertex.
-/

open Set Complex Module Function Manifold AbstractSimplicialComplex
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace FurtherNotions.RoundTriangle

/-- The realisation of the complex of all nonempty sets of three vertices. -/
abbrev realisation : Set (Fin 3 → ℝ) :=
  ⋃ s ∈ {s : Finset (Fin 3) | s.Nonempty}, closedFace s

/-- The realisation is the standard triangle. -/
theorem realisation_eq : realisation = stdSimplex ℝ (Fin 3) := by
  ext x
  simp only [mem_iUnion₂]
  exact ⟨fun ⟨_, _, h⟩ => h.1, fun h => ⟨Finset.univ, Finset.univ_nonempty, h,
    fun i hi => (hi (Finset.mem_univ i)).elim⟩⟩

/-- A map of an open triangle in the plane preserves orientation where its derivatives in the
directions of the coordinates are a positive frame, and reverses it where they are a negative
one. -/
theorem preservesAt_openSimplex {G : EuclideanSpace ℝ (Fin 2) → ℂ}
    (t : TriangulationB.openSimplex 2) (hG : DifferentiableAt ℝ G t.1) :
    (0 < (conj (fderiv ℝ G t.1 (EuclideanSpace.single 0 1)) *
        fderiv ℝ G t.1 (EuclideanSpace.single 1 1)).im →
      ((Orientation.euclidean 2).restrictOpens (TriangulationB.openSimplex 2)).PreservesAt
        PlanarDomain.planeOrientation (G ∘ Subtype.val) t) ∧
    ((conj (fderiv ℝ G t.1 (EuclideanSpace.single 0 1)) *
        fderiv ℝ G t.1 (EuclideanSpace.single 1 1)).im < 0 →
      ((Orientation.euclidean 2).restrictOpens (TriangulationB.openSimplex 2)).PreservesAt
        (-PlanarDomain.planeOrientation) (G ∘ Subtype.val) t) := by
  have hb : (Orientation.euclidean 2).toFun t.1 =
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation :=
    (Basis.orientation_reindex _ _).symm
  have hdet : Complex.basisOneI.det (fun i => (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) G t.1
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) : ℂ)) =
      (conj (fderiv ℝ G t.1 (EuclideanSpace.single 0 1)) *
        fderiv ℝ G t.1 (EuclideanSpace.single 1 1)).im := by
    have h : ∀ i, (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) G t.1
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) : ℂ) =
          fderiv ℝ G t.1 (EuclideanSpace.single i 1) := fun i =>
      (congrFun (congrArg DFunLike.coe (mfderiv_eq_fderiv (𝕜 := ℝ) (f := G) (x := t.1))) _).trans
        (congrArg (fderiv ℝ G t.1) (by simp))
    exact (PlanarDomain.basisOneI_det _).trans
      (congrArg₂ (fun u v : ℂ => (conj u * v).im) (h 0) (h 1))
  have hval := Orientation.restrictOpens_preserves (Orientation.euclidean 2)
    (TriangulationB.openSimplex 2) t
  have hvd := (contMDiff_subtype_val (I := 𝓡 2) (n := 1)
    (U := TriangulationB.openSimplex 2)).mdifferentiableAt (x := t) one_ne_zero
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Orientation.PreservesAt.comp ?_ hval hG.mdifferentiableAt hvd
    exact Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
      Complex.finrank_real_complex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis Complex.basisOneI
      hb (PlanarDomain.planeOrientation_toFun _) (h.trans_eq hdet.symm)
  · refine Orientation.PreservesAt.comp ?_ hval hG.mdifferentiableAt hvd
    exact Orientation.preservesAt_neg_of_basis_det_neg finrank_euclideanSpace_fin
      Complex.finrank_real_complex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis Complex.basisOneI
      hb (PlanarDomain.planeOrientation_toFun _) (hdet.trans_lt h)

/-- The affine map of the coordinate triangle to the triangle with the corners `P`. -/
def side (P : Fin 3 → ℂ) (t : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  P 0 + t 0 • (P 1 - P 0) + t 1 • (P 2 - P 0)

/-- The point of the open triangle with the coordinates `t` along the order `s` of vertices, which
lie at the points `P`. -/
theorem sum_map_barycentric {n : ℕ} (P : Fin n → ℂ) (s : Fin 3 → Fin n)
    (t : TriangulationB.openSimplex 2) :
    ∑ i, stdSimplex.map s (TriangulationB.barycentric t) i • P i = side (P ∘ s) t.1 := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun a (ha : a ∈ Finset.univ.filter fun a => s a = i) =>
      congrArg (fun b => TriangulationB.barycentric t a • P b)
        (Finset.mem_filter.1 ha).2.symm) ?_
  rw [Finset.sum_fiberwise Finset.univ s
    fun a => TriangulationB.barycentric t a • P (s a), Fin.sum_univ_three]
  show (1 - ∑ i, t.1 i) • P (s 0) + t.1 0 • P (s 1) + t.1 1 • P (s 2) = _
  rw [side, Fin.sum_univ_two]
  simp only [comp_apply]
  module

/-- The coordinates of a point of the open triangle at the vertices of an ordering are positive. -/
theorem map_barycentric_pos {n : ℕ} (s : Fin 3 → Fin n) (t : TriangulationB.openSimplex 2)
    (a : Fin 3) : 0 < stdSimplex.map s (TriangulationB.barycentric t) (s a) := by
  classical
  have hb : 0 < TriangulationB.barycentric t a := by
    refine Fin.cases ?_ (fun j => ?_) a
    · exact sub_pos.2 t.2.2
    · exact t.2.1 j
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_pos' (fun w _ => (TriangulationB.barycentric t).2.1 w) ⟨a, by simp, hb⟩

/-- The derivative of the affine map. -/
theorem hasFDerivAt_side (P : Fin 3 → ℂ) (t : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (side P)
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (P 1 - P 0) +
        (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (P 2 - P 0)) t :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.smul_const _).const_add _).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.smul_const _)

/-- Twice the signed area of the triangle with the corners `P`. -/
def area (P : Fin 3 → ℂ) : ℝ :=
  (conj (P 1 - P 0) * (P 2 - P 0)).im

/-- The area is positive exactly for the cyclic orders, and negative for the others. -/
theorem area_pos_or_neg {s : Fin 3 → Fin 3} (hs : Injective s) :
    s ∈ ({![0, 1, 2], ![1, 2, 0], ![2, 0, 1]} : Set (Fin 3 → Fin 3)) ∧ 0 < area (corner ∘ s) ∨
      s ∉ ({![0, 1, 2], ![1, 2, 0], ![2, 0, 1]} : Set (Fin 3 → Fin 3)) ∧
        area (corner ∘ s) < 0 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, s = ![a, b, c] :=
    ⟨s 0, s 1, s 2, by ext i; fin_cases i <;> rfl⟩
  have h01 : a ≠ b := fun h => absurd (@hs 0 1 h) (by decide)
  have h02 : a ≠ c := fun h => absurd (@hs 0 2 h) (by decide)
  have h12 : b ≠ c := fun h => absurd (@hs 1 2 h) (by decide)
  clear hs
  revert h01 h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;> intro h01 h02 h12 <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | exact Or.inl ⟨by simp, by simp [area, corner]; ring_nf; linarith⟩
    | exact Or.inr ⟨by simp, by simp [area, corner]; ring_nf; linarith⟩

/-- Inside the triangle the rounding has a positive determinant. -/
theorem det_round_pos {x : Fin 3 → ℝ} (hs : x ∈ stdSimplex ℝ (Fin 3)) (hpos : ∀ i, 0 < x i) :
    0 < (1 - (point x ^ 3).re) / weight (point x) ^ 2 := by
  have hn : ‖point x‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← normSq_eq_norm_sq, normSq_point hs.2]
    have := mul_pos (hpos 0) (hpos 1)
    have := mul_pos (hpos 1) (hpos 2)
    have := mul_pos (hpos 2) (hpos 0)
    linarith
  have h1 := re_le_norm (point x ^ 3)
  rw [norm_pow] at h1
  have h2 := pow_lt_one₀ (norm_nonneg _) hn three_ne_zero
  exact div_pos (by linarith) (pow_pos (weight_point_pos hs) 2)

/-- So its derivative is injective. -/
theorem eq_zero_of_fderiv_round_eq_zero {x : Fin 3 → ℝ} (hs : x ∈ stdSimplex ℝ (Fin 3))
    (hpos : ∀ i, 0 < x i) {p : ℂ} (hp : fderiv ℝ round (point x) p = 0) : p = 0 := by
  have h := (im_conj_fderiv_round (weight_point_pos hs) p (I * p)).2
  rw [hp, map_zero, zero_mul, zero_im, eq_comm, mul_eq_zero,
    or_iff_right (det_round_pos hs hpos).ne', mul_left_comm, ← normSq_eq_conj_mul_self, I_mul_im,
    ofReal_re] at h
  exact normSq_eq_zero.1 h

/-- Where the coordinates are positive, the rounding of a triangle preserves or reverses orientation
as the order of its corners does. -/
theorem preservesAt_round_side {P : Fin 3 → ℂ} (t : TriangulationB.openSimplex 2)
    {x : Fin 3 → ℝ} (hs : x ∈ stdSimplex ℝ (Fin 3)) (hpos : ∀ i, 0 < x i)
    (hx : point x = side P t.1) :
    ContDiffAt ℝ ∞ (round ∘ side P) t.1 ∧
    (0 < area P → ((Orientation.euclidean 2).restrictOpens
      (TriangulationB.openSimplex 2)).PreservesAt PlanarDomain.planeOrientation
        ((round ∘ side P) ∘ Subtype.val) t) ∧
    (area P < 0 → ((Orientation.euclidean 2).restrictOpens
      (TriangulationB.openSimplex 2)).PreservesAt (-PlanarDomain.planeOrientation)
        ((round ∘ side P) ∘ Subtype.val) t) := by
  have hw : 0 < weight (side P t.1) := hx ▸ weight_point_pos hs
  have hround := im_conj_fderiv_round hw
  have hd := (hround 0 0).1.hasFDerivAt.comp t.1 (hasFDerivAt_side P t.1)
  have h0 : fderiv ℝ (round ∘ side P) t.1 (EuclideanSpace.single 0 1) =
      fderiv ℝ round (side P t.1) (P 1 - P 0) := by
    rw [hd.fderiv]
    simp
  have h1 : fderiv ℝ (round ∘ side P) t.1 (EuclideanSpace.single 1 1) =
      fderiv ℝ round (side P t.1) (P 2 - P 0) := by
    rw [hd.fderiv]
    simp
  have hkey : (conj (fderiv ℝ (round ∘ side P) t.1 (EuclideanSpace.single 0 1)) *
      fderiv ℝ (round ∘ side P) t.1 (EuclideanSpace.single 1 1)).im =
        (1 - (side P t.1 ^ 3).re) / weight (side P t.1) ^ 2 * area P := by
    rw [h0, h1, (hround _ _).2]
    rfl
  have hc : 0 < (1 - (side P t.1 ^ 3).re) / weight (side P t.1) ^ 2 := hx ▸ det_round_pos hs hpos
  obtain ⟨hp, hq⟩ := preservesAt_openSimplex t hd.differentiableAt
  refine ⟨?_, fun h => hp (hkey ▸ mul_pos hc h), fun h => hq (hkey ▸ mul_neg_of_pos_of_neg hc h)⟩
  refine ContDiffAt.comp t.1 (contDiffAt_round hw) ?_
  unfold side
  fun_prop

section Ordering

variable {M N : BordismB.ClosedOrientedManifold 1} {W : BordismB M N} {ι : W.carrier → ℂ}

/-- Let the vertices of a triangulated planar surface lie at points `P` of the triangle, so that the
rounding of the plane carries the affine realisation to the surface.  An ordering of a triangle
inside is positive exactly when its area is. -/
theorem isPositiveOrdering_iff_area_pos (hι : W.IsPlanarEmbedding ι) {T : TriangulationB W.carrier}
    {P : Fin T.numVertices → ℂ}
    (hT : ∀ x, ι (T.toHomeomorph x) = round (∑ i, x.1 i • P i))
    {s : Fin 3 → Fin T.numVertices} (hs : Injective s) (hm : Finset.univ.image s ∈ T.faces)
    (hin : ∀ t : TriangulationB.openSimplex 2, ∃ x ∈ stdSimplex ℝ (Fin 3), (∀ i, 0 < x i) ∧
      point x = side (P ∘ s) t.1) (ha : area (P ∘ s) ≠ 0) :
    T.IsPositiveOrdering W.orientation s ↔ 0 < area (P ∘ s) := by
  have hcomp : ∀ F : TriangulationB.openSimplex 2 → W.carrier,
      (∀ t, F t = T.toHomeomorph ⟨stdSimplex.map s (TriangulationB.barycentric t),
        T.complex.map_mem_realization s hm (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j))
          (TriangulationB.barycentric t)⟩) →
        ι ∘ F = (round ∘ side (P ∘ s)) ∘ Subtype.val := fun F hF => funext fun t => by
    rw [comp_apply, hF t, hT]
    exact congrArg round (sum_map_barycentric P s t)
  constructor
  · rintro ⟨_, _, F, hF, hp⟩
    refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) ha.symm
    let t : TriangulationB.openSimplex 2 := ⟨WithLp.toLp 2 fun _ => 1 / 3, fun i => by
      show (0 : ℝ) < 1 / 3
      norm_num, by simp; norm_num⟩
    obtain ⟨x, hx, hpos, he⟩ := hin t
    have h1 := Orientation.PreservesAt.comp (hι.2.2.2 (F t)) (hp t)
      (hι.2.1.mdifferentiable (by simp) _)
      (ShortProofs.TuraevViroExtended.mdifferentiableAt_of_preservesAt (hp t))
    rw [hcomp F hF] at h1
    exact h1.not_neg ((preservesAt_round_side t hx hpos he).2.2 hneg)
  · intro hpos
    refine ⟨hs, hm, _, fun t => rfl, fun t => ?_⟩
    have hιF := hcomp _ fun t => rfl
    obtain ⟨x, hx, hxp, he⟩ := hin t
    obtain ⟨hc, hp, -⟩ := preservesAt_round_side t hx hxp he
    have hcd : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ ((round ∘ side (P ∘ s)) ∘ Subtype.val) t :=
      hc.contMDiffAt.comp t contMDiff_subtype_val.contMDiffAt
    refine Orientation.PreservesAt.of_comp_left (hι.2.2.2 _) ?_
      (hι.2.1.mdifferentiable (by simp) _)
      ((hι.2.2.1 (𝓡 2) _ t ?_).mdifferentiableAt (by simp))
    · exact hιF ▸ hp hpos
    · exact hιF ▸ hcd

end Ordering

/-- The realisation is compact. -/
instance : CompactSpace realisation :=
  isCompact_iff_compactSpace.1 (realisation_eq ▸ isCompact_stdSimplex ℝ (Fin 3))

/-- The rounding on the realisation of the triangle. -/
def roundFace (x : realisation) : ℂ :=
  round (point x.1)

/-- A point of the realisation has barycentric coordinates. -/
theorem mem_stdSimplex (x : realisation) : x.1 ∈ stdSimplex ℝ (Fin 3) :=
  realisation_eq ▸ x.2

/-- The rounding is continuous on the triangle. -/
theorem continuous_roundFace : Continuous roundFace := by
  refine continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_round (n := 0) (weight_point_pos (mem_stdSimplex x))).continuousAt.comp
      (f := fun x : realisation => point x.1) (Continuous.continuousAt ?_)
  unfold point
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- The rounding is injective on the triangle. -/
theorem injective_roundFace : Injective roundFace := fun x y h =>
  Subtype.ext (eq_of_round_eq (mem_stdSimplex x) (mem_stdSimplex y) h)

/-- The image of the triangle is the unit disc. -/
theorem range_roundFace : range roundFace = Metric.closedBall 0 1 := by
  ext z
  rw [mem_closedBall_zero_iff]
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨x, rfl⟩
    exact norm_round_le (mem_stdSimplex x)
  · obtain ⟨x, hx, rfl⟩ := exists_round_eq hz
    exact ⟨⟨x, realisation_eq ▸ hx⟩, rfl⟩

variable {W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle}
  {ι : W.carrier → ℂ} (h : BordismB.IsStandardDisc W ι)

/-- The standard disc as the realisation of one triangle. -/
def discHomeomorph : realisation ≃ₜ W.carrier :=
  ((continuous_roundFace.isClosedEmbedding injective_roundFace).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_roundFace.trans h.2.1.symm))).trans
    (h.1.2.1.continuous.isClosedEmbedding h.1.1).isEmbedding.toHomeomorph.symm

/-- In the plane the homeomorphism is the rounding. -/
theorem discHomeomorph_apply (x : realisation) : ι (discHomeomorph h x) = roundFace x :=
  congrArg Subtype.val
    ((h.1.2.1.continuous.isClosedEmbedding h.1.1).isEmbedding.toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr (range_roundFace.trans h.2.1.symm))
        ((continuous_roundFace.isClosedEmbedding injective_roundFace).isEmbedding.toHomeomorph x)))

/-- The standard disc triangulated by one triangle, whose sides lie on the circle. -/
def discTriangulation : TriangulationB W.carrier where
  numVertices := 3
  faces := {s | s.Nonempty}
  nonempty_of_mem _ hs := hs
  down_closed _ _ _ _ ht := ht
  singleton_mem := Finset.singleton_nonempty
  toHomeomorph := discHomeomorph h

/-- The positive orderings of the triangle are the cyclic ones. -/
theorem setOf_isPositiveOrdering :
    {s | (discTriangulation h).IsPositiveOrdering W.orientation s} =
      ({![0, 1, 2], ![1, 2, 0], ![2, 0, 1]} : Set (Fin 3 → Fin 3)) := by
  have hinj : ∀ s ∈ ({![0, 1, 2], ![1, 2, 0], ![2, 0, 1]} : Set (Fin 3 → Fin 3)),
      Injective s := by
    rintro _ (rfl | rfl | rfl) <;> decide
  ext s
  have key : ∀ hs : Injective s, (discTriangulation h).IsPositiveOrdering W.orientation s ↔
      0 < area (corner ∘ s) := fun hs => by
    refine isPositiveOrdering_iff_area_pos h.1 (T := discTriangulation h) (P := corner)
      (discHomeomorph_apply h) hs (Finset.univ_nonempty.image s) (fun t => ?_) ?_
    · refine ⟨_, (stdSimplex.map s (TriangulationB.barycentric t)).2, fun i => ?_,
        sum_map_barycentric corner s t⟩
      obtain ⟨a, rfl⟩ := Finite.surjective_of_injective hs i
      exact map_barycentric_pos s t a
    · exact (area_pos_or_neg hs).elim (fun h => h.2.ne') fun h => h.2.ne
  refine ⟨fun hs => ?_, fun hs => (key (hinj s hs)).2 ?_⟩
  · exact (area_pos_or_neg hs.1).elim And.left fun hn => absurd ((key hs.1).1 hs) hn.2.not_gt
  · exact (area_pos_or_neg (hinj s hs)).elim And.right fun hn => absurd hs hn.1

/-- The triangulation of the disc is smooth on the open triangle. -/
theorem isSmoothlyOrientable_discTriangulation :
    (discTriangulation h).IsSmoothlyOrientable W.orientation id 2 := by
  refine fun s _ => ⟨Finset.card_le_univ (α := Fin 3) s, fun hs => ?_⟩
  have huniv : s = Finset.univ := Finset.eq_univ_of_card (α := Fin 3) s hs
  refine ⟨(![0, 1, 2] : Fin 3 → Fin 3), Eq.trans ?_ huniv.symm, ?_⟩
  · exact (by decide : Finset.univ.image (![0, 1, 2] : Fin 3 → Fin 3) = Finset.univ)
  · exact (Set.ext_iff.1 (setOf_isPositiveOrdering h) _).2 (Or.inl rfl)

/-- The corners lie on the unit circle. -/
theorem norm_corner (i : Fin 3) : ‖corner i‖ = 1 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← normSq_eq_norm_sq]
  fin_cases i <;> simp [corner, normSq_apply] <;> linear_combination h3 / 4

/-- The corners as points of the unit circle. -/
def circleCorner (i : Fin 3) : Circle :=
  ⟨corner i, mem_sphere_zero_iff_norm.2 (norm_corner i)⟩

/-- The corners are fixed by the rounding. -/
theorem round_corner (i : Fin 3) : round (corner i) = corner i := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hw : weight (corner i) = 1 := by
    rw [weight_eq]
    fin_cases i <;> simp [corner] <;> linear_combination h3 / 4
  rw [round, hw, Real.sqrt_one, inv_one, one_smul]

include h in
/-- The circle of the standard disc is the unit circle. -/
theorem outCollar_zero (y : Circle) : ι (W.outCollar (⟨0, le_rfl⟩, y)) = y :=
  (h.2.2 _).trans (by
    rw [show ((⟨0, le_rfl⟩ : EuclideanHalfSpace 1).1 0 : ℝ) = 0 from rfl, Real.arctan_zero,
      zero_div, sub_zero, ofReal_one, one_mul])

/-- The vertices of the triangulated disc are the corners on the circle. -/
theorem simplex_discTriangulation (i : Fin 3) :
    (discTriangulation h).simplex {i} = {W.outCollar (⟨0, le_rfl⟩, circleCorner i)} := by
  have hout : ι (W.outCollar (⟨0, le_rfl⟩, circleCorner i)) = corner i := outCollar_zero h _
  have hx : ∀ x : realisation, x.1 ∈ closedFace {i} →
      discHomeomorph h x = W.outCollar (⟨0, le_rfl⟩, circleCorner i) := by
    intro x hx
    refine h.1.1 ((discHomeomorph_apply h x).trans (Eq.trans ?_ hout.symm))
    have h1 : x.1 i = 1 := (Fintype.sum_eq_single i fun j hj =>
      hx.2 j (by simpa using hj)).symm.trans hx.1.2
    have hp : point x.1 = corner i := by
      rw [point, Fintype.sum_eq_single i fun j hj => by rw [hx.2 j (by simpa using hj), zero_smul],
        h1, one_smul]
    rw [roundFace, hp, round_corner]
  refine eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
  · have hm := single_mem_closedFace (Finset.mem_singleton_self i)
    exact ⟨⟨_, mem_iUnion₂.2 ⟨{i}, Finset.singleton_nonempty i, hm⟩⟩, hm, hx _ hm⟩
  · rintro _ ⟨x, hm, rfl⟩
    exact hx x hm

/-- A point of the circle that is a vertex of the triangulated disc is the corner of that vertex. -/
theorem eq_circleCorner_of_simplex {i : Fin 3} {q : Circle}
    (hq : (discTriangulation h).simplex {i} = {W.outCollar (⟨0, le_rfl⟩, q)}) :
    q = circleCorner i :=
  congrArg Prod.snd (W.injective_outCollar
    (singleton_injective (hq.symm.trans (simplex_discTriangulation h i))))

end FurtherNotions.RoundTriangle

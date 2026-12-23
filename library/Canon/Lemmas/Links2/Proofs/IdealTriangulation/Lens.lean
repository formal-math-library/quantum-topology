/-
A closed disc about an edge of an ideal triangulation.
-/
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.IdealPolygon
import Canon.Other.Proofs.Lemmas.Manifold.InverseOn
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscParam

/-!
# A disc about an edge

Let an ideal triangulation of a punctured surface be given by glued ideal triangles.  About every
edge that is two sides there is a closed disc: its upper half lies in the one face, its lower half
in the other, its diameter is the edge, and it meets the marked points only at the two ends of the
diameter.  No smoothness is asked of the triangulation.

## Main results

* `Published2.Links.IdealTriangulation.lensChart`: the disc.
* `Published2.Links.IdealTriangulation.image_lens`: its diameter is the edge.
-/

open Set Filter Metric Function Surface
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.IdealTriangulation

/-! ### The half discs in the triangle -/

/-- The height over the diameter, small near its ends. -/
def lensHeight (z : ℂ) : ℝ := (1 - z.re ^ 2) * |z.im| / 8

/-- The closed half disc over the side `k` of the triangle, as a map from the plane. -/
def lensPoint (k : Fin 3) (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - lensHeight z) • planeSide k ((1 + z.re) / 2) + lensHeight z • Canon.stdTriangleVertex (k + 2)

/-- The map depends continuously on the point. -/
theorem continuous_lensPoint (k : Fin 3) : Continuous (lensPoint k) := by
  unfold lensPoint lensHeight planeSide
  fun_prop

/-- The barycentric coordinates in the half disc. -/
theorem planeToTriangle_lensPoint (k : Fin 3) (z : ℂ) :
    planeToTriangle (lensPoint k z) k = (1 - lensHeight z) * ((1 - z.re) / 2) ∧
      planeToTriangle (lensPoint k z) (k + 1) = (1 - lensHeight z) * ((1 + z.re) / 2) ∧
      planeToTriangle (lensPoint k z) (k + 2) = lensHeight z := by
  have h : ∀ i, planeToTriangle (lensPoint k z) i = (1 - lensHeight z) *
      planeToTriangle (planeSide k ((1 + z.re) / 2)) i +
        lensHeight z * planeToTriangle (Canon.stdTriangleVertex (k + 2)) i := by
    intro i
    fin_cases i
    · simp [planeToTriangle, lensPoint]
      ring
    all_goals simp [planeToTriangle, lensPoint]
  have h0 : k ≠ k + 2 := by fin_cases k <;> decide
  have h1 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  simp only [h, planeToTriangle_planeSide, planeToTriangle_stdTriangleVertex, sideAt_self,
    sideAt_add_one, sideAt_add_two, if_neg h0, if_neg h1, if_true]
  exact ⟨by ring, by ring, by ring⟩

/-- A property of all three vertices. -/
theorem forall_fin_three (k : Fin 3) {p : Fin 3 → Prop} :
    (∀ i, p i) ↔ p k ∧ p (k + 1) ∧ p (k + 2) := by
  refine ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h0, h1, h2⟩ i => ?_⟩
  fin_cases k <;> fin_cases i <;> first | exact h0 | exact h1 | exact h2

/-- The height in the closed disc. -/
theorem lensHeight_le {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    0 ≤ lensHeight z ∧ lensHeight z ≤ (1 - z.re ^ 2) / 8 ∧ -1 ≤ z.re ∧ z.re ≤ 1 := by
  have h := mem_closedBall_zero_iff.1 hz
  have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans h)
  have him := (Complex.abs_im_le_norm z).trans h
  have h1 : 0 ≤ 1 - z.re ^ 2 := by nlinarith [hre.1, hre.2]
  have h2 := abs_nonneg z.im
  refine ⟨by unfold lensHeight; positivity, ?_, hre⟩
  unfold lensHeight
  nlinarith

/-- The half disc lies in the closed triangle. -/
theorem lensPoint_mem (k : Fin 3) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    lensPoint k z ∈ Canon.stdTriangle := by
  obtain ⟨h0, h1, h2, h3⟩ := lensHeight_le hz
  rw [mem_stdTriangle_iff, forall_fin_three k]
  obtain ⟨e0, e1, e2⟩ := planeToTriangle_lensPoint k z
  rw [e0, e1, e2]
  have : 0 ≤ 1 - lensHeight z := by nlinarith [sq_nonneg z.re]
  exact ⟨mul_nonneg this (by linarith), mul_nonneg this (by linarith), h0⟩

/-- The points of the closed disc other than the ends of the diameter. -/
def lensDomain : Set ℂ := {z | z ∈ closedBall (0 : ℂ) 1 ∧ |z.re| < 1}

/-- Away from the ends of the diameter a point of the half disc is nearer to the side `k` than to
the others. -/
theorem lensPoint_near (k : Fin 3) {z : ℂ} (hz : z ∈ lensDomain) :
    planeToTriangle (lensPoint k z) (k + 2) < planeToTriangle (lensPoint k z) k ∧
      planeToTriangle (lensPoint k z) (k + 2) < planeToTriangle (lensPoint k z) (k + 1) := by
  obtain ⟨h0, h1, -, -⟩ := lensHeight_le hz.1
  obtain ⟨h2, h3⟩ := abs_lt.1 hz.2
  obtain ⟨e0, e1, e2⟩ := planeToTriangle_lensPoint k z
  rw [e0, e1, e2]
  have h4 : lensHeight z ≤ 1 / 8 := by nlinarith [sq_nonneg z.re]
  constructor <;> nlinarith

/-- Away from the ends of the diameter the half disc has no vertex. -/
theorem lensPoint_ideal (k : Fin 3) {z : ℂ} (hz : z ∈ lensDomain) :
    planeToTriangle (lensPoint k z) ∈ idealTriangle := by
  refine (planeToTriangle_mem_or_eq_vertex (lensPoint_mem k hz.1)).resolve_right ?_
  rintro ⟨j, hj⟩
  obtain ⟨h1, h2⟩ := lensPoint_near k hz
  have h3 := mem_stdTriangle_iff.1 (lensPoint_mem k hz.1) (k + 2)
  have h4 := h3.trans_lt h1
  have h5 := h3.trans_lt h2
  rw [hj, planeToTriangle_stdTriangleVertex] at h4 h5
  have h6 : k = j := by_contra fun h => by simp [h] at h4
  have h7 : k + 1 = j := by_contra fun h => by simp [h] at h5
  rw [← h6] at h7
  exact absurd h7 (by fin_cases k <;> decide)

/-- Off the diameter the half disc lies in the open triangle. -/
theorem lensPoint_interior (k : Fin 3) {z : ℂ} (hz : z ∈ lensDomain) (h : z.im ≠ 0) :
    lensPoint k z ∈ Canon.stdTriangleInterior := by
  obtain ⟨h1, h2⟩ := lensPoint_near k hz
  obtain ⟨e0, e1, e2⟩ := planeToTriangle_lensPoint k z
  have h3 : 0 < planeToTriangle (lensPoint k z) (k + 2) := by
    rw [e2, lensHeight]
    have := abs_pos.2 h
    have := (sq_lt_one_iff_abs_lt_one _).2 hz.2
    have : 0 < 1 - z.re ^ 2 := by linarith
    positivity
  rw [mem_stdTriangleInterior_iff, forall_fin_three k]
  exact ⟨h3.trans h1, h3.trans h2, h3⟩

/-- Half discs over different sides are disjoint, up to the vertices. -/
theorem eq_of_lensPoint_eq {k l : Fin 3} {z w : ℂ} (hz : z ∈ lensDomain) (hw : w ∈ lensDomain)
    (h : lensPoint k z = lensPoint l w) : k = l ∧ z.re = w.re ∧ |z.im| = |w.im| := by
  have hkl : k = l := by
    obtain ⟨h1, h2⟩ := lensPoint_near k hz
    obtain ⟨h3, h4⟩ := lensPoint_near l hw
    rw [h] at h1 h2
    fin_cases k <;> fin_cases l <;>
      first | rfl | exact absurd h1 h4.not_gt | exact absurd h2 h3.not_gt
  subst hkl
  obtain ⟨e0, e1, e2⟩ := planeToTriangle_lensPoint k z
  obtain ⟨e0', e1', e2'⟩ := planeToTriangle_lensPoint k w
  have hh : lensHeight z = lensHeight w := by rw [← e2, ← e2', h]
  have h1 : lensHeight z ≤ 1 / 8 := by nlinarith [sq_nonneg z.re, (lensHeight_le hz.1).2.1]
  have hre : z.re = w.re := by
    have : (1 - lensHeight z) * ((1 + z.re) / 2) = (1 - lensHeight z) * ((1 + w.re) / 2) := by
      rw [← e1, h, e1', hh]
    have := mul_left_cancel₀ (by linarith : (1 - lensHeight z) ≠ 0) this
    linarith
  refine ⟨rfl, hre, ?_⟩
  have h2 : 0 < 1 - z.re ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one _).2 hz.2]
  rw [lensHeight, lensHeight, ← hre] at hh
  have : (1 - z.re ^ 2) * |z.im| = (1 - z.re ^ 2) * |w.im| := by linarith
  exact mul_left_cancel₀ h2.ne' this

/-! ### The disc on the surface -/

variable {M : Canon.MarkedSurface} {F E : Type*} (T : Surface.IdealTriangulation M.punctured F E)

/-- The half disc over a side of a face. -/
def halfLens (P : F × Fin 3) (z : ℂ) : M.carrier := T.markedFace P.1 (lensPoint P.2 z)

/-- A half disc is continuous. -/
theorem continuousOn_halfLens (P : F × Fin 3) : ContinuousOn (halfLens T P) (closedBall 0 1) :=
  (T.continuousOn_markedFace P.1).comp (continuous_lensPoint P.2).continuousOn
    fun _ => lensPoint_mem P.2

/-- Away from the ends of the diameter the half disc lies in the punctured surface. -/
theorem halfLens_eq (P : F × Fin 3) {z : ℂ} (hz : z ∈ lensDomain) :
    halfLens T P z = (T.faceMap P.1 ⟨_, lensPoint_ideal P.2 hz⟩ : M.carrier) :=
  T.markedFace_of_mem P.1 _

variable {T} {P Q : F × Fin 3}

/-- On the diameter the half discs over two glued sides agree. -/
theorem halfLens_glued (hne : P ≠ Q) (hs : T.side P.1 P.2 = T.side Q.1 Q.2) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (h : z.im = 0) : halfLens T P z = halfLens T Q (-z) := by
  have hc : Continuous fun x : ℝ => (x : ℂ) := Complex.continuous_ofReal
  have hm : MapsTo (fun x : ℝ => (x : ℂ)) (Icc (-1) 1) (closedBall 0 1) := fun x hx => by
    simpa [abs_le] using hx
  have key : EqOn (fun x : ℝ => halfLens T P x) (fun x : ℝ => halfLens T Q (-(x : ℂ)))
      (Ioo (-1) 1) := fun x hx => by
    have h1 : (x : ℂ) ∈ lensDomain := ⟨hm (Ioo_subset_Icc_self hx), by simpa [abs_lt] using hx⟩
    have h2 : -(x : ℂ) ∈ lensDomain := ⟨by simpa using h1.1, by simpa using h1.2⟩
    show halfLens T P x = halfLens T Q (-(x : ℂ))
    rw [halfLens_eq T P h1, halfLens_eq T Q h2]
    refine congrArg Subtype.val (T.faceMap_eq_faceMap_iff.2 (.inr ⟨P.2, Q.2, hne, hs, ?_⟩))
    obtain ⟨e0, e1, e2⟩ := planeToTriangle_lensPoint P.2 (x : ℂ)
    obtain ⟨e0', e1', e2'⟩ := planeToTriangle_lensPoint Q.2 (-(x : ℂ))
    simp only [e0, e1, e2, e0', e1', e2']
    simp [lensHeight, sub_eq_add_neg]
  have := key.of_subset_closure ((continuousOn_halfLens T P).comp hc.continuousOn hm)
    ((continuousOn_halfLens T Q).comp hc.neg.continuousOn fun x hx => by simpa using hm hx)
    Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num)])
  have hx : (z.re : ℂ) = z := Complex.ext rfl h.symm
  have := this (x := z.re)
    (abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)))
  simpa only [hx] using this

variable (T P Q) in
/-- The closed disc about an edge with the sides `P` and `Q`. -/
def lens (z : ℂ) : M.carrier := if 0 ≤ z.im then halfLens T P z else halfLens T Q (-z)

/-- The lower half of the disc, its diameter included. -/
theorem lens_of_nonpos (hne : P ≠ Q) (hs : T.side P.1 P.2 = T.side Q.1 Q.2) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (h : z.im ≤ 0) : lens T P Q z = halfLens T Q (-z) := by
  rcases h.eq_or_lt with h | h
  · rw [lens, if_pos h.ge, halfLens_glued hne hs hz h]
  · rw [lens, if_neg h.not_ge]

/-- The disc is continuous. -/
theorem continuousOn_lens (hne : P ≠ Q) (hs : T.side P.1 P.2 = T.side Q.1 Q.2) :
    ContinuousOn (lens T P Q) (closedBall 0 1) := by
  have h : closedBall (0 : ℂ) 1 =
      closedBall 0 1 ∩ {z | 0 ≤ z.im} ∪ closedBall 0 1 ∩ {z | z.im ≤ 0} := by
    rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
    exact fun z _ => le_total 0 z.im
  rw [h]
  refine ContinuousOn.union_of_isClosed
    (((continuousOn_halfLens T P).mono inter_subset_left).congr fun z hz => if_pos hz.2)
    (((continuousOn_halfLens T Q).comp continuous_neg.continuousOn fun z hz => by
      simpa using hz.1).congr fun z hz => lens_of_nonpos hne hs hz.1 hz.2)
    (isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im))
    (isClosed_closedBall.inter (isClosed_le Complex.continuous_im continuous_const))

/-- A point of the disc is a point of one of the half discs. -/
theorem exists_halfLens {z : ℂ} (hz : z ∈ lensDomain) :
    ∃ R w, w ∈ lensDomain ∧ lens T P Q z = halfLens T R w ∧
      (R = P ∧ w = z ∧ 0 ≤ z.im ∨ R = Q ∧ w = -z ∧ z.im < 0) := by
  by_cases h : 0 ≤ z.im
  · exact ⟨P, z, hz, if_pos h, .inl ⟨rfl, rfl, h⟩⟩
  · exact ⟨Q, -z, ⟨by simpa using hz.1, by simpa using hz.2⟩, if_neg h,
      .inr ⟨rfl, rfl, not_le.1 h⟩⟩

/-- The disc is embedded away from the ends of its diameter. -/
theorem injOn_lens (hne : P ≠ Q) (hs : T.side P.1 P.2 = T.side Q.1 Q.2) :
    InjOn (lens T P Q) lensDomain := by
  have key : ∀ z ∈ lensDomain, ∀ w ∈ lensDomain, z.im ≠ 0 → lens T P Q z = lens T P Q w →
      z = w := by
    intro z hz w hw hzi h
    obtain ⟨R, z', hz', ez, hR⟩ := exists_halfLens (T := T) (P := P) (Q := Q) hz
    obtain ⟨R', w', hw', ew, hR'⟩ := exists_halfLens (T := T) (P := P) (Q := Q) hw
    rw [ez, ew] at h
    have hzi' : z'.im ≠ 0 := by
      rcases hR with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      exacts [hzi, by simpa using hzi]
    obtain ⟨h1, h2⟩ := T.eq_of_markedFace_eq (lensPoint_interior R.2 hz' hzi')
      (lensPoint_ideal R'.2 hw') h
    obtain ⟨h3, h4, h5⟩ := eq_of_lensPoint_eq hz' hw' h2
    have hRR : R = R' := Prod.ext h1 h3
    rcases hR with ⟨rfl, rfl, h6⟩ | ⟨rfl, rfl, h6⟩ <;>
      rcases hR' with ⟨h7, rfl, h8⟩ | ⟨h7, rfl, h8⟩
    · exact Complex.ext h4 (by rwa [abs_of_nonneg h6, abs_of_nonneg h8] at h5)
    · exact absurd (hRR.trans h7) hne
    · exact absurd (hRR.trans h7).symm hne
    · simp only [Complex.neg_re, neg_inj, Complex.neg_im, abs_neg] at h4 h5
      exact Complex.ext h4 (by rw [abs_of_neg h6, abs_of_neg h8] at h5; exact neg_injective h5)
  intro z hz w hw h
  by_cases hzi : z.im = 0
  · by_cases hwi : w.im = 0
    · rw [lens, if_pos hzi.ge, lens, if_pos hwi.ge] at h
      have hp : ∀ z : ℂ, z ∈ lensDomain → z.im = 0 →
          lensPoint P.2 z = planeSide P.2 ((1 + z.re) / 2) ∧
            lensPoint P.2 z ∈ Canon.stdTriangleSide P.2 := fun z hz hzi => by
        have h1 : lensPoint P.2 z = planeSide P.2 ((1 + z.re) / 2) := by
          simp [lensPoint, lensHeight, hzi]
        have h2 := abs_lt.1 hz.2
        exact ⟨h1, h1 ▸ image_planeSide P.2 ▸ mem_image_of_mem _ ⟨by linarith, by linarith⟩⟩
      have h1 := T.injOn_markedFace_side P.1 P.2 (hp z hz hzi).2 (hp w hw hwi).2 h
      have h2 := eq_of_lensPoint_eq hz hw h1
      exact Complex.ext h2.2.1 (hzi.trans hwi.symm)
    · exact (key w hw z hz hwi h.symm).symm
  · exact key z hz w hw hzi h

/-- The disc meets only the edge which is its diameter. -/
theorem eq_of_lens_mem_edgeSet (hne : P ≠ Q) (hs : T.side P.1 P.2 = T.side Q.1 Q.2) {z : ℂ}
    (hz : z ∈ lensDomain) {e : E} {x : M.punctured} (hx : x ∈ T.edgeSet e)
    (h : lens T P Q z = x) : e = T.side P.1 P.2 := by
  obtain ⟨R, z', hz', ez, hR⟩ := exists_halfLens (T := T) (P := P) (Q := Q) hz
  rw [ez, halfLens_eq T R hz'] at h
  replace h := Subtype.val_injective h
  have hRs : T.side R.1 R.2 = T.side P.1 P.2 := by
    rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [rfl, hs.symm]
  by_cases hzi : z'.im = 0
  · have h1 : T.faceMap R.1 ⟨_, lensPoint_ideal R.2 hz'⟩ ∈ T.edgeSet (T.side R.1 R.2) :=
      T.faceMap_mem_edgeSet (by
        show planeToTriangle (lensPoint R.2 z') (R.2 + 2) = 0
        rw [(planeToTriangle_lensPoint R.2 z').2.2, lensHeight, hzi]
        simp)
    by_contra hne'
    exact disjoint_left.1 (T.edgeSet_disjoint hne') hx (h ▸ hRs ▸ h1)
  · exact absurd (h ▸ hx) (T.faceMap_notMem_edgeSet_of_pos
      (mem_stdTriangleInterior_iff.1 (lensPoint_interior R.2 hz' hzi)) e)

/-- The open disc and its diameter have no end of the diameter. -/
theorem ball_subset_lensDomain : ball (0 : ℂ) 1 ⊆ lensDomain := fun z hz =>
  ⟨ball_subset_closedBall hz, (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)⟩

/-- Away from the ends of the diameter the disc has no marked point. -/
theorem lens_notMem_marked {z : ℂ} (hz : z ∈ lensDomain) : lens T P Q z ∉ M.marked := by
  obtain ⟨R, z', hz', ez, -⟩ := exists_halfLens (T := T) (P := P) (Q := Q) hz
  rw [ez, halfLens_eq T R hz']
  exact (T.faceMap _ _).2

/-- The ends of the diameter. -/
theorem eq_of_notMem_lensDomain {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h : z ∉ lensDomain) :
    z ∈ sphere (0 : ℂ) 1 ∧ (z = 1 ∨ z = -1) := by
  have h1 := mem_closedBall_zero_iff.1 hz
  have h2 : 1 ≤ |z.re| := not_lt.1 fun hn => h ⟨hz, hn⟩
  have h3 := Complex.abs_re_le_norm z
  have h4 : ‖z‖ = 1 := le_antisymm h1 (h2.trans h3)
  have h5 : |z.re| = 1 := le_antisymm (h3.trans h1) h2
  have h6 : z.im = 0 := by
    have := Complex.sq_norm z
    rw [h4, Complex.normSq_apply, ← abs_mul_abs_self z.re, h5] at this
    nlinarith [mul_self_nonneg z.im]
  exact ⟨mem_sphere_zero_iff_norm.2 h4, ((abs_eq zero_le_one).1 h5).imp
    (fun h => Complex.ext h h6) fun h => Complex.ext h (by simpa using h6)⟩

/-- The ends of the diameter are marked points. -/
theorem lens_mem_marked {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h : z ∉ lensDomain) :
    lens T P Q z ∈ M.marked := by
  obtain ⟨h0, rfl | rfl⟩ := eq_of_notMem_lensDomain hz h
  · have h1 : lensPoint P.2 1 = Canon.stdTriangleVertex (P.2 + 1) := by
      simp [lensPoint, lensHeight, planeSide]
    rw [lens, if_pos (by simp), halfLens, h1, T.markedFace_vertex]
    exact T.markedCorner_mem _
  · have h1 : lensPoint P.2 (-1) = Canon.stdTriangleVertex P.2 := by
      simp [lensPoint, lensHeight, planeSide]
    rw [lens, if_pos (by simp), halfLens, h1, T.markedFace_vertex]
    exact T.markedCorner_mem _

/-- The open disc lies in the interior of the surface. -/
theorem mapsTo_lens (hne : P ≠ Q) (hs : T.side P.1 P.2 = T.side Q.1 Q.2) :
    MapsTo (lens T P Q) (ball 0 1) ((𝓡∂ 2).interior M.carrier) := by
  intro z hz
  have hz' := ball_subset_lensDomain hz
  by_contra h
  have hb : lens T P Q z ∈ (𝓡∂ 2).boundary M.carrier := by
    rwa [← ModelWithCorners.compl_interior]
  obtain ⟨e, he, hx⟩ := (T.coe_mem_boundary_iff ⟨lens T P Q z, lens_notMem_marked hz'⟩).1 hb
  obtain rfl := eq_of_lens_mem_edgeSet hne hs hz' hx rfl
  exact hne (he.unique rfl hs.symm)

variable (T P Q) in
/-- The closed disc about an edge that is two sides, as a polygon on the marked surface. -/
def lensChart (hne : P ≠ Q) (hs : T.side P.1 P.2 = T.side Q.1 Q.2) : Canon.PolygonChart M where
  toFun := lens T P Q
  continuousOn := continuousOn_lens hne hs
  injOn := (injOn_lens hne hs).mono ball_subset_lensDomain
  isOpen_image := by
    obtain ⟨τ, -, -, -, hτ, hd⟩ := Canon.exists_disc_reparametrisation
      ((continuousOn_lens hne hs).mono ball_subset_closedBall)
      ((injOn_lens hne hs).mono ball_subset_lensDomain) (mapsTo_lens hne hs)
    rw [← hτ.image_eq, ← image_comp]
    exact IsLocalDiffeomorphOn.isOpen_image (fun z => hd z z.2) isOpen_ball subset_rfl
  sphere_notMem := by
    rintro z hz ⟨w, hw, h⟩
    by_cases hz' : z ∈ lensDomain
    · have := injOn_lens hne hs (ball_subset_lensDomain hw) hz' h
      subst this
      exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hz)
    · exact lens_notMem_marked (ball_subset_lensDomain hw)
        (h ▸ lens_mem_marked (sphere_subset_closedBall hz) hz')
  marked_notMem := by
    rintro _ hp ⟨w, hw, rfl⟩
    exact lens_notMem_marked (ball_subset_lensDomain hw) hp
  finite_corners := (toFinite {1, -1}).subset fun z hz =>
    (eq_of_notMem_lensDomain (sphere_subset_closedBall hz.1) fun h => lens_notMem_marked h hz.2).2

/-- The diameter of the disc is the edge. -/
theorem image_lens :
    (fun s : ℝ => lens T P Q ((2 * s - 1 : ℝ) : ℂ)) '' Ioo 0 1 =
      Subtype.val '' T.edgeSet (T.side P.1 P.2) := by
  rw [← T.markedFace_image_side, ← image_planeSide, image_image]
  refine image_congr fun s _ => ?_
  rw [lens, if_pos (by simp), halfLens]
  congr 1
  simp only [lensPoint, lensHeight, Complex.ofReal_im, Complex.ofReal_re]
  simp

end Published2.Links.IdealTriangulation

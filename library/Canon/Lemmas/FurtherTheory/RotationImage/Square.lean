/-
The disc with four special points, cut along a diagonal.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.TopManifold.Boundary
import Canon.Lemmas.FockGoncharov.DualFlag
import Canon.Lemmas.FockGoncharov.PunctureMonodromy
import Canon.Lemmas.FockGoncharov.Atlas.CornerFlag
import Canon.Lemmas.FockGoncharov.ConstantSystem
import Canon.Lemmas.FockGoncharov.TriangleDiscSystem
import Canon.Lemmas.Topology.CubeBall
import Mathlib.Tactic

/-!
# The square with its four corners

The closed square `[-1, 1]²`, a closed disc, with its four corners as special points, numbered
counterclockwise from `(1, 1)`, is cut by the diagonal from the corner `0` to the corner `2` into
two triangles.  A quarter turn carries this triangulation to the one with the other diagonal.

## Main definitions and statements

* `FurtherTheory.Square.triangulation`, `FurtherTheory.Square.otherDiagonal`: the triangulations.
* `FurtherTheory.Square.quarterTurn`: the clockwise quarter turn.
* `FurtherTheory.Square.system`: trivial transport with given flags at the corners.
* `FurtherTheory.Square.shearedSystem`: transport by the shear by the change of the first
  coordinate, with the line fixed by all shears at the corners.
* `FurtherTheory.Square.corner_mem_boundary`: the corners are special points.
-/

open Filter Topology Set Surface FockGoncharov HigherTeichmuller
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Square

universe v

/-- The closed square. -/
abbrev Space : Type :=
  Metric.closedBall (0 : Fin 2 → ℝ) 1

/-- A point of the square by its coordinates. -/
theorem mem_space {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (![a, b] : Fin 2 → ℝ) ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> simpa [Real.norm_eq_abs]

/-- The coordinates of a point of the square are at most `1` in size. -/
theorem abs_le_one (v : Space) (i : Fin 2) : |(v : Fin 2 → ℝ) i| ≤ 1 :=
  (norm_le_pi_norm (v : Fin 2 → ℝ) i).trans (mem_closedBall_zero_iff.1 v.2)

/-- The square as the round disc, ray by ray. -/
def toDisc : Space ≃ₜ TriangleDisc.Space where
  toFun v := ⟨WithLp.toLp 2 (Canon.CubeBall.cubeToBall v.1), by
    rw [mem_closedBall_zero_iff, Canon.CubeBall.norm_toLp_cubeToBall]
    exact mem_closedBall_zero_iff.1 v.2⟩
  invFun w := ⟨Canon.CubeBall.ballToCube (WithLp.ofLp w.1), by
    rw [mem_closedBall_zero_iff, Canon.CubeBall.norm_ballToCube]
    exact mem_closedBall_zero_iff.1 w.2⟩
  left_inv v := Subtype.ext (Canon.CubeBall.ballToCube_cubeToBall _)
  right_inv w := Subtype.ext (by simp [Canon.CubeBall.cubeToBall_ballToCube])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_toLp 2 _).comp
      (Canon.CubeBall.continuous_cubeToBall.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Canon.CubeBall.continuous_ballToCube.comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

/-- A point with a coordinate of size `1` is on the boundary. -/
theorem mem_boundary_of_abs_eq_one (v : Space) {i : Fin 2} (h : |(v : Fin 2 → ℝ) i| = 1) :
    v ∈ TopManifold.boundary 2 Space := by
  rw [← TopManifold.preimage_boundary toDisc, Set.mem_preimage, TopManifold.boundary_closedBall]
  rw [Set.mem_ofPred_eq]
  show ‖WithLp.toLp 2 (Canon.CubeBall.cubeToBall v.1)‖ = 1
  rw [Canon.CubeBall.norm_toLp_cubeToBall]
  exact le_antisymm (mem_closedBall_zero_iff.1 v.2)
    (h.symm.trans_le (norm_le_pi_norm (v : Fin 2 → ℝ) i))

/-- The corners, counterclockwise from `(1, 1)`. -/
def corner : Fin 4 → Space :=
  ![⟨![1, 1], mem_space (by simp) (by simp)⟩, ⟨![-1, 1], mem_space (by simp) (by simp)⟩,
    ⟨![-1, -1], mem_space (by simp) (by simp)⟩, ⟨![1, -1], mem_space (by simp) (by simp)⟩]

/-- The four corners are different points. -/
theorem corner_injective : Function.Injective corner := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (
    simp [corner, Subtype.ext_iff, funext_iff, Fin.forall_fin_two] at h; norm_num at h)

/-- The four special points. -/
def corners : Finset Space :=
  Finset.univ.map ⟨corner, corner_injective⟩

/-- Every corner is one of the marked points. -/
theorem corner_mem (i : Fin 4) : corner i ∈ corners :=
  Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩

/-- The number of a special point. -/
def cornerIndex (p : corners) : Fin 4 :=
  (Finset.mem_map.1 p.2).choose

/-- The index of the corner `i` is `i`. -/
theorem cornerIndex_corner (i : Fin 4) : cornerIndex ⟨corner i, corner_mem i⟩ = i :=
  corner_injective (Finset.mem_map.1 (corner_mem i)).choose_spec.2

/-- A marked point is the corner with its index. -/
theorem eq_corner (p : corners) : p = ⟨corner (cornerIndex p), corner_mem _⟩ :=
  Subtype.ext (Finset.mem_map.1 p.2).choose_spec.2.symm

/-- The special points are on the boundary. -/
theorem corner_mem_boundary (p : corners) : (p : Space) ∈ TopManifold.boundary 2 Space := by
  rw [eq_corner p]
  refine mem_boundary_of_abs_eq_one _ (i := 0) ?_
  generalize cornerIndex p = i
  fin_cases i <;> simp [corner]

/-- The sign of a face: the second is the first turned by a half turn. -/
def sign (f : Fin 2) : ℝ :=
  if f = 0 then 1 else -1

/-- Both signs have absolute value one. -/
theorem abs_sign (f : Fin 2) : |sign f| = 1 := by
  fin_cases f <;> simp [sign]

/-- The affine face maps. -/
def face (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : Space :=
  ⟨![sign f * (2 * x.1 0 - 1), sign f * (1 - 2 * x.1 2)], by
    have h0 := x.2.1 0
    have h1 := x.2.1 1
    have h2 := x.2.1 2
    have hs : x.1 0 + x.1 1 + x.1 2 = 1 := Fin.sum_univ_three x.1 ▸ x.2.2
    refine mem_space ?_ ?_ <;> rw [abs_mul, abs_sign, one_mul, abs_le] <;> constructor <;>
      linarith⟩

/-- The maps of the closed triangles are continuous. -/
theorem continuous_face (f : Fin 2) : Continuous (face f) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hc : ∀ j : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  fin_cases i
  · exact continuous_const.mul ((continuous_const.mul (hc 0)).sub continuous_const)
  · exact continuous_const.mul (continuous_const.sub (continuous_const.mul (hc 2)))

/-- The sides: the edge `4` is the diagonal, the edge `j` runs from the corner `j` to the next. -/
def side : Fin 2 → Fin 3 → Fin 5 :=
  ![![0, 1, 4], ![2, 3, 4]]

/-- The corners of the faces. -/
def vertex : Fin 2 → Fin 3 → Fin 4 :=
  ![![0, 1, 2], ![2, 3, 0]]

/-- The vertices of the triangles are the corners. -/
theorem face_vertex (f : Fin 2) (i : Fin 3) :
    face f ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ = corner (vertex f i) := by
  refine Subtype.ext (funext fun j => ?_)
  fin_cases f <;> fin_cases i <;> fin_cases j <;>
    simp +decide [face, sign, corner, vertex] <;> norm_num

/-- Only the vertices of a triangle go to corners. -/
theorem face_mem_corners_iff (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    face f x ∈ (corners : Set Space) ↔ ∃ i, x.1 i = 1 := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs : x.1 0 + x.1 1 + x.1 2 = 1 := Fin.sum_univ_three x.1 ▸ x.2.2
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 (Finset.mem_coe.1 h)
    have e0 := congrArg (fun v : Space => |(v : Fin 2 → ℝ) 0|) hj
    have e1 := congrArg (fun v : Space => |(v : Fin 2 → ℝ) 1|) hj
    have a0 : |2 * x.1 0 - 1| = 1 := by
      fin_cases f <;> fin_cases j <;> simp [face, sign, corner, abs_sub_comm] at e0 ⊢ <;>
        linarith
    have a1 : |1 - 2 * x.1 2| = 1 := by
      fin_cases f <;> fin_cases j <;> simp [face, sign, corner, abs_sub_comm] at e1 ⊢ <;>
        linarith
    rcases eq_or_eq_neg_of_abs_eq a0 with e | e
    · exact ⟨0, by linarith⟩
    rcases eq_or_eq_neg_of_abs_eq a1 with e' | e'
    · exact ⟨1, by linarith⟩
    · exact ⟨2, by linarith⟩
  · rintro ⟨i, hi⟩
    have hx : x = ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ := Subtype.ext (funext fun j => by
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith)
    rw [hx, face_vertex]
    exact Finset.mem_coe.2 (corner_mem _)

/-- The two triangles cover the square. -/
theorem exists_face_eq (v : Space) : ∃ f x, face f x = v := by
  set a := (v : Fin 2 → ℝ) 0 with ha'
  set b := (v : Fin 2 → ℝ) 1 with hb'
  have ha := abs_le.1 (abs_le_one v 0)
  have hb := abs_le.1 (abs_le_one v 1)
  have mk : ∀ f : Fin 2, 0 ≤ sign f * (b - a) → ∃ x, face f x = v := fun f h => by
    have hf : sign f * sign f = 1 := by rw [← abs_mul_abs_self, abs_sign, one_mul]
    refine ⟨⟨![(sign f * a + 1) / 2, sign f * (b - a) / 2, (1 - sign f * b) / 2], fun i => ?_,
      ?_⟩, Subtype.ext (funext fun i => ?_)⟩
    · fin_cases f <;> fin_cases i <;> simp [sign] at h ⊢ <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · fin_cases i
      · show sign f * (2 * ((sign f * a + 1) / 2) - 1) = a
        linear_combination a * hf
      · show sign f * (1 - 2 * ((1 - sign f * b) / 2)) = b
        linear_combination b * hf
  rcases le_total a b with h | h
  · exact ⟨0, mk 0 (by simp [sign]; linarith)⟩
  · exact ⟨1, mk 1 (by simp [sign]; linarith)⟩

/-- The triangles meet only along the diagonal, where their sides are glued. -/
theorem face_eq_iff (p q : (_ : Fin 2) × idealTriangle) :
    face p.1 (toSimplex p.2) = face q.1 (toSimplex q.2) ↔ p = q ∨ SideGlued side p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  have hx0 := idealTriangle_nonneg x.2
  have hy0 := idealTriangle_nonneg y.2
  have hx := idealTriangle_sum x.2 0
  have hy := idealTriangle_sum y.2 0
  simp only [zero_add] at hx hy
  constructor
  · intro h
    have e0 := congrArg (fun v : Space => (v : Fin 2 → ℝ) 0) h
    have e1 := congrArg (fun v : Space => (v : Fin 2 → ℝ) 1) h
    by_cases hfg : f = g
    · subst hfg
      have hne : sign f ≠ 0 := fun e => by simpa [e] using abs_sign f
      simp only [face, toSimplex, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_eq_mul_left_iff, hne, or_false] at e0 e1
      refine Or.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
      refine fin3_ext_cyclic 0 ?_ ?_ ?_ <;> simp only [zero_add] <;> linarith
    · have hsum : sign f = -sign g := by
        fin_cases f <;> fin_cases g <;> simp [sign] at hfg ⊢
      have hne : sign g ≠ 0 := fun e => by simpa [e] using abs_sign g
      simp only [face, toSimplex, Matrix.cons_val_zero, Matrix.cons_val_one, hsum, neg_mul,
        ← mul_neg, mul_eq_mul_left_iff, hne, or_false] at e0 e1
      have b1 := hx0 1
      have b2 := hy0 1
      refine Or.inr ⟨2, 2, by simp [hfg], ?_, ?_, ?_, ?_, ?_⟩
      · fin_cases f <;> fin_cases g <;> simp [side] at hfg ⊢
      all_goals simp only [show (2 : Fin 3) + 2 = 1 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
      all_goals linarith
  · rintro (h | ⟨k, l, hne, hs, hk, hl, h1, h2⟩)
    · rw [h]
    · have hkl : f ≠ g ∧ k = 2 ∧ l = 2 := by
        revert hne hs
        fin_cases f <;> fin_cases g <;> fin_cases k <;> fin_cases l <;> simp [side]
      obtain ⟨hfg, rfl, rfl⟩ := hkl
      simp only [show (2 : Fin 3) + 2 = 1 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
        at hk hl h1 h2
      have hsum : sign f = -sign g := by
        fin_cases f <;> fin_cases g <;> simp [sign] at hfg ⊢
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i
      · show sign f * (2 * x.1 0 - 1) = sign g * (2 * y.1 0 - 1)
        rw [hsum, show y.1 0 = 1 - x.1 0 by linarith]
        ring
      · show sign f * (1 - 2 * x.1 2) = sign g * (1 - 2 * y.1 2)
        rw [hsum, show y.1 2 = 1 - x.1 2 by linarith]
        ring

/-- The square less its corners as two triangles on either side of a diagonal. -/
def triangulation : IdealTriangulation ↥((corners : Set Space)ᶜ) (Fin 2) (Fin 5) :=
  IdealTriangulation.ofClosed (corners : Set Space) side
    (fun e => by revert e; decide) (by intro p q r; revert p q r; decide)
    face continuous_face (fun y _ => exists_face_eq y) face_mem_corners_iff face_eq_iff

/-- The corner `i` of the face `f` goes to the special point `vertex f i`. -/
theorem tendsto_corner (f : Fin 2) (i : Fin 3) :
    Tendsto (fun z => (triangulation.faceMap f z : Space))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (corner (vertex f i))) := by
  have ht : Tendsto (fun z : idealTriangle => toSimplex z)
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)))
      (𝓝 ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩) := by
    rw [IsInducing.subtypeVal.nhds_eq_comap, tendsto_comap_iff]
    exact tendsto_comap
  rw [← face_vertex]
  exact ((continuous_face f).tendsto _).comp ht

/-- The four boundary sides. -/
theorem isBoundaryEdge_iff (f : Fin 2) (k : Fin 3) :
    triangulation.IsBoundaryEdge (triangulation.side f k) ↔ k ≠ 2 := by
  show (∃! q : Fin 2 × Fin 3, side q.1 q.2 = side f k) ↔ k ≠ 2
  revert f k
  unfold ExistsUnique
  decide

/-- The clockwise quarter turn. -/
def quarterTurn : Space ≃ₜ Space where
  toFun v := ⟨![(v : Fin 2 → ℝ) 1, -(v : Fin 2 → ℝ) 0],
    mem_space (abs_le_one v 1) (by rw [abs_neg]; exact abs_le_one v 0)⟩
  invFun v := ⟨![-(v : Fin 2 → ℝ) 1, (v : Fin 2 → ℝ) 0],
    mem_space (by rw [abs_neg]; exact abs_le_one v 1) (abs_le_one v 0)⟩
  left_inv v := Subtype.ext (funext fun i => by fin_cases i <;> simp)
  right_inv v := Subtype.ext (funext fun i => by fin_cases i <;> simp)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => by
    fin_cases i
    · exact (continuous_apply 1).comp continuous_subtype_val
    · exact ((continuous_apply 0).comp continuous_subtype_val).neg) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
    fin_cases i
    · exact ((continuous_apply 1).comp continuous_subtype_val).neg
    · exact (continuous_apply 0).comp continuous_subtype_val) _

/-- Each special point goes to the next one clockwise. -/
theorem quarterTurn_corner (i : Fin 4) : quarterTurn (corner i) = corner (i - 1) := by
  refine Subtype.ext (funext fun j => ?_)
  fin_cases i <;> fin_cases j <;> simp [quarterTurn, corner]

/-- The inverse quarter turn carries each corner to the one with the next index. -/
theorem quarterTurn_symm_corner (i : Fin 4) : quarterTurn.symm (corner i) = corner (i + 1) :=
  quarterTurn.symm_apply_eq.2 (by rw [quarterTurn_corner, add_sub_cancel_right])

/-- The quarter turn permutes the corners. -/
theorem quarterTurn_mem (v : Space) : quarterTurn v ∈ corners ↔ v ∈ corners := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    rw [← quarterTurn.symm_apply_apply v, ← show corner i = quarterTurn v from hi,
      quarterTurn_symm_corner]
    exact corner_mem _
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h
    show quarterTurn (corner i) ∈ corners
    rw [quarterTurn_corner]
    exact corner_mem _

/-- The inverse quarter turn permutes the corners. -/
theorem quarterTurn_symm_mem (v : Space) : quarterTurn.symm v ∈ corners ↔ v ∈ corners := by
  conv_rhs => rw [← quarterTurn.apply_symm_apply v, quarterTurn_mem]

/-- The triangulation with the other diagonal, from the corner `1` to the corner `3`. -/
def otherDiagonal : IdealTriangulation ↥((corners : Set Space)ᶜ) (Fin 2) (Fin 5) :=
  mappedTriangulation quarterTurn.symm quarterTurn_symm_mem triangulation

/-- The vertices of the triangles on either side of the other diagonal. -/
theorem tendsto_corner_otherDiagonal (f : Fin 2) (i : Fin 3) :
    Tendsto (fun z => (otherDiagonal.faceMap f z : Space))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (corner (vertex f i + 1))) := by
  rw [← quarterTurn_symm_corner]
  exact (quarterTurn.symm.continuous.tendsto _).comp (tendsto_corner f i)

/-- The two triangulations have different diagonals. -/
theorem edgeSet_otherDiagonal_ne : otherDiagonal.edgeSet 4 ≠ triangulation.edgeSet 4 := by
  intro h
  have hz : (![1 / 4, 0, 3 / 4] : Fin 3 → ℝ) ∈ idealTriangle := by
    refine mem_idealTriangle_iff.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> norm_num
    · simp; norm_num
    · fin_cases i <;> norm_num
  have hmem : triangulation.faceMap 0 ⟨_, hz⟩ ∈ triangulation.edgeSet 4 :=
    ⟨0, 2, ⟨_, hz⟩, rfl, rfl, rfl⟩
  rw [← h] at hmem
  obtain ⟨f, k, x, hk, hx, he⟩ := hmem
  have hk2 : k = 2 := by
    change side f k = 4 at hk
    revert hk
    fin_cases f <;> fin_cases k <;> simp [side]
  subst hk2
  have e0 := congrArg (fun v : ↥((corners : Set Space)ᶜ) => ((v : Space) : Fin 2 → ℝ) 0) he
  have e1 := congrArg (fun v : ↥((corners : Set Space)ᶜ) => ((v : Space) : Fin 2 → ℝ) 1) he
  have hs := idealTriangle_sum x.2 0
  simp only [zero_add] at hs
  change -(sign f * (1 - 2 * x.1 2)) = sign 0 * (2 * (1 / 4) - 1) at e0
  change sign f * (2 * x.1 0 - 1) = sign 0 * (1 - 2 * (3 / 4)) at e1
  change x.1 1 = 0 at hx
  fin_cases f <;> norm_num [sign] at e0 e1 <;> linarith

variable {K : Type v} [Field K] {m : ℕ}

/-- Trivial transport with the flags `Φ` at the four special points. -/
def system (Φ : Fin 4 → Flag K m) : FramedLocalSystem K m corners :=
  constantSystem fun p => Φ (cornerIndex p)

/-- The flag of a trivial system at a corner is that of the special point of the corner. -/
theorem cornerFlag_eq_iff {F E : Type*} {T : IdealTriangulation ↥((corners : Set Space)ᶜ) F E}
    (Φ : Fin 4 → Flag K m) {f : F} {i : Fin 3} {j : Fin 4} {y : idealTriangle} {G : Flag K m}
    (hj : Tendsto (fun z => (T.faceMap f z : Space))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (corner j))) :
    IsCornerFlag T (system Φ) f i y G ↔ G = Φ j := by
  have h : IsCornerFlag T (system Φ) f i y (Φ j) :=
    ⟨⟨corner j, corner_mem j⟩, hj, Eventually.of_forall fun z => by
      simp [system, constantSystem, cornerIndex_corner, transport]
      exact (one_smul _ _).symm⟩
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- The flag at a corner of a triangle is the one prescribed at that corner of the square. -/
theorem isCornerFlag_iff (Φ : Fin 4 → Flag K m) (f : Fin 2) (i : Fin 3) (y : idealTriangle)
    (G : Flag K m) : IsCornerFlag triangulation (system Φ) f i y G ↔ G = Φ (vertex f i) :=
  cornerFlag_eq_iff Φ (tendsto_corner f i)

/-- The flags at the corners for the other diagonal. -/
theorem isCornerFlag_otherDiagonal_iff (Φ : Fin 4 → Flag K m) (f : Fin 2) (i : Fin 3)
    (y : idealTriangle) (G : Flag K m) :
    IsCornerFlag otherDiagonal (system Φ) f i y G ↔ G = Φ (vertex f i + 1) :=
  cornerFlag_eq_iff Φ (tendsto_corner_otherDiagonal f i)

/-- The boundary is connected. -/
theorem connectedComponentIn_boundary {x : Space} (hx : x ∈ TopManifold.boundary 2 Space) :
    connectedComponentIn (TopManifold.boundary 2 Space) x = TopManifold.boundary 2 Space := by
  refine IsPreconnected.connectedComponentIn ?_ hx
  rw [← TopManifold.preimage_boundary toDisc, TopManifold.boundary_closedBall]
  have hS : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _
        zero_le_one).isConnected.isPreconnected
  refine toDisc.isPreconnected_preimage.2 ((IsInducing.subtypeVal.isPreconnected_image).1 ?_)
  refine (congrArg IsPreconnected ?_).mpr hS
  ext w
  simp only [mem_sphere_zero_iff_norm, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun h => ⟨⟨w, by simp [h]⟩, h, rfl⟩⟩

/-- The middle of a boundary side is a boundary point. -/
theorem mid_mem_boundary {f : Fin 2} {k : Fin 3}
    (hb : triangulation.IsBoundaryEdge (triangulation.side f k)) :
    (triangulation.faceMap f (triangleMid k) : Space) ∈ TopManifold.boundary 2 Space := by
  have hne := (isBoundaryEdge_iff f k).1 hb
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · refine mem_boundary_of_abs_eq_one _ (i := 1) ?_
    show |sign f * (1 - 2 * sideAt 0 (1 / 2) 2)| = 1
    rw [abs_mul, abs_sign, sideAt]
    simp
  · refine mem_boundary_of_abs_eq_one _ (i := 0) ?_
    show |sign f * (2 * sideAt 1 (1 / 2) 0 - 1)| = 1
    rw [abs_mul, abs_sign, sideAt]
    simp

/-- The system pushed forward by the quarter turn has the shifted flags. -/
theorem pushforward_quarterTurn (Φ : Fin 4 → Flag K m) :
    (system Φ).pushforward quarterTurn quarterTurn_mem = system fun j => Φ (j + 1) := by
  have hflag : ((system Φ).pushforward quarterTurn quarterTurn_mem).flag =
      (system fun j => Φ (j + 1)).flag := funext fun p => funext fun z => by
    obtain ⟨i, rfl⟩ : ∃ i, p = ⟨corner i, corner_mem i⟩ := ⟨_, eq_corner p⟩
    simp only [FramedLocalSystem.pushforward, system, constantSystem, quarterTurn_symm_corner,
      cornerIndex_corner]
  have hsys : ((system Φ).pushforward quarterTurn quarterTurn_mem).localSystem =
      (system fun j => Φ (j + 1)).localSystem := rfl
  revert hflag hsys
  generalize (system Φ).pushforward quarterTurn quarterTurn_mem = L
  generalize (system fun j => Φ (j + 1)) = L'
  rintro hflag hsys
  cases L; cases L'; cases hflag; cases hsys; rfl

/-- The exponential of the first coordinate. -/
def expCoord : C(↥((corners : Set Space)ᶜ), ↥((UnipotentPuncture.origin : Set ℂ)ᶜ)) :=
  ⟨fun z => ⟨Complex.exp (((z : Space) : Fin 2 → ℝ) 0 : ℂ), by simp [Complex.exp_ne_zero]⟩,
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp ((continuous_apply 0).comp
      (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk
      fun _ => by simp [Complex.exp_ne_zero]⟩

/-- The transport along a path is the shear by the change of the first coordinate; all shears fix
the line of the standard flag. -/
def shearedSystem : FramedLocalSystem ℂ 2 corners where
  localSystem := CategoryTheory.Functor.comp (FundamentalGroupoid.map expCoord)
    (UnipotentPuncture.windingSystem UnipotentPuncture.shift)
  flag _ _ := (1 : GL (Fin 2) ℂ)
  flag_flat _ := ⟨Set.univ, univ_mem, fun _ _ _ _ =>
    (UnipotentPuncture.shift_smul_standard _).symm⟩

/-- The transport of the sheared system: the shear by the change of the first coordinate. -/
theorem transport_shearedSystem {x y : ↥((corners : Set Space)ᶜ)} (γ : Path x y) :
    transport shearedSystem.localSystem γ = UnipotentPuncture.shift
      (.ofAdd ((((y : Space) : Fin 2 → ℝ) 0 : ℂ) - (((x : Space) : Fin 2 → ℝ) 0 : ℂ))) := by
  show UnipotentPuncture.shift
    (.ofAdd (Complex.pathLogChange Subtype.val (γ.map expCoord.continuous))) = _
  congr 2
  refine (Complex.logChange_eq (ℓ := fun t => (((γ t : Space) : Fin 2 → ℝ) 0 : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_apply 0).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp γ.continuous)))) fun t => rfl).trans ?_
  simp

/-- All corners of the sheared system have the fixed line. -/
theorem isCornerFlag_shearedSystem (f : Fin 2) (i : Fin 3) (y : idealTriangle) :
    IsCornerFlag triangulation shearedSystem f i y ((1 : GL (Fin 2) ℂ) : Flag ℂ 2) :=
  ⟨⟨corner (vertex f i), corner_mem _⟩, tendsto_corner f i, Eventually.of_forall fun z => by
    rw [transport_shearedSystem]
    exact (UnipotentPuncture.shift_smul_standard _).symm⟩

/-- The middle of the square. -/
def centre : Space :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The middle is no boundary point. -/
theorem centre_notMem_boundary : centre ∉ TopManifold.boundary 2 Space := by
  rw [← TopManifold.preimage_boundary toDisc, Set.mem_preimage, TopManifold.boundary_closedBall,
    Set.mem_ofPred_eq]
  show ¬ ‖WithLp.toLp 2 (Canon.CubeBall.cubeToBall (0 : Fin 2 → ℝ))‖ = 1
  rw [Canon.CubeBall.norm_toLp_cubeToBall]
  simp

/-- Four lines of the plane of which one differs from the others. -/
def oneOff : Fin 4 → Flag ℚ 2 := fun j =>
  if j = 0 then ((permGL Fin.revPerm : GL (Fin 2) ℚ) : Flag ℚ 2)
  else ((1 : GL (Fin 2) ℚ) : Flag ℚ 2)

/-- The odd line differs from the three others. -/
theorem oneOff_ne {j : Fin 4} (hj : j ≠ 0) : oneOff j ≠ oneOff 0 := fun h => by
  rw [oneOff, oneOff, if_pos rfl, if_neg hj] at h
  have hb := QuotientGroup.eq.1 h (show id (0 : Fin 2) < id 1 by decide)
  simp [permGL] at hb
  rw [show Fin.revPerm (0 : Fin 2) = id 1 from by decide, Matrix.one_apply_eq] at hb
  exact one_ne_zero hb

end FurtherTheory.Square

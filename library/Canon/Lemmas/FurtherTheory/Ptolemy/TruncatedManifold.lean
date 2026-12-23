/-
A manifold glued from truncated tetrahedra, compared with the space glued from whole tetrahedra.
-/
import Canon.Lemmas.FurtherTheory.Ptolemy.Sliding
import Canon.Lemmas.FurtherTheory.Ptolemy.Truncation
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff

/-!
# Manifolds glued from truncated tetrahedra

Let a manifold be glued from tetrahedra truncated at all corners, the truncation triangles making
its boundary.  Stretching every truncated tetrahedron over the whole one identifies the manifold
with each boundary component collapsed with the space glued from the whole tetrahedra.  For this
identification the map off the vertices, restricted to the truncated tetrahedra, is isotopic to
the gluing of the manifold from them.

## Main definitions and results

* `FurtherTheory.slideGlued`: the glued truncated tetrahedra slid into the glued whole ones.
* `FurtherTheory.exists_isotopy_complementMap`: the isotopy.
-/

noncomputable section

open Set Topology TetrahedralGluing
open scoped Manifold unitInterval

universe u

namespace FurtherTheory

variable (G : TruncatedTetrahedralGluing) (hG : ∀ a k, G.truncated a k)

include hG in
lemma piece_le (p : G.Pieces) (k : Fin 4) : p.2.1 k ≤ 2 / 3 :=
  p.2.2.2 k (hG p.1 k)

include hG in
lemma piece_ne_one (p : G.Pieces) (k : Fin 4) : p.2.1 k ≠ 1 := fun h => by
  linarith [piece_le G hG p k]

include hG in
lemma slide_piece_mem (p : G.Pieces) {r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ 1) :
    slide r p.2.1 ∈ stdSimplex ℝ (Fin 4) :=
  slide_mem p.2.2.1 (piece_ne_one G hG p) h0 fun k => by
    have := piece_le G hG p k
    have := p.2.2.1.1 k
    rcases le_total (2 * p.2.1 k) 1 with h | h <;> nlinarith

/-- The point of a whole tetrahedron to which a point of the truncated one slides. -/
def slidePiece {r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ 1) (p : G.Pieces) :
    Σ _ : G.ι, stdSimplex ℝ (Fin 4) :=
  ⟨p.1, ⟨slide r p.2.1, slide_piece_mem G hG p h0 h1⟩⟩

/-- The glued truncated tetrahedra slid into the space glued from the whole ones. -/
def slideGlued {r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ 1) : G.Glued → G.toTetrahedralGluing.space :=
  Quot.map (slidePiece G hG h0 h1) fun p _ ⟨a, ha, hq, hc⟩ => by
    refine ⟨a, slide_eq_zero ha r, hq, fun c => (slide_comp _ r _ c).symm.trans ?_⟩
    exact congrFun (congrArg (slide r) (funext hc)) c

lemma continuous_slideGlued {r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ 1) :
    Continuous (slideGlued G hG h0 h1) := by
  refine continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t => ?_))
  refine (@continuous_sigmaMk G.ι (fun _ => ↥(stdSimplex ℝ (Fin 4))) _ t).comp
    (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  exact continuous_slide continuous_const
    (fun k => (continuous_apply k).comp continuous_subtype_val)
    (fun x k => piece_ne_one G hG ⟨t, x⟩ k) i

lemma add_le_one {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {i k : Fin 4} (hik : i ≠ k) :
    x i + x k ≤ 1 := by
  have := Finset.sum_le_univ_sum_of_nonneg (s := {i, k}) hx.1
  rwa [Finset.sum_pair hik, hx.2] at this

include hG in
/-- Stretching takes exactly the truncation triangles to the corners. -/
lemma slide_one_eq_one_iff (p : G.Pieces) (i : Fin 4) : slide 1 p.2.1 i = 1 ↔ p.2.1 i = 2 / 3 := by
  have hle := piece_le G hG p
  have h1 := piece_ne_one G hG p
  constructor
  · intro h
    by_contra hne
    have hlt := lt_of_le_of_ne (hle i) hne
    by_cases hs : ∀ k, p.2.1 k ≤ 1 / 2
    · rw [slide_of_le hs] at h
      exact h1 i h
    obtain ⟨k, hk⟩ := not_forall.1 hs
    have hk := not_le.1 hk
    have hc := slide_corner p.2.2.1 hk.le (h1 k) 1
    rcases eq_or_ne i k with rfl | hik
    · linarith
    · have := add_le_one (slide_piece_mem G hG p (r := 1) (by norm_num) le_rfl) hik
      linarith
  · intro h
    rw [slide_corner p.2.2.1 (by rw [h]; norm_num) (h1 i), h]
    norm_num

include hG in
lemma slideGlued_one_mem_iff (p : G.Pieces) :
    slideGlued G hG (r := 1) (by norm_num) le_rfl (Quot.mk _ p) ∈
      G.toTetrahedralGluing.idealVertices ↔ p ∈ G.truncationTriangles :=
  ⟨fun h => let ⟨i, hi⟩ := isCornerPoint_of_mem h
    ⟨i, hG _ i, (slide_one_eq_one_iff G hG p i).1 hi⟩,
  fun ⟨i, _, hi⟩ => mem_idealVertices_of_eq_one _ (i := i) ((slide_one_eq_one_iff G hG p i).2 hi)⟩

/-- Sliding back from the corners leaves the coordinates below any bound that holds for the
largest one. -/
lemma slide_back_le {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h1 : ∀ k, x k ≠ 1) {s : ℝ}
    (h0 : 0 ≤ s) (hs : s ≤ 1) (h : ∀ k, 1 / 2 ≤ x k → x k - s / 3 * (2 * x k - 1) ≤ 2 / 3)
    (i : Fin 4) : slide (-(s / 3)) x i ≤ 2 / 3 := by
  by_cases hle : ∀ k, x k ≤ 1 / 2
  · rw [slide_of_le hle]
    linarith [hle i]
  obtain ⟨k, hk⟩ := not_forall.1 hle
  have hk := not_le.1 hk
  have hc := slide_corner hx hk.le (h1 k) (-(s / 3))
  have hlt : x k ≤ 1 := (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ k)).trans_eq hx.2
  rcases eq_or_ne i k with rfl | hik
  · linarith [h i hk.le]
  · have := add_le_one (slide_mem hx h1 (r := -(s / 3)) (by linarith) fun j => by
      have := hx.1 j
      have : x j ≤ 1 :=
        (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ j)).trans_eq hx.2
      nlinarith) hik
    nlinarith

lemma slide_back_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h1 : ∀ k, x k ≠ 1) {s : ℝ}
    (h0 : 0 ≤ s) (hs : s ≤ 1) : slide (-(s / 3)) x ∈ stdSimplex ℝ (Fin 4) :=
  slide_mem hx h1 (by linarith) fun j => by
    have := hx.1 j
    have : x j ≤ 1 := (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ j)).trans_eq hx.2
    nlinarith

/-- A point of a tetrahedron off its corners taken back into the truncated tetrahedron. -/
def shrink (z : IdealPoint G.ι) : G.Pieces :=
  ⟨z.1.1, slide (-(1 / 3)) z.coord, slide_back_mem z.1.2.2 z.2 zero_le_one le_rfl,
    fun i _ => slide_back_le z.1.2.2 z.2 zero_le_one le_rfl
      (fun k _ => by linarith [z.coord_lt_one k]) i⟩

/-- A truncated tetrahedron slid into itself. -/
def slideIn (s : I) (p : G.Pieces) : G.Pieces :=
  ⟨p.1, slide (-(s / 3)) p.2.1, slide_back_mem p.2.2.1 (piece_ne_one G hG p) s.2.1 s.2.2,
    fun i _ => slide_back_le p.2.2.1 (piece_ne_one G hG p) s.2.1 s.2.2
      (fun k _ => by nlinarith [piece_le G hG p k, s.2.1]) i⟩

/-- The point at `2/3` on the edge from the corner `l` to the corner `k`. -/
def edgePoint (a : G.ι) {k l : Fin 4} (h : k ≠ l) : truncatedTetrahedron (G.truncated a) :=
  ⟨fun i => if i = k then 2 / 3 else if i = l then 1 / 3 else 0,
    ⟨fun i => by dsimp only; split_ifs <;> norm_num, by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl,
        Finset.sum_eq_single l (fun i hi hl => by
          rw [if_neg (Finset.ne_of_mem_erase hi), if_neg hl])
          fun hl => absurd (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ l⟩) hl,
        if_neg h.symm, if_pos rfl]
      norm_num⟩, fun i _ => by dsimp only; split_ifs <;> norm_num⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (T : PartiallyIdealTriangulation M) (hT : ∀ a k, T.gluing.truncated a k)

include hT in
lemma homeo_mem_boundary_iff (p : T.gluing.Pieces) :
    T.homeo (Quot.mk _ p) ∈ (𝓡∂ 3).boundary M ↔ p ∈ T.gluing.truncationTriangles := by
  rw [← T.image_truncationTriangles]
  refine ⟨?_, fun h => ⟨p, h, rfl⟩⟩
  rintro ⟨q, hq, e⟩
  rw [← slideGlued_one_mem_iff T.gluing hT, ← T.homeo.injective e, slideGlued_one_mem_iff]
  exact hq

include hT in
/-- The points of a truncation triangle lie in one boundary component. -/
lemma mk_eq_of_triangle {a : T.gluing.ι} {x y : truncatedTetrahedron (T.gluing.truncated a)}
    {k : Fin 4} (hx : x.1 k = 2 / 3) (hy : y.1 k = 2 / 3) :
    (Quot.mk _ (T.homeo (Quot.mk _ ⟨a, x⟩)) : BoundaryCollapse M) =
      Quot.mk _ (T.homeo (Quot.mk _ ⟨a, y⟩)) := by
  let γ : I → truncatedTetrahedron (T.gluing.truncated a) := fun s =>
    ⟨fun i => (1 - (s : ℝ)) * x.1 i + (s : ℝ) * y.1 i,
      convex_stdSimplex ℝ (Fin 4) x.2.1 y.2.1 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _),
      fun i hi => by nlinarith [x.2.2 i hi, y.2.2 i hi, s.2.1, s.2.2]⟩
  have hγ : Continuous fun s => T.homeo (Quot.mk _ ⟨a, γ s⟩) :=
    T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
      ((continuous_pi fun i => by fun_prop).subtype_mk _)))
  have hb : ∀ s, T.homeo (Quot.mk _ ⟨a, γ s⟩) ∈ (𝓡∂ 3).boundary M := fun s =>
    (homeo_mem_boundary_iff T hT _).2 ⟨k, hT a k, by
      show (1 - (s : ℝ)) * x.1 k + (s : ℝ) * y.1 k = 2 / 3
      rw [hx, hy]
      ring⟩
  have h0 : γ 0 = x := Subtype.ext (funext fun i => by simp [γ])
  have h1 : γ 1 = y := Subtype.ext (funext fun i => by simp [γ])
  rw [← h0, ← h1]
  exact Quot.sound ⟨hb 0, (isPreconnected_range hγ).subset_connectedComponentIn ⟨0, rfl⟩
    (range_subset_iff.2 hb) ⟨1, rfl⟩⟩

include hT in
/-- The truncation triangles around one vertex lie in one boundary component. -/
lemma mk_eq_of_eqvGen {a b : Σ _ : T.gluing.ι, stdSimplex ℝ (Fin 4)}
    (h : Relation.EqvGen T.gluing.toTetrahedralGluing.Glued a b) :
    ∀ k k', a.2.1 k = 1 → b.2.1 k' = 1 → ∀ (x : truncatedTetrahedron (T.gluing.truncated a.1))
      (y : truncatedTetrahedron (T.gluing.truncated b.1)), x.1 k = 2 / 3 → y.1 k' = 2 / 3 →
      (Quot.mk _ (T.homeo (Quot.mk _ ⟨a.1, x⟩)) : BoundaryCollapse M) =
        Quot.mk _ (T.homeo (Quot.mk _ ⟨b.1, y⟩)) := by
  have huniq : ∀ (x : stdSimplex ℝ (Fin 4)) i j, x.1 i = 1 → x.1 j = 1 → i = j :=
    fun x i j hi hj => by_contra fun hij => by linarith [add_le_one x.2 hij]
  induction h with
  | rel a b hab =>
    obtain ⟨j, hj, ht, hc⟩ := hab
    obtain ⟨t, b⟩ := b
    obtain rfl : _ = t := ht
    intro k k' hk hk' x y hx hy
    have hkj : k ≠ j := fun e => by rw [e] at hk; exact zero_ne_one (hj.symm.trans hk)
    obtain rfl := huniq b _ k' ((hc k).trans hk) hk'
    obtain ⟨l, hlk, hlj⟩ :=
      (by decide : ∀ k j : Fin 4, ∃ l, k ≠ l ∧ l ≠ j) k j
    refine (mk_eq_of_triangle T hT hx (y := edgePoint T.gluing a.1 hlk) (if_pos rfl)).trans
      (Eq.trans (congrArg _ (congrArg _ (Quot.sound ⟨j, ?_, rfl, fun c => ?_⟩)))
        (mk_eq_of_triangle T hT (x := edgePoint T.gluing _
          ((T.gluing.toTetrahedralGluing.vertexMap (a.1, j)).injective.ne hlk)) (if_pos rfl) hy))
    · exact (if_neg hkj.symm).trans (if_neg hlj.symm)
    · simp [edgePoint]
  | refl a =>
    intro k k' hk hk' x y hx hy
    obtain rfl := huniq a.2 k k' hk hk'
    exact mk_eq_of_triangle T hT hx hy
  | symm a b _ ih => exact fun k k' hk hk' x y hx hy => (ih k' k hk' hk y x hy hx).symm
  | trans a b c hab _ ih₁ ih₂ =>
    intro k k' hk hk' x y hx hy
    have hb : T.gluing.toTetrahedralGluing.IsCornerPoint (Quot.mk _ a) := ⟨k, hk⟩
    rw [Quot.eqvGen_sound hab] at hb
    obtain ⟨i, hi : b.2.1 i = 1⟩ := hb
    obtain ⟨l, hl⟩ := exists_ne i
    exact (ih₁ k i hk hi x (edgePoint T.gluing b.1 hl.symm) hx (if_pos rfl)).trans
      (ih₂ i k' hi hk' _ y (if_pos rfl) hy)

include hT in
/-- Two points of the manifold are stretched to one point only if they lie in one boundary
component. -/
lemma mk_eq_of_slideGlued_eq {p q : T.gluing.Pieces}
    (h : slideGlued T.gluing hT (r := 1) (by norm_num) le_rfl (Quot.mk _ p) =
      slideGlued T.gluing hT (by norm_num) le_rfl (Quot.mk _ q)) :
    (Quot.mk _ (T.homeo (Quot.mk _ p)) : BoundaryCollapse M) =
      Quot.mk _ (T.homeo (Quot.mk _ q)) := by
  have hmem := slideGlued_one_mem_iff T.gluing hT
  by_cases hp : p ∈ T.gluing.truncationTriangles
  · obtain ⟨k, -, hk⟩ := hp
    obtain ⟨k', -, hk'⟩ : q ∈ T.gluing.truncationTriangles :=
      (hmem q).1 (h ▸ (hmem p).2 ⟨k, hT _ k, hk⟩)
    exact mk_eq_of_eqvGen T hT (Quot.eqvGen_exact h) k k'
      ((slide_one_eq_one_iff T.gluing hT p k).2 hk) ((slide_one_eq_one_iff T.gluing hT q k').2 hk')
      p.2 q.2 hk hk'
  · have hq : q ∉ T.gluing.truncationTriangles := fun hq =>
      hp ((hmem p).1 (h.symm ▸ (hmem q).2 hq))
    have hne : ∀ p : T.gluing.Pieces, p ∉ T.gluing.truncationTriangles →
        ∀ k, slide 1 p.2.1 k ≠ 1 := fun p hp k hk =>
      hp ⟨k, hT _ k, (slide_one_eq_one_iff T.gluing hT p k).1 hk⟩
    let up : ∀ p : T.gluing.Pieces, p ∉ T.gluing.truncationTriangles → IdealPoint T.gluing.ι :=
      fun p hp => ⟨slidePiece T.gluing hT (r := 1) (by norm_num) le_rfl p, hne p hp⟩
    have hback : ∀ p hp, shrink T.gluing (up p hp) = p := fun p hp =>
      Sigma.ext rfl (heq_of_eq (Subtype.ext (slide_slide p.2.2.1 (piece_ne_one T.gluing hT p)
        (by norm_num) (by norm_num) (slide_piece_mem T.gluing hT p (by norm_num) le_rfl)
        (hne p hp))))
    refine congrArg _ (congrArg _ ?_)
    rw [← hback p hp, ← hback q hq]
    refine T.gluing.toTetrahedralGluing.idealMk_induction
      (R := fun z z' => (Quot.mk _ (shrink T.gluing z) : T.gluing.Glued) =
        Quot.mk _ (shrink T.gluing z')) (fun _ => rfl) (fun _ _ => Eq.symm)
      (fun _ _ _ => Eq.trans) (fun z z' ⟨a, ha, ht, hc⟩ => Quot.sound
        ⟨a, slide_eq_zero ha _, ht, fun c => (slide_comp _ _ _ c).symm.trans
          (congrFun (congrArg (slide _) (funext hc)) c)⟩) (Subtype.ext h)

include hT in
lemma slideGlued_eq_of_mem_component {x y : M} (hx : x ∈ (𝓡∂ 3).boundary M)
    (hy : y ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x) :
    slideGlued T.gluing hT (r := 1) (by norm_num) le_rfl (T.homeo.symm x) =
      slideGlued T.gluing hT (by norm_num) le_rfl (T.homeo.symm y) := by
  have : Finite T.gluing.ι := T.gluing.finite
  have : T2Space T.gluing.toTetrahedralGluing.space := t2Space_space _
  by_contra hne
  let c : M → T.gluing.toTetrahedralGluing.space := fun x =>
    slideGlued T.gluing hT (r := 1) (by norm_num) le_rfl (T.homeo.symm x)
  have hc : Continuous c := (continuous_slideGlued T.gluing hT _ _).comp T.homeo.symm.continuous
  refine ((isPreconnected_connectedComponentIn.image c hc.continuousOn).infinite_of_nontrivial
    ⟨_, ⟨x, mem_connectedComponentIn hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne⟩)
    ((finite_range fun v : T.gluing.ι × Fin 4 =>
      T.gluing.toTetrahedralGluing.vertex v.1 v.2).subset ?_)
  rintro _ ⟨z, hz, rfl⟩
  have hz := connectedComponentIn_subset _ _ hz
  obtain ⟨p, hp⟩ := Quot.exists_rep (T.homeo.symm z)
  rw [← T.homeo.apply_symm_apply z, ← hp, homeo_mem_boundary_iff T hT] at hz
  show slideGlued T.gluing hT _ _ (T.homeo.symm z) ∈ T.gluing.toTetrahedralGluing.idealVertices
  rw [← hp]
  exact (slideGlued_one_mem_iff T.gluing hT p).2 hz

/-- The collapsed manifold mapped to the space glued from the whole tetrahedra. -/
def collapseMap : BoundaryCollapse M → T.gluing.toTetrahedralGluing.space :=
  Quot.lift (fun x => slideGlued T.gluing hT (r := 1) (by norm_num) le_rfl (T.homeo.symm x))
    fun _ _ h => slideGlued_eq_of_mem_component T hT h.1 h.2

lemma slideGlued_surjective :
    Function.Surjective (slideGlued G hG (r := 1) (by norm_num) le_rfl) := by
  intro v
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep v
  suffices ∃ y : truncatedTetrahedron (G.truncated t), slide 1 y.1 = x.1 from
    this.elim fun y hy => ⟨Quot.mk _ ⟨t, y⟩, congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (Subtype.ext hy)))⟩
  by_cases hx : ∀ k, x.1 k ≠ 1
  · let z : IdealPoint G.ι := ⟨⟨t, x⟩, hx⟩
    exact ⟨(shrink G z).2, slide_slide x.2 hx (by norm_num) (by norm_num) (shrink G z).2.2.1
      (piece_ne_one G hG (shrink G z))⟩
  · push Not at hx
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := exists_ne k
    have h1 := (slide_one_eq_one_iff G hG ⟨t, edgePoint G t hl.symm⟩ k).2 (if_pos rfl)
    have h0 : ∀ y ∈ stdSimplex ℝ (Fin 4), y k = 1 → ∀ i, i ≠ k → y i = 0 := fun y hy hyk i hi =>
      le_antisymm (by linarith [add_le_one hy hi]) (hy.1 i)
    refine ⟨edgePoint G t hl.symm, funext fun i => ?_⟩
    rcases eq_or_ne i k with rfl | hi
    · exact h1.trans hk.symm
    · exact (h0 _ (slide_piece_mem G hG ⟨t, _⟩ (by norm_num) le_rfl) h1 i hi).trans
        (h0 x.1 x.2 hk i hi).symm

/-- The collapsed manifold is the space glued from the whole tetrahedra. -/
lemma isHomeomorph_collapseMap : IsHomeomorph (collapseMap T hT) := by
  have : Finite T.gluing.ι := T.gluing.finite
  have : T2Space T.gluing.toTetrahedralGluing.space := t2Space_space _
  have : ∀ t, CompactSpace (truncatedTetrahedron (T.gluing.truncated t)) := fun t =>
    isCompact_iff_compactSpace.1 <| (isCompact_stdSimplex ℝ (Fin 4)).inter_right <| by
      show IsClosed {x : Fin 4 → ℝ | ∀ k, T.gluing.truncated t k → x k ≤ 2 / 3}
      simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply k) continuous_const
  have : CompactSpace M := T.homeo.compactSpace
  have hc : Continuous (collapseMap T hT) := continuous_quot_lift _
    ((continuous_slideGlued T.gluing hT _ _).comp T.homeo.symm.continuous)
  refine isHomeomorph_iff_continuous_bijective.2 ⟨hc, fun a b h => ?_, fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    obtain ⟨p, hp⟩ := Quot.exists_rep (T.homeo.symm x)
    obtain ⟨q, hq⟩ := Quot.exists_rep (T.homeo.symm y)
    rw [← T.homeo.apply_symm_apply x, ← T.homeo.apply_symm_apply y, ← hp, ← hq]
    refine mk_eq_of_slideGlued_eq T hT ?_
    rw [hp, hq]
    exact h
  · obtain ⟨w, hw⟩ := slideGlued_surjective T.gluing hT v
    exact ⟨Quot.mk _ (T.homeo w), (congrArg _ (T.homeo.symm_apply_apply w)).trans hw⟩

include hT in
/-- The collapse takes exactly the boundary points to vertices. -/
lemma collapseMap_mk_mem_iff (x : M) :
    collapseMap T hT (Quot.mk _ x) ∈ T.gluing.toTetrahedralGluing.idealVertices ↔
      x ∈ (𝓡∂ 3).boundary M := by
  obtain ⟨p, hp⟩ := Quot.exists_rep (T.homeo.symm x)
  rw [← T.homeo.apply_symm_apply x, ← hp, homeo_mem_boundary_iff T hT,
    ← slideGlued_one_mem_iff T.gluing hT]
  exact iff_of_eq (congrArg (fun w => slideGlued T.gluing hT _ _ w ∈ _)
    (T.homeo.symm_apply_apply _))

/-- The truncated tetrahedra slid into themselves, on the glued space. -/
def slideSelf (q : G.Glued × I) : G.Glued :=
  Quot.map (slideIn G hG q.2) (fun _ _ ⟨a, ha, ht, hc⟩ => ⟨a, slide_eq_zero ha _, ht, fun c =>
    (slide_comp _ _ _ c).symm.trans (congrFun (congrArg (slide _) (funext hc)) c)⟩) q.1

lemma continuous_slideSelf : Continuous (slideSelf G hG) := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp (g := Quot.mk G.rel)
      (f := fun q : G.Pieces × I => slideIn G hG q.2 q.1) ?_)
  rw [← Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff']
  refine continuous_sigma fun t => ?_
  let f : truncatedTetrahedron (G.truncated t) × I → truncatedTetrahedron (G.truncated t) :=
    fun q => (slideIn G hG q.2 ⟨t, q.1⟩).2
  have hf : Continuous f :=
    IsInducing.subtypeVal.continuous_iff.2 (continuous_pi fun i => continuous_slide
      (r := fun q : truncatedTetrahedron (G.truncated t) × I => -((q.2 : ℝ) / 3))
      (x := fun q => q.1.1) (by fun_prop) (fun k => (continuous_apply k).comp
        (continuous_subtype_val.comp continuous_fst))
      (fun q k => piece_ne_one G hG ⟨t, q.1⟩ k) i)
  exact continuous_sigmaMk.comp hf

include hG in
/-- The space glued from the truncated tetrahedra is part of that glued from the whole ones. -/
lemma glued_eq_of_eq {p q : G.Pieces}
    (h : Quot.mk G.toTetrahedralGluing.Glued ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩ =
      Quot.mk G.toTetrahedralGluing.Glued ⟨q.1, ⟨q.2.1, q.2.2.1⟩⟩) :
    (Quot.mk G.rel p : G.Glued) = Quot.mk G.rel q := by
  let clip : IdealPoint G.ι → G.Pieces := fun z =>
    ⟨z.1.1, push z.coord, (push_mem z).1, fun i _ => (push_mem z).2 i⟩
  let up : G.Pieces → IdealPoint G.ι := fun p => ⟨⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩, piece_ne_one G hG p⟩
  have hclip : ∀ p, clip (up p) = p := fun p =>
    Sigma.ext rfl (heq_of_eq (Subtype.ext (push_eq_self (piece_le G hG p))))
  rw [← hclip p, ← hclip q]
  exact G.toTetrahedralGluing.idealMk_induction
    (R := fun z z' => (Quot.mk _ (clip z) : G.Glued) = Quot.mk _ (clip z')) (fun _ => rfl)
    (fun _ _ => Eq.symm) (fun _ _ _ => Eq.trans) (fun z z' ⟨a, ha, ht, hc⟩ => Quot.sound
      ⟨a, push_eq_zero ha, ht, fun c => (push_comp _ _ c).symm.trans
        (congrFun (congrArg push (funext hc)) c)⟩) (Subtype.ext h)

/-- The sliding is injective at every time. -/
lemma slideSelf_injective (s : I) : Function.Injective fun p => slideSelf G hG (p, s) := by
  intro a b h
  obtain ⟨p, rfl⟩ := Quot.exists_rep a
  obtain ⟨q, rfl⟩ := Quot.exists_rep b
  have hs := s.2.2
  have hd : 0 < 3 - 2 * (s : ℝ) := by linarith
  have h0 : 0 ≤ (s : ℝ) / (3 - 2 * s) := div_nonneg s.2.1 hd.le
  have h1 : (s : ℝ) / (3 - 2 * s) ≤ 1 := (div_le_one hd).2 (by linarith)
  have hback : ∀ p : G.Pieces, slide ((s : ℝ) / (3 - 2 * s)) (slide (-(s / 3)) p.2.1) = p.2.1 :=
    fun p => slide_slide p.2.2.1 (piece_ne_one G hG p) (by linarith)
      (by rw [div_mul_eq_mul_div, div_eq_iff hd.ne']; ring) (slideIn G hG s p).2.2.1
      (piece_ne_one G hG (slideIn G hG s p))
  have e : ∀ p : G.Pieces, slideGlued G hG (by linarith) h1 (slideSelf G hG (Quot.mk _ p, s)) =
      Quot.mk _ ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩ := fun p =>
    congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext (hback p))))
  exact glued_eq_of_eq G hG ((e p).symm.trans ((congrArg _ h).trans (e q)))

include hT in
/-- If the manifold is glued from tetrahedra truncated at all corners, the space glued from the
whole tetrahedra is the manifold with each boundary component collapsed, the vertices being the
cone points, and the map off the vertices is, on the truncated tetrahedra, isotopic to the gluing
of the manifold from them. -/
theorem exists_isotopy_complementMap :
    ∃ (h : T.gluing.toTetrahedralGluing.space ≃ₜ BoundaryCollapse M)
      (hv : h '' T.gluing.toTetrahedralGluing.idealVertices = BoundaryCollapse.conePoints M)
      (H : C(T.gluing.Glued × I, M)), (∀ p, H (p, 0) = T.homeo p) ∧
      (∀ s, Function.Injective fun p => H (p, s)) ∧
      ∀ (p : T.gluing.Pieces) (hp : Quot.mk T.gluing.toTetrahedralGluing.Glued
          ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩ ∈ T.gluing.toTetrahedralGluing.idealVerticesᶜ),
        H (Quot.mk _ p, 1) = T.gluing.toTetrahedralGluing.complementMap h hv.ge ⟨_, hp⟩ := by
  let e := (isHomeomorph_collapseMap T hT).homeomorph
  have hv : e.symm '' T.gluing.toTetrahedralGluing.idealVertices =
      BoundaryCollapse.conePoints M := by
    rw [e.symm.image_eq_preimage_symm]
    ext c
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    refine (collapseMap_mk_mem_iff T hT x).trans ⟨fun hx => ⟨x, hx, rfl⟩, fun hx => ?_⟩
    exact BoundaryCollapse.preimage_conePoints.subset hx
  refine ⟨e.symm, hv, ⟨fun q => T.homeo (slideSelf T.gluing hT q),
    T.homeo.continuous.comp (continuous_slideSelf T.gluing hT)⟩, fun p => ?_,
    fun s => T.homeo.injective.comp (slideSelf_injective T.gluing hT s), fun p hp => ?_⟩
  · obtain ⟨p, rfl⟩ := Quot.exists_rep p
    refine congrArg T.homeo (congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext
      (funext fun i => ?_)))))
    simp [slideIn, slide]
  · let g := T.gluing.toTetrahedralGluing
    have hback : slide 1 (slideIn T.gluing hT 1 p).2.1 = p.2.1 :=
      slide_slide p.2.2.1 (piece_ne_one T.gluing hT p) (by norm_num) (by norm_num)
        (slideIn T.gluing hT 1 p).2.2.1 (piece_ne_one T.gluing hT (slideIn T.gluing hT 1 p))
    have hb : T.homeo (Quot.mk _ (slideIn T.gluing hT 1 p)) ∉ (𝓡∂ 3).boundary M := fun h => by
      obtain ⟨i, -, hi⟩ := (homeo_mem_boundary_iff T hT _).1 h
      refine piece_ne_one T.gluing hT p i ?_
      rw [← hback]
      exact (slide_one_eq_one_iff T.gluing hT _ i).2 hi
    have hl : (Quot.mk _ (T.homeo (Quot.mk _ (slideIn T.gluing hT 1 p))) : BoundaryCollapse M) =
        e.symm (Quot.mk _ ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩) := by
      rw [e.eq_symm_apply]
      exact (congrArg (slideGlued T.gluing hT _ _) (T.homeo.symm_apply_apply _)).trans
        (congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext hback))))
    have := congrArg BoundaryCollapse.interiorLift
      (hl.trans (g.mk_complementMap e.symm hv.ge ⟨_, hp⟩).symm)
    rw [BoundaryCollapse.interiorLift_mk hb, BoundaryCollapse.interiorLift_mk
      (g.notMem_boundary_complementMap e.symm hv.ge _)] at this
    exact Option.some_inj.1 this

end FurtherTheory

end

/-
Two pictures of framed links side by side.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.BoxContents
import Canon.Lemmas.FurtherNotions.KirbySum.Moved
import Canon.Lemmas.FurtherNotions.KirbySum.Sum
import Canon.Lemmas.FurtherNotions.KirbyValue.HeightChange
import Canon.Lemmas.FurtherNotions.KirbyValue.PictureMap

/-!
# Pictures side by side

Two relative 2-handlebodies are put on the two sides of a wall.  Their pictures are then two ribbon
graphs in one cube.  The value of the union is the tensor product of the two values: the wall is
made straight by moves of the first coordinates, which keep the values.

## Main definitions

* `FurtherNotions.KirbySum.IsLineMove`: the moves of the first coordinates.
* `FurtherNotions.KirbySum.readRow`: such a move, read in the cube.

## Main results

* `FurtherNotions.KirbySum.exists_juxtaposed`: the value of the union of two pictures.
-/

open CategoryTheory Function MonoidalCategory RibbonGraphB Set Topology
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherNotions.KirbySum

open KirbyPlug KirbySlide KirbyStack RelativeHandlebody

/-- The moves `g z` of the first coordinates in the planes of height `z` are smooth and increasing,
and do not depend on the height near the floor and near the ceiling of the slab of height `1`. -/
structure IsLineMove (g : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ (uncurry g)
  deriv_pos : ∀ z x, 0 < deriv (g z) x
  floor : ∀ z ≤ 1 / 4, g z = g 0
  ceiling : ∀ z, 3 / 4 ≤ z → g z = g 1

/-- The moves `g`, read in the cube in which the slab of height `1` is drawn. -/
def readRow (g : ℝ → ℝ → ℝ) (z y : ℝ) : ℝ :=
  toUnitInterval (g (z * 3 - 1) (ofUnitInterval y))

/-- A move of the first coordinates of space, drawn in the cube, is the same move read in the
cube. -/
theorem moveRow_toCube (g : ℝ → ℝ → ℝ) (p : Space) :
    moveRow (readRow g) (toCube 1 p) = toCube 1 (warp g id p) := by
  have h : (p 2 + 1) / (1 + 2) * 3 - 1 = p 2 := by ring
  simp only [moveRow, readRow, toCube, warp, ofUnitInterval_toUnitInterval, h]
  simp

/-- The derivative of the map from the unit interval to the line is positive. -/
theorem deriv_ofUnitInterval_pos {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < deriv ofUnitInterval y := by
  have h := (hasDerivAt_toUnitInterval (ofUnitInterval y)).comp y
    ((contDiffAt_ofUnitInterval hy).differentiableAt (by simp)).hasDerivAt
  have e : toUnitInterval ∘ ofUnitInterval =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx using toUnitInterval_ofUnitInterval hx
  have h1 := (h.congr_of_eventuallyEq e.symm).unique (hasDerivAt_id y)
  refine (pos_iff_pos_of_mul_pos (h1.symm ▸ one_pos)).1 ?_
  positivity

namespace IsLineMove

variable {g : ℝ → ℝ → ℝ}

/-- A move of the first coordinates is smooth when it is read in the cube. -/
theorem contDiffOn_readRow (hg : IsLineMove g) :
    ContDiffOn ℝ ∞ (uncurry (readRow g)) (univ ×ˢ Ioo 0 1) := fun q hq =>
  ((contDiff_toUnitInterval.comp hg.contDiff).contDiffAt.comp q
    (((contDiffAt_fst.mul contDiffAt_const).sub contDiffAt_const).prodMk
      ((contDiffAt_ofUnitInterval hq.2).comp q contDiffAt_snd))).contDiffWithinAt

/-- A move of the first coordinates is increasing when it is read in the cube, with positive
derivative. -/
theorem deriv_readRow_pos (hg : IsLineMove g) (z : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (readRow g z) y := by
  have h1 := ((contDiffAt_ofUnitInterval hy).differentiableAt (by simp)).hasDerivAt
  have h2 := (differentiableAt_of_deriv_ne_zero
    (hg.deriv_pos (z * 3 - 1) (ofUnitInterval y)).ne').hasDerivAt
  have h3 := (hasDerivAt_toUnitInterval (g (z * 3 - 1) (ofUnitInterval y))).comp y (h2.comp y h1)
  have h4 : deriv (readRow g z) y = _ := h3.deriv
  have h5 := deriv_ofUnitInterval_pos hy
  have h6 := hg.deriv_pos (z * 3 - 1) (ofUnitInterval y)
  rw [h4]
  positivity

end IsLineMove

section Boundaries

variable {V : Type u}

/-- The move `g` of the line, read on the points of a boundary. -/
def moveBase (g : ℝ → ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool :=
  ((a.1.1, toUnitInterval (g (ofUnitInterval a.1.2))), a.2)

/-- Two moves of the points of a boundary after each other are the move by the composite map. -/
theorem image_moveBase_image (g g' : ℝ → ℝ) (S : Set ((ℝ × ℝ) × (ℝ × ℝ) × V × Bool)) :
    moveBase g '' (moveBase g' '' S) = moveBase (g ∘ g') '' S := by
  refine (image_image _ _ _).trans (image_congr fun a _ => ?_)
  rw [moveBase, moveBase, moveBase, ofUnitInterval_toUnitInterval, comp_apply]

/-- The identity of the line moves no point of a boundary. -/
theorem image_moveBase_id (A : Boundary V) : moveBase id '' A.pts = A.pts := by
  refine (image_congr fun a ha => ?_).trans (image_id _)
  rw [moveBase, id, toUnitInterval_ofUnitInterval (A.mem_openSquare a ha).2]
  rfl

/-- A boundary whose points are moved by an injective map of the line. -/
theorem exists_pts_eq {A : Boundary V} (hA : A.IsCentred) {g : ℝ → ℝ}
    (hg : Function.Injective g) :
    ∃ A' : Boundary V, A'.IsCentred ∧ A'.pts = moveBase g '' A.pts := by
  refine ⟨⟨moveBase g '' A.pts, A.finite.image _, ?_, ?_, ?_⟩, ?_, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨(A.mem_openSquare a ha).1, range_toUnitInterval.le (mem_range_self _)⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    have h1 := congrArg toUnitInterval (hg (toUnitInterval_injective (congrArg Prod.snd h)))
    rw [toUnitInterval_ofUnitInterval (A.mem_openSquare a ha).2,
      toUnitInterval_ofUnitInterval (A.mem_openSquare b hb).2] at h1
    rw [A.position_injective a ha b hb (Prod.ext (congrArg (fun p => p.1) h) h1)]
  · rintro _ ⟨a, ha, rfl⟩
    exact hA a ha

/-- The feet to the left of the wall and those to its right. -/
theorem image_pts_footBoundary (X : V) (n m : ℕ) :
    moveBase (fun x => x - 2 * n) '' (footBoundary X (n + m)).pts =
      moveBase (fun x => -squeeze (2 * n - x)) '' (footBoundary X n).pts ∪
        moveBase squeeze '' (footBoundary X m).pts := by
  have key : ∀ (g : ℝ → ℝ) (x : ℝ), moveBase g (((1 / 2 : ℝ), toUnitInterval x), ((1 : ℝ), (0 : ℝ)),
      X, true) = ((1 / 2, toUnitInterval (g x)), (1, 0), X, true) := fun g x => by
    rw [moveBase, ofUnitInterval_toUnitInterval]
  have hf : ∀ (i : ℕ) e, standardFoot i 0 e 0 0 ∈ Icc (2 * i + 1 / 4 : ℝ) (2 * i + 7 / 4) :=
    fun i e => standardFoot_apply_zero_mem i 0 e (by simp)
  have hl : ∀ i < n, ∀ e, -squeeze (2 * n - standardFoot i 0 e 0 0) =
      standardFoot i 0 e 0 0 - 2 * n := fun i hi e => by
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    rw [squeeze_of_ge (by linarith [(hf i e).2]), neg_sub]
  have hr : ∀ j e, squeeze (standardFoot j 0 e 0 0) = standardFoot (n + j) 0 e 0 0 - 2 * n :=
    fun j e => by
      rw [squeeze_of_ge (by linarith [(hf j e).1, j.cast_nonneg (α := ℝ)])]
      cases e <;> simp [standardFoot] <;> ring
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨_, ⟨i, hi, e, rfl⟩, rfl⟩
    rcases lt_or_ge i n with hin | hin
    · exact Or.inl ⟨_, ⟨i, hin, e, rfl⟩, by rw [key, key, hl i hin]⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hin
      exact Or.inr ⟨_, ⟨j, by omega, e, rfl⟩, by rw [key, key, hr]⟩
  · rintro _ ⟨_, ⟨i, hi, e, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, by omega, e, rfl⟩, by rw [key, key, hl i hi]⟩
  · rintro _ ⟨_, ⟨j, hj, e, rfl⟩, rfl⟩
    exact ⟨_, ⟨n + j, by omega, e, rfl⟩, by rw [key, key, hr]⟩

end Boundaries

section Diagrams

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The figure of a ribbon diagram is moved by two differentiable maps after each other as by
their composite. -/
theorem map_map_figure (D : Diagram A B) {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ p ∈ D.support, DifferentiableAt ℝ f p)
    (hg : ∀ p ∈ D.support, DifferentiableAt ℝ g (f p)) :
    (D.figure.map f).map g = D.figure.map (g ∘ f) := by
  refine Prod.ext ((image_image _ _ _).trans (image_congr fun z hz => ?_)) (image_image _ _ _)
  have hz' := D.fst_mem_support_of_mem_figure hz
  rw [fderiv_comp z.1 (hg _ hz') (hf _ hz')]
  rfl

/-- If the figure of a ribbon diagram is an image under a map, the diagram is drawn in the range
of the map. -/
theorem exists_eq_of_mem_support {D : Diagram A B} {T : Figure C} {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : D.figure = T.map f) {p : ℝ × ℝ × ℝ} (hp : p ∈ D.support) : ∃ q, f q = p := by
  rw [D.mem_support_iff_figure, hD] at hp
  obtain ⟨_, ⟨z, -, rfl⟩, rfl⟩ | ⟨_, ⟨x, -, rfl⟩, q, rfl⟩ := hp
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-- The diagram is drawn in the column. -/
theorem support_subset_column (D : Diagram A B) : D.support ⊆ column := fun _ hp =>
  (D.mem_openSquare_and_mem_Icc_of_mem_support hp).1

/-- A move of the first coordinates, read in the cube, is differentiable in the column. -/
theorem IsLineMove.differentiableAt {g : ℝ → ℝ → ℝ} (hg : IsLineMove g) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ column) : DifferentiableAt ℝ (moveRow (readRow g)) p := by
  have h1 : ContDiffAt ℝ ∞ (uncurry (readRow g)) (p.2.2, p.2.1) :=
    hg.contDiffOn_readRow.contDiffAt (prod_mem_nhds Filter.univ_mem (isOpen_Ioo.mem_nhds hp.2))
  have h2 := h1.comp p (f := fun p : ℝ × ℝ × ℝ => (p.2.2, p.2.1)) (by fun_prop)
  exact (contDiffAt_fst.prodMk (h2.prodMk (by fun_prop))).differentiableAt (by simp)

/-- Two moves of rows after each other. -/
theorem IsLineMove.map_map {g g' : ℝ → ℝ → ℝ} (hg : IsLineMove g) (hg' : IsLineMove g')
    (D : Diagram A B) {h : ℝ} (hh : 1 ≤ h) :
    (D.figure.map (inCube h 1 (warp g (compress h)))).map (moveRow (readRow g')) =
      D.figure.map (inCube h 1 (warp (fun z x => g' z (g z x)) (compress h))) := by
  rw [map_map_figure D (fun p hp => differentiableAt_inCube h 1
    (contDiff_warp hg.contDiff (contDiff_compress hh).1) (support_subset_column D hp)) fun p _ =>
      hg'.differentiableAt (toCube_mem_column _ _)]
  exact congrArg (D.figure.map ·) (funext fun q => moveRow_toCube _ _)

end Diagrams

section Values

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- **Moves of rows keep the value.** -/
theorem IsLineMove.exists_read {A B A' B' : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) (D : Diagram A B) {g : ℝ → ℝ → ℝ} (hg : IsLineMove g)
    (hAA : A'.pts = moveBase (g 0) '' A.pts) (hBB : B'.pts = moveBase (g 1) '' B.pts) :
    ∃ D' : Diagram A' B', D'.figure = D.figure.map (moveRow (readRow g)) ∧
      Arrow.mk (D'.presentedVal hθ hA' hB') = Arrow.mk (D.presentedVal hθ hA hB) := by
  have h0 : ∀ z ≤ 5 / 12, readRow g z = fun y => toUnitInterval (g 0 (ofUnitInterval y)) :=
    fun z hz => funext fun y => by rw [readRow, hg.floor _ (by linarith)]
  have h1 : ∀ z, 1 - 5 / 12 ≤ z →
      readRow g z = fun y => toUnitInterval (g 1 (ofUnitInterval y)) :=
    fun z hz => funext fun y => by rw [readRow, hg.ceiling _ (by linarith)]
  refine exists_moved hθ hA hB hA' hB' D hg.contDiffOn_readRow (fun z y hy =>
    ⟨range_toUnitInterval.le (mem_range_self _), hg.deriv_readRow_pos z hy⟩) (ε := 5 / 12)
    (by norm_num) (fun z hz => ?_) (fun z hz => ?_) ?_ ?_
  · rw [h0 z hz, h0 0 (by norm_num)]
  · rw [h1 z hz, h1 1 (by norm_num)]
  · rw [h0 0 (by norm_num)]
    exact hAA
  · rw [h1 1 (by norm_num)]
    exact hBB

include hθ in
/-- A slab of height `h` is compressed to the height `1`, and its rows are moved. -/
theorem IsLineMove.exists_put {A B A' B' : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) (D : Diagram A B) {g : ℝ → ℝ → ℝ} (hg : IsLineMove g)
    {h : ℝ} (hh : 1 ≤ h) (hAA : A'.pts = moveBase (g 0) '' A.pts)
    (hBB : B'.pts = moveBase (g 1) '' B.pts) :
    ∃ D' : Diagram A' B', D'.figure = D.figure.map (inCube h 1 (warp g (compress h))) ∧
      Arrow.mk (D'.presentedVal hθ hA' hB') = Arrow.mk (D.presentedVal hθ hA hB) := by
  set w : ℝ → ℝ := fun z => (compress h (z * (h + 2) - 1) + 1) / 3 with hw
  have hc := (contDiff_compress hh).1
  have hwc : ContDiff ℝ ∞ w := ((hc.comp ((contDiff_id.mul contDiff_const).sub contDiff_const)).add
    contDiff_const).div_const 3
  have hwd : ∀ z, 0 < deriv w z := fun z => by
    have h1 := (hc.differentiable (by simp) (z * (h + 2) - 1)).hasDerivAt.comp z
      (((hasDerivAt_id z).mul_const (h + 2)).sub_const 1)
    have h2 : deriv w z = _ := ((h1.add_const 1).div_const 3).deriv
    rw [h2]
    have := deriv_compress_pos hh (z * (h + 2) - 1)
    positivity
  have hw0 : w 0 = 0 := by
    simp only [hw, zero_mul, zero_sub]
    rw [compress_of_le hh (by norm_num)]
    norm_num
  have hw1 : w 1 = 1 := by
    simp only [hw]
    rw [compress_of_ge hh (by linarith)]
    ring
  obtain ⟨D', hD', e⟩ := hg.exists_read hθ hA hB hA' hB' (D.mapHeight hwc hwd hw0 hw1) hAA hBB
  refine ⟨D', ?_, e.trans (congrArg _
    ((KirbyValue.isDeformableTo_mapHeight D hwc hwd hw0 hw1).presentedVal_eq hθ hA hB).symm)⟩
  have hs := support_subset_column D
  have hd : Differentiable ℝ (heightMap w) := (contDiff_heightMap hwc).differentiable (by simp)
  rw [hD', D.figure_mapHeight, map_map_figure D (fun p _ => hd p) fun p hp =>
    hg.differentiableAt (p := heightMap w p) ⟨(hs hp).1, (hs hp).2⟩]
  have key : EqOn (moveRow (readRow g) ∘ heightMap w) (inCube h 1 (warp g (compress h))) column :=
    fun q hq => by
      have e1 : w q.2.2 * 3 - 1 = compress h (q.2.2 * (h + 2) - 1) := by
        simp only [hw]
        ring
      have e2 : w q.2.2 = (compress h (q.2.2 * (h + 2) - 1) + 1) / (1 + 2) := by
        simp only [hw]
        norm_num
      refine Prod.ext ?_ (Prod.ext (congrArg
        (fun z => toUnitInterval (g z (ofUnitInterval q.2.1))) e1) e2)
      simp [moveRow, heightMap, inCube, toCube, warp, fromCube, toUnitInterval_ofUnitInterval hq.1]
  exact Figure.map_congr (fun z hz => key.eventuallyEq_of_mem (isOpen_column.mem_nhds
    (hs (D.fst_mem_support_of_mem_figure hz)))) fun x hx q =>
      key (hs (D.apply_mem_support_of_mem_figure hx q))

variable [IsStrict V]

attribute [local instance] arrowMonoid

include hθ in
/-- **Juxtaposition.**  Two pictures are put on the two sides of the wall.  The value of their union
is the tensor product of the two values. -/
theorem exists_juxtaposed {X : V} {s t s' t' : ℕ}
    (D : Diagram (footBoundary X s) (footBoundary X t))
    (D' : Diagram (footBoundary X s') (footBoundary X t')) {h h' : ℝ} (hh : 1 ≤ h) (hh' : 1 ≤ h') :
    ∃ H : Diagram (footBoundary X (s + s')) (footBoundary X (t + t')),
      H.figure = D.figure.map (inCube h 1 (putLeft s t h)) ⊔
        D'.figure.map (inCube h' 1 (putRight s t h')) ∧
      Arrow.mk (H.presentedVal hθ (isCentred_footBoundary X _) (isCentred_footBoundary X _)) =
        Arrow.mk (D.presentedVal hθ (isCentred_footBoundary X _) (isCentred_footBoundary X _)) *
          Arrow.mk (D'.presentedVal hθ (isCentred_footBoundary X _)
            (isCentred_footBoundary X _)) := by
  have w0 : ∀ z ≤ 1 / 4, wall s t z = 2 * s := fun z => wall_of_le s t
  have w1 : ∀ z, 3 / 4 ≤ z → wall s t z = 2 * t := fun z => wall_of_ge s t
  have hwc : ContDiff ℝ ∞ fun q : ℝ × ℝ => wall s t q.1 := (contDiff_wall s t).comp contDiff_fst
  have hL : IsLineMove fun z x => -squeeze (wall s t z - x) := by
    refine ⟨(contDiff_squeeze.comp (hwc.sub contDiff_snd)).neg, fun z x => ?_, fun z hz => ?_,
      fun z hz => ?_⟩
    · have e := ((contDiff_squeeze.differentiable (by simp) (wall s t z - x)).hasDerivAt.comp x
        ((hasDerivAt_id' x).const_sub (wall s t z))).neg
      have e' : 0 < -(deriv squeeze (wall s t z - x) * -1) := by
        linarith [deriv_squeeze_pos (wall s t z - x)]
      exact e'.trans_eq e.deriv.symm
    · rw [w0 z hz, w0 0 (by norm_num)]
    · rw [w1 z hz, w1 1 (by norm_num)]
  have hR : IsLineMove fun _ x => squeeze x :=
    ⟨contDiff_squeeze.comp contDiff_snd, fun _ => deriv_squeeze_pos, fun _ _ => rfl, fun _ _ => rfl⟩
  have hW : IsLineMove fun z x => wall s t z + x := by
    refine ⟨hwc.add contDiff_snd, fun z x => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rw [deriv_const_add, deriv_id'']
      exact one_pos
    · rw [w0 z hz, w0 0 (by norm_num)]
    · rw [w1 z hz, w1 1 (by norm_num)]
  have hinj : ∀ {g : ℝ → ℝ → ℝ}, IsLineMove g → ∀ z, Function.Injective (g z) := fun hg z =>
    (strictMono_of_deriv_pos (hg.deriv_pos z)).injective
  have hc := isCentred_footBoundary X
  obtain ⟨A, hA, hAp⟩ := exists_pts_eq (hc s) (hinj hL 0)
  obtain ⟨B, hB, hBp⟩ := exists_pts_eq (hc t) (hinj hL 1)
  obtain ⟨A', hA', hAp'⟩ := exists_pts_eq (hc s') (hinj hR 0)
  obtain ⟨B', hB', hBp'⟩ := exists_pts_eq (hc t') (hinj hR 1)
  obtain ⟨P, hP, hPp⟩ := exists_pts_eq (hc (s + s')) (sub_left_injective (b := 2 * (s : ℝ)))
  obtain ⟨Q, hQ, hQp⟩ := exists_pts_eq (hc (t + t')) (sub_left_injective (b := 2 * (t : ℝ)))
  obtain ⟨D₁, hD₁, e₁⟩ := hL.exists_put hθ (hc s) (hc t) hA hB D hh hAp hBp
  obtain ⟨D₂, hD₂, e₂⟩ := hR.exists_put hθ (hc s') (hc t') hA' hB' D' hh' hAp' hBp'
  have h0 : toUnitInterval 0 = 1 / 2 := by simp [toUnitInterval]
  obtain ⟨H, hH, e₃⟩ := exists_sides hθ hA hB hA' hB' hP hQ
    (by rw [hPp, hAp, hAp', w0 0 (by norm_num), image_pts_footBoundary])
    (by rw [hQp, hBp, hBp', w1 1 (by norm_num), image_pts_footBoundary]) (c := 1 / 2)
    (by norm_num) D₁ D₂ (fun p hp => by
      obtain ⟨q, rfl⟩ := exists_eq_of_mem_support hD₁ hp
      rw [← h0]
      exact strictMono_toUnitInterval (neg_neg_of_pos (squeeze_pos _))) fun p hp => by
      obtain ⟨q, rfl⟩ := exists_eq_of_mem_support hD₂ hp
      rw [← h0]
      exact strictMono_toUnitInterval (squeeze_pos _)
  have hback : ∀ {n : ℕ} (c : ℝ), (footBoundary X n).pts =
      moveBase (fun x => c + x) '' (moveBase (fun x => x - c) '' (footBoundary X n).pts) :=
    fun c => by
      rw [image_moveBase_image, show (fun x => c + x) ∘ (fun x => x - c) = id from
        funext fun x => add_sub_cancel c x, image_moveBase_id]
  obtain ⟨H', hH', e₄⟩ := hW.exists_read hθ hP hQ (hc _) (hc _) H
    (by rw [hPp, w0 0 (by norm_num), ← hback]) (by rw [hQp, w1 1 (by norm_num), ← hback])
  refine ⟨H', ?_, by rw [e₄, e₃, e₁, e₂]⟩
  rw [hH', hH, Figure.map_sup, hD₁, hD₂, hL.map_map hW D hh, hR.map_map hW D' hh']
  rfl

end Values

end FurtherNotions.KirbySum

import Canon.HigherFusion.Ribbon.Picture
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Slice

/-!
# Flat pictures between squares

A square is a cell with one gap in each of the first two directions and one interval in the last.
A framed picture of a square in a cell is flat when it does not depend on the height.  It is given
by an open set of horizontal points, a local diffeomorphism from it to parts of the gaps of the
cell, proper over them, locally constant heights in the intervals of the last direction, and paths
of frames that start at the derivative with height derivative zero.  Smooth homotopies of these
data are pictures over the simplices of parameters.

## Main definitions

* `HigherFusion.square`: the square over a simplex of parameters.
* `HigherFusion.FlatFamily`: the homotopies of flat data.
* `HigherFusion.FramedPictureCell.hom_ext_of_eqOn`: pictures that agree on their sets are equal.
* `HigherFusion.FlatFamily.picture`: their pictures, along a function of the parameters.
-/

open Set Filter Topology CategoryTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- The matrix with the block `L` on the first two directions and `c` on the last. -/
def blockMatrix (L : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![L 0 0, L 0 1, 0; L 1 0, L 1 1, 0; 0, 0, c]

/-- The determinant of a block matrix is the product. -/
theorem det_blockMatrix (L : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    (blockMatrix L c).det = L.det * c := by
  simp [blockMatrix, Matrix.det_fin_three, Matrix.det_fin_two]
  ring

/-- The upper block of a block matrix. -/
theorem submatrix_blockMatrix (L : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    (blockMatrix L c).submatrix Fin.castSucc Fin.castSucc = L := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- A block matrix acts on horizontal and vertical vectors separately. -/
theorem blockMatrix_mulVec (L : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : Fin 3 → ℝ) :
    blockMatrix L c *ᵥ v = Fin.snoc (L *ᵥ fun i : Fin 2 => v i.castSucc) (c * v 2) := by
  ext i
  fin_cases i <;> simp [blockMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.snoc]

/-- The numbers of intervals of a square. -/
def squareLen : Fin 3 → ℕ := ![1, 1, 0]

/-- The square with standard intervals over a simplex of parameters. -/
abbrev square (l : ℕ) : Cell :=
  ⟨l, squareLen, fun _ => HigherTangle.standardIntervals _ l, fun i j j' h s => by
    have h' : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
    simp only [HigherTangle.standardIntervals]
    linarith⟩

/-- The open gap of the square. -/
def squareGap : Set (Fin 2 → ℝ) := {c | ∀ i, c i ∈ Ioo (-1 : ℝ) 1}

/-- The box of a square. -/
theorem mem_boxFamily_square {l : ℕ} {x : SpacePoint l} :
    x ∈ boxFamily (square l).I ↔
      (∀ i : Fin 2, x.1 i.castSucc ∈ Ioo (-3 : ℝ) 3) ∧ x.1 2 ∈ Ioo (-3 : ℝ) (-1) := by
  have h0 : ((square l).I 0).b (Fin.last _) x.2 = 3 := by
    change 4 * (((Fin.last 1 : Fin (1 + 1)) : ℕ) : ℝ) - 1 = 3
    norm_num [Fin.val_last]
  have h1 : ((square l).I 1).b (Fin.last _) x.2 = 3 := by
    change 4 * (((Fin.last 1 : Fin (1 + 1)) : ℕ) : ℝ) - 1 = 3
    norm_num [Fin.val_last]
  have h2 : ((square l).I 2).b (Fin.last _) x.2 = -1 := by
    change 4 * (((Fin.last 0 : Fin (0 + 1)) : ℕ) : ℝ) - 1 = -1
    norm_num [Fin.val_last]
  have ha : ∀ i, ((square l).I i).a 0 x.2 = -3 := fun i => by
    change 4 * (((0 : Fin ((square l).len i + 1)) : ℕ) : ℝ) - 3 = -3
    norm_num
  refine ⟨fun h => ⟨fun i => ?_, ?_⟩, fun ⟨h, hz⟩ i => ?_⟩
  · fin_cases i
    · exact ⟨(ha 0).symm.trans_lt (h 0).1, (h 0).2.trans_le h0.le⟩
    · exact ⟨(ha 1).symm.trans_lt (h 1).1, (h 1).2.trans_le h1.le⟩
  · exact ⟨(ha 2).symm.trans_lt (h 2).1, (h 2).2.trans_le h2.le⟩
  · fin_cases i
    · exact ⟨(ha 0).trans_lt (h 0).1, (h 0).2.trans_le h0.ge⟩
    · exact ⟨(ha 1).trans_lt (h 1).1, (h 1).2.trans_le h1.ge⟩
    · exact ⟨(ha 2).trans_lt hz.1, hz.2.trans_le h2.ge⟩

/-- The strand region of a square: the points over the gap. -/
theorem mem_tubeSpace_square {l : ℕ} {x : SpacePoint l} :
    x ∈ (square l).tubeSpace ↔
      Fin.init x.1 ∈ squareGap ∧ x.1 2 ∈ Ioo (-3 : ℝ) (-1) := by
  have key : ∀ i : Fin 2, (square l).InSlab i.castSucc x ↔
      x.1 i.castSucc ∈ Icc (-3 : ℝ) (-1) ∨ x.1 i.castSucc ∈ Icc (1 : ℝ) 3 := fun i => by
    fin_cases i <;>
    · refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ?_⟩
      · change 4 * ((j : ℕ) : ℝ) - 3 ≤ _ ∧ _ ≤ 4 * ((j : ℕ) : ℝ) - 1 at hj
        rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by
          have : (j : ℕ) < 1 + 1 := j.2
          omega) with h | h <;> rw [h] at hj <;> norm_num at hj
        · exact Or.inl hj
        · exact Or.inr hj
      · rcases h with h | h
        · refine ⟨(0 : Fin 2), ?_⟩
          change 4 * (((0 : Fin 2) : ℕ) : ℝ) - 3 ≤ _ ∧ _ ≤ 4 * (((0 : Fin 2) : ℕ) : ℝ) - 1
          norm_num at h ⊢
          exact h
        · refine ⟨(1 : Fin 2), ?_⟩
          change 4 * (((1 : Fin 2) : ℕ) : ℝ) - 3 ≤ _ ∧ _ ≤ 4 * (((1 : Fin 2) : ℕ) : ℝ) - 1
          norm_num at h ⊢
          exact h
  change x ∈ boxFamily (square l).I ∧ ¬ (square l).InSlab (0 : Fin 2).castSucc x ∧
    ¬ (square l).InSlab (1 : Fin 2).castSucc x ↔ _
  rw [mem_boxFamily_square, key, key, squareGap, mem_ofPred_eq, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Fin.init, mem_Ioo, mem_Icc, not_or, not_and_or, not_le]
  constructor
  · rintro ⟨⟨⟨h0, hz⟩, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h2⟩ <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
      rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> linarith
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, h2⟩,
      ⟨Or.inr h0.1, Or.inl h0.2⟩, Or.inr h1.1, Or.inl h1.2⟩

/-- Every point of the box of a square lies over its interval of the last direction. -/
theorem inSlab_square {l : ℕ} {x : SpacePoint l} (h : x.1 2 ∈ Icc (-3 : ℝ) (-1)) :
    (square l).InSlab 2 x :=
  ⟨(0 : Fin 1), by
    change 4 * (((0 : Fin 1) : ℕ) : ℝ) - 3 ≤ _ ∧ _ ≤ 4 * (((0 : Fin 1) : ℕ) : ℝ) - 1
    norm_num at h ⊢
    exact h⟩

/-- The pushforward along a constant map of vertices is that vertex. -/
theorem map_const_eq_vertex {l m : ℕ} (k : Fin (m + 1)) (s : ExtSimplex l) :
    ExtSimplex.map (OrderHom.const (Fin (l + 1)) k) s = ExtSimplex.vertex k := by
  refine ExtSimplex.ext (funext fun j => ?_)
  rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
  rcases eq_or_ne j k with rfl | h
  · exact (Finset.sum_filter_of_ne fun _ _ _ => rfl).trans
      (s.2.trans (Pi.single_eq_same (M := fun _ : Fin (m + 1) => ℝ) j 1).symm)
  · simp only [OrderHom.const_coe_coe, Function.const_apply]
    rw [Finset.filter_false_of_mem fun i _ => h.symm, Finset.sum_empty]
    exact (Pi.single_eq_of_ne (M := fun _ : Fin (m + 1) => ℝ) h 1).symm

/-- Framed pictures with equal sets that agree on them in map and frames are equal. -/
theorem FramedPictureCell.hom_ext_of_eqOn {J K : Cell}
    {f g : FramedPictureCell.mk J ⟶ FramedPictureCell.mk K}
    (hp : f.1.tube.param = g.1.tube.param) (hU : f.1.tube.U = g.1.tube.U)
    (hψ : ∀ x ∈ g.1.tube.U, f.1.tube.ψ x = g.1.tube.ψ x)
    (hF : ∀ x ∈ g.1.tube.U, ∀ t, f.1.frame x t = g.1.frame x t) : f = g := by
  refine Subtype.ext (Picture.ext (TubeMap.ext hp hU (funext fun x => ?_))
    (f.2.trans g.2.symm) (funext fun x => funext fun t => ?_))
  · by_cases hx : x ∈ g.1.tube.U
    · exact hψ x hx
    · exact (f.1.tube.eq_zero x (hU ▸ hx)).trans (g.1.tube.eq_zero x hx).symm
  · by_cases hx : x ∈ g.1.tube.U
    · exact hF x hx t
    · exact (f.1.frame_eq_zero x (hU ▸ hx) t).trans (g.1.frame_eq_zero x hx t).symm

/-- The point of a cell over a horizontal point, at a height and a vertex of the parameters. -/
def targetPoint {K : Cell} (k : Fin (K.dim + 1)) (y : Fin 2 → ℝ) (h : ℝ) : SpacePoint K.dim :=
  (Fin.snoc y h, ExtSimplex.vertex k)

/-- A homotopy, for the times from zero to one, of flat data of pictures of squares in a cell: the
vertex of the parameters, the open set, the horizontal map, the heights and the paths of frames. -/
structure FlatFamily (K : Cell) where
  /-- The vertex of the parameters of the cell. -/
  vertex : Fin (K.dim + 1)
  /-- The horizontal points and times of the strands. -/
  U : Set ((Fin 2 → ℝ) × ℝ)
  /-- The horizontal map. -/
  φ : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ
  /-- The heights. -/
  height : (Fin 2 → ℝ) × ℝ → ℝ
  /-- The paths of frames. -/
  frame : (Fin 2 → ℝ) × ℝ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  isOpen : IsOpen U
  mem_gap : ∀ v ∈ U, v.2 ∈ Icc (0 : ℝ) 1 → v.1 ∈ squareGap
  mem_tubeSpace : ∀ v ∈ U, v.2 ∈ Icc (0 : ℝ) 1 → targetPoint vertex (φ v) (height v) ∈ K.tubeSpace
  inSlab : ∀ v ∈ U, v.2 ∈ Icc (0 : ℝ) 1 → K.InSlab 2 (targetPoint vertex (φ v) (height v))
  exists_bounds : ∃ lo hi : ℝ, (K.I 2).a 0 (ExtSimplex.vertex vertex) < lo ∧
    hi < (K.I 2).b (Fin.last _) (ExtSimplex.vertex vertex) ∧
      ∀ v ∈ U, v.2 ∈ Icc (0 : ℝ) 1 → height v ∈ Icc lo hi
  smooth : ContDiffOn ℝ ∞ φ U
  smooth_height : ContDiffOn ℝ ∞ height U
  continuous_frame : ContinuousOn (fun p : ((Fin 2 → ℝ) × ℝ) × unitInterval => frame p.1 p.2)
    (U ×ˢ univ)
  deriv : ∀ v ∈ U, v.2 ∈ Icc (0 : ℝ) 1 → ∃ L : Matrix (Fin 2) (Fin 2) ℝ, L.det ≠ 0 ∧
    frame v 0 = blockMatrix L 0 ∧
      HasFDerivAt (fun y => φ (y, v.2)) (LinearMap.toContinuousLinearMap (Matrix.toLin' L)) v.1 ∧
        HasFDerivAt (fun y => height (y, v.2)) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) v.1
  det_pos : ∀ v ∈ U, v.2 ∈ Icc (0 : ℝ) 1 → ∀ t, 0 < t → 0 < (frame v t).det
  frame_one : ∀ v ∈ U, v.2 ∈ Icc (0 : ℝ) 1 → frame v 1 = 1
  proper : ∀ W ⊆ K.tubeSpace, IsCompact W →
    IsCompact {v | v ∈ U ∧ v.2 ∈ Icc (0 : ℝ) 1 ∧ targetPoint vertex (φ v) (height v) ∈ W}

namespace FlatFamily

variable {K : Cell} (H : FlatFamily K) {l : ℕ} (τ : ExtSimplex l → ℝ)

/-- The points of space over the set of a family. -/
def tubeSet : Set (SpacePoint l) :=
  {x | (Fin.init x.1, τ x.2) ∈ H.U ∧ x.1 2 ∈ Ioo (-3 : ℝ) (-1)}

/-- The tube map of a family: the horizontal map and the height. -/
def tubeFun : SpacePoint l → Fin 3 → ℝ :=
  (H.tubeSet τ).indicator fun x =>
    Fin.snoc (H.φ (Fin.init x.1, τ x.2)) (H.height (Fin.init x.1, τ x.2))

variable {τ} (hτ : ExtSimplex.IsSmooth τ) (hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1)

include hτ in
/-- The horizontal point and the time depend continuously on the point. -/
theorem continuous_horizontalTime :
    Continuous fun x : SpacePoint l => ((Fin.init x.1 : Fin 2 → ℝ), τ x.2) :=
  (show Continuous fun x : SpacePoint l => (Fin.init x.1 : Fin 2 → ℝ) from
    continuous_pi fun i => (continuous_apply (Fin.castSucc i)).comp continuous_fst).prodMk
      ((Cell.continuous_of_isSmooth hτ).comp continuous_snd)

include hτ in
/-- The set of the tube of a family is open. -/
theorem isOpen_tubeSet : IsOpen (H.tubeSet τ) :=
  (H.isOpen.preimage (continuous_horizontalTime hτ)).inter
      (isOpen_Ioo.preimage ((continuous_apply 2).comp continuous_fst))

/-- The point in the target of a point of the set of a family. -/
theorem target_eq {x : SpacePoint l} (hx : x ∈ H.tubeSet τ) :
    ((H.tubeFun τ x, ExtSimplex.map (OrderHom.const (Fin (l + 1)) H.vertex) x.2) :
        SpacePoint K.dim) =
      targetPoint H.vertex (H.φ (Fin.init x.1, τ x.2)) (H.height (Fin.init x.1, τ x.2)) :=
  Prod.ext (indicator_of_mem (s := H.tubeSet τ) hx fun y : SpacePoint l =>
    (Fin.snoc (H.φ (Fin.init y.1, τ y.2)) (H.height (Fin.init y.1, τ y.2)) : Fin 3 → ℝ))
    (map_const_eq_vertex _ _)

include hτ hτI in
/-- The derivative of the tube of a family is the block of the horizontal derivative. -/
theorem spaceJacobian_tubeFun {x : SpacePoint l} (hx : x ∈ H.tubeSet τ) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℝ, L.det ≠ 0 ∧
      H.frame (Fin.init x.1, τ x.2) 0 = blockMatrix L 0 ∧
      spaceJacobian (H.tubeFun τ) x = blockMatrix L 0 := by
  obtain ⟨L, hL, hf, hd, hh⟩ := H.deriv _ hx.1 (hτI x.2)
  refine ⟨L, hL, hf, ?_⟩
  set z := H.height (Fin.init x.1, τ x.2)
  let e : Fin 3 → ℝ := Pi.single (Fin.last 2) 1
  have he : (fun y => H.tubeFun τ (y, x.2)) =ᶠ[𝓝 x.1] fun y =>
      (Fin.snoc (H.φ (Fin.init y, τ x.2)) z : Fin 3 → ℝ) +
        (H.height (Fin.init y, τ x.2) - z) • e :=
    eventually_of_mem (((H.isOpen_tubeSet hτ).preimage
      (continuous_id.prodMk continuous_const)).mem_nhds hx) fun y hy => by
        refine (indicator_of_mem (s := H.tubeSet τ) hy _).trans (funext fun i => ?_)
        induction i using Fin.lastCases with
        | last => simp [e, -Fin.reduceLast]
        | cast i => simp [e, (Fin.castSucc_lt_last i).ne, -Fin.reduceLast]
  let init : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc
  have hi : HasFDerivAt (fun y : Fin 3 → ℝ => (Fin.init y : Fin 2 → ℝ)) init x.1 :=
    init.hasFDerivAt
  have h3 : HasFDerivAt (fun y : Fin 3 → ℝ => (Fin.snoc (H.φ (Fin.init y, τ x.2)) z : Fin 3 → ℝ))
      (horizontalIncl.comp
        ((LinearMap.toContinuousLinearMap (Matrix.toLin' L)).comp init)) x.1 :=
    HasFDerivAt.comp (f := fun y : Fin 3 → ℝ => H.φ (Fin.init y, τ x.2)) x.1
      (hasFDerivAt_snoc (H.φ (Fin.init x.1, τ x.2)) z)
      (HasFDerivAt.comp (g := fun y => H.φ (y, τ x.2)) x.1 hd hi)
  have h4 : HasFDerivAt (fun y : Fin 3 → ℝ => H.height (Fin.init y, τ x.2)) _ x.1 :=
    HasFDerivAt.comp (g := fun y => H.height (y, τ x.2)) x.1 hh hi
  rw [spaceJacobian, he.fderiv_eq]
  erw [(h3.add ((h4.sub_const z).smul_const e)).fderiv]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_apply, blockMatrix_mulVec, zero_mul]
  ext i
  induction i using Fin.lastCases with
  | last => simp [horizontalIncl_last, -Fin.reduceLast]
  | cast i =>
    simp [horizontalIncl_castSucc, init, -Fin.reduceLast]
    rfl

include hτ hτI in
/-- The tube of a family satisfies the conditions on tubes. -/
theorem isTubeMap_tubeFun :
    IsTubeMap (square l) K (OrderHom.const _ H.vertex) (H.tubeSet τ) (H.tubeFun τ) := by
  have hev : ∀ x ∈ H.tubeSet τ, H.tubeFun τ x =
      Fin.snoc (H.φ (Fin.init x.1, τ x.2)) (H.height (Fin.init x.1, τ x.2)) := fun x hx =>
    indicator_of_mem hx _
  have hslab : ∀ x ∈ H.tubeSet τ, K.InSlab 2
      (H.tubeFun τ x, ExtSimplex.map (OrderHom.const (Fin (l + 1)) H.vertex) x.2) := fun x hx => by
    rw [H.target_eq hx]
    exact H.inSlab _ hx.1 (hτI _)
  dsimp only [IsTubeMap]
  refine ⟨H.isOpen_tubeSet hτ, fun x hx => mem_tubeSpace_square.2
    ⟨H.mem_gap _ hx.1 (hτI _), hx.2⟩, fun x hx => indicator_of_notMem hx _,
    fun x hx => ?_, ?_, fun x hx w => ?_, fun x hx => ?_, fun x hx _ => ⟨hslab x hx, ?_⟩,
    fun x hx _ => ⟨hslab x hx, ?_, fun w => ?_⟩, fun L hL hLc => ?_, fun L hL hLc W hW hWc => ?_⟩
  · rw [H.target_eq hx]
    exact H.mem_tubeSpace _ hx.1 (hτI _)
  · obtain ⟨G, hG, hGτ⟩ := hτ
    have h1 : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) =>
        ((Fin.init v.1, G (retractToSimplex v.2).1) : (Fin 2 → ℝ) × ℝ) :=
      (show ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) => (Fin.init v.1 : Fin 2 → ℝ) from
        contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ (Fin.castSucc i)).comp contDiff_fst).prodMk
        (hG.comp ((contDiff_retractToSimplex l).comp contDiff_snd))
    have hmaps : ∀ v ∈ spaceRetract ⁻¹' H.tubeSet τ,
        ((Fin.init v.1, G (retractToSimplex v.2).1) : (Fin 2 → ℝ) × ℝ) ∈ H.U := fun v hv => by
      have := hv.1
      rw [← hGτ] at this
      exact this
    refine ContDiffOn.congr (f := fun v =>
        (Fin.snoc (H.φ (Fin.init v.1, G (retractToSimplex v.2).1))
      (H.height (Fin.init v.1, G (retractToSimplex v.2).1)) : Fin 3 → ℝ))
      (contDiffOn_pi.2 fun i => ?_) fun v hv => ?_
    · induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact H.smooth_height.comp h1.contDiffOn hmaps
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (contDiff_apply ℝ ℝ i).comp_contDiffOn (H.smooth.comp h1.contDiffOn hmaps)
    · rw [hev _ hv, hGτ]
      rfl
  · obtain ⟨L, hL, -, hJ⟩ := H.spaceJacobian_tubeFun hτ hτI hx
    refine ⟨Fin.snoc (L⁻¹ *ᵥ ![w 0, w 1]) 0, ?_, ?_⟩ <;>
    · rw [hJ, blockMatrix_mulVec]
      simp only [Fin.snoc_castSucc, Matrix.mulVec_mulVec]
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL)]
      simp [Fin.snoc]
  · obtain ⟨L, -, -, hJ⟩ := H.spaceJacobian_tubeFun hτ hτI hx
    rw [hJ, det_blockMatrix, mul_zero]
  · obtain ⟨L, -, -, hJ⟩ := H.spaceJacobian_tubeFun hτ hτI hx
    intro v
    rw [hJ, blockMatrix_mulVec, zero_mul]
    exact Fin.snoc_last (α := fun _ : Fin 3 => ℝ) _ _
  · obtain ⟨L, -, -, hJ⟩ := H.spaceJacobian_tubeFun hτ hτI hx
    intro v _
    rw [hJ, blockMatrix_mulVec, zero_mul]
    exact Fin.snoc_last (α := fun _ : Fin 3 => ℝ) _ _
  · obtain ⟨L, hL, -, hJ⟩ := H.spaceJacobian_tubeFun hτ hτI hx
    refine ⟨Fin.snoc (L⁻¹ *ᵥ ![w 0, w 1]) 0, Fin.snoc_last (α := fun _ : Fin 3 => ℝ) _ _, ?_, ?_⟩
        <;>
    · rw [hJ, blockMatrix_mulVec]
      simp only [Fin.snoc_castSucc, Matrix.mulVec_mulVec]
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL)]
      simp [Fin.snoc]
  · obtain ⟨lo, hi, hlo, hhi, hb⟩ := H.exists_bounds
    set p := ExtSimplex.vertex H.vertex
    let C : Set (Fin 3 → ℝ) := pi univ (Fin.lastCases (Icc lo hi) fun i : Fin 2 =>
      Icc ((K.I i.castSucc).b 0 p) ((K.I i.castSucc).a (Fin.last _) p))
    refine ⟨(fun c => ((c, p) : SpacePoint K.dim)) '' C, ?_, ?_, fun x hx _ => ?_⟩
    · rintro _ ⟨c, hc, rfl⟩ i
      have := hc i (mem_univ i)
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at this
        exact ⟨hlo.trans_le this.1, this.2.trans_lt hhi⟩
      | cast i =>
        simp only [Fin.lastCases_castSucc] at this
        exact ⟨((K.I _).lt 0 p).trans_le this.1, this.2.trans_lt ((K.I _).lt _ p)⟩
    · refine (isCompact_univ_pi fun i => ?_).image (continuous_id.prodMk continuous_const)
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_last]
        exact isCompact_Icc
      | cast i => simpa using isCompact_Icc
    · have hT := H.mem_tubeSpace _ hx.1 (hτI x.2)
      refine ⟨_, fun i _ => ?_, (H.target_eq hx).symm⟩
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.snoc_last]
        exact hb _ hx.1 (hτI x.2)
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        have hbox := hT.1 i.castSucc
        have hns : ¬ K.InSlab i.castSucc
            (targetPoint H.vertex (H.φ (Fin.init x.1, τ x.2)) (H.height (Fin.init x.1, τ x.2))) :=
              by
          fin_cases i
          · exact hT.2.1
          · exact hT.2.2
        exact ⟨le_of_not_ge fun h => hns ⟨0, hbox.1.le, h⟩,
          le_of_not_ge fun h => hns ⟨Fin.last _, h, hbox.2.le⟩⟩
  · have hsub : W ⊆ K.tubeSpace := hW
    have hC := H.proper W hsub hWc
    have hS : IsCompact (L ∩ (fun x : SpacePoint l => ((Fin.init x.1 : Fin 2 → ℝ), τ x.2)) ⁻¹'
        {v | v ∈ H.U ∧ v.2 ∈ Icc (0 : ℝ) 1 ∧
          targetPoint H.vertex (H.φ v) (H.height v) ∈ W}) :=
      hLc.inter_right (hC.isClosed.preimage (continuous_horizontalTime hτ))
    convert hS using 1
    ext x
    constructor
    · rintro ⟨hx, hxL, hxW⟩
      rw [H.target_eq hx] at hxW
      exact ⟨hxL, hx.1, hτI _, hxW⟩
    · rintro ⟨hxL, hxU, -, hxW⟩
      have hx : x ∈ H.tubeSet τ := ⟨hxU, (mem_boxFamily_square.1 (hL hxL)).2⟩
      exact ⟨hx, hxL, by rw [H.target_eq hx]; exact hxW⟩

/-- The framed picture of a family along a function of the parameters. -/
def picture : FramedPictureCell.mk (square l) ⟶ FramedPictureCell.mk K :=
  ⟨⟨(⟨(OrderHom.const _ H.vertex, H.tubeSet τ, H.tubeFun τ), H.isTubeMap_tubeFun hτ hτI⟩, 1,
      (H.tubeSet τ).indicator fun x t => H.frame (Fin.init x.1, τ x.2) t), by
    dsimp only [IsFraming]
    refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t ht => ?_, fun x hx => ?_⟩
    · rw [indicator_of_notMem hx]
      rfl
    · refine ContinuousOn.congr (f := fun p : SpacePoint l × unitInterval =>
        H.frame (Fin.init p.1.1, τ p.1.2) p.2) ?_ fun p hp =>
          congrFun (indicator_of_mem hp.1 _) p.2
      exact H.continuous_frame.comp (((continuous_horizontalTime hτ).comp
        continuous_fst).prodMk continuous_snd).continuousOn fun p hp => ⟨hp.1.1, mem_univ _⟩
    · obtain ⟨L, -, hf, hJ⟩ := H.spaceJacobian_tubeFun hτ hτI hx
      rw [indicator_of_mem hx, hf]
      exact hJ.symm
    · rw [indicator_of_mem hx]
      exact H.det_pos _ hx.1 (hτI _) t ht
    · rw [indicator_of_mem hx, H.frame_one _ hx.1 (hτI _)]
      rfl⟩, rfl⟩

/-- The map of the picture of a family on its set. -/
theorem picture_ψ {x : SpacePoint l} (hx : x ∈ H.tubeSet τ) :
    (H.picture hτ hτI).1.tube.ψ x =
      Fin.snoc (H.φ (Fin.init x.1, τ x.2)) (H.height (Fin.init x.1, τ x.2)) :=
  indicator_of_mem (s := H.tubeSet τ) hx fun y : SpacePoint l =>
    (Fin.snoc (H.φ (Fin.init y.1, τ y.2)) (H.height (Fin.init y.1, τ y.2)) : Fin 3 → ℝ)

/-- The frames of the picture of a family on its set. -/
theorem picture_frame {x : SpacePoint l} (hx : x ∈ H.tubeSet τ) (t : unitInterval) :
    (H.picture hτ hτI).1.frame x t = H.frame (Fin.init x.1, τ x.2) t :=
  congrFun (indicator_of_mem (s := H.tubeSet τ) hx
    fun (y : SpacePoint l) u => H.frame (Fin.init y.1, τ y.2) u) t

end FlatFamily

end HigherFusion

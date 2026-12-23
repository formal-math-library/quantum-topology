import Canon.Lemmas.HigherFusion.Ribbon.Examples.Corners
import Canon.Lemmas.HigherFusion.Ribbon.Examples.LinearFrames

/-!
# Linear flat pictures

An affine isomorphism of a small part of the gap of the square onto the gap, with a path of
frames, is flat data of a picture of the square in itself.  Its element under a natural family
only depends on the orientation, and for the positive one it is that of the identity.

## Main definitions and results

* `HigherFusion.LinearMotion`: moving affine data, and their flat families.
* `HigherFusion.LinearFrame.sheets`: the flat data of linear data.
* `HigherFusion.GroupExample.IsNatural.linearValue_congr`: dependence on the orientation only.
* `HigherFusion.GroupExample.IsNatural.linearValue_eq_zero`: the positive orientation.
-/

open Set Filter Topology CategoryTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- The point of the square over a point of its gap at the middle height. -/
theorem targetPoint_square_mem {y : Fin 2 → ℝ} (hy : y ∈ squareGap) (k : Fin ((square 0).dim + 1)) :
    targetPoint k y (-2) ∈ (square 0).tubeSpace :=
  mem_tubeSpace_square.2 ⟨by rwa [show Fin.init (targetPoint k y (-2)).1 = y from Fin.init_snoc ..],
    by norm_num [targetPoint, Fin.snoc]⟩

/-- A point of the square at the middle height is over its gap only for points of the gap. -/
theorem mem_squareGap_of_targetPoint {y : Fin 2 → ℝ} {k : Fin ((square 0).dim + 1)} {z : ℝ}
    (h : targetPoint k y z ∈ (square 0).tubeSpace) : y ∈ squareGap := by
  have := (mem_tubeSpace_square.1 h).1
  rwa [show Fin.init (targetPoint k y z).1 = y from Fin.init_snoc ..] at this

/-- Moving affine maps of parts of the gap onto the gap, with paths of frames. -/
structure LinearMotion where
  /-- The linear parts. -/
  map : ℝ → Matrix (Fin 2) (Fin 2) ℝ
  /-- The zeros. -/
  point : ℝ → Fin 2 → ℝ
  /-- The paths of frames. -/
  path : ℝ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  smooth_map : ∀ i j, ContDiff ℝ ∞ fun t => map t i j
  smooth_point : ContDiff ℝ ∞ point
  continuous_path : Continuous (Function.uncurry path)
  isFramePath : ∀ t ∈ Icc (0 : ℝ) 1, IsFramePath (map t) (path t)
  det_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, (map t).det ≠ 0
  mem_gap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, map t *ᵥ (x - point t) ∈ squareGap → x ∈ squareGap

namespace LinearMotion

variable (P : LinearMotion)

/-- The affine maps are smooth. -/
theorem contDiff_affine :
    ContDiff ℝ ∞ fun v : (Fin 2 → ℝ) × ℝ => P.map v.2 *ᵥ (v.1 - P.point v.2) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (((P.smooth_map i 0).comp contDiff_snd).mul
    ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp
      (contDiff_fst.sub (P.smooth_point.comp contDiff_snd)))).add
      (((P.smooth_map i 1).comp contDiff_snd).mul
        ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp
          (contDiff_fst.sub (P.smooth_point.comp contDiff_snd))))

/-- The flat family of a motion. -/
def family : FlatFamily (square 0) where
  vertex := 0
  U := {v | P.map v.2 *ᵥ (v.1 - P.point v.2) ∈ squareGap}
  φ v := P.map v.2 *ᵥ (v.1 - P.point v.2)
  height _ := -2
  frame v := P.path v.2
  isOpen := by
    refine IsOpen.preimage P.contDiff_affine.continuous ?_
    simp only [squareGap, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  mem_gap v hv ht := P.mem_gap _ ht _ hv
  mem_tubeSpace v hv _ := targetPoint_square_mem hv _
  inSlab v _ _ := inSlab_square (by norm_num [targetPoint, Fin.snoc])
  exists_bounds := ⟨-2, -2,
    by change 4 * ((0 : ℕ) : ℝ) - 3 < -2; norm_num,
    by change (-2 : ℝ) < 4 * (((Fin.last 0 : Fin (0 + 1)) : ℕ) : ℝ) - 1; norm_num [Fin.val_last],
    fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩
  smooth := P.contDiff_affine.contDiffOn
  smooth_height := contDiffOn_const
  continuous_frame := (P.continuous_path.comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
  deriv v _ ht := by
    refine ⟨P.map v.2, P.det_ne_zero _ ht, (P.isFramePath _ ht).2.1, ?_, hasFDerivAt_const _ _⟩
    have e : (fun y : Fin 2 → ℝ => P.map v.2 *ᵥ (y - P.point v.2)) = fun y =>
        (Matrix.toLin' (P.map v.2)).toContinuousLinearMap y -
          P.map v.2 *ᵥ P.point v.2 := funext fun y => by simp [Matrix.mulVec_sub]
    dsimp only
    rw [e]
    exact (ContinuousLinearMap.hasFDerivAt _).sub_const _
  det_pos v _ ht := (P.isFramePath _ ht).2.2.2
  frame_one v _ ht := (P.isFramePath _ ht).2.2.1
  proper W hW hWc := by
    let Y : Set (Fin 2 → ℝ) := (fun q : SpacePoint 0 => Fin.init q.1) '' W
    have hY : IsCompact Y :=
      hWc.image (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_fst)
    let S : Set ((Fin 2 → ℝ) × ℝ) :=
      (fun p : (Fin 2 → ℝ) × ℝ => (P.point p.2 + (P.map p.2)⁻¹ *ᵥ p.1, p.2)) '' (Y ×ˢ Icc 0 1)
    have hS : IsCompact S := by
      refine (hY.prod isCompact_Icc).image_of_continuousOn fun p hp =>
        ContinuousAt.continuousWithinAt ?_
      have hm : Continuous P.map := continuous_matrix fun i j => (P.smooth_map i j).continuous
      have hinv : ContinuousAt (fun p : (Fin 2 → ℝ) × ℝ => (P.map p.2)⁻¹) p :=
        ContinuousAt.comp (g := fun A : Matrix (Fin 2) (Fin 2) ℝ => A⁻¹)
          (continuousAt_matrix_inv _ ((Ring.inverse_eq_inv' (G₀ := ℝ)) ▸
            continuousAt_inv₀ (P.det_ne_zero p.2 hp.2))) (hm.comp continuous_snd).continuousAt
      refine ContinuousAt.prodMk ((P.smooth_point.continuous.comp continuous_snd).continuousAt.add
        (continuousAt_pi.2 fun i => ?_)) continuous_snd.continuousAt
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have he := fun j => continuousAt_pi.1 (continuousAt_pi.1 hinv i) j
      exact ((he 0).mul ((continuous_apply 0).comp continuous_fst).continuousAt).add
        ((he 1).mul ((continuous_apply 1).comp continuous_fst).continuousAt)
    have hpt : Continuous fun v : (Fin 2 → ℝ) × ℝ =>
        (targetPoint (0 : Fin ((square 0).dim + 1)) (P.map v.2 *ᵥ (v.1 - P.point v.2)) (-2) :
          SpacePoint 0) := by
      refine (continuous_pi fun d => ?_).prodMk continuous_const
      induction d using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact continuous_const
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (continuous_apply i).comp P.contDiff_affine.continuous
    convert hS.inter_right (hWc.isClosed.preimage hpt) using 1
    ext v
    constructor
    · rintro ⟨-, ht, hvW⟩
      refine ⟨⟨(P.map v.2 *ᵥ (v.1 - P.point v.2), v.2), ⟨⟨_, hvW, Fin.init_snoc ..⟩, ht⟩, ?_⟩, hvW⟩
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.2 (P.det_ne_zero _ ht)), Matrix.one_mulVec, add_sub_cancel]
    · rintro ⟨⟨p, hp, rfl⟩, hvW⟩
      exact ⟨mem_squareGap_of_targetPoint (hW hvW), hp.2, hvW⟩

end LinearMotion

namespace LinearFrame

/-- The constant motion of linear data. -/
def motion (a : LinearFrame) : LinearMotion where
  map _ := a.map
  point _ := 0
  path _ := a.path
  smooth_map _ _ := contDiff_const
  smooth_point := contDiff_const
  continuous_path := a.isFramePath.1.comp continuous_snd
  isFramePath _ _ := a.isFramePath
  det_ne_zero _ _ := a.small.det_ne_zero
  mem_gap _ _ x hx := a.small x fun i => by
    have := hx i
    rw [sub_zero] at this
    exact abs_le.2 ⟨this.1.le, this.2.le⟩

/-- The flat data of linear data. -/
def sheets (a : LinearFrame) : FlatSheets (square 0) := a.motion.family.atTime 0

end LinearFrame

namespace GroupExample

variable {A : Type} [AddCommGroup A]

/-- The two ends of a motion have one element. -/
theorem squareValue_motion (δ : Family A (square 0)) (P : LinearMotion)
    (a : LinearFrame) (t : unitInterval) (hm : P.map t = a.map) (hp : P.point t = 0)
    (hγ : P.path t = a.path) :
    squareValue δ (P.family.atTime t) = squareValue δ a.sheets := by
  have hφ : ∀ x, P.map t *ᵥ (x - P.point t) = a.map *ᵥ (x - 0) := fun x => by rw [hm, hp]
  refine squareValue_congr δ rfl (Set.ext fun x => ?_) (fun x _ => hφ x) (fun _ _ => rfl)
    fun _ _ => hγ
  change P.map t *ᵥ (x - P.point t) ∈ squareGap ↔ a.map *ᵥ (x - 0) ∈ squareGap
  rw [hφ]

/-- Linked linear data have one element. -/
theorem IsNatural.linearValue_linked {δ : Family A (square 0)} (h : IsNatural δ)
    {a b : LinearFrame} (hab : a.Linked b) : squareValue δ a.sheets = squareValue δ b.sheets := by
  induction hab with
  | rel a b hs =>
    obtain ⟨L, Γ, hL, hΓ, hP, ha, ha', hb, hb'⟩ := hs
    let P : LinearMotion := ⟨L, fun _ => 0, Γ, hL, contDiff_const, hΓ, fun t ht => (hP t ht).2,
      fun t ht => (hP t ht).1.det_ne_zero, fun t ht x hx => (hP t ht).1 x fun i => by
        have := hx i
        rw [sub_zero] at this
        exact abs_le.2 ⟨this.1.le, this.2.le⟩⟩
    rw [← squareValue_motion δ P a 0 (by simpa using ha) rfl (by simpa using ha'),
      ← squareValue_motion δ P b 1 (by simpa using hb) rfl (by simpa using hb')]
    exact h.squareValue_eq P.family
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The element of linear data only depends on the orientation. -/
theorem IsNatural.linearValue_congr {δ : Family A (square 0)} (h : IsNatural δ) {a b : LinearFrame}
    (hab : 0 < a.map.det * b.map.det) : squareValue δ a.sheets = squareValue δ b.sheets :=
  h.linearValue_linked (LinearFrame.linked_of_det a b hab)

/-- The motion that stretches the identity twice. -/
def stretchMotion : LinearMotion where
  map t := (1 + Real.smoothTransition t) • 1
  point _ := 0
  path t s := blockMatrix (((1 - (s : ℝ)) * (1 + Real.smoothTransition t) + s) • 1) s
  smooth_map i j := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (contDiff_const.add Real.smoothTransition.contDiff).mul contDiff_const
  smooth_point := contDiff_const
  continuous_path := by
    have hc : Continuous fun x : ℝ × unitInterval =>
        (1 - (x.2 : ℝ)) * (1 + Real.smoothTransition x.1) + x.2 :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_const.add (Real.smoothTransition.continuous.comp continuous_fst))).add
          (continuous_subtype_val.comp continuous_snd)
    exact continuous_blockMatrix (hc.smul continuous_const) (by fun_prop)
  isFramePath t _ := by
    refine ⟨continuous_blockMatrix (by fun_prop) (by fun_prop), by simp, by simp [blockMatrix_one],
      fun s hs => ?_⟩
    have hs' : (0 : ℝ) < s := hs
    rw [det_blockMatrix, Matrix.det_smul, Matrix.det_one, mul_one]
    refine mul_pos (pow_pos ?_ _) hs'
    nlinarith [Real.smoothTransition.nonneg t, s.2.2]
  det_ne_zero t _ := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by linarith [Real.smoothTransition.nonneg t])
  mem_gap t _ x hx i := by
    have := hx i
    rw [sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at this
    constructor <;> nlinarith [this.1, this.2, Real.smoothTransition.nonneg t]

/-- Positively oriented linear data have the element of the identity. -/
theorem IsNatural.linearValue_eq_zero {δ : Family A (square 0)} (h : IsNatural δ)
    (h1 : ∀ P Q, (δ (square 0) (𝟙 _)).1 P Q = 0) {a : LinearFrame} (ha : 0 < a.map.det) :
    squareValue δ a.sheets = 0 := by
  let C := Shape.standard
  let M : Move C C :=
    { lo := C.gapLo
      hi := C.gapHi
      low := fun _ => -2
      high := fun _ => -2
      smooth_lo := fun i => (C.1 i.castSucc).smooth_b 0
      smooth_hi := fun i => (C.1 i.castSucc).smooth_a _
      smooth_low := ExtSimplex.isSmooth_const _
      smooth_high := ExtSimplex.isSmooth_const _
      gapLo_le := fun _ _ => le_rfl
      lo_lt_hi := C.gapLo_lt_gapHi
      le_gapHi := fun _ _ => le_rfl
      bottom_le := fun _ => by rw [(Shape.heights_standard _).1]; norm_num
      low_le_high := fun _ => le_rfl
      high_le := fun _ => by rw [(Shape.heights_standard _).2]; norm_num
      bottom_lt_high := fun _ => by rw [(Shape.heights_standard _).1]; norm_num
      low_lt_top := fun _ => by rw [(Shape.heights_standard _).2]; norm_num }
  have hs : ∀ i s, M.scale i s = 1 := fun i s => by
    simp only [Move.scale, M]
    rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
    exact div_self (sub_pos.2 (C.gapLo_lt_gapHi i _)).ne'
  have hσ : ∀ s, M.heightScale s = 0 := fun s => by simp [Move.heightScale, M]
  have hwin : ∀ x : SpacePoint 0, x ∈ M.window ↔
      Fin.init x.1 ∈ squareGap ∧ x.1 2 ∈ Ioo (-3 : ℝ) (-1) := fun x => by
    change (∀ i : Fin 2, _ ∈ Ioo (C.gapLo i x.2) (C.gapHi i x.2)) ∧
      _ ∈ Ioo (C.bottom x.2) (C.top x.2) ↔ _
    simp only [fun i => (Shape.gap_standard i x.2).1, fun i => (Shape.gap_standard i x.2).2,
      (Shape.heights_standard x.2).1, (Shape.heights_standard x.2).2, C]
    rfl
  let E := stretchMotion.family.atTime 0
  have hE : ∀ x : Fin 2 → ℝ, stretchMotion.map (0 : ℝ) *ᵥ (x - stretchMotion.point (0 : ℝ)) = x :=
    fun x => by simp [stretchMotion]
  have hcomp : M.picture ≫ 𝟙 _ = E.picture := by
    rw [Category.comp_id]
    have hU : M.picture.1.tube.U = E.picture.1.tube.U := by
      ext x
      refine (hwin x).trans ?_
      change _ ↔ ((stretchMotion.map (0 : ℝ) *ᵥ (Fin.init x.1 - stretchMotion.point (0 : ℝ)) ∈
        squareGap) ∧ True) ∧ _
      rw [hE, and_true]
    refine FramedPictureCell.hom_ext_of_eqOn (OrderHom.ext _ _ rfl) hU (fun x hx => ?_)
      fun x hx t => ?_
    · refine (M.picture_ψ (hU.ge hx)).trans (Eq.trans ?_ (E.constFamily.picture_ψ _ _ hx).symm)
      funext d
      induction d using Fin.lastCases with
      | last =>
        simp only [Move.affine, Fin.snoc_last, hσ, mul_zero, add_zero]
        rfl
      | cast i =>
        simp only [Move.affine, Fin.snoc_castSucc, hs, mul_one, M]
        change _ = (stretchMotion.map (0 : ℝ) *ᵥ (Fin.init x.1 - stretchMotion.point (0 : ℝ))) i
        rw [hE, Subsingleton.elim x.2 (ExtSimplex.vertex 0)]
        exact add_sub_cancel _ _
    · refine (M.picture_frame (hU.ge hx) t).trans
        (Eq.trans ?_ (E.constFamily.picture_frame _ _ hx t).symm)
      simp [Move.frameAt, hs, hσ, E, FlatSheets.constFamily, FlatFamily.atTime, LinearMotion.family,
        stretchMotion]
  have hend : IsSmall (stretchMotion.map 1) := by
    refine fun x hx i => abs_lt.1 ?_
    have := hx i
    simp [stretchMotion, Matrix.smul_mulVec, abs_mul] at this
    norm_num at this
    nlinarith [abs_nonneg (x i)]
  let b : LinearFrame :=
    ⟨stretchMotion.map 1, stretchMotion.path 1, hend, stretchMotion.isFramePath 1
      ⟨zero_le_one, le_rfl⟩⟩
  have hbdet : 0 < b.map.det := by simp [b, stretchMotion]
  rw [h.linearValue_congr (mul_pos ha hbdet),
    ← squareValue_motion δ stretchMotion b 1 (by simp [b]) rfl (by simp [b]),
    ← h.squareValue_eq, h.value_move_standard M (𝟙 _) hcomp]
  exact h1 _ _

end GroupExample

end HigherFusion

/-
The exterior of a knot with two meridional sutures closed up by an annulus.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Differential
import Canon.Lemmas.GaugeAnalysis.KnotClosure.TorusSlice
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.TopManifold.Corner

/-!
# The closure of the exterior of a knot by an annulus

The two inclusions and the dual function make a closure of the exterior of a tube with two
meridional sutures.  Its surface is the slice `b = -1` of the torus piece, a torus, in which the
middle circle of the annulus does not separate.

## Main definitions and results

* `GaugeAnalysis.KnotClosure.annulusClosure`: the closure.
* `GaugeAnalysis.KnotClosure.genus_annulusClosure`,
  `GaugeAnalysis.KnotClosure.hasNonseparatingCurve_annulusClosure`: its genus and its curve.
-/

open Set Filter Topology Real Function Module
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior

attribute [local instance] finrank_real_complex_fact'

/-- The boundary circle of the annulus at the suture `i`. -/
def annulusEdge (i : Fin 2) : C(Circle, Circle × unitInterval) :=
  ⟨fun z => (turnPoint i z, sideLevel i),
    (Continuous.subtype_mk ((contDiff_discPoint i).continuous.comp continuous_subtype_val) _).prodMk
      continuous_const⟩

/-- The turn of a circle is an involution. -/
theorem turnPoint_turnPoint (i : Fin 2) (z : Circle) : turnPoint i (turnPoint i z) = z :=
  Circle.ext (discPoint_discPoint i z)

/-- The two boundary circles make up the boundary of the annulus. -/
theorem boundary_eq_iUnion_annulusEdge :
    TopManifold.boundary 2 (Circle × unitInterval) = ⋃ i, range (annulusEdge i) := by
  rw [TopManifold.boundary_circle_prod_unitInterval]
  ext ⟨c, r⟩
  constructor
  · rintro (h | h)
    · exact mem_iUnion.2 ⟨0, turnPoint 0 c, Prod.ext (turnPoint_turnPoint 0 c) h.symm⟩
    · exact mem_iUnion.2 ⟨1, turnPoint 1 c, Prod.ext (turnPoint_turnPoint 1 c) h.symm⟩
  · intro h
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
    rw [← hz]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1}
  {T : Knot.Tube K} {oM : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The height of a boundary point of the exterior. -/
theorem heightFn_of_val {x : Shell T} {t : ℝ} {w : ℂ} (h : x.val = T 0 (t, w)) :
    heightFn x = (Circle.exp t : ℂ).im := by rw [heightFn, h, angleCoord_apply]

omit [CompactSpace M] in
/-- A point of the boundary as a point of the boundary of the exterior. -/
theorem mem_boundary_of_val {x : Shell T} {t : ℝ} {w : ℂ} (hw : ‖w‖ = 1) (h : x.val = T 0 (t, w)) :
    x ∈ (𝓡∂ 3).boundary (Shell T) :=
  (Shell.mem_boundary_iff x).2 ((levelFn_eq_zero_iff T _).2 ⟨t, w, hw, h.symm⟩)

/-- `R₊` is what goes to the top of the square. -/
theorem mem_rPlus_iff_top {hT : T.PreservesOrientation oM} {x : Shell T} {t : ℝ} {w : ℂ}
    (hw : ‖w‖ = 1) (h : x.val = T 0 (t, w)) :
    x ∈ (meridianSutures T oM hT).rPlus ↔ (squarePoint 1 (Circle.exp t : ℂ)).im = 1 := by
  rw [im_squarePoint_eq_one_iff (circle_re_sq_add _), ← heightFn_of_val h]
  exact and_iff_right (mem_boundary_of_val hw h)

/-- `R₋` is what goes to the bottom of the square. -/
theorem mem_rMinus_iff_bottom {hT : T.PreservesOrientation oM} {x : Shell T} {t : ℝ} {w : ℂ}
    (hw : ‖w‖ = 1) (h : x.val = T 0 (t, w)) :
    x ∈ (meridianSutures T oM hT).rMinus ↔ (squarePoint 1 (Circle.exp t : ℂ)).im = -1 := by
  rw [im_squarePoint_eq_neg_one_iff (circle_re_sq_add _), ← heightFn_of_val h]
  exact and_iff_right (mem_boundary_of_val hw h)

/-- Off the corners every point is smooth. -/
theorem isSmoothPoint_of_notMem_corners {hT : T.PreservesOrientation oM} {x : Shell T}
    (hx : x ∉ (meridianSutures T oM hT).corners) : IsSmoothPoint x := by
  intro t w h hw he
  have hre : sideFn x = (Circle.exp t : ℂ).re := by rw [sideFn, h, angleCoord_apply]
  have hq := circle_re_sq_add (Circle.exp t)
  have hne : sideFn x ≠ 0 := fun e => by
    rw [← hre, e] at he hq
    nlinarith
  obtain ⟨i, hi⟩ : ∃ i, 0 < sideSign i * sideFn x := by
    rcases hne.lt_or_gt with e | e
    exacts [⟨1, by simp [sideSign, e]⟩, ⟨0, by simp [sideSign, e]⟩]
  obtain ⟨p, hp⟩ := exists_collar_eq (mem_boundary_of_val hw h) hi
  refine hx (mem_iUnion.2 ⟨i, p, ?_, hp⟩)
  have h1 : heightFn x = p.2 * Real.cos (Real.arctan p.2) := by
    rw [← hp, heightFn_collar, Real.sin_arctan, Real.cos_arctan]; ring
  have h2 : sideFn x = sideSign i * Real.cos (Real.arctan p.2) := by rw [← hp, sideFn_collar]
  rw [← heightFn_of_val h, ← hre, h1, h2, mul_pow, sq (sideSign i), sideSign_mul_self, one_mul,
    mul_pow] at he
  have hc := pow_pos (Real.cos_arctan_pos p.2) 2
  exact sq_eq_one_iff.1 (mul_right_cancel₀ hc.ne' (by linarith))

omit [CompactSpace M] in
/-- A point of the exterior that goes to the surface is on the top or on the bottom. -/
theorem exists_of_surfaceDual_inclM {x : Shell T} (h : surfaceDual T (inclM x) = 1) :
    ∃ (t : ℝ) (w : ℂ), ‖w‖ = 1 ∧ x.val = T 0 (t, w) ∧
      ((squarePoint 1 (Circle.exp t : ℂ)).im = 1 ∨
        (squarePoint 1 (Circle.exp t : ℂ)).im = -1) := by
  rw [surfaceDual_inclM] at h
  obtain ⟨hle, hlt⟩ := abs_squareHeight_le T (x : ↥T.exterior).2
  rcases mem_exteriorInterior_or x with hi | ⟨t, w, hw, hx⟩
  · refine absurd h (neg_exp_ne_one (hlt ?_))
    by_cases hr : x.val ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, e⟩ := hr
      have hw := (apply_mem_exteriorInterior_iff T t w).1 (e ▸ hi)
      show shellLevel T x.val < 1
      rw [← e, (shell_data T).1]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    · show shellLevel T x.val < 1
      simp [shellLevel, show discCoord T x.val = 0 from extend_apply' _ _ _ hr]
  · refine ⟨t, w, hw, hx, ?_⟩
    have e : squareHeight T x.val = (squarePoint 1 (Circle.exp t : ℂ)).im := by
      rw [hx, squareHeight, (shell_data T).1, (shell_data T).2, hw, one_pow, inv_one,
        levelCut_of_ge (by norm_num), one_mul]
    rw [e] at h
    exact sq_eq_one_iff.1 (le_antisymm (squarePoint_mem one_pos le_rfl (circle_re_sq_add _)).2.1
      (not_lt.1 fun hl => neg_exp_ne_one ((sq_lt_one_iff_abs_lt_one _).1 hl) h))

/-- `exp (π i)` and `exp (-π i)` agree. -/
theorem exp_pi_mul_eq {s : ℝ} (hs : s = 1 ∨ s = -1) : Circle.exp (π * s) = Circle.exp π := by
  rcases hs with rfl | rfl
  · rw [mul_one]
  · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩

omit [CompactSpace M] in
/-- The top, and likewise the bottom, goes onto the slice `b = -1`. -/
theorem image_union_eq {s : ℝ} (hs : s = 1 ∨ s = -1) {A : Set (Shell T)}
    (hA : ∀ (x : Shell T) (t : ℝ) (w : ℂ), ‖w‖ = 1 → x.val = T 0 (t, w) →
      (x ∈ A ↔ (squarePoint 1 (Circle.exp t : ℂ)).im = s))
    (hAb : A ⊆ (𝓡∂ 3).boundary (Shell T)) :
    inclM '' A ∪ inclT '' {q | (q.1 : ℝ) = s} =
      (gluing T).inr '' {y | torusCoord 2 y.1 = Circle.exp π} := by
  have hslice : ∀ q : Closed T, q ∈ (gluing T).inr '' {y | torusCoord 2 y.1 = Circle.exp π} ↔
      surfaceDual T q = 1 := fun q => (surfaceDual_eq_one_iff T q).symm
  ext q
  rw [hslice]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨⟨r, p⟩, hr, rfl⟩)
    · obtain ⟨t, w, hw, e⟩ := (levelFn_eq_zero_iff T _).1 ((Shell.mem_boundary_iff x).1 (hAb hx))
      rw [inclM_of_norm_eq hw e.symm, ← e, surfaceDual_inr_eq_one_iff, coe_toPiece_boundary hw,
        squareInTorus, torusCoord_two, (hA x t w hw e.symm).1 hx, exp_pi_mul_eq hs]
    · rw [inclT, surfaceDual_inr_eq_one_iff]
      show torusCoord 2 (torusPoint _ _ _) = _
      rw [torusCoord_two, show ((r : ℝ)) = s from hr, exp_pi_mul_eq hs]
  · intro hq
    rcases (range_union_range (T := T)).ge (mem_univ q) with ⟨x, rfl⟩ | ⟨⟨r, p⟩, rfl⟩
    · obtain ⟨t, w, hw, hx, hv⟩ := exists_of_surfaceDual_inclM hq
      by_cases hvs : (squarePoint 1 (Circle.exp t : ℂ)).im = s
      · exact Or.inl ⟨x, (hA x t w hw hx).2 hvs, rfl⟩
      have hsp : squarePoint 1 (Circle.exp (-t) : ℂ) =
          starRingEnd ℂ (squarePoint 1 (Circle.exp t : ℂ)) := by
        rw [Circle.exp_neg, Circle.coe_inv_eq_conj]
        apply Complex.ext <;> simp [squarePoint, squareRadius]
      refine Or.inl ⟨boundaryPoint T (-t) w hw, (hA _ (-t) w hw rfl).2 ?_, ?_⟩
      · rw [hsp, Complex.conj_im]
        rcases hs with rfl | rfl <;> rcases hv with e | e <;> simp_all
      · rw [inclM_of_norm_eq hw rfl, inclM_of_norm_eq hw hx]
        refine congrArg _ (Subtype.ext ?_)
        show (toPiece T (T 0 (-t, w))).1 = (toPiece T x.val).1
        rw [hx, coe_toPiece_boundary hw, coe_toPiece_boundary hw, hsp, squareInTorus, squareInTorus,
          Complex.conj_re, Complex.conj_im]
        refine congrArg (torusPoint _ _) ?_
        rcases hv with e | e <;> rw [e]
        · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
        · exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
    · refine Or.inr ⟨(⟨s, abs_le.1 (by rcases hs with rfl | rfl <;> simp)⟩, p), rfl, ?_⟩
      rw [inclT, surfaceDual_inr_eq_one_iff] at hq
      replace hq : torusCoord 2 (torusPoint _ _ (Circle.exp (π * (r : ℝ)))) = Circle.exp π := hq
      rw [torusCoord_two] at hq
      refine congrArg (gluing T).inr (Subtype.ext ?_)
      show torusPoint _ _ (Circle.exp (π * s)) = torusPoint _ _ (Circle.exp (π * (r : ℝ)))
      rw [exp_pi_mul_eq hs, hq]

/-- The closure of the exterior with two meridional sutures by an annulus. -/
def annulusClosure (hT : T.PreservesOrientation oM) {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) :
    (meridianSutures T oM hT).Closure oY where
  T := Circle × unitInterval
  genusT := 0
  isOfType := Surface.isOfType_cylinder
  edge := annulusEdge
  edge_isEmbedding i := ((annulusEdge i).continuous.isClosedEmbedding fun z z' h => by
    have e : turnPoint i z = turnPoint i z' := congrArg Prod.fst h
    exact (turnPoint_turnPoint i z).symm.trans
      ((congrArg (turnPoint i) e).trans (turnPoint_turnPoint i z'))).isEmbedding
  edge_disjoint := by
    intro i j hij
    change Fin 2 at i j
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    have e := congrArg (fun q : Circle × unitInterval => (q.2 : ℝ)) h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      first | exact hij rfl | simp [annulusEdge, sideLevel] at e
  boundary_eq := boundary_eq_iUnion_annulusEdge
  inclM := ⟨inclM, continuous_inclM⟩
  inclT := ⟨inclT, continuous_inclT⟩
  glue i z t := inclT_edge i z t
  cover := range_union_range
  injOn_inclM_plus := injOn_inclM (Or.inr rfl) fun x t w hw h hx e =>
    hx ((mem_rMinus_iff_bottom (hT := hT) hw h).2 e)
  injOn_inclM_minus := injOn_inclM (Or.inl rfl) fun x t w hw h hx e =>
    hx ((mem_rPlus_iff_top (hT := hT) hw h).2 e)
  injOn_inclT_plus := injOn_inclT (Or.inr rfl)
  injOn_inclT_minus := injOn_inclT (Or.inl rfl)
  meet_plus := fun x hx t ht ⟨p, r⟩ h => by
    obtain ⟨i, hi⟩ := eq_sideLevel_of_inclM_eq_inclT h
    refine ⟨i, turnPoint i p, Prod.ext (turnPoint_turnPoint i p).symm hi, ?_⟩
    refine injOn_inclM (Or.inr rfl) (fun y t' w hw hy hy' e =>
      hy' ((mem_rMinus_iff_bottom (hT := hT) hw hy).2 e)) hx ?_ ?_
    · exact fun e => ht (le_antisymm
        (((meridianSutures T oM hT).mem_rMinus_iff i (turnPoint i p, (t : ℝ))).1 e) t.2.1)
    · refine h.trans ?_
      refine Eq.trans ?_ (inclT_edge i (turnPoint i p) t)
      rw [turnPoint_turnPoint, show r = sideLevel i from hi]
      rfl
  meet_minus := fun x hx t ht ⟨p, r⟩ h => by
    obtain ⟨i, hi⟩ := eq_sideLevel_of_inclM_eq_inclT h
    refine ⟨i, turnPoint i p, Prod.ext (turnPoint_turnPoint i p).symm hi, ?_⟩
    refine injOn_inclM (Or.inl rfl) (fun y t' w hw hy hy' e =>
      hy' ((mem_rPlus_iff_top (hT := hT) hw hy).2 e)) hx ?_ ?_
    · exact fun e => ht (le_antisymm t.2.2
        (((meridianSutures T oM hT).mem_rPlus_iff i (turnPoint i p, (t : ℝ))).1 e))
    · refine h.trans ?_
      refine Eq.trans ?_ (inclT_edge i (turnPoint i p) t)
      rw [turnPoint_turnPoint, show r = sideLevel i from hi]
      rfl
  top_eq_bottom := (image_union_eq (Or.inl rfl) (fun _ _ _ hw h => mem_rPlus_iff_top hw h)
    fun _ h => h.1).trans (image_union_eq (Or.inr rfl)
      (fun _ _ _ hw h => mem_rMinus_iff_bottom (hT := hT) hw h) fun _ h => h.1).symm
  contMDiffOn_inclM := fun x hx =>
    (contMDiffAt_inclM (isSmoothPoint_of_notMem_corners hx)).contMDiffWithinAt
  positive x hx := by
    obtain ⟨A, hA, hAo⟩ := preservesAt_inclM hY (isSmoothPoint_of_notMem_corners hx)
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x) :=
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).adjustToOrientation
        ((shellOrientation T oM).toFun x)
    have hb : b.orientation = (shellOrientation T oM).toFun x :=
      Basis.orientation_adjustToOrientation _ _
    refine ⟨b, b.map A, hb, ?_, fun j => hA _⟩
    rw [Basis.orientation_map, hb]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  dual := surfaceDual T
  contMDiff_dual := contMDiff_surfaceDual T
  norm_dual := norm_surfaceDual T
  dual_eq_one y := (surfaceDual_eq_one_iff T y).trans (iff_of_eq (congrArg (y ∈ ·)
    (image_union_eq (Or.inl rfl) (fun _ _ _ hw h => mem_rPlus_iff_top (hT := hT) hw h)
      fun _ h => h.1).symm))
  dual_regular _ h := surfaceDual_regular T h
  dual_outward := fun x hx ν hν => by
    have hs : IsSmoothPoint x := isSmoothPoint_of_notMem_corners (hT := hT) fun h => hx.2 <| by
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨i, q, ?_, rfl⟩
      rcases hq with h | h <;> simp [h]
    obtain ⟨t, w, hw, e⟩ := (levelFn_eq_zero_iff T _).1 ((Shell.mem_boundary_iff x).1 hx.1.1)
    have hd := (contMDiffAt_inclM hs).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hF := (contMDiff_surfaceDual T (inclM x)).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hh : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : Shell T => squareHeight T y.val) x := by
      have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (squareHeight T) x.val := by
        rw [← e]
        exact contMDiffAt_squareHeight_apply T (norm_pos_iff.1 (by rw [hw]; exact one_pos))
          (hs.discriminant e.symm)
      exact (h1.comp x Shell.contMDiff_val.contMDiffAt).mdifferentiableAt (by simp)
    have hform : ∀ v : TangentSpace (𝓡∂ 3) x,
        Manifold.angularForm (𝓡 3) (surfaceDual T) (inclM x)
          (fun _ => mfderiv (𝓡∂ 3) (𝓡 3) inclM x v) =
        (1 / 2) * mvfderiv (𝓡∂ 3) (fun y : Shell T => squareHeight T y.val) x v := fun v => by
      rw [← angularForm_comp hF hd v, show surfaceDual T ∘ inclM =
        fun y : Shell T => -(Circle.exp (π * squareHeight T y.val) : ℂ) from
        funext surfaceDual_inclM]
      exact angularForm_neg_exp hh v
    have hx1 : squareHeight T x.val = 1 := by
      rw [← e, squareHeight, (shell_data T).1, (shell_data T).2, hw, one_pow, inv_one,
        levelCut_of_ge (by norm_num), one_mul]
      exact (mem_rPlus_iff_top hw e.symm).1 hx.1
    have hne : mvfderiv (𝓡∂ 3) (fun y : Shell T => squareHeight T y.val) x ≠ 0 := fun h0 => by
      refine surfaceDual_regular T (p := inclM x) ?_ ?_
      · rw [surfaceDual_inclM, hx1, mul_one, Circle.coe_exp, Complex.exp_pi_mul_I, neg_neg]
      · ext u
        obtain ⟨v, hv⟩ := (bijective_mfderiv_inclM hs).2 (u 0)
        rw [show u = fun _ => u 0 from funext fun i => by rw [Fin.eq_zero i], ← hv, hform, h0]
        simp
    show 0 < Manifold.angularForm (𝓡 3) (surfaceDual T) (inclM x) (fun _ => mfderiv _ _ inclM x ν)
    rw [hform]
    refine mul_pos one_half_pos ?_
    set f : Shell T → ℝ := fun y => squareHeight T y.val with hf
    have hfd : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => -f y) x = -mvfderiv (𝓡∂ 3) f x := mfderiv_neg
    have hneg := Manifold.IsOutwardPointing.mfderiv_neg (f := fun y => -f y) hh.neg
      (fun y => by
        simp only [hf, hx1]
        have hle : |squareHeight T y.val| ≤ 1 := (abs_squareHeight_le T (y : ↥T.exterior).2).1
        linarith [(abs_le.1 hle).2])
      (fun h0 => hne (neg_eq_zero.1 (hfd.symm.trans h0))) hν
    have hval : (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => -f y) x ν : ℝ) = -mvfderiv (𝓡∂ 3) f x ν :=
      DFunLike.congr_fun hfd ν
    exact neg_neg_iff_pos.1 (hval ▸ hneg)

/-- The surface of the closure is the slice. -/
theorem surface_annulusClosure (hT : T.PreservesOrientation oM)
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) :
    (annulusClosure hT hY).surface = (gluing T).inr '' {y | torusCoord 2 y.1 = Circle.exp π} :=
  image_union_eq (Or.inl rfl) (fun _ _ _ hw h => mem_rPlus_iff_top (hT := hT) hw h) fun _ h => h.1

omit [CompactSpace M] in
/-- The slice in the piece, as a part of the torus. -/
theorem image_val_slice :
    Subtype.val '' {y : piece | torusCoord 2 y.1 = Circle.exp π} =
      {y : T3 | torusCoord 2 y = Circle.exp π} :=
  Subset.antisymm (image_subset_iff.2 fun _ h => h) fun y h => ⟨⟨y, slice_subset_piece h⟩, h, rfl⟩

/-- The surface of the closure has genus one. -/
theorem genus_annulusClosure (hT : T.PreservesOrientation oM)
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) :
    (annulusClosure hT hY).genus = 1 := by
  unfold Sutured.SuturedManifold.Closure.genus
  rw [surface_annulusClosure,
    ← AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv
      ((gluing T).isOpenEmbedding_inr.isEmbedding.homeomorphImage _).toHomotopyEquiv,
    AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv
      (((IsEmbedding.subtypeVal).homeomorphImage
          {y : piece | torusCoord 2 y.1 = Circle.exp π}).trans
        (Homeomorph.setCongr image_val_slice)).toHomotopyEquiv,
    eulerCharacteristic_slice]
  norm_num

/-- The middle circle of the annulus does not separate the surface. -/
theorem hasNonseparatingCurve_annulusClosure (hT : T.PreservesOrientation oM)
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) :
    (annulusClosure hT hY).HasNonseparatingCurve := by
  let c : C(Circle, Circle × unitInterval) :=
    ⟨fun z => (z, ⟨1 / 2, by norm_num, by norm_num⟩), continuous_id.prodMk continuous_const⟩
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → IsConnected ((annulusClosure hT hY).surface \
      (annulusClosure hT hY).inclT '' {q | (q.1 : ℝ) = s ∧ q.2 ∈ range c}) := fun s hs => by
    have e : inclT '' {q : Icc (-1 : ℝ) 1 × (Circle × unitInterval) |
          (q.1 : ℝ) = s ∧ q.2 ∈ range c} = (gluing T).inr '' ({y | torusCoord 2 y.1 = Circle.exp π} ∩
            {y | torusCoord 1 y.1 = Circle.exp π}) := by
      ext y
      constructor
      · rintro ⟨⟨r, p⟩, ⟨hr, z, rfl⟩, rfl⟩
        refine ⟨annulusPoint (r, c z), ⟨?_, ?_⟩, rfl⟩
        · show torusCoord 2 (torusPoint _ _ _) = _
          rw [torusCoord_two, show (r : ℝ) = s from hr, exp_pi_mul_eq hs]
        · show torusCoord 1 (torusPoint _ _ _) = _
          rw [torusCoord_one]
          exact congrArg Circle.exp (show π / 2 * (1 + 2 * (1 / 2)) = π by ring)
      · rintro ⟨y, ⟨hb, ha⟩, rfl⟩
        refine ⟨(⟨s, abs_le.1 (by rcases hs with rfl | rfl <;> simp)⟩, c (torusCoord 0 y.1)),
          ⟨rfl, _, rfl⟩, congrArg _ (Subtype.ext ?_)⟩
        conv_rhs => rw [← torusPoint_torusCoord y.1, show torusCoord 1 y.1 = Circle.exp π from ha,
          show torusCoord 2 y.1 = Circle.exp π from hb]
        show torusPoint _ (Circle.exp (π / 2 * (1 + 2 * (1 / 2)))) (Circle.exp (π * s)) = _
        rw [show π / 2 * (1 + 2 * (1 / 2)) = π by ring, exp_pi_mul_eq hs]
        rfl
    show IsConnected (_ \ inclT '' _)
    rw [surface_annulusClosure]
    refine (congrArg (fun B => IsConnected (_ \ B)) e).mpr ?_
    rw [← image_sdiff (gluing T).inr_injective, sdiff_self_inter]
    refine IsConnected.image ?_ _ (gluing T).continuous_inr.continuousOn
    have e2 : Subtype.val '' ({y : piece | torusCoord 2 y.1 = Circle.exp π} \
        {y | torusCoord 1 y.1 = Circle.exp π}) = {y : T3 | torusCoord 2 y = Circle.exp π} \
          {y | torusCoord 1 y = Circle.exp π} :=
      Subset.antisymm (image_subset_iff.2 fun _ h => h)
        fun y h => ⟨⟨y, slice_subset_piece h.1⟩, h, rfl⟩
    refine ⟨?_, (IsInducing.subtypeVal.isPreconnected_image).1 (e2 ▸ isConnected_slice_diff.2)⟩
    obtain ⟨y, hy⟩ := isConnected_slice_diff.1
    exact ⟨⟨y, slice_subset_piece hy.1⟩, hy⟩
  refine ⟨c, (c.continuous.isClosedEmbedding fun z z' h => congrArg Prod.fst h).isEmbedding,
    ?_, key 1 (Or.inl rfl), key (-1) (Or.inr rfl)⟩
  change Disjoint _ (TopManifold.boundary 2 (Circle × unitInterval))
  rw [TopManifold.boundary_circle_prod_unitInterval]
  refine disjoint_left.2 ?_
  rintro _ ⟨z, rfl⟩ (h | h) <;>
    · have := congrArg Subtype.val (show (c z).2 = _ from h)
      norm_num [c] at this

end GaugeAnalysis.KnotClosure

end

/-
The genus-one trisection of the 4-sphere has the stabilising diagram.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Diagram
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Trisection
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# A diagram of genus one of the 4-sphere, with its curves

The torus of `HandleCalculus.Stabilising` has the tube `chart`, in which the three pieces are the
sectors, and the curves of `HandleCalculus.Stabilising.diagram` bound meridian discs of the three
faces.

* `HandleCalculus.Stabilising.exists_isDiagramOf`: the diagram is a diagram of the 4-sphere.
-/

open Set Metric Complex
open scoped Real ContDiff Manifold Topology
open Trisection.SphereTrisection (S4 plane cap capDiffeo)
open Trisection.TorusCurves (coord coord_proj coord_bijective)
open Manifold (FlatTorus)

noncomputable section

namespace HandleCalculus.Stabilising

/-- The plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The four coordinates of a point of the plane normal to the torus. -/
def normalVec (w : E2) : E4 := !₂[0, 0, w 0, w 1]

/-- The tube around the torus. -/
def tube (p : FlatTorus 2 × E2) : S4 :=
  chart (2 * π * FlatTorus.lift p.1 0) (2 * π * FlatTorus.lift p.1 1) (normalVec p.2)

theorem dirPoint_eq_coe_exp (t : ℝ) : dirPoint t = (Circle.exp t : ℂ) := by
  rw [dirPoint_eq_exp, Circle.coe_exp]

theorem dirPoint_eq_iff {s t : ℝ} : dirPoint s = dirPoint t ↔ Circle.exp s = Circle.exp t := by
  rw [dirPoint_eq_coe_exp, dirPoint_eq_coe_exp, Circle.ext_iff]

/-- The chart reads the two angles only through the points of the circle. -/
theorem chart_congr {m m' n n' : ℝ} {x y : E4}
    (h0 : Circle.exp (m + Real.arctan (x 0)) = Circle.exp (n + Real.arctan (y 0)))
    (h1 : Circle.exp (m' + Real.arctan (x 1)) = Circle.exp (n' + Real.arctan (y 1)))
    (h2 : normal x = normal y) : chart m m' x = chart n n' y := by
  rw [← dirPoint_eq_iff] at h0 h1
  simp only [chart, tubePoint, tubeVal, tubeSpace, squeeze, h0, h1, h2]

theorem exp_lift (q : FlatTorus 2) :
    (Circle.exp (2 * π * FlatTorus.lift q 0), Circle.exp (2 * π * FlatTorus.lift q 1)) =
      coord q := by
  rw [← coord_proj, FlatTorus.proj_lift]

theorem tube_proj (x w : E2) :
    tube (FlatTorus.proj x, w) = chart (2 * π * x 0) (2 * π * x 1) (normalVec w) := by
  have h := exp_lift (FlatTorus.proj x)
  rw [coord_proj, Prod.mk.injEq] at h
  exact chart_congr (by simpa [normalVec] using h.1) (by simpa [normalVec] using h.2) rfl

theorem bip_tube_zero (q : FlatTorus 2) : bip (tube (q, 0)) = 0 := by
  obtain ⟨t, -, h⟩ := exists_bip_chart (m := 2 * π * FlatTorus.lift q 0)
    (m' := 2 * π * FlatTorus.lift q 1) (normalVec 0)
  refine h.trans ?_
  rw [show normal (normalVec 0) = 0 by refine Complex.ext ?_ ?_ <;> simp [normal, normalVec],
    smul_zero]

theorem injective_tube : Function.Injective tube := by
  rintro ⟨q, w⟩ ⟨q', w'⟩ h
  set S := squeeze (2 * π * FlatTorus.lift q 0) (2 * π * FlatTorus.lift q 1) (normalVec w)
  set S' := squeeze (2 * π * FlatTorus.lift q' 0) (2 * π * FlatTorus.lift q' 1) (normalVec w')
  have hW : ‖S.2.2‖ < 1 / 2 := norm_squeeze_lt _
  have hW' : ‖S'.2.2‖ < 1 / 2 := norm_squeeze_lt _
  have hs : tubeSpace S.2.1 S.2.2 = tubeSpace S'.2.1 S'.2.2 := by
    rw [← spaceCoord_tubePoint hW, ← spaceCoord_tubePoint hW']
    exact congrArg (fun p : S4 => spaceCoord (p : E5)) h
  have e : S.2.2 = S'.2.2 := by
    rw [← transverse_tubeSpace (γ := S.2.1) (hW.trans (by norm_num)), hs,
      transverse_tubeSpace (hW'.trans (by norm_num))]
  have hnormal : normalVec w = normalVec w' := by
    refine (squeezeDiffeo 0 0).injOn (mem_univ _) (mem_univ _) ?_
    change squeeze 0 0 (normalVec w) = squeeze 0 0 (normalVec w')
    refine Prod.ext (by simp [squeeze, normalVec]) (Prod.ext (by simp [squeeze, normalVec]) e)
  have hw : w = w' := by
    refine PiLp.ext fun i => ?_
    have h2 := congrArg (fun v : E4 => v 2) hnormal
    have h3 := congrArg (fun v : E4 => v 3) hnormal
    simp [normalVec] at h2 h3
    fin_cases i <;> assumption
  subst hw
  have hz : zCoord (tubeVal S) = zCoord (tubeVal S') := by
    rw [← coe_tubePoint hW, ← coe_tubePoint hW']
    exact congrArg (fun p : S4 => zCoord (p : E5)) h
  rw [tubeVal, tubeVal, zCoord_assemble, zCoord_assemble, hs] at hz
  have h0 : dirPoint S.1 = dirPoint S'.1 :=
    smul_right_injective ℂ (Real.sqrt_pos.2
      (sub_pos.2 (heightSq_tubeSpace_lt (γ := S'.2.1) hW'))).ne' hz
  have hcoef : 0 < core * (1 - normSq S'.2.2) / normSq (1 - S'.2.2) := by
    refine div_pos (mul_pos core_pos ?_) (normSq_one_sub_pos (hW'.trans (by norm_num)))
    rw [sub_pos, ← Complex.sq_norm]
    nlinarith [norm_nonneg S'.2.2]
  have h1 := congrArg Prod.fst hs
  simp only [tubeSpace, e] at h1
  have h1' : dirPoint S.2.1 = dirPoint S'.2.1 := smul_right_injective ℂ hcoef.ne' h1
  simp [S, S', squeeze, normalVec, dirPoint_eq_iff] at h0 h1'
  exact Prod.ext (coord_bijective.1 (by rw [← exp_lift, ← exp_lift, h0, h1'])) rfl

/-- Coordinates near a point of the plane times the plane, in which `tube` is a chart. -/
def unroll (m m' : ℝ) : PartialDiffeomorph (𝓡 4) ((𝓡 2).prod (𝓡 2)) E4 (E2 × E2) ∞ where
  toFun y :=
    (!₂[(m + Real.arctan (y 0)) / (2 * π), (m' + Real.arctan (y 1)) / (2 * π)], !₂[y 2, y 3])
  invFun p := !₂[Real.tan (2 * π * p.1 0 - m), Real.tan (2 * π * p.1 1 - m'), p.2 0, p.2 1]
  source := univ
  target := {p | 2 * π * p.1 0 - m ∈ Ioo (-(π / 2)) (π / 2) ∧
    2 * π * p.1 1 - m' ∈ Ioo (-(π / 2)) (π / 2)}
  map_source' y _ := by
    have hpi := Real.pi_ne_zero
    constructor
    all_goals
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hpi), add_sub_cancel_left]
      exact Real.arctan_mem_Ioo _
  map_target' _ _ := mem_univ _
  left_inv' y _ := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [mul_div_cancel₀, Real.pi_ne_zero, Real.tan_arctan]
  right_inv' p hp := by
    obtain ⟨h0, h1⟩ := hp
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
    · fin_cases i <;>
        simp [Real.arctan_tan h0.1 h0.2, Real.arctan_tan h1.1 h1.2, Real.pi_ne_zero]
    · fin_cases i <;> simp
  open_source := isOpen_univ
  open_target := by
    refine (isOpen_Ioo.preimage (f := fun p : E2 × E2 => 2 * π * p.1 0 - m) ?_).inter
      (isOpen_Ioo.preimage (f := fun p : E2 × E2 => 2 * π * p.1 1 - m') ?_) <;> fun_prop
  contMDiffOn_toFun := by
    refine ContMDiff.contMDiffOn (ContMDiff.prodMk (ContDiff.contMDiff ?_) (ContDiff.contMDiff ?_))
    · refine contDiff_piLp' 2 fun i => ?_
      fin_cases i <;> simp <;>
        exact (contDiff_const.add (Real.contDiff_arctan.comp (by fun_prop))).div_const _
    · refine contDiff_piLp' 2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
  contMDiffOn_invFun p hp := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ContDiffAt.contMDiffAt (contDiffAt_piLp' 2 fun i => ?_) |>.contMDiffWithinAt
    have hc : ∀ t : ℝ, t ∈ Ioo (-(π / 2)) (π / 2) → ContDiffAt ℝ ∞ Real.tan t := fun t ht =>
      Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo ht).ne'
    fin_cases i
    · exact (hc _ hp.1).comp p
        (by fun_prop : ContDiff ℝ ∞ fun p : E2 × E2 => 2 * π * p.1 0 - m).contDiffAt
    · exact (hc _ hp.2).comp p
        (by fun_prop : ContDiff ℝ ∞ fun p : E2 × E2 => 2 * π * p.1 1 - m').contDiffAt
    · exact (by fun_prop : ContDiff ℝ ∞ fun p : E2 × E2 => p.2 0).contDiffAt
    · exact (by fun_prop : ContDiff ℝ ∞ fun p : E2 × E2 => p.2 1).contDiffAt

theorem tube_unroll (m m' : ℝ) (y : E4) :
    tube (Prod.map FlatTorus.proj id (unroll m m' y)) = chart m m' y := by
  have hpi := Real.pi_ne_zero
  refine (tube_proj _ _).trans (chart_congr ?_ ?_ ?_)
  · simp [normalVec, unroll, mul_div_cancel₀, hpi]
  · simp [normalVec, unroll, mul_div_cancel₀, hpi]
  · refine Complex.ext ?_ ?_ <;> simp [normal, normalVec, unroll]

theorem isLocalDiffeomorph_tube : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ tube := by
  rintro ⟨q, w⟩
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  have hy : unroll (2 * π * x 0) (2 * π * x 1) (normalVec w) = (x, w) := by
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
    · fin_cases i <;> simp [unroll, normalVec, Real.pi_ne_zero]
    · fin_cases i <;> simp [unroll, normalVec]
  suffices h : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ tube
      ((Prod.map FlatTorus.proj id ∘ unroll (2 * π * x 0) (2 * π * x 1)) (normalVec w)) by
    rwa [Function.comp_apply, hy] at h
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (I := 𝓡 4) ?_ ?_
  · refine IsLocalDiffeomorphAt.comp ((𝓡 2).prod (𝓡 2)) (FlatTorus 2 × E2)
      ⟨unroll _ _, mem_univ _, fun _ _ => rfl⟩ ?_
    exact (FlatTorus.isLocalDiffeomorph_proj ∞ _).prodMap
      ((Diffeomorph.refl (𝓡 2) E2 ∞).isLocalDiffeomorph _)
  · refine ⟨chartDiffeo (2 * π * x 0) (2 * π * x 1), source_chartDiffeo.ge (mem_univ _), ?_⟩
    exact fun y _ => tube_unroll _ _ y

theorem isOpenEmbedding_tube : Topology.IsOpenEmbedding tube :=
  isLocalDiffeomorph_tube.isLocalHomeomorph.isOpenEmbedding_of_injective injective_tube

theorem preimage_piece_tube (c : Fin 3) : tube ⁻¹' piece c = univ ×ˢ Trisection.sector c := by
  ext ⟨q, w⟩
  have h := Set.ext_iff.1 (chart_preimage_piece (m := 2 * π * FlatTorus.lift q 0)
    (m' := 2 * π * FlatTorus.lift q 1) c) (normalVec w)
  refine h.trans ?_
  have e : (!₂[normalVec w 2, normalVec w 3] : E2) = w :=
    PiLp.ext fun i => by fin_cases i <;> simp [normalVec]
  simp [sectorBlock, e]

theorem image_tube_zero : tube '' (univ ×ˢ {0}) = {p | bip p = 0} := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨⟨q, w⟩, ⟨-, rfl⟩, rfl⟩
    exact bip_tube_zero q
  · obtain ⟨m, m', hc⟩ := exists_chart_zero hp
    refine ⟨(FlatTorus.proj !₂[m / (2 * π), m' / (2 * π)], 0), ⟨mem_univ _, rfl⟩, ?_⟩
    rw [tube_proj, ← hc]
    have hpi := Real.pi_ne_zero
    refine chart_congr ?_ ?_ ?_
    · simp [normalVec]; congr 1; field_simp
    · simp [normalVec]; congr 1; field_simp
    · refine Complex.ext ?_ ?_ <;> simp [normal, normalVec]

/-- The turn of the normal plane by a quarter. -/
def planeQuarterTurn : E2 ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => !₂[-w 1, w 0]
      invFun := fun w => !₂[w 1, -w 0]
      map_add' := fun x y => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp; ring
      map_smul' := fun r x => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp
      left_inv := fun x => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp
      right_inv := fun x => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp }

/-- The reflection of the first coordinate of the normal plane. -/
def planeFlip : E2 ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => !₂[-w 0, w 1]
      invFun := fun w => !₂[-w 0, w 1]
      map_add' := fun x y => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp; ring
      map_smul' := fun r x => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp
      left_inv := fun x => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp
      right_inv := fun x => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp }

/-- The turn of the normal plane before the map onto the piece `c`. -/
def planeTurn : Fin 3 → E2 ≃L[ℝ] E2 :=
    ![ContinuousLinearEquiv.refl ℝ E2, planeQuarterTurn, planeFlip]

/-- The map of the model of the piece `c` before the turn. -/
def modelMap : Fin 3 → PartialDiffeomorph (𝓡 4) (𝓡 4) E4 S4 ∞ := ![capDiffeo, ringDiffeo, capDiffeo]

/-- The tube around the corner of the model `c`. -/
def cornerTube (c : Fin 3) (p : FlatTorus 2 × E2) : E4 :=
  (modelMap c).symm (tube (p.1, planeTurn c p.2))

theorem fin_three_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide

theorem tube_mem_target (c : Fin 3) (p : FlatTorus 2 × E2) : tube p ∈ (modelMap c).target := by
  fin_cases c
  · exact chart_mem_capTarget _
  · exact chart_mem_ringTarget _
  · exact chart_mem_capTarget _

theorem modelMap_cornerTube (c : Fin 3) (p : FlatTorus 2 × E2) :
    modelMap c (cornerTube c p) = tube (p.1, planeTurn c p.2) :=
  (modelMap c).right_inv (tube_mem_target c _)

theorem isLocalDiffeomorph_cornerTube (c : Fin 3) :
    IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ (cornerTube c) := fun p =>
  IsLocalDiffeomorphAt.comp (𝓡 4) E4
    (IsLocalDiffeomorphAt.comp (𝓡 4) S4
      (((Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞).prodCongr
        (planeTurn c).toDiffeomorph).isLocalDiffeomorph p) (isLocalDiffeomorph_tube _))
    ⟨(modelMap c).symm, tube_mem_target c _, fun _ _ => rfl⟩

theorem injective_cornerTube (c : Fin 3) : Function.Injective (cornerTube c) := fun p p' h => by
  have h' := injective_tube ((modelMap_cornerTube c p).symm.trans
    ((congrArg (modelMap c) h).trans (modelMap_cornerTube c p')))
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext h'.1 ((planeTurn c).injective h'.2)

theorem cornerTube_mem_iff (c : Fin 3) (p : FlatTorus 2 × E2) :
    cornerTube c p ∈ Trisection.model (params c) ↔ 0 ≤ p.2 1 := by
  have h := modelMap_cornerTube c p
  obtain ⟨t, ht, hb⟩ := exists_bip_chart (m := 2 * π * FlatTorus.lift p.1 0)
    (m' := 2 * π * FlatTorus.lift p.1 1) (normalVec (planeTurn c p.2))
  obtain ⟨s, hs, hh⟩ := chart_height (m := 2 * π * FlatTorus.lift p.1 0)
    (m' := 2 * π * FlatTorus.lift p.1 1) (normalVec (planeTurn c p.2))
  obtain rfl | rfl | rfl := fin_three_cases c
  · change cornerTube 0 p ∈ Trisection.model 0 ↔ _
    rw [cap_mem_iff, show cap (cornerTube 0 p) = _ from h, tube, hh,
      mul_nonneg_iff_of_pos_left hs]
    simp [normalVec, planeTurn]
  · have hsrc : cornerTube 1 p ∈ ringSource := ringDiffeo.map_target (tube_mem_target 1 _)
    have hre := congrArg re hb
    simp [bip, bipolar, normal, normalVec, planeTurn, planeQuarterTurn] at hre
    change cornerTube 1 p ∈ Trisection.model 1 ↔ _
    rw [mem_model_one_iff, ← spaceCoord_ring hsrc,
      show ring (cornerTube 1 p) = _ from h, tube]
    simp [planeTurn, planeQuarterTurn, normalVec] at hre ⊢
    constructor <;> intro hh <;> nlinarith
  · change cornerTube 2 p ∈ Trisection.model 0 ↔ _
    rw [cap_mem_iff, show cap (cornerTube 2 p) = _ from h, tube, hh,
      mul_nonneg_iff_of_pos_left hs]
    simp [normalVec, planeTurn, planeFlip]

theorem cornerTube_mem_frontier_iff (c : Fin 3) (p : FlatTorus 2 × E2) :
    cornerTube c p ∈ frontier (Trisection.model (params c)) ↔ p.2 1 = 0 := by
  have hl := (isLocalDiffeomorph_cornerTube c).isLocalHomeomorph
  have hev : IsOpenMap fun q : FlatTorus 2 × E2 => q.2 1 := by
    refine ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).isOpenMap fun r => ?_).comp
      isOpenMap_snd
    exact ⟨EuclideanSpace.single 1 r, by simp⟩
  have hpre : cornerTube c ⁻¹' Trisection.model (params c) =
      (fun q : FlatTorus 2 × E2 => q.2 1) ⁻¹' Ici 0 := Set.ext (cornerTube_mem_iff c)
  have h := hl.isOpenMap.preimage_frontier_eq_frontier_preimage hl.continuous
    (Trisection.model (params c))
  rw [hpre, ← hev.preimage_frontier_eq_frontier_preimage (by fun_prop), frontier_Ici] at h
  exact Set.ext_iff.1 h p

theorem mem_image_cornerTube_of_bip_eq_zero {c : Fin 3} {q : E4}
    (hq : q ∈ Trisection.model (params c)) (h0 : bip (pieceMap c q) = 0) :
    q ∈ cornerTube c '' (univ ×ˢ {0}) := by
  have hsrc : q ∈ (modelMap c).source := by
    fin_cases c
    · exact mem_univ q
    · exact model_one_subset_ringSource hq
    · exact mem_univ q
  have hG : bip (modelMap c q) = 0 := by
    fin_cases c
    · exact (isOpening_zero.bip_eq_zero_iff (image_cap.subset (mem_image_of_mem _ hq))).1 h0
    · exact (isOpening_one.bip_eq_zero_iff (image_ring.subset (mem_image_of_mem _ hq))).1 h0
    · refine (isOpening_zero.bip_eq_zero_iff (image_cap.subset (mem_image_of_mem _ hq))).1 ?_
      exact (map_eq_zero (starRingEnd ℂ)).1 ((bip_mirror _).symm.trans h0)
  obtain ⟨⟨x, w⟩, ⟨-, rfl⟩, hx⟩ := image_tube_zero.ge hG
  refine ⟨(x, 0), ⟨mem_univ _, rfl⟩, ?_⟩
  simp only [cornerTube, map_zero, hx]
  exact (modelMap c).left_inv hsrc

theorem cornerMap_normalVec {r θ : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ θ) (h1 : θ ≤ π) (c : Fin 3) :
    cornerMap c (normalVec (Trisection.polar r θ)) =
      normalVec (Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)) := by
  have e : (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) = (r : ℂ) * dirPoint θ := by
    refine Complex.ext ?_ ?_ <;> simp [dirPoint]
  rcases hr.eq_or_lt with rfl | hr
  · refine PiLp.ext fun i => ?_
    fin_cases i <;>
      simp [cornerMap, normalVec, Trisection.polar, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  · have harg : arg ((r : ℂ) * dirPoint θ) = θ := by
      rw [arg_real_mul _ hr, dirPoint_eq_exp, exp_mul_I,
        arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], h1⟩]
    refine PiLp.ext fun i => ?_
    fin_cases i <;>
      simp [cornerMap, normalVec, Trisection.polar, e, harg, norm_dirPoint, abs_of_pos hr]

theorem pieceMap_cornerTube (c : Fin 3) (x : FlatTorus 2) {r θ : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ θ)
    (h1 : θ ≤ π) :
    pieceMap c (cornerTube c (x, Trisection.polar r θ)) =
      tube (x, Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)) := by
  have h := modelMap_cornerTube c (x, Trisection.polar r θ)
  have hx : 0 ≤ normalVec (Trisection.polar r θ) 3 := by
    simpa [normalVec, Trisection.polar] using
      mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)
  refine Eq.trans ?_ (congrArg (chart _ _) (cornerMap_normalVec hr h0 h1 c))
  obtain rfl | rfl | rfl := fin_three_cases c
  · change openSphere (modelMap 0 _) = _
    rw [h]
    exact openSphere_chart hx
  · change middleSphere (modelMap 1 _) = _
    rw [h, show tube _ = chart _ _ (quarterTurn (normalVec (Trisection.polar r θ))) from
      congrArg (chart _ _) (PiLp.ext fun i => by
        fin_cases i <;> simp [normalVec, planeTurn, planeQuarterTurn, quarterTurn_apply])]
    exact middleSphere_chart hx
  · change mirror (openSphere (modelMap 2 _)) = _
    rw [h, show tube _ = chart _ _ (flipThird (normalVec (Trisection.polar r θ))) from
      congrArg (chart _ _) (PiLp.ext fun i => by
        fin_cases i <;> simp [normalVec, planeTurn, planeFlip, flipThird_apply])]
    exact mirror_openSphere_chart hx

theorem mem_piece_succ_iff (c : Fin 3) {p : S4} (hp : p ∈ piece (c + 2) ∩ piece c) :
    p ∈ piece (c + 1) ↔ bip p = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine bip_eq_zero_of_mem_iInter (mem_iInter.2 fun d => ?_)
    obtain rfl | rfl | rfl :=
      (by decide : ∀ c d : Fin 3, d = c + 2 ∨ d = c ∨ d = c + 1) c d
    exacts [hp.1, hp.2, h]
  · change plane (bip p) ∈ Trisection.sector (c + 1)
    rw [h]
    exact plane_zero_mem_sector _

/-- Each face is a handlebody of genus one, with the torus as its boundary. -/
theorem exists_homeomorph_face (c : Fin 3) :
    ∃ h : ↥(piece (c + 2) ∩ piece c) ≃ₜ Manifold3.handlebody 1,
      ∀ x : ↥(piece (c + 2) ∩ piece c), (x : S4) ∈ piece (c + 1) ↔
        (h x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 1) := by
  obtain ⟨g, U, -, hsub, hg, -, hinj, himg, hfr⟩ := exists_face c
  obtain ⟨e, he⟩ := Manifold3.exists_homeomorph_smoothHandlebody_handlebody 1
  have : CompactSpace (Manifold3.smoothHandlebody 1) :=
    have := isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody 1)
    e.symm.compactSpace
  let u : Manifold3.smoothHandlebody 1 ≃ ↥(piece (c + 2) ∩ piece c) :=
    (Equiv.Set.imageOfInjOn g _ hinj).trans (Equiv.setCongr himg)
  have hu : Continuous u :=
    Continuous.subtype_mk (hg.continuousOn.mono hsub).domRestrict _
  refine ⟨hu.homeoOfEquivCompactToT2.symm.trans e, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hu.homeoOfEquivCompactToT2.surjective x
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← he,
    mem_piece_succ_iff c (hu.homeoOfEquivCompactToT2 y).2]
  change g y ∈ {p | bip p = 0} ↔ _
  rw [← hfr, hinj.mem_image_iff (isCompact_iff_compactSpace.2 this).isClosed.frontier_subset y.2]

/-- The point of the torus on the curve of the colour `c` at the angle `t`. -/
theorem coe_tube_curve (c : Fin 3) (i : Fin 1) (t : ℝ) :
    (tube (diagramCurve c i (Circle.exp t), 0) : E5) =
      assemble (√(1 - core ^ 2) • dirPoint (diagramAngles c t).1)
        (core • dirPoint (diagramAngles c t).2, 0) := by
  have h := (exp_lift (diagramCurve c i (Circle.exp t))).trans (coord_diagramCurve c i t)
  rw [Prod.mk.injEq, ← dirPoint_eq_iff, ← dirPoint_eq_iff] at h
  rw [tube, chart, coe_tubePoint (norm_squeeze_lt _), tubeVal]
  have e : normal (normalVec 0) = 0 := by
    refine Complex.ext ?_ ?_ <;> simp [normal, normalVec]
  simp only [squeeze, e, smul_zero]
  simp [normalVec, tubeSpace, h.1, h.2, heightSq, norm_dirPoint, abs_of_pos core_pos]

/-- Each curve bounds a meridian disc of the face of its colour. -/
theorem exists_disc (c : Fin 3) (i : Fin 1) :
    ∃ F : closedBall (0 : ℂ) 1 → S4, Topology.IsEmbedding F ∧
      range F ⊆ piece (c + 2) ∩ piece c ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ piece (c + 1) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        F z = tube (diagramCurve c i u, 0) := by
  have hD : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  have hco : ∀ (z : closedBall (0 : ℂ) 1) {w : ℂ}, ‖w‖ = 1 →
      discCoord (torusPoint z w) = z ∧ circleCoord (torusPoint z w) = w ∧
        torusPoint z w ∈ torusDomain := fun z w hw => by
    obtain ⟨-, h2, h3⟩ := coords_torusPoint (re_pos_of_norm_le (hD z))
      (w := w) (fun h => by simp [h] at hw)
    refine ⟨h2, by simpa [hw] using h3,
      smoothHandlebody_one_subset ((mem_smoothHandlebody_one_iff _).2 (h2.symm ▸ hD z))⟩
  have key : ∀ (f : E3 → S4) (w : ℂ), ‖w‖ = 1 →
      (∀ q ∈ torusDomain, ContinuousAt f q) →
      InjOn f torusDomain →
      (∀ q, ‖discCoord q‖ ≤ 1 → q ∈ torusDomain →
        f q ∈ piece (c + 2) ∩ piece c ∧ (bip (f q) = 0 ↔ ‖discCoord q‖ = 1)) →
      (∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), (z : ℂ) = dirPoint t →
        f (torusPoint z w) = tube (diagramCurve c i (Circle.exp t), 0)) →
      ∃ F : closedBall (0 : ℂ) 1 → S4, Topology.IsEmbedding F ∧
        range F ⊆ piece (c + 2) ∩ piece c ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ piece (c + 1) ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
          F z = tube (diagramCurve c i u, 0) := by
    intro f w hw hf hinj hmem hbd
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw
    refine ⟨fun z => f (torusPoint z w), (Continuous.isClosedEmbedding ?_ ?_).isEmbedding, ?_,
      fun z => ?_, fun z u h => ?_⟩
    · exact continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (hf _ (hco z hw).2.2)
        ((contDiffAt_torusPoint (q := ((z : ℂ), w)) (re_pos_of_norm_le (hD z))
          hw0).continuousAt.comp (f := fun z : closedBall (0 : ℂ) 1 => ((z : ℂ), w))
          (by fun_prop))
    · intro z z' h
      have h' := congrArg discCoord (hinj (hco z hw).2.2 (hco z' hw).2.2 h)
      rw [(hco z hw).1, (hco z' hw).1] at h'
      exact Subtype.ext h'
    · rintro _ ⟨z, rfl⟩
      exact (hmem _ ((hco z hw).1.symm ▸ hD z) (hco z hw).2.2).1
    · obtain ⟨h1, h2⟩ := hmem _ ((hco z hw).1.symm ▸ hD z) (hco z hw).2.2
      rw [mem_piece_succ_iff c h1, h2, (hco z hw).1]
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      exact hbd z t (h.trans (dirPoint_eq_coe_exp t).symm)
  have hcap : ∀ t, capHeight (dirPoint t) = 0 := fun t => by
    rw [capHeight, norm_dirPoint, show (4 : ℝ) / 3 - 1 ^ 2 = 1 / 3 by norm_num,
      Real.sqrt_div zero_le_one, Real.sqrt_one, sub_self, mul_zero]
  have hround : InjOn roundFace torusDomain := fun a ha b hb e => by
    rw [← roundInv_roundFace ha, e, roundInv_roundFace hb]
  fin_cases c
  · refine key flatFace 1 norm_one (fun q hq => (contMDiffAt_flatFace hq).continuousAt)
      (fun a ha b hb e => by rw [← flatInv_flatFace ha, e, flatInv_flatFace hb])
      (fun q => flatFace_mem) fun z t h => Subtype.ext ?_
    obtain ⟨h1, h2, h3⟩ := hco z norm_one
    rw [coe_flatFace h3, flatVal, h1, h2, h, coe_tube_curve, norm_dirPoint, one_pow, mul_one,
      flatRadius_sq, sub_sub_cancel, Real.sqrt_sq core_pos.le]
    simp [diagramAngles, flatRadius, dirPoint_zero]
  · refine key roundFace 1 norm_one (fun q hq => (contMDiffAt_roundFace hq).continuousAt)
      hround (fun q => roundFace_mem) fun z t h => Subtype.ext ?_
    obtain ⟨h1, h2, h3⟩ := hco z norm_one
    rw [coe_roundFace h3, roundVal, h1, h2, h, coe_tube_curve, capSpace, hcap]
    simp [diagramAngles, heightSq, norm_dirPoint, dirPoint_zero]
  · have hn : ‖(-1 : ℂ)‖ = 1 := by simp
    refine key (mirror ∘ roundFace) (-1) hn
      (fun q hq => (contMDiff_mirror _).continuousAt.comp (contMDiffAt_roundFace hq).continuousAt)
      (mirrorDiffeo.injective.comp_injOn hround) (fun q hq hU => ?_) fun z t h => Subtype.ext ?_
    · obtain ⟨h1, h2⟩ := roundFace_mem hq hU
      obtain ⟨m0, m1, -⟩ := image_mirror_piece
      refine ⟨?_, by rw [Function.comp_apply, bip_mirror, map_eq_zero, h2]⟩
      exact ⟨m1.subset (mem_image_of_mem _ h1.2), m0.subset (mem_image_of_mem _ h1.1)⟩
    · obtain ⟨h1, h2, h3⟩ := hco z hn
      change assemble (zCoord _) _ = _
      rw [coe_roundFace h3, roundVal, h1, h2, h, coe_tube_curve, capSpace, hcap]
      simp [diagramAngles, heightSq, norm_dirPoint,
        show dirPoint π = -1 by simp [dirPoint_eq_exp, exp_pi_mul_I], zCoord_assemble,
        spaceCoord_assemble]

/-- The 4-sphere, oriented so that the tube preserves orientation, has the diagram. -/
theorem of_preserves {o : Manifold.Orientation (𝓡 4) S4}
    (ho : ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves o tube) :
    Trisection.IsDiagramOf diagram { carrier := S4, orientation := o } := by
  refine ⟨tube, piece, isOpenEmbedding_tube, isLocalDiffeomorph_tube, ho,
    isTrisection_piece.iUnion_eq, preimage_piece_tube, ?_,
    fun c => ⟨⟨pieceMap c, cornerTube c, continuousOn_pieceMap c, injOn_pieceMap c,
      image_pieceMap c, fun q => isLocalDiffeomorphAt_pieceMap c q.2.1 fun h =>
        q.2.2 (mem_image_cornerTube_of_bip_eq_zero q.2.1 h),
      fun p => isLocalDiffeomorph_cornerTube c p.1, (injective_cornerTube c).injOn,
      fun x w hw => ⟨(cornerTube_mem_iff c (x, w)).2 hw.2, cornerTube_mem_frontier_iff c (x, w)⟩,
      fun x r θ hr _ h0 h1 => pieceMap_cornerTube c x hr h0 h1⟩,
      exists_homeomorph_face c, exists_disc c⟩⟩
  refine Eq.trans ?_ (iInter_piece_eq.trans image_tube_zero.symm)
  ext p
  simp [Fin.forall_fin_succ, and_assoc]

/-- The diagram is a diagram of the 4-sphere with one of its orientations. -/
theorem exists_isDiagramOf :
    ∃ o : Manifold.Orientation (𝓡 4) S4,
      Trisection.IsDiagramOf diagram { carrier := S4, orientation := o } := by
  have h : PreconnectedSpace (FlatTorus 2) := ⟨by
    rw [← FlatTorus.proj_surjective.range_eq]
    exact isPreconnected_range FlatTorus.continuous_proj⟩
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (n := ∞)
    ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2))
    (Manifold.sphereOrientation 4) (f := tube) (by simp) isPreconnected_univ
    (fun q _ => isLocalDiffeomorph_tube q) with h | h
  · exact ⟨Manifold.sphereOrientation 4, of_preserves fun q => h q (mem_univ q)⟩
  · exact ⟨-Manifold.sphereOrientation 4, of_preserves fun q => h q (mem_univ q)⟩

end HandleCalculus.Stabilising

end

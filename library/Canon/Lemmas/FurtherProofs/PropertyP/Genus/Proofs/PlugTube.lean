/-
Neighbourhoods of tori in coverings of necks around banded surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Tube
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPoint

/-!
# Tori over the core of a band

The cyclic coverings `BandedSurface.piece` for two functions on the plane agree outside the tori
over the core of the band.  Neighbourhoods of these tori are products of a torus and a covering of
the plane.

## Main definitions

* `FurtherProofs.PropertyP.BandedSurface.IsTubeMap T τ`: neighbourhoods of the tori.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.exists_isTubeMap`
* `FurtherProofs.PropertyP.BandedSurface.exists_change`
-/

open scoped Manifold ContDiff
open Set Function Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

open Canon.Band (phase step contDiff_step phase_of_notMem_Icc)

/-- A root of the phase across a band. -/
def phaseRoot (k : ℕ) (h : ℝ) : ℂ := Complex.exp (2 * Real.pi * step h / k * Complex.I)

theorem phaseRoot_pow (k : ℕ) [NeZero k] (h : ℝ) : phaseRoot k h ^ k = phase h := by
  rw [phaseRoot, ← Complex.exp_nat_mul, phase, Circle.coe_exp]
  congr 1
  push_cast
  field_simp [NeZero.ne (k : ℂ)]

theorem phaseRoot_ne_zero (k : ℕ) (h : ℝ) : phaseRoot k h ≠ 0 := Complex.exp_ne_zero _

theorem continuous_phaseRoot (k : ℕ) : Continuous (phaseRoot k) := by
  have := contDiff_step.continuous
  unfold phaseRoot
  fun_prop

namespace BandedSurface

variable (B : BandedSurface) {V : ℂ → ℂ} (hV : IsPlaneFun V) (k : ℕ) [NeZero k]

/-- The square roots on the covering. -/
def labelRoot (i : Fin 2) (x : B.piece hV k) : ℂ :=
  (B.isLabelling hV k).root SurfaceNeck.finrank_neck (B.isLocalFrameOn hV k) i x

variable {B hV k}

/-- A point of the covering is given by a point of the product and roots. -/
theorem piece_ext {x y : B.piece hV k} (h : (B.base hV k x).proj = (B.base hV k y).proj)
    (h' : (B.base hV k x).root = (B.base hV k y).root)
    (h'' : ∀ i, B.labelRoot hV k i x = B.labelRoot hV k i y) : x = y :=
  IsLabelling.ext (RootSpace.ext h h') h''

omit [NeZero k] in
theorem hole_band (ζ : ℂ) (q : ℝ × ℝ) :
    B.hole hV (ζ, B.band q) = phase q.2 * V (q.2 + planeTime ζ * Complex.I) :=
  bandExtend_apply B.isAnnularBand
    (fun p : ℂ × ℝ => phase p.2 * V (p.2 + planeTime p.1 * Complex.I)) ζ q

instance : Nonempty (B.piece hV k) := by
  have h1 : B.hole hV (1, B.band (0, 3)) = 1 ^ k := by
    rw [hole_band, phase_of_notMem_Icc (by norm_num), hV.eq_one _ (by simp [planeTime])]
    simp
  have h2 : RootSpace.mk (1, B.band (0, 3)) 1 one_ne_zero h1 ∈ B.region hV k := by
    show Real.exp (-1) < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < Real.exp 1
    rw [norm_one]
    exact ⟨Real.exp_lt_one_iff.2 (by norm_num), Real.one_lt_exp_iff.2 one_pos⟩
  obtain ⟨x, -⟩ := (IsLabelling.range_base (hA := B.isLabelling hV k)
    (hE := SurfaceNeck.finrank_neck) (he := B.isLocalFrameOn hV k)).superset h2
  exact ⟨x⟩

omit [NeZero k] in
include hV in
/-- Plane functions do not see the bound of the time. -/
theorem _root_.FurtherProofs.PropertyP.IsPlaneFun.apply_tubeTime (z : ℂ) :
    V (z.re + tubeTime z.im * Complex.I) = V z := by
  rcases le_or_gt |z.im| 3 with h | h
  · rw [tubeTime_eq_self h, Complex.re_add_im]
  · have h1 : 3 ≤ |tubeTime z.im| := by
      have h3 : tubeTime 3 = 3 := tubeTime_eq_self (by norm_num)
      have h4 : tubeTime (-3) = -3 := tubeTime_eq_self (by norm_num)
      rcases lt_abs.1 h with h2 | h2
      · exact le_abs.2 (Or.inl (h3.symm.le.trans (strictMono_tubeTime.monotone h2.le)))
      · have h5 := strictMono_tubeTime.monotone (show z.im ≤ -3 by linarith)
        exact le_abs.2 (Or.inr (by linarith))
    rw [hV.eq_one _ (h.le.trans (Complex.abs_im_le_norm z)), hV.eq_one]
    refine h1.trans (Eq.trans_le ?_ (Complex.abs_im_le_norm _))
    simp

omit [NeZero k] in
theorem hole_point (T : B.neck.Tube) (hT : T.band = B.band) (p : (Fin 2 → ℝ) × ℂ) :
    B.hole hV (T.point p) = phase p.2.re * V p.2 := by
  have h1 : (T.point p).2 = B.band (p.1 1, p.2.re) := congrFun hT _
  refine (congrArg (fun s => B.hole hV ((T.point p).1, s)) h1).trans ((hole_band _ _).trans ?_)
  rw [T.planeTime_point, hV.apply_tubeTime]

/-- The map `τ` gives neighbourhoods of the tori over the core of the band in the covering. -/
structure IsTubeMap (T : B.neck.Tube) {Z : PuncturedPlane k} {n : Fin 2 → ℤ}
    (τ : (torusHalf Z n).toPiece → B.piece hV k) : Prop where
  isPart : Piece.IsPart τ
  proj_base (p : RootSpace k Z.toFun × EuclideanSpace ℝ (Fin 2)) :
    (B.base hV k (τ (torusPiece.mk n Z.isLocalFrameOn_frame p))).proj = T.point (torusPlane p)
  root_base (p : RootSpace k Z.toFun × EuclideanSpace ℝ (Fin 2)) :
    (B.base hV k (τ (torusPiece.mk n Z.isLocalFrameOn_frame p))).root =
      p.1.root * phaseRoot k p.1.proj.re
  labelRoot (i : Fin 2) (p : RootSpace k Z.toFun × EuclideanSpace ℝ (Fin 2)) :
    B.labelRoot hV k i (τ (torusPiece.mk n Z.isLocalFrameOn_frame p)) = T.root i (torusPlane p)

variable (hV) in
/-- **Neighbourhoods of the tori over the core of the band.** -/
theorem exists_isTubeMap (T : B.neck.Tube) (hT : T.band = B.band) {Z : PuncturedPlane k}
    (hZ : ⇑Z.toFun = V) (n : Fin 2 → ℤ) :
    ∃ τ : (torusHalf Z n).toPiece → B.piece hV k, IsTubeMap T τ := by
  let g (p : RootSpace k Z.toFun × EuclideanSpace ℝ (Fin 2)) : RootSpace k (B.hole hV) :=
    .mk (T.point (torusPlane p)) (p.1.root * phaseRoot k p.1.proj.re)
      (mul_ne_zero p.1.root_ne_zero (phaseRoot_ne_zero k _)) (by
        refine (hole_point T hT _).trans ?_
        rw [mul_pow, p.1.root_pow, phaseRoot_pow, hZ]
        exact mul_comm _ _)
  have hG : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
      fun p : RootSpace k Z.toFun × EuclideanSpace ℝ (Fin 2) => T.point (torusPlane p) := fun p =>
    (isLocalDiffeomorph_torusPlane p).comp (𝓘(ℝ, ℂ).prod (𝓡 2)) (ℂ × B.neck)
      (T.isLocalDiffeomorph_point _)
  have hg : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ g :=
    RootSpace.contMDiff_iff.2 ⟨hG.contMDiff, (RootSpace.continuous_root.comp continuous_fst).mul
      ((continuous_phaseRoot k).comp (Complex.continuous_re.comp
        (RootSpace.continuous_proj.comp continuous_fst)))⟩
  have : Nonempty ((B.isLabelling hV k).piece SurfaceNeck.finrank_neck (B.isLocalFrameOn hV k)) :=
    inferInstanceAs (Nonempty (B.piece hV k))
  have hρ (i) (p : RootSpace k Z.toFun × EuclideanSpace ℝ (Fin 2)) :
      T.root i (torusPlane p) ^ 2 = B.label hV k i (g p) := by
    refine (T.root_sq i _).trans ?_
    fin_cases i
    · exact one_mul _
    · rfl
  have hper (p : RootSpace k Z.toFun) (s s' : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ)
      (h : ∀ i, (s' i : ℝ) = s i + m i) : g (p, s') = g (p, s) ∧ ∀ i,
        T.root i (torusPlane (p, s')) = (-1) ^ m i * T.root i (torusPlane (p, s)) :=
    ⟨RootSpace.ext (T.point_eq_iff.2 ⟨rfl, fun i => ⟨m i, h i⟩⟩) rfl, fun i =>
      T.root_add_int i _ _ _ m h⟩
  have hgi (p p') (h : g p = g p') : p.1 = p'.1 ∧ ∀ i, ∃ m : ℤ, p.2 i = p'.2 i + m := by
    obtain ⟨h1, h2⟩ := T.point_eq_iff.1 (congrArg RootSpace.proj h)
    have h1 : p.1.proj = p'.1.proj := h1
    have h3 : p.1.root * phaseRoot k p.1.proj.re = p'.1.root * phaseRoot k p'.1.proj.re :=
      congrArg RootSpace.root h
    rw [h1] at h3
    exact ⟨RootSpace.ext h1 (mul_right_cancel₀ (phaseRoot_ne_zero k _) h3), h2⟩
  have hM (p) : ∃ M : Matrix (Fin 4) (Fin 4) ℝ, 0 < M.det ∧ ∀ i,
      (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) g p (stableFrame Z.frame torusNormal
        (torusTangent n) i (p.1, FlatTorus.proj p.2) : ℂ × EuclideanSpace ℝ (Fin 2)) :
          ℂ × EuclideanSpace ℝ (Fin 2)) = ∑ j, M i j • VectorField.mpullback (𝓘(ℝ, ℂ).prod (𝓡 2))
            (𝓘(ℝ, ℂ).prod (𝓡 2)) (RootSpace.proj : RootSpace k (B.hole hV) → ℂ × B)
              (stableFrame planeFrame B.normal B.tangent j) (g p) := by
    refine ⟨Z.torusMatrix n (torusPlane p) 1 * T.matrix (torusPlane p), ?_, fun i => ?_⟩
    · rw [Matrix.det_mul]
      exact mul_pos (Z.det_torusMatrix_pos n _ _) (T.det_matrix_pos _)
    · refine mfderiv_eq_sum_of_comp (RootSpace.isLocalDiffeomorph_proj _ ∞ _) (fun k =>
        mfderiv_mpullback (RootSpace.isLocalDiffeomorph_proj _ ∞) _ _)
        ((hg p).mdifferentiableAt (by simp)) (G := fun p => T.point (torusPlane p))
        (.of_forall fun _ => rfl) ?_
      refine (mfderiv_comp_apply p ((T.isLocalDiffeomorph_point
        (torusPlane p)).contMDiffAt.mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_torusPlane p).contMDiffAt.mdifferentiableAt (by simp)) _).trans ?_
      rw [mfderiv_torusPlane]
      refine (map_sum (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓘(ℝ, ℂ).prod (𝓡 2)) T.point (torusPlane p))
        _ _).trans (Eq.trans ?_ (sum_smul_sum_smul _ _ _ _))
      exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
        (congrArg _ (T.mfderiv_point _ j))
  obtain ⟨τ, hτ, hτ'⟩ := exists_isPart_torusPiece (hA := B.isLabelling hV k)
    (hE := SurfaceNeck.finrank_neck) (he := B.isLocalFrameOn hV k) n Z.isLocalFrameOn_frame hg
    (fun p => T.point_mem _) (ρ := fun i p => T.root i (torusPlane p))
    (fun i => (T.continuous_root i).comp isLocalDiffeomorph_torusPlane.contMDiff.continuous)
    hρ hper hgi hM
  exact ⟨τ, hτ, fun p => congrArg RootSpace.proj (hτ' p).1, fun p => congrArg RootSpace.root
    (hτ' p).1, fun i p => (hτ' p).2 i⟩

/-! ### Another plane function -/

theorem continuous_labelRoot (i : Fin 2) : Continuous (B.labelRoot hV k i) :=
  IsLabelling.continuous_root (he := B.isLocalFrameOn hV k) i

theorem labelRoot_smul (g : Fin 2 → ℤˣ) (i : Fin 2) (x : B.piece hV k) :
    B.labelRoot hV k i (g • x) = (g i : ℤ) * B.labelRoot hV k i x := IsLabelling.root_smul g i x

theorem base_smul (g : Fin 2 → ℤˣ) (x : B.piece hV k) : B.base hV k (g • x) = B.base hV k x :=
  IsLabelling.base_smul g x

theorem contMDiff_base : ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (B.base hV k) :=
  IsLabelling.contMDiff_base

theorem isLocalDiffeomorph_proj_base : IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
    fun x => (B.base hV k x).proj := fun x =>
  (IsLabelling.isLocalDiffeomorph_base x).comp (𝓘(ℝ, ℂ).prod (𝓡 2)) (ℂ × B)
    (RootSpace.isLocalDiffeomorph_proj _ ∞ _)

theorem mfderiv_proj_base (x : B.piece hV k) (i : Fin 4) :
    mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) (fun x => (B.base hV k x).proj) x
      ((B.piece hV k).frame i x) =
        stableFrame planeFrame B.normal B.tangent i (B.base hV k x).proj := by
  have h1 := mfderiv_comp_apply (f := B.base hV k) (g := RootSpace.proj) x
    ((RootSpace.isLocalDiffeomorph_proj (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
      (B.base hV k x)).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_base x).mdifferentiableAt (by simp)) ((B.piece hV k).frame i x)
  exact h1.trans ((congrArg _ (IsLabelling.mfderiv_base_frame i x)).trans
    (mfderiv_mpullback (RootSpace.isLocalDiffeomorph_proj _ ∞) _ _))

variable {V' : ℂ → ℂ}

variable (B) in
/-- **Two plane functions** give coverings which agree where the maps across the band do. -/
theorem exists_change (hV : IsPlaneFun V) (hV' : IsPlaneFun V') (k : ℕ) [NeZero k] :
    ∃ f : B.piece hV k → B.piece hV' k,
      (∀ x, B.hole hV' (B.base hV k x).proj = B.hole hV (B.base hV k x).proj →
        (B.base hV' k (f x)).proj = (B.base hV k x).proj ∧
        (B.base hV' k (f x)).root = (B.base hV k x).root ∧
        ∀ i, B.labelRoot hV' k i (f x) = B.labelRoot hV k i x) ∧
      ∀ U : Set (B.piece hV k), IsOpen U → (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) →
        (∀ x ∈ U, B.hole hV' (B.base hV k x).proj = B.hole hV (B.base hV k x).proj) →
        Piece.IsPartOn f U := by
  have h (x : B.piece hV k) : ∃ y : B.piece hV' k,
      B.hole hV' (B.base hV k x).proj = B.hole hV (B.base hV k x).proj →
      (B.base hV' k y).proj = (B.base hV k x).proj ∧
      (B.base hV' k y).root = (B.base hV k x).root ∧
      ∀ i, B.labelRoot hV' k i y = B.labelRoot hV k i x := by
    by_cases hx : B.hole hV' (B.base hV k x).proj = B.hole hV (B.base hV k x).proj
    · obtain ⟨y, hy, hy'⟩ := IsLabelling.exists_root_eq (B.isLabelling hV' k)
        SurfaceNeck.finrank_neck (B.isLocalFrameOn hV' k)
        (w := .mk (B.base hV k x).proj (B.base hV k x).root (RootSpace.root_ne_zero _)
          (hx.trans (RootSpace.root_pow _).symm)) (IsLabelling.base_mem x)
        (r := fun i => B.labelRoot hV k i x) (fun i => (IsLabelling.root_sq i x).trans
          (by fin_cases i <;> rfl))
      exact ⟨y, fun _ => ⟨congrArg RootSpace.proj hy, congrArg RootSpace.root hy, hy'⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hx⟩
  choose f hf using h
  refine ⟨f, hf, fun U hU hUg hUh => ?_⟩
  have h1 : ContMDiffOn (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (fun x => (B.base hV' k (f x)).proj) U :=
    isLocalDiffeomorph_proj_base.contMDiff.contMDiffOn.congr fun x hx => (hf x (hUh x hx)).1
  have h2 : ContinuousOn (fun x => B.base hV' k (f x)) U :=
    RootSpace.isInducing_val.continuousOn_iff.2 (h1.continuousOn.prodMk
      ((RootSpace.continuous_root.comp contMDiff_base.continuous).continuousOn.congr fun x hx =>
        (hf x (hUh x hx)).2.1))
  have h3 : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U := IsLabelling.contMDiffOn_of_root
    (hE := SurfaceNeck.finrank_neck) (he := B.isLocalFrameOn hV' k) hU (fun x hx =>
      ((RootSpace.isLocalDiffeomorph_proj _ ∞ _).contMDiffAt_lift
        (h2.continuousAt (hU.mem_nhds hx)) (h1.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt)
    fun i => (continuous_labelRoot i).continuousOn.congr fun x hx => (hf x (hUh x hx)).2.2 i
  refine ⟨hU, fun g x => hUg g x, fun x hx y hy hxy => ?_, h3, fun g x hx => ?_, fun {x} hx =>
    ⟨1, by simp, fun i => ?_⟩⟩
  · obtain ⟨h4, h5, h6⟩ := hf x (hUh x hx)
    obtain ⟨h7, h8, h9⟩ := hf y (hUh y hy)
    rw [hxy] at h4 h5
    exact piece_ext (h4.symm.trans h7) (h5.symm.trans h8) fun i => by rw [← h6, hxy, h9]
  · obtain ⟨h4, h5, h6⟩ := hf x (hUh x hx)
    obtain ⟨h7, h8, h9⟩ := hf (g • x) (hUh _ (hUg g x hx))
    refine piece_ext ?_ ?_ fun i => ?_
    · rw [h7, base_smul, base_smul, h4]
    · rw [h8, base_smul, base_smul, h5]
    · rw [h9, labelRoot_smul, labelRoot_smul, h6]
  · refine mfderiv_eq_sum_of_comp (isLocalDiffeomorph_proj_base (f x)) (fun k =>
      mfderiv_proj_base _ k) ((h3.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (G := fun x => (B.base hV k x).proj) ?_ ?_
    · filter_upwards [hU.mem_nhds hx] with y hy using (hf y (hUh y hy)).1
    · rw [mfderiv_proj_base]
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      exact congrArg (fun w => (stableFrame planeFrame B.normal B.tangent i w :
        ℂ × EuclideanSpace ℝ (Fin 2))) (hf x (hUh x hx)).1.symm

end BandedSurface
end FurtherProofs.PropertyP

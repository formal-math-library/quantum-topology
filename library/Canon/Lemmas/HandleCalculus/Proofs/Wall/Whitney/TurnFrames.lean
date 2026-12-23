/-
The frames along a curve and along the turned curve.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Parity
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Turn
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Turning changes the frames by full turns

A curve of frames in the model is turned with the normal plane of the first sheet.  Shrinking the
shear to nothing and moving the feet back across the sheet leaves the frames of the curve turned
by the multiplier.  So a class which is one on turns, on a set which holds the box, changes by the
degree of the multiplier times the number of turns.

## Main results

* `HandleCalculus.Wall.IsTurnOdd.apply_sheetTurn`: the change.
-/

open Set Function Filter Topology Module Canon Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The model is four-dimensional. -/
theorem finrank_complexPlanes : finrank ℝ (ℂ × ℂ) = 4 := by
  simp [Complex.finrank_real_complex]

variable {o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {W W' : Set (ℂ × ℂ)}
  {Y : Type} [TopologicalSpace Y]

/-- The constant orientation of the model. -/
abbrev planesOrientation (o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))) :
    Manifold.Orientation 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) o

/-- A frame moved by an affine map of positive determinant is a positive frame. -/
private theorem isPositiveTangentFrame_moved {e : Fin 4 → TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)}
    (he : IsPositiveTangentFrame (planesOrientation o).toOther e) {L : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hL : 0 < L.det) (p : ℂ × ℂ) :
    IsPositiveTangentFrame (planesOrientation o).toOther fun k =>
      (⟨p, L ((e k).2 : ℂ × ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) := by
  obtain ⟨x, -, hx, -⟩ := id he
  let g : ℂ × ℂ → ℂ × ℂ := fun z => p + L (z - x)
  have hg : ∀ z, HasFDerivAt g L z := fun z =>
    ((L.hasFDerivAt (x := z)).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
      |>.sub_const (L x) |>.const_add p).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [g])
  have h := isPositiveTangentFrame_tangentMap he
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos o (F := g) (z := (e 0).proj)
      (by rw [(hg _).fderiv]; exact hL))
  rw [show (fun k => (⟨p, L ((e k).2 : ℂ × ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))) =
      fun k => tangentMap 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) g (e k) from
    funext fun k => Bundle.TotalSpace.ext (show p = g (e k).proj by rw [hx]; simp [g]) (heq_of_eq
      (show L ((e k).2 : ℂ × ℂ) = mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) g (e k).proj (e k).2 by
        rw [mfderiv_eq_fderiv, (hg _).fderiv]
        rfl))]
  exact h

/-- A vector of a frame. -/
private def frameVec (e : ↥(framesOn (planesOrientation o) W)) (k : Fin 4) : ℂ × ℂ :=
  (e.1.1 k).2

/-- The feet of a frame. -/
private theorem proj_eq_foot (e : ↥(framesOn (planesOrientation o) W)) (k : Fin 4) :
    (e.1.1 k).proj = (footOn (planesOrientation o) W e).1 := by
  obtain ⟨x, -, hx, -⟩ := e.1.2
  exact (hx k).trans (hx 0).symm

/-- Frames with the same feet and vectors are equal. -/
private theorem frames_ext {e e' : ↥(framesOn (planesOrientation o) W)}
    (hp : ∀ k, (e.1.1 k).proj = (e'.1.1 k).proj) (hv : ∀ k, frameVec e k = frameVec e' k) :
    e = e' :=
  Subtype.ext (Subtype.ext (funext fun k => Bundle.TotalSpace.ext (hp k) (heq_of_eq (hv k))))

/-- Frames moved to given feet by linear maps of positive determinant. -/
private theorem exists_movedFrames (base : C(Y, ↥(framesOn (planesOrientation o) W')))
    (p : C(Y, ℂ × ℂ)) (L : C(Y, ℂ × ℂ →L[ℝ] ℂ × ℂ)) (hL : ∀ y, 0 < (L y).det)
    (hp : ∀ y, p y ∈ W) : ∃ H : C(Y, ↥(framesOn (planesOrientation o) W)),
      (∀ y k, ((H y).1.1 k).proj = p y) ∧ ∀ y k, frameVec (H y) k = L y (frameVec (base y) k) :=
  ⟨⟨fun y => ⟨⟨fun k => ⟨p y, L y (((base y).1.1 k).2 : ℂ × ℂ)⟩,
      isPositiveTangentFrame_moved (base y).1.2 (hL y) (p y)⟩, hp y⟩, by
    refine (Continuous.subtype_mk (continuous_pi fun k => ?_) _).subtype_mk _
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm.continuous.comp
      (p.continuous.prodMk (L.continuous.clm_apply (continuous_snd.comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).continuous.comp ((continuous_apply k).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp base.continuous)))))))⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- The turns of the normal plane, as linear maps. -/
private def turnMap : C(Circle, ℂ × ℂ →L[ℝ] ℂ × ℂ) :=
  ⟨fun w => normalLinear w 0,
    (continuous_normalLinear.comp (f := fun w : Circle => (w, (0 : ℂ))) (by fun_prop) :)⟩

/-- At every point there is a positive frame which begins with the two normal directions, the
other vectors having no normal part. -/
private theorem exists_adaptedFrame (o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ))))
    {x : ℂ × ℂ} (hx : x ∈ W) : ∃ e : ↥(framesOn (planesOrientation o) W),
      (∀ k, (e.1.1 k).proj = x) ∧ ((e.1.1 0).2 : ℂ × ℂ) = (Complex.I, 0) ∧
        ((e.1.1 1).2 : ℂ × ℂ) = (0, Complex.I) ∧
          ∀ k, k ≠ 0 → k ≠ 1 → normalPart ((e.1.1 k).2 : ℂ × ℂ) = 0 := by
  let ψ : (ℂ × ℂ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun z => ![z.1.im, z.2.im, z.1.re, z.2.re]
      invFun := fun v => (⟨v 2, v 0⟩, ⟨v 3, v 1⟩)
      map_add' := fun u v => by ext k; fin_cases k <;> simp
      map_smul' := fun c v => by ext k; fin_cases k <;> simp
      left_inv := fun z => rfl
      right_inv := fun v => by ext k; fin_cases k <;> rfl }
  let ι : Fin 4 → Fin (finrank ℝ (ℂ × ℂ)) := finCongr finrank_complexPlanes.symm
  let b : Basis (Fin (finrank ℝ (ℂ × ℂ))) ℝ (ℂ × ℂ) :=
    (Basis.ofEquivFun ψ).reindex (finCongr finrank_complexPlanes.symm)
  let b' := b.unitsSMul (Function.update 1 (ι 2) (-1))
  have hb' : b'.orientation = -b.orientation := by
    rw [Basis.orientation_unitsSMul, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  let δ : Fin 4 → Fin 4 → ℝ := fun k => Pi.single k 1
  have hb0 : ∀ k, b (ι k) = ((⟨δ k 2, δ k 0⟩ : ℂ), (⟨δ k 3, δ k 1⟩ : ℂ)) := fun k => by
    show (Basis.ofEquivFun ψ).reindex _ _ = _
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.coe_ofEquivFun]
    rfl
  have hmk : ∀ c : Basis (Fin (finrank ℝ (ℂ × ℂ))) ℝ (ℂ × ℂ), c.orientation = o →
      c (ι 0) = (Complex.I, 0) → c (ι 1) = (0, Complex.I) →
      (∀ k, k ≠ 0 → k ≠ 1 → normalPart (c (ι k)) = 0) →
      ∃ e : ↥(framesOn (planesOrientation o) W), (∀ k, (e.1.1 k).proj = x) ∧
        ((e.1.1 0).2 : ℂ × ℂ) = (Complex.I, 0) ∧ ((e.1.1 1).2 : ℂ × ℂ) = (0, Complex.I) ∧
          ∀ k, k ≠ 0 → k ≠ 1 → normalPart ((e.1.1 k).2 : ℂ × ℂ) = 0 :=
    fun c hc h0 h1 h2 => ⟨⟨⟨fun k => ⟨x, c (ι k)⟩, x, finrank_complexPlanes, fun _ => rfl, by
        show Canon.IsPositiveFrame o _
        rw [← hc]
        exact (congrArg (Canon.IsPositiveFrame c.orientation)
          (funext fun i => congrArg c (Fin.ext rfl))).mpr
            (Canon.isPositiveFrame_orientation_self c)⟩, hx⟩,
      fun _ => rfl, h0, h1, h2⟩
  have h0 : b (ι 0) = (Complex.I, 0) := by
    rw [hb0]
    refine Prod.ext ?_ ?_ <;> refine Complex.ext ?_ ?_ <;> simp [δ]
  have h1 : b (ι 1) = (0, Complex.I) := by
    rw [hb0]
    refine Prod.ext ?_ ?_ <;> refine Complex.ext ?_ ?_ <;> simp [δ]
  have h2 : ∀ k, k ≠ 0 → k ≠ 1 → normalPart (b (ι k)) = 0 := fun k hk0 hk1 => by
    rw [hb0, normalPart_apply]
    exact Complex.ext (by simp [δ, hk0]) (by simp [δ, hk1])
  rcases b.orientation_eq_or_eq_neg o with h | h
  · exact hmk b h.symm h0 h1 h2
  · have hne : ∀ k, k ≠ 2 → ι k ≠ ι 2 := fun k hk h => hk ((finCongr _).injective h)
    refine hmk b' (hb'.trans h.symm) ?_ ?_ fun k hk0 hk1 => ?_
    · rw [Basis.unitsSMul_apply, Function.update_of_ne (hne 0 (by decide)), Pi.one_apply, one_smul,
        h0]
    · rw [Basis.unitsSMul_apply, Function.update_of_ne (hne 1 (by decide)), Pi.one_apply, one_smul,
        h1]
    · rw [Basis.unitsSMul_apply, Units.smul_def, map_smul, h2 k hk0 hk1, smul_zero]

/-- The value of a class on a curve followed by a map of the circle. -/
theorem apply_comp_circle {X : Type} [TopologicalSpace X] (u : singularHomology 1 X →+ ZMod 2)
    (γ : C(Circle, X)) (w : C(Circle, Circle)) :
    u (closedCurveClass (γ.comp w)) = (Circle.degree w : ZMod 2) * u (closedCurveClass γ) := by
  have h := addMonoidHom_ext_circle (u := u.comp (singularHomologyMap 1 γ))
    (v := (AddMonoidHom.mulRight (u (closedCurveClass γ))).comp
      ((Int.castAddHom (ZMod 2)).comp GreatCircle.winding)) (by
    show u (singularHomologyMap 1 γ (closedCurveClass (ContinuousMap.id Circle))) =
      ((GreatCircle.winding (closedCurveClass (ContinuousMap.id Circle)) : ℤ) : ZMod 2) * _
    rw [← closedCurveClass_eq_map, winding_closedCurveClass, Circle.degree_id, Int.cast_one,
      one_mul])
  have h' := DFunLike.congr_fun h (closedCurveClass w)
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at h'
  rw [h']
  show ((GreatCircle.winding (closedCurveClass w) : ℤ) : ZMod 2) * _ = _
  rw [winding_closedCurveClass]

/-- A frame which begins with the two normal directions, turned in the normal plane. -/
private theorem normalLinear_exp_apply {v : Fin 4 → ℂ × ℂ} (h0 : v 0 = (Complex.I, 0))
    (h1 : v 1 = (0, Complex.I)) (h2 : ∀ k, k ≠ 0 → k ≠ 1 → normalPart (v k) = 0) (t : ℝ)
    (k : Fin 4) : normalLinear (Circle.exp t) 0 (v k) =
      if k = 0 then Real.cos t • v 0 + Real.sin t • v 1
      else if k = 1 then -Real.sin t • v 0 + Real.cos t • v 1
      else v k := by
  rw [normalLinear_apply, smul_zero, add_zero]
  split_ifs with hk hk'
  · rw [hk, h0, h1]
    refine Prod.ext ?_ ?_ <;> refine Complex.ext ?_ ?_ <;>
      simp [withNormal, normalPart_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · rw [hk', h0, h1]
    refine Prod.ext ?_ ?_ <;> refine Complex.ext ?_ ?_ <;>
      simp [withNormal, normalPart_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · rw [h2 k hk hk', mul_zero, ← h2 k hk hk', withNormal_normalPart]

/-- The frame at a point with its normal plane turned round once is worth one. -/
private theorem apply_normalTurn
    {u : singularHomology 1 ↥(framesOn (planesOrientation o) W) →+ ZMod 2} (hu : IsTurnOdd u)
    (e₁ : ↥(framesOn (planesOrientation o) W)) (γ : C(Circle, ↥(framesOn (planesOrientation o) W)))
    (hγp : ∀ w k, ((γ w).1.1 k).proj = (footOn (planesOrientation o) W e₁).1)
    (hγv : ∀ w k, frameVec (γ w) k = normalLinear w 0 (frameVec e₁ k)) :
    u (closedCurveClass γ) = 1 := by
  set x := (footOn (planesOrientation o) W e₁).1 with hx
  have hxW : x ∈ W := (footOn (planesOrientation o) W e₁).2
  obtain ⟨e₀, hproj, h0, h1, h2⟩ := exists_adaptedFrame o hxW
  obtain ⟨P, -⟩ := exists_path_footOn_eq finrank_complexPlanes e₁ e₀
    (Subtype.ext (hx.symm.trans (hproj 0).symm))
  obtain ⟨H, hHp, hHv⟩ := exists_movedFrames (W := W)
    ((⟨fun t => P t, P.continuous⟩ : C(unitInterval, _)).comp
      (ContinuousMap.fst : C(unitInterval × Circle, unitInterval)))
    (ContinuousMap.const _ x)
    (turnMap.comp ContinuousMap.snd) (fun q => det_normalLinear_pos q.2 0) (fun _ => hxW)
  let R : C(Circle, ↥(framesOn (planesOrientation o) W)) :=
    H.comp ((ContinuousMap.const Circle (1 : unitInterval)).prodMk (ContinuousMap.id Circle))
  have h0' : ∀ w, H (0, w) = γ w := fun w =>
    frames_ext (fun k => (hHp _ k).trans (hγp w k).symm) fun k => (hHv _ k).trans (by
      show normalLinear w 0 (frameVec (P 0) k) = _
      rw [P.source, hγv])
  have hhom : γ.Homotopic R := ⟨⟨H, h0', fun w => rfl⟩⟩
  rw [closedCurveClass_eq_of_homotopic hhom]
  refine hu R ⟨e₀.1, fun t k => ⟨(hHp _ k).trans (hproj k).symm, ?_⟩⟩
  refine ((hHv (1, Circle.exp t) k).trans ?_).trans
    (normalLinear_exp_apply (v := frameVec e₀) h0 h1 h2 t k)
  show normalLinear (Circle.exp t) 0 (frameVec (P 1) k) = _
  rw [P.target]

/-- **Turning changes the frames** by the degree of the multiplier for each turn. -/
theorem IsTurnOdd.apply_sheetTurn
    {u : singularHomology 1 ↥(framesOn (planesOrientation o) W) →+ ZMod 2} (hu : IsTurnOdd u)
    {η : ℝ} (hη : η ≤ 1 / 4) (hbox : turnBox η ⊆ W) (i : ℤ)
    (e e' : C(Circle, ↥(framesOn (planesOrientation o) W)))
    (hdom : ∀ θ, (footOn (planesOrientation o) W (e θ)).1 ∈ turnDomain η)
    (he' : ∀ θ k, (e' θ).1.1 k =
      tangentMap 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (sheetTurn η i) ((e θ).1.1 k))
    (m : C(Circle, Circle))
    (hm : ∀ θ, m θ = turnMultiplier η (footOn (planesOrientation o) W (e θ)).1) :
    u (closedCurveClass e') = u (closedCurveClass e) + (i : ZMod 2) * Circle.degree m := by
  let c : C(Circle, ℂ × ℂ) := ⟨fun θ => (footOn (planesOrientation o) W (e θ)).1,
    continuous_subtype_val.comp ((footOn _ W).continuous.comp e.continuous)⟩
  let w : C(Circle, Circle) := ⟨fun θ => m θ ^ i, (continuous_zpow i).comp m.continuous⟩
  choose k hkd hks using fun θ => exists_hasFDerivAt_sheetTurn hη i (hdom θ)
  -- the shear is continuous
  have hkc : Continuous k := by
    have hD : Continuous fun θ => fderiv ℝ (sheetTurn η i) (c θ) := by
      refine ContinuousOn.comp_continuous (s := turnDomain η) ?_ c.continuous hdom
      exact (show ContDiffOn ℝ 1 (sheetTurn η i) (turnDomain η) from fun z hz =>
        ((exists_hasFDerivAt_sheetTurn hη i hz).choose_spec.2.of_le (by simp)).contDiffWithinAt)
          |>.continuousOn_fderiv_of_isOpen (isOpen_turnDomain η) le_rfl
    have hk : ∀ θ, k θ = ((w θ)⁻¹ : Circle) *
        normalPart (fderiv ℝ (sheetTurn η i) (c θ) ((1 : ℂ), 0)) := fun θ => by
      rw [show fderiv ℝ (sheetTurn η i) (c θ) = _ from (hkd θ).fderiv, normalLinear_apply,
        normalPart_withNormal, ← mul_assoc, ← Circle.coe_mul,
        show w θ = turnMultiplier η (c θ) ^ i from congrArg (· ^ i) (hm θ)]
      simp [normalPart_apply, c, Complex.ext_iff]
    rw [show k = _ from funext hk]
    exact (continuous_subtype_val.comp w.continuous.inv).mul
      (normalPart.continuous.comp (hD.clm_apply continuous_const))
  -- the homotopy
  have hwm : ∀ θ, w θ = turnMultiplier η (c θ) ^ i := fun θ => congrArg (· ^ i) (hm θ)
  let p : C(unitInterval × Circle, ℂ × ℂ) :=
    ⟨fun q => withNormalL (c q.2, ((1 - (q.1 : ℝ) : ℂ) * (w q.2 : ℂ) + (q.1 : ℝ)) *
      normalPart (c q.2)), by fun_prop⟩
  have hp : ∀ q, p q ∈ W := fun q => by
    rcases turnMultiplier_eq_one_or η (c q.2) with h | h
    · have hw1 : w q.2 = 1 := by rw [hwm, h, one_zpow]
      rw [show p q = withNormal (c q.2) (((1 - (q.1 : ℝ) : ℂ) * (w q.2 : ℂ) + (q.1 : ℝ)) *
        normalPart (c q.2)) from withNormalL_apply _ _, hw1, Circle.coe_one, mul_one,
        sub_add_cancel, one_mul, withNormal_normalPart]
      exact (e q.2).2
    · refine hbox ⟨h.1, lt_of_le_of_lt (max_le_max ?_ le_rfl) h.2⟩
      rw [show p q = withNormal (c q.2) (((1 - (q.1 : ℝ) : ℂ) * (w q.2 : ℂ) + (q.1 : ℝ)) *
        normalPart (c q.2)) from withNormalL_apply _ _, normalPart_withNormal, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ((norm_add_le _ _).trans ?_)
      rw [norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2),
        Real.norm_of_nonneg q.1.2.1, sub_add_cancel]
  let L : C(unitInterval × Circle, ℂ × ℂ →L[ℝ] ℂ × ℂ) :=
    ⟨fun q => normalLinear (w q.2) ((1 - (q.1 : ℝ)) • k q.2),
      (continuous_normalLinear.comp
        (f := fun q : unitInterval × Circle => (w q.2, (1 - (q.1 : ℝ)) • k q.2))
        (by fun_prop) :)⟩
  obtain ⟨G, hGp, hGv⟩ := exists_movedFrames (W := W)
    (e.comp (ContinuousMap.snd : C(unitInterval × Circle, Circle))) p L
    (fun q => det_normalLinear_pos (w q.2) ((1 - (q.1 : ℝ)) • k q.2)) hp
  obtain ⟨Ψ, hΨp, hΨv⟩ := exists_movedFrames (W := W)
    (e.comp (ContinuousMap.fst : C(Circle × Circle, Circle)))
    (c.comp (ContinuousMap.fst : C(Circle × Circle, Circle)))
    (turnMap.comp ContinuousMap.snd) (fun q => det_normalLinear_pos q.2 0) (fun q => (e q.1).2)
  have hG0 : ∀ θ, G (0, θ) = e' θ := fun θ => frames_ext (fun l => (hGp _ l).trans (by
      rw [he']
      show p (0, θ) = sheetTurn η i ((e θ).1.1 l).proj
      rw [proj_eq_foot, show p (0, θ) = withNormal (c θ)
        (((1 - ((0 : unitInterval) : ℝ) : ℂ) * (w θ : ℂ) + ((0 : unitInterval) : ℝ)) *
          normalPart (c θ)) from withNormalL_apply _ _, sheetTurn_apply, hwm]
      simp [c])) fun l => (hGv _ l).trans (by
      show normalLinear (w θ) ((1 - ((0 : unitInterval) : ℝ)) • k θ) (frameVec (e θ) l) = _
      rw [frameVec, frameVec, he']
      show _ = mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (sheetTurn η i) ((e θ).1.1 l).proj _
      rw [proj_eq_foot, mfderiv_eq_fderiv, (hkd θ).fderiv, hwm, Set.Icc.coe_zero, sub_zero,
        one_smul]
      rfl)
  have hG1 : ∀ θ, G (1, θ) = Ψ (θ, w θ) := fun θ => by
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    refine frames_ext (fun l => ?_) fun l => ?_
    · rw [hGp (1, θ) l, hΨp (θ, w θ) l, show p (1, θ) = withNormal (c θ)
        (((1 - ((1 : unitInterval) : ℝ) : ℂ) * (w θ : ℂ) + ((1 : unitInterval) : ℝ)) *
          normalPart (c θ)) from withNormalL_apply _ _, h1, Complex.ofReal_one, sub_self, zero_mul,
        zero_add, one_mul, withNormal_normalPart]
      rfl
    · rw [hGv (1, θ) l, hΨv (θ, w θ) l]
      show normalLinear (w θ) ((1 - ((1 : unitInterval) : ℝ)) • k θ) (frameVec (e θ) l) =
        normalLinear (w θ) 0 (frameVec (e θ) l)
      rw [h1, sub_self, zero_smul]
  have hhom : e'.Homotopic (Ψ.comp ((ContinuousMap.id Circle).prodMk w)) := ⟨⟨G, hG0, hG1⟩⟩
  rw [closedCurveClass_eq_of_homotopic hhom, closedCurveClass_comp_prodMk Ψ (ContinuousMap.id _) w,
    map_add]
  have hbase : u (closedCurveClass (Ψ.comp ((ContinuousMap.id Circle).prodMk
      (ContinuousMap.const Circle (w 1))))) = u (closedCurveClass e) := by
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    obtain ⟨σ⟩ := PathConnectedSpace.joined (w 1) (1 : Circle)
    refine congrArg u (closedCurveClass_eq_of_homotopic
      ⟨⟨Ψ.comp ⟨fun q : unitInterval × Circle => (q.2, σ q.1), by fun_prop⟩, fun θ => ?_,
        fun θ => ?_⟩⟩)
    · show Ψ (θ, σ 0) = Ψ (θ, w 1)
      rw [σ.source]
    · refine frames_ext (fun l => (hΨp _ l).trans (proj_eq_foot (e θ) l).symm)
        fun l => (hΨv _ l).trans ?_
      show normalLinear (σ 1) 0 (frameVec (e θ) l) = _
      rw [σ.target, normalLinear_one_zero]
      rfl
  have hturn : u (closedCurveClass (Ψ.comp ((ContinuousMap.const Circle
      ((ContinuousMap.id Circle) 1)).prodMk w))) = (i : ZMod 2) * Circle.degree m := by
    let γ₁ : C(Circle, ↥(framesOn (planesOrientation o) W)) :=
      Ψ.comp ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle))
    rw [show Ψ.comp ((ContinuousMap.const Circle ((ContinuousMap.id Circle) 1)).prodMk w) =
      γ₁.comp w from rfl, apply_comp_circle, apply_normalTurn hu (e 1) γ₁
      (fun v l => hΨp (1, v) l) (fun v l => hΨv (1, v) l),
      mul_one]
    have hwd : Circle.degree w = i * Circle.degree m := by
      rw [show w = (Circle.zpowMap i).comp m from rfl, Circle.degree_comp]
      exact congrArg (· * _) (Circle.degree_zpow i)
    rw [hwd, Int.cast_mul]
  rw [hbase, hturn]

end HandleCalculus.Wall

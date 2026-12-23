/-
The rotations of the ends of the product of pants and a surface, in frames made for them.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleBound
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.EndSlab
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.TurnFrame

/-!
# The rotations of the ends

The rotations of the circles on an end of the product of the plane without two points and a surface
are rotations of the plane about a point.  They preserve the frame made for this end and move along
its first field.

## Main definitions

* `FurtherProofs.PropertyP.turnPlane l s`: the rotations of the plane.

## Main results

* `FurtherProofs.PropertyP.isCircleMotion_coverTurnFrame`
* `FurtherProofs.PropertyP.frameMatrix_coverTurnFrame_mem`: the frame is orthonormal on the end.
-/

open scoped Manifold ContDiff Topology
open Set Real Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- On the end the frame of the rotation is orthonormal. -/
theorem turnFactor_pantsEnd (l : Fin 3) {t : ℝ} (ht : 0 < t) (x : Circle) :
    turnFactor l (pantsEnd l (t, x)) = endDirection l x * Complex.I := by
  have h1 := pantsDeriv_endPoint_mul l (add_nonneg ht.le zero_le_two) x
  have h2 := endPoint_ne_zero (t + 2) x
  have h3 := pantsScale_pos (pantsEnd l (t, x)).2
  rw [coe_pantsEnd l (p := (t, x)) ht] at h3 ⊢
  have h4 : 2 * π * endSense l * (pantsMap l (endPoint (t + 2) x) - endCentre l) =
      pantsDeriv l (endPoint (t + 2) x) * (endPoint (t + 2) x * -(2 * π)) := by
    generalize endPoint (t + 2) x = w at h2
    fin_cases l
    · show 2 * π * ((-1 : ℝ) : ℂ) * (w - 0) = 1 * (w * -(2 * π))
      push_cast
      ring
    · show 2 * π * ((-1 : ℝ) : ℂ) * (1 - w - 1) = -1 * (w * -(2 * π))
      push_cast
      ring
    · show 2 * π * ((1 : ℝ) : ℂ) * (w⁻¹ - 0) = -(w ^ 2)⁻¹ * (w * -(2 * π))
      push_cast
      field_simp
      ring
  rw [turnFactor, h4, h1, mul_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h3.ne')]

/-- The rotation of the plane about the centre of the end `l`. -/
def turnPlane (l : Fin 3) (s : ℝ) (z : ℂ) : ℂ :=
  endCentre l + Complex.exp (2 * π * endSense l * s * Complex.I) * (z - endCentre l)

theorem hasDerivAt_turnPlane (l : Fin 3) (s : ℝ) (z : ℂ) : HasDerivAt (turnPlane l s)
    (Complex.exp (2 * π * endSense l * s * Complex.I)) z :=
  ((((hasDerivAt_id z).sub_const (endCentre l)).const_mul _).const_add (endCentre l)).congr_deriv
    (mul_one _)

theorem pantsEnd_turn (l : Fin 3) {t : ℝ} (ht : 0 < t) (s : ℝ) (x : Circle) :
    (pantsEnd l (t, Circle.exp (2 * π * s) * x) : ℂ) = turnPlane l s (pantsEnd l (t, x)) := by
  rw [coe_pantsEnd l (p := (t, _)) ht, coe_pantsEnd l (p := (t, x)) ht, mul_comm _ x,
    endPoint_mul_exp]
  generalize endPoint (t + 2) x = w
  have h1 : -(((2 * π * s : ℝ) : ℂ) * Complex.I) = 2 * π * (-1 : ℝ) * s * Complex.I := by
    push_cast
    ring
  rw [h1]
  fin_cases l
  · show w * _ = 0 + _ * (w - 0)
    rw [zero_add, sub_zero, mul_comm]
    rfl
  · show 1 - w * _ = 1 + _ * (1 - w - 1)
    have h2 : ∀ e : ℂ, 1 - w * e = 1 + e * (1 - w - 1) := fun e => by ring
    exact h2 _
  · show (w * _)⁻¹ = 0 + Complex.exp (2 * π * (1 : ℝ) * s * Complex.I) * (w⁻¹ - 0)
    rw [zero_add, sub_zero, mul_inv, ← Complex.exp_neg, mul_comm]
    congr 2
    push_cast
    ring

section Proj

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}
  {l : Fin 3}

/-- The projection of the covering to the plane and the surface. -/
def planeProj (x : (pantsRoots α).Cover) : ℂ × R := ((pantsProj x).1, (pantsProj x).2)

theorem mfderiv_planeProj (x : (pantsRoots α).Cover) (v : TangentSpace (𝓡 4) x) :
    (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) planeProj x v : ℂ × ℂ) =
      mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) pantsProj x v := by
  have h1 := ((contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞) (pantsProj x).1).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h2 := (h1.prodMap (hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) (pantsProj x).2)).comp x
    (contMDiff_pantsProj.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [mfderiv_opens_subtype_val, mfderiv_id] at h2
  exact DFunLike.congr_fun h2.mfderiv v

theorem injective_mfderiv_planeProj (x : (pantsRoots α).Cover) : Function.Injective
    (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (planeProj : (pantsRoots α).Cover → ℂ × R) x) :=
  fun v w h => ((isLocalDiffeomorph_pantsProj x).mfderivToContinuousLinearEquiv
    (by simp)).injective ((mfderiv_planeProj x v).symm.trans (h.trans (mfderiv_planeProj x w)))

theorem contMDiff_planeProj :
    ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (planeProj : (pantsRoots α).Cover → ℂ × R) :=
  (contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_pantsProj)).prodMk
    (contMDiff_snd.comp contMDiff_pantsProj)

theorem mfderiv_planeProj_coverTurnFrame (i : Fin 4) (x : (pantsRoots α).Cover) :
    (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) planeProj x (coverTurnFrame l n u i x) : ℂ × ℂ) =
      stableFrame (turnFrame l) n u i (pantsProj x) :=
  (mfderiv_planeProj x _).trans (mfderiv_pantsProj_coverTurnFrame i x)

end Proj

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] {α : Fin 2 → C(R, Circle)}
  {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {l : Fin 3} {a b : ℝ}
  {j : OpenPartialHomeomorph (ℝ × (endRoots α).Cover) (pantsRoots α).Cover}
  (hj : IsProductEnd (Fin 2 → ℤˣ) ((endRoots α).liftFrame (endSlicesFrame n u))
    ((pantsRoots α).liftFrame (pantsProductFrame n u)) (fun x => pantsTime (pantsProj x).1)
    (fun y => endRotation n ((endRoots α).proj y)) j)
  (hj' : ⇑j = RootData.liftTube (pantsRoots_pantsTube α)) (ha : 0 ≤ a)

include hj' in
omit [ChartedSpace ℂ R] in
/-- The end in the product. -/
theorem pantsProj_end {t : ℝ} (ht : 0 < t) (y : (endRoots α).Cover) : pantsProj (j (t, y)) =
    productEnd ((endRoots α).proj y).index (t, ((endRoots α).proj y).proj) := by
  rw [hj']
  exact congrArg PantsProduct.proj (RootData.proj_liftTube (pantsRoots_pantsTube α) ht)

include hj hj' ha

/-- The motion of the end `l` in the product. -/
theorem pantsProj_endMotion (s : ℝ) {x : (pantsRoots α).Cover} (hx : x ∈ endSlab j l a b) :
    ((pantsProj (endMotion j (endTurn α) s x)).1 : ℂ) = turnPlane l s (pantsProj x).1 ∧
      (pantsProj (endMotion j (endTurn α) s x)).2 = (pantsProj x).2 := by
  obtain ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ := hx
  have h0 : 0 < t := ha.trans_lt ht.1
  rw [hj.endMotion_apply h0, pantsProj_end hj' h0, pantsProj_end hj' h0, index_endTurn,
    mem_range_endInclusion.1 hy]
  exact ⟨pantsEnd_turn l h0 s _, rfl⟩

variable [IsManifold 𝓘(ℝ, ℂ) ∞ R]

omit hj' in
/-- The motion is smooth. -/
theorem contMDiffOn_endSlab : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
    (fun z : ℝ × (pantsRoots α).Cover => endMotion j (endTurn α) z.1 z.2)
      (univ ×ˢ endSlab j l a b) := by
  refine (hj.contMDiffOn_endMotion contMDiff_endTurn).mono (prod_mono_right ?_)
  rintro _ ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
  have h0 : 0 < t := ha.trans_lt ht.1
  exact h0.trans_eq (hj.height (t, y) h0).symm

/-- The velocity of the motion is the first field. -/
theorem mfderiv_endMotion (s : ℝ) {x : (pantsRoots α).Cover} (hx : x ∈ endSlab j l a b) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s => endMotion j (endTurn α) s x) s (1 : ℝ) =
      coverTurnFrame l n u 0 (endMotion j (endTurn α) s x) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => endMotion j (endTurn α) s x) s :=
    (contMDiffOn_univ.1 ((contMDiffOn_endSlab hj ha).comp
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun s _ => ⟨mem_univ s, hx⟩) s
        ).mdifferentiableAt (by simp)
  have h2 : planeProj ∘ (fun s => endMotion j (endTurn α) s x) =
      fun s => (turnPlane l s (pantsProj x).1, (pantsProj x).2) := funext fun s =>
    Prod.ext (pantsProj_endMotion hj hj' ha s hx).1 (pantsProj_endMotion hj hj' ha s hx).2
  have h3 : HasDerivAt (fun s => turnPlane l s (pantsProj x).1)
      (2 * π * endSense l * (turnPlane l s (pantsProj x).1 - endCentre l) * Complex.I ^ (0 + 1))
        s := by
    have h4 := (((hasDerivAt_id s).ofReal_comp.const_mul (2 * π * endSense l : ℂ)).mul_const
      Complex.I).cexp.mul_const ((pantsProj x).1 - endCentre l) |>.const_add (endCentre l)
    refine h4.congr_deriv ?_
    rw [turnPlane, add_sub_cancel_left]
    simp
    ring
  refine injective_mfderiv_planeProj _ ((mfderiv_comp_apply s
    (contMDiff_planeProj.mdifferentiableAt (by simp)) h1 (1 : ℝ)).symm.trans (Eq.trans ?_
      (mfderiv_planeProj_coverTurnFrame 0 (endMotion j (endTurn α) s x)).symm))
  rw [h2, (h3.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const (pantsProj x).2 s)).mfderiv]
  refine Prod.ext ?_ rfl
  refine (one_smul ℝ _).trans ?_
  rw [← (pantsProj_endMotion hj hj' ha s hx).1]
  rfl

/-- **The motion preserves the frame.** -/
theorem mfderiv_endMotion_coverTurnFrame (s : ℝ) {x : (pantsRoots α).Cover}
    (hx : x ∈ endSlab j l a b) (i : Fin 4) :
    mfderiv (𝓡 4) (𝓡 4) (endMotion j (endTurn α) s) x (coverTurnFrame l n u i x) =
      coverTurnFrame l n u i (endMotion j (endTurn α) s x) := by
  have h1 : MDifferentiableAt (𝓡 4) (𝓡 4) (endMotion j (endTurn α) s) x :=
    ((((contMDiffOn_endSlab hj ha).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun x hx => ⟨mem_univ s, hx⟩).contMDiffAt ((isOpen_endSlab hj ha).mem_nhds hx))
        ).mdifferentiableAt (by simp)
  have h2 : planeProj ∘ endMotion j (endTurn α) s =ᶠ[𝓝 x]
      Prod.map (turnPlane l s) id ∘ planeProj := by
    filter_upwards [(isOpen_endSlab hj ha).mem_nhds hx] with y hy
    exact Prod.ext (pantsProj_endMotion hj hj' ha s hy).1 (pantsProj_endMotion hj hj' ha s hy).2
  refine injective_mfderiv_planeProj _ ((mfderiv_comp_apply x
    (contMDiff_planeProj.mdifferentiableAt (by simp)) h1 _).symm.trans (Eq.trans ?_
      (mfderiv_planeProj_coverTurnFrame i (endMotion j (endTurn α) s x)).symm))
  have h3 := ((hasDerivAt_turnPlane l s (planeProj x).1).hasFDerivAt.restrictScalars
    ℝ).hasMFDerivAt
  have h4 := HasMFDerivAt.prodMap (p := planeProj x) h3
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) (planeProj x).2)
  rw [h2.mfderiv_eq]
  refine (mfderiv_comp_apply x h4.mdifferentiableAt
    (contMDiff_planeProj.mdifferentiableAt (by simp)) _).trans ?_
  rw [h4.mfderiv, h3.mfderiv, mfderiv_id]
  refine (congrArg (fun v : ℂ × ℂ =>
    ((v.1 * Complex.exp (2 * π * endSense l * s * Complex.I), v.2) : ℂ × ℂ))
      (mfderiv_planeProj_coverTurnFrame i x)).trans ?_
  have h5 := pantsProj_endMotion hj hj' ha s hx
  generalize pantsProj (endMotion j (endTurn α) s x) = w' at h5
  generalize pantsProj x = w at h5
  obtain ⟨z, r⟩ := w
  obtain ⟨z', r'⟩ := w'
  obtain ⟨h5, rfl : r' = r⟩ := h5
  have h5' : (z' : ℂ) = turnPlane l s z := h5
  have h6 : ∀ k, 2 * π * endSense l * ((z : ℂ) - endCentre l) * Complex.I ^ (k + 1) *
      Complex.exp (2 * π * endSense l * s * Complex.I) =
        2 * π * endSense l * ((z' : ℂ) - endCentre l) * Complex.I ^ (k + 1) := fun k => by
    rw [h5', turnPlane, add_sub_cancel_left]
    ring
  have h7 : ∀ (a : ℝ) (b c : ℂ), a • b * c = a • (b * c) := fun a b c => by simp [mul_assoc]
  exact Fin.cases (Prod.ext (h6 0) rfl) (fun i => Prod.ext ((h7 _ _ _).trans
    (congrArg (fun v : ℂ => n i r' • v) (h6 1))) rfl) i

omit hj in
/-- **The frame on the end** is a rotation of the frame of the product. -/
theorem frameMatrix_coverTurnFrame_mem (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) {x : (pantsRoots α).Cover}
    (hx : x ∈ endSlab j l a b) : frameMatrix (RootData.isLocalFrameOn_liftFrame
      (isLocalFrameOn_pantsProductFrame hn)) (coverTurnFrame l n u) x ∈
        Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ := hx
  have h0 : 0 < t := ha.trans_lt ht.1
  rw [frameMatrix_coverTurnFrame hn, pantsProj_end hj' h0, mem_range_endInclusion.1 hy]
  refine normalRotation_mem ?_ (hn.sum_mul_self _)
  show (turnFactor l (pantsEnd l (t, _))).re ^ 2 + (turnFactor l (pantsEnd l (t, _))).im ^ 2 = 1
  rw [turnFactor_pantsEnd l h0, ← norm_endDirection l ((endRoots α).proj y).proj.1]
  simp
  ring

variable [MeasurableSpace (pantsRoots α).Cover] [BorelSpace (pantsRoots α).Cover] [CompactSpace R]

/-- **The rotations of the end** are a motion round circles. -/
theorem isCircleMotion_coverTurnFrame :
    IsCircleMotion (𝓡 4) (coverTurnFrame l n u) (endSlab j l a b) 0 1
      (fun i => (-1) ^ endDegree l i : Fin 2 → ℤˣ) (endMotion j (endTurn α)) where
  contMDiffOn := contMDiffOn_endSlab hj ha
  mem s x hx := endMotion_mem_endSlab hj ha s hx
  zero x hx := by
    obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := hx
    rw [hj.endMotion_apply (ha.trans_lt ht.1), endTurn_zero]
  one x hx := endMotion_one_endSlab hj ha hx
  smul k s x hx := by
    obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := hx
    have h0 : 0 < t := ha.trans_lt ht.1
    rw [← hj.smul k t y h0, hj.endMotion_apply h0, hj.endMotion_apply h0, endTurn_smul,
      hj.smul k t _ h0]
  mfderiv_eq s x hx := (mfderiv_endMotion hj hj' ha s hx).trans (one_smul ℝ _).symm
  measurePreserving s := by
    have h1 : ∀ s x, x ∈ endSlab j l a b →
        endMotion j (endTurn α) (-s) (endMotion j (endTurn α) s x) = x := by
      rintro s _ ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
      have h0 : 0 < t := ha.trans_lt ht.1
      rw [hj.endMotion_apply h0, hj.endMotion_apply h0, endTurn_neg_endTurn]
    have h2 : ∀ s, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (endMotion j (endTurn α) s) (endSlab j l a b) :=
      fun s => (contMDiffOn_endSlab hj ha).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun x hx => ⟨mem_univ s, hx⟩
    let Ψ : OpenPartialHomeomorph (pantsRoots α).Cover (pantsRoots α).Cover :=
      { toFun := endMotion j (endTurn α) s
        invFun := endMotion j (endTurn α) (-s)
        source := endSlab j l a b
        target := endSlab j l a b
        map_source' := fun x hx => endMotion_mem_endSlab hj ha s hx
        map_target' := fun x hx => endMotion_mem_endSlab hj ha (-s) hx
        left_inv' := h1 s
        right_inv' := fun x hx => by
          have h3 := h1 (-s) x hx
          rwa [neg_neg] at h3
        open_source := isOpen_endSlab hj ha
        open_target := isOpen_endSlab hj ha
        continuousOn_toFun := (h2 s).continuousOn
        continuousOn_invFun := (h2 (-s)).continuousOn }
    have h3 : IsFrameIdentification (coverTurnFrame l n u) (coverTurnFrame l n u) Ψ :=
      ⟨h2 s, h2 (-s), fun x hx i => mfderiv_endMotion_coverTurnFrame hj hj' ha s hx i⟩
    exact ⟨hj.measurable_endMotion (fun s => (contMDiff_endTurn.comp
      (contMDiff_const.prodMk contMDiff_id)).continuous) s, h3.map_restrict⟩

end FurtherProofs.PropertyP

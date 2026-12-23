import Canon.Lemmas.HigherFusion.Ribbon.Regions.Basic

/-!
# Vertical maps of regions

A map of regions that changes only the height, by a smooth function that does not decrease, is a
framed map.

## Main definitions

* `HigherFusion.Region.Map.vertical`: the framed map of a height function.
-/

open Set
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Region

variable {P : ParameterSpace}

/-- The map that changes the height by `h`. -/
def liftPoint (h : ℝ → P.Point → ℝ) (x : P.Space) : Fin 3 → ℝ := ![x.1 0, x.1 1, h (x.1 2) x.2]

/-- The linear homotopy of frames of a map that changes the height with the slope `h'`. -/
def slopeFrame (h' : ℝ → P.Point → ℝ) (x : P.Space) (t : unitInterval) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, (1 - (t : ℝ)) * h' (x.1 2) x.2 + t]

/-- The conditions on a height function `h` with slope `h'` to map the region `R` to the region
`K`. -/
structure IsVertical (R K : Region P) (h h' : ℝ → P.Point → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun v : ℝ × P.Vec => h v.1 (P.retract v.2)
  hasDerivAt : ∀ y s, HasDerivAt (fun y => h y s) (h' y s) y
  mapsTo : ∀ x ∈ R.space, (liftPoint h x, x.2) ∈ K.space
  slope_nonneg : ∀ x ∈ R.space, 0 ≤ h' (x.1 2) x.2
  singular : ∀ x ∈ R.space, h' (x.1 2) x.2 = 0 → (liftPoint h x, x.2) ∈ K.wall
  wall : ∀ x ∈ R.space, x ∈ R.wall → (liftPoint h x, x.2) ∈ K.wall
  bounded : ∀ L ⊆ R.box, IsCompact L → ∃ L' ⊆ K.box, IsCompact L' ∧
    ∀ x ∈ R.space, x ∈ L → (liftPoint h x, x.2) ∈ L'
  proper : ∀ L ⊆ R.box, IsCompact L → ∀ W ⊆ K.space, IsCompact W →
    IsCompact {x ∈ R.space | x ∈ L ∧ (liftPoint h x, x.2) ∈ W}

/-- The slope is continuous in the height and the parameter. -/
theorem IsVertical.continuous_slope {R K : Region P} {h h' : ℝ → P.Point → ℝ}
    (H : IsVertical R K h h') : Continuous fun z : ℝ × P.Point => h' z.1 z.2 := by
  have e : (fun z : ℝ × P.Point => h' z.1 z.2) = fun z =>
      fderiv ℝ (fun v : ℝ × P.Vec => h v.1 (P.retract v.2)) (z.1, P.vec z.2) (1, 0) := by
    funext z
    have h1 := (H.contDiff.differentiable (by simp) (z.1, P.vec z.2)).hasFDerivAt.comp_hasDerivAt
      z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 (P.vec z.2)))
    refine (H.hasDerivAt z.1 z.2).unique ?_
    convert h1 using 1
    funext y
    simp [P.retract_vec]
  rw [e]
  exact ((H.contDiff.continuous_fderiv (by simp)).comp
    (continuous_fst.prodMk (P.continuous_vec.comp continuous_snd))).clm_apply continuous_const

/-- Vertical maps are framed maps: the homotopy of frames is linear. -/
theorem IsVertical.isFramedMap {R K : Region P} {h h' : ℝ → P.Point → ℝ}
    (H : IsVertical R K h h') : IsFramedMap R K R.space (R.space.indicator (liftPoint h))
      (R.space.indicator (slopeFrame h')) := by
  have hψ : ∀ x ∈ R.space, R.space.indicator (liftPoint h) x = liftPoint h x := fun x hx =>
    indicator_of_mem hx _
  have hF : ∀ x ∈ R.space, R.space.indicator (slopeFrame h') x = slopeFrame h' x := fun x hx =>
    indicator_of_mem hx _
  have hv : ∀ x ∈ R.space, ∀ v : Fin 3 → ℝ, R.space.indicator (slopeFrame h') x 0 *ᵥ v =
      ![v 0, v 1, h' (x.1 2) x.2 * v 2] := fun x hx v => by
    rw [hF x hx]
    funext i
    fin_cases i <;> simp [slopeFrame, Matrix.mulVec_diagonal]
  have hdet : ∀ x ∈ R.space, ∀ t : unitInterval, (R.space.indicator (slopeFrame h') x t).det =
      (1 - (t : ℝ)) * h' (x.1 2) x.2 + t := fun x hx t => by
    rw [hF x hx, slopeFrame, Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  constructor
  case exists_isOpen => exact ⟨univ, isOpen_univ, (univ_inter _).symm⟩
  case eq_zero => exact fun x hx => ⟨indicator_of_notMem hx _, indicator_of_notMem hx _⟩
  case mapsTo => exact fun x hx => by rw [hψ x hx]; exact H.mapsTo x hx
  case contDiffOn =>
    refine ContDiffOn.congr (f := fun v => liftPoint h (P.point v)) ?_ fun v hv => hψ _ hv
    have h1 : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × P.Vec => v.1 i := fun i =>
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
    fin_cases i
    exacts [h1 0, h1 1, H.contDiff.comp ((h1 2).prodMk contDiff_snd)]
  case continuousOn =>
    refine ContinuousOn.congr (Continuous.continuousOn ?_) fun z hz => congrFun (hF z.1 hz.1) z.2
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    have h2 : Continuous fun z : P.Space × unitInterval => h' (z.1.1 2) z.1.2 :=
      H.continuous_slope.comp (f := fun z : P.Space × unitInterval => (z.1.1 2, z.1.2))
        (by fun_prop)
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · have h3 : Continuous fun z : P.Space × unitInterval => (z.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub h3).mul h2).add h3
  case hasFDerivWithinAt =>
    intro x hx
    refine HasFDerivWithinAt.congr (f := fun y => liftPoint h (y, x.2)) ?_ (fun y hy => hψ _ hy)
      (hψ x hx)
    refine (hasFDerivAt_pi'.2 fun i => ?_).hasFDerivWithinAt
    have h1 : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) x.1 := fun i =>
      hasFDerivAt_apply i x.1
    fin_cases i
    · exact (h1 0).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [hv x hx])
    · exact (h1 1).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [hv x hx])
    · have h2 := (H.hasDerivAt (x.1 2) x.2).comp_hasFDerivAt x.1 (h1 2)
      refine h2.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v => by simp [hv x hx]
  case det_pos =>
    intro x hx t ht
    rw [hdet x hx]
    have h0 := H.slope_nonneg x hx
    have h1 : (0 : ℝ) < t := ht
    nlinarith [t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) h0]
  case frame_one =>
    intro x hx
    rw [hF x hx, slopeFrame, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  case submersion => exact fun x hx w => ⟨w, by simp [hv x hx], by simp [hv x hx]⟩
  case singular =>
    intro x hx h0
    have h1 : h' (x.1 2) x.2 = 0 := by simpa using (hdet x hx 0).symm.trans h0
    exact ⟨by rw [hψ x hx]; exact H.singular x hx h1, fun v => by simp [hv x hx, h1]⟩
  case cut =>
    exact fun x hx hw => ⟨by rw [hψ x hx]; exact H.wall x hx hw, fun v h0 => by simp [hv x hx, h0],
      fun w => ⟨![w 0, w 1, 0], rfl, by simp [hv x hx], by simp [hv x hx]⟩⟩
  case bounded =>
    intro L hL hc
    obtain ⟨L', hL', hc', h1⟩ := H.bounded L hL hc
    exact ⟨L', hL', hc', fun x hx hxL => by rw [hψ x hx]; exact h1 x hx hxL⟩
  case proper =>
    intro L hL hc W hW hcW
    convert H.proper L hL hc W hW hcW using 1
    ext x
    exact and_congr_right fun hx => by rw [hψ x hx]

/-- The framed map of a height function. -/
def Map.vertical {R K : Region P} {h h' : ℝ → P.Point → ℝ} (H : IsVertical R K h h') : Map R K :=
  ⟨_, _, _, H.isFramedMap⟩

end HigherFusion.Region

end

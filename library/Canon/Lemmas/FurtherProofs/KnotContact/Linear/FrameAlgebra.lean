/-
Linear algebra of the frames of linearised equations.
-/
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Exists
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.End
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invertible
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The frames of linearised equations

A Lagrangian frame of `dp ∧ dq` is a complex one for every tamed structure.  So the global frame of
`KnotContact.LinkField` makes the targets of tamed structures complex, and the boundary condition of
every map real.

## Main results

* `KnotContact.bijective_complexify`: Lagrangian frames are complex ones.
* `KnotContact.LinkField.exists_linkFrame_eq`: the global frame and that of the cone over the link.
* `KnotContact.LinkField.isComplex_target`, `KnotContact.LinkField.isInvariant_target`,
  `KnotContact.LinkField.boundaryFrame_target`: the target that it frames.
* `KnotContact.isComplex_linkTarget`, `KnotContact.isInvariant_linkTarget`: the frame of the discs
  on the link.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

theorem toSpace_apply (e : Fin 3 → ℝ) (i : Fin 3) : toSpace e i = e i :=
  rfl

theorem injective_toSpace : Function.Injective toSpace :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.injective

theorem shearFrame_apply (a : ℝ) (t z : Space) (e : Fin 3 → ℝ) :
    shearFrame a t z e =
      (⟪t, toSpace e⟫ • t, a • toSpace e - ⟪t, toSpace e⟫ • z) :=
  rfl

theorem injective_shearFrame {a : ℝ} (ha : a ≠ 0) (t z : Space) :
    Function.Injective (shearFrame a t z) := by
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  rw [shearFrame_apply] at he
  have h1 : ⟪t, toSpace e⟫ = 0 := by
    have h := congrArg (fun v => ⟪v, toSpace e⟫) (congrArg Prod.fst he)
    simpa [real_inner_smul_left] using h
  have h2 : a • toSpace e = 0 := by simpa [h1] using congrArg Prod.snd he
  exact injective_toSpace (by rw [map_zero]; exact (smul_eq_zero.1 h2).resolve_left ha)

theorem liouvillePairing_shearFrame (a : ℝ) (t z : Space) (e e' : Fin 3 → ℝ) :
    liouvillePairing (shearFrame a t z e) (shearFrame a t z e') = 0 := by
  simp only [shearFrame_apply, liouvillePairing, inner_sub_left, real_inner_smul_right,
    real_inner_comm t]
  ring

section Complexify

variable {N : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} {J : Phase → Phase →L[ℝ] Phase} {x : Phase}

theorem complexify_apply (ζ : Vec) :
    complexify J N x ζ = N x (fun i => (ζ i).re) + J x (N x fun i => (ζ i).im) :=
  rfl

theorem complexify_ofReal (e : Fin 3 → ℝ) : complexify J N x (fun i => (e i : ℂ)) = N x e := by
  rw [complexify_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  rw [show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl, map_zero, map_zero, add_zero]

theorem complexify_I_smul (hJ : ∀ v, J x (J x v) = -v) (ζ : Vec) :
    complexify J N x (Complex.I • ζ) = J x (complexify J N x ζ) := by
  have h : (fun i => ((Complex.I • ζ) i).re) = -fun i => (ζ i).im := by
    ext i
    simp
  rw [complexify_apply, complexify_apply, h, map_neg, map_add, hJ]
  simp [add_comm]

/-- A Lagrangian frame is a complex one for a tamed structure. -/
theorem bijective_complexify (hJ : IsTamed (J x)) (hN : Function.Injective (N x))
    (hL : ∀ e e', liouvillePairing (N x e) (N x e') = 0) :
    Function.Bijective (complexify J N x) := by
  have hi : Function.Injective (complexify J N x) := by
    refine (injective_iff_map_eq_zero _).2 fun ζ hζ => ?_
    rw [complexify_apply] at hζ
    set a : Fin 3 → ℝ := fun i => (ζ i).re
    set b : Fin 3 → ℝ := fun i => (ζ i).im
    have hJb : J x (N x b) = -N x a := eq_neg_of_add_eq_zero_right hζ
    have hb : N x b = 0 := by
      by_contra hne
      have h := hJ.pairing_pos _ hne
      rw [hJb, liouvillePairing_neg_right, hL, neg_zero] at h
      exact lt_irrefl _ h
    have ha : N x a = 0 := by simpa [hb] using hζ
    have ha' : a = 0 := hN (by rw [ha, map_zero])
    have hb' : b = 0 := hN (by rw [hb, map_zero])
    ext i
    exact Complex.ext (congrFun ha' i) (congrFun hb' i)
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (complexify J N x : Vec →ₗ[ℝ] Phase)) ?_).1 hi⟩
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]

theorem contDiffOn_complexify {S : Set Phase} (hJ : ContDiffOn ℝ ∞ J S) (hN : ContDiffOn ℝ ∞ N S) :
    ContDiffOn ℝ ∞ (complexify J N) S :=
  (hN.clm_comp contDiffOn_const).add (hJ.clm_comp (hN.clm_comp contDiffOn_const))

theorem complexify_scaleFibre (hJ : IsCylindrical J) {c : ℝ} (hc : 0 < c) (hx : x.2 ≠ 0)
    (hN : ∀ e, N (scaleFibre c x) e = scaleFibre c (N x e)) (ζ : Vec) :
    complexify J N (scaleFibre c x) ζ = scaleFibre c (complexify J N x ζ) := by
  have h : ∀ v, J (scaleFibre c x) (scaleFibre c v) = scaleFibre c (J x v) :=
    hJ.apply_scale x c hx hc
  rw [complexify_apply, complexify_apply, hN, hN, h]
  exact Prod.ext rfl (smul_add c _ _).symm

end Complexify

theorem inner_cross_self (a : ℝ) (v w : Space) : ⟪v, cross (a • v) w⟫ = 0 := by
  simp [PiLp.inner_apply, cross, cross_apply, Fin.sum_univ_three]
  ring

/-- The vector `v`, `(v × y) / (‖v‖ ‖y‖)` and `y / ‖y‖` for orthogonal `v` and `y`. -/
theorem exists_det_neg {v y : Space} (hv : v ≠ 0) (hy : y ≠ 0) (hvy : ⟪v, y⟫ = 0) :
    ∃ A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, A.det < 0 ∧ ∀ e, toSpace (A e) =
      e 0 • v + e 1 • ‖y‖⁻¹ • cross (‖v‖⁻¹ • v) y + e 2 • ‖y‖⁻¹ • y := by
  let c : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![v.ofLp, (‖y‖⁻¹ • cross (‖v‖⁻¹ • v) y).ofLp, (‖y‖⁻¹ • y).ofLp]
  refine ⟨(Matrix.toLin' c.transpose).toContinuousLinearMap, ?_, fun e => ?_⟩
  · rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', Matrix.det_transpose]
    have h : c.det = ‖v‖⁻¹ * ‖y‖⁻¹ ^ 2 * (⟪v, y⟫ ^ 2 - ‖v‖ ^ 2 * ‖y‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
        Matrix.det_fin_three]
      simp [c, cross, cross_apply, Fin.sum_univ_three]
      ring
    rw [h, hvy]
    have h1 := norm_pos_iff.2 hv
    have h2 := norm_pos_iff.2 hy
    have h3 : 0 < ‖v‖⁻¹ * ‖y‖⁻¹ ^ 2 * (‖v‖ ^ 2 * ‖y‖ ^ 2) := by positivity
    linarith
  · ext i
    simp [toSpace_apply, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

namespace FramedTarget

variable {T : FramedTarget} {N : Phase → (Fin 3 → ℝ) →L[ℝ] Phase}

/-- A smooth Lagrangian frame makes the target of a tamed structure a complex one. -/
theorem IsComplex.of_eq_complexify (hT : T.frame = complexify T.acs N)
    (hJ : ContDiffOn ℝ ∞ T.acs {x | x.2 ≠ 0}) (hJt : ∀ x : Phase, x.2 ≠ 0 → IsTamed (T.acs x))
    (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hi : ∀ x : Phase, x.2 ≠ 0 → Function.Injective (N x))
    (hL : ∀ x e e', liouvillePairing (N x e) (N x e') = 0) : T.IsComplex where
  contDiffOn_acs := hJ
  apply_apply x hx := (hJt x hx).apply_apply
  contDiffOn_frame := hT ▸ contDiffOn_complexify hJ hN
  bijective x hx := hT ▸ bijective_complexify (hJt x hx) (hi x hx) (hL x)
  map_I_smul x hx := hT ▸ complexify_I_smul (hJt x hx).apply_apply

theorem IsInvariant.of_eq_complexify (hT : T.frame = complexify T.acs N) (hJ : IsCylindrical T.acs)
    (hN : ∀ c, 0 < c → ∀ x e, N (scaleFibre c x) e = scaleFibre c (N x e)) : T.IsInvariant :=
  fun c x hc hx => ⟨hJ.apply_scale x c hx hc, hT ▸ complexify_scaleFibre hJ hc hx (hN c hc x)⟩

end FramedTarget

namespace LinkField

variable {K : SpaceKnot} {p : Space} (V : LinkField K p) {J : Phase → Phase →L[ℝ] Phase} {x : Phase}

theorem frame_apply (x : Phase) (e : Fin 3 → ℝ) : V.frame x e =
    (⟪V.direction x, toSpace e⟫ • V.direction x, ‖x.2‖ • toSpace e -
      ⟪V.direction x, toSpace e⟫ • (‖x.2‖ + ⟪x.2, V.bend x.1⟫) • V.direction x) :=
  rfl

theorem injective_frame (hx : x.2 ≠ 0) : Function.Injective (V.frame x) :=
  injective_shearFrame (norm_ne_zero_iff.2 hx) _ _

theorem liouvillePairing_frame (x : Phase) (e e' : Fin 3 → ℝ) :
    liouvillePairing (V.frame x e) (V.frame x e') = 0 :=
  liouvillePairing_shearFrame _ _ _ _ _

theorem contDiffOn_direction : ContDiffOn ℝ ∞ V.direction {x | x.2 ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun x : Phase => V.tangent x.1) {x | x.2 ≠ 0} :=
    (V.contDiff_tangent.comp contDiff_fst).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun x : Phase => x.2) {x | x.2 ≠ 0} := contDiff_snd.contDiffOn
  refine h1.sub (ContDiffOn.smul ((h2.inner ℝ h1).div ((h2.norm ℝ fun x hx => hx).pow 2)
    fun x hx => ?_) h2)
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)

theorem contDiffOn_frame : ContDiffOn ℝ ∞ V.frame {x | x.2 ≠ 0} := by
  refine contDiffOn_clm_apply.2 fun e => ?_
  have h2 : ContDiffOn ℝ ∞ (fun x : Phase => x.2) {x | x.2 ≠ 0} := contDiff_snd.contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun x : Phase => V.bend x.1) {x | x.2 ≠ 0} :=
    (V.contDiff_bend.comp contDiff_fst).contDiffOn
  have h4 := h2.norm ℝ fun x hx => hx
  have h5 := V.contDiffOn_direction
  have h6 : ContDiffOn ℝ ∞ (fun x => ⟪V.direction x, toSpace e⟫) {x | x.2 ≠ 0} :=
    h5.inner ℝ contDiffOn_const
  exact (h6.smul h5).prodMk ((h4.smul contDiffOn_const).sub
    (h6.smul ((h4.add (h2.inner ℝ h3)).smul h5)))

theorem direction_scaleFibre {c : ℝ} (hc : 0 < c) (x : Phase) :
    V.direction (scaleFibre c x) = V.direction x := by
  rcases eq_or_ne x.2 0 with hx | hx
  · simp [direction, scaleFibre, hx]
  · have h := norm_ne_zero_iff.2 hx
    simp only [direction, scaleFibre, norm_smul, Real.norm_of_nonneg hc.le, real_inner_smul_left,
      smul_smul]
    congr 2
    field_simp

theorem frame_scaleFibre {c : ℝ} (hc : 0 < c) (x : Phase) (e : Fin 3 → ℝ) :
    V.frame (scaleFibre c x) e = scaleFibre c (V.frame x e) := by
  rw [frame_apply, frame_apply, direction_scaleFibre V hc]
  refine Prod.ext rfl ?_
  simp only [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le, real_inner_smul_left, smul_sub,
    smul_smul]
  congr 2
  ring

theorem inner_direction (hx : x.2 ≠ 0) : ⟪V.direction x, x.2⟫ = 0 := by
  have h := norm_ne_zero_iff.2 hx
  rw [direction, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm x.2]
  field_simp
  ring

/-- The covector itself gives the direction of the symplectisation. -/
theorem frame_covector (hx : x.2 ≠ 0) :
    V.frame x (fun i => x.2 i) = ‖x.2‖ • ((0, x.2) : Phase) := by
  have h : toSpace (fun i => x.2 i) = x.2 := rfl
  rw [frame_apply, h, V.inner_direction hx]
  simp

/-- On the cone over the point. -/
theorem exists_linkFrame_eq_of_fibreCone (hx : x ∈ fibreCone p) :
    ∃ A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, A.det < 0 ∧ linkFrame K p x = (V.frame x).comp A := by
  refine ⟨(-1 : ℝ) • ContinuousLinearMap.id ℝ _, ?_, ?_⟩
  · rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num
  · ext1 e
    have h : V.direction x = 0 := by simp [direction, hx.1, V.tangent_point]
    rw [linkFrame, if_pos hx.1, ContinuousLinearMap.comp_apply, frame_apply, h]
    simp [toSpace]

/-- On the cone over the knot. -/
theorem exists_linkFrame_eq_of_conormalCone (hx : x ∈ conormalCone K) :
    ∃ A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, A.det < 0 ∧ linkFrame K p x = (V.frame x).comp A := by
  obtain ⟨hy, s, hs, hys⟩ := hx
  have hv := K.deriv_ne_zero 0 s
  have hxp : x.1 ≠ p := by
    intro h
    have h1 := V.tangent_knot s
    rw [hs, h, V.tangent_point] at h1
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hv)) hv h1.symm
  obtain ⟨hp1, hp2⟩ := deriv_parameter K s
  rw [hs] at hp1 hp2
  obtain ⟨A, hA, hAe⟩ := exists_det_neg hv hy (by rw [real_inner_comm]; exact hys)
  refine ⟨A, hA, ?_⟩
  ext1 e
  have hn := norm_ne_zero_iff.2 hv
  have hd : V.direction x = ‖deriv (K 0) s‖⁻¹ • deriv (K 0) s := by
    rw [direction, ← hs, V.tangent_knot, real_inner_smul_right, hys]
    simp
  have hb : ⟪x.2, V.bend x.1⟫ = (‖deriv (K 0) s‖ ^ 2)⁻¹ * ⟪x.2, deriv (deriv (K 0)) s⟫ := by
    rw [← hs, V.bend_knot, real_inner_smul_right]
  have hi : ⟪V.direction x, toSpace (A e)⟫ = e 0 * ‖deriv (K 0) s‖ := by
    rw [hAe, hd]
    simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left, inner_cross_self,
      real_inner_self_eq_norm_sq, real_inner_comm x.2, hys]
    field_simp
    ring
  rw [linkFrame, if_neg hxp, ContinuousLinearMap.comp_apply, frame_apply, hi, hAe, hd, hb]
  have hy' := norm_ne_zero_iff.2 hy
  simp only [FurtherNotions.ConormalCone.coneFrame_eq ⟨hy, s, hs, hys⟩, hp1, hp2,
    real_inner_self_eq_norm_sq, Fin.sum_univ_three, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  refine Prod.ext ?_ ?_
  · simp [smul_smul, hn]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.snd_add,
      Prod.smul_snd]
    match_scalars <;> field_simp
    ring

/-- On the cone the frame differs from that of the link by a real change of negative determinant. -/
theorem exists_linkFrame_eq (hx : x ∈ conormalCone K ∪ fibreCone p) :
    ∃ A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, A.det < 0 ∧ linkFrame K p x = (V.frame x).comp A :=
  hx.elim V.exists_linkFrame_eq_of_conormalCone V.exists_linkFrame_eq_of_fibreCone

/-- The target of a tamed structure has a complex frame. -/
theorem isComplex_target (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0})
    (hJt : ∀ x : Phase, x.2 ≠ 0 → IsTamed (J x)) : (V.target J).IsComplex :=
  .of_eq_complexify rfl hJ hJt V.contDiffOn_frame (fun _ => V.injective_frame)
    V.liouvillePairing_frame

theorem isInvariant_target (hJ : IsCylindrical J) : (V.target J).IsInvariant :=
  .of_eq_complexify rfl hJ fun _ hc x => V.frame_scaleFibre hc x

/-- The boundary condition of every map is real. -/
theorem boundaryFrame_target (hJ : ∀ x : Phase, x.2 ≠ 0 → IsTamed (J x)) {u : ℂ → Phase} {s : ℝ}
    (hu : (u s).2 ≠ 0) (e : Fin 3 → ℝ) :
    (V.target J).boundaryFrame u s e = fun i => (e i : ℂ) := by
  have h := isInvertible_of_bijective
    (bijective_complexify (hJ _ hu) (V.injective_frame hu) (V.liouvillePairing_frame _))
  change (complexify J V.frame (u s)).inverse (V.frame (u s) e) = _
  rw [← complexify_ofReal (J := J), h.inverse_apply_self]

end LinkField

/-- The horizontal spaces. -/
def horizontalFrame : (Fin 3 → ℝ) →L[ℝ] Phase :=
  (ContinuousLinearMap.inl ℝ Space Space).comp toSpace

theorem horizontalFrame_apply (e : Fin 3 → ℝ) : horizontalFrame e = (toSpace e, 0) :=
  rfl

/-- The complex frame of an almost complex structure comes from the horizontal spaces. -/
theorem complexFrame_eq (J : Phase → Phase →L[ℝ] Phase) :
    complexFrame J = complexify J fun _ => horizontalFrame :=
  rfl

theorem isComplex_linkTarget {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) : (linkTarget K p J).IsComplex := by
  refine .of_eq_complexify (complexFrame_eq J) hJ.contDiffOn (fun _ => hJ.isTamed) contDiffOn_const
    (fun _ _ e e' h => ?_) fun _ e e' => ?_
  · rw [horizontalFrame_apply, horizontalFrame_apply] at h
    exact injective_toSpace (congrArg Prod.fst h)
  · rw [horizontalFrame_apply, horizontalFrame_apply]
    simp [liouvillePairing]

theorem isInvariant_linkTarget {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) : (linkTarget K p J).IsInvariant :=
  .of_eq_complexify (complexFrame_eq J) hJ fun c _ _ _ => Prod.ext rfl (smul_zero c).symm

end KnotContact

end

/-
The linearised equations of near maps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Frame
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformChart
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformTerms
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Piece
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale

/-!
# Near maps have near equations

Let `u` and `u'` be maps of the half plane with boundary on a cone, near each other with their
first derivatives in the cylindrical metric.  A field of linear maps near the identity carries the
boundary conditions of the equation linearised at `u` to those of the equation linearised at `u'`,
and the terms of order zero of the two equations are near each other.

In the complex frame the displacements onto the cone have at `x` the derivative `D x`, and on the
cone `- D x` is idempotent with the tangent space of the cone as the kernel of `D x`.  The field is
`1 + (D (u' z) - D (u z)) (2 D (u z) + 1)`: it is the identity where the maps are equal, it is
defined everywhere, and on the cone it carries the kernel of `D (u z)` to that of `D (u' z)`.

## Main results

* `KnotContact.IsRetraction.exists_field`: the field and the bounds, for all structures of a family.
-/

open Set Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone relDist fibreScaling gradientSize)
open ScaledHalfPlane (scale uniqueDiffOn_upperHalf)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase}
  {x y X Y : Phase}

/-- The derivative of the displacements `N` at `x`, in the complex frame of `J`. -/
def displacementPart (N : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase) (x : Phase) :
    Vec →L[ℝ] Vec :=
  (complexFrame J x).inverse.comp ((fderiv ℝ N x).comp (complexFrame J x))

/-- A linear map that carries the directions which `N` keeps at `x` to those which it keeps at `y`,
less the identity. -/
def carryTerm (N : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase) (x y : Phase) : Vec →L[ℝ] Vec :=
  (displacementPart N J y - displacementPart N J x).comp
    (displacementPart N J x + displacementPart N J x + .id ℝ Vec)

theorem boundarySpace_eq_ker (h : (complexFrame J x).IsInvertible) :
    boundarySpace N J x = (displacementPart N J x).ker := by
  ext v
  simp only [boundarySpace, displacementPart, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  exact (map_eq_zero_iff _ h.inverse.injective).symm

/-- On the cone the derivative of the displacements is minus an idempotent. -/
theorem IsRetraction.displacementPart_displacementPart (hN : IsRetraction L N)
    (hL : IsLagrangianCone L) (hx : x ∈ L) (h : (complexFrame J x).IsInvertible) (v : Vec) :
    displacementPart N J x (displacementPart N J x v) = -displacementPart N J x v := by
  simp only [displacementPart, ContinuousLinearMap.comp_apply, h.self_apply_inverse,
    hN.fderiv_fderiv hL hx, map_neg]

/-- A linear map near the identity carries the kernel of `D` to that of `D'`, if `-D` and `-D'` are
idempotent. -/
theorem map_ker_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D D' : E →L[ℝ] E} (h : ∀ v, D (D v) = -D v) (h' : ∀ v, D' (D' v) = -D' v)
    (hD : ‖(D' - D).comp (D + D + .id ℝ E)‖ < 1) :
    D.ker.map (.id ℝ E + (D' - D).comp (D + D + .id ℝ E) : E →L[ℝ] E).toLinearMap = D'.ker := by
  set Γ := (D' - D).comp (D + D + .id ℝ E) with hΓ
  have h1 (v : E) : D v + Γ (D v) = D' (v + Γ v) := by
    simp only [hΓ, add_apply, ContinuousLinearMap.comp_apply, sub_apply, map_add, map_sub,
      ContinuousLinearMap.id_apply, h, h', map_neg]
    module
  have h2 : Function.Injective (.id ℝ E + Γ : E →L[ℝ] E) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      by_contra h0
      have h3 := Γ.le_opNorm v
      have h4 : Γ v = -v := eq_neg_of_add_eq_zero_right hv
      rw [h4, norm_neg] at h3
      nlinarith [norm_pos_iff.2 h0]
  have h3 : Function.Surjective (.id ℝ E + Γ : E →L[ℝ] E) :=
    LinearMap.injective_iff_surjective (f := (.id ℝ E + Γ : E →L[ℝ] E).toLinearMap).1 h2
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine (h1 v).symm.trans ?_
    rw [show D v = 0 from hv, map_zero, add_zero]
  · intro hw
    obtain ⟨v, rfl⟩ := h3 w
    exact ⟨v, h2 ((h1 v).trans (hw.trans (map_zero _).symm)), rfl⟩

/-- The field carries the boundary conditions. -/
theorem IsRetraction.map_boundarySpace (hN : IsRetraction L N) (hL : IsLagrangianCone L)
    (hx : x ∈ L) (hy : y ∈ L) (h : (complexFrame J x).IsInvertible)
    (h' : (complexFrame J y).IsInvertible) (hxy : ‖carryTerm N J x y‖ < 1) :
    (boundarySpace N J x).map (.id ℝ Vec + carryTerm N J x y : Vec →L[ℝ] Vec).toLinearMap =
      boundarySpace N J y := by
  rw [boundarySpace_eq_ker h, boundarySpace_eq_ker h']
  exact map_ker_eq (hN.displacementPart_displacementPart hL hx h)
    (hN.displacementPart_displacementPart hL hy h') hxy

/-- The derivative in the complex frame does not change when the covectors are scaled. -/
theorem IsRetraction.displacementPart_scale (hN : IsRetraction L N) (T : Target) {c : ℝ}
    (hc : 0 < c) (hx : x.2 ≠ 0) :
    displacementPart N T.acs (scaleFibre c x) = displacementPart N (T.scale c).acs x := by
  obtain ⟨e, he, -⟩ := exists_equiv_scaleFibre hc.ne'
  have h1 : complexFrame T.acs (scaleFibre c x) =
      (e : Phase →L[ℝ] Phase).comp (complexFrame (T.scale c).acs x) := by
    ext1 v
    exact (complexFrame_scaleFibre hc.ne' x v).trans (he _).symm
  have h2 : (e : Phase →L[ℝ] Phase).IsInvertible := ⟨e, rfl⟩
  ext1 v
  simp only [displacementPart, h1, h2.inverse_comp_of_left, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, he, fderiv_scaleFibre_apply hN hc hx]
  rw [← he, ← ContinuousLinearEquiv.coe_coe e, h2.inverse_apply_self]

theorem hasUniformDerivBounds_displacementPart (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (R : ℝ) :
    FloerAnalysis.HasUniformDerivBounds ⊤ (fun T : 𝒯 => displacementPart N T.1.acs)
      {x | 1 / 4 < ‖x.2‖ ∧ ‖x.2‖ < 4 ∧ ‖x.1‖ < R} := by
  set s : Set Phase := {x | 1 / 4 < ‖x.2‖ ∧ ‖x.2‖ < 4 ∧ ‖x.1‖ < R}
  have hs : UniqueDiffOn ℝ s := ((isOpen_lt continuous_const continuous_snd.norm).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const))).uniqueDiffOn
  have hs0 (x) (hx : x ∈ s) : x.2 ≠ 0 := norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 4).trans hx.1)
  have h1 : FloerAnalysis.HasUniformDerivBounds ⊤ (fun T : 𝒯 => complexFrame T.1.acs) s :=
    ((FloerAnalysis.HasUniformDerivBounds.of_const (c := fun _ => horizontalRe) fun _ => le_rfl).add
      ((hasUniformDerivBounds_acs h𝒯 R).clm_comp
        ((ContinuousLinearMap.compL ℝ Vec Phase Phase).flip horizontalIm) hs) hs)
  obtain ⟨C, hC, hCb⟩ := exists_complexFrame_bound h𝒯 R
  have h2 := h1.inverse hs (c := C⁻¹ / 5) (by positivity) fun T x hx => by
    obtain ⟨h3, h4⟩ := hCb T.1 T.2 x (hs0 x hx) hx.2.2.le
    refine ⟨h3, fun v => ?_⟩
    have h5 : ‖x.2‖⁻¹ ≤ 4 := inv_le_of_inv_le₀ (by norm_num) (by linarith [hx.1])
    have h6 := (h4 v).1
    have h7 := norm_fst_le (complexFrame T.1.acs x v)
    have h8 : ‖x.2‖⁻¹ * ‖(complexFrame T.1.acs x v).2‖ ≤ 4 * ‖complexFrame T.1.acs x v‖ := by
      gcongr
      exact norm_snd_le _
    linarith
  have h3 : FloerAnalysis.HasUniformDerivBounds ⊤ (fun _ : 𝒯 => fderiv ℝ N) s := by
    have hK : IsCompact (closedBall (0 : Space) R ×ˢ
        (closedBall (0 : Space) 4 ∩ {y | 1 / 4 ≤ ‖y‖})) :=
      (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const continuous_norm))
    have ho : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    refine .of_contDiffOn_isCompact (hN.contDiffOn.fderiv_of_isOpen ho (by simp)) ho.uniqueDiffOn hK
      (fun x hx => ?_) (fun x hx => ?_) hs
    · exact norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hx.2.2)
    · exact ⟨by simpa using hx.2.2.le, by simpa using hx.2.1.le, hx.1.le⟩
  exact h2.bilinear (h3.bilinear h1 (ContinuousLinearMap.compL ℝ Vec Phase Phase) hs)
    (ContinuousLinearMap.compL ℝ Vec Phase Vec) hs

theorem IsRetraction.contDiffOn_displacementPart (hN : IsRetraction L N)
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0})
    (hi : ∀ x : Phase, x.2 ≠ 0 → (complexFrame J x).IsInvertible) :
    ContDiffOn ℝ ∞ (displacementPart N J) {x | x.2 ≠ 0} := by
  have ho : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have h1 : ContDiffOn ℝ ∞ (complexFrame J) {x | x.2 ≠ 0} :=
    contDiffOn_const.add (hJ.clm_comp contDiffOn_const)
  have h2 : ContDiffOn ℝ ∞ (fun x => (complexFrame J x).inverse) {x | x.2 ≠ 0} := fun x hx => by
    obtain ⟨e, he⟩ := hi x hx
    exact ContDiffAt.comp_contDiffWithinAt x (he ▸ contDiffAt_map_inverse e) (h1 x hx)
  exact h2.clm_comp ((hN.contDiffOn.fderiv_of_isOpen ho (by simp)).clm_comp h1)

theorem hasUniformDerivBounds_carryTerm (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (R : ℝ) :
    FloerAnalysis.HasUniformDerivBounds ⊤
      (fun (T : 𝒯) (p : Phase × Phase) => carryTerm N T.1.acs p.1 p.2)
      ({x | 1 / 4 < ‖x.2‖ ∧ ‖x.2‖ < 4 ∧ ‖x.1‖ < R} ×ˢ
        {x | 1 / 4 < ‖x.2‖ ∧ ‖x.2‖ < 4 ∧ ‖x.1‖ < R}) := by
  set s : Set Phase := {x | 1 / 4 < ‖x.2‖ ∧ ‖x.2‖ < 4 ∧ ‖x.1‖ < R}
  have ho : IsOpen s := (isOpen_lt continuous_const continuous_snd.norm).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const))
  have hs := (ho.prod ho).uniqueDiffOn (𝕜 := ℝ)
  have hb : Bornology.IsBounded s := isBounded_iff_forall_norm_le.2 ⟨max R 4, fun x hx =>
    max_le_max hx.2.2.le hx.2.1.le⟩
  have h := hasUniformDerivBounds_displacementPart h𝒯 hN R
  have h1 : FloerAnalysis.HasUniformDerivBounds ⊤
      (fun (T : 𝒯) (p : Phase × Phase) => displacementPart N T.1.acs p.1) (s ×ˢ s) :=
    h.comp (.of_clm (ContinuousLinearMap.fst ℝ Phase Phase) (hb.prod hb) hs)
      ho.uniqueDiffOn hs fun _ p hp => hp.1
  have h2 : FloerAnalysis.HasUniformDerivBounds ⊤
      (fun (T : 𝒯) (p : Phase × Phase) => displacementPart N T.1.acs p.2) (s ×ˢ s) :=
    h.comp (.of_clm (ContinuousLinearMap.snd ℝ Phase Phase) (hb.prod hb) hs)
      ho.uniqueDiffOn hs fun _ p hp => hp.2
  have h3 : FloerAnalysis.HasUniformDerivBounds ⊤
      (fun (T : 𝒯) (p : Phase × Phase) =>
        displacementPart N T.1.acs p.1 + displacementPart N T.1.acs p.1 + .id ℝ Vec) (s ×ˢ s) :=
    (h1.add h1 hs).add (.of_const (c := fun _ => ContinuousLinearMap.id ℝ Vec) fun _ => le_rfl) hs
  exact (h2.sub h1 hs).bilinear h3 (ContinuousLinearMap.compL ℝ Vec Vec Vec) hs

theorem isOpen_jets (R : ℝ) : IsOpen {p : Phase × Phase × Phase | 1 / 2 < ‖p.1.2‖ ∧ ‖p.1.2‖ < 2 ∧
    ‖p.1.1‖ < R ∧ ‖p.2.1‖ < R ∧ ‖p.2.2‖ < R} := by
  have h {f g : Phase × Phase × Phase → ℝ} (hf : Continuous f) (hg : Continuous g) :
      IsOpen {x | f x < g x} := isOpen_lt hf hg
  simp only [ofPred_and]
  refine (h ?_ ?_).inter ((h ?_ ?_).inter ((h ?_ ?_).inter ((h ?_ ?_).inter (h ?_ ?_)))) <;>
    fun_prop

/-- The terms of order zero of the linearised equation are uniformly smooth. -/
theorem IsRetraction.hasUniformDerivBounds_linear (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N)
    {R : ℝ} (hR : 1 < R) :
    FloerAnalysis.HasUniformDerivBounds ⊤
      (fun (T : 𝒯) (p : Phase × Phase × Phase) =>
        fderiv ℝ (lowTerm N T.1.acs p.1 p.2.1 p.2.2 Complex.I) 0)
      {p | 1 / 2 < ‖p.1.2‖ ∧ ‖p.1.2‖ < 2 ∧ ‖p.1.1‖ < R ∧ ‖p.2.1‖ < R ∧ ‖p.2.2‖ < R} := by
  obtain ⟨ρ, hρ, h⟩ := hN.exists_hasUniformDerivBounds h𝒯 R
  set W : Set (Phase × Phase × Phase) :=
    {p | 1 / 2 < ‖p.1.2‖ ∧ ‖p.1.2‖ < 2 ∧ ‖p.1.1‖ < R ∧ ‖p.2.1‖ < R ∧ ‖p.2.2‖ < R}
  set S : Set ((Phase × Phase × Phase) × ℂ × Vec) :=
    {a | 1 / 2 < ‖a.1.1.2‖ ∧ ‖a.1.1.2‖ < 2 ∧ ‖a.1.1.1‖ < R ∧ ‖a.1.2.1‖ < R ∧ ‖a.1.2.2‖ < R ∧
        ‖a.2.1‖ < R ∧ ‖a.2.2‖ < ρ}
  have hW : IsOpen W := isOpen_jets R
  have hS : IsOpen S := by
    have h1 : S = Prod.fst ⁻¹' W ∩ Prod.snd ⁻¹' (ball 0 R ×ˢ ball 0 ρ) := by
      ext a
      simp [S, W, and_assoc]
    rw [h1]
    exact (hW.preimage continuous_fst).inter
      ((isOpen_ball.prod isOpen_ball).preimage continuous_snd)
  have hb : Bornology.IsBounded W := isBounded_iff_forall_norm_le.2 ⟨max R 2, fun p hp =>
    max_le (max_le (hp.2.2.1.le.trans (le_max_left _ _)) (hp.2.1.le.trans (le_max_right _ _)))
      (max_le (hp.2.2.2.1.le.trans (le_max_left _ _)) (hp.2.2.2.2.le.trans (le_max_left _ _)))⟩
  have h1 := h.fderivWithin (m := ⊤) hS.uniqueDiffOn le_rfl
  have h2 : FloerAnalysis.HasUniformDerivBounds ⊤
      (fun (_ : 𝒯) (p : Phase × Phase × Phase) => (p, (Complex.I, (0 : Vec)))) W :=
    (FloerAnalysis.HasUniformDerivBounds.of_clm (.id ℝ (Phase × Phase × Phase)) hb
      hW.uniqueDiffOn).prodMk (.of_const (c := fun _ => (Complex.I, (0 : Vec))) fun _ => le_rfl)
        hW.uniqueDiffOn
  have h3 := h1.comp h2 hS.uniqueDiffOn hW.uniqueDiffOn fun T p hp => ⟨hp.1, hp.2.1, hp.2.2.1,
    hp.2.2.2.1, hp.2.2.2.2, by simpa using hR, by simpa using hρ⟩
  let i : Vec →L[ℝ] (Phase × Phase × Phase) × ℂ × Vec := .prod 0 (.prod 0 (.id ℝ Vec))
  refine (h3.clm_comp ((ContinuousLinearMap.compL ℝ Vec ((Vec →L[ℝ] Vec) × Vec) Vec
    (.snd ℝ _ _)).comp ((ContinuousLinearMap.compL ℝ Vec _ _).flip i)) hW.uniqueDiffOn).congr
      fun T p hp => ?_
  have hpS : (p, (Complex.I, (0 : Vec))) ∈ S := ⟨hp.1, hp.2.1, hp.2.2.1,
    hp.2.2.2.1, hp.2.2.2.2, by simpa using hR, by simpa using hρ⟩
  have h4 := (((h.1 T).differentiableOn (by simp) _ hpS).hasFDerivWithinAt).hasFDerivAt
    (hS.mem_nhds hpS)
  have h5 : HasFDerivAt (fun v : Vec => (p, (Complex.I, v))) i 0 :=
    (hasFDerivAt_const p _).prodMk ((hasFDerivAt_const Complex.I _).prodMk (hasFDerivAt_id _))
  exact (h4.comp (0 : Vec) h5).snd.fderiv

theorem lowTerm_smul (r : ℝ) (x X Y : Phase) (τ : ℂ) (v : Vec) :
    lowTerm N J x (r • X) (r • Y) τ v = r • lowTerm N J x X Y τ v := by
  simp only [lowTerm, map_smul, ← smul_add]

theorem IsRetraction.fderiv_lowTerm_scale (hN : IsRetraction L N) {T : Target}
    (hT : ContDiffOn ℝ ∞ T.acs {x | x.2 ≠ 0}) {c : ℝ} (hc : 0 < c) (hx : x.2 ≠ 0) (τ : ℂ) :
    fderiv ℝ (lowTerm N T.acs (scaleFibre c x) (scaleFibre c X) (scaleFibre c Y) τ) 0 =
      fderiv ℝ (lowTerm N (T.scale c).acs x X Y τ) 0 := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  have h1 : Continuous fun v => (x + complexFrame (T.scale c).acs x v).2 := by fun_prop
  filter_upwards [(isOpen_ne_fun h1 continuous_const).mem_nhds
    (show (x + complexFrame (T.scale c).acs x 0).2 ≠ 0 by simpa using hx)] with v hv
  exact (terms_scaleFibre hN hT hc hx hv).2

theorem norm_fibreScaling_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 ≤ c) (A : E →L[ℝ] Phase) : ‖(fibreScaling c).comp A‖ ≤
      ‖(ContinuousLinearMap.fst ℝ Space Space).comp A‖ +
        c * ‖(ContinuousLinearMap.snd ℝ Space Space).comp A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [add_mul, mul_assoc]
  have h1 := ((ContinuousLinearMap.fst ℝ Space Space).comp A).le_opNorm v
  have h2 := ((ContinuousLinearMap.snd ℝ Space Space).comp A).le_opNorm v
  refine max_le (h1.trans (le_add_of_nonneg_right (by positivity))) ?_
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine (norm_smul_le c (A v).2).trans ?_
  rw [Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h2 hc

theorem scaleFibre_scaleFibre_inv {c : ℝ} (hc : c ≠ 0) (x : Phase) :
    scaleFibre c (scaleFibre c⁻¹ x) = x :=
  Prod.ext rfl (smul_inv_smul₀ hc x.2)

/-- Points near `x`, scaled so that the covector of `x` has norm one. -/
theorem norm_scaleFibre_sub_le (x y : Phase) :
    ‖scaleFibre ‖x.2‖⁻¹ y - scaleFibre ‖x.2‖⁻¹ x‖ ≤ relDist y x := by
  refine max_le (le_add_of_nonneg_right (by positivity)) (le_trans ?_ (le_add_of_nonneg_left
    (norm_nonneg _)))
  rw [Prod.snd_sub]
  simp [scaleFibre, ← smul_sub, norm_smul]

theorem snd_ne_zero_of_relDist_le {x y : Phase} (hx : x.2 ≠ 0) (h : relDist y x ≤ 1 / 4) :
    y.2 ≠ 0 := fun h0 => by
  have h1 : ‖x.2‖⁻¹ * ‖y.2 - x.2‖ ≤ 1 / 4 := (le_add_of_nonneg_left (norm_nonneg _)).trans h
  rw [h0, zero_sub, norm_neg, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)] at h1
  norm_num at h1

/-- Points near a normalised one. -/
theorem bounds_of_normalised {x w : Phase} (hx : x.2 ≠ 0)
    (hw : ‖w - scaleFibre ‖x.2‖⁻¹ x‖ ≤ 1 / 4) :
    1 / 2 < ‖w.2‖ ∧ ‖w.2‖ < 2 ∧ ‖w.1‖ < ‖x.1‖ + 1 := by
  have h2 : ‖(scaleFibre ‖x.2‖⁻¹ x).2‖ = 1 := by
    simp [scaleFibre, norm_smul, norm_ne_zero_iff.2 hx]
  have h3 := (norm_snd_le _).trans hw
  have h4 := (norm_fst_le _).trans hw
  rw [Prod.snd_sub] at h3
  rw [Prod.fst_sub] at h4
  have h5 := norm_sub_norm_le w.2 (scaleFibre ‖x.2‖⁻¹ x).2
  have h6 := norm_sub_norm_le (scaleFibre ‖x.2‖⁻¹ x).2 w.2
  have h7 := norm_sub_norm_le w.1 (scaleFibre ‖x.2‖⁻¹ x).1
  rw [norm_sub_rev] at h6
  change _ - ‖x.1‖ ≤ _ at h7
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem norm_sub_le_of_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b w : E}
    {r : ℝ} (hr : 0 ≤ r) (h : ‖b - a‖ ≤ r) (hw : w ∈ segment ℝ a b) : ‖w - a‖ ≤ r :=
  mem_closedBall_iff_norm.1 ((convex_closedBall a r).segment_subset (mem_closedBall_self hr)
    (mem_closedBall_iff_norm.2 h) hw)

/-- The estimates at one point. -/
theorem IsRetraction.exists_carryTerm_bound (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (C : ℝ) :
    ∃ M ≥ 0, ∀ T ∈ 𝒯, ∀ x y : Phase, x.2 ≠ 0 → ‖x.1‖ ≤ C → relDist y x ≤ 1 / 4 →
      ‖carryTerm N T.acs x y‖ ≤ M * relDist y x ∧
      ∃ A : Phase × Phase →L[ℝ] Vec →L[ℝ] Vec,
        HasFDerivAt (fun p : Phase × Phase => carryTerm N T.acs p.1 p.2) A (x, y) ∧
        ∀ v w : Phase, ‖A (v, w)‖ ≤ M * (‖fibreScaling ‖x.2‖⁻¹ (w - v)‖ +
          relDist y x * ‖fibreScaling ‖x.2‖⁻¹ v‖) := by
  have hs : IsOpen {x : Phase | 1 / 4 < ‖x.2‖ ∧ ‖x.2‖ < 4 ∧ ‖x.1‖ < C + 1} :=
    (isOpen_lt continuous_const continuous_snd.norm).inter
      ((isOpen_lt continuous_snd.norm continuous_const).inter
        (isOpen_lt continuous_fst.norm continuous_const))
  have hΓ := hasUniformDerivBounds_carryTerm h𝒯 hN (C + 1)
  obtain ⟨M, hM0, hM⟩ := (hΓ.of_le le_top).exists_norm_le_of_diagonal hs fun T x hx => by
    simp [carryTerm]
  refine ⟨M, hM0, fun T hT x y hx hxC hxy => ?_⟩
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have hy := snd_ne_zero_of_relDist_le hx hxy
  have hseg : segment ℝ (scaleFibre ‖x.2‖⁻¹ x) (scaleFibre ‖x.2‖⁻¹ y) ⊆
      {x : Phase | 1 / 4 < ‖x.2‖ ∧ ‖x.2‖ < 4 ∧ ‖x.1‖ < C + 1} := fun w hw => by
    obtain ⟨h1, h2, h3⟩ := bounds_of_normalised hx
      (norm_sub_le_of_segment (by norm_num) ((norm_scaleFibre_sub_le x y).trans hxy) hw)
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := hM ⟨_, h𝒯.scale_mem T hT _ hc⟩ _ _ hseg
  have h3 (p q : Phase) (hp : p.2 ≠ 0) (hq : q.2 ≠ 0) : carryTerm N T.acs p q =
      carryTerm N (T.scale ‖x.2‖).acs (scaleFibre ‖x.2‖⁻¹ p) (scaleFibre ‖x.2‖⁻¹ q) := by
    have h4 (p : Phase) (hp : p.2 ≠ 0) : displacementPart N T.acs p =
        displacementPart N (T.scale ‖x.2‖).acs (scaleFibre ‖x.2‖⁻¹ p) := by
      rw [← hN.displacementPart_scale T hc (smul_ne_zero (inv_ne_zero hc.ne') hp),
        scaleFibre_scaleFibre_inv hc.ne']
    rw [carryTerm, carryTerm, h4 p hp, h4 q hq]
  refine ⟨?_, ?_⟩
  · rw [h3 x y hx hy]
    exact h1.trans (by gcongr; exact norm_scaleFibre_sub_le x y)
  · have h4 := ((hΓ.1 ⟨_, h𝒯.scale_mem T hT _ hc⟩).differentiableOn (by simp)).differentiableAt
      (x := (scaleFibre ‖x.2‖⁻¹ x, scaleFibre ‖x.2‖⁻¹ y))
      ((hs.prod hs).mem_nhds ⟨hseg (left_mem_segment ℝ _ _), hseg (right_mem_segment ℝ _ _)⟩)
    have h5 := h4.hasFDerivAt.comp (x, y)
      ((fibreScaling ‖x.2‖⁻¹).prodMap (fibreScaling ‖x.2‖⁻¹)).hasFDerivAt
    have ho : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    refine ⟨_, h5.congr_of_eventuallyEq (Filter.eventually_of_mem ((ho.prod ho).mem_nhds ⟨hx, hy⟩)
      fun p hp => h3 p.1 p.2 hp.1 hp.2), fun v w => (h2 _ _).trans ?_⟩
    rw [map_sub]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right
      (norm_scaleFibre_sub_le x y) (norm_nonneg _)) _) hM0

theorem IsRetraction.exists_linear_bound (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (C : ℝ) :
    ∃ M ≥ 0, ∀ T ∈ 𝒯, ∀ x y X Y X' Y' : Phase, x.2 ≠ 0 → ‖x.1‖ ≤ C → relDist y x ≤ 1 / 4 →
      ‖fibreScaling ‖x.2‖⁻¹ X‖ ≤ C → ‖fibreScaling ‖x.2‖⁻¹ Y‖ ≤ C →
      ‖fibreScaling ‖x.2‖⁻¹ (X' - X)‖ ≤ 1 / 4 → ‖fibreScaling ‖x.2‖⁻¹ (Y' - Y)‖ ≤ 1 / 4 →
      ‖fderiv ℝ (lowTerm N T.acs y X' Y' Complex.I) 0 -
          fderiv ℝ (lowTerm N T.acs x X Y Complex.I) 0‖ ≤
        M * (relDist y x + ‖fibreScaling ‖x.2‖⁻¹ (X' - X)‖ + ‖fibreScaling ‖x.2‖⁻¹ (Y' - Y)‖) := by
  obtain ⟨M, hM0, hM⟩ := ((hN.hasUniformDerivBounds_linear h𝒯 (R := max C 0 + 2) (by
    linarith [le_max_right C 0])).of_le le_top).exists_norm_sub_le (isOpen_jets _)
  refine ⟨M, hM0, fun T hT x y X Y X' Y' hx hxC hxy hX hY hX' hY' => ?_⟩
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have hy := snd_ne_zero_of_relDist_le hx hxy
  have h1 (p P Q : Phase) (hp : p.2 ≠ 0) : fderiv ℝ (lowTerm N T.acs p P Q Complex.I) 0 =
      fderiv ℝ (lowTerm N (T.scale ‖x.2‖).acs (scaleFibre ‖x.2‖⁻¹ p) (scaleFibre ‖x.2‖⁻¹ P)
        (scaleFibre ‖x.2‖⁻¹ Q) Complex.I) 0 := by
    rw [← hN.fderiv_lowTerm_scale (h𝒯.contDiffOn_acs T hT) hc
      (smul_ne_zero (inv_ne_zero hc.ne') hp), scaleFibre_scaleFibre_inv hc.ne',
      scaleFibre_scaleFibre_inv hc.ne', scaleFibre_scaleFibre_inv hc.ne']
  rw [h1 x X Y hx, h1 y X' Y' hy]
  have e1 (P Q : Phase) : ‖scaleFibre ‖x.2‖⁻¹ P - scaleFibre ‖x.2‖⁻¹ Q‖ =
      ‖fibreScaling ‖x.2‖⁻¹ (P - Q)‖ := by
    rw [map_sub]
    rfl
  refine (hM ⟨_, h𝒯.scale_mem T hT _ hc⟩ (scaleFibre ‖x.2‖⁻¹ x, scaleFibre ‖x.2‖⁻¹ X,
    scaleFibre ‖x.2‖⁻¹ Y) (scaleFibre ‖x.2‖⁻¹ y, scaleFibre ‖x.2‖⁻¹ X',
    scaleFibre ‖x.2‖⁻¹ Y') fun w hw => ?_).trans ?_
  · obtain ⟨h2, h3, h4⟩ : ‖w.1 - scaleFibre ‖x.2‖⁻¹ x‖ ≤ 1 / 4 ∧
        ‖w.2.1 - fibreScaling ‖x.2‖⁻¹ X‖ ≤ 1 / 4 ∧ ‖w.2.2 - fibreScaling ‖x.2‖⁻¹ Y‖ ≤ 1 / 4 := by
      have h5 := norm_sub_le_of_segment (r := 1 / 4) (by norm_num)
        (max_le ((norm_scaleFibre_sub_le x y).trans hxy)
          (max_le ((e1 _ _).trans_le hX') ((e1 _ _).trans_le hY'))) hw
      exact ⟨(norm_fst_le _).trans h5, (norm_fst_le _).trans ((norm_snd_le _).trans h5),
        (norm_snd_le _).trans ((norm_snd_le _).trans h5)⟩
    obtain ⟨h5, h6, h7⟩ := bounds_of_normalised hx h2
    have h8 := norm_sub_norm_le w.2.1 (fibreScaling ‖x.2‖⁻¹ X)
    have h9 := norm_sub_norm_le w.2.2 (fibreScaling ‖x.2‖⁻¹ Y)
    have h10 := le_max_left C 0
    exact ⟨h5, h6, by linarith, by linarith, by linarith⟩
  · refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [add_assoc]
    refine max_le ((norm_scaleFibre_sub_le x y).trans (le_add_of_nonneg_right (by positivity)))
      (max_le ((e1 _ _).trans_le ?_) ((e1 _ _).trans_le ?_))
    · rw [add_left_comm]
      exact le_add_of_nonneg_right (add_nonneg ((norm_nonneg _).trans (norm_scaleFibre_sub_le x y))
        (norm_nonneg _))
    · rw [← add_assoc]
      exact le_add_of_nonneg_left (add_nonneg ((norm_nonneg _).trans (norm_scaleFibre_sub_le x y))
        (norm_nonneg _))

theorem isInvertible_complexFrame (h𝒯 : IsFamily 𝒯) {T : Target} (hT : T ∈ 𝒯) {x : Phase}
    (hx : x.2 ≠ 0) : (complexFrame T.acs x).IsInvertible := by
  obtain ⟨C, -, hC⟩ := exists_complexFrame_bound h𝒯 ‖x.1‖
  exact (hC T hT x hx le_rfl).1

theorem smul_linearTerm (r : ℝ) (u : ℂ → Phase) (z : ℂ) : r • linearTerm N J u z =
    fderiv ℝ (lowTerm N J (u z) (r • fderivWithin ℝ u upperHalf z 1)
      (r • fderivWithin ℝ u upperHalf z Complex.I) Complex.I) 0 := by
  rw [linearTerm, ← Pi.smul_apply, ← fderiv_const_smul_field]
  congr 1
  funext v
  exact (lowTerm_smul r _ _ _ _ v).symm

/-- **Near maps have near equations.** -/
theorem IsRetraction.exists_field (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (C : ℝ) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ T ∈ 𝒯, ∀ (X : Finset ℂ) (u u' : ℂ → Phase) (O : Set ℂ) (η : ℝ),
      IsBoundedMap L X C u → IsOpen O → ContDiffOn ℝ ∞ u' ((O ∩ upperHalf) \ X) →
      (∀ s : ℝ, (s : ℂ) ∈ O \ X → u' s ∈ L) → η ≤ ρ →
      (∀ z ∈ (O ∩ upperHalf) \ X, Gluing.jetDist (scale X z) u u' z ≤ η) →
      ∃ G : ℂ → Vec →L[ℝ] Vec, ContDiffOn ℝ ∞ G ((O ∩ upperHalf) \ X) ∧
        (∀ s : ℝ, (s : ℂ) ∈ O \ X → (boundarySpace N T.acs (u s)).map (G s).toLinearMap =
          boundarySpace N T.acs (u' s)) ∧
        ∀ z ∈ (O ∩ upperHalf) \ X, ‖G z - .id ℝ _‖ ≤ M * η ∧
          scale X z * ‖fderivWithin ℝ G upperHalf z‖ ≤ M * η ∧
          scale X z * ‖linearTerm N T.acs u' z - linearTerm N T.acs u z‖ ≤ M * η := by
  obtain ⟨M, hM0, hM⟩ := hN.exists_carryTerm_bound h𝒯 C
  obtain ⟨M', hM0', hM'⟩ := hN.exists_linear_bound h𝒯 C
  refine ⟨min (1 / 4) (1 / (2 * (M + 1))), by positivity, max (M * (1 + |C|)) (3 * M'),
    fun T hT X u u' O η hu hO hu' hL' hη hjet => ?_⟩
  set S := (O ∩ upperHalf) \ (X : Set ℂ)
  have hS (z) (hz : z ∈ S) : z ∈ upperHalf \ (X : Set ℂ) := ⟨hz.1.2, hz.2⟩
  have hr (z) : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hrel (z) (hz : z ∈ S) : relDist (u' z) (u z) ≤ η :=
    (le_add_of_nonneg_right (mul_nonneg (hr z) (by positivity))).trans (hjet z hz)
  have hη4 : η ≤ 1 / 4 := hη.trans (min_le_left _ _)
  have hu0 (z) (hz : z ∈ S) := hu.fibre_ne_zero z (hS z hz)
  have hu0' (z) (hz : z ∈ S) : (u' z).2 ≠ 0 :=
    snd_ne_zero_of_relDist_le (hu0 z hz) ((hrel z hz).trans hη4)
  have hi (x : Phase) (hx : x.2 ≠ 0) := isInvertible_complexFrame h𝒯 hT hx
  have hcar (z) (hz : z ∈ S) : ‖carryTerm N T.acs (u z) (u' z)‖ ≤ M * η :=
    (hM T hT _ _ (hu0 z hz) (hu.norm_le z (hS z hz)) ((hrel z hz).trans hη4)).1.trans
      (mul_le_mul_of_nonneg_left (hrel z hz) hM0)
  refine ⟨fun z => .id ℝ Vec + carryTerm N T.acs (u z) (u' z), ?_, fun s hs => ?_, fun z hz => ?_⟩
  · have h1 := hN.contDiffOn_displacementPart (h𝒯.contDiffOn_acs T hT) hi
    have h2 := h1.comp (hu.contDiffOn.mono hS) hu0
    exact contDiffOn_const.add (((h1.comp hu' hu0').sub h2).clm_comp
      ((h2.add h2).add contDiffOn_const))
  · have hs' : (s : ℂ) ∈ S := ⟨⟨hs.1, by simp [upperHalf]⟩, hs.2⟩
    refine hN.map_boundarySpace hL (hu.boundary s hs.2) (hL' s hs) (hi _ (hu0 _ hs'))
      (hi _ (hu0' _ hs')) ((hcar _ hs').trans_lt ?_)
    have h1 := mul_le_mul_of_nonneg_left (hη.trans (min_le_right _ _)) hM0
    refine h1.trans_lt ?_
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  · have hη0 : 0 ≤ η := (add_nonneg (norm_nonneg _) (by positivity)).trans (hrel z hz)
    set r := scale X z
    set D := fderivWithin ℝ u upperHalf z
    set D' := fderivWithin ℝ u' upperHalf z
    set F := fibreScaling ‖(u z).2‖⁻¹
    have hXz : ((X : Set ℂ)ᶜ) ∈ 𝓝 z := X.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2
    have hD : HasFDerivWithinAt u D upperHalf z :=
      (((hu.contDiffOn.differentiableOn (by simp)) z (hS z hz)).mono_of_mem_nhdsWithin
        (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hXz))).hasFDerivWithinAt
    have hD' : HasFDerivWithinAt u' D' upperHalf z :=
      (((hu'.differentiableOn (by simp)) z hz).mono_of_mem_nhdsWithin
        (Filter.inter_mem (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz.1.1))
          self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds hXz))).hasFDerivWithinAt
    have h1 : r * ‖F.comp (D' - D)‖ ≤ η := by
      refine le_trans ?_ ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _)
        (by positivity))).trans (hjet z hz))
      exact mul_le_mul_of_nonneg_left (norm_fibreScaling_comp_le (by positivity) _) (hr z)
    have h2 : r * ‖F.comp D‖ ≤ C :=
      (mul_le_mul_of_nonneg_left (norm_fibreScaling_comp_le (by positivity) _) (hr z)).trans
        (hu.gradient_le z (hS z hz))
    have hC : C ≤ |C| := le_abs_self C
    have hb : M * (1 + |C|) * η ≤ max (M * (1 + |C|)) (3 * M') * η :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hη0
    refine ⟨?_, ?_, ?_⟩
    · rw [add_sub_cancel_left]
      refine (hcar z hz).trans (hb.trans' ?_)
      nlinarith [mul_nonneg (mul_nonneg hM0 (abs_nonneg C)) hη0]
    · obtain ⟨-, A, hA, hAb⟩ := hM T hT _ _ (hu0 z hz) (hu.norm_le z (hS z hz))
        ((hrel z hz).trans hη4)
      have h3 : HasFDerivWithinAt (fun w => .id ℝ Vec + carryTerm N T.acs (u w) (u' w))
          (A.comp (D.prod D')) upperHalf z :=
        (hA.comp_hasFDerivWithinAt z (hD.prodMk hD')).const_add (.id ℝ Vec)
      rw [h3.fderivWithin (uniqueDiffOn_upperHalf z hz.1.2)]
      have h4 : ‖A.comp (D.prod D')‖ ≤ M * (‖F.comp (D' - D)‖ + η * ‖F.comp D‖) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
        refine (hAb (D e) (D' e)).trans ?_
        rw [mul_assoc, add_mul, mul_assoc η]
        refine mul_le_mul_of_nonneg_left (add_le_add ((F.comp (D' - D)).le_opNorm e)
          (mul_le_mul (hrel z hz) ((F.comp D).le_opNorm e) (norm_nonneg _) hη0)) hM0
      refine (mul_le_mul_of_nonneg_left h4 (hr z)).trans (hb.trans' ?_)
      have h5 : r * (M * (‖F.comp (D' - D)‖ + η * ‖F.comp D‖)) =
        M * (r * ‖F.comp (D' - D)‖ + η * (r * ‖F.comp D‖)) := by ring
      rw [h5, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hM0
      nlinarith [mul_le_mul_of_nonneg_left (h2.trans hC) hη0]
    · have h3 : r * ‖linearTerm N T.acs u' z - linearTerm N T.acs u z‖ =
          ‖r • linearTerm N T.acs u' z - r • linearTerm N T.acs u z‖ :=
        (norm_smul_of_nonneg (hr z) _).symm.trans (congrArg norm (smul_sub r _ _))
      have h4 (A : ℂ →L[ℝ] Phase) (e : ℂ) (he : ‖e‖ = 1) : ‖F (r • A e)‖ ≤ r * ‖F.comp A‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (hr z)]
        exact mul_le_mul_of_nonneg_left ((F.comp A).le_of_opNorm_le_of_le le_rfl he.le |>.trans_eq
          (mul_one _)) (hr z)
      have h5 (e : ℂ) (he : ‖e‖ = 1) : ‖F (r • D' e - r • D e)‖ ≤ η := by
        rw [← smul_sub]
        exact (h4 (D' - D) e he).trans h1
      rw [h3, smul_linearTerm, smul_linearTerm]
      refine (hM' T hT _ _ _ _ _ _ (hu0 z hz) (hu.norm_le z (hS z hz)) ((hrel z hz).trans hη4)
        ((h4 D 1 norm_one).trans h2) ((h4 D _ Complex.norm_I).trans h2)
        ((h5 1 norm_one).trans hη4) ((h5 _ Complex.norm_I).trans hη4)).trans ?_
      have h6 : 3 * M' * η ≤ max (M * (1 + |C|)) (3 * M') * η :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hη0
      refine h6.trans' ?_
      have h7 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hrel z hz) (h5 1 norm_one))
        (h5 _ Complex.norm_I)) hM0'
      linarith

end KnotContact

/-
Symmetric antilinear fields in the contact planes.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ContactPart
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Variation

/-!
# Symmetric antilinear fields in the contact planes

Two vectors of a contact plane make a symmetric antilinear map of it, and every vector of the plane
is a value of such a map at a given one.  Two constant vectors of the phase space so give a field
which keeps cylindrical structures.

## Main definitions

* `KnotContact.symmMap j a b`: the map made of two vectors.
* `KnotContact.symmField J a b`: the field made of two constant vectors.

## Main results

* `KnotContact.exists_symmMap_eq`: all vectors are values.
* `KnotContact.isContactVariation_symmField`: the fields are variations.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The pairing with a vector. -/
private def pairingForm (w : Phase) : Phase →L[ℝ] ℝ :=
  innerSL ℝ w.1 ∘L ContinuousLinearMap.snd ℝ Space Space -
    innerSL ℝ w.2 ∘L ContinuousLinearMap.fst ℝ Space Space

private theorem pairingForm_apply (v w : Phase) : pairingForm w v = liouvillePairing v w := by
  simp [pairingForm, liouvillePairing, real_inner_comm]

/-- The symmetric antilinear map made of two vectors. -/
def symmMap (j : Phase →L[ℝ] Phase) (a b : Phase) : Phase →L[ℝ] Phase :=
  (pairingForm (j a)).smulRight b + (pairingForm (j b)).smulRight a +
    (pairingForm a).smulRight (j b) + (pairingForm b).smulRight (j a)

theorem symmMap_apply (j : Phase →L[ℝ] Phase) (a b v : Phase) :
    symmMap j a b v = liouvillePairing v (j a) • b + liouvillePairing v (j b) • a +
      liouvillePairing v a • j b + liouvillePairing v b • j a := by
  simp [symmMap, pairingForm_apply]

variable {J : Phase → Phase →L[ℝ] Phase} {x a b v w : Phase}

/-- The pairing with a vector of the contact plane only sees the part there. -/
theorem liouvillePairing_contactPart (hw : w ∈ contactSpace x) (v : Phase) :
    liouvillePairing (contactPart x v) w = liouvillePairing v w := by
  have h1 := hw.1
  have h2 := hw.2
  rw [real_inner_comm] at h2
  simp only [liouvillePairing, contactPart_apply, orthogonalPart_apply, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1, h2]
  ring

theorem IsCylindrical.liouvillePairing_map (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (v : Phase)
    (hw : w ∈ contactSpace x) : liouvillePairing (J x v) (J x w) = liouvillePairing v w := by
  rw [← liouvillePairing_contactPart (hJ.mapsTo_contact x hx w hw), hJ.contactPart_apply hx,
    hJ.pairing_map x hx _ (contactPart_mem_contactSpace hx v) w hw, liouvillePairing_contactPart hw]

theorem IsCylindrical.liouvillePairing_map_left (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (v : Phase)
    (hw : w ∈ contactSpace x) : liouvillePairing (J x v) w = -liouvillePairing v (J x w) := by
  rw [← hJ.liouvillePairing_map hx _ hw, hJ.apply_apply x hx, liouvillePairing_neg_left]

theorem symmMap_mem (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (ha : a ∈ contactSpace x)
    (hb : b ∈ contactSpace x) (v : Phase) : symmMap (J x) a b v ∈ contactSpace x := by
  have ha' := hJ.mapsTo_contact x hx a ha
  have hb' := hJ.mapsTo_contact x hx b hb
  rw [symmMap_apply]
  constructor <;> simp [inner_add_right, inner_smul_right, ha.1, hb.1, ha'.1, hb'.1, ha.2, hb.2,
    ha'.2, hb'.2]

theorem symmMap_map (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (ha : a ∈ contactSpace x)
    (hb : b ∈ contactSpace x) (v : Phase) :
    symmMap (J x) a b (J x v) = -J x (symmMap (J x) a b v) := by
  simp only [symmMap_apply, map_add, map_smul, hJ.liouvillePairing_map hx v ha,
    hJ.liouvillePairing_map hx v hb, hJ.liouvillePairing_map_left hx v ha,
    hJ.liouvillePairing_map_left hx v hb, hJ.apply_apply x hx]
  module

theorem symmMap_radial (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (ha : a ∈ contactSpace x)
    (hb : b ∈ contactSpace x) : symmMap (J x) a b (0, x.2) = 0 := by
  have h : ∀ {w}, w ∈ contactSpace x → liouvillePairing (0, x.2) w = 0 := fun hw => by
    simp [liouvillePairing, hw.1]
  rw [symmMap_apply, h ha, h hb, h (hJ.mapsTo_contact x hx a ha), h (hJ.mapsTo_contact x hx b hb)]
  simp

theorem liouvillePairing_symmMap (v w : Phase) :
    liouvillePairing (symmMap (J x) a b v) w = -liouvillePairing v (symmMap (J x) a b w) := by
  have h := fun v => liouvillePairing_swap v w
  simp only [symmMap_apply, liouvillePairing_add_left, liouvillePairing_add_right,
    liouvillePairing_smul_left, liouvillePairing_smul_right]
  rw [h a, h b, h (J x a), h (J x b)]
  ring

theorem liouvillePairing_scaleFibre (c : ℝ) (v w : Phase) :
    liouvillePairing (scaleFibre c v) (scaleFibre c w) = c * liouvillePairing v w := by
  simp only [liouvillePairing, scaleFibre, real_inner_smul_left]
  ring

theorem contactPart_scaleFibre {c : ℝ} (hc : c ≠ 0) (x v : Phase) :
    contactPart (scaleFibre c x) (scaleFibre c v) = scaleFibre c (contactPart x v) := by
  ext1
  · simp [contactPart_apply, scaleFibre, orthogonalPart_smul hc]
  · simp [contactPart_apply, scaleFibre, orthogonalPart_smul hc]

theorem symmMap_scaleFibre (hJ : IsCylindrical J) (hx : x.2 ≠ 0) {c : ℝ} (hc : 0 < c)
    (a b v : Phase) : symmMap (J (scaleFibre c x)) (scaleFibre c a) (scaleFibre c b)
      (scaleFibre c v) = c • scaleFibre c (symmMap (J x) a b v) := by
  have h : ∀ v, J (scaleFibre c x) (scaleFibre c v) = scaleFibre c (J x v) :=
    hJ.apply_scale x c hx hc
  simp only [symmMap_apply, h, liouvillePairing_scaleFibre]
  ext1 <;> simp [scaleFibre] <;> module

/-- The symmetric antilinear field in the contact planes made of two vectors. -/
def symmField (J : Phase → Phase →L[ℝ] Phase) (a b x : Phase) : Phase →L[ℝ] Phase :=
  ‖x.2‖⁻¹ • symmMap (J x) (contactPart x (scaleFibre ‖x.2‖ a)) (contactPart x (scaleFibre ‖x.2‖ b))

theorem symmField_scaleFibre (hJ : IsCylindrical J) (hx : x.2 ≠ 0) {c : ℝ} (hc : 0 < c)
    (a b v : Phase) :
    symmField J a b (scaleFibre c x) (scaleFibre c v) = scaleFibre c (symmField J a b x v) := by
  have h1 : ‖(scaleFibre c x).2‖ = c * ‖x.2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le]
  have h2 : ∀ a, contactPart (scaleFibre c x) (scaleFibre (c * ‖x.2‖) a) =
      scaleFibre c (contactPart x (scaleFibre ‖x.2‖ a)) := fun a => by
    rw [← scaleFibre_scaleFibre, contactPart_scaleFibre hc.ne']
  rw [symmField, h1, h2, h2, _root_.smul_apply, symmMap_scaleFibre hJ hx hc,
    symmField, _root_.smul_apply, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]
  ext1 <;> simp [scaleFibre, smul_comm c]

theorem contDiffOn_symmField (hJ : IsCylindrical J) (a b : Phase) :
    ContDiffOn ℝ ∞ (symmField J a b) {x | x.2 ≠ 0} := by
  have hn : ContDiffOn ℝ ∞ (fun x : Phase => ‖x.2‖) {x | x.2 ≠ 0} := fun x hx =>
    (contDiffAt_snd.norm ℝ hx).contDiffWithinAt
  have h1 : ∀ a : Phase, ContDiffOn ℝ ∞ (fun x : Phase => contactPart x (scaleFibre ‖x.2‖ a))
      {x | x.2 ≠ 0} := fun a =>
    contDiffOn_contactPart.clm_apply (contDiffOn_const.prodMk (hn.smul contDiffOn_const))
  have h2 := fun a => hJ.contDiffOn.clm_apply (h1 a)
  have h3 : ∀ (v : Phase) {f : Phase → Phase}, ContDiffOn ℝ ∞ f {x | x.2 ≠ 0} →
      ContDiffOn ℝ ∞ (fun x => liouvillePairing v (f x)) {x | x.2 ≠ 0} := fun v f hf =>
    (contDiffOn_const.inner ℝ hf.fst).sub (hf.snd.inner ℝ contDiffOn_const)
  refine (hn.inv fun x hx => norm_ne_zero_iff.2 hx).smul (contDiffOn_clm_apply.2 fun v => ?_)
  simp only [symmMap_apply]
  exact ((((h3 v (h2 a)).smul (h1 b)).add ((h3 v (h2 b)).smul (h1 a))).add
    ((h3 v (h1 a)).smul (h2 b))).add ((h3 v (h1 b)).smul (h2 a))

/-- Multiples of a symmetric antilinear field are variations. -/
theorem isContactVariation_symmField (hJ : IsCylindrical J) {β : Phase → ℝ}
    (hβ : ContDiffOn ℝ ∞ β {x | x.2 ≠ 0})
    (hβs : ∀ (x : Phase) (c : ℝ), x.2 ≠ 0 → 0 < c → β (scaleFibre c x) = β x) (a b : Phase) {c : ℝ}
    (hc : ∀ x : Phase, x.2 ≠ 0 → ∀ v ∈ contactSpace x,
      4 * liouvillePairing (c • (β x • symmField J a b x) v)
        (J x (c • (β x • symmField J a b x) v)) ≤ liouvillePairing v (J x v)) :
    IsContactVariation J fun x => c • β x • symmField J a b x := by
  have hW : ∀ x v, (c • β x • symmField J a b x) v = (c * (β x * ‖x.2‖⁻¹)) •
      symmMap (J x) (contactPart x (scaleFibre ‖x.2‖ a)) (contactPart x (scaleFibre ‖x.2‖ b)) v :=
    fun x v => by simp [symmField, smul_smul]
  have hm := fun (x : Phase) (hx : x.2 ≠ 0) (a : Phase) =>
    contactPart_mem_contactSpace hx (scaleFibre ‖x.2‖ a)
  refine ⟨contDiffOn_const.fun_smul (hβ.fun_smul (contDiffOn_symmField hJ a b)), fun x hx v => ?_,
    fun x hx => ?_, fun x hx v => ?_, fun x hx v w => ?_, hc, fun x c' hx hc' v => ?_⟩
  · rw [hW, hW, symmMap_map hJ hx (hm x hx a) (hm x hx b), map_smul, smul_neg]
  · rw [hW, symmMap_radial hJ hx (hm x hx a) (hm x hx b), smul_zero]
  · have h := symmMap_mem hJ hx (hm x hx a) (hm x hx b) v
    rw [hW]
    constructor <;> simp [inner_smul_right, h.1, h.2]
  · rw [hW, hW, liouvillePairing_smul_left, liouvillePairing_smul_right, liouvillePairing_symmMap,
      mul_neg]
  · simp only [_root_.smul_apply, symmField_scaleFibre hJ hx hc', hβs x c' hx hc']
    ext1 <;> simp [scaleFibre, smul_comm c']

/-- Every vector of the contact plane is a value of a symmetric antilinear map. -/
theorem exists_symmMap_eq (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (ha : a ∈ contactSpace x)
    (ha0 : a ≠ 0) (hv : v ∈ contactSpace x) : ∃ b ∈ contactSpace x, symmMap (J x) a b a = v := by
  have hN := (hJ.pairing_pos x hx a ha ha0).ne'
  have ha' := hJ.mapsTo_contact x hx a ha
  have h0 : liouvillePairing a a = 0 := sub_self _
  set N := liouvillePairing a (J x a) with hNd
  set g := liouvillePairing a (J x v) with hg
  set o := liouvillePairing a v with ho
  obtain ⟨b, hb⟩ : ∃ b, b = N⁻¹ • (v + (-(2 * N)⁻¹) • (g • a + o • J x a)) := ⟨_, rfl⟩
  have hJb : J x b = N⁻¹ • (J x v + (-(2 * N)⁻¹) • (g • J x a + o • -a)) := by
    simp only [hb, map_smul, map_add, hJ.apply_apply x hx]
  have h1 : liouvillePairing a b = o / (2 * N) := by
    simp only [hb, liouvillePairing_smul_right, liouvillePairing_add_right, h0, ← ho, ← hNd]
    field_simp
    ring
  have h2 : liouvillePairing a (J x b) = g / (2 * N) := by
    simp only [hJb, liouvillePairing_smul_right, liouvillePairing_add_right,
      liouvillePairing_neg_right, h0, ← hg, ← hNd]
    field_simp
    ring
  refine ⟨b, ?_, ?_⟩
  · rw [hb]
    constructor <;> simp [inner_add_right, inner_smul_right, ha.1, hv.1, ha'.1, ha.2, hv.2, ha'.2]
  · rw [symmMap_apply, h0, h1, h2, ← hNd, zero_smul, add_zero, hb, smul_smul, mul_inv_cancel₀ hN,
      one_smul]
    match_scalars <;> field_simp <;> ring

/-- The fields made of combinations of vectors. -/
theorem symmField_eq_sum {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ Phase) (a b y : Phase) :
    symmField J a b y =
      ∑ p : ι × ι, (e.repr a p.1 * e.repr b p.2) • symmField J (e p.1) (e p.2) y := by
  have hadd : ∀ a b : Phase, scaleFibre ‖y.2‖ (a + b) = scaleFibre ‖y.2‖ a + scaleFibre ‖y.2‖ b :=
    fun a b => by simp [scaleFibre]
  have hsmul : ∀ (c : ℝ) (a : Phase), scaleFibre ‖y.2‖ (c • a) = c • scaleFibre ‖y.2‖ a :=
    fun c a => by simp [scaleFibre, smul_comm c]
  let B : Phase →ₗ[ℝ] Phase →ₗ[ℝ] Phase →L[ℝ] Phase := LinearMap.mk₂ ℝ
    (fun a b => symmField J a b y) (fun a a' b => ?_) (fun c a b => ?_) (fun a b b' => ?_)
      fun c a b => ?_
  · have h := LinearMap.sum_repr_mul_repr_mul (B := B) e e a b
    rw [Finsupp.sum_fintype _ _ fun i => by simp] at h
    rw [Fintype.sum_prod_type]
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finsupp.sum_fintype _ _ fun i => by simp]
    simp only [smul_smul]
    rfl
  all_goals
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [symmField, _root_.smul_apply, _root_.add_apply, symmMap_apply, hadd, hsmul, map_add,
      map_smul, liouvillePairing_add_right, liouvillePairing_smul_right]
    module

end KnotContact

end

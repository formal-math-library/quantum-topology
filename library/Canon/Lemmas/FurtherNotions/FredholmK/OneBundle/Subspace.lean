import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Separable
import Canon.Lemmas.FurtherNotions.FredholmK.Stable
import Canon.Lemmas.FurtherNotions.FredholmK.TwistedOp

/-!
# Constant subbundles

Subspaces of the fibre of a twisted Hilbert bundle that the action and the gradation preserve.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.Subspace`: such a subspace.
* `FurtherNotions.TwistedHilbertBundle.Subspace.bundle`: its bundle.
* `FurtherNotions.TwistedHilbertBundle.Subspace.family`: the part of a Fredholm family on it.
* `FurtherNotions.TwistedHilbertBundle.Subspace.splitting`: the bundle splits into the subbundle and its
  orthogonal complement.

## Main results

* `FurtherNotions.TwistedHilbertBundle.exists_subspace`: over a compact space a separable set of vectors
  lies in a separable subbundle that a separable set of operators preserves.
* `FurtherNotions.FredholmK.exists_mk_eq`: over a compact space every class is that of a family on a
  bundle with separable fibre.
-/

noncomputable section

open KTheory TopologicalSpace
open scoped InnerProductSpace

namespace FurtherNotions

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} (K : TwistedHilbertBundle τ)

/-- A complete subspace that the action and the gradation preserve. -/
structure Subspace where
  /-- The subspace. -/
  carrier : Submodule ℂ K.fiber
  /-- It is complete. -/
  [completeSpace : CompleteSpace carrier]
  /-- The action preserves it. -/
  op_mem : ∀ e x, ∀ v ∈ carrier, K.op e x v ∈ carrier
  /-- The gradation preserves it. -/
  grading_mem : ∀ x, ∀ v ∈ carrier, K.grading x v ∈ carrier

variable {K} (E : K.Subspace)

namespace Subspace

instance : CompleteSpace E.carrier := E.completeSpace

/-- The part of a real-linear operator on the subspace. -/
def cut (A : K.fiber →L[ℝ] K.fiber) : E.carrier →L[ℝ] E.carrier :=
  (E.carrier.orthogonalProjectionOnto.restrictScalars ℝ) ∘L A ∘L
    (E.carrier.subtypeL.restrictScalars ℝ)

lemma continuous_cut : Continuous E.cut :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

lemma coe_cut {A : K.fiber →L[ℝ] K.fiber} (hA : ∀ v ∈ E.carrier, A v ∈ E.carrier)
    (v : E.carrier) : (E.cut A v : K.fiber) = A v :=
  congrArg Subtype.val
    (E.carrier.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A v, hA v v.2⟩)

/-- The part of an operator on the subspace. -/
def cutC (A : K.fiber →L[ℂ] K.fiber) : E.carrier →L[ℂ] E.carrier :=
  E.carrier.orthogonalProjectionOnto ∘L A ∘L E.carrier.subtypeL

lemma continuous_cutC : Continuous E.cutC :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

lemma coe_cutC {A : K.fiber →L[ℂ] K.fiber} (hA : ∀ v ∈ E.carrier, A v ∈ E.carrier)
    (v : E.carrier) : (E.cutC A v : K.fiber) = A v :=
  congrArg Subtype.val
    (E.carrier.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A v, hA v v.2⟩)

lemma isSelfAdjoint_cutC {A : K.fiber →L[ℂ] K.fiber} (hA : ∀ v ∈ E.carrier, A v ∈ E.carrier)
    (h : IsSelfAdjoint A) : IsSelfAdjoint (E.cutC A) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun v w => by
    show ⟪(E.cutC A v : K.fiber), (w : K.fiber)⟫_ℂ = ⟪(v : K.fiber), (E.cutC A w : K.fiber)⟫_ℂ
    rw [E.coe_cutC hA, E.coe_cutC hA]
    exact h.isSymmetric _ _

/-- The bundle of the subspace. -/
def bundle : TwistedHilbertBundle τ where
  fiber := E.carrier
  op e := ⟨fun x => E.cut (K.op e x), E.continuous_cut.comp (K.op e).continuous⟩
  op_mul e e' x v := Subtype.ext ((E.coe_cut (E.op_mem _ _) v).trans ((K.op_mul e e' x v).trans
    ((congrArg _ (E.coe_cut (E.op_mem _ _) v).symm).trans (E.coe_cut (E.op_mem _ _) _).symm)))
  op_inl z x v := Subtype.ext ((E.coe_cut (E.op_mem _ _) v).trans (K.op_inl z x v))
  op_lift n x v := Subtype.ext ((E.coe_cut (E.op_mem _ _) v).trans (K.op_lift n x v))
  inner_op e x v w := by
    show ⟪(E.cut (K.op e x) v : K.fiber), (E.cut (K.op e x) w : K.fiber)⟫_ℂ = _
    rw [E.coe_cut (E.op_mem _ _), E.coe_cut (E.op_mem _ _), K.inner_op]
    rfl
  grading := ⟨fun x => E.cutC (K.grading x), E.continuous_cutC.comp K.grading.continuous⟩
  isSelfAdjoint_grading x := E.isSelfAdjoint_cutC (E.grading_mem x) (K.isSelfAdjoint_grading x)
  grading_grading x v := Subtype.ext ((E.coe_cutC (E.grading_mem _) _).trans
    ((congrArg _ (E.coe_cutC (E.grading_mem _) v)).trans (K.grading_grading x v)))
  op_grading e x v := Subtype.ext ((E.coe_cut (E.op_mem _ _) _).trans
    ((congrArg _ (E.coe_cutC (E.grading_mem _) v)).trans ((K.op_grading e x v).trans
      (congrArg (_ • ·) ((congrArg _ (E.coe_cut (E.op_mem _ _) v).symm).trans
        (E.coe_cutC (E.grading_mem _) _).symm)))))

/-- The part of a family on the subspace. -/
def family (F : K.OddFredholm) (hF : ∀ x, ∀ v ∈ E.carrier, F.toFun x v ∈ E.carrier) :
    E.bundle.OddFredholm where
  toFun := ⟨fun x => E.cutC (F.toFun x), E.continuous_cutC.comp F.toFun.continuous⟩
  isSelfAdjoint x := E.isSelfAdjoint_cutC (hF x) (F.isSelfAdjoint x)
  odd x := fun v : E.carrier => Subtype.ext ((E.coe_cutC (hF _) _).trans
    ((congrArg _ (E.coe_cutC (E.grading_mem _) v)).trans ((F.odd x v).trans
      (congrArg (- ·) ((congrArg _ (E.coe_cutC (hF _) v).symm).trans
        (E.coe_cutC (E.grading_mem _) _).symm)))))
  isCompactOperator x := by
    have e : E.cutC (F.toFun x) * E.cutC (F.toFun x) - 1 = E.cutC (F.toFun x * F.toFun x - 1) :=
      ContinuousLinearMap.ext fun v => Subtype.ext (by
        have h : ∀ v ∈ E.carrier, (F.toFun x * F.toFun x - 1) v ∈ E.carrier := fun v hv =>
          sub_mem (hF x _ (hF x v hv)) hv
        rw [E.coe_cutC h]
        show (E.cutC (F.toFun x) (E.cutC (F.toFun x) v) : K.fiber) - v = _
        rw [E.coe_cutC (hF x), E.coe_cutC (hF x)]
        rfl)
    have h : IsCompactOperator (E.cutC (F.toFun x * F.toFun x - 1)) :=
      ((F.isCompactOperator x).comp_clm E.carrier.subtypeL).clm_comp
        E.carrier.orthogonalProjectionOnto
    rw [← e] at h
    exact h
  op_toFun e x := fun v : E.carrier => Subtype.ext ((E.coe_cut (E.op_mem _ _) _).trans
    ((congrArg _ (E.coe_cutC (hF _) v)).trans ((F.op_toFun e x v).trans
      (congrArg (_ • ·) ((congrArg _ (E.coe_cut (E.op_mem _ _) v).symm).trans
        (E.coe_cutC (hF _) _).symm)))))

/-- The orthogonal complement. -/
def orthogonal : K.Subspace where
  carrier := E.carrierᗮ
  op_mem e x v hv w hw := by
    rw [← K.op_op_inv e x w, K.inner_op, hv _ (E.op_mem _ _ w hw), map_zero]
  grading_mem x v hv w hw :=
    ((K.isSelfAdjoint_grading x).isSymmetric w v).symm.trans (hv _ (E.grading_mem x w hw))

/-- The projection of the image of a vector is that of the image of its projection. -/
lemma project_apply {A : K.fiber → K.fiber} (hA : ∀ v w, A (v - w) = A v - A w)
    (h : ∀ v ∈ E.carrierᗮ, A v ∈ E.carrierᗮ) (v : K.fiber) :
    E.carrier.orthogonalProjectionOnto (A v) =
      E.carrier.orthogonalProjectionOnto (A (E.carrier.orthogonalProjectionOnto v : K.fiber)) := by
  rw [← sub_eq_zero, ← map_sub, ← hA]
  exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    (h _ (Submodule.sub_starProjection_mem_orthogonal v))

/-- The same for the orthogonal complement. -/
lemma project_orthogonal_apply {A : K.fiber → K.fiber} (hA : ∀ v w, A (v - w) = A v - A w)
    (h : ∀ v ∈ E.carrier, A v ∈ E.carrier) (v : K.fiber) :
    E.carrierᗮ.orthogonalProjectionOnto (A v) =
      E.carrierᗮ.orthogonalProjectionOnto
        (A (E.carrierᗮ.orthogonalProjectionOnto v : K.fiber)) :=
  E.orthogonal.project_apply hA (by
    show ∀ v ∈ E.carrierᗮᗮ, A v ∈ E.carrierᗮᗮ
    rwa [Submodule.orthogonal_orthogonal]) v

/-- A bundle splits into a subbundle and its orthogonal complement. -/
def splitting : K.Splitting E.bundle E.orthogonal.bundle where
  fst := .const _ E.carrier.orthogonalProjectionOnto
  snd := .const _ E.carrierᗮ.orthogonalProjectionOnto
  norm_sq _ v := (Submodule.norm_sq_eq_add_norm_sq_projection v E.carrier).symm
  surjective _ := fun (v : E.carrier) (w : E.carrierᗮ) => ⟨v + w, by
    show E.carrier.orthogonalProjectionOnto (v + w : K.fiber) = v
    rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal w.2, add_zero], by
    show E.carrierᗮ.orthogonalProjectionOnto (v + w : K.fiber) = w
    rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero v.2, zero_add]⟩
  fst_op e x v := E.project_apply (map_sub (K.op e x)) (E.orthogonal.op_mem e x) v
  snd_op e x v := E.project_orthogonal_apply (map_sub (K.op e x)) (E.op_mem e x) v
  fst_grading x v := E.project_apply (map_sub (K.grading x)) (E.orthogonal.grading_mem x) v
  snd_grading x v := E.project_orthogonal_apply (map_sub (K.grading x)) (E.grading_mem x) v

end Subspace

variable (K) in
/-- **A separable set of vectors lies in a separable subbundle that given operators preserve.** -/
theorem exists_subspace [CompactSpace τ.space] [τ.kernel.FiniteIndex]
    {A : Set (K.fiber →L[ℂ] K.fiber)} (hA : IsSeparable A) {C : Set K.fiber} (hC : IsSeparable C) :
    ∃ E : K.Subspace, SeparableSpace E.carrier ∧ C ⊆ E.carrier ∧
      ∀ a ∈ A, ∀ v ∈ E.carrier, a v ∈ E.carrier := by
  have hr := (ContinuousLinearMap.restrictScalarsL ℂ K.fiber K.fiber ℝ ℝ).continuous
  have h₁ : IsSeparable (⋃ q, Set.range (K.op (cosetSec τ q))) := isSeparable_iUnion.2 fun q =>
    (isCompact_range (K.op _).continuous).isSeparable
  have h₂ := (isCompact_range K.grading.continuous).isSeparable
  obtain ⟨E, hE, hs, hCE, hAE⟩ := exists_separable_submodule
    (((hA.union h₂).image hr).union h₁) hC
  have hop (q) (x v) (hv : v ∈ E) : K.op (cosetSec τ q) x v ∈ E :=
    hAE _ (Or.inr (Set.mem_iUnion.2 ⟨q, x, rfl⟩)) v hv
  have : CompleteSpace E := hE.completeSpace_coe
  refine ⟨⟨E, fun e x v hv => ?_, fun x v hv => hAE _ (Or.inl ⟨_, Or.inr ⟨x, rfl⟩, rfl⟩) v hv⟩,
    hs.separableSpace, hCE, fun a ha v hv => hAE _ (Or.inl ⟨a, Or.inl ha, rfl⟩) v hv⟩
  have hk : τ.extension.ext.rightHom ((cosetSec τ (coset τ e))⁻¹ * e) ∈ τ.kernel := by
    rw [← QuotientGroup.eq_one_iff, map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact inv_mul_eq_one.2 (coset_cosetSec τ (coset τ e))
  rw [← mul_inv_cancel_left (cosetSec τ (coset τ e)) e, K.op_mul, K.op_kernel hk]
  exact hop _ _ _ (E.smul_mem _ hv)

end TwistedHilbertBundle

/-- **Over a compact space every class is that of a family on a bundle with separable fibre.** -/
theorem FredholmK.exists_mk_eq {τ : EquivariantTwist} [CompactSpace τ.space]
    [τ.kernel.FiniteIndex] (a : FredholmK τ) :
    ∃ P : TwistedFredholm τ, SeparableSpace P.bundle.fiber ∧ mk P = a := by
  obtain ⟨⟨K, F⟩, rfl⟩ := mk_surjective a
  have hF := F.toFun.continuous
  obtain ⟨E, hs, hE, hE'⟩ := K.exists_subspace (isCompact_range hF).isSeparable
    (isSeparable_range_of_isCompactOperator ((hF.mul hF).sub continuous_const) F.isCompactOperator)
  have h₁ (x) := hE' _ ⟨x, rfl⟩
  have hsym (x v w) : ⟪F.toFun x v, w⟫_ℂ = ⟪v, F.toFun x w⟫_ℂ := (F.isSelfAdjoint x).isSymmetric v w
  have h₂ (x) (v) (hv : v ∈ E.carrierᗮ) : F.toFun x v ∈ E.carrierᗮ := fun w hw =>
    (hsym x w v).symm.trans (hv _ (h₁ x w hw))
  have h₃ (x) (v) (hv : v ∈ E.carrierᗮ) : F.toFun x (F.toFun x v) = v := by
    have h : F.toFun x (F.toFun x v) - v ∈ E.carrier := hE ⟨(x, v), rfl⟩
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 E.carrier.orthogonal_disjoint _ h
      (sub_mem (h₂ x _ (h₂ x v hv)) hv))
  refine ⟨⟨E.bundle, E.family F h₁⟩, hs, ?_⟩
  have h := mk_eq_add (E.splitting.isDirectSum (P := ⟨K, F⟩) (Q := ⟨E.bundle, E.family F h₁⟩)
    (R := ⟨E.orthogonal.bundle, E.orthogonal.family F h₂⟩)
    (fun x => E.project_apply (map_sub (F.toFun x)) (h₂ x))
    fun x => E.project_orthogonal_apply (map_sub (F.toFun x)) (h₁ x))
  rw [h, mk_eq_zero (P := ⟨E.orthogonal.bundle, E.orthogonal.family F h₂⟩) fun x =>
    ContinuousLinearMap.ext fun v => Subtype.ext ?_, add_zero]
  exact (E.orthogonal.coe_cutC (h₂ x) _).trans ((congrArg _ (E.orthogonal.coe_cutC (h₂ x) v)).trans
    (h₃ x _ v.2))

end FurtherNotions

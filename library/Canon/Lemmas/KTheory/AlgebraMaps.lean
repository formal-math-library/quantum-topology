import Canon.Lemmas.KTheory.AlgebraTensor
import Canon.Lemmas.KTheory.OddInvolution

/-!
# Direct sums and odd automorphisms in terms of maps

Direct sums of graded modules are given by inclusions and projections.  For the group with one
element odd automorphisms are given by maps of modules that reverse the gradation.

## Main results

* `Supplements.AlgebraClasses.isDirectSum_iff_equivariant_maps`: direct sums.
* `Supplements.AlgebraClasses.isDirectSum_iff_maps`: direct sums for the group with one element.
* `Supplements.AlgebraClasses.hasOddInvolution_iff_maps`: odd automorphisms.
-/

noncomputable section

open Bundle Topology TensorProduct KTheory

namespace Supplements.AlgebraClasses

variable {τ : EquivariantTwist} {A : AlgebraTwist τ} {P Q R P' : GradedTwistedBundle τ A}

/-- Continuous fibrewise linear maps that commute with the actions of the algebras, and with the
gradations up to a sign. -/
structure IsModuleMap (s : ℂ) (P Q : GradedTwistedBundle τ A)
    (f : ∀ x, P.bundle.E x →ₗ[ℂ] Q.bundle.E x) : Prop where
  continuous : Continuous fun p : TotalSpace ℂ P.bundle.E =>
    (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ Q.bundle.E)
  grading : ∀ x v, f x (P.grading.toFun x v) = s • Q.grading.toFun x (f x v)
  smul : ∀ x a v, f x (P.moduleStructure.smul x a v) = Q.moduleStructure.smul x a (f x v)

/-- **Direct sums in terms of maps**: a graded module `P` is a direct sum of `Q` and `R` exactly
when there are inclusions and projections, maps of graded modules that commute with the group, with
the relations of a direct sum. -/
theorem isDirectSum_iff_equivariant_maps : P.IsDirectSum Q R ↔ ∃ p₁ p₂ i₁ i₂,
    (IsModuleMap 1 P Q p₁ ∧ IsModuleMap 1 P R p₂ ∧ IsModuleMap 1 Q P i₁ ∧ IsModuleMap 1 R P i₂) ∧
    (∀ e x y h v, p₁ y (P.op e h v) = Q.op e h (p₁ x v) ∧
      p₂ y (P.op e h v) = R.op e h (p₂ x v)) ∧
    (∀ x v, p₁ x (i₁ x v) = v) ∧ (∀ x v, p₂ x (i₂ x v) = v) ∧ (∀ x v, p₂ x (i₁ x v) = 0) ∧
    (∀ x v, p₁ x (i₂ x v) = 0) ∧ ∀ x v, i₁ x (p₁ x v) + i₂ x (p₂ x v) = v := by
  have hd := IsInducing.induced fun p : TotalSpace ℂ (Q.bundle.whitneySum R.bundle).E =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ Q.bundle.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ R.bundle.E))
  have h0 : ∀ ξ : ComplexVectorBundle τ.space, Continuous fun x => (⟨x, 0⟩ : TotalSpace ℂ ξ.E) :=
    fun ξ => continuous_iff_continuousAt.2 fun x => by
      obtain ⟨c, hc⟩ := exists_localChart ξ x
      exact (c.continuousAt_iff (b := id) hc).2 ⟨continuousAt_id, by simpa using continuousAt_const⟩
  constructor
  · rintro ⟨f, ⟨hf, hf', hop⟩, hg, hs⟩
    have hg' : ∀ x v w, (f x).symm (Q.grading.toFun x v, R.grading.toFun x w) =
        P.grading.toFun x ((f x).symm (v, w)) := fun x v w => by
      rw [LinearEquiv.symm_apply_eq, hg, LinearEquiv.apply_symm_apply]
    have hs' : ∀ x a v w, (f x).symm (Q.moduleStructure.smul x a v, R.moduleStructure.smul x a w) =
        P.moduleStructure.smul x a ((f x).symm (v, w)) := fun x a v w => by
      rw [LinearEquiv.symm_apply_eq, hs, LinearEquiv.apply_symm_apply]
    refine ⟨fun x => LinearMap.fst ℂ _ _ ∘ₗ (f x).toLinearMap,
      fun x => LinearMap.snd ℂ _ _ ∘ₗ (f x).toLinearMap,
      fun x => (f x).symm.toLinearMap ∘ₗ LinearMap.inl ℂ _ _,
      fun x => (f x).symm.toLinearMap ∘ₗ LinearMap.inr ℂ _ _,
      ⟨⟨(hd.continuous.comp hf).fst, fun x v => by simp [hg], fun x a v => by simp [hs]⟩,
        ⟨(hd.continuous.comp hf).snd, fun x v => by simp [hg], fun x a v => by simp [hs]⟩,
        ⟨hf'.comp (f := fun p : TotalSpace ℂ Q.bundle.E =>
            (⟨p.proj, (p.snd, 0)⟩ : TotalSpace ℂ (Q.bundle.whitneySum R.bundle).E))
            (hd.continuous_iff.2 (continuous_id.prodMk
              ((h0 R.bundle).comp Q.bundle.continuous_proj))),
          fun x v => by simpa using hg' x v 0, fun x a v => by simpa using hs' x a v 0⟩,
        ⟨hf'.comp (f := fun p : TotalSpace ℂ R.bundle.E =>
            (⟨p.proj, (0, p.snd)⟩ : TotalSpace ℂ (Q.bundle.whitneySum R.bundle).E))
            (hd.continuous_iff.2 (((h0 Q.bundle).comp R.bundle.continuous_proj).prodMk
              continuous_id)),
          fun x v => by simpa using hg' x 0 v, fun x a v => by simpa using hs' x a 0 v⟩⟩,
      fun e x y h v => ⟨congrArg Prod.fst (hop e h v), congrArg Prod.snd (hop e h v)⟩,
      fun x v => by simp, fun x v => by simp, fun x v => by simp, fun x v => by simp,
      fun x v => ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk.eta, LinearEquiv.symm_apply_apply]
  · rintro ⟨p₁, p₂, i₁, i₂, ⟨hp₁, hp₂, hi₁, hi₂⟩, hop, h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨fun x => .ofLinearMap ((p₁ x).prod (p₂ x)) ((i₁ x).coprod (i₂ x))
      (LinearMap.ext fun v => by simp [h₁, h₂, h₃, h₄]) (LinearMap.ext fun v => by simp [h₅]),
      ⟨hd.continuous_iff.2 (hp₁.continuous.prodMk hp₂.continuous), ?_, fun e x y h v =>
        Prod.ext (hop e x y h v).1 (hop e x y h v).2⟩,
      fun x v => by simp [hp₁.grading, hp₂.grading], fun x a v => by simp [hp₁.smul, hp₂.smul]⟩
    refine (continuous_total_lincomb P.bundle (Q.bundle.whitneySum R.bundle).continuous_proj
      (continuous_const (y := 1)) (continuous_const (y := 1))
      (hi₁.continuous.comp hd.continuous.fst) (hi₂.continuous.comp hd.continuous.snd)).congr
      fun p => congrArg (TotalSpace.mk p.proj) ?_
    rw [one_smul, one_smul]
    rfl

section OneElement

variable [Subsingleton τ.sym]

/-- For the group with one element every fibrewise linear map commutes with the action. -/
theorem map_op {E F : TwistedBundle τ} (f : ∀ x, E.bundle.E x →ₗ[ℂ] F.bundle.E x)
    (e : τ.extension.carrier) {x y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x)
    (v : E.bundle.E x) : f y (E.op e h v) = F.op e h (f x v) := by
  obtain ⟨z, rfl⟩ : ∃ z, τ.extension.ext.inl z = e := by
    have : e ∈ τ.extension.ext.inl.range := by
      rw [τ.extension.ext.range_inl_eq_ker_rightHom]
      exact Subsingleton.elim _ _
    exact this
  obtain rfl := h.trans (AlgebraTwist.act_eq_self _ x)
  rw [E.op_inl, F.op_inl, map_smul]

/-- **Direct sums in terms of maps**, for the group with one element. -/
theorem isDirectSum_iff_maps : P.IsDirectSum Q R ↔ ∃ p₁ p₂ i₁ i₂,
    (IsModuleMap 1 P Q p₁ ∧ IsModuleMap 1 P R p₂ ∧ IsModuleMap 1 Q P i₁ ∧ IsModuleMap 1 R P i₂) ∧
    (∀ x v, p₁ x (i₁ x v) = v) ∧ (∀ x v, p₂ x (i₂ x v) = v) ∧ (∀ x v, p₂ x (i₁ x v) = 0) ∧
    (∀ x v, p₁ x (i₂ x v) = 0) ∧ ∀ x v, i₁ x (p₁ x v) + i₂ x (p₂ x v) = v :=
  isDirectSum_iff_equivariant_maps.trans <| exists₄_congr fun p₁ p₂ _ _ => and_congr_right fun _ =>
    and_iff_right fun e _ _ h v => ⟨map_op p₁ e h v, map_op p₂ e h v⟩

/-- **Odd automorphisms in terms of maps**: an odd automorphism of square one is, up to the
gradation, an odd map of modules of square `-1`. -/
theorem hasOddInvolution_iff_maps :
    P.HasOddInvolution ↔ ∃ u, IsModuleMap (-1) P P u ∧ ∀ x v, u x (u x v) = -v := by
  constructor
  · rintro ⟨q, hc, -, hq, hg, -, hs⟩
    refine ⟨fun x => (q x).toLinearMap ∘ₗ P.grading.toFun x,
      ⟨hc.comp P.grading.continuous_toFun, fun x v => by simp [hg], fun x a v => ?_⟩,
      fun x v => by simp [hg, hq, P.grading.toFun_toFun]⟩
    change q x (P.grading.toFun x (P.moduleStructure.smul x a v)) =
      P.moduleStructure.smul x a (q x (P.grading.toFun x v))
    induction a using DirectSum.Decomposition.inductionOn (A.fiber x).grading with
    | zero => simp
    | homogeneous a =>
      rw [P.moduleStructure.toFun_smul x _ _ a.2, map_smul, hs x _ _ a.2, smul_smul, ← mul_pow]
      simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  · rintro ⟨u, hu, hs⟩
    have hq : ∀ x v, u x (P.grading.toFun x (u x (P.grading.toFun x v))) = v := fun x v => by
      simp [hu.grading, hs, P.grading.toFun_toFun]
    refine ⟨fun x => .ofInvolutive (u x ∘ₗ P.grading.toFun x) (hq x),
      hu.continuous.comp P.grading.continuous_toFun, hu.continuous.comp P.grading.continuous_toFun,
      hq, fun x v => ?_, fun e x y h v => ?_, fun x i a ha v => ?_⟩
    · change u x (P.grading.toFun x (P.grading.toFun x v)) =
        -P.grading.toFun x (u x (P.grading.toFun x v))
      simp [hu.grading, P.grading.toFun_toFun]
    · have hc : τ.paritySign (τ.extension.ext.rightHom e) = 1 := by
        rw [Subsingleton.elim (τ.extension.ext.rightHom e) 1, map_one]
      rw [hc, Units.val_one, Int.cast_one, one_smul]
      exact (map_op (fun x => u x ∘ₗ P.grading.toFun x) e h v).symm
    · change u x (P.grading.toFun x (P.moduleStructure.smul x a v)) =
        (-1 : ℂ) ^ i.val • P.moduleStructure.smul x a (u x (P.grading.toFun x v))
      rw [P.moduleStructure.toFun_smul x i a ha, map_smul, hu.smul]

end OneElement

end Supplements.AlgebraClasses

import Canon.Lemmas.BandInsulator.KHom
import Canon.Lemmas.KTheory.AlgebraHom

/-!
# Tensor products of graded modules and graded vector bundles

For the group with one element, the tensor product of a graded module over a bundle of algebras and
a graded vector bundle is a graded module, and every graded module is such a product with `W` if the
algebras consist of all endomorphisms of `W`.
-/

noncomputable section

open Bundle Topology TensorProduct KTheory

namespace Supplements.AlgebraClasses

variable {τ : EquivariantTwist} [Subsingleton τ.sym]

/-- A graded vector bundle with a graded action of the algebras, for the group with one element, as
a twisted bundle. -/
theorem exists_graded_action : ∀ (A : AlgebraTwist τ) (ξ : ComplexVectorBundle τ.space)
    (ε : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x) (ρ : ∀ x, (A.fiber x).carrier →ₐ[ℂ] Module.End ℂ (ξ.E x)),
    ((∀ x v, ε x (ε x v) = v) ∧
      Continuous (fun p : TotalSpace ℂ ξ.E => (⟨p.proj, ε p.proj p.snd⟩ : TotalSpace ℂ ξ.E)) ∧
      (∀ x (i : ZMod 2), ∀ a ∈ (A.fiber x).grading i, ∀ v,
        ε x (ρ x a v) = (-1 : ℂ) ^ i.val • ρ x a (ε x v)) ∧
      ∀ (c : A.Chart) (a : (A.model c).carrier),
        Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ A.dom c} =>
          (⟨p.1.proj, ρ _ ((A.triv c _ p.2).symm a) p.1.snd⟩ : TotalSpace ℂ ξ.E)) →
    ∃ (P : GradedTwistedBundle τ A) (f : ∀ x, ξ.E x ≃ₗ[ℂ] P.toTwistedBundle.bundle.E x),
      IsHomeomorph (fun p : TotalSpace ℂ ξ.E =>
        (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
      (∀ x v, P.grading.toFun x (f x v) = f x (ε x v)) ∧
      ∀ x (a : (A.fiber x).carrier) v, P.moduleStructure.smul x a (f x v) = f x (ρ x a v) := by
  intro A
  rw [eq_ofBundle A]
  exact fun ξ ε ρ h => (AlgebraTwist.exists_iff_graded_action _ _ ξ ε ρ).2 h

variable {A : AlgebraTwist τ}

/-- `P` is the tensor product of the graded module `W` and the graded vector bundle `F`. The actions
of the group are not compared: this is meant for the group with one element, where the extended
group acts on each bundle by scalars. -/
structure IsTensor (W : GradedTwistedBundle τ A) (F : GradedTwistedBundle τ (.trivial τ))
    (P : GradedTwistedBundle τ A)
    (m : ∀ x, W.bundle.E x ⊗[ℂ] F.bundle.E x ≃ₗ[ℂ] P.bundle.E x) : Prop where
  /-- The product of vectors is continuous. -/
  continuous : Continuous fun p : TotalSpace ℂ (W.bundle.whitneySum F.bundle).E =>
    (⟨p.proj, m p.proj (p.snd.1 ⊗ₜ p.snd.2)⟩ : TotalSpace ℂ P.bundle.E)
  /-- The degrees add up. -/
  grading : ∀ x w v, P.grading.toFun x (m x (w ⊗ₜ v)) =
    m x (W.grading.toFun x w ⊗ₜ F.grading.toFun x v)
  /-- The algebras act on the first factor. -/
  smul : ∀ x a w v, P.moduleStructure.smul x a (m x (w ⊗ₜ v)) =
    m x (W.moduleStructure.smul x a w ⊗ₜ v)

variable (W : GradedTwistedBundle τ A)

/-- The tensor product of a graded module and a graded vector bundle exists. -/
theorem exists_isTensor (F : GradedTwistedBundle τ (.trivial τ)) : ∃ P m, IsTensor W F P m := by
  have h₁ : ∀ x (t : W.bundle.E x ⊗[ℂ] F.bundle.E x),
      TensorProduct.map (W.grading.toFun x) (F.grading.toFun x)
        (TensorProduct.map (W.grading.toFun x) (F.grading.toFun x) t) = t := fun x t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [W.grading.toFun_toFun, F.grading.toFun_toFun]
    | add s t hs ht => simp only [map_add, hs, ht]
  have h₃ : ∀ x (i : ZMod 2), ∀ a ∈ (A.fiber x).grading i, ∀ t : W.bundle.E x ⊗[ℂ] F.bundle.E x,
      TensorProduct.map (W.grading.toFun x) (F.grading.toFun x)
        ((W.moduleStructure.smul x a).rTensor (F.bundle.E x) t) = (-1 : ℂ) ^ i.val •
          (W.moduleStructure.smul x a).rTensor (F.bundle.E x)
            (TensorProduct.map (W.grading.toFun x) (F.grading.toFun x) t) := fun x i a ha t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w v =>
      simp [W.moduleStructure.toFun_smul x i a ha w, TensorProduct.smul_tmul']
    | add s t hs ht => simp only [map_add, hs, ht, smul_add]
  let ξ := (tensorFamily W.bundle F.bundle).toBundle
  let ε : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x := fun x =>
    TensorProduct.map (W.grading.toFun x) (F.grading.toFun x)
  let ρ : ∀ x, (A.fiber x).carrier →ₐ[ℂ] Module.End ℂ (ξ.E x) := fun x =>
    (Module.End.rTensorAlgHom ℂ (W.bundle.E x) (F.bundle.E x)).comp (W.moduleStructure.smul x)
  have hd : Continuous fun p : TotalSpace ℂ (W.bundle.whitneySum F.bundle).E =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ W.bundle.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ F.bundle.E)) :=
    continuous_induced_dom
  have hm := continuous_tensorFamily_tmul W.bundle F.bundle
  have h₂ : Continuous fun p : TotalSpace ℂ ξ.E =>
      (⟨p.proj, ε p.proj p.snd⟩ : TotalSpace ℂ ξ.E) := by
    refine continuous_iff_continuousAt.2 fun p₀ =>
      continuousAt_of_tmul (fun x => LinearEquiv.refl ℂ _) hm ε fun p _ => ?_
    exact ContinuousAt.comp (f := fun p : TotalSpace ℂ (W.bundle.whitneySum F.bundle).E =>
      (⟨p.proj, (W.grading.toFun _ p.snd.1, F.grading.toFun _ p.snd.2)⟩ :
        TotalSpace ℂ (W.bundle.whitneySum F.bundle).E)) hm.continuousAt
      (continuousAt_whitneySum (W.grading.continuous_toFun.comp hd.fst).continuousAt
        (F.grading.continuous_toFun.comp hd.snd).continuousAt)
  have h₄ : ∀ (c : A.Chart) (a : (A.model c).carrier),
      Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ A.dom c} =>
        (⟨p.1.proj, ρ _ ((A.triv c _ p.2).symm a) p.1.snd⟩ : TotalSpace ℂ ξ.E) := fun k a => by
    have := A.finite_model k
    let v := (Module.finBasis ℂ (A.model k).carrier).equivFun a
    have hv : ContinuousOn (fun p : TotalSpace ℂ ξ.E =>
        (⟨p.proj, ρ p.proj (algebraVec k p.proj v) p.snd⟩ : TotalSpace ℂ ξ.E))
        (TotalSpace.proj ⁻¹' A.dom k) := by
      refine continuousOn_of_forall_continuousAt fun p₀ hp₀ =>
        continuousAt_of_tmul (fun x => LinearEquiv.refl ℂ _) hm
          (fun x => ρ x (algebraVec k x v)) fun p hp => ?_
      exact ContinuousAt.comp (f := fun p : TotalSpace ℂ (W.bundle.whitneySum F.bundle).E =>
        (⟨p.proj, (W.moduleStructure.smul _ (algebraVec k p.proj v) p.snd.1, p.snd.2)⟩ :
          TotalSpace ℂ (W.bundle.whitneySum F.bundle).E)) hm.continuousAt
        (continuousAt_whitneySum (continuousAt_algebraVec W.moduleStructure (by rw [hp]; exact hp₀)
          hd.fst.continuousAt v) hd.snd.continuousAt)
    refine (continuousOn_iff_continuous_domRestrict.1 hv).congr fun p => ?_
    have hp : p.1.proj ∈ A.dom k := p.2
    have ha : algebraVec k p.1.proj v = (A.triv k _ p.2).symm a := by
      simp only [algebraVec, hp, dite_true]
      exact congrArg (A.triv k _ hp).symm 
        ((Module.finBasis ℂ (A.model k).carrier).equivFun.symm_apply_apply a)
    exact congrArg (fun b => (⟨p.1.proj, ρ _ b p.1.snd⟩ : TotalSpace ℂ ξ.E)) ha
  obtain ⟨P, f, hf, hε, hρ⟩ := exists_graded_action A ξ ε ρ ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨P, f, ⟨hf.continuous.comp hm, fun x w v => hε x (w ⊗ₜ v), fun x a w v => hρ x a (w ⊗ₜ v)⟩⟩

variable {W} (hW : ∀ x, Function.Bijective (W.moduleStructure.smul x))

/-- The gradation of the equivariant maps. -/
def homGrading (P : GradedTwistedBundle τ A) (x : τ.space) : HomFibre W P x →ₗ[ℂ] HomFibre W P x :=
  LinearMap.restrict (LinearMap.llcomp ℂ _ _ _ (P.grading.toFun x) ∘ₗ
    (LinearMap.llcomp ℂ _ _ _).flip (W.grading.toFun x)) fun f hf a w => by
      show P.grading.toFun x (f (W.grading.toFun x (W.moduleStructure.smul x a w))) =
        P.moduleStructure.smul x a (P.grading.toFun x (f (W.grading.toFun x w)))
      induction a using DirectSum.Decomposition.inductionOn (A.fiber x).grading with
      | zero => simp
      | homogeneous a =>
        rw [W.moduleStructure.toFun_smul x _ _ a.2, map_smul, map_smul, hf,
          P.moduleStructure.toFun_smul x _ _ a.2, smul_smul, ← mul_pow]
        simp
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

omit [Subsingleton τ.sym] in
/-- The gradation of a homomorphism on a vector. -/
theorem homGrading_apply (P : GradedTwistedBundle τ A) (x : τ.space) (f : HomFibre W P x)
    (w : W.bundle.E x) :
    (homGrading P x f).1 w = P.grading.toFun x (f.1 (W.grading.toFun x w)) :=
  rfl

/-- A graded vector bundle, for the group with one element, as a twisted bundle. -/
theorem exists_graded (ξ : ComplexVectorBundle τ.space) (ε : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x)
    (h₁ : ∀ x v, ε x (ε x v) = v)
    (h₂ : Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, ε p.proj p.snd⟩ : TotalSpace ℂ ξ.E)) :
    ∃ (F : GradedTwistedBundle τ (.trivial τ)) (f : ∀ x, ξ.E x ≃ₗ[ℂ] F.bundle.E x),
      IsHomeomorph (fun p : TotalSpace ℂ ξ.E =>
        (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ F.bundle.E)) ∧
      ∀ x v, F.grading.toFun x (f x v) = f x (ε x v) := by
  obtain ⟨F, f, hf, hε, -⟩ := exists_graded_action (.trivial τ) ξ ε
    (fun x => Algebra.ofId ℂ (Module.End ℂ (ξ.E x))) ⟨h₁, h₂, fun x i (a : ℂ) ha v => by
      change ε x (a • v) = _ • a • ε x v
      by_cases hi : i = 0
      · simp [hi]
      · have ha : a ∈ TenfoldWay.pureEvenGrading ℂ ℂ i := ha
        simp [show a = 0 by simpa [TenfoldWay.pureEvenGrading, hi] using ha],
      fun _ (a : ℂ) => by
        refine (continuous_total_lincomb ξ (ξ.continuous_proj.comp continuous_subtype_val)
          (continuous_const (y := a)) (continuous_const (y := 0)) continuous_subtype_val
          continuous_subtype_val).congr fun p => congrArg (TotalSpace.mk p.1.proj) ?_
        rw [zero_smul, add_zero]
        rfl⟩
  exact ⟨F, f, hf, hε⟩

include hW in
/-- **Every graded module over the endomorphisms of `W` is a tensor product with `W`.** -/
theorem exists_isTensor_module (P : GradedTwistedBundle τ A) : ∃ F m, IsTensor W F P m := by
  have h₁ : ∀ x (f : HomFibre W P x), homGrading P x (homGrading P x f) = f := fun x f =>
    Subtype.ext (LinearMap.ext fun w => by
      rw [homGrading_apply, homGrading_apply, W.grading.toFun_toFun, P.grading.toFun_toFun])
  let ξ := (homFamily (P := P) hW).toBundle
  have h₂ : Continuous fun p : TotalSpace ℂ ξ.E =>
      (⟨p.proj, homGrading P p.proj p.snd⟩ : TotalSpace ℂ ξ.E) :=
    continuous_iff_continuousAt.2 fun p₀ => continuousAt_hom hW ξ.continuous_proj.continuousAt
      fun w hw => ContinuousAt.comp (f := fun p : TotalSpace ℂ ξ.E =>
        (⟨p.proj, p.snd.1 (W.grading.toFun p.proj (w p))⟩ : TotalSpace ℂ P.bundle.E))
        P.grading.continuous_toFun.continuousAt (continuousAt_hom_apply hW continuousAt_id
          (ContinuousAt.comp (f := fun p : TotalSpace ℂ ξ.E =>
            (⟨p.proj, w p⟩ : TotalSpace ℂ W.bundle.E)) W.grading.continuous_toFun.continuousAt hw))
  obtain ⟨F, f, hf, hε⟩ := exists_graded ξ (homGrading P) h₁ h₂
  have hn := nontrivial_fibre hW
  choose w₀ hw₀ using fun x => exists_ne (0 : W.bundle.E x)
  choose l hl using fun x => Module.Projective.exists_dual_eq_one ℂ (hw₀ x)
  have := finite_fibre W.bundle
  let m : ∀ x, W.bundle.E x ⊗[ℂ] F.bundle.E x ≃ₗ[ℂ] P.bundle.E x := fun x =>
    (TensorProduct.congr (.refl ℂ _) (f x).symm).trans
      (evalEquiv (P.moduleStructure.smul x) (hW x) (hl x))
  have hm : ∀ x w v, m x (w ⊗ₜ v) = ((f x).symm v).1 w := fun x w v => rfl
  refine ⟨F, m, ?_, fun x w v => ?_, fun x a w v => ?_⟩
  · have hd : Continuous fun p : TotalSpace ℂ (W.bundle.whitneySum F.bundle).E =>
        ((⟨p.1, p.2.1⟩ : TotalSpace ℂ W.bundle.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ F.bundle.E)) :=
      continuous_induced_dom
    have hs : Continuous fun p : TotalSpace ℂ F.bundle.E =>
        (⟨p.proj, (f p.proj).symm p.snd⟩ : TotalSpace ℂ ξ.E) :=
      (hf.homeomorph _).symm.continuous.congr fun p => (Homeomorph.symm_apply_eq _).2
        (congrArg (TotalSpace.mk p.proj) ((f p.proj).apply_symm_apply p.snd).symm)
    exact continuous_iff_continuousAt.2 fun p₀ =>
      continuousAt_hom_apply hW (hs.comp hd.snd).continuousAt hd.fst.continuousAt
  · obtain ⟨u, rfl⟩ := (f x).surjective v
    rw [hε, hm, hm, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (congrArg (fun w => P.grading.toFun x (u.1 w)) (W.grading.toFun_toFun x w)).symm
  · rw [hm, hm]
    exact (((f x).symm v).2 a w).symm

end Supplements.AlgebraClasses

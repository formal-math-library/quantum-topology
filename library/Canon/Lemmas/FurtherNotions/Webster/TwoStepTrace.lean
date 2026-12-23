import Canon.Lemmas.FloerLinks.Webster.Moves.TiltingTensor
import Canon.Lemmas.FurtherNotions.Webster.TraceMap
import Canon.Lemmas.FurtherNotions.Webster.TwoStepDual

/-!
# The maps out of the resolution of a simple bimodule have one cohomology

For a projective module `N` over a two-step algebra the complex of maps from the resolution of the
simple bimodule at the idempotent `e` to `N` has only the cohomology in degree `2`, the tensor
product of `N` with the reflected simple bimodule.
-/

universe u

open CategoryTheory MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.Webster

open KhovanovStudies.WebsterCapValue (TwoStep)
open FloerLinks.Webster FoamCat.Webster

section Exact

variable {k A B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (hA : Function.Bijective (algebraMap k A)) (T : TwoStep k B) (he : T.e ∈ ℬ 0) (hf : T.f ∈ ℬ 0)
  {d : ℤ} (ha : T.a ∈ ℬ d) (hb : T.b ∈ ℬ d)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (hψψ : ∀ b, unop (ψ (unop (ψ b))) = b)
  (hψe : unop (ψ T.e) = T.e) (hψf : unop (ψ T.f) = T.f) (hψa : unop (ψ T.a) = T.b)
  (hψb : unop (ψ T.b) = T.a)
  {Y : Type u} [AddCommGroup Y] [Module Bᵐᵒᵖ Y] {n : ℕ} {m : Fin n → Y}
  {c : Fin n → (Y →ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ)} (hc : ∀ y, ∑ i, c i y • m i = y)

include hc hψψ hψe hψf hψa hψb in
/-- The complex of maps to a projective module is exact below degree `2`, and in degree `2` the maps
whose value at the generator is a multiple by `a` are boundaries. -/
theorem exists_comp_resMap_eq {q : ℤ} (hq : q ≤ 1)
    (F : (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) (q + 1)).carrier →ₗ[Bᵐᵒᵖ] Y)
    (hF : ∀ x, F ((resMap ψ hψ (pairComplex 𝒜 hA T he hf ha hb) (q + 1 + 1) (q + 1)).1 x) = 0)
    (h2 : q = 1 → ∃ z, op T.f • z = z ∧
      op T.a • z = F (pairGen 𝒜 hA T he hf ha hb ψ hψ (q + 1))) :
    ∃ G : (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier →ₗ[Bᵐᵒᵖ] Y,
      ∀ x, G ((resMap ψ hψ (pairComplex 𝒜 hA T he hf ha hb) (q + 1) q).1 x) = F x := by
  have hgen := smul_map_pairGen 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf (q + 1) F
  have hd := map_d_pairGen 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf (q + 1) F
  rw [hF] at hd
  obtain ⟨z, hz, hz'⟩ : ∃ z : Y, op (stepIdem T q) • z = z ∧
      op (unop (ψ (stepArrow T q))) • z = F (pairGen 𝒜 hA T he hf ha hb ψ hψ (q + 1)) := by
    obtain h | rfl | rfl | rfl : q < -1 ∨ q = -1 ∨ q = 0 ∨ q = 1 := by omega
    · have := subsingleton_pairBimodule 𝒜 hA T he hf ha hb ψ hψ (q := q + 1) (Or.inl (by omega))
      refine ⟨0, smul_zero _, (smul_zero _).trans ?_⟩
      have h0 : pairGen 𝒜 hA T he hf ha hb ψ hψ (q + 1) = 0 := this.elim _ _
      rw [h0, map_zero]
    · refine ⟨0, smul_zero _, (smul_zero _).trans (eq_zero_of_smul_b T hc hgen ?_).symm⟩
      refine Eq.trans ?_ hd.symm
      exact congrArg (fun b => op b • F _) hψa.symm
    · refine exists_smul_b_eq T hc hgen ?_ |>.imp fun z hz => ⟨hz.1, ?_⟩
      · refine Eq.trans ?_ hd.symm
        exact congrArg (fun b => op b • F _) hψb.symm
      · exact (congrArg (fun b => op b • z) hψa).trans hz.2
    · obtain ⟨z, hz, hz'⟩ := h2 rfl
      exact ⟨z, hz, (congrArg (fun b => op b • z) hψb).trans hz'⟩
  let G := mapOfElem 𝒜 hA T he hf ha hb ψ hψ hψψ q z
  refine ⟨G, fun x => ?_⟩
  have hG := (map_d_pairGen 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf q G).trans
    ((congrArg (op (unop (ψ (stepArrow T q))) • ·)
      (mapOfElem_pairGen 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf q hz)).trans hz')
  rw [map_eq_smul 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf (q + 1) F x, ← hG]
  exact map_eq_smul 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf (q + 1) (G.comp (toRightHom
    (resMap ψ hψ (pairComplex 𝒜 hA T he hf ha hb) (q + 1) q)).1) x

end Exact

section Finite

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜] (T : TwoStep k A) (he : T.e ∈ 𝒜 0) (hf : T.f ∈ 𝒜 0) {d : ℤ} (ha : T.a ∈ 𝒜 d)
  (hb : T.b ∈ 𝒜 d)

/-- The terms of the complex are cyclic. -/
instance finite_twoStepComplex_X (q : ℤ) :
    Module.Finite A ((twoStepComplex T he hf ha hb).X q) := by
  let x := stepElem T he hf ha hb q (stepIdem T q) (stepIdem_mul_self T q)
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton A _ x) fun y =>
    ⟨stepVal T he hf ha hb q y, stepVal_injective T he hf ha hb q ?_⟩
  rw [LinearMap.toSpanSingleton_apply, map_smul, stepVal_stepElem, smul_eq_mul, stepVal_mul]

end Finite

section Tensor

variable {k A B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n) (H : GradedBimodule ℬ 𝒜 ℤ)
  {h : H.carrier} (hspan : ∀ x : H.carrier, ∃ b : B, b • h = x) {e : B} (heh : e • h = h)

include hspan heh in
/-- The tensors with the generator of a cyclic bimodule are all tensors. -/
theorem exists_tmul_generator_eq (hee : e * e = e) (N : GradedModuleCatB ℬ)
    (z : (bimoduleFunctor ψ hψ φ hφ H).obj N) :
    ∃ y : ((FoamCat.Webster.toRight ψ hψ).obj N : Type u), op e • y = y ∧
      bimoduleTmul ψ hψ φ hφ H N y h = z := by
  have hb : ∀ (y : ((FoamCat.Webster.toRight ψ hψ).obj N : Type u)) (b : B),
      bimoduleTmul ψ hψ φ hφ H N (op b • y) h = bimoduleTmul ψ hψ φ hφ H N y (b • h) := fun y b =>
    tmulHom_smul y b h
  induction z using tmulHom_induction (A := B)
      (X := ((FoamCat.Webster.toRight ψ hψ).obj N : Type u)) (Y := H.carrier) with
  | zero => exact ⟨0, smul_zero _, DFunLike.congr_fun (map_zero (bimoduleTmul ψ hψ φ hφ H N)) h⟩
  | tmul y x =>
    obtain ⟨b, rfl⟩ := hspan x
    refine ⟨op (b * e) • y, ?_, ?_⟩
    · rw [← mul_smul, ← MulOpposite.op_mul, mul_assoc, hee]
    · rw [hb, mul_smul, heh]
      rfl
  | add z z' hz hz' =>
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', rfl⟩ := hz'
    exact ⟨y + y', by rw [smul_add, hy, hy'],
      DFunLike.congr_fun (map_add (bimoduleTmul ψ hψ φ hφ H N) y y') h⟩

end Tensor

open KLR KLR.CupCap QuantumGroup Limits ComplexShape
open KLR.TensorProductAlgebra (flipHom flip_flip)

attribute [local instance] RestrictScalars.moduleOrig Abelian.hasFiniteBiproducts

section Block

set_option backward.isDefEq.respectTransparency false

variable {I k : Type u} {C : CartanDatum I} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ}
  [Fact (IsParameterPolynomials C Q)] {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
  {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
  (hA : Function.Bijective (algebraMap k (TensorProductAlgebra Q ls ν)))
  (T : TwoStep k (TensorProductAlgebra Q ls' ν')) (he : T.e ∈ grading C Q D ls' ν' 0)
  (hf : T.f ∈ grading C Q D ls' ν' 0) {d : ℤ} (ha : T.a ∈ grading C Q D ls' ν' d)
  (hb : T.b ∈ grading C Q D ls' ν' d)
  (H : GradedBimodule (grading C Q D ls' ν') (grading C Q D ls ν) ℤ)
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' ν') H.carrier)]
  {h : H.carrier} (hh : h ∈ H.deg 0) (hah : T.a • h = 0)

/-- The terms of the resolution have finite dimension. -/
instance finite_pairBimodule (q : ℤ) : Module.Finite k (RestrictScalars k
    (TensorProductAlgebra Q ls ν) (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D)
      (pairComplex (grading C Q D ls ν) hA T he hf ha hb) q).carrier) := by
  have := finite_block C Q ls ν
  have := finite_block C Q ls' ν'
  have : Module.Finite (TensorProductAlgebra Q ls ν ⊗[k] TensorProductAlgebra Q ls' ν')
      ((pairComplex (grading C Q D ls ν) hA T he hf ha hb).X q) :=
    finite_twoStepComplex_X _ _ _ _ _ q
  exact FloerLinks.Webster.finite_bimoduleOfLeft (flipHom Q ls') (unop_flipHom_mem C Q D)
    ((pairComplex (grading C Q D ls ν) hA T he hf ha hb).X q)

/-- The maps out of the resolution. -/
abbrev pairHoms : Mod C Q D ls' ν' ⥤ CochainComplex (Mod C Q D ls ν) ℤ :=
  homComplexFunctor (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
    (unop_flipHom_mem C Q D) (pairComplex (grading C Q D ls ν) hA T he hf ha hb)

variable (hψe : unop (flipHom Q ls' T.e) = T.e) (hψf : unop (flipHom Q ls' T.f) = T.f)
  (hψb : unop (flipHom Q ls' T.b) = T.a)

/-- The value of the trace map: the value at the generator, tensored with that of the reflected
bimodule. -/
abbrev traceValue : bimoduleHomFunctor (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
    (unop_flipHom_mem C Q D) (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D)
      (pairComplex (grading C Q D ls ν) hA T he hf ha hb) 2) ⟶
    tensorWith H ⋙ gradingShift C Q D ls ν (-(d + d)) :=
  evalTmul (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls') (unop_flipHom_mem C Q D) hA.2
    (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D)
      (pairComplex (grading C Q D ls ν) hA T he hf ha hb) 2) H
    (pairGen_mem (grading C Q D ls ν) hA T he hf ha hb (flipHom Q ls') (unop_flipHom_mem C Q D) 2)
    hh

include hψe hψf hψb hah in
/-- It kills the boundaries. -/
theorem traceValue_d (N : Mod C Q D ls' ν') (F : ((pairHoms hA T he hf ha hb).obj N).X 1 |>.obj) :
    ((traceValue hA T he hf ha hb H hh).app N).hom.1
      ((((pairHoms hA T he hf ha hb).obj N).d 1 2).hom.1 F) = 0 := by
  let t := bimoduleTmul (flipHom Q ls') (unop_flipHom_mem C Q D) (flipHom Q ls)
    (unop_flipHom_mem C Q D) H N.obj
  let E := ((traceValue hA T he hf ha hb H hh).app N).hom.1
  refine (congrArg E (units_smul_apply (2 : ℤ).negOnePow _ F)).trans ((map_zsmul E _ _).trans ?_)
  refine (congrArg (((2 : ℤ).negOnePow : ℤ) • ·) ?_).trans (smul_zero _)
  have h1 := map_d_pairGen (grading C Q D ls ν) hA T he hf ha hb (flipHom Q ls')
    (unop_flipHom_mem C Q D) (flip_flip Q ls') hψe hψf 1 (asHomMap F)
  refine (congrArg (fun y => t y h)
    (h1.trans (congrArg (fun b => op b • asHomMap F _) hψb))).trans ?_
  refine (tmulHom_smul _ T.a h).trans ?_
  rw [hah]
  exact map_zero _

/-- The map from the maps out of the resolution to the tensor product with the reflected simple
bimodule, in degree `2`. -/
def traceMap : pairHoms hA T he hf ha hb ⟶
    placedAt (tensorWith H ⋙ gradingShift C Q D ls ν (-(d + d))) (-2) :=
  toPlacedAt (traceValue hA T he hf ha hb H hh) fun N i hi => by
    obtain rfl : i = 1 := by
      change i + 1 = 2 at hi
      omega
    exact ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply
      (traceValue_d hA T he hf ha hb H hh hah hψe hψf hψb N))

/-- Its value in degree `2`. -/
theorem traceMap_f (N : Mod C Q D ls' ν') :
    ((traceMap hA T he hf ha hb H hh hah hψe hψf hψb).app N).f (-(-2)) =
      (traceValue hA T he hf ha hb H hh).app N ≫ (HomologicalComplex.singleObjXSelf (up ℤ) (-(-2))
        ((tensorWith H ⋙ gradingShift C Q D ls ν (-(d + d))).obj N)).inv :=
  toPlacedAt_f _ _ N

variable (hψa : unop (flipHom Q ls' T.a) = T.b) (hspan : ∀ x : H.carrier, ∃ b :
  TensorProductAlgebra Q ls' ν', b • h = x) (heh : T.e • h = h) (h0 : h ≠ 0)

include hψa hspan heh h0 in
/-- **The complex of maps to a projective module has one cohomology**, in degree `2`, the tensor
product with the reflected bimodule. -/
theorem quasiIso_traceMap (N : Mod C Q D ls' ν') (hN : Projective N) :
    QuasiIso ((traceMap hA T he hf ha hb H hh hah hψe hψf hψb).app N) := by
  obtain ⟨_, _⟩ := finite_projective_toRight N hN
  obtain ⟨n, m, c, hc⟩ := exists_dualBasis (flipHom Q ls') (unop_flipHom_mem C Q D) N
  have := preservesHomology_forget C Q D ls ν
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)]
  let e := HomologicalComplex.singleObjXSelf (up ℤ) (-(-2))
    ((tensorWith H ⋙ gradingShift C Q D ls ν (-(d + d))).obj N)
  refine quasiIso_of_topDegree (-(-2)) _
    (fun i hi => ModuleCat.subsingleton_of_isZero (Functor.map_isZero
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)
      (HomologicalComplex.isZero_single_obj_X (up ℤ) (-(-2)) _ i hi)))
    (fun i hi => ?_) (fun y => ?_) fun i j l hj hij hjl F hF hF' => ?_
  · have := subsingleton_pairBimodule (grading C Q D ls ν) hA T he hf ha hb (flipHom Q ls')
      (unop_flipHom_mem C Q D) (q := i) (Or.inr (by omega))
    exact ModuleCat.subsingleton_of_isZero (Functor.map_isZero
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)
      (isZero_bimoduleHomFunctor_obj (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
        (unop_flipHom_mem C Q D) (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D)
        (pairComplex (grading C Q D ls ν) hA T he hf ha hb) i) N))
  · obtain ⟨y', hy', hyy'⟩ := exists_tmul_generator_eq (flipHom Q ls) (unop_flipHom_mem C Q D)
      (flipHom Q ls') (unop_flipHom_mem C Q D) H hspan heh T.e_e N.obj (e.hom.hom.1 y)
    let F : (((pairHoms hA T he hf ha hb).obj N).X (-(-2))).obj := mapOfElem (grading C Q D ls ν) hA
      T he hf ha hb (flipHom Q ls') (unop_flipHom_mem C Q D) (flip_flip Q ls') 2 y'
    refine ⟨F, (congrArg (fun f => f.hom.1 F)
      (traceMap_f hA T he hf ha hb H hh hah hψe hψf hψb N)).trans ?_⟩
    refine Eq.trans (congrArg e.inv.hom.1 ?_) (congrArg (fun f => f.hom.1 y) e.hom_inv_id)
    refine Eq.trans ?_ hyy'
    exact congrArg (fun z => bimoduleTmul (flipHom Q ls') (unop_flipHom_mem C Q D) (flipHom Q ls)
      (unop_flipHom_mem C Q D) H N.obj z h) (mapOfElem_pairGen (grading C Q D ls ν) hA T he hf ha
        hb (flipHom Q ls') (unop_flipHom_mem C Q D) (flip_flip Q ls') hψe hψf 2 hy')
  · subst hij hjl
    let F₁ : (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) (pairComplex (grading C Q D ls ν)
          hA T he hf ha hb) (i + 1)).carrier →ₗ[(TensorProductAlgebra Q ls' ν')ᵐᵒᵖ]
        ((FoamCat.Webster.toRight (flipHom Q ls') (unop_flipHom_mem C Q D)).obj N.obj : Type u) := F
    have hF₁ := (smul_eq_zero_iff_eq (i + 1 + 1).negOnePow).1
      ((units_smul_apply (i + 1 + 1).negOnePow _ F).symm.trans hF)
    obtain ⟨G, hG⟩ := exists_comp_resMap_eq (grading C Q D ls ν) hA T he hf ha hb (flipHom Q ls')
      (unop_flipHom_mem C Q D) (flip_flip Q ls') hψe hψf hψa hψb hc (q := i) (by omega) F₁
      (fun x => LinearMap.congr_fun hF₁ x) (by
        rintro rfl
        refine exists_smul_a_eq T hc h0 heh hah (smul_map_pairGen (grading C Q D ls ν) hA T he hf ha
          hb (flipHom Q ls') (unop_flipHom_mem C Q D) (flip_flip Q ls') hψe hψf 2 F₁) fun i => ?_
        let z := ((traceValue hA T he hf ha hb H hh).app N).hom.1 F₁
        have h2 : e.inv.hom.1 z = 0 := (congrArg (fun f => f.hom.1 F₁)
          (traceMap_f hA T he hf ha hb H hh hah hψe hψf hψb N)).symm.trans hF'
        have h1 : z = 0 := (congrArg (fun f => f.hom.1 z) e.inv_hom_id).symm.trans
          ((congrArg e.hom.hom.1 h2).trans (map_zero e.hom.hom.1))
        exact (congrArg (tensorCoord (flipHom Q ls') (unop_flipHom_mem C Q D) N H (c i)) h1).trans
          (map_zero _))
    refine ⟨((i + 1).negOnePow : ℤ) • G, (units_smul_apply (i + 1).negOnePow _ _).trans ?_⟩
    rw [map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    exact LinearMap.ext hG

end Block

end FurtherNotions.Webster

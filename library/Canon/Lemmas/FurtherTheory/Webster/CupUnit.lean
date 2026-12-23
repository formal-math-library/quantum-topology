import Canon.Lemmas.FurtherTheory.Webster.EmptyRowBimodule
import Canon.Lemmas.FurtherTheory.Webster.EmptyRowFunctor
import Canon.Lemmas.KTheory.GradedSum
import Canon.Lemmas.KhovanovStudies.WebsterBlocks.Support
import Canon.Lemmas.KhovanovStudies.WebsterCupValue
import Canon.Lemmas.ShortProofs.Webster.ClassExamples

/-!
# The value of a cup over the empty row

A cup over the empty row sends the ground field to the module `L_λ` of its ends, with the shift
`(2⟨λ, ρ⟩)[-2ρ^∨(λ)]`.

## Main results

* `FurtherTheory.WebsterCups.nonempty_iso_isCup_unitObj`: the isomorphism.
* `FurtherTheory.WebsterCups.finrank_cohomology_isCup_unitObj`: the cohomology of the value.
-/

universe u v

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

namespace FurtherTheory.WebsterCups

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open FloerLinks.Webster (pairObj)
open ShortProofs.WebsterClass (moduleObject)
open TensorProductAlgebra (regularZero)
open RightGradedModuleCat.GradedBimodule (rightAct_tmul)

section Generic

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)

/-- If the scalar multiples of `m` are all of the first module, every tensor is one with `m`. -/
theorem exists_tensorOf (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) (M : GradedModuleCatB 𝒜)
    {m : M} (hm : ∀ m' : M, ∃ r : k, algebraMap k A r • m = m') (m' : M) (p : P.carrier) :
    ∃ q, tensorOf φ hφ ψ hψ P M m q = tensorOf φ hφ ψ hψ P M m' p := by
  obtain ⟨r, rfl⟩ := hm m'
  exact ⟨algebraMap k A r • p, (tensorOf_scalar φ hφ ψ hψ P M r m p).1.symm⟩

/-- Tensoring with a basis vector of a line is bijective, over an algebra of scalars. -/
theorem bijective_tensorOf (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)
    [Module.Finite k (RestrictScalars k A P.carrier)]
    (hA : Function.Surjective (algebraMap k A)) (M : GradedModuleCatB 𝒜) {m : M}
    (hm : ∀ m' : M, ∃ r : k, algebraMap k A r • m = m')
    (hm0 : ∀ r : k, algebraMap k A r • m = 0 → r = 0) :
    Function.Bijective (tensorOf φ hφ ψ hψ P M m) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => by_contra fun h0 =>
    tensorOf_ne_zero φ hφ ψ hψ P hA M m hm0 p h0 hp, fun x => ?_⟩
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_restrictScalars P
  have h : x ∈ (tensorOf φ hφ ψ hψ P M m).range := by
    rw [← sum_tensorOf_tensorFormMap φ hφ ψ hψ P hA b M x]
    exact sum_mem fun a _ => exists_tensorOf φ hφ ψ hψ P M hm _ _
  exact h

/-- The action on the tensors of a left module read as a bimodule. -/
theorem smul_tensorOf (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    (M : GradedModuleCatB 𝒜) (m : M) (b : B) (p : N) :
    b • tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m p =
      tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m
        (((1 : A) ⊗ₜ[k] unop (ψ (unop (ψ b)))) • p) :=
  rightAct_tmul (A := A) (P := (bimoduleOfLeft ψ hψ N).carrier) (ψ b) (asRight φ hφ M m) p

/-- **Tensoring a line with a bimodule gives the bimodule back**, as a module over the second
algebra. -/
theorem nonempty_iso_bimoduleFunctor (hψψ : ∀ b, unop (ψ (unop (ψ b))) = b)
    (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    [Module.Finite k (RestrictScalars k A (bimoduleOfLeft ψ hψ N).carrier)]
    (hA : Function.Surjective (algebraMap k A)) (M : GradedModuleCatB 𝒜) {m : M}
    (hm : ∀ m' : M, ∃ r : k, algebraMap k A r • m = m')
    (hm0 : ∀ r : k, algebraMap k A r • m = 0 → r = 0) (hmd : m ∈ M.deg 0)
    (X : GradedModuleCatB ℬ) (g : X.carrier ≃+ N.carrier)
    (hg : ∀ (b : B) (x : X), g (b • x) = ((1 : A) ⊗ₜ[k] b) • g x)
    (hgd : ∀ n, ∀ x ∈ X.deg n, g x ∈ N.deg n) :
    Nonempty (X ≅ (bimoduleFunctor φ hφ ψ hψ (bimoduleOfLeft ψ hψ N)).obj M) := by
  let t := tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m
  let f : X.carrier →ₗ[B] (bimoduleFunctor φ hφ ψ hψ (bimoduleOfLeft ψ hψ N)).obj M :=
    { toFun := fun x => t (g x)
      map_add' := fun x y => (congrArg t (map_add g x y)).trans (map_add t _ _)
      map_smul' := fun b x => by
        refine (congrArg t (hg b x)).trans (Eq.symm ?_)
        refine (smul_tensorOf φ hφ ψ hψ N M m b (g x)).trans ?_
        rw [hψψ] }
  refine ⟨GradedModuleCatB.isoOfBijective (GradedModuleCatB.ofLinearMap f fun n x hx => ?_)
    ((bijective_tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) hA M hm hm0).comp g.bijective)⟩
  have h := tensorOf_mem_deg φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M hmd
    (show (g x : (bimoduleOfLeft ψ hψ N).carrier) ∈ (bimoduleOfLeft ψ hψ N).deg n from hgd n x hx)
  rwa [zero_add] at h

end Generic

section Complexes

variable {I : Type u} {C : CartanDatum I} {D : ℕ} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {n : ℕ}
  {ls : Fin n → I → ℕ} {ν' ν : Multiset I}

/-- The object of a module, in the block with its labels written in another way. -/
theorem exists_moduleObject_eq (e : ν' = ν) (M : Mod C Q D ls ν) [DecidableEq I] :
    ∃ (X : Mod C Q D ls ν') (g : X.obj.carrier ≃+ M.obj.carrier),
      (∀ (b : TensorProductAlgebra Q ls ν') (x : X.obj),
        g (b • x) = blockEquiv Q ls e b • g x) ∧
      (∀ m, ∀ x ∈ X.obj.deg m, g x ∈ M.obj.deg m) ∧
      moduleObject C Q D ls M ν' = (scaledQuasiIso C Q D ls ν').Q.obj
        ⟨_, ShortProofs.WebsterClass.scaledComplexes_module C Q D ls X⟩ := by
  subst e
  exact ⟨M, AddEquiv.refl _, fun _ _ => rfl, fun _ _ h => h, Function.update_self _ _ _⟩

/-- The object of a module is zero in the other blocks. -/
theorem isZero_moduleObject [DecidableEq I] (M : Mod C Q D ls ν) {μ : Multiset I} (h : μ ≠ ν) :
    IsZero (moduleObject C Q D ls M μ) := by
  rw [moduleObject, Function.update_of_ne h]
  refine isZero_of_subsingleton C Q D ls μ _ fun i => ?_
  show Subsingleton (if i = 0 then GradedModuleCatB.fdZero k _ else
    GradedModuleCatB.fdZero k _ : Mod C Q D ls μ).obj.carrier
  rw [ite_self]
  exact ⟨fun _ _ => PUnit.ext _ _⟩

/-- Complexes without differentials are isomorphic if their terms are. -/
theorem nonempty_iso_of_d_eq_zero {K L : Cplx C Q D ls ν} (hK : ∀ p q, K.obj.d p q = 0)
    (hL : ∀ p q, L.obj.d p q = 0) (h : ∀ p, Nonempty (K.obj.X p ≅ L.obj.X p)) :
    Nonempty (K ≅ L) :=
  ⟨ObjectProperty.isoMk _ (HomologicalComplex.Hom.isoOfComponents (fun p => (h p).some)
    fun p q _ => by rw [hK, hL, comp_zero, zero_comp])⟩

/-- Trivial modules are isomorphic. -/
theorem nonempty_iso_of_subsingleton {M N : Mod C Q D ls ν} (hM : Subsingleton M.obj.carrier)
    (hN : Subsingleton N.obj.carrier) : Nonempty (M ≅ N) :=
  ⟨0, 0, ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun _ => hM.elim _ _),
    ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun _ => hN.elim _ _)⟩

/-- The cohomology of a module in homological degree `0` with a shift. -/
theorem finrank_cohomology_shift_moduleObject [DecidableEq I] (M : Mod C Q D ls ν) (a t : ℤ)
    (s : StendhalTriple ls ν) (p d : ℤ) :
    Module.finrank k ((cohomology C Q D ls s p d).obj
        ((shiftAll C Q D ls a t).obj (moduleObject C Q D ls M) ν)) =
      if p + t = 0 then Module.finrank k ((piece C Q D ls s (d + a)).obj M) else 0 := by
  let K : Cplx C Q D ls ν := ⟨_, ShortProofs.WebsterClass.scaledComplexes_module C Q D ls M⟩
  have hM : moduleObject C Q D ls M ν = (scaledQuasiIso C Q D ls ν).Q.obj K :=
    Function.update_self _ _ _
  show Module.finrank k ((cohomology C Q D ls s p d).obj
    ((shift C Q D ls ν a t).obj (moduleObject C Q D ls M ν))) = _
  rw [hM]
  refine (finrank_cohomology_of_d_eq_zero (K := (shiftComplex C Q D ls ν a t).obj K)
    (fun q r => ?_) s p d).trans ?_
  · show (gradingShift C Q D ls ν (-a)).map
      (t.negOnePow • (0 : K.obj.X (q + t) ⟶ K.obj.X (r + t))) = 0
    rw [smul_zero, Functor.map_zero]
  · show Module.finrank k (pieceSubspace C Q D ls s (d - -a)
      (if p + t = 0 then M else GradedModuleCatB.fdZero k _)) = _
    rw [sub_neg_eq_add]
    by_cases h : p + t = 0
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      have : Subsingleton (pieceSubspace C Q D ls s (d + a)
        (GradedModuleCatB.fdZero k _ : Mod C Q D ls ν)) := ⟨fun x y => Subtype.ext (PUnit.ext _ _)⟩
      exact Module.finrank_zero_of_subsingleton

end Complexes

section Value

variable {I : Type u} [DecidableEq I] (C : CartanDatum I) (D : ℕ) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I)
  {lam mu : I → ℕ}

/-- The ground field tensored with the bimodule of a cup over the empty row is `L_λ`. -/
theorem nonempty_iso_tensorWith_unit
    {X : Mod C Q D ![lam, mu] ((0 : Multiset I) + capContent C w ![lam, mu] (0 : Fin 1))}
    (g : X.obj.carrier ≃+ (pairObj C D Q w lam mu).obj.carrier)
    (hg : ∀ (b : BelowBlock Q C w lam mu) (x : X.obj),
      g (b • x) = belowEquiv Q C w lam mu b • g x)
    (hgd : ∀ m, ∀ x ∈ X.obj.deg m, g x ∈ (pairObj C D Q w lam mu).obj.deg m) :
    haveI := finite_cupBimodule C D Q w ![lam, mu] (0 : Fin 1) 0
    Nonempty (X ≅ (tensorWith (cupBimodule C Q D w ![lam, mu] (0 : Fin 1) 0)).obj
      (regularZero (form C D) (symmetrizer C D) Q (![lam, mu] ∘ gapSkip (0 : Fin 1)))) := by
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q
      (![lam, mu] ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
      (bimoduleOfLeft (TensorProductAlgebra.flipHom Q ![lam, mu]) (unop_flipHom_mem C Q D)
        (coevaluationBimodule C Q D w ![lam, mu] (0 : Fin 1) 0)).carrier) :=
    finite_cupBimodule C D Q w ![lam, mu] (0 : Fin 1) 0
  obtain ⟨e⟩ := nonempty_iso_bimoduleFunctor
    (TensorProductAlgebra.flipHom Q (![lam, mu] ∘ gapSkip (0 : Fin 1))) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ![lam, mu]) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flip_flip Q ![lam, mu])
    (coevaluationBimodule C Q D w ![lam, mu] (0 : Fin 1) 0)
    (TensorProductAlgebra.algebraMap_zero_bijective Q _).2
    (regularZero (form C D) (symmetrizer C D) Q (![lam, mu] ∘ gapSkip (0 : Fin 1))).obj
    (m := (1 : TensorProductAlgebra Q (![lam, mu] ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)))
    (fun m' => by
      obtain ⟨r, hr⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q
        (![lam, mu] ∘ gapSkip (0 : Fin 1))).2 m'
      exact ⟨r, (mul_one _).trans hr⟩)
    (fun r hr => (TensorProductAlgebra.algebraMap_zero_bijective Q
        (![lam, mu] ∘ gapSkip (0 : Fin 1))).1
      ((mul_one _).symm.trans (hr.trans (map_zero _).symm)))
    (TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D)) X.obj
    (g.trans (pairEquiv Q C D w lam mu))
    (fun b x => (congrArg (pairEquiv Q C D w lam mu) ((hg b x).trans
      (congrArg (· • g x) (emptyRowEquiv_one_tmul Q C w lam mu b).symm))).trans
        (pairEquiv_smul Q C D w lam mu (1 ⊗ₜ b) (g x)))
    (fun m x hx => pairEquiv_mem_deg Q C D w lam mu (hgd m x hx))
  exact ⟨ObjectProperty.isoMk _ e⟩

/-- As complexes in homological degree `0`. -/
theorem nonempty_iso_termwise_rowUnit
    {X : Mod C Q D ![lam, mu] ((0 : Multiset I) + capContent C w ![lam, mu] (0 : Fin 1))}
    (g : X.obj.carrier ≃+ (pairObj C D Q w lam mu).obj.carrier)
    (hg : ∀ (b : BelowBlock Q C w lam mu) (x : X.obj),
      g (b • x) = belowEquiv Q C w lam mu b • g x)
    (hgd : ∀ m, ∀ x ∈ X.obj.deg m, g x ∈ (pairObj C D Q w lam mu).obj.deg m) :
    haveI := finite_cupBimodule C D Q w ![lam, mu] (0 : Fin 1) 0
    Nonempty ((⟨_, ShortProofs.WebsterClass.scaledComplexes_module C Q D ![lam, mu] X⟩ :
        Cplx C Q D ![lam, mu] _) ≅
      (termwise (tensorWith (cupBimodule C Q D w ![lam, mu] (0 : Fin 1) 0))
        (isDegreeBounded_tensorWith C Q D _)).obj
          (KhovanovStudies.WebsterCupValue.rowUnit C D Q ![lam, mu] (0 : Fin 1))) := by
  have := finite_cupBimodule C D Q w ![lam, mu] (0 : Fin 1) 0
  refine nonempty_iso_of_d_eq_zero (fun _ _ => rfl) (fun _ _ =>
    (tensorWith (cupBimodule C Q D w ![lam, mu] (0 : Fin 1) 0)).map_zero _ _) fun p => ?_
  show Nonempty ((if p = 0 then X else GradedModuleCatB.fdZero k _) ≅
    (tensorWith (cupBimodule C Q D w ![lam, mu] (0 : Fin 1) 0)).obj
      (if p = 0 then regularZero (form C D) (symmetrizer C D) Q (![lam, mu] ∘ gapSkip (0 : Fin 1))
        else GradedModuleCatB.fdZero k _))
  by_cases hp : p = 0
  · rw [if_pos hp, if_pos hp]
    exact nonempty_iso_tensorWith_unit C D Q w g hg hgd
  · rw [if_neg hp, if_neg hp]
    refine nonempty_iso_of_subsingleton ⟨fun _ _ => PUnit.ext _ _⟩ ?_
    let Z : Mod C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) 0 := GradedModuleCatB.fdZero k _
    have hZ : Subsingleton Z.obj := ⟨fun _ _ => PUnit.ext _ _⟩
    exact subsingleton_bimoduleFunctor (TensorProductAlgebra.flipHom Q _)
      (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
      (cupBimodule C Q D w ![lam, mu] (0 : Fin 1) 0) Z.obj

variable {Φ : Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ![lam, mu]}

/-- In the other blocks a cup over the empty row is zero. -/
theorem isZero_isCup (h : IsCup C D Q w ![lam, mu] (0 : Fin 1) Φ)
    (X : Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1))) {μ : Multiset I}
    (hμ : μ ≠ content C w lam) : IsZero (Φ.obj X μ) := by
  by_cases hle : capContent C w ![lam, mu] (0 : Fin 1) ≤ μ
  · obtain ⟨ν, rfl⟩ := exists_add_of_le hle
    have := TensorProductAlgebra.subsingleton_of_no_red Q (![lam, mu] ∘ gapSkip (0 : Fin 1))
      (ν := ν) fun h0 => hμ (h0 ▸ add_zero _)
    rw [add_comm]
    obtain ⟨K, hK, ⟨e⟩⟩ := h.1 ν
    exact (isZero_shift C Q D _ _ _ _ (isZero_of_isDerivedTensor hK
      (KhovanovStudies.WebsterBlocks.isZero_of_subsingleton_algebra C Q D _ (X ν)))).of_iso (e.app X)
  · exact h.2 μ hle _

/-- In the block of `L_λ` it sends the ground field to the shifted module. -/
theorem nonempty_iso_isCup_block (h : IsCup C D Q w ![lam, mu] (0 : Fin 1) Φ)
    {Y : ScaledDerivedCategory C Q D ![lam, mu]
      ((0 : Multiset I) + capContent C w ![lam, mu] (0 : Fin 1))}
    (hY : haveI := finite_cupBimodule C D Q w ![lam, mu] (0 : Fin 1) 0
      Nonempty (Y ≅ (scaledQuasiIso C Q D _ _).Q.obj
      ((termwise (tensorWith (cupBimodule C Q D w ![lam, mu] (0 : Fin 1) 0))
        (isDegreeBounded_tensorWith C Q D _)).obj
          (KhovanovStudies.WebsterCupValue.rowUnit C D Q ![lam, mu] (0 : Fin 1))))) :
    Nonempty (Φ.obj (unitObj C Q D _) (0 + capContent C w ![lam, mu] (0 : Fin 1)) ≅
      (shift C Q D ![lam, mu] _ (D * twoRho C w lam) (-(twoRhoCheck C w lam : ℤ))).obj Y) := by
  obtain ⟨f⟩ := hY
  obtain ⟨e⟩ := KhovanovStudies.WebsterCupValue.nonempty_iso_isCup C D w Q ![lam, mu] h
  exact ⟨e ≪≫ ((shift C Q D ![lam, mu] _ (D * twoRho C w lam)
    (-(twoRhoCheck C w lam : ℤ))).mapIso f).symm⟩

/-- **A cup over the empty row sends the ground field to the module `L_λ` of its ends**, with the
shift `(2⟨λ, ρ⟩)[-2ρ^∨(λ)]`. -/
theorem nonempty_iso_isCup_unitObj (h : IsCup C D Q w ![lam, mu] (0 : Fin 1) Φ) :
    Nonempty (Φ.obj (unitObj C Q D _) ≅
      (shiftAll C Q D ![lam, mu] (D * twoRho C w lam) (-(twoRhoCheck C w lam : ℤ))).obj
        (moduleObject C Q D ![lam, mu] (pairObj C D Q w lam mu))) := by
  have key : ∀ μ : Multiset I, Nonempty (Φ.obj (unitObj C Q D _) μ ≅
      (shift C Q D ![lam, mu] μ (D * twoRho C w lam) (-(twoRhoCheck C w lam : ℤ))).obj
        (moduleObject C Q D ![lam, mu] (pairObj C D Q w lam mu) μ)) := fun μ => by
    by_cases hμ : μ = content C w lam
    · obtain rfl : μ = 0 + capContent C w ![lam, mu] (0 : Fin 1) := hμ.trans (zero_add _).symm
      obtain ⟨X, g, hg, hgd, hX⟩ := exists_moduleObject_eq hμ (pairObj C D Q w lam mu)
      refine nonempty_iso_isCup_block C D Q w h ?_
      rw [hX]
      exact (nonempty_iso_termwise_rowUnit C D Q w g hg hgd).map
        (scaledQuasiIso C Q D _ _).Q.mapIso
    · exact ⟨(isZero_isCup C D Q w h _ hμ).iso
        (isZero_shift C Q D _ _ _ _ (isZero_moduleObject _ hμ))⟩
  exact ⟨Pi.isoMk fun μ => (key μ).some⟩

/-- The cohomology of the value is `L_λ` in homological degree `2ρ^∨(λ)`, with its internal degrees
lowered by `2⟨λ, ρ⟩`. -/
theorem finrank_cohomology_isCup_unitObj (h : IsCup C D Q w ![lam, mu] (0 : Fin 1) Φ)
    (s : StendhalTriple ![lam, mu] (content C w lam)) (p d : ℤ) :
    Module.finrank k ((cohomology C Q D ![lam, mu] s p d).obj
        (Φ.obj (unitObj C Q D _) (content C w lam))) =
      if p = twoRhoCheck C w lam then
        Module.finrank k ((piece C Q D ![lam, mu] s (d + D * twoRho C w lam)).obj
          (pairObj C D Q w lam mu))
      else 0 := by
  obtain ⟨e⟩ := nonempty_iso_isCup_unitObj C D Q w h
  have e' := (cohomology C Q D ![lam, mu] s p d).mapIso
    ((Pi.eval (fun ν => ScaledDerivedCategory C Q D ![lam, mu] ν) (content C w lam)).mapIso e)
  refine (e'.toLinearEquiv.finrank_eq).trans ?_
  refine (finrank_cohomology_shift_moduleObject (pairObj C D Q w lam mu) _ _ s p d).trans ?_
  exact if_congr (by omega) rfl rfl

end Value

end FurtherTheory.WebsterCups

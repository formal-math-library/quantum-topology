import Canon.Lemmas.FloerLinks.Webster.DerivedExists
import Canon.Lemmas.FloerLinks.Webster.Moves.BimoduleHom
import Canon.Lemmas.FoamCategories.Webster.EmptyCup
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# The derived tensor product with the module of a box

The algebra of the empty row of red strands is the ground field. So a bimodule with it on the right
is a left module, and the right adjoint of the tensor product with the bimodule takes a vector
space to the linear maps out of that module. For the module `L_λ` of a box this passes to the
derived categories: the derived tensor product is the evaluation.

## Main results

* `FurtherTheory.WebsterCups.nonempty_adjunction_of_isLeftDerived`: a left derived functor is left
  adjoint to the functor that a right adjoint induces.
* `FurtherTheory.WebsterCups.nonempty_adjunction_derivedHom`: the derived tensor product with
  `L_λ` is left adjoint to the linear maps out of `L_λ`.
-/

universe u v

open CategoryTheory MulOpposite

noncomputable section

namespace FurtherTheory.WebsterCups

section Scalars

open FloerLinks.Webster
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (P : GradedBimodule 𝒜 ℬ ℤ) (L : GradedModuleCatB 𝒜)
  (hB : Function.Surjective (algebraMap k B)) (u : P.carrier ≃+ L)
  (hu : ∀ (a : A) p, u (a • p) = a • u p)

omit [GradedAlgebra ℬ] in
include hu in
/-- The inverse of a linear bijection is linear. -/
theorem symm_smul (a : A) (x : L) : u.symm (a • x) = a • u.symm x := by
  rw [AddEquiv.symm_apply_eq, hu, AddEquiv.apply_symm_apply]

/-- Over an algebra of scalars the maps of right modules out of a bimodule are the linear maps out
of its left module. -/
def homEquivLinearMaps (N : GradedModuleCatB ℬ) :
    (P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj N : Type u)) ≃+
      GradedModuleCatB.linearMaps k A B L N where
  toFun f := ⟨((homToLinearMaps ψ hψ P N f).1).comp u.symm.toAddMonoidHom, fun r x => by
    show (homToLinearMaps ψ hψ P N f).1 (u.symm (algebraMap k A r • x)) = _
    rw [symm_smul P L u hu]
    exact (homToLinearMaps ψ hψ P N f).2 r _⟩
  invFun g :=
    { toFun := fun p => g.1 (u p)
      map_add' := fun p q => by rw [map_add]; exact map_add g.1 _ _
      map_smul' := fun b p => by
        obtain ⟨r, hr⟩ := hB (unop b)
        obtain rfl : b = op (algebraMap k B r) := by rw [hr, op_unop]
        refine (congrArg (fun y => g.1 (u y)) (P.central r p).symm).trans ?_
        refine (congrArg g.1 (hu _ p)).trans ((g.2 r (u p)).trans ?_)
        show algebraMap k B r • g.1 (u p) = AlgHom.opComm ψ (op (algebraMap k B r)) • g.1 (u p)
        rw [← MulOpposite.algebraMap_apply, AlgHom.commutes] }
  left_inv f := LinearMap.ext fun p => congrArg f (u.symm_apply_apply p)
  right_inv g := Subtype.ext (AddMonoidHom.ext fun x => congrArg g.1 (u.apply_symm_apply x))
  map_add' _ _ := rfl

variable [Module.Finite k (RestrictScalars k A P.carrier)]
  [Module.Finite k (RestrictScalars k A L)] (hdeg : ∀ n p, p ∈ P.deg n ↔ u p ∈ L.deg n)

/-- Over an algebra of scalars the functor of maps out of a bimodule is that of the linear maps out
of its left module. -/
def bimoduleHomIso : bimoduleHomFunctor φ hφ ψ hψ P ≅ GradedModuleCatB.linearMapsFunctor φ hφ L :=
  NatIso.ofComponents (fun N =>
    { hom := ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
        { toFun := homEquivLinearMaps ψ hψ P L hB u hu N.obj
          map_add' := map_add _
          map_smul' := fun _ f => Subtype.ext (AddMonoidHom.ext fun x =>
            congrArg (asHomMap f) (symm_smul P L u hu _ x).symm) }
        fun _ _ hf j x hx => hf j _ ((hdeg j _).2 ((u.apply_symm_apply x).symm ▸ hx)))
      inv := ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
        { toFun := (homEquivLinearMaps ψ hψ P L hB u hu N.obj).symm
          map_add' := map_add _
          map_smul' := fun _ f => LinearMap.ext fun p =>
            congrArg (show GradedModuleCatB.linearMaps k A B L N.obj from f).1 (hu _ p).symm }
        fun _ _ hf j p hp => hf j _ ((hdeg j p).1 hp))
      hom_inv_id := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun f =>
        (homEquivLinearMaps ψ hψ P L hB u hu N.obj).symm_apply_apply f)
      inv_hom_id := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun f =>
        (homEquivLinearMaps ψ hψ P L hB u hu N.obj).apply_symm_apply f) })
    fun _ => rfl

/-- Tensoring with a finite-dimensional graded bimodule is left adjoint to the maps out of it. -/
def bimoduleAdjunction (hφinv : ∀ a, unop (φ (unop (φ a))) = a)
    (hψinv : ∀ b, unop (ψ (unop (ψ b))) = b) :
    FoamCat.Webster.finiteBimoduleFunctor φ hφ ψ hψ P ⊣ bimoduleHomFunctor φ hφ ψ hψ P :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N => (bimoduleHomEquiv φ hφ ψ hψ P hφinv hψinv M N).toEquiv
      homEquiv_naturality_left_symm := fun {M M' N} f g => by
        refine (bimoduleHomEquiv φ hφ ψ hψ P hφinv hψinv M N).injective ?_
        refine (AddEquiv.apply_symm_apply _ _).trans
          (hom_bimoduleHom_ext φ hφ ψ hψ P fun m p => ?_)
        refine Eq.trans ?_ (bimoduleHomEquiv_apply φ hφ ψ hψ P hφinv hψinv _ m p).symm
        refine Eq.trans ?_ (bimoduleHomEquiv_apply φ hφ ψ hψ P hφinv hψinv _ (f.hom.1 m) p)
        exact congrArg (fun h : M' ⟶ _ => asHomMap (h.hom.1 (f.hom.1 m)) p)
          ((bimoduleHomEquiv φ hφ ψ hψ P hφinv hψinv M' N).apply_symm_apply g).symm
      homEquiv_naturality_right := fun {M N N'} f g => hom_bimoduleHom_ext φ hφ ψ hψ P fun m p =>
        (bimoduleHomEquiv_apply φ hφ ψ hψ P hφinv hψinv _ m p).trans
          (congrArg g.hom.1 (bimoduleHomEquiv_apply φ hφ ψ hψ P hφinv hψinv f m p).symm) }

end Scalars

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (HasUpperResolutions)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

/-- The counit of a left derived functor is invertible at the K-projective complexes. -/
theorem isIso_counit_app_of_isKProjective (h : HasUpperResolutions C Q D ls ν)
    {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (α : (scaledQuasiIso C Q D ls ν).Q ⋙ K ⟶ termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q)
    [K.IsLeftDerivedFunctor α (scaledQuasiIso C Q D ls ν)]
    (R : Cplx C Q D ls ν) (hR : R.obj.IsKProjective) : IsIso (α.app R) := by
  obtain ⟨K₀, α₀, hα₀, hiso⟩ := FloerLinks.exists_leftDerivedFunctor_of_resolutions
    (L := (scaledQuasiIso C Q D ls ν).Q) (G := termwise F hF ⋙ (scaledQuasiIso C Q D ls' ν').Q)
    (fun f => FloerLinks.Webster.scaledQuasiIso_iff C Q D ls ν f)
    (FloerLinks.Webster.Q_map_eq_of_homotopy C Q D ls ν)
    (FloerLinks.Webster.exists_kProjective_resolution C Q D ls ν h)
    (FloerLinks.Webster.termwise_Q_map_eq_of_homotopy C Q D F hF)
  have := hiso R hR
  have hγ : IsIso (K.leftDerivedLift α (scaledQuasiIso C Q D ls ν) K₀ α₀) :=
    (K.isLeftDerivedFunctor_iff_isIso_leftDerivedLift α (scaledQuasiIso C Q D ls ν) K₀ α₀).1 hα₀
  exact IsIso.of_isIso_fac_left (K.leftDerived_fac_app α (scaledQuasiIso C Q D ls ν) K₀ α₀ R)

/-- A left derived functor is left adjoint to the functor that a right adjoint induces. -/
theorem nonempty_adjunction_of_isLeftDerived (hres : HasUpperResolutions C Q D ls ν)
    {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
    {R : Cplx C Q D ls' ν' ⥤ Cplx C Q D ls ν} (adj : termwise F hF ⊣ R)
    {R' : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls ν}
    (e : (scaledQuasiIso C Q D ls' ν').Q ⋙ R' ≅ R ⋙ (scaledQuasiIso C Q D ls ν).Q)
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsLeftDerived F hF K) : Nonempty (K ⊣ R') := by
  obtain ⟨α, hα⟩ := hK
  have : R'.IsRightDerivedFunctor e.inv (scaledQuasiIso C Q D ls' ν') :=
    Functor.isRightDerivedFunctor_of_inverts _ R' e
  have : (R' ⋙ K).IsRightDerivedFunctor
      (Functor.whiskerRight e.inv K ≫ (Functor.associator _ _ _).hom)
      (scaledQuasiIso C Q D ls' ν') :=
    Functor.isRightDerivedFunctor_of_inverts _ (R' ⋙ K)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e K)
  have : (K ⋙ R').IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α R')
      (scaledQuasiIso C Q D ls ν) :=
    FloerLinks.isLeftDerivedFunctor_of_isIso_at_kProjective
      (fun f => FloerLinks.Webster.scaledQuasiIso_iff C Q D ls ν f)
      (FloerLinks.Webster.Q_map_eq_of_homotopy C Q D ls ν)
      (FloerLinks.Webster.exists_kProjective_resolution C Q D ls ν hres) _ fun X hX => by
        have := isIso_counit_app_of_isKProjective hres α X hX
        show IsIso (𝟙 _ ≫ R'.map (α.app X))
        infer_instance
  exact ⟨adj.derived (scaledQuasiIso C Q D ls ν) (scaledQuasiIso C Q D ls' ν') α e.inv⟩

section Pair

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {lam mu : I → ℕ}

variable (C Q D) in
/-- The shift by `-0` does nothing. -/
def shiftZeroIso {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) :
    gradingShift C Q D ls ν (-0) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M =>
    { hom := ObjectProperty.homMk ⟨LinearMap.id, fun n x hx => by
        have h : x ∈ M.obj.deg (n - -0) := hx
        rwa [neg_zero, sub_zero] at h⟩
      inv := (toGradingShiftZero C Q D).app M
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- A left derived functor of the tensor product with a bimodule whose left module is `L_λ` is
left adjoint to the linear maps out of `L_λ`. -/
theorem nonempty_adjunction_derivedHom
    (hres : HasUpperResolutions C Q D ![lam, mu] (content C w lam))
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ![lam, mu] (content C w lam))
      (grading C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0) ℤ}
    {K : ScaledDerivedCategory C Q D ![lam, mu] (content C w lam) ⥤
      ScaledDerivedCategory C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0} (hK : IsDerivedTensor P K)
    (u : P.carrier ≃+ pairModule C Q D w lam mu)
    (hu : ∀ (a : Block C Q w lam mu) p, u (a • p) = a • u p)
    (hdeg : ∀ n p, p ∈ P.deg n ↔ u p ∈ (pairModule C Q D w lam mu).deg n) :
    Nonempty (K ⊣ derivedHom C Q D w lam mu 0 0) := by
  obtain ⟨hP, hK⟩ := hK
  have hB : Function.Surjective (algebraMap k (TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ)
    (0 : Multiset I))) := surjective_algebraMap_empty Q _ _
  let e : homFunctor C Q D w lam mu 0 ≅ FloerLinks.Webster.bimoduleHomFunctor
      (TensorProductAlgebra.flipHom Q ![lam, mu]) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q Fin.elim0) (unop_flipHom_mem C Q D) P :=
    Functor.isoWhiskerLeft _ (shiftZeroIso C Q D _ _) ≪≫ Functor.rightUnitor _ ≪≫
      (bimoduleHomIso _ _ _ _ P (pairModule C Q D w lam mu) hB u hu hdeg).symm
  let adj₀ : tensorWith P ⊣ homFunctor C Q D w lam mu 0 :=
    (bimoduleAdjunction _ _ _ _ P (TensorProductAlgebra.flip_flip Q _)
      (TensorProductAlgebra.flip_flip Q _)).ofNatIsoRight e.symm
  let adj : termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ⊣
      homComplex C Q D w lam mu 0 0 :=
    adj₀.mapComplexes.restrictFullyFaithful (ObjectProperty.fullyFaithfulι _)
      (ObjectProperty.fullyFaithfulι _) (Iso.refl _)
      (Functor.isoWhiskerLeft _ ((Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight (shiftFunctorZero (CochainComplex (EmptyMod C Q D) ℤ) ℤ).symm _))
  exact nonempty_adjunction_of_isLeftDerived hres adj
    (eqToIso (Localization.Construction.fac _ _)) hK

end Pair

end FurtherTheory.WebsterCups

/-
Composites of derived tensor products with bimodules without higher Tor.
-/
import Canon.Lemmas.FloerLinks.Homology.AdaptedQuasiIso
import Canon.Lemmas.FloerLinks.Webster.BimoduleTensor
import Canon.Lemmas.FloerLinks.Webster.DerivedExists
import Canon.Lemmas.FloerLinks.Webster.FiniteResolution
import Canon.Lemmas.FloerLinks.Webster.TorAcyclicBimodule

/-!
# Composites of derived tensor products

Two left derived functors compose to a left derived functor of the composite when the first
functor takes complexes of projectives to complexes on which the second keeps resolutions. For
bimodules `G` and `H` of blocks this holds when no higher `Tor` of `G` and `H` is left, so the
derived tensor products with `G` and then with `H` are the derived tensor product with `G ⊗ H`.

## Main results

* `FloerLinks.Webster.nonempty_derived_comp_iso`: composites of left derived functors.
* `FloerLinks.Webster.quasiIso_tensorWith_map`: tensoring keeps quasi-isomorphisms between
  complexes bounded above without higher `Tor`.
* `FloerLinks.Webster.nonempty_derivedTensor_comp_iso`: composites of derived tensor products.
-/

universe u v w

open CategoryTheory Limits MulOpposite

noncomputable section

namespace FloerLinks.Webster

section Tor

open BalancedTensorProduct

variable {A : Type w} [Ring A] {M M' M'' N : Type w} [AddCommGroup M] [Module Aᵐᵒᵖ M]
  [AddCommGroup M'] [Module Aᵐᵒᵖ M'] [AddCommGroup M''] [Module Aᵐᵒᵖ M''] [AddCommGroup N]
  [Module A N] {f : M' →ₗ[Aᵐᵒᵖ] M} {g : M →ₗ[Aᵐᵒᵖ] M''}

/-- An extension of two modules keeps the vanishing. -/
theorem TorVanishes.of_shortExact_middle (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) {n : ℕ} (h' : TorVanishes A M' n N)
    (h'' : TorVanishes A M'' n N) : TorVanishes A M n N := by
  induction n generalizing N with
  | zero =>
    rw [torVanishes_zero, torOneVanishes_iff_syzygy] at h' h'' ⊢
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (exact_map_left hfg hg x).1 ((injective_iff_map_eq_zero _).1 h'' _ (by
      have := congrArg (map g (LinearMap.id : (N →₀ A) →ₗ[A] (N →₀ A))) hx
      simpa only [map_map, map_zero, LinearMap.id_comp, LinearMap.comp_id] using this))
    rw [map_map, LinearMap.id_comp, LinearMap.comp_id] at hx
    have hy : map (LinearMap.id : M' →ₗ[Aᵐᵒᵖ] M') (leftInc A N) y = 0 := by
      refine injective_map_of_projective_right hf ?_
      simpa only [map_map, map_zero, LinearMap.id_comp, LinearMap.comp_id] using hx
    rw [(injective_iff_map_eq_zero _).1 h' y hy, map_zero]
  | succ n ih => exact ih h' h''

end Tor

section Flip

variable {k : Type v} [CommRing k] {A : Type w} [Ring A] [Algebra k A] {M : Type w}
  [AddCommGroup M] [Module A M]

/-- A projective left module is a projective right module through an antiinvolution. -/
theorem projective_compHom_opComm (φ : A →ₐ[k] Aᵐᵒᵖ) (hinv : ∀ a, unop (φ (unop (φ a))) = a)
    [Module.Projective A M] :
    @Module.Projective Aᵐᵒᵖ _ M _ (Module.compHom M (AlgHom.opComm φ).toRingHom) := by
  let _ : Module Aᵐᵒᵖ M := Module.compHom M (AlgHom.opComm φ).toRingHom
  have h1 : RingHomInvPair φ.toRingHom (AlgHom.opComm φ).toRingHom :=
    ⟨RingHom.ext fun a => hinv a,
      RingHom.ext fun b => (congrArg op (hinv (unop b))).trans (op_unop b)⟩
  have := h1.symm
  let e : M ≃ₛₗ[φ.toRingHom] M :=
    { AddEquiv.refl M with
      map_smul' := fun a x => congrArg (· • x) (hinv a).symm }
  exact Module.Projective.of_equiv e

end Flip

section Right

open FoamCat.Webster

variable {k : Type v} [Field k] {A B : Type w} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)

/-- A graded left module read as a right module. -/
abbrev rightModuleOf (M : GradedModuleCatB 𝒜) : RightGradedModuleCat 𝒜 ℤ :=
  (toRight φ hφ).obj M

/-- A map of graded left modules as a linear map of the right modules. -/
def rightLinearOf {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) :
    (rightModuleOf φ hφ M).carrier →ₗ[Aᵐᵒᵖ] (rightModuleOf φ hφ N).carrier :=
  ((toRight φ hφ).map f).1

/-- Tensoring a map of modules is the map of balanced tensor products. -/
theorem bimoduleFunctor_map_apply (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) {M N : GradedModuleCatB 𝒜} (f : M ⟶ N)
    (x : BalancedTensorProduct A (rightModuleOf φ hφ M).carrier P.carrier) :
    ((bimoduleFunctor φ hφ ψ hψ P).map f).1 x =
      BalancedTensorProduct.map (rightLinearOf φ hφ f) LinearMap.id x := by
  show RightGradedModuleCat.GradedBimodule.tensorMap P ((toRight φ hφ).map f) x = _
  exact DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
    (φ := RightGradedModuleCat.GradedBimodule.tensorMap P ((toRight φ hφ).map f))
    (ψ := BalancedTensorProduct.map (rightLinearOf φ hφ f) LinearMap.id) fun _ _ => rfl) x

/-- The vanishing passes to a right module read as a left one and back. -/
theorem isTorAcyclic_rightModuleOf_toLeft (hinv : ∀ a, unop (φ (unop (φ a))) = a)
    (X : RightGradedModuleCat 𝒜 ℤ) {N : Type w} [AddCommGroup N] [Module A N]
    (h : IsTorAcyclic A X.carrier N) :
    IsTorAcyclic A (rightModuleOf φ hφ ((toLeft φ hφ).obj X)).carrier N := fun n =>
  let e := (toLeftToRightIso φ hφ hinv).app X
  (h n).of_retract_left (M := (rightModuleOf φ hφ ((toLeft φ hφ).obj X)).carrier) e.hom.1 e.inv.1
    (LinearMap.ext fun _ => rfl)

end Right

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' l'' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ls'' : Fin l'' → I → ℕ}
  {ν ν' ν'' : Multiset I}

section Compose

variable {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
  {G : Mod C Q D ls' ν' ⥤ Mod C Q D ls'' ν''} [G.Additive] {hG : IsDegreeBounded C Q D G}
  {H : Mod C Q D ls ν ⥤ Mod C Q D ls'' ν''} [H.Additive] {hH : IsDegreeBounded C Q D H}

/-- Termwise application of a composite. -/
def termwiseCompIso (e : F ⋙ G ≅ H) : termwise F hF ⋙ termwise G hG ≅ termwise H hH :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk _ (HomologicalComplex.Hom.isoOfComponents
      (fun i => e.app (K.obj.X i)) fun i j _ => (e.hom.naturality (K.obj.d i j)).symm))
    fun f => ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
      e.hom.naturality (f.hom.f i))

/-- **Composites of left derived functors.** If `G` keeps the resolutions of the values of `F`
at complexes of projectives quasi-isomorphisms, the left derived functors compose to that of the
composite. -/
theorem nonempty_derived_comp_iso (hres : HasUpperResolutions C Q D ls ν)
    (hres' : HasUpperResolutions C Q D ls' ν') (e : F ⋙ G ≅ H)
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hΦ : IsLeftDerived F hF Φ)
    {Ψ : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (hΨ : IsLeftDerived G hG Ψ)
    {Θ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (hΘ : IsLeftDerived H hH Θ)
    (hadapt : ∀ (R : Cplx C Q D ls ν) (P : Cplx C Q D ls' ν') (ε : P ⟶ (termwise F hF).obj R),
      IsProjectiveCplx R → IsProjectiveCplx P → QuasiIso ε.hom →
        QuasiIso ((termwise G hG).map ε).hom) :
    Nonempty (Φ ⋙ Ψ ≅ Θ) := by
  obtain ⟨α, hα⟩ := hΦ
  obtain ⟨α', hα'⟩ := hΨ
  obtain ⟨β, hβ⟩ := hΘ
  let W := scaledQuasiIso C Q D ls ν
  let W' := scaledQuasiIso C Q D ls' ν'
  let W'' := scaledQuasiIso C Q D ls'' ν''
  let t : W.Q ⋙ Φ ⋙ Ψ ⟶ termwise H hH ⋙ W''.Q :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight α Ψ ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (termwise F hF) α' ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (termwiseCompIso e).hom W''.Q
  have ht : ∀ R, IsProjectiveCplx R → IsIso (t.app R) := by
    intro R hR
    have h1 : IsIso (α.app R) := isIso_counit_app hres α R hR
    obtain ⟨P, ε, hP, hε⟩ :=
      exists_resolution_cplx C Q D ls' ν' hres' ((termwise F hF).obj R)
    have h2 : IsIso (α'.app P) := isIso_counit_app hres' α' P hP
    have h3 : IsIso (W'.Q.map ε) :=
      Localization.inverts _ W' _ ((scaledQuasiIso_iff C Q D ls' ν' ε).2 hε)
    have h4 : IsIso ((termwise G hG ⋙ W''.Q).map ε) :=
      Localization.inverts W''.Q W'' _
        ((scaledQuasiIso_iff C Q D ls'' ν'' _).2 (hadapt R P ε hR hP hε))
    have h5 : IsIso (α'.app ((termwise F hF).obj R)) := by
      have hn := α'.naturality ε
      have : IsIso ((W'.Q ⋙ Ψ).map ε) := inferInstanceAs (IsIso (Ψ.map (W'.Q.map ε)))
      exact IsIso.of_isIso_fac_left hn
    dsimp [t]
    infer_instance
  let γ := Θ.leftDerivedLift β W (Φ ⋙ Ψ) t
  have hγ : ∀ X, IsIso (γ.app X) := by
    intro X
    obtain ⟨R, ε, hR, hε⟩ := exists_resolution_cplx C Q D ls ν hres X.as.obj
    have h1 : IsIso (β.app R) := isIso_counit_app hres β R hR
    have h2 : IsIso (t.app R) := ht R hR
    have h3 : IsIso (γ.app (W.Q.obj R)) := by
      have hfac := Θ.leftDerived_fac_app β W (Φ ⋙ Ψ) t R
      exact IsIso.of_isIso_fac_right hfac
    have : IsIso (W.Q.map ε) :=
      Localization.inverts _ W _ ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
    exact (NatTrans.isIso_app_iff_of_iso γ (asIso (W.Q.map ε))).1 h3
  have := NatIso.isIso_of_isIso_app γ
  exact ⟨asIso γ⟩

end Compose

variable (H : RightGradedModuleCat.GradedBimodule (grading C Q D ls' ν') (grading C Q D ls'' ν'') ℤ)

/-- A module of a block, read as a right module through the reflection of diagrams. -/
abbrev asRightModule (M : Mod C Q D ls' ν') : RightGradedModuleCat (grading C Q D ls' ν') ℤ :=
  rightModuleOf (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) M.obj

/-- A map of modules of a block, as a linear map of the right modules. -/
def asRightLinear {M N : Mod C Q D ls' ν'} (f : M ⟶ N) :
    (asRightModule M).carrier →ₗ[(TensorProductAlgebra Q ls' ν')ᵐᵒᵖ] (asRightModule N).carrier :=
  rightLinearOf (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) f.hom

/-- The modules of a block without higher `Tor` against a bimodule. -/
def torAcyclicModules : ObjectProperty (Mod C Q D ls' ν') := fun M =>
  IsTorAcyclic (TensorProductAlgebra Q ls' ν') (asRightModule M).carrier H.carrier

/-- The maps of a short exact sequence of modules of a block. -/
theorem functions_of_shortExact {T : ShortComplex (Mod C Q D ls' ν')} (hT : T.ShortExact) :
    Function.Injective (asRightLinear T.f) ∧
      Function.Exact (asRightLinear T.f) (asRightLinear T.g) ∧
        Function.Surjective (asRightLinear T.g) := by
  have := preservesHomology_forget C Q D ls' ν'
  let U := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls' ν'
  have := U.preservesFiniteLimits_of_preservesHomology
  have := U.preservesFiniteColimits_of_preservesHomology
  have h := hT.map_of_exact (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls' ν')
  exact ⟨h.moduleCat_injective_f,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact,
    h.moduleCat_surjective_g⟩

/-- Projective modules have no higher `Tor`. -/
theorem torAcyclicModules_of_projective (M : Mod C Q D ls' ν') [Projective M] :
    torAcyclicModules H M := by
  have := (projective_mod_iff C Q D ls' ν' M).1 inferInstance
  have : Module.Projective (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ (asRightModule M).carrier :=
    projective_compHom_opComm (M := M.obj) (TensorProductAlgebra.flipHom Q ls')
      (TensorProductAlgebra.flip_flip Q ls')
  exact isTorAcyclic_of_projective_left

/-- Zero modules have no higher `Tor`. -/
theorem torAcyclicModules_of_isZero (M : Mod C Q D ls' ν') (h : IsZero M) :
    torAcyclicModules H M := by
  have := h.projective
  exact torAcyclicModules_of_projective H M

/-- The vanishing passes to isomorphic modules. -/
theorem torAcyclicModules_of_iso {M N : Mod C Q D ls' ν'} (e : M ≅ N)
    (h : torAcyclicModules H M) : torAcyclicModules H N := fun n =>
  (h n).of_retract_left (asRightLinear e.inv) (asRightLinear e.hom)
    (LinearMap.ext fun x => congrArg (fun f : N ⟶ N => f.hom.1 x) e.inv_hom_id)

/-- The vanishing passes to sums. -/
theorem torAcyclicModules_biprod {M N : Mod C Q D ls' ν'} (hM : torAcyclicModules H M)
    (hN : torAcyclicModules H N) : torAcyclicModules H (M ⊞ N) := fun n => by
  obtain ⟨h1, h2, h3⟩ := functions_of_shortExact
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact
  exact TorVanishes.of_shortExact_middle h1 h2 h3 (hM n) (hN n)

variable [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' ν') H.carrier)]

/-- Tensoring a map of modules is the map of balanced tensor products. -/
theorem tensorWith_map_apply {M N : Mod C Q D ls' ν'} (f : M ⟶ N)
    (x : BalancedTensorProduct (TensorProductAlgebra Q ls' ν')
      (asRightModule M).carrier H.carrier) :
    ((tensorWith H).map f).hom.1 x =
      BalancedTensorProduct.map (asRightLinear f) LinearMap.id x := by
  exact bimoduleFunctor_map_apply (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls'') (unop_flipHom_mem C Q D) H f.hom x

/-- Tensoring keeps a short exact sequence whose last two terms have no higher `Tor`, and the
first term then has none. -/
theorem tensorWith_shortExact {T : ShortComplex (Mod C Q D ls' ν')} (hT : T.ShortExact)
    (h₂ : torAcyclicModules H T.X₂) (h₃ : torAcyclicModules H T.X₃) :
    torAcyclicModules H T.X₁ ∧ (T.map (tensorWith H)).ShortExact := by
  obtain ⟨hf, hfg, hg⟩ := functions_of_shortExact hT
  refine ⟨IsTorAcyclic.of_surjective hf hfg hg h₂ h₃, ?_⟩
  have := preservesHomology_forget C Q D ls'' ν''
  let U := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls'' ν''
  refine { exact := ?_, mono_f := U.mono_of_mono_map ?_, epi_g := U.epi_of_epi_map ?_ }
  · rw [← ShortComplex.exact_map_iff_of_faithful _ U,
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    have h := BalancedTensorProduct.exact_map_left (N := H.carrier) hfg hg x
    exact ⟨fun hx => (h.1 ((tensorWith_map_apply H T.g x).symm.trans hx)).imp fun y hy =>
        (tensorWith_map_apply H T.f y).trans hy,
      fun ⟨y, hy⟩ => (tensorWith_map_apply H T.g x).trans
        (h.2 ⟨y, (tensorWith_map_apply H T.f y).symm.trans hy⟩)⟩
  · refine (ModuleCat.mono_iff_injective _).2 fun x y hxy => ?_
    exact injective_map_of_torOneVanishes hf hfg hg (h₃ 0)
      ((tensorWith_map_apply H T.f x).symm.trans (hxy.trans (tensorWith_map_apply H T.f y)))
  · refine (ModuleCat.epi_iff_surjective _).2 fun x => ?_
    obtain ⟨y, hy⟩ := BalancedTensorProduct.map_surjective (N := H.carrier) hg
      (g := LinearMap.id) Function.surjective_id x
    exact ⟨y, (tensorWith_map_apply H T.g y).trans hy⟩

/-- Tensoring keeps a quasi-isomorphism between complexes of `C↑` whose terms have no higher
`Tor` against the bimodule. -/
theorem quasiIso_tensorWith_map {K L : Cplx C Q D ls' ν'} (φ : K ⟶ L) (hφ : QuasiIso φ.hom)
    (hK : ∀ i, torAcyclicModules H (K.obj.X i)) (hL : ∀ i, torAcyclicModules H (L.obj.X i)) :
    QuasiIso ((termwise (tensorWith H) (isDegreeBounded_tensorWith C Q D H)).map φ).hom := by
  obtain ⟨M, N, hN⟩ := K.property
  obtain ⟨M', N', hN'⟩ := L.property
  exact FloerLinks.quasiIso_map_of_adapted (F := tensorWith H) (torAcyclicModules_of_isZero H)
    (fun _ hT => tensorWith_shortExact H hT) (torAcyclicModules_of_iso H)
    (torAcyclicModules_biprod H) φ.hom (max N N')
    (fun i hi => isZero_of_deg_eq_bot C Q D ls' ν' _ fun j => hN i j (Or.inl (by omega)))
    (fun i hi => isZero_of_deg_eq_bot C Q D ls' ν' _ fun j => hN' i j (Or.inl (by omega))) hK hL

variable (G : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) G.carrier)]

omit [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' ν') H.carrier)] in
/-- A projective module tensored with `G` has no higher `Tor` against `H` if `G` has none. -/
theorem torAcyclicModules_tensorWith_obj
    (hGH : IsTorAcyclic (TensorProductAlgebra Q ls' ν') G.carrier H.carrier)
    (M : Mod C Q D ls ν) [Projective M] : torAcyclicModules H ((tensorWith G).obj M) := by
  have := (projective_mod_iff C Q D ls ν M).1 inferInstance
  have : Module.Projective (TensorProductAlgebra Q ls ν)ᵐᵒᵖ (asRightModule M).carrier :=
    projective_compHom_opComm (M := M.obj) (TensorProductAlgebra.flipHom Q ls)
      (TensorProductAlgebra.flip_flip Q ls)
  let _ : Module (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ (BalancedTensorProduct
      (TensorProductAlgebra Q ls ν) (asRightModule M).carrier G.carrier) := tensorRightModule
  let _ : Module (TensorProductAlgebra Q ls ν) (BalancedTensorProduct
      (TensorProductAlgebra Q ls' ν') G.carrier H.carrier) := tensorLeftModule
  have h : IsTorAcyclic (TensorProductAlgebra Q ls' ν') (BalancedTensorProduct
      (TensorProductAlgebra Q ls ν) (asRightModule M).carrier G.carrier) H.carrier :=
    IsTorAcyclic.tensor hGH isTorAcyclic_of_projective_left isTorAcyclic_of_projective_left
  exact isTorAcyclic_rightModuleOf_toLeft (TensorProductAlgebra.flipHom Q ls')
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flip_flip Q ls')
    (G.tensor.obj (asRightModule M)) h

variable {H G} in
omit [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) G.carrier)]
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' ν') H.carrier)] in
/-- **Composites of derived tensor products.** Without higher `Tor` of `G` and `H`, tensoring
derived with `G` and then with `H` is tensoring derived with a bimodule isomorphic to their
tensor product. -/
theorem nonempty_derivedTensor_comp_iso (hres : HasUpperResolutions C Q D ls ν)
    (hres' : HasUpperResolutions C Q D ls' ν')
    (hGH : IsTorAcyclic (TensorProductAlgebra Q ls' ν') G.carrier H.carrier)
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls'' ν'') ℤ}
    (e : prodBimodule G H ≅ P)
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hΦ : IsDerivedTensor G Φ)
    {Ψ : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (hΨ : IsDerivedTensor H Ψ)
    {Θ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (hΘ : IsDerivedTensor P Θ) : Nonempty (Φ ⋙ Ψ ≅ Θ) := by
  obtain ⟨_, hΦ⟩ := hΦ
  obtain ⟨_, hΨ⟩ := hΨ
  obtain ⟨_, hΘ⟩ := hΘ
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
      (prodBimodule G H).carrier) := finite_tensorOver G H
  refine nonempty_derived_comp_iso hres hres' (tensorWithCompIso G H ≪≫ tensorWithIso e)
    hΦ hΨ hΘ fun R K ε hR hK hε => quasiIso_tensorWith_map H ε hε (fun i => ?_) fun i => ?_
  · have := hK i
    exact torAcyclicModules_of_projective H _
  · have := hR i
    exact torAcyclicModules_tensorWith_obj H G hGH (R.obj.X i)

end FloerLinks.Webster

end

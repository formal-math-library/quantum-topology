import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Resolution
import Canon.Lemmas.LanglandsSatake.Exact.RegularFibreTor
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Equalizer

/-!
# The Tor of a tensor product with a field

Over a ring `A` with a map to a field `L`, Tor with `L` vanishes in a positive degree exactly when
Ext into `L` does, and Ext has long exact sequences.  By dimension shifting, for a flat
`R`-algebra `A`, an `A`-module `X` flat over `R` and an `R`-module `M`, the Tor of `X ⊗_R M`
with `L` vanishes above `r + s` when those of `M` and `X` vanish above `r` and `s`.

## Main definitions

* `LanglandsSatake.pointModule`: the field as a module over the ring.

## Main results

* `LanglandsSatake.isZero_leftDerived_extendScalars_iff_ext`
* `LanglandsSatake.isZero_leftDerived_tensor`: the additivity.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TensorProduct

namespace LanglandsSatake

attribute [local instance] additive_extendScalars

variable {A L : Type u} [CommRing A] [CommRing L]

/-- The field as a module over the ring. -/
abbrev pointModule (π : A →+* L) : ModuleCat.{u} A :=
  letI := π.toAlgebra
  ModuleCat.of A L

/-- **Tor with a field vanishes exactly when Ext into it does.** -/
theorem isZero_leftDerived_extendScalars_iff_ext (π : A →+* L) (hL : IsField L)
    (N : ModuleCat.{u} A) (n : ℕ) :
    IsZero (((ModuleCat.extendScalars.{u, u, u} π).leftDerived (n + 1)).obj N) ↔
      Subsingleton (Ext N (pointModule π) (n + 1)) := by
  let := hL.toField
  let := π.toAlgebra
  let P := projectiveResolution N
  let d₁ := (P.complex.d (n + 1) n).hom
  let d₂ := (P.complex.d (n + 2) (n + 1)).hom
  have hP : IsZero (((ModuleCat.extendScalars.{u, u, u} π).leftDerived (n + 1)).obj N) ↔
      Function.Exact (d₂.baseChange L) (d₁.baseChange L) := by
    rw [(P.isoLeftDerivedObj (ModuleCat.extendScalars.{u, u, u} π) (n + 1)).isZero_iff,
      HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    rfl
  rw [hP]
  constructor
  · refine fun hexact => ⟨fun α β => ?_⟩
    suffices ∀ α : Ext N (pointModule π) (n + 1), α = 0 by rw [this α, this β]
    intro α
    obtain ⟨f, hf, rfl⟩ := P.extMk_surjective α (n + 2) rfl
    rw [P.extMk_eq_zero_iff f (n + 2) rfl hf n rfl]
    let f' := f.hom.liftBaseChange L
    have hle : LinearMap.ker (d₁.baseChange L) ≤ LinearMap.ker f' := by
      intro x hx
      obtain ⟨y, rfl⟩ := (hexact x).1 hx
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz =>
        simp only [LinearMap.mem_ker, map_add] at hy hz hx ⊢
        rw [hy ?_, hz ?_, add_zero]
        · exact hexact.apply_apply_eq_zero z
        · exact hexact.apply_apply_eq_zero y
      | tmul c m =>
        simp only [LinearMap.mem_ker, LinearMap.baseChange_tmul, f',
          LinearMap.liftBaseChange_tmul]
        rw [show f.hom (d₂ m) = 0 from congr($hf m), smul_zero]
    obtain ⟨g', hg'⟩ := LinearMap.exists_extend ((Submodule.liftQ _ f' hle).comp
      (d₁.baseChange L).quotKerEquivRange.symm.toLinearMap)
    refine ⟨ModuleCat.ofHom ((g'.restrictScalars A).comp (TensorProduct.mk A L _ 1)), ?_⟩
    ext m
    have := congr($hg' ⟨_, LinearMap.mem_range_self (d₁.baseChange L) (1 ⊗ₜ m)⟩)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
      Submodule.liftQ_apply] at this
    simpa [f', d₁] using this
  · intro h x
    refine ⟨fun hx => ?_, ?_⟩
    · by_contra hne
      obtain ⟨φ, hφx, hφ⟩ :=
        (LinearMap.range (d₂.baseChange L)).exists_le_ker_of_notMem hne
      let f : P.complex.X (n + 1) ⟶ pointModule π :=
        ModuleCat.ofHom ((φ.restrictScalars A).comp (TensorProduct.mk A L _ 1))
      have hf : P.complex.d (n + 2) (n + 1) ≫ f = 0 := by
        ext m
        exact hφ ⟨1 ⊗ₜ m, rfl⟩
      obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).1
        (Subsingleton.elim (P.extMk f (n + 2) rfl hf) 0)
      have he : (g.hom.liftBaseChange L).comp (d₁.baseChange L) = φ := by
        ext m
        simpa [d₁, f] using congr($hg m)
      exact hφx (by rw [← he, LinearMap.comp_apply, hx, map_zero])
    · rintro ⟨y, rfl⟩
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
      | tmul c m =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        simp [d₁, d₂, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]

/-- Tor in degree zero with a field vanishes exactly when every map into it does. -/
theorem isZero_leftDerived_zero_iff_ext (π : A →+* L) (hL : IsField L) (N : ModuleCat.{u} A) :
    IsZero (((ModuleCat.extendScalars.{u, u, u} π).leftDerived 0).obj N) ↔
      Subsingleton (Ext N (pointModule π) 0) := by
  let := hL.toField
  let := π.toAlgebra
  have : (ModuleCat.extendScalars.{u, u, u} π).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj π).isLeftAdjoint
  rw [((ModuleCat.extendScalars.{u, u, u} π).leftDerivedZeroIsoSelf.app N).isZero_iff,
    ModuleCat.isZero_iff_subsingleton, Ext.homEquiv₀.subsingleton_congr]
  refine ⟨fun (h : Subsingleton (L ⊗[A] N)) => ⟨fun f g => ModuleCat.hom_ext ?_⟩, fun h => ?_⟩
  · refine (LinearMap.liftBaseChangeEquiv L (R := A)).injective (LinearMap.ext fun x => ?_)
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · change Subsingleton (L ⊗[A] N)
    refine subsingleton_of_forall_eq 0 fun x => ?_
    by_contra hx
    obtain ⟨φ, hφx, -⟩ := (⊥ : Submodule L (L ⊗[A] N)).exists_le_ker_of_notMem
      (by rwa [Submodule.mem_bot])
    have hφ : φ = 0 := by
      ext m
      exact congr($(Subsingleton.elim (ModuleCat.ofHom (((φ.restrictScalars A).comp
        (TensorProduct.mk A L N 1))) : N ⟶ pointModule π) 0) m)
    exact hφx (by rw [hφ, LinearMap.zero_apply])

/-- Tor with a field vanishes exactly when Ext into it does, in every degree. -/
theorem isZero_leftDerived_iff_ext (π : A →+* L) (hL : IsField L) (N : ModuleCat.{u} A) :
    ∀ n, IsZero (((ModuleCat.extendScalars.{u, u, u} π).leftDerived n).obj N) ↔
      Subsingleton (Ext N (pointModule π) n)
  | 0 => isZero_leftDerived_zero_iff_ext π hL N
  | n + 1 => isZero_leftDerived_extendScalars_iff_ext π hL N n

section LongExact

variable {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) {V : ModuleCat.{u} A}
include hS

/-- Vanishing of Ext on the left of a short exact sequence. -/
theorem subsingleton_ext_left {n : ℕ} (h₂ : Subsingleton (Ext S.X₂ V n))
    (h₃ : Subsingleton (Ext S.X₃ V (n + 1))) : Subsingleton (Ext S.X₁ V n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS V x (add_comm 1 n)
    (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, Ext.comp_zero]

/-- Vanishing of Ext on the right of a short exact sequence. -/
theorem subsingleton_ext_right {n : ℕ} (h₁ : Subsingleton (Ext S.X₁ V n))
    (h₂ : Subsingleton (Ext S.X₂ V (n + 1))) : Subsingleton (Ext S.X₃ V (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS V x (Subsingleton.elim _ _)
    (add_comm 1 n)
  rw [Subsingleton.elim y 0, Ext.comp_zero]

/-- Maps extend when Ext in degree one vanishes. -/
theorem exists_extension (h₃ : Subsingleton (Ext S.X₃ V 1)) (φ : S.X₁ ⟶ V) :
    ∃ ψ : S.X₂ ⟶ V, S.f ≫ ψ = φ := by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS V (Ext.mk₀ φ) (add_zero 1)
    (Subsingleton.elim _ _)
  obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  exact ⟨ψ, (Ext.mk₀_bijective _ _).1 ((Ext.mk₀_comp_mk₀ S.f ψ).symm.trans hy)⟩

/-- Ext in degree one vanishes when maps extend. -/
theorem subsingleton_ext_one_right (h₂ : Subsingleton (Ext S.X₂ V 1))
    (h : ∀ φ : S.X₁ ⟶ V, ∃ ψ : S.X₂ ⟶ V, S.f ≫ ψ = φ) : Subsingleton (Ext S.X₃ V 1) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS V x (Subsingleton.elim _ _)
    (add_zero 1)
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  obtain ⟨ψ, rfl⟩ := h φ
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hS.extClass_comp, Ext.zero_comp]

end LongExact

/-- A projective module has no higher Ext. -/
theorem subsingleton_ext_projective (P : Type u) [AddCommGroup P] [Module A P]
    [Module.Projective A P] (V : ModuleCat.{u} A) (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of A P) V (n + 1)) :=
  have : Projective (ModuleCat.of A P) := (IsProjective.iff_projective (R := A) P).1 ‹_›
  subsingleton_of_forall_eq 0 fun x => Ext.eq_zero_of_projective x

/-- Ext vanishing passes along isomorphisms. -/
theorem subsingleton_ext_of_iso {N N' V : ModuleCat.{u} A} (e : N ≅ N') {n : ℕ}
    (h : Subsingleton (Ext N V n)) : Subsingleton (Ext N' V n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add n)) (zero_add n) = x := by
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  rw [← hx, Subsingleton.elim ((Ext.mk₀ e.hom).comp x (zero_add n)) 0, Ext.comp_zero]

section Finsupp

variable (ι : Type u) {X₁ X₂ X₃ : Type u} [AddCommGroup X₁] [Module A X₁] [AddCommGroup X₂]
  [Module A X₂] [AddCommGroup X₃] [Module A X₃]

/-- A sum of copies of a short exact sequence. -/
theorem shortExact_finsupp (f : X₁ →ₗ[A] X₂) (g : X₂ →ₗ[A] X₃) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (ShortComplex.moduleCatMk (Finsupp.mapRange.linearMap (α := ι) f)
      (Finsupp.mapRange.linearMap g) (by
        ext; simp [hfg.apply_apply_eq_zero])).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_
    (Finsupp.mapRange_injective _ (map_zero f) hf) (Finsupp.mapRange_surjective _ (map_zero g) hg)
  intro (x : ι →₀ X₂)
  change Finsupp.mapRange.linearMap g x = 0 ↔ x ∈ Set.range (Finsupp.mapRange.linearMap f)
  refine ⟨fun hx => ?_, ?_⟩
  · choose y hy using fun i => (hfg (x i)).1 (DFunLike.congr_fun hx i)
    classical
    refine ⟨∑ i ∈ x.support, Finsupp.single i (y i), Finsupp.ext fun i => ?_⟩
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff, apply_ite f, map_zero, hy]
    split_ifs with h <;> simp_all
  · rintro ⟨y, rfl⟩
    exact Finsupp.ext fun i => hfg.apply_apply_eq_zero (y i)

/-- **Ext of a sum of copies vanishes where that of the module does.** -/
theorem subsingleton_ext_finsupp (V : ModuleCat.{u} A) (n : ℕ) (M : Type u) [AddCommGroup M]
    [Module A M] (h : Subsingleton (Ext (ModuleCat.of A M) V (n + 1))) :
    Subsingleton (Ext (ModuleCat.of A (ι →₀ M)) V (n + 1)) := by
  induction n generalizing M with
  | zero =>
    let g := Finsupp.linearCombination A (id : M → M)
    have hfg : Function.Exact (LinearMap.ker g).subtype g := LinearMap.exact_subtype_ker_map g
    have hg : Function.Surjective g := Finsupp.linearCombination_id_surjective A M
    have hS := shortExact_finsupp ι (X₁ := LinearMap.ker g) (LinearMap.ker g).subtype g
      (LinearMap.ker g).injective_subtype hfg hg
    refine subsingleton_ext_one_right hS
      (subsingleton_ext_projective _ _ _) fun φ => ?_
    have hS₀ := LinearMap.shortExact_shortComplexKer hg
    choose ψ hψ using fun i : ι =>
      exists_extension hS₀ h (ModuleCat.ofHom (φ.hom.comp (Finsupp.lsingle i)))
    refine ⟨ModuleCat.ofHom (Finsupp.lsum A fun i => (ψ i).hom), ModuleCat.hom_ext <|
      Finsupp.lhom_ext fun i m => ?_⟩
    change (Finsupp.lsum A fun i => (ψ i).hom)
      (Finsupp.mapRange.linearMap _ (Finsupp.single i m)) = _
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.lsum_single]
    exact congr($(hψ i) m)
  | succ n ih =>
    let g := Finsupp.linearCombination A (id : M → M)
    have hfg : Function.Exact (LinearMap.ker g).subtype g := LinearMap.exact_subtype_ker_map g
    have hg : Function.Surjective g := Finsupp.linearCombination_id_surjective A M
    have hS := shortExact_finsupp ι (X₁ := LinearMap.ker g) (LinearMap.ker g).subtype g
      (LinearMap.ker g).injective_subtype hfg hg
    have hS₀ := LinearMap.shortExact_shortComplexKer hg
    exact subsingleton_ext_right hS (ih _ (subsingleton_ext_left hS₀
        (subsingleton_ext_projective _ _ _) h))
      (subsingleton_ext_projective _ _ _)

end Finsupp

section Tensor

variable {R : Type u} [CommRing R] [Algebra R A] (π : A →+* L)

/-- Maps to a vector space extend from the kernel of a surjection where Ext into the field
vanishes. -/
theorem exists_extension_vectorSpace (hL : IsField L) (π₀ : R →+* L) {M F : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup F] [Module R F] (g : F →ₗ[R] M)
    (hg : Function.Surjective g) (hM : Subsingleton (Ext (ModuleCat.of R M) (pointModule π₀) 1))
    (V : Type u) [AddCommGroup V] [Module L V] [Module R V]
    (hV : ∀ (r : R) (v : V), r • v = π₀ r • v) (φ : LinearMap.ker g →ₗ[R] V) :
    ∃ ψ : F →ₗ[R] V, ψ.comp (LinearMap.ker g).subtype = φ := by
  let := hL.toField
  let := π₀.toAlgebra
  have : IsScalarTower R L V := .of_algebraMap_smul fun r v => (hV r v).symm
  let b := Module.Free.chooseBasis L V
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.lcoeFun : (_ →₀ L) →ₗ[L] Module.Free.ChooseBasisIndex L V → L)
    (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
  have hS := LinearMap.shortExact_shortComplexKer hg
  choose ψ hψ using fun i => exists_extension hS hM
    (ModuleCat.ofHom (((b.coord i).restrictScalars R).comp φ))
  refine ⟨((b.repr.symm.toLinearMap.comp ret).restrictScalars R).comp
    (LinearMap.pi fun i => (ψ i).hom), LinearMap.ext fun m => ?_⟩
  have e : (fun i => (ψ i).hom m.1) = (b.repr (φ m) : _ → L) := funext fun i =>
    congr($(hψ i) m)
  have hr := congr($hret (b.repr (φ m)))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hr
  change b.repr.symm (ret (fun i => (ψ i).hom m.1)) = φ m
  rw [e]
  exact (congrArg b.repr.symm hr).trans (b.repr.symm_apply_apply _)

variable [Module.Flat R A]

omit [Module.Flat R A] in
/-- Extension of scalars is the tensor product with the algebra. -/
theorem nonempty_extendScalars_obj_iso (M : Type u) [AddCommGroup M] [Module R M] :
    Nonempty (ModuleCat.of A (A ⊗[R] M) ≅
      (ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).obj (ModuleCat.of R M)) := by
  let e₀ : A ≃ₗ[R] ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) :=
    { toFun := fun a => a
      invFun := fun a => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => Algebra.smul_def r a }
  let e : A ⊗[R] M ≃+ ((ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).obj
      (ModuleCat.of R M)) :=
    (TensorProduct.congr e₀ (LinearEquiv.refl R M)).toAddEquiv
  refine ⟨LinearEquiv.toModuleIso (e.toLinearEquiv fun a x => ?_)⟩
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero]; exact (smul_zero _).symm
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add]
    exact (smul_add _ _ _).symm
  | tmul b m => rfl

/-- The Ext of a base change. -/
theorem subsingleton_ext_baseChange (hL : IsField L) (M : Type u) [AddCommGroup M] [Module R M]
    (n : ℕ) (h : Subsingleton (Ext (ModuleCat.of R M) (pointModule (π.comp (algebraMap R A)))
      (n + 1))) :
    Subsingleton (Ext (ModuleCat.of A (A ⊗[R] M)) (pointModule π) (n + 1)) := by
  rw [← isZero_leftDerived_extendScalars_iff_ext π hL]
  rw [← isZero_leftDerived_extendScalars_iff_ext _ hL,
    isZero_leftDerived_extendScalars_comp_iff _ (RingHom.flat_algebraMap_iff.2 ‹_›)] at h
  exact h.of_iso (Functor.mapIso _ (nonempty_extendScalars_obj_iso M).some)

omit [Algebra R A] [Module.Flat R A] in
/-- An injection with flat cokernel stays injective after tensoring. -/
theorem injective_rTensor_of_flat {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [Module.Flat R P] (f : N →ₗ[R] P)
    (hf : Function.Surjective f) (g : M →ₗ[R] N) (hg : Function.Injective g)
    (hfg : Function.Exact g f) (Q : Type u) [AddCommGroup Q] [Module R Q] :
    Function.Injective (g.rTensor Q) := by
  have h := LinearMap.lTensor_injective_of_exact_of_flat f hf g hg hfg Q
  rw [show g.rTensor Q = (TensorProduct.comm R Q N).toLinearMap.comp
    ((g.lTensor Q).comp (TensorProduct.comm R M Q).toLinearMap) by ext; simp]
  exact ((TensorProduct.comm R Q N).injective.comp h).comp (TensorProduct.comm R M Q).injective

omit [Module.Flat R A] in
/-- Tensoring with a module flat over the base keeps exactness. -/
theorem shortExact_tensor {X : Type u} [AddCommGroup X] [Module A X] [Module R X]
    [IsScalarTower R A X] [Module.Flat R X] {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₂)
    (g : M₂ →ₗ[R] M₃) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    (ShortComplex.moduleCatMk (AlgebraTensorModule.lTensor A X f)
      (AlgebraTensorModule.lTensor A X g) (by
        ext x m
        simp [hfg.apply_apply_eq_zero])).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (lTensor_exact X hfg hg)
    (Module.Flat.lTensor_preserves_injective_linearMap f hf) (LinearMap.lTensor_surjective X hg)

omit [Module.Flat R A] in
/-- Tensoring a short exact sequence with cokernel flat over the base keeps exactness. -/
theorem shortExact_tensor_right {Y₁ Y₂ Y₃ : Type u} [AddCommGroup Y₁] [Module A Y₁] [Module R Y₁]
    [IsScalarTower R A Y₁] [AddCommGroup Y₂] [Module A Y₂] [Module R Y₂] [IsScalarTower R A Y₂]
    [AddCommGroup Y₃] [Module A Y₃] [Module R Y₃] [IsScalarTower R A Y₃] [Module.Flat R Y₃]
    (f : Y₁ →ₗ[A] Y₂) (g : Y₂ →ₗ[A] Y₃) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (M : Type u) [AddCommGroup M] [Module R M] :
    (ShortComplex.moduleCatMk (AlgebraTensorModule.rTensor R M f)
      (AlgebraTensorModule.rTensor R M g) (by
        ext x m
        simp [hfg.apply_apply_eq_zero])).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (rTensor_exact M (f := f.restrictScalars R) (g := g.restrictScalars R) hfg hg)
    (injective_rTensor_of_flat (g.restrictScalars R) hg (f.restrictScalars R) hf hfg M)
    (LinearMap.rTensor_surjective (g := g.restrictScalars R) M hg)

omit [Algebra R A] [Module.Flat R A] in
/-- The Ext of the kernel of the free cover is that of the module one degree higher. -/
theorem subsingleton_ext_syzygy (π₀ : R →+* L) (M : Type u) [AddCommGroup M] [Module R M] {j : ℕ}
    (hj : 0 < j) (h : Subsingleton (Ext (ModuleCat.of R M) (pointModule π₀) (j + 1))) :
    Subsingleton (Ext (ModuleCat.of R (LinearMap.ker (Finsupp.linearCombination R (id : M → M))))
      (pointModule π₀) j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact subsingleton_ext_left
    (LinearMap.shortExact_shortComplexKer (Finsupp.linearCombination_id_surjective R M))
    (subsingleton_ext_projective _ _ _) h

omit [Module.Flat R A] in
/-- Dimension shifting in the second factor of a tensor product. -/
theorem subsingleton_ext_tensor_shift (X : Type u) [AddCommGroup X] [Module A X] [Module R X]
    [IsScalarTower R A X] [Module.Flat R X] (M : Type u) [AddCommGroup M] [Module R M] {m : ℕ}
    (hm : 0 < m)
    (h₁ : Subsingleton (Ext (ModuleCat.of A (X ⊗[R] LinearMap.ker
      (Finsupp.linearCombination R (id : M → M)))) (pointModule π) m))
    (h₂ : Subsingleton (Ext (ModuleCat.of A X) (pointModule π) (m + 1))) :
    Subsingleton (Ext (ModuleCat.of A (X ⊗[R] M)) (pointModule π) (m + 1)) := by
  classical
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  let g := Finsupp.linearCombination R (id : M → M)
  exact subsingleton_ext_right
    (shortExact_tensor (A := A) (X := X) (M₁ := LinearMap.ker g) (LinearMap.ker g).subtype g
      (LinearMap.ker g).injective_subtype (LinearMap.exact_subtype_ker_map g)
      (Finsupp.linearCombination_id_surjective R M)) h₁
    (subsingleton_ext_of_iso (TensorProduct.finsuppScalarRight R A X M).symm.toModuleIso
      (subsingleton_ext_finsupp M _ _ X h₂))

/-- The kernel of the free cover of a module flat over the base is flat over it. -/
theorem flat_syzygy (X : Type u) [AddCommGroup X] [Module A X] [Module R X] [IsScalarTower R A X]
    [Module.Flat R X] : Module.Flat R (LinearMap.ker (Finsupp.linearCombination A (id : X → X))) :=
  by
    classical
    let g := Finsupp.linearCombination A (id : X → X)
    have hg : Function.Surjective g := Finsupp.linearCombination_id_surjective A X
    have : Module.Flat R (X →₀ A) := Module.Flat.of_linearEquiv (finsuppLequivDFinsupp R)
    have : Module.Flat R (LinearMap.ker (g.restrictScalars R)) :=
      Module.Flat.ker_of_surjective _ hg
    have : Module.Flat R (LinearMap.ker g) :=
      Module.Flat.of_linearEquiv (M := LinearMap.ker (g.restrictScalars R))
        { toFun := fun x => ⟨x, x.2⟩
          invFun := fun x => ⟨x, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    infer_instance

/-- **Ext of a tensor product into the field.** -/
theorem subsingleton_ext_tensor (hL : IsField L) (s : ℕ) (r : ℕ) :
    ∀ (X : Type u) [AddCommGroup X] [Module A X] [Module R X] [IsScalarTower R A X]
      [Module.Flat R X] (M : Type u) [AddCommGroup M] [Module R M],
      (∀ j, r < j → Subsingleton (Ext (ModuleCat.of R M)
        (pointModule (π.comp (algebraMap R A))) j)) →
      (∀ j, s < j → Subsingleton (Ext (ModuleCat.of A X) (pointModule π) j)) →
      ∀ n, r + s < n → Subsingleton (Ext (ModuleCat.of A (X ⊗[R] M)) (pointModule π) n) := by
  induction s generalizing r with
  | zero =>
    induction r with
    | zero =>
      intro X _ _ _ _ _ M _ _ hM hX n hn
      classical
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      induction m generalizing M with
      | zero =>
        let g := Finsupp.linearCombination R (id : M → M)
        have hS := shortExact_tensor (A := A) (X := X) (M₁ := LinearMap.ker g)
          (LinearMap.ker g).subtype g (LinearMap.ker g).injective_subtype
          (LinearMap.exact_subtype_ker_map g) (Finsupp.linearCombination_id_surjective R M)
        refine subsingleton_ext_one_right hS (subsingleton_ext_of_iso
          (TensorProduct.finsuppScalarRight R A X M).symm.toModuleIso
          (subsingleton_ext_finsupp M _ 0 X (hX 1 (by omega)))) fun φ => ?_
        let := π.toAlgebra
        let : Algebra R L := (π.comp (algebraMap R A)).toAlgebra
        have : IsScalarTower R A L := .of_algebraMap_eq fun _ => rfl
        obtain ⟨ψ, hψ⟩ := exists_extension_vectorSpace hL (π.comp (algebraMap R A)) g
          (Finsupp.linearCombination_id_surjective R M) (hM 1 (by omega)) (X →ₗ[A] L)
          (fun r v => LinearMap.ext fun x => Algebra.smul_def r (v x))
          (AlgebraTensorModule.curry φ.hom).flip
        exact ⟨ModuleCat.ofHom (AlgebraTensorModule.lift ψ.flip), ModuleCat.hom_ext
          (AlgebraTensorModule.ext fun x m => congr($hψ m x))⟩
      | succ m ih =>
        have h := ih (LinearMap.ker (Finsupp.linearCombination R (id : M → M)))
          (fun j hj => subsingleton_ext_syzygy (π.comp (algebraMap R A)) M (by omega)
            (hM (j + 1) (by omega))) (by omega)
        exact subsingleton_ext_tensor_shift π X M (Nat.succ_pos m) h
          (hX (m + 1 + 1) (by omega))
    | succ r ih =>
      intro X _ _ _ _ _ M _ _ hM hX n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
      have h := ih X (LinearMap.ker (Finsupp.linearCombination R (id : M → M)))
        (fun j hj => subsingleton_ext_syzygy (π.comp (algebraMap R A)) M (by omega)
          (hM (j + 1) (by omega))) hX (m + 1) (by omega)
      exact subsingleton_ext_tensor_shift π X M (Nat.succ_pos m) h (hX (m + 1 + 1) (by omega))
  | succ s ih =>
    intro X _ _ _ _ _ M _ _ hM hX n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    let g := Finsupp.linearCombination A (id : X → X)
    have hg : Function.Surjective g := Finsupp.linearCombination_id_surjective A X
    classical
    have : Module.Flat R (LinearMap.ker g) := flat_syzygy X
    have hfg := LinearMap.exact_subtype_ker_map g
    have hS := shortExact_tensor_right (R := R) (Y₁ := LinearMap.ker g) (LinearMap.ker g).subtype g
      (LinearMap.ker g).injective_subtype hfg hg M
    have hS₀ := LinearMap.shortExact_shortComplexKer hg
    refine subsingleton_ext_right hS (ih r (LinearMap.ker g) M hM (fun j hj => ?_) _ (by omega))
      (subsingleton_ext_of_iso (TensorProduct.finsuppLeft R A A M X).symm.toModuleIso
        (subsingleton_ext_finsupp X _ _ _
          (subsingleton_ext_baseChange π hL M _ (hM _ (by omega)))))
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact subsingleton_ext_left hS₀
      (subsingleton_ext_projective _ _ _) (hX _ (by omega))

omit [Module.Flat R A] in
/-- Maps from a tensor product vanish when those from the second factor do. -/
theorem subsingleton_hom_tensor_right (X : Type u) [AddCommGroup X] [Module A X] [Module R X]
    [IsScalarTower R A X] (M : Type u) [AddCommGroup M] [Module R M]
    (hM : Subsingleton (Ext (ModuleCat.of R M) (pointModule (π.comp (algebraMap R A))) 0)) :
    Subsingleton (Ext (ModuleCat.of A (X ⊗[R] M)) (pointModule π) 0) := by
  rw [Ext.homEquiv₀.subsingleton_congr] at hM ⊢
  let := π.toAlgebra
  let : Algebra R L := (π.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A L := .of_algebraMap_eq fun _ => rfl
  exact ⟨fun f g => ModuleCat.hom_ext <| AlgebraTensorModule.ext fun x m => congr($(
    Subsingleton.elim
      (ModuleCat.ofHom (AlgebraTensorModule.curry f.hom x) :
        ModuleCat.of R M ⟶ pointModule (π.comp (algebraMap R A)))
      (ModuleCat.ofHom (AlgebraTensorModule.curry g.hom x))) m)⟩

omit [Module.Flat R A] in
/-- Maps from a tensor product vanish when those from the first factor do. -/
theorem subsingleton_hom_tensor_left (X : Type u) [AddCommGroup X] [Module A X] [Module R X]
    [IsScalarTower R A X] (M : Type u) [AddCommGroup M] [Module R M]
    (hX : Subsingleton (Ext (ModuleCat.of A X) (pointModule π) 0)) :
    Subsingleton (Ext (ModuleCat.of A (X ⊗[R] M)) (pointModule π) 0) := by
  rw [Ext.homEquiv₀.subsingleton_congr] at hX ⊢
  let := π.toAlgebra
  let : Algebra R L := (π.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A L := .of_algebraMap_eq fun _ => rfl
  exact ⟨fun f g => ModuleCat.hom_ext <| AlgebraTensorModule.ext fun x m => congr($(
    Subsingleton.elim
      (ModuleCat.ofHom ((AlgebraTensorModule.curry f.hom).flip m) :
        ModuleCat.of A X ⟶ pointModule π)
      (ModuleCat.ofHom ((AlgebraTensorModule.curry g.hom).flip m))) x)⟩

omit [Module.Flat R A] in
/-- A factor without Tor in any degree leaves none in the product. -/
theorem subsingleton_ext_tensor_of_right {X₀ : Type u} [AddCommGroup X₀] [Module A X₀]
    [Module R X₀] [IsScalarTower R A X₀] [Module.Flat R X₀]
    (hX : ∀ j, Subsingleton (Ext (ModuleCat.of A X₀)
    (pointModule π) j)) (n : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module R M],
    Subsingleton (Ext (ModuleCat.of A (X₀ ⊗[R] M)) (pointModule π) n) := by
  induction n with
  | zero => exact fun M _ _ => subsingleton_hom_tensor_left π X₀ M (hX 0)
  | succ n ih =>
    intro M _ _
    classical
    let g := Finsupp.linearCombination R (id : M → M)
    have hS := shortExact_tensor (A := A) (X := X₀) (M₁ := LinearMap.ker g)
      (LinearMap.ker g).subtype g (LinearMap.ker g).injective_subtype
      (LinearMap.exact_subtype_ker_map g) (Finsupp.linearCombination_id_surjective R M)
    have h₁ := ih (LinearMap.ker g)
    exact subsingleton_ext_right hS h₁ (subsingleton_ext_of_iso
      (TensorProduct.finsuppScalarRight R A X₀ M).symm.toModuleIso
      (subsingleton_ext_finsupp M (pointModule π) n X₀ (hX (n + 1))))

/-- The second factor without Tor in any degree leaves none in the product. -/
theorem subsingleton_ext_tensor_of_left (hL : IsField L) {M : Type u} [AddCommGroup M]
    [Module R M]
    (hM : ∀ j, Subsingleton (Ext (ModuleCat.of R M) (pointModule (π.comp (algebraMap R A))) j))
    (n : ℕ) : ∀ (X : Type u) [AddCommGroup X] [Module A X] [Module R X] [IsScalarTower R A X]
      [Module.Flat R X], Subsingleton (Ext (ModuleCat.of A (X ⊗[R] M)) (pointModule π) n) := by
  induction n with
  | zero => exact fun X _ _ _ _ _ => subsingleton_hom_tensor_right π X M (hM 0)
  | succ n ih =>
    intro X _ _ _ _ _
    classical
    let g := Finsupp.linearCombination A (id : X → X)
    have hg : Function.Surjective g := Finsupp.linearCombination_id_surjective A X
    have : Module.Flat R (LinearMap.ker g) := flat_syzygy X
    exact subsingleton_ext_right
      (shortExact_tensor_right (R := R) (Y₁ := LinearMap.ker g) (LinearMap.ker g).subtype g
        (LinearMap.ker g).injective_subtype (LinearMap.exact_subtype_ker_map g) hg M)
      (ih (LinearMap.ker g)) (subsingleton_ext_of_iso
        (TensorProduct.finsuppLeft R A A M X).symm.toModuleIso
        (subsingleton_ext_finsupp X _ _ _ (subsingleton_ext_baseChange π hL M _ (hM _))))

/-- **The Tor of a tensor product with the field.** For an `A`-module `X` flat over `R` the Tor of
`X ⊗_R M` with `L` vanishes above the sum of the degrees above which those of `M` and `X` do. -/
theorem isZero_leftDerived_tensor (hL : IsField L) {r s : ℤ} (X : Type u) [AddCommGroup X]
    [Module A X] [Module R X] [IsScalarTower R A X] [Module.Flat R X] (M : Type u)
    [AddCommGroup M] [Module R M]
    (hM : ∀ j : ℕ, r < j → IsZero (((ModuleCat.extendScalars.{u, u, u}
      (π.comp (algebraMap R A))).leftDerived j).obj (ModuleCat.of R M)))
    (hX : ∀ j : ℕ, s < j → IsZero
      (((ModuleCat.extendScalars.{u, u, u} π).leftDerived j).obj (ModuleCat.of A X)))
    {n : ℕ} (hn : r + s < n) :
    IsZero (((ModuleCat.extendScalars.{u, u, u} π).leftDerived n).obj
      (ModuleCat.of A (X ⊗[R] M))) := by
  simp only [isZero_leftDerived_iff_ext _ hL] at hM hX ⊢
  by_cases hr : r < 0
  · exact subsingleton_ext_tensor_of_left π hL (fun j => hM j (by omega)) n X
  by_cases hs : s < 0
  · exact subsingleton_ext_tensor_of_right π (fun j => hX j (by omega)) n M
  exact subsingleton_ext_tensor π hL s.toNat r.toNat X M (fun j hj => hM j (by omega))
    (fun j hj => hX j (by omega)) n (by omega)

end Tensor

end LanglandsSatake

end

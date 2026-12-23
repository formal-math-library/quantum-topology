/-
The kernel module of an even class.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.FiniteOver
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.InjectiveModule
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The kernel module of an even class

A class `ψ` of even degree `d` of a finite-dimensional Hopf algebra is a map `f : Ω → k` out of
an iterated syzygy `Ω` of the trivial module, with finite-dimensional kernel `L`.  Tensored with
a module `V` the long exact sequence of `0 → L → Ω → k → 0` has the precomposition with `ψ` as
its map to `Ext(k, V)`, so `Ext(k, L ⊗ V)` is finite over the classes over which `Ext(k, V)` is,
and in degrees above `d` it is killed by `ψ ^ 2`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.IsSyzygyClass e`: `e` comes from iterated extensions by
  projective modules.
* `GarsideBaxter.FiniteGeneration.IsClassKernel ψ L`: `L` is such a kernel.

## Main results

* `GarsideBaxter.FiniteGeneration.exists_isClassKernel`.
* `GarsideBaxter.FiniteGeneration.IsClassKernel.isFiniteOver_tensorObj`.
* `GarsideBaxter.FiniteGeneration.IsClassKernel.comp_comp_eq_zero`.
* `GarsideBaxter.FiniteGeneration.IsClassKernel.exists_connecting`: the connecting class, which
  kills the multiples of `ψ` and, in high degrees, nothing else.
-/

noncomputable section

universe u v

open CategoryTheory Abelian Limits Bialgebra
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The trivial module is finite-dimensional. -/
instance finiteDimensional_trivialModule : FiniteDimensional k (trivialModule k H) :=
  (trivialModuleEquiv k H).symm.finiteDimensional

/-- The maps from the trivial module to a finite-dimensional module form a finite-dimensional
space. -/
theorem finiteDimensional_hom_trivialModule (V : ModuleCat.{u} H) [FiniteDimensional k V] :
    FiniteDimensional k (trivialModule k H ⟶ V) :=
  Module.Finite.of_injective
    ({ toFun := fun φ => φ.hom ((trivialModuleEquiv k H).symm 1)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (trivialModule k H ⟶ V) →ₗ[k] V)
    fun φ φ' h => ModuleCat.hom_ext (LinearMap.ext fun c => by
      have hc : c = trivialModuleEquiv k H c • (trivialModuleEquiv k H).symm 1 :=
        (trivialModuleEquiv k H).injective (by simp)
      rw [hc, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
      exact congrArg _ h)

/-- An injective finite-dimensional module has finite cohomology over any classes. -/
theorem isFiniteOver_of_injective {ι : Type v} (χ : ι → EvenClass k H) (V : ModuleCat.{u} H)
    [FiniteDimensional k V] [Injective V] : IsFiniteOver χ V := by
  have := finiteDimensional_hom_trivialModule (k := k) V
  have : Module.Finite k (Ext.{u} (trivialModule k H) V 0) :=
    Module.Finite.equiv (Ext.linearEquiv₀ (R := k)).symm
  have : Module.Finite k (ExtModule χ V) :=
    Module.Finite.of_surjective (ExtModule.of (χ := χ) (V := V) 0) fun x => by
      induction x using ExtModule.induction_on with
      | h0 => exact ⟨0, map_zero _⟩
      | hof n z =>
        match n, z with
        | 0, z => exact ⟨z, rfl⟩
        | n + 1, z => exact ⟨0, by rw [map_zero, z.eq_zero_of_injective, map_zero]⟩
      | hadd x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, map_add _ a b⟩
  exact Module.Finite.of_restrictScalars_finite k (MvPolynomial ι k) _

/-- A class of positive degree of the trivial module, tensored with a module `V`. -/
def classTensor {Ω : ModuleCat.{u} H} {d : ℕ} (e : Ext.{u} (trivialModule k H) Ω d)
    (V : ModuleCat.{u} H) : Ext.{u} V ((tensorRightFunctor k V).obj Ω) d :=
  (Ext.mk₀ (trivialTensorIso k V).inv).comp (e.mapExactFunctor (tensorRightFunctor k V))
    (zero_add d)

/-- `classTensor` of a composite. -/
theorem classTensor_comp {Ω Ω' : ModuleCat.{u} H} {d j n : ℕ}
    (e : Ext.{u} (trivialModule k H) Ω d) (g : Ext.{u} Ω Ω' j) (h : d + j = n)
    (V : ModuleCat.{u} H) :
    classTensor (e.comp g h) V =
      (classTensor e V).comp (g.mapExactFunctor (tensorRightFunctor k V)) h := by
  subst h
  rw [classTensor, classTensor, Ext.mapExactFunctor_comp,
    Ext.comp_assoc (a₁ := 0) (a₂ := d) (a₃ := j) (a₁₂ := d) (a₂₃ := d + j) (a := d + j)
      _ _ _ (zero_add d) rfl (by lia)]

/-- **The interchange**: a class of even degree tensored with `V` acts on `Ext(k, V)` as the
precomposition with the class. -/
theorem comp_classTensor (ψ : EvenClass k H) {V : ModuleCat.{u} H} {n m : ℕ}
    (y : Ext.{u} (trivialModule k H) V n) (h : n + ψ.degree = m) (h' : ψ.degree + n = m) :
    (y.comp (classTensor ψ.cls V) h).comp (Ext.mk₀ (trivialTensorIso k V).hom) (add_zero m) =
      ψ.cls.comp y h' := by
  subst h'
  have key := mapToComponent_comp_comm ψ.cls y
  rw [mapToComponent_trivialModule, (ψ.even.mul_right n).neg_one_pow, one_smul,
    ExtAlgebra.mapToComponent_apply] at key
  rw [key, classTensor, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero]

variable (k H) in
/-- A class of the trivial module built from iterated extensions with projective middle terms:
it identifies the module with an iterated syzygy of `k`. -/
inductive IsSyzygyClass :
    ∀ {d : ℕ} {Ω : ModuleCat.{u} H}, Ext.{u} (trivialModule k H) Ω d → Prop
  | of_iso {Ω : ModuleCat.{u} H} (e : trivialModule k H ≅ Ω) : IsSyzygyClass (Ext.mk₀ e.hom)
  | comp_extClass {d : ℕ} {S : ShortComplex (ModuleCat.{u} H)} (hS : S.ShortExact)
      (hP : Projective S.X₂) (hfin : FiniteDimensional k S.X₂)
      {e : Ext.{u} (trivialModule k H) S.X₃ d} (he : IsSyzygyClass e) :
      IsSyzygyClass (e.comp hS.extClass rfl)

variable (k) in
/-- A finite-dimensional module is the quotient of a finite-dimensional projective one. -/
theorem exists_shortExact_projective [FiniteDimensional k H] (X : ModuleCat.{u} H)
    [FiniteDimensional k X] :
    ∃ (L P : ModuleCat.{u} H) (a : L ⟶ P) (b : P ⟶ X) (w : a ≫ b = 0),
      (ShortComplex.mk a b w).ShortExact ∧ Projective P ∧ FiniteDimensional k P := by
  have : Module.Finite H X := Module.Finite.of_restrictScalars_finite k H X
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' H X
  have : Module.Finite H (ModuleCat.of H (Fin n → H)) :=
    inferInstanceAs (Module.Finite H (Fin n → H))
  exact ⟨ModuleCat.of H (LinearMap.ker π), ModuleCat.of H (Fin n → H),
    ModuleCat.ofHom (LinearMap.ker π).subtype, ModuleCat.ofHom π,
    ModuleCat.hom_ext π.comp_ker_subtype,
    ShortComplex.ShortExact.mk'
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        (LinearMap.exact_subtype_ker_map π))
      ((ModuleCat.mono_iff_injective _).2 (LinearMap.ker π).subtype_injective)
      ((ModuleCat.epi_iff_surjective _).2 hπ),
    (IsProjective.iff_projective _).1 inferInstance,
    finiteDimensional_of_finite k _⟩

namespace IsSyzygyClass

variable [FiniteDimensional k H] {d : ℕ} {Ω : ModuleCat.{u} H}
  {e : Ext.{u} (trivialModule k H) Ω d}

omit [FiniteDimensional k H] in
/-- A syzygy is finite-dimensional. -/
theorem finiteDimensional (he : IsSyzygyClass k H e) : FiniteDimensional k Ω := by
  cases he with
  | of_iso e =>
    exact Module.Finite.of_surjective (e.hom.hom.restrictScalars k)
      fun y => ⟨e.inv.hom y, by simp⟩
  | @comp_extClass _ S hS hP hfin e he =>
    exact Module.Finite.of_injective (S.f.hom.restrictScalars k)
      ((ModuleCat.mono_iff_injective S.f).1 hS.mono_f)

/-- The cohomology of a syzygy tensored with a module is finite with that of the module. -/
theorem isFiniteOver_tensorObj (he : IsSyzygyClass k H e) {ι : Type v} [Finite ι]
    {χ : ι → EvenClass k H} {V : ModuleCat.{u} H} [FiniteDimensional k V]
    (hV : IsFiniteOver χ V) : IsFiniteOver χ ((tensorRightFunctor k V).obj Ω) := by
  induction he with
  | of_iso e => exact hV.of_iso ((trivialTensorIso k V).symm ≪≫ (tensorRightFunctor k V).mapIso e)
  | @comp_extClass d S hS hP hfin e he ih =>
    have := hfin
    have := hP
    have := projective_tensorRightFunctor_obj (k := k) S.X₂ V
    have : FiniteDimensional k ((tensorRightFunctor k V).obj S.X₂) :=
      finiteDimensional_tensorObj S.X₂ V
    have := injective_of_projective k ((tensorRightFunctor k V).obj S.X₂)
    exact IsFiniteOver.of_shortExact₁ (hS.map_of_exact (tensorRightFunctor k V))
      (isFiniteOver_of_injective χ ((tensorRightFunctor k V).obj S.X₂)) ih

/-- **Dimension shifting**: above the degree of the syzygy the classes with values in it come
from `Ext(k, V)`. -/
theorem exists_comp_classTensor (he : IsSyzygyClass k H e) (V : ModuleCat.{u} H)
    [FiniteDimensional k V] :
    ∀ {n m : ℕ}, 1 ≤ n → ∀ (h : n + d = m)
      (x : Ext.{u} (trivialModule k H) ((tensorRightFunctor k V).obj Ω) m),
      ∃ y : Ext.{u} (trivialModule k H) V n, y.comp (classTensor e V) h = x := by
  induction he with
  | of_iso e =>
    intro n m hn h x
    obtain rfl : n = m := by simpa using h
    refine ⟨x.comp (Ext.mk₀ ((tensorRightFunctor k V).map e.inv ≫ (trivialTensorIso k V).hom))
      (add_zero n), ?_⟩
    simp [classTensor, Ext.mapExactFunctor_mk₀, ← Functor.map_comp]
  | @comp_extClass d S hS hP hfin e he ih =>
    intro n m hn h x
    have := hfin
    have := hP
    have := projective_tensorRightFunctor_obj (k := k) S.X₂ V
    have : FiniteDimensional k ((tensorRightFunctor k V).obj S.X₂) :=
      finiteDimensional_tensorObj S.X₂ V
    have := injective_of_projective k ((tensorRightFunctor k V).obj S.X₂)
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨n + d, h.symm⟩
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ _ (hS.map_of_exact (tensorRightFunctor k V)) x
      (Ext.eq_zero_of_injective (I := (tensorRightFunctor k V).obj S.X₂) _) rfl
    obtain ⟨y, rfl⟩ := ih hn (by lia : n + d = j) z
    refine ⟨y, ?_⟩
    rw [classTensor_comp, Ext.mapExactFunctor_extClass, ← hz]
    exact (Ext.comp_assoc (a₁ := n) (a₂ := d) (a₃ := 1) _ _ _ (by lia) rfl (by lia)).symm

omit [FiniteDimensional k H] in
/-- Every class of higher degree factors through a syzygy class. -/
theorem exists_comp_eq (he : IsSyzygyClass k H e) (W : ModuleCat.{u} H) :
    ∀ {j m : ℕ} (h : d + j = m) (x : Ext.{u} (trivialModule k H) W m),
      ∃ z : Ext.{u} Ω W j, e.comp z h = x := by
  induction he with
  | of_iso e =>
    intro j m h x
    obtain rfl : j = m := by simpa using h
    exact ⟨(Ext.mk₀ e.inv).comp x (zero_add j), by simp⟩
  | @comp_extClass d S hS hP hfin e he ih =>
    intro j m h x
    obtain ⟨z, rfl⟩ := ih (by lia : d + (1 + j) = m) x
    obtain ⟨j', hj'⟩ : ∃ j', 1 + j = j' + 1 := ⟨j, add_comm 1 j⟩
    have := hP
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ hS W z
      (by
        have : ∀ {i : ℕ} (_ : i = j + 1) (v : Ext.{u} S.X₂ W i), v = 0 := by
          rintro _ rfl v
          exact v.eq_zero_of_projective
        exact this (add_comm 1 j) _) rfl
    exact ⟨w, by rw [← hw]; exact Ext.comp_assoc _ _ _ rfl rfl (by lia)⟩

/-- There is a syzygy class of every degree. -/
theorem exists_of_degree (d : ℕ) :
    ∃ (Ω : ModuleCat.{u} H) (e : Ext.{u} (trivialModule k H) Ω d), IsSyzygyClass k H e := by
  induction d with
  | zero => exact ⟨_, _, .of_iso (Iso.refl _)⟩
  | succ d ih =>
    obtain ⟨Ω, e, he⟩ := ih
    have := he.finiteDimensional
    obtain ⟨L, P, a, b, w, hS, hP, hfin⟩ := exists_shortExact_projective k Ω
    exact ⟨_, _, .comp_extClass hS hP hfin he⟩

end IsSyzygyClass

/-- `L` is the kernel of a surjection of a syzygy of `k` onto `k` that represents `ψ`. -/
def IsClassKernel (ψ : EvenClass k H) (L : ModuleCat.{u} H) : Prop :=
  ∃ (Ω : ModuleCat.{u} H) (i : L ⟶ Ω) (f : Ω ⟶ trivialModule k H) (w : i ≫ f = 0)
    (_ : (ShortComplex.mk i f w).ShortExact) (e : Ext.{u} (trivialModule k H) Ω ψ.degree),
    IsSyzygyClass k H e ∧ e.comp (Ext.mk₀ f) (add_zero _) = ψ.cls

variable [FiniteDimensional k H]

/-- **Every class of positive even degree has a kernel module.** -/
theorem exists_isClassKernel (ψ : EvenClass k H) (hd : 0 < ψ.degree) :
    ∃ L : ModuleCat.{u} H, IsClassKernel ψ L := by
  obtain ⟨deg, hev, c⟩ := ψ
  obtain ⟨d, rfl⟩ : ∃ d, deg = d + 1 := Nat.exists_eq_succ_of_ne_zero (by simp at hd; lia)
  obtain ⟨Ω, e, he⟩ := IsSyzygyClass.exists_of_degree (k := k) (H := H) d
  have := he.finiteDimensional
  obtain ⟨z, hz⟩ := he.exists_comp_eq (trivialModule k H) rfl c
  obtain ⟨L, P, a, b, w, hS, hP, hfin⟩ := exists_shortExact_projective k Ω
  obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₃ hS (trivialModule k H) z
    (Ext.eq_zero_of_projective _) (add_zero 1)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 g
  let ε : ModuleCat.of H H ⟶ trivialModule k H :=
    ModuleCat.ofHom (X := H) (Y := trivialModule k H) (counitAlgHom k H).augmentationLinearMap
  have hε : Function.Surjective ε.hom := fun c =>
    ⟨algebraMap k H (trivialModuleEquiv k H c),
      (counitAlgHom k H).commutes (trivialModuleEquiv k H c)⟩
  let a' : ModuleCat.of H (L × H) ⟶ ModuleCat.of H (P × H) :=
    ModuleCat.ofHom (LinearMap.prodMap a.hom LinearMap.id)
  let b' : ModuleCat.of H (P × H) ⟶ Ω := ModuleCat.ofHom (b.hom ∘ₗ LinearMap.fst H P H)
  have w' : a' ≫ b' = 0 := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom w) x.1)
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact
  have hS' : (ShortComplex.mk a' b' w').ShortExact := by
    refine ShortComplex.ShortExact.mk' ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      _).2 fun y => ⟨fun hy => ?_, ?_⟩) ((ModuleCat.mono_iff_injective _).2
        (((ModuleCat.mono_iff_injective a).1 hS.mono_f).prodMap Function.injective_id))
      ((ModuleCat.epi_iff_surjective _).2
        (((ModuleCat.epi_iff_surjective b).1 hS.epi_g).comp Prod.fst_surjective))
    · obtain ⟨x, hx⟩ := (hex y.1).1 hy
      exact ⟨(x, y.2), Prod.ext hx rfl⟩
    · rintro ⟨x, rfl⟩
      exact (hex (a.hom x.1)).2 ⟨x.1, rfl⟩
  let f : ModuleCat.of H (L × H) ⟶ trivialModule k H :=
    ModuleCat.ofHom (LinearMap.fst H L H) ≫ g + ModuleCat.ofHom (LinearMap.snd H L H) ≫ ε
  have hf : Function.Surjective f.hom := fun c => by
    obtain ⟨y, hy⟩ := hε c
    refine ⟨(0, y), ?_⟩
    show g.hom 0 + ε.hom y = c
    rw [map_zero, zero_add, hy]
  have hnat := ShortComplex.ShortExact.extClass_naturality hS hS'
    { τ₁ := ModuleCat.ofHom (LinearMap.inl H L H)
      τ₂ := ModuleCat.ofHom (LinearMap.inl H P H)
      τ₃ := 𝟙 Ω
      comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext rfl rfl)
      comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun x => rfl) }
  have : Module.Finite H (ModuleCat.of H H) := inferInstanceAs (Module.Finite H H)
  have : Module.Finite H P := Module.Finite.of_restrictScalars_finite k H P
  have : Module.Finite H (ModuleCat.of H (P × H)) :=
    inferInstanceAs (Module.Finite H (P × H))
  have : Module.Projective H P := (IsProjective.iff_projective P).2 hP
  have hcls : e.comp (hS'.extClass.comp (Ext.mk₀ f) (add_zero 1)) rfl =
      e.comp z (rfl : d + 1 = d + 1) := by
    have hinl : ModuleCat.ofHom (LinearMap.inl H L H) ≫ f = g :=
      ModuleCat.hom_ext (LinearMap.ext fun x => by
        show g.hom x + ε.hom 0 = g.hom x
        rw [map_zero, add_zero])
    rw [Ext.mk₀_id_comp] at hnat
    rw [← hnat, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hinl, hg]
  refine ⟨ModuleCat.of H (LinearMap.ker f.hom), _, ModuleCat.ofHom (LinearMap.ker f.hom).subtype, f,
    ModuleCat.hom_ext f.hom.comp_ker_subtype,
    ShortComplex.ShortExact.mk'
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        (LinearMap.exact_subtype_ker_map f.hom))
      ((ModuleCat.mono_iff_injective _).2 (LinearMap.ker f.hom).subtype_injective)
      ((ModuleCat.epi_iff_surjective _).2 hf),
    e.comp hS'.extClass rfl, ?_, ?_⟩
  · exact .comp_extClass hS' ((IsProjective.iff_projective _).1
      (inferInstanceAs (Module.Projective H (P × H)))) (finiteDimensional_of_finite k _) he
  · rw [← hz, ← hcls]
    exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

namespace IsClassKernel

variable {ψ : EvenClass k H} {L : ModuleCat.{u} H}

omit [FiniteDimensional k H] in
/-- A kernel module is finite-dimensional. -/
theorem finiteDimensional (h : IsClassKernel ψ L) : FiniteDimensional k L := by
  obtain ⟨Ω, i, f, w, hS, e, he, -⟩ := h
  have := he.finiteDimensional
  exact Module.Finite.of_injective (i.hom.restrictScalars k)
    ((ModuleCat.mono_iff_injective i).1 hS.mono_f)

variable {V : ModuleCat.{u} H} [FiniteDimensional k V]

/-- `L ⊗ V` has finite cohomology over classes over which `V` has. -/
theorem isFiniteOver_tensorObj (h : IsClassKernel ψ L) {ι : Type v} [Finite ι]
    {χ : ι → EvenClass k H} (hV : IsFiniteOver χ V) :
    IsFiniteOver χ ((tensorRightFunctor k V).obj L) := by
  obtain ⟨Ω, i, f, w, hS, e, he, -⟩ := h
  exact IsFiniteOver.of_shortExact₁ (hS.map_of_exact (tensorRightFunctor k V))
    (he.isFiniteOver_tensorObj hV) (hV.of_iso (trivialTensorIso k V).symm)

/-- The connecting class into `L ⊗ V` kills the multiples of `ψ` and, in high degrees, nothing
else; there `ψ` maps `Ext(k, L ⊗ V)` into its image. -/
theorem exists_connecting (h : IsClassKernel ψ L) (V : ModuleCat.{u} H) [FiniteDimensional k V] :
    ∃ δ : Ext.{u} V ((tensorRightFunctor k V).obj L) 1,
      (∀ {n m : ℕ} (hm : ψ.degree + n = m) (w : Ext.{u} (trivialModule k H) V n),
        (ψ.cls.comp w hm).comp δ rfl = 0) ∧
      (∀ {m : ℕ}, ψ.degree < m → ∀ x : Ext.{u} (trivialModule k H) V m, x.comp δ rfl = 0 →
        ∃ (n : ℕ) (hn : ψ.degree + n = m) (y : Ext.{u} (trivialModule k H) V n),
          ψ.cls.comp y hn = x) ∧
      ∀ {m : ℕ}, ψ.degree < m →
        ∀ z : Ext.{u} (trivialModule k H) ((tensorRightFunctor k V).obj L) m,
        ∃ (n : ℕ) (hn : n + 1 = ψ.degree + m) (w : Ext.{u} (trivialModule k H) V n),
          w.comp δ hn = ψ.cls.comp z rfl := by
  obtain ⟨Ω, i, f, w, hS, e, he, hψ⟩ := h
  have w' : (tensorRightFunctor k V).map i ≫ (tensorRightFunctor k V).map f = 0 := by
    rw [← Functor.map_comp, w, Functor.map_zero]
  have hT : (ShortComplex.mk _ _ w').ShortExact := hS.map_of_exact (tensorRightFunctor k V)
  have hkey : ∀ {n m : ℕ} (hm : n + ψ.degree = m) (hm' : ψ.degree + n = m)
      (y : Ext.{u} (trivialModule k H) V n),
      ((y.comp (classTensor e V) hm).comp (Ext.mk₀ ((tensorRightFunctor k V).map f))
        (add_zero m)).comp (Ext.mk₀ (trivialTensorIso k V).hom) (add_zero m) =
        ψ.cls.comp y hm' := by
    intro n m hm hm' y
    rw [← comp_classTensor ψ y hm hm', ← hψ, classTensor_comp, Ext.mapExactFunctor_mk₀]
    exact congrArg (fun t => Ext.comp t (Ext.mk₀ (trivialTensorIso k V).hom) (add_zero m))
      (Ext.comp_assoc_of_third_deg_zero _ _ _ _)
  let δ : Ext.{u} V ((tensorRightFunctor k V).obj L) 1 :=
    (Ext.mk₀ (trivialTensorIso k V).inv).comp hT.extClass (zero_add 1)
  refine ⟨δ, fun {n m} hm w => ?_, fun {m} hlt x hx => ?_, fun {m} hlt z => ?_⟩
  · rw [← hkey (by lia) hm w]
    simp only [δ]
    rw [Ext.comp_assoc_of_second_deg_zero _ (Ext.mk₀ (trivialTensorIso k V).hom),
      Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp,
      Ext.comp_assoc_of_second_deg_zero, hT.comp_extClass, Ext.comp_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + ψ.degree := ⟨m - ψ.degree, by lia⟩
    obtain ⟨u, hu⟩ := Ext.covariant_sequence_exact₃ _ hT
      (x.comp (Ext.mk₀ (trivialTensorIso k V).inv) (add_zero _)) rfl
      ((Ext.comp_assoc_of_second_deg_zero _ _ _ _).trans hx)
    obtain ⟨y, rfl⟩ := he.exists_comp_classTensor V (by lia) rfl u
    refine ⟨n, add_comm _ _, y, ?_⟩
    rw [← hkey rfl (add_comm _ _) y, hu, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.inv_hom_id, Ext.comp_mk₀_id]
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + ψ.degree := ⟨m - ψ.degree, by lia⟩
    obtain ⟨y, hy⟩ := he.exists_comp_classTensor V (n := n) (by lia) rfl
      (z.comp (Ext.mk₀ ((tensorRightFunctor k V).map i)) (add_zero _))
    have hzero : ψ.cls.comp y (add_comm ψ.degree n) = 0 := by
      rw [← hkey rfl (add_comm ψ.degree n) y, hy, Ext.comp_assoc_of_third_deg_zero z,
        Ext.mk₀_comp_mk₀, ← Functor.map_comp, w, Functor.map_zero, Ext.mk₀_zero, Ext.comp_zero,
        Ext.zero_comp]
    obtain ⟨j, hj⟩ : ∃ j, j + 1 = ψ.degree + (n + ψ.degree) :=
      ⟨ψ.degree + (n + ψ.degree) - 1, by lia⟩
    obtain ⟨u, hu⟩ := Ext.covariant_sequence_exact₁ _ hT (ψ.cls.comp z rfl)
      (show (ψ.cls.comp z rfl).comp (Ext.mk₀ ((tensorRightFunctor k V).map i)) (add_zero _) = 0 by
        rw [Ext.comp_assoc_of_third_deg_zero, ← hy,
          ← Ext.comp_assoc (a₁ := ψ.degree) (a₂ := n) (a₃ := ψ.degree) (a₁₂ := n + ψ.degree)
            ψ.cls y _ (add_comm ψ.degree n) rfl (by lia), hzero, Ext.zero_comp]) hj
    refine ⟨j, hj, u.comp (Ext.mk₀ (trivialTensorIso k V).hom) (add_zero j), ?_⟩
    simp only [δ]
    rw [← hu, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id,
      Ext.mk₀_id_comp]

/-- **The square of `ψ` kills `Ext(k, L ⊗ V)` in degrees above that of `ψ`.** -/
theorem comp_comp_eq_zero (h : IsClassKernel ψ L) {m m' : ℕ} (hm : ψ.degree < m)
    (z : Ext.{u} (trivialModule k H) ((tensorRightFunctor k V).obj L) m)
    (hm' : ψ.degree + (ψ.degree + m) = m') :
    ψ.cls.comp (ψ.cls.comp z rfl) hm' = 0 := by
  obtain ⟨δ, hkill, -, hlift⟩ := h.exists_connecting V
  obtain ⟨n, hn, w, hw⟩ := hlift hm z
  obtain ⟨q, rfl⟩ : ∃ q, m' = q + 1 := ⟨ψ.degree + n, by lia⟩
  rw [← hw, ← Ext.comp_assoc (a₁ := ψ.degree) (a₂ := n) (a₃ := 1) (a₁₂ := q) (a := q + 1)
    ψ.cls w δ (by lia) hn (by lia)]
  exact hkill _ w

end IsClassKernel

end GarsideBaxter.FiniteGeneration

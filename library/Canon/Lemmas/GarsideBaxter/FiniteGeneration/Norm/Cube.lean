/-
The cube complex as a complex of modules over a bialgebra, and its extension class.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.CubeAction
import Canon.RingTheory.Bialgebra.ExtAlgebra

/-!
# The class of the cube complex

For an augmented module `P → k` of a cocommutative bialgebra `H`, an action of a group `Γ` on a
finite set `I` and a bialgebra map `π : H → kΓ`, the cube complex is an exact complex of
`H`-modules ending in the trivial module; splicing its short exact sequences gives the classes
`cubeClass j` in `Ext^(j+1)(k, Z_j)` with values in the cycles.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Augmented`: an augmented module with a vector of augmentation `1`.
* `GarsideBaxter.FiniteGeneration.cubeObj`: the modules of the complex.
* `GarsideBaxter.FiniteGeneration.cubeClass`: the spliced classes.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open Coalgebra (counit)
open Bialgebra (trivialModule trivialModuleEquiv moduleRep)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

/-- An augmented module: a map to the trivial module and a vector with value `1`. -/
structure Augmented (k H : Type u) [Field k] [Ring H] [Bialgebra k H] where
  /-- The module. -/
  obj : ModuleCat.{u} H
  /-- The augmentation. -/
  aug : obj ⟶ trivialModule k H
  /-- A vector with augmentation `1`. -/
  gen : obj
  /-- The vector has augmentation `1`. -/
  aug_gen : trivialModuleEquiv k H (aug gen) = 1

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- The augmentation as a functional. -/
def Augmented.functional (P : Augmented k H) : P.obj →ₗ[k] k :=
  (trivialModuleEquiv k H).toLinearMap ∘ₗ P.aug.hom.restrictScalars k

/-- The augmentation is invariant. -/
theorem Augmented.functional_smul (P : Augmented k H) (h : H) (v : P.obj) :
    P.functional (moduleRep (k := k) P.obj h v) = counit (R := k) h * P.functional v := by
  show trivialModuleEquiv k H (P.aug (h • v)) = _
  rw [map_smul, Bialgebra.trivialModuleEquiv_smul]
  rfl

variable [Coalgebra.IsCocomm k H] {Γ : Type u} [Group Γ] (I : Type u) [Fintype I] [DecidableEq I]
  [MulAction Γ I] (π : H →ₐc[k] MonoidAlgebra k Γ) (P : Augmented k H)

/-- The carrier of the module of degree `j`. -/
def CubeCarrier (_π : H →ₐc[k] MonoidAlgebra k Γ) (P : Augmented k H) (j : ℕ) : Type u :=
  cubeSub (V := P.obj) I P.functional P.gen j

instance (j : ℕ) : AddCommGroup (CubeCarrier I π P j) :=
  inferInstanceAs (AddCommGroup (cubeSub (V := P.obj) I P.functional P.gen j))

/-- The action on one degree, restricted to the cochains. -/
def cubeSubRep (j : ℕ) :
    H →ₐ[k] Module.End k (cubeSub (V := P.obj) I P.functional P.gen j) :=
  AlgHom.ofLinearMap
    { toFun := fun h => (cubeRep (moduleRep P.obj) I π j h).restrict
        fun _ hx => cubeRep_mem _ π P.functional_smul j h hx
      map_add' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp)
      map_smul' := fun r a => LinearMap.ext fun x => Subtype.ext (by simp) }
    (LinearMap.ext fun x => Subtype.ext (by simp))
    (fun a b => LinearMap.ext fun x => Subtype.ext (by simp))

instance (j : ℕ) : Module H (CubeCarrier I π P j) :=
  Module.compHom (cubeSub (V := P.obj) I P.functional P.gen j) (cubeSubRep I π P j).toRingHom

/-- The module of degree `j` of the cube complex. -/
def cubeObj (j : ℕ) : ModuleCat.{u} H :=
  ModuleCat.of H (CubeCarrier I π P j)

/-- The cochains underlying an element. -/
def cubeVal (j : ℕ) : cubeObj I π P j →ₗ[k] (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, P.obj where
  toFun x := Subtype.val (p := (· ∈ cubeSub (V := P.obj) I P.functional P.gen j)) x
  map_add' _ _ := rfl
  map_smul' r x := by
    show (cubeSubRep I π P j (algebraMap k H r) x).1 = r • _
    rw [AlgHom.commutes]
    rfl

/-- An element is determined by its cochain. -/
theorem cubeVal_injective (j : ℕ) : Function.Injective (cubeVal I π P j) :=
  Subtype.val_injective

/-- The cochain of an element lies in the cochains. -/
theorem cubeVal_mem (j : ℕ) (x : cubeObj I π P j) :
    cubeVal I π P j x ∈ cubeSub (V := P.obj) I P.functional P.gen j :=
  Subtype.prop (p := (· ∈ cubeSub (V := P.obj) I P.functional P.gen j)) x

/-- The action on the cochain of an element. -/
theorem cubeVal_smul (j : ℕ) (h : H) (x : cubeObj I π P j) :
    cubeVal I π P j (h • x) = cubeRep (moduleRep P.obj) I π j h (cubeVal I π P j x) :=
  rfl

/-- An element with a given cochain. -/
def cubeMk (j : ℕ) (x : (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, P.obj)
    (hx : x ∈ cubeSub (V := P.obj) I P.functional P.gen j) : cubeObj I π P j :=
  (⟨x, hx⟩ : cubeSub (V := P.obj) I P.functional P.gen j)

/-- The cochain of `cubeMk`. -/
theorem cubeVal_mk (j : ℕ) (x : (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, P.obj)
    (hx : x ∈ cubeSub (V := P.obj) I P.functional P.gen j) :
    cubeVal I π P j (cubeMk I π P j x hx) = x :=
  rfl

/-- The differential as a map of modules. -/
def cubeMap (j : ℕ) : cubeObj I π P (j + 1) ⟶ cubeObj I π P j :=
  ModuleCat.ofHom (X := CubeCarrier I π P (j + 1)) (Y := CubeCarrier I π P j)
    { toFun := fun x => cubeMk I π P j (cubeD k P.obj I j (cubeVal I π P (j + 1) x))
        (cubeD_mem (cubeVal_mem I π P (j + 1) x))
      map_add' := fun _ _ => cubeVal_injective I π P j (map_add (cubeD k P.obj I j) _ _)
      map_smul' := fun h x => cubeVal_injective I π P j
        (LinearMap.congr_fun (cubeD_cubeRep (moduleRep P.obj) π j h) (cubeVal I π P (j + 1) x)) }

/-- The cochain of a differential. -/
theorem cubeVal_cubeMap (j : ℕ) (x : cubeObj I π P (j + 1)) :
    cubeVal I π P j (cubeMap I π P j x) = cubeD k P.obj I j (cubeVal I π P (j + 1) x) :=
  rfl

/-- The augmentation of the complex. -/
def cubeAug : cubeObj I π P 0 ⟶ trivialModule k H :=
  ModuleCat.ofHom (X := cubeObj I π P 0) (Y := trivialModule k H)
    { toFun := fun x => (trivialModuleEquiv k H).symm
        (augPower I P.functional (cubeVal I π P 0 x fun l => l.elim0))
      map_add' := fun x y => by
        show (trivialModuleEquiv k H).symm (augPower I P.functional
          (cubeVal I π P 0 (x + y) _)) = _
        rw [map_add, AlternatingMap.add_apply, map_add, map_add]
      map_smul' := fun h x => by
        show (trivialModuleEquiv k H).symm (augPower I P.functional
          (cubeVal I π P 0 (h • x) _)) = _
        rw [cubeVal_smul, augPower_cubeRep _ π P.functional_smul]
        refine (trivialModuleEquiv k H).injective ?_
        rw [LinearEquiv.apply_symm_apply, RingHom.id_apply]
        exact ((Bialgebra.trivialModuleEquiv_smul (k := k) h
          ((trivialModuleEquiv k H).symm _)).trans
          (congrArg _ (LinearEquiv.apply_symm_apply _ _))).symm }

/-- The value of the augmentation of the complex. -/
theorem trivialModuleEquiv_cubeAug (x : cubeObj I π P 0) :
    trivialModuleEquiv k H (cubeAug I π P x) =
      augPower I P.functional (cubeVal I π P 0 x fun l => l.elim0) :=
  LinearEquiv.apply_symm_apply _ _

omit [Coalgebra.IsCocomm k H] in
/-- The augmentation of `e`. -/
theorem Augmented.functional_gen : P.functional P.gen = 1 :=
  P.aug_gen

/-- The augmentation of the complex is onto. -/
theorem cubeAug_surjective : Function.Surjective (cubeAug I π P) := fun c => by
  refine ⟨cubeMk I π P 0 (trivialModuleEquiv k H c • AlternatingMap.constOfIsEmpty k (I → k) (Fin 0)
    (PiTensorProduct.tprod k fun _ : I => P.gen)) (mem_cubeSub.2 fun t i => i.elim0),
    (trivialModuleEquiv k H).injective ?_⟩
  rw [trivialModuleEquiv_cubeAug, cubeVal_mk, AlternatingMap.smul_apply,
    AlternatingMap.constOfIsEmpty_apply, Function.const_apply, map_smul, augPower_tprod]
  simp [P.functional_gen]

/-- The module of cycles of degree `j`. -/
def cycles : ℕ → ModuleCat.{u} H
  | 0 => ModuleCat.of H (LinearMap.ker (cubeAug I π P).hom)
  | j + 1 => ModuleCat.of H (LinearMap.ker (cubeMap I π P j).hom)

/-- The inclusion of the cycles. -/
def cyclesInclusion : ∀ j, cycles I π P j ⟶ cubeObj I π P j
  | 0 => ModuleCat.ofHom (LinearMap.ker (cubeAug I π P).hom).subtype
  | j + 1 => ModuleCat.ofHom (LinearMap.ker (cubeMap I π P j).hom).subtype

/-- The inclusion of the cycles is injective. -/
theorem cyclesInclusion_injective : ∀ j, Function.Injective (cyclesInclusion I π P j)
  | 0 => Subtype.val_injective
  | _ + 1 => Subtype.val_injective

/-- The differential with values in the cycles. -/
def cyclesProjection : ∀ j, cubeObj I π P (j + 1) ⟶ cycles I π P j
  | 0 => ModuleCat.ofHom ((cubeMap I π P 0).hom.codRestrict (LinearMap.ker (cubeAug I π P).hom)
      fun x => (trivialModuleEquiv k H).injective (by
        rw [trivialModuleEquiv_cubeAug, cubeVal_cubeMap, map_zero,
          augPower_cubeD P.functional_gen (cubeVal_mem I π P 1 x)]))
  | j + 1 => ModuleCat.ofHom ((cubeMap I π P (j + 1)).hom.codRestrict
      (LinearMap.ker (cubeMap I π P j).hom)
      fun x => cubeVal_injective I π P j (by
        rw [cubeVal_cubeMap, cubeVal_cubeMap, cubeD_cubeD, map_zero]))

/-- The differential with values in the cycles, followed by the inclusion. -/
theorem cyclesInclusion_projection : ∀ j (x : cubeObj I π P (j + 1)),
    cyclesInclusion I π P j (cyclesProjection I π P j x) = cubeMap I π P j x
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Every cycle is a boundary. -/
theorem cyclesProjection_surjective : ∀ j, Function.Surjective (cyclesProjection I π P j)
  | 0 => fun z => by
    have hz : augPower I P.functional
        (cubeVal I π P 0 (cyclesInclusion I π P 0 z) fun l => l.elim0) = 0 := by
      rw [← trivialModuleEquiv_cubeAug]
      exact (congrArg _ (LinearMap.mem_ker.1 z.2)).trans (map_zero _)
    obtain ⟨y, hy, hyz⟩ := exists_cubeD_eq_zero (ε := P.functional) (e := P.gen) P.functional_gen
      (x := cubeVal I π P 0 (cyclesInclusion I π P 0 z)) fun v => by
        rw [show v = fun l => l.elim0 from funext fun l => l.elim0]; exact hz
    exact ⟨cubeMk I π P 1 y hy, cyclesInclusion_injective I π P 0 (cubeVal_injective I π P 0 hyz)⟩
  | j + 1 => fun z => by
    have hz : cubeD k P.obj I j (cubeVal I π P (j + 1) (cyclesInclusion I π P (j + 1) z)) = 0 :=
      (cubeVal_cubeMap I π P j _).symm.trans
        ((congrArg _ (LinearMap.mem_ker.1 z.2)).trans (map_zero _))
    obtain ⟨y, hy, hyz⟩ := exists_cubeD_eq (e := P.gen) P.functional_gen
      (cubeVal_mem I π P (j + 1) _) hz
    exact ⟨cubeMk I π P (j + 2) y hy,
      cyclesInclusion_injective I π P (j + 1) (cubeVal_injective I π P (j + 1) hyz)⟩

/-- The short complex `Z_0 → C_0 → k`. -/
abbrev augSequence : ShortComplex (ModuleCat.{u} H) :=
  ShortComplex.mk (cyclesInclusion I π P 0) (cubeAug I π P)
    (ModuleCat.hom_ext (LinearMap.ext fun z => LinearMap.mem_ker.1 z.2))

/-- The sequence `Z_0 → C_0 → k` is short exact. -/
theorem augSequence_shortExact : (augSequence I π P).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun x =>
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ LinearMap.mem_ker.1 z.2⟩)
    ((ModuleCat.mono_iff_injective _).2 (cyclesInclusion_injective I π P 0))
    ((ModuleCat.epi_iff_surjective _).2 (cubeAug_surjective I π P))

/-- The short complex `Z_(j+1) → C_(j+1) → Z_j`. -/
abbrev cycleSequence (j : ℕ) : ShortComplex (ModuleCat.{u} H) :=
  ShortComplex.mk (cyclesInclusion I π P (j + 1)) (cyclesProjection I π P j)
    (ModuleCat.hom_ext (LinearMap.ext fun z => cyclesInclusion_injective I π P j
      ((cyclesInclusion_projection I π P j _).trans
        ((LinearMap.mem_ker.1 z.2).trans (map_zero (cyclesInclusion I π P j).hom).symm))))

/-- The sequences `Z_(j+1) → C_(j+1) → Z_j` are short exact. -/
theorem cycleSequence_shortExact (j : ℕ) : (cycleSequence I π P j).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun x =>
      ⟨fun hx => ⟨⟨x, ((cyclesInclusion_projection I π P j x).symm.trans
          ((congrArg _ hx).trans (map_zero _)))⟩, rfl⟩,
        fun ⟨z, hz⟩ => hz ▸ LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (cycleSequence I π P j).zero) z⟩)
    ((ModuleCat.mono_iff_injective _).2 (cyclesInclusion_injective I π P (j + 1)))
    ((ModuleCat.epi_iff_surjective _).2 (cyclesProjection_surjective I π P j))

/-- The spliced class of the complex, with values in the cycles of degree `j`. -/
def cubeClass : ∀ j, Ext.{u} (trivialModule k H) (cycles I π P j) (j + 1)
  | 0 => (augSequence_shortExact I π P).extClass
  | j + 1 => (cubeClass j).comp (cycleSequence_shortExact I π P j).extClass rfl

/-- In the top degree the differential is injective. -/
theorem cyclesProjection_injective {j : ℕ} (hj : Fintype.card I = j + 1) :
    Function.Injective (cyclesProjection I π P j) := fun a b hab => by
  refine cubeVal_injective I π P (j + 1) (sub_eq_zero.1 ?_)
  have hd : cubeD k P.obj I j (cubeVal I π P (j + 1) (a - b)) = 0 := by
    rw [← cubeVal_cubeMap, ← cyclesInclusion_projection, map_sub, hab, sub_self, map_zero,
      map_zero]
  obtain ⟨y, -, hy⟩ := exists_cubeD_eq (e := P.gen) P.functional_gen
    (cubeVal_mem I π P (j + 1) _) hd
  rw [eq_zero_of_card_lt (by omega) y, map_zero, map_sub] at hy
  exact hy.symm

/-- The top class: with values in the cochains of degree `card I`. -/
def topClass {j : ℕ} (hj : Fintype.card I = j + 1) :
    Ext.{u} (trivialModule k H) (cubeObj I π P (j + 1)) (j + 1) :=
  (cubeClass I π P j).comp
    (Ext.mk₀ (LinearEquiv.ofBijective (cyclesProjection I π P j).hom
      ⟨cyclesProjection_injective I π P hj, cyclesProjection_surjective I π P j⟩).toModuleIso.inv)
    (add_zero (j + 1))

end GarsideBaxter.FiniteGeneration

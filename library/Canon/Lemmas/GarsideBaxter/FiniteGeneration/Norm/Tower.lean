/-
Iterated tensor products with a module and the spliced classes of an augmentation.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Cube
import Canon.Lemmas.RingTheory.ExtAlgebra.TensorLeftMap

/-!
# The tower of an augmented module

For an augmented module `P → k` with kernel `Ω` the sequences `Ω ⊗ G → P ⊗ G → G` splice to classes
`towerClass j M` in `Ext^j(M, Ω^(⊗ j) ⊗ M)`, natural in `M`.  Classes pushed forward from them
compose by tensoring the functionals.

## Main definitions

* `GarsideBaxter.FiniteGeneration.tower`: the modules `W ⊗ (W ⊗ ⋯ (W ⊗ M))`.
* `GarsideBaxter.FiniteGeneration.towerClass`: the spliced classes.
* `GarsideBaxter.FiniteGeneration.Augmented.pushClass`: the class of a functional.

## Main results

* `GarsideBaxter.FiniteGeneration.Augmented.pushClass_joinFunctional`: products.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open Bialgebra (trivialModule trivialModuleEquiv tensorObj tensorLeftMap tensorMap
  tensorRightFunctor trivialTensorIso)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- The pure tensor in the tensor product of two modules. -/
def tensorTmul (N M : ModuleCat.{u} H) : N →ₗ[k] M →ₗ[k] tensorObj k N M :=
  LinearMap.mk₂ k (fun n m => (n ⊗ₜ[k] m : Bialgebra.TensorCarrier k N M))
    (fun a b m => TensorProduct.add_tmul a b m)
    (fun r a m => by
      refine (TensorProduct.smul_tmul' r a m).symm.trans ?_
      show r • (a ⊗ₜ[k] m) =
        Hopf.tensorRep (Bialgebra.moduleRep N) (Bialgebra.moduleRep M) (algebraMap k H r)
          (a ⊗ₜ[k] m)
      rw [Bialgebra.tensorRep_algebraMap]
      rfl)
    (fun n a b => TensorProduct.tmul_add n a b)
    (fun r n m => by
      refine (TensorProduct.tmul_smul r n m).trans ?_
      show r • (n ⊗ₜ[k] m) =
        Hopf.tensorRep (Bialgebra.moduleRep N) (Bialgebra.moduleRep M) (algebraMap k H r)
          (n ⊗ₜ[k] m)
      rw [Bialgebra.tensorRep_algebraMap]
      rfl)

/-- The isomorphism `k ⊗ M ≅ M`, between objects written as tensor products. -/
def trivialTensor (M : ModuleCat.{u} H) : tensorObj k (trivialModule k H) M ≅ M :=
  trivialTensorIso k M

/-- A map of the right factor on a pure tensor. -/
theorem tensorLeftMap_tmul (N : ModuleCat.{u} H) {M M' : ModuleCat.{u} H} (g : M ⟶ M') (n : N)
    (m : M) : tensorLeftMap k N g (tensorTmul N M n m) = tensorTmul N M' n (g m) :=
  LinearMap.lTensor_tmul (R := k) N (g.hom.restrictScalars k) n m

/-- A map of the left factor on a pure tensor. -/
theorem tensorMap_tmul {N N' : ModuleCat.{u} H} (f : N ⟶ N') (M : ModuleCat.{u} H) (n : N)
    (m : M) : tensorMap (k := k) f M (tensorTmul N M n m) = tensorTmul N' M (f n) m :=
  LinearMap.rTensor_tmul (R := k) M (f.hom.restrictScalars k) m n

/-- A pure tensor with the trivial module. -/
theorem trivialTensor_tmul (M : ModuleCat.{u} H) (c : trivialModule k H) (m : M) :
    (trivialTensor M).hom (tensorTmul (trivialModule k H) M c m) =
      trivialModuleEquiv k H c • m :=
  (congrArg (TensorProduct.lid k M) (TensorProduct.congr_tmul _ _ c m)).trans
    (TensorProduct.lid_tmul _ _)

/-- Tensoring twice from the left. -/
theorem tensorLeftMap_comp (N : ModuleCat.{u} H) {M M' M'' : ModuleCat.{u} H} (g : M ⟶ M')
    (g' : M' ⟶ M'') :
    tensorLeftMap k N (g ≫ g') = tensorLeftMap k N g ≫ tensorLeftMap k N g' :=
  ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun
    (LinearMap.lTensor_comp (R := k) N (g'.hom.restrictScalars k) (g.hom.restrictScalars k)) x)

variable (k) in
/-- The tower `W ⊗ (W ⊗ ⋯ (W ⊗ M))` with `j` factors `W`. -/
def tower (W M : ModuleCat.{u} H) : ℕ → ModuleCat.{u} H
  | 0 => M
  | j + 1 => tensorObj k W (tower W M j)

variable (k) in
/-- A map of the bottom of a tower. -/
def towerMap (W : ModuleCat.{u} H) {M M' : ModuleCat.{u} H} (g : M ⟶ M') :
    ∀ j, tower k W M j ⟶ tower k W M' j
  | 0 => g
  | j + 1 => tensorLeftMap k W (towerMap W g j)

variable (k) in
/-- A tower on a tower is the tower of the sum. -/
def towerJoin (W M : ModuleCat.{u} H) (a : ℕ) :
    ∀ b, tower k W (tower k W M a) b ⟶ tower k W M (a + b)
  | 0 => 𝟙 _
  | b + 1 => tensorLeftMap k W (towerJoin W M a b)

variable (k) in
/-- The inverse of `towerJoin`. -/
def towerSplit (W M : ModuleCat.{u} H) (a : ℕ) :
    ∀ b, tower k W M (a + b) ⟶ tower k W (tower k W M a) b
  | 0 => 𝟙 _
  | b + 1 => tensorLeftMap k W (towerSplit W M a b)

/-- Joining and splitting. -/
theorem towerJoin_split (W M : ModuleCat.{u} H) (a : ℕ) :
    ∀ b, towerJoin k W M a b ≫ towerSplit k W M a b = 𝟙 _
  | 0 => Category.comp_id _
  | b + 1 => by
    show tensorLeftMap k W _ ≫ tensorLeftMap k W _ = _
    rw [← tensorLeftMap_comp, towerJoin_split W M a b]
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      LinearMap.congr_fun (LinearMap.lTensor_id (R := k) W _) x)

variable (k) in
/-- The iterated pure tensor over an element of the bottom. -/
def pureOver (W M : ModuleCat.{u} H) : ∀ j, (Fin j → W) → (M →ₗ[k] tower k W M j)
  | 0, _ => LinearMap.id
  | j + 1, p => (tensorTmul W (tower k W M j) (p (Fin.last j))).comp
      (pureOver W M j (p ∘ Fin.castSucc))

/-- A map of the bottom on an iterated pure tensor. -/
theorem towerMap_pureOver (W : ModuleCat.{u} H) {M M' : ModuleCat.{u} H} (g : M ⟶ M') :
    ∀ (j : ℕ) (p : Fin j → W) (m : M),
      towerMap k W g j (pureOver k W M j p m) = pureOver k W M' j p (g m)
  | 0, _, _ => rfl
  | j + 1, _, m => (tensorLeftMap_tmul W (towerMap k W g j) _ _).trans
      (congrArg _ (towerMap_pureOver W g j _ m))

/-- Splitting an iterated pure tensor. -/
theorem towerSplit_pureOver (W M : ModuleCat.{u} H) (a : ℕ) :
    ∀ (b : ℕ) (p : Fin (a + b) → W) (m : M),
      towerSplit k W M a b (pureOver k W M (a + b) p m) =
        pureOver k W (tower k W M a) b (fun i => p (Fin.natAdd a i))
          (pureOver k W M a (fun i => p (Fin.castAdd b i)) m)
  | 0, _, _ => rfl
  | b + 1, p, m => (tensorLeftMap_tmul W (towerSplit k W M a b) _ _).trans
      (congrArg _ (towerSplit_pureOver W M a b (p ∘ Fin.castSucc) m))

namespace Augmented

variable (P : Augmented k H)

/-- The kernel of the augmentation. -/
def omega : ModuleCat.{u} H :=
  ModuleCat.of H (LinearMap.ker P.aug.hom)

/-- The inclusion of the kernel. -/
def omegaInclusion : P.omega ⟶ P.obj :=
  ModuleCat.ofHom (LinearMap.ker P.aug.hom).subtype

/-- The augmentation is onto. -/
theorem aug_surjective : Function.Surjective P.aug := fun c =>
  ⟨trivialModuleEquiv k H c • P.gen, by
    refine (trivialModuleEquiv k H).injective ?_
    show trivialModuleEquiv k H (P.aug.hom (algebraMap k H (trivialModuleEquiv k H c) • P.gen)) = _
    rw [map_smul, Bialgebra.trivialModuleEquiv_smul, Bialgebra.counit_algebraMap]
    exact (congrArg _ P.aug_gen).trans (mul_one _)⟩

/-- The sequence `Ω → P → k`. -/
abbrev omegaSequence : ShortComplex (ModuleCat.{u} H) :=
  ShortComplex.mk P.omegaInclusion P.aug
    (ModuleCat.hom_ext (LinearMap.ext fun z => LinearMap.mem_ker.1 z.2))

/-- The sequence `Ω → P → k` is short exact. -/
theorem omegaSequence_shortExact : P.omegaSequence.ShortExact :=
  ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun x =>
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ LinearMap.mem_ker.1 z.2⟩)
    ((ModuleCat.mono_iff_injective _).2 Subtype.val_injective)
    ((ModuleCat.epi_iff_surjective _).2 P.aug_surjective)

/-- The sequence `Ω ⊗ G → P ⊗ G → G`. -/
abbrev stepSequence (G : ModuleCat.{u} H) : ShortComplex (ModuleCat.{u} H) :=
  ShortComplex.mk (X₁ := tensorObj k P.omega G) (X₂ := tensorObj k P.obj G) (X₃ := G)
    (tensorMap P.omegaInclusion G) (tensorMap P.aug G ≫ (trivialTensor G).hom)
    (by
      rw [← Category.assoc]
      have h := (tensorRightFunctor k G).congr_map P.omegaSequence.zero
      rw [Functor.map_comp, Functor.map_zero] at h
      exact (congrArg (· ≫ (trivialTensor G).hom) h).trans Limits.zero_comp)

/-- The sequence `Ω ⊗ G → P ⊗ G → G` is short exact. -/
theorem stepSequence_shortExact (G : ModuleCat.{u} H) : (P.stepSequence G).ShortExact :=
  ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := P.omegaSequence.map (tensorRightFunctor k G)) (Iso.refl _)
      (Iso.refl _) (trivialTensor G) (by simp; rfl) (by simp; rfl))
    (P.omegaSequence_shortExact.map_of_exact (tensorRightFunctor k G))

/-- The class of one step is natural. -/
theorem stepClass_naturality {G G' : ModuleCat.{u} H} (g : G ⟶ G') :
    (P.stepSequence_shortExact G).extClass.comp (Ext.mk₀ (tensorLeftMap k P.omega g))
        (add_zero 1) =
      (Ext.mk₀ g).comp (P.stepSequence_shortExact G').extClass (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality (P.stepSequence_shortExact G)
    (P.stepSequence_shortExact G')
    { τ₁ := tensorLeftMap k P.omega g
      τ₂ := tensorLeftMap k P.obj g
      τ₃ := g
      comm₁₂ := (Bialgebra.tensorLeftNatTrans k g).naturality P.omegaInclusion |>.symm
      comm₂₃ := by
        show tensorLeftMap k P.obj g ≫ tensorMap P.aug G' ≫ _ =
          (tensorMap P.aug G ≫ _) ≫ g
        rw [Category.assoc, show (trivialTensor G).hom ≫ g = tensorLeftMap k (trivialModule k H) g ≫
          (trivialTensor G').hom from
            (Bialgebra.tensorLeftMap_comp_trivialTensorIso g).symm, ← Category.assoc,
          ← Category.assoc]
        exact congrArg (· ≫ (trivialTensor G').hom)
          ((Bialgebra.tensorLeftNatTrans k g).naturality P.aug).symm }

/-- The spliced class with values in the tower. -/
def towerClass (M : ModuleCat.{u} H) : ∀ j, Ext.{u} M (tower k P.omega M j) j
  | 0 => Ext.mk₀ (𝟙 M)
  | j + 1 => (towerClass M j).comp (P.stepSequence_shortExact (tower k P.omega M j)).extClass rfl

/-- The spliced class is natural in the bottom. -/
theorem towerClass_naturality {M M' : ModuleCat.{u} H} (g : M ⟶ M') :
    ∀ j, (P.towerClass M j).comp (Ext.mk₀ (towerMap k P.omega g j)) (add_zero j) =
      (Ext.mk₀ g).comp (P.towerClass M' j) (zero_add j)
  | 0 => by simp [towerClass, towerMap]; exact (Ext.mk₀_id_comp _).trans (Ext.comp_mk₀_id _).symm
  | j + 1 => by
    show ((P.towerClass M j).comp _ rfl).comp (Ext.mk₀ (tensorLeftMap k P.omega _)) _ = _
    rw [Ext.comp_assoc_of_third_deg_zero]
    rw [stepClass_naturality]
    rw [← Ext.comp_assoc_of_second_deg_zero, towerClass_naturality g j,
      Ext.comp_assoc _ _ _ (zero_add j) rfl (by lia)]
    rfl

/-- The spliced class of a sum is the composite. -/
theorem towerClass_add (M : ModuleCat.{u} H) (a : ℕ) :
    ∀ b, ((P.towerClass M a).comp (P.towerClass (tower k P.omega M a) b) rfl).comp
      (Ext.mk₀ (towerJoin k P.omega M a b)) (add_zero (a + b)) = P.towerClass M (a + b)
  | 0 => by
    show ((P.towerClass M a).comp (Ext.mk₀ (𝟙 _)) _).comp (Ext.mk₀ (𝟙 _)) _ = _
    rw [Ext.comp_mk₀_id, Ext.comp_mk₀_id]
    rfl
  | b + 1 => by
    show ((P.towerClass M a).comp ((P.towerClass _ b).comp _ rfl) _).comp
      (Ext.mk₀ (tensorLeftMap k P.omega _)) _ = _
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero]
    rw [stepClass_naturality]
    rw [← Ext.comp_assoc_of_second_deg_zero,
      ← Ext.comp_assoc (a₁₂ := a + b) (a₂₃ := b + 1) _ _ _ rfl rfl (by lia),
      ← Ext.comp_assoc_of_third_deg_zero, towerClass_add M a b]
    rfl

/-- The class of a functional on the tower over the trivial module. -/
def pushClass {j : ℕ} (f : tower k P.omega (trivialModule k H) j ⟶ trivialModule k H) :
    Ext.{u} (trivialModule k H) (trivialModule k H) j :=
  (P.towerClass (trivialModule k H) j).comp (Ext.mk₀ f) (add_zero j)

/-- The tensor product of two functionals. -/
def joinFunctional {a b : ℕ} (f : tower k P.omega (trivialModule k H) a ⟶ trivialModule k H)
    (f' : tower k P.omega (trivialModule k H) b ⟶ trivialModule k H) :
    tower k P.omega (trivialModule k H) (a + b) ⟶ trivialModule k H :=
  towerSplit k P.omega (trivialModule k H) a b ≫ towerMap k P.omega f b ≫ f'

/-- The class of a tensor product is the product of the classes. -/
theorem pushClass_joinFunctional {a b : ℕ}
    (f : tower k P.omega (trivialModule k H) a ⟶ trivialModule k H)
    (f' : tower k P.omega (trivialModule k H) b ⟶ trivialModule k H) :
    P.pushClass (P.joinFunctional f f') = (P.pushClass f).comp (P.pushClass f') rfl := by
  rw [pushClass, joinFunctional, ← P.towerClass_add, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, ← Category.assoc, towerJoin_split, Category.id_comp,
    Ext.comp_assoc_of_third_deg_zero, ← Ext.mk₀_comp_mk₀]
  rw [← Ext.comp_assoc_of_third_deg_zero (P.towerClass _ b) (Ext.mk₀ (towerMap k P.omega f b))
      (Ext.mk₀ f'),
    towerClass_naturality, Ext.comp_assoc_of_third_deg_zero]
  exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

/-- A tensor product of functionals on a pure tensor. -/
theorem joinFunctional_pureOver {a b : ℕ}
    (f : tower k P.omega (trivialModule k H) a ⟶ trivialModule k H)
    (f' : tower k P.omega (trivialModule k H) b ⟶ trivialModule k H)
    (p : Fin (a + b) → P.omega) :
    trivialModuleEquiv k H (P.joinFunctional f f'
        (pureOver k P.omega (trivialModule k H) (a + b) p ((trivialModuleEquiv k H).symm 1))) =
      trivialModuleEquiv k H (f (pureOver k P.omega (trivialModule k H) a
          (fun i => p (Fin.castAdd b i)) ((trivialModuleEquiv k H).symm 1))) *
        trivialModuleEquiv k H (f' (pureOver k P.omega (trivialModule k H) b
          (fun i => p (Fin.natAdd a i)) ((trivialModuleEquiv k H).symm 1))) := by
  show trivialModuleEquiv k H (f' (towerMap k P.omega f b (towerSplit k P.omega _ a b _))) = _
  rw [towerSplit_pureOver, towerMap_pureOver]
  generalize f _ = c
  obtain ⟨r, rfl⟩ := (trivialModuleEquiv k H).symm.surjective c
  conv_lhs => rw [show r = r • (1 : k) from (mul_one r).symm, map_smul, map_smul]
  show trivialModuleEquiv k H (f'.hom.restrictScalars k (r • _)) = _
  rw [map_smul, map_smul, LinearEquiv.apply_symm_apply]
  rfl

end Augmented

end GarsideBaxter.FiniteGeneration

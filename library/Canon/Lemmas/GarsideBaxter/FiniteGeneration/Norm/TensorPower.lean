/-
The diagonal action of a cocommutative bialgebra on a tensor power over a finite set.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Convolution products of commuting homomorphisms and the diagonal action

For a cocommutative bialgebra `C` and finitely many algebra homomorphisms `C → A` with commuting
images, the convolution product is again an algebra homomorphism, and it does not depend on an
order.  With the actions on the factors of a tensor power it gives the diagonal action, which
commutes with every permutation of the factors.

## Main definitions

* `GarsideBaxter.FiniteGeneration.convFamily`: the convolution product of a commuting family.
* `GarsideBaxter.FiniteGeneration.diagonalRep`: the diagonal action on a tensor power.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra WithConv

namespace GarsideBaxter.FiniteGeneration

variable {k C A B ι κ : Type*} [CommRing k] [Ring C] [Bialgebra k C] [Ring A] [Algebra k A]
  [Ring B] [Algebra k B]

/-- The convolution product of two homomorphisms with commuting images. -/
def convPair (φ ψ : C →ₐ[k] A) (h : ∀ a b, Commute (φ a) (ψ b)) : C →ₐ[k] A :=
  (Algebra.TensorProduct.lift φ ψ h).comp (Bialgebra.comulAlgHom k C)

/-- The linear map of the convolution product is the convolution product of the linear maps. -/
theorem toConv_convPair (φ ψ : C →ₐ[k] A) (h : ∀ a b, Commute (φ a) (ψ b)) :
    toConv (convPair φ ψ h).toLinearMap = toConv φ.toLinearMap * toConv ψ.toLinearMap := by
  refine WithConv.ext ?_
  refine LinearMap.ext fun c => ?_
  show Algebra.TensorProduct.lift φ ψ h (comul (R := k) c) =
    LinearMap.mul' k A (TensorProduct.map φ.toLinearMap ψ.toLinearMap (comul c))
  induction comul (R := k) c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- A map commuting with the values of two linear maps commutes with the values of their
convolution product. -/
theorem commute_convMul {f g : WithConv (C →ₗ[k] A)} {y : A} (hf : ∀ c, Commute y (f c))
    (hg : ∀ c, Commute y (g c)) (c : C) : Commute y ((f * g) c) := by
  rw [LinearMap.convMul_apply]
  induction comul (R := k) c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simpa using (hf a).mul_right (hg b)
  | add x z hx hz => rw [map_add, map_add]; exact hx.add_right hz

variable (φ : ι → (C →ₐ[k] A))

/-- Homomorphisms with commuting images commute for the convolution product of a cocommutative
coalgebra. -/
theorem commute_toConv [IsCocomm k C] {f g : C →ₐ[k] A} (h : ∀ a b, Commute (f a) (g b)) :
    Commute (toConv f.toLinearMap) (toConv g.toLinearMap) := by
  refine WithConv.ext (LinearMap.ext fun c => ?_)
  show LinearMap.mul' k A (TensorProduct.map f.toLinearMap g.toLinearMap (comul c)) =
    LinearMap.mul' k A (TensorProduct.map g.toLinearMap f.toLinearMap (comul c))
  conv_rhs => rw [← Coalgebra.comm_comul k c]
  induction comul (R := k) c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simpa using (h a b).eq
  | add x z hx hz => simp [hx, hz]

/-- A family of homomorphisms has commuting images. -/
def CommutingFamily : Prop :=
  ∀ i j, i ≠ j → ∀ a b, Commute (φ i a) (φ j b)

variable {φ} [IsCocomm k C]

/-- The members of a commuting family commute for the convolution product. -/
theorem CommutingFamily.pairwise (hφ : CommutingFamily φ) (s : Finset ι) :
    (s : Set ι).Pairwise (Function.onFun Commute fun i => toConv (φ i).toLinearMap) :=
  fun i _ j _ hij => commute_toConv (hφ i j hij)

/-- The convolution product over a finite set of a commuting family is multiplicative, and its
values commute with whatever commutes with all values of the members. -/
theorem CommutingFamily.exists_algHom (hφ : CommutingFamily φ) [DecidableEq ι] (s : Finset ι) :
    ∃ ψ : C →ₐ[k] A,
      toConv ψ.toLinearMap = s.noncommProd (fun i => toConv (φ i).toLinearMap) (hφ.pairwise s) ∧
        ∀ y : A, (∀ i ∈ s, ∀ c, Commute y (φ i c)) → ∀ c, Commute y (ψ c) := by
  induction s using Finset.induction with
  | empty =>
    exact ⟨(Algebra.ofId k A).comp (Bialgebra.counitAlgHom k C),
      WithConv.ext (LinearMap.ext fun c => rfl),
      fun y _ c => (Algebra.commutes _ y).symm⟩
  | insert a s ha ih =>
    obtain ⟨ψ, hψ, hy⟩ := ih
    have hcomm : ∀ x c, Commute (φ a x) (ψ c) := fun x =>
      hy _ fun i hi c => hφ a i (fun h => ha (h ▸ hi)) x c
    refine ⟨convPair (φ a) ψ hcomm, ?_, fun y hyy c => ?_⟩
    · rw [toConv_convPair, hψ, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    · have := commute_convMul (f := toConv (φ a).toLinearMap) (g := toConv ψ.toLinearMap)
        (hyy a (Finset.mem_insert_self a s))
        (hy y fun i hi => hyy i (Finset.mem_insert_of_mem hi)) c
      rwa [← toConv_convPair _ _ hcomm] at this

/-- The convolution product over a finite set of a commuting family of homomorphisms. -/
def convFamily [DecidableEq ι] (hφ : CommutingFamily φ) (s : Finset ι) : C →ₐ[k] A :=
  (hφ.exists_algHom s).choose

/-- The convolution product as a product in the convolution ring. -/
theorem toConv_convFamily [DecidableEq ι] (hφ : CommutingFamily φ) (s : Finset ι) :
    toConv (convFamily hφ s).toLinearMap =
      s.noncommProd (fun i => toConv (φ i).toLinearMap) (hφ.pairwise s) :=
  (hφ.exists_algHom s).choose_spec.1

/-- What commutes with all members commutes with the convolution product. -/
theorem commute_convFamily [DecidableEq ι] (hφ : CommutingFamily φ) (s : Finset ι) {y : A}
    (hy : ∀ i ∈ s, ∀ c, Commute y (φ i c)) (c : C) : Commute y (convFamily hφ s c) :=
  (hφ.exists_algHom s).choose_spec.2 y hy c

omit [IsCocomm k C] in
/-- Equal products in the convolution ring come from equal homomorphisms. -/
theorem toConv_toLinearMap_injective {f g : C →ₐ[k] A}
    (h : toConv f.toLinearMap = toConv g.toLinearMap) : f = g :=
  AlgHom.toLinearMap_injective (WithConv.toConv_injective h)

omit [IsCocomm k C] in
/-- The values of a product lie in every subalgebra containing the values of the factors. -/
theorem convPair_mem (S : Subalgebra k A) {φ ψ : C →ₐ[k] A} (h : ∀ a b, Commute (φ a) (ψ b))
    (hφ : ∀ c, φ c ∈ S) (hψ : ∀ c, ψ c ∈ S) (c : C) : convPair φ ψ h c ∈ S := by
  rw [convPair, AlgHom.comp_apply]
  induction Bialgebra.comulAlgHom k C c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simpa using mul_mem (hφ a) (hψ b)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The empty product is the counit. -/
theorem convFamily_empty [DecidableEq ι] (hφ : CommutingFamily φ) :
    convFamily hφ ∅ = (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k C) := by
  refine toConv_toLinearMap_injective ?_
  rw [toConv_convFamily, Finset.noncommProd_empty]
  rfl

/-- Splitting off one member. -/
theorem convFamily_insert [DecidableEq ι] (hφ : CommutingFamily φ) {a : ι} {s : Finset ι}
    (ha : a ∉ s) :
    convFamily hφ (insert a s) = convPair (φ a) (convFamily hφ s) (fun x =>
      commute_convFamily hφ s fun i hi c => hφ a i (fun h => ha (h ▸ hi)) x c) := by
  refine toConv_toLinearMap_injective ?_
  rw [toConv_convFamily, toConv_convPair, toConv_convFamily,
    Finset.noncommProd_insert_of_notMem _ _ _ _ ha]

/-- An intertwiner of two commuting families, possibly renumbered, intertwines their products. -/
theorem map_convFamily [DecidableEq ι] [DecidableEq κ] (hφ : CommutingFamily φ)
    {χ : κ → (C →ₐ[k] B)} (hχ : CommutingFamily χ) (e : ι ↪ κ) (g : A →ₐ[k] B)
    (h : ∀ i, g.comp (φ i) = χ (e i)) (s : Finset ι) :
    g.comp (convFamily hφ s) = convFamily hχ (s.map e) := by
  induction s using Finset.induction with
  | empty => rw [Finset.map_empty, convFamily_empty, convFamily_empty]; ext; simp
  | insert a s ha ih =>
    refine toConv_toLinearMap_injective ?_
    rw [Finset.map_insert, convFamily_insert hφ ha,
      convFamily_insert hχ (by simpa using ha), toConv_convPair, ← ih, ← h, AlgHom.comp_toLinearMap,
      AlgHom.comp_toLinearMap, AlgHom.comp_toLinearMap]
    refine congrArg toConv ?_ |>.trans (WithConv.toConv_ofConv _)
    exact (congrArg (g.toLinearMap.comp ·)
      (congrArg WithConv.ofConv (toConv_convPair _ _ _))).trans
        (LinearMap.algHom_comp_convMul_distrib g _ _)

/-- The values of a product over a finite set lie in every subalgebra containing the values of
the members. -/
theorem convFamily_mem [DecidableEq ι] (hφ : CommutingFamily φ) (S : Subalgebra k A) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ c, φ i c ∈ S) (c : C) : convFamily hφ s c ∈ S := by
  induction s using Finset.induction generalizing c with
  | empty => rw [convFamily_empty]; exact S.algebraMap_mem _
  | insert a s ha ih =>
    rw [convFamily_insert hφ ha]
    exact convPair_mem S _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) c

/-- The pairs of endomorphisms intertwined by a linear map. -/
def intertwined {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (L : V →ₗ[k] W) : Subalgebra k (Module.End k V × Module.End k W) where
  carrier := {f | L ∘ₗ f.1 = f.2 ∘ₗ L}
  one_mem' := rfl
  mul_mem' {f g} hf hg := LinearMap.ext fun v => by
    show L (f.1 (g.1 v)) = f.2 (g.2 (L v))
    rw [← LinearMap.comp_apply, hf, LinearMap.comp_apply, ← LinearMap.comp_apply L, hg]
    rfl
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    show L ∘ₗ (f.1 + g.1) = (f.2 + g.2) ∘ₗ L
    rw [LinearMap.comp_add, LinearMap.add_comp, hf, hg]
  algebraMap_mem' r := LinearMap.ext fun v => by simp [Algebra.algebraMap_eq_smul_one]

/-- A linear map intertwining two commuting families intertwines their products. -/
theorem comp_convFamily {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [DecidableEq ι] {f : ι → (C →ₐ[k] Module.End k V)} {g : ι → (C →ₐ[k] Module.End k W)}
    (hf : CommutingFamily f) (hg : CommutingFamily g) (L : V →ₗ[k] W) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ c, L ∘ₗ f i c = g i c ∘ₗ L) (c : C) :
    L ∘ₗ convFamily hf s c = convFamily hg s c ∘ₗ L := by
  have hfg : CommutingFamily fun i => (f i).prod (g i) := fun i j hij a b =>
    Prod.ext (hf i j hij a b) (hg i j hij a b)
  have h₁ := map_convFamily hfg hf (Function.Embedding.refl ι) (AlgHom.fst k _ _)
    (fun i => rfl) s
  have h₂ := map_convFamily hfg hg (Function.Embedding.refl ι) (AlgHom.snd k _ _)
    (fun i => rfl) s
  rw [Finset.map_refl] at h₁ h₂
  rw [← DFunLike.congr_fun h₁ c, ← DFunLike.congr_fun h₂ c]
  exact convFamily_mem hfg (intertwined L) s h c

section TensorPower

variable (k) (ι) (V : Type*) [AddCommGroup V] [Module k V] [DecidableEq ι]

/-- An endomorphism acting on the factor `i` of a tensor power. -/
def factorHom (i : ι) : Module.End k V →ₐ[k] Module.End k (⨂[k] _ : ι, V) :=
  AlgHom.ofLinearMap
    ((PiTensorProduct.mapMultilinear k (fun _ : ι => V) (fun _ : ι => V)).toLinearMap
      (fun _ => LinearMap.id) i)
    (by
      simp [MultilinearMap.toLinearMap, PiTensorProduct.mapMultilinear_apply]
      exact (congrArg PiTensorProduct.map (Function.update_eq_self i _)).trans
        PiTensorProduct.map_id)
    (fun f g => by
      simp only [MultilinearMap.toLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        PiTensorProduct.mapMultilinear_apply, Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj])

variable {k ι V}

/-- The action on one factor of a pure tensor. -/
theorem factorHom_tprod (i : ι) (f : Module.End k V) (p : ι → V) :
    factorHom k ι V i f (PiTensorProduct.tprod k p) =
      PiTensorProduct.tprod k (Function.update p i (f (p i))) := by
  simp only [factorHom, AlgHom.ofLinearMap_apply, MultilinearMap.toLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk, PiTensorProduct.mapMultilinear_apply, PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Different factors commute. -/
theorem commute_factorHom {i j : ι} (hij : i ≠ j) (f g : Module.End k V) :
    Commute (factorHom k ι V i f) (factorHom k ι V j g) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, factorHom_tprod]
  rw [Function.update_of_ne hij, Function.update_of_ne hij.symm, Function.update_comm hij]

variable (ρ : C →ₐ[k] Module.End k V)

omit [IsCocomm k C] in
/-- The actions of a bialgebra on the factors of a tensor power commute. -/
theorem commutingFamily_factor :
    CommutingFamily fun i : ι => (factorHom k ι V i).comp ρ :=
  fun _ _ hij a b => commute_factorHom hij (ρ a) (ρ b)

variable (ι)

/-- The diagonal action on a tensor power. -/
def diagonalRep [Fintype ι] : C →ₐ[k] Module.End k (⨂[k] _ : ι, V) :=
  convFamily (commutingFamily_factor (ι := ι) ρ) Finset.univ

end TensorPower

end GarsideBaxter.FiniteGeneration

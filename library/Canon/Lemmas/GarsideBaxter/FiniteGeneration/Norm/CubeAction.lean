/-
The diagonal action twisted by a permutation action on the cube complex.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.CubeComplex
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# The action of a bialgebra on the cube complex

Let `ρ` be a representation of a cocommutative bialgebra `C` on `V`, with an invariant functional
`ε`, let a group `Γ` act on `I`, and let `π : C → kΓ` be a bialgebra map.  The diagonal action and
the permutation of the indices through `π` commute, so their convolution product is a
representation on every degree of the cube complex; the differential and the augmentation are
equivariant and the cochains form subrepresentations.

## Main definitions

* `GarsideBaxter.FiniteGeneration.cubeRep`: the representation.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra (counit comul)

namespace GarsideBaxter.FiniteGeneration

variable {k C V : Type*} [Field k] [Ring C] [Bialgebra k C] [AddCommGroup V]
  [Module k V] (ρ : C →ₐ[k] Module.End k V) {I : Type*} [DecidableEq I]
  {Γ : Type*} [Group Γ] [MulAction Γ I] {ε : V →ₗ[k] k} {e : V}

omit [DecidableEq I] in
variable (k V I) in
/-- An endomorphism of the tensor power acting on the values of alternating maps. -/
def altHom (j : ℕ) : Module.End k (⨂[k] _ : I, V) →ₐ[k]
    Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) :=
  AlgHom.ofLinearMap
    { toFun := fun f =>
        { toFun := fun x => f.compAlternatingMap x
          map_add' := fun x y => AlternatingMap.ext fun v => map_add f (x v) (y v)
          map_smul' := fun r x => AlternatingMap.ext fun v => map_smul f r (x v) }
      map_add' := fun _ _ => LinearMap.ext fun _ => AlternatingMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => AlternatingMap.ext fun _ => rfl }
    (LinearMap.ext fun _ => AlternatingMap.ext fun _ => rfl)
    (fun _ _ => LinearMap.ext fun _ => AlternatingMap.ext fun _ => rfl)

variable (k V I) in
/-- The permutation of the factors by a group element. -/
def permPower (γ : Γ) : Module.End k (⨂[k] _ : I, V) :=
  (PiTensorProduct.reindex k (fun _ : I => V) (MulAction.toPerm γ)).toLinearMap

omit [DecidableEq I] in
/-- The permuted pure tensor. -/
theorem permPower_tprod (γ : Γ) (p : I → V) :
    permPower k V I γ (PiTensorProduct.tprod k p) =
      PiTensorProduct.tprod k fun i => p (γ⁻¹ • i) :=
  PiTensorProduct.reindex_tprod _ _

omit [DecidableEq I] in
/-- Permutations compose. -/
theorem permPower_mul (γ δ : Γ) :
    permPower k V I γ * permPower k V I δ = permPower k V I (γ * δ) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
  simp [permPower_tprod, Module.End.mul_apply, mul_smul]

omit [DecidableEq I] in
/-- The neutral element permutes nothing. -/
theorem permPower_one : permPower k V I (1 : Γ) = 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
  simp [permPower_tprod]

/-- A permutation moves the action on a factor to the permuted factor. -/
theorem permPower_mul_factorHom (γ : Γ) (g : I) (f : Module.End k V) :
    permPower k V I γ * factorHom k I V g f =
      factorHom k I V (γ • g) f * permPower k V I γ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, factorHom_tprod,
    permPower_tprod]
  congr 1
  funext i
  rcases eq_or_ne i (γ • g) with rfl | hi
  · simp
  · rw [Function.update_of_ne hi,
      Function.update_of_ne (fun h => hi (by rw [← h, smul_inv_smul]))]

omit [DecidableEq I] in
variable (k V I) in
/-- A group element on alternating maps with values in the tensor power. -/
def permAlt (j : ℕ) : Γ →* Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) where
  toFun γ :=
    { toFun := fun x =>
        (permPower k V I γ).compAlternatingMap
          (x.compLinearMap (LinearMap.funLeft k k (γ • · : I → I)))
      map_add' := fun x y => AlternatingMap.ext fun v =>
        map_add (permPower k V I γ) (x fun l => LinearMap.funLeft k k (γ • ·) (v l))
          (y fun l => LinearMap.funLeft k k (γ • ·) (v l))
      map_smul' := fun r x => AlternatingMap.ext fun v =>
        map_smul (permPower k V I γ) r (x fun l => LinearMap.funLeft k k (γ • ·) (v l)) }
  map_one' := LinearMap.ext fun x => AlternatingMap.ext fun v => by
    show permPower k V I (1 : Γ) (x fun l => LinearMap.funLeft k k _ (v l)) = x v
    rw [permPower_one, Module.End.one_apply]
    congr 1
    funext l i
    simp [LinearMap.funLeft_apply]
  map_mul' γ δ := LinearMap.ext fun x => AlternatingMap.ext fun v => by
    show permPower k V I (γ * δ) (x fun l => LinearMap.funLeft k k _ (v l)) =
      permPower k V I γ (permPower k V I δ
        (x fun l => LinearMap.funLeft k k _ (LinearMap.funLeft k k _ (v l))))
    rw [← permPower_mul, Module.End.mul_apply]
    congr 2
    congr 1
    funext l i
    simp [LinearMap.funLeft_apply, mul_smul]

omit [DecidableEq I] in
/-- The value of `permAlt`. -/
theorem permAlt_apply {j : ℕ} (γ : Γ) (x : (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V)
    (v : Fin j → I → k) :
    permAlt k V I j γ x v =
      permPower k V I γ (x fun l => LinearMap.funLeft k k (γ • · : I → I) (v l)) :=
  rfl

/-- The action on the values in one factor. -/
abbrev factorAlt (j : ℕ) (g : I) : C →ₐ[k] Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) :=
  (altHom k V I j).comp ((factorHom k I V g).comp ρ)

/-- The actions on the values in different factors commute. -/
theorem commutingFamily_factorAlt (j : ℕ) : CommutingFamily (k := k) (C := C)
    (A := Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V)) (factorAlt ρ (I := I) j) :=
  fun _ _ hij a b => (commute_factorHom hij (ρ a) (ρ b)).map (altHom k V I j)

/-- A permutation carries the action on a factor to the permuted factor. -/
theorem permAlt_mul_factorAlt (j : ℕ) (γ : Γ) (g : I) (c : C) :
    permAlt k V I j γ * factorAlt ρ j g c = factorAlt ρ j (γ • g) c * permAlt k V I j γ :=
  LinearMap.ext fun x => AlternatingMap.ext fun v => by
    show permPower k V I γ (factorHom k I V g (ρ c) _) =
      factorHom k I V (γ • g) (ρ c) (permPower k V I γ _)
    exact LinearMap.congr_fun (permPower_mul_factorHom γ g (ρ c)) _

variable [Fintype I] [Coalgebra.IsCocomm k C]

/-- The diagonal action commutes with the permutations. -/
theorem commute_permAlt (j : ℕ) (γ : Γ) (c : C) :
    Commute (permAlt k V I j γ) (convFamily (commutingFamily_factorAlt ρ (I := I) j)
      Finset.univ c) := by
  let U : (Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V))ˣ :=
    Units.map (permAlt k V I j) (toUnits γ)
  let conj : Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) →ₐ[k]
      Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) :=
    AlgHom.ofLinearMap ((LinearMap.mulRight k (↑U⁻¹)).comp (LinearMap.mulLeft k ↑U))
      (by simp)
      (fun x y => by simp [mul_assoc])
  have hφ := commutingFamily_factorAlt ρ (I := I) j
  have h := map_convFamily hφ hφ (MulAction.toPerm γ).toEmbedding conj (fun g => AlgHom.ext fun a =>
    show ↑U * factorAlt ρ j g a * ↑U⁻¹ = factorAlt ρ j (γ • g) a from
      (Units.mul_inv_eq_iff_eq_mul U).2 (permAlt_mul_factorAlt ρ j γ g a)) Finset.univ
  rw [Finset.univ_map_equiv_to_embedding] at h
  exact (Units.mul_inv_eq_iff_eq_mul U).1 (DFunLike.congr_fun h c)

variable (π : C →ₐc[k] MonoidAlgebra k Γ)

variable (I) in
/-- The diagonal action twisted by the permutations through `π`. -/
def cubeRep (j : ℕ) : C →ₐ[k] Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) :=
  convPair (convFamily (commutingFamily_factorAlt ρ (I := I) j) Finset.univ)
    ((MonoidAlgebra.lift k _ Γ (permAlt k V I j)).comp (π : C →ₐ[k] MonoidAlgebra k Γ))
    fun a b => by
      rw [AlgHom.comp_apply]
      induction (π : C →ₐ[k] MonoidAlgebra k Γ) b using MonoidAlgebra.induction_on with
      | of γ =>
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul]
        exact (commute_permAlt ρ j γ a).symm
      | add x y hx hy => rw [map_add]; exact hx.add_right hy
      | smul r x hx => rw [map_smul]; exact hx.smul_right r

/-- A linear map intertwining the factor actions and the permutations intertwines the twisted
action with a product of the corresponding actions. -/
theorem comp_cubeRep {j : ℕ} {W : Type*} [AddCommGroup W] [Module k W]
    {χ : I → (C →ₐ[k] Module.End k W)} (hχ : CommutingFamily χ)
    (σ : Γ →* Module.End k W) (hσ : ∀ a b, Commute (convFamily hχ Finset.univ a)
      (MonoidAlgebra.lift k _ Γ σ ((π : C →ₐ[k] MonoidAlgebra k Γ) b)))
    (L : ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) →ₗ[k] W)
    (h₁ : ∀ g c, L ∘ₗ factorAlt ρ j g c = χ g c ∘ₗ L)
    (h₂ : ∀ γ, L ∘ₗ permAlt k V I j γ = σ γ ∘ₗ L) (c : C) :
    L ∘ₗ cubeRep ρ I π j c = convPair (convFamily hχ Finset.univ)
      ((MonoidAlgebra.lift k _ Γ σ).comp (π : C →ₐ[k] MonoidAlgebra k Γ)) hσ c ∘ₗ L := by
  have hlift : ∀ x, L ∘ₗ MonoidAlgebra.lift k _ Γ (permAlt k V I j) x =
      MonoidAlgebra.lift k _ Γ σ x ∘ₗ L := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of γ =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, one_smul,
        one_smul, h₂]
    | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | smul r x hx => rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, hx]
  simp only [cubeRep, convPair, AlgHom.comp_apply]
  induction Bialgebra.comulAlgHom k C c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Module.End.mul_eq_comp]
    rw [← LinearMap.comp_assoc, comp_convFamily (commutingFamily_factorAlt ρ j) hχ L Finset.univ
      (fun g _ => h₁ g), LinearMap.comp_assoc, hlift]
    rfl
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- The differential is equivariant. -/
theorem cubeD_cubeRep (j : ℕ) (c : C) :
    cubeD k V I j ∘ₗ cubeRep ρ I π (j + 1) c = cubeRep ρ I π j c ∘ₗ cubeD k V I j := by
  refine comp_cubeRep ρ π (commutingFamily_factorAlt ρ j) (permAlt k V I j) ?_ (cubeD k V I j)
    (fun g c => rfl) (fun γ => LinearMap.ext fun x => AlternatingMap.ext fun v => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cubeD_apply, permAlt_apply, permAlt_apply,
    cubeD_apply]
  congr 2
  funext l
  refine Fin.cases ?_ (fun l => ?_) l <;> rfl

omit [Fintype I] [Coalgebra.IsCocomm k C] in
/-- The projection of the same factor turns the action into the counit. -/
theorem killFactor_mul_factorHom_same (hε : ∀ c v, ε (ρ c v) = counit (R := k) c * ε v) (g : I)
    (c : C) :
    killFactor ε e g * factorHom k I V g (ρ c) = counit (R := k) c • killFactor ε e g := by
  rw [← map_mul, ← map_smul]
  congr 1
  ext v
  simp [hε, mul_smul]

/-- The twisted action preserves the cochains. -/
theorem cubeRep_mem (hε : ∀ c v, ε (ρ c v) = counit (R := k) c * ε v) (j : ℕ) (c : C)
    {x : (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V} (hx : x ∈ cubeSub I ε e j) :
    cubeRep ρ I π j c x ∈ cubeSub I ε e j := by
  let S : Subalgebra k (Module.End k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V)) :=
    { carrier := {f | ∀ y ∈ cubeSub I ε e j, f y ∈ cubeSub I ε e j}
      one_mem' := fun y hy => hy
      mul_mem' := fun {f g} hf hg y hy => hf _ (hg y hy)
      zero_mem' := fun y _ => zero_mem _
      add_mem' := fun {f g} hf hg y hy => add_mem (hf y hy) (hg y hy)
      algebraMap_mem' := fun r y hy => by
        rw [Module.algebraMap_end_apply]; exact Submodule.smul_mem _ r hy }
  refine convPair_mem S (φ := convFamily (commutingFamily_factorAlt ρ (I := I) j) Finset.univ)
    (ψ := (MonoidAlgebra.lift k _ Γ (permAlt k V I j)).comp (π : C →ₐ[k] MonoidAlgebra k Γ)) _
    (convFamily_mem (commutingFamily_factorAlt ρ (I := I) j) S _ fun g _ a y hy t i => ?_)
    (fun b => ?_) c x hx
  · show killFactor ε e (t i) (factorHom k I V g (ρ a) (y fun l => unitVec k (t l))) = 0
    rw [← Module.End.mul_apply]
    rcases eq_or_ne (t i) g with rfl | hne
    · rw [killFactor_mul_factorHom_same ρ hε, LinearMap.smul_apply, hy t i, smul_zero]
    · rw [(commute_factorHom hne _ _).eq, Module.End.mul_apply, hy t i, map_zero]
  · rw [AlgHom.comp_apply]
    induction (π : C →ₐ[k] MonoidAlgebra k Γ) b using MonoidAlgebra.induction_on with
    | of γ =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul]
      intro y hy t i
      have hv : (fun l => LinearMap.funLeft k k (γ • · : I → I) (unitVec k (t l))) =
          fun l => unitVec k (γ⁻¹ • t l) := by
        funext l i
        simp [LinearMap.funLeft_apply, Pi.single_apply, eq_inv_smul_iff]
      rw [permAlt_apply, hv, ← Module.End.mul_apply,
        show t i = γ • γ⁻¹ • t i from (smul_inv_smul γ _).symm, ← permPower_mul_factorHom,
        Module.End.mul_apply, hy (fun l => γ⁻¹ • t l) i, map_zero]
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | smul r p hp => rw [map_smul]; exact S.smul_mem hp r

/-- The augmentation is equivariant. -/
theorem augPower_cubeRep (hε : ∀ c v, ε (ρ c v) = counit (R := k) c * ε v) (c : C)
    (x : (I → k) [⋀^Fin 0]→ₗ[k] ⨂[k] _ : I, V) (v : Fin 0 → I → k) :
    augPower I ε (cubeRep ρ I π 0 c x v) = counit (R := k) c * augPower I ε (x v) := by
  let χ : I → (C →ₐ[k] Module.End k k) := fun _ =>
    (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k C)
  have hχ : CommutingFamily χ := fun _ _ _ a b => Algebra.commutes (counit (R := k) a) _
  have hprod : ∀ s : Finset I, convFamily hχ s =
      (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k C) := fun s => by
    induction s using Finset.induction with
    | empty => exact convFamily_empty hχ
    | insert a s ha ih =>
      refine toConv_toLinearMap_injective ?_
      rw [convFamily_insert hχ ha, toConv_convPair, ih]
      exact one_mul (1 : WithConv (C →ₗ[k] Module.End k k))
  let L : ((I → k) [⋀^Fin 0]→ₗ[k] ⨂[k] _ : I, V) →ₗ[k] k :=
    { toFun := fun y => augPower I ε (y v)
      map_add' := fun y z => map_add (augPower I ε) (y v) (z v)
      map_smul' := fun r y => map_smul (augPower I ε) r (y v) }
  have h := LinearMap.congr_fun (comp_cubeRep ρ π hχ (1 : Γ →* Module.End k k)
    (fun a b => by rw [hprod]; exact Algebra.commutes (counit (R := k) a) _) L
    (fun g a => ?_) (fun γ => ?_) c) x
  · refine h.trans ?_
    show convPair (convFamily hχ Finset.univ) _ _ c (augPower I ε (x v)) = _
    have hπ : (MonoidAlgebra.lift k _ Γ (1 : Γ →* Module.End k k)).comp
        (π : C →ₐ[k] MonoidAlgebra k Γ) =
        (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k C) := by
      refine AlgHom.ext fun a => ?_
      have hc : (MonoidAlgebra.lift k _ Γ (1 : Γ →* Module.End k k)) =
          (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k (MonoidAlgebra k Γ)) := by
        refine (MonoidAlgebra.lift k _ Γ).symm.injective (MonoidHom.ext fun γ => ?_)
        simp
      rw [hc, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
      exact congrArg _ (CoalgHomClass.counit_comp_apply π a)
    have hpair : convPair (convFamily hχ Finset.univ)
        ((MonoidAlgebra.lift k _ Γ (1 : Γ →* Module.End k k)).comp
          (π : C →ₐ[k] MonoidAlgebra k Γ))
        (fun a b => by rw [hprod]; exact Algebra.commutes (counit (R := k) a) _) =
        (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k C) := by
      refine toConv_toLinearMap_injective ?_
      rw [toConv_convPair, hprod, hπ]
      exact one_mul (1 : WithConv (C →ₗ[k] Module.End k k))
    rw [hpair, AlgHom.comp_apply, Algebra.ofId_apply, Module.algebraMap_end_apply,
      Bialgebra.counitAlgHom_apply, smul_eq_mul]
  · refine LinearMap.ext fun y => ?_
    show augPower I ε (factorHom k I V g (ρ a) (y v)) = counit (R := k) a • augPower I ε (y v)
    induction y v using PiTensorProduct.induction_on with
    | smul_tprod r p =>
      rw [map_smul, map_smul, map_smul, factorHom_tprod, augPower_tprod, augPower_tprod,
        Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ g),
        Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ g) (fun i => ε (p i)),
        Function.update_self, hε, smul_comm, mul_assoc, smul_eq_mul (counit a)]
      congr 2
      refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
      rw [Function.update_of_ne (by simpa using hi)]
    | add a b ha hb => simp [ha, hb, mul_add]
  · refine LinearMap.ext fun y => ?_
    show augPower I ε (permPower k V I γ
      (y fun l => LinearMap.funLeft k k (γ • · : I → I) (v l))) = augPower I ε (y v)
    rw [show (fun l => LinearMap.funLeft k k (γ • · : I → I) (v l)) = v from
      funext fun l => l.elim0]
    induction y v using PiTensorProduct.induction_on with
    | smul_tprod r p =>
      rw [map_smul, map_smul, map_smul, permPower_tprod, augPower_tprod, augPower_tprod]
      exact congrArg _ (Equiv.prod_comp (MulAction.toPerm γ⁻¹) fun i => ε (p i))
    | add a b ha hb => simp [ha, hb]

end GarsideBaxter.FiniteGeneration

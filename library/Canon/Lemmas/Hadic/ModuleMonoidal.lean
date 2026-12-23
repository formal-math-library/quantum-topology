/-
The unit and associativity constraints of modules over a bialgebra over a power series ring.
-/
import Canon.Hadic.Module
import Canon.Hadic.Bialgebra
import Canon.Lemmas.Hadic.Bialgebra

/-!
# Modules over an `h`-adic bialgebra: the constraints are module maps

Let `A` be an algebra over `k⟦X⟧` with a coproduct `Δ : A → A ⊗̂ A` and a counit `ε : A → k⟦X⟧`
that satisfy the bialgebra axioms `Hadic.IsBialgebra k Δ ε`.  On the topologically free
`A`-modules of `Canon.Hadic.Module`, with the tensor product formed with `Δ` and the unit formed
with `ε`, this file proves that the unit constraints `k ⊗ V → V`, `V ⊗ k → V` and the
associativity constraint `(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)` of `k`-modules commute with the actions of
`A`:

* `Hadic.IsBialgebra.intertwines_lid` and `Hadic.IsBialgebra.intertwines_rid`, from the two
  counit laws;
* `Hadic.IsBialgebra.intertwines_assoc`, from coassociativity.

The proofs reduce the statements to the elements `a ⊗̂ 1` and `1 ⊗̂ b` of a completed tensor
product (`Hadic.intertwines_of_inl_inr`), on which the actions are read off directly.
-/

universe u v

open PowerSeries
open scoped TensorProduct

namespace Hadic

section Intertwine

variable {k : Type*} [CommRing k] {V W Z : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

theorem intertwines_zero (f : ℕ → (V →ₗ[k] W)) :
    Intertwines f (0 : FormalSeries (Module.End k V)) (0 : FormalSeries (Module.End k W)) := by
  unfold Intertwines
  rw [map_zero, map_zero, FormalHom.ofSeries_zero, FormalHom.ofSeries_zero, FormalHom.comp_zero,
    FormalHom.zero_comp]

theorem Intertwines.add {f : ℕ → (V →ₗ[k] W)} {a a' : FormalSeries (Module.End k V)}
    {b b' : FormalSeries (Module.End k W)} (h : Intertwines f a b) (h' : Intertwines f a' b') :
    Intertwines f (a + a') (b + b') := by
  unfold Intertwines at h h' ⊢
  rw [map_add, map_add, FormalHom.ofSeries_add, FormalHom.ofSeries_add, FormalHom.comp_add,
    FormalHom.add_comp, h, h']

theorem Intertwines.mul {f : ℕ → (V →ₗ[k] W)} {a a' : FormalSeries (Module.End k V)}
    {b b' : FormalSeries (Module.End k W)} (h : Intertwines f a b) (h' : Intertwines f a' b') :
    Intertwines f (a * a') (b * b') := by
  unfold Intertwines at h h' ⊢
  rw [map_mul, map_mul, FormalHom.ofSeries_mul, FormalHom.ofSeries_mul, ← FormalHom.comp_assoc,
    h, FormalHom.comp_assoc, h', FormalHom.comp_assoc]

/-- Two algebra maps out of a completion are intertwined by a series of linear maps as soon as
their restrictions to the algebra that is completed are. -/
theorem intertwines_of_toCompletion {S : Type*} [Ring S] [Algebra k⟦X⟧ S]
    (φ₁ : completion k S →ₐ[k⟦X⟧] FormalSeries (Module.End k V))
    (φ₂ : completion k S →ₐ[k⟦X⟧] FormalSeries (Module.End k W)) (f : ℕ → (V →ₗ[k] W))
    (h : ∀ s : S, Intertwines f (φ₁ (toCompletion k S s)) (φ₂ (toCompletion k S s)))
    (z : completion k S) : Intertwines f (φ₁ z) (φ₂ z) := by
  funext n
  obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k S z (n + 1)
  have h1 := congrFun (h s) n
  simp only [FormalHom.comp_apply, FormalHom.ofSeries_apply] at h1 ⊢
  have c1 : ∀ m, m ≤ n → coeff m (FormalSeries.toPowerSeries
      (φ₁ (toCompletion k S s + (X ^ (n + 1) : k⟦X⟧) • y))) =
      coeff m (FormalSeries.toPowerSeries (φ₁ (toCompletion k S s))) := by
    intro m hm
    rw [map_add, map_smul, map_add, FormalSeries.toPowerSeries_X_pow_smul, map_add,
      coeff_X_pow_mul', if_neg (by omega), add_zero]
  have c2 : ∀ m, m ≤ n → coeff m (FormalSeries.toPowerSeries
      (φ₂ (toCompletion k S s + (X ^ (n + 1) : k⟦X⟧) • y))) =
      coeff m (FormalSeries.toPowerSeries (φ₂ (toCompletion k S s))) := by
    intro m hm
    rw [map_add, map_smul, map_add, FormalSeries.toPowerSeries_X_pow_smul, map_add,
      coeff_X_pow_mul', if_neg (by omega), add_zero]
  calc ∑ p ∈ Finset.antidiagonal n, f p.1 ∘ₗ coeff p.2 (FormalSeries.toPowerSeries
        (φ₁ (toCompletion k S s + (X ^ (n + 1) : k⟦X⟧) • y)))
      = ∑ p ∈ Finset.antidiagonal n, f p.1 ∘ₗ coeff p.2 (FormalSeries.toPowerSeries
        (φ₁ (toCompletion k S s))) := Finset.sum_congr rfl fun p hp => by
        rw [c1 p.2 (by have := Finset.mem_antidiagonal.1 hp; omega)]
    _ = ∑ p ∈ Finset.antidiagonal n, coeff p.1 (FormalSeries.toPowerSeries
        (φ₂ (toCompletion k S s))) ∘ₗ f p.2 := h1
    _ = ∑ p ∈ Finset.antidiagonal n, coeff p.1 (FormalSeries.toPowerSeries
        (φ₂ (toCompletion k S s + (X ^ (n + 1) : k⟦X⟧) • y))) ∘ₗ f p.2 :=
        Finset.sum_congr rfl fun p hp => by
        rw [c2 p.1 (by have := Finset.mem_antidiagonal.1 hp; omega)]

/-- A series of scalar operators is intertwined with itself by every series of linear maps. -/
theorem intertwines_algebraMap {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : ℕ → (V →ₗ[k] W)) (r : k⟦X⟧) :
    Intertwines f (algebraMap k⟦X⟧ (FormalSeries (Module.End k V)) r)
      (algebraMap k⟦X⟧ (FormalSeries (Module.End k W)) r) := by
  unfold Intertwines
  rw [FormalSeries.algebraMap_apply, FormalSeries.algebraMap_apply]
  exact FormalHom.comp_ofSeries_map_algebraMap f r

/-- The associativity constraint of `k`-modules intertwines `(a ⊗ 1) ⊗ 1` and `a ⊗ (1 ⊗ 1)`. -/
theorem intertwines_assoc_fst (a : FormalSeries (Module.End k V)) :
    Intertwines (FormalHom.const (TensorProduct.assoc k V W Z).toLinearMap)
      (FormalSeries.map (Module.End.rTensorAlgHom k (V ⊗[k] W) Z)
        (FormalSeries.map (Module.End.rTensorAlgHom k V W) a))
      (FormalSeries.map (Module.End.rTensorAlgHom k V (W ⊗[k] Z)) a) := by
  have h := FormalHom.assoc_intertwines (FormalSeries.toPowerSeries a)
    (0 : PowerSeries (Module.End k W)) (0 : PowerSeries (Module.End k Z))
  simp only [map_zero, add_zero] at h
  exact h

/-- The associativity constraint of `k`-modules intertwines `(1 ⊗ b) ⊗ 1` and `1 ⊗ (b ⊗ 1)`. -/
theorem intertwines_assoc_snd (b : FormalSeries (Module.End k W)) :
    Intertwines (FormalHom.const (TensorProduct.assoc k V W Z).toLinearMap)
      (FormalSeries.map (Module.End.rTensorAlgHom k (V ⊗[k] W) Z)
        (FormalSeries.map (Module.End.lTensorAlgHom k W V) b))
      (FormalSeries.map (Module.End.lTensorAlgHom k (W ⊗[k] Z) V)
        (FormalSeries.map (Module.End.rTensorAlgHom k W Z) b)) := by
  have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k V))
    (FormalSeries.toPowerSeries b) (0 : PowerSeries (Module.End k Z))
  simp only [map_zero, add_zero, zero_add] at h
  exact h

/-- The associativity constraint of `k`-modules intertwines `(1 ⊗ 1) ⊗ c` and `1 ⊗ (1 ⊗ c)`. -/
theorem intertwines_assoc_thd (c : FormalSeries (Module.End k Z)) :
    Intertwines (FormalHom.const (TensorProduct.assoc k V W Z).toLinearMap)
      (FormalSeries.map (Module.End.lTensorAlgHom k Z (V ⊗[k] W)) c)
      (FormalSeries.map (Module.End.lTensorAlgHom k (W ⊗[k] Z) V)
        (FormalSeries.map (Module.End.lTensorAlgHom k Z W) c)) := by
  have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k V))
    (0 : PowerSeries (Module.End k W)) (FormalSeries.toPowerSeries c)
  simp only [map_zero, add_zero, zero_add] at h
  exact h

end Intertwine

section Density

variable {k : Type u} [CommRing k] {B C : Type*} [Ring B] [Algebra k⟦X⟧ B] [Ring C]
  [Algebra k⟦X⟧ C] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {B' C' D : Type*} [Ring B'] [Algebra k⟦X⟧ B'] [Ring C'] [Algebra k⟦X⟧ C'] [Ring D]
  [Algebra k⟦X⟧ D] {A₀ : Type*} [Ring A₀] [Algebra k⟦X⟧ A₀]

/-- Two algebra maps out of a completed tensor product are intertwined by a series of linear
maps as soon as their values on the elements `b ⊗̂ 1` and `1 ⊗̂ c` are. -/
theorem intertwines_of_inl_inr (φ₁ : completedTensor k B C →ₐ[k⟦X⟧] FormalSeries (Module.End k V))
    (φ₂ : completedTensor k B C →ₐ[k⟦X⟧] FormalSeries (Module.End k W)) (f : ℕ → (V →ₗ[k] W))
    (hl : ∀ b : B, Intertwines f (φ₁ (inl k B C b)) (φ₂ (inl k B C b)))
    (hr : ∀ c : C, Intertwines f (φ₁ (inr k B C c)) (φ₂ (inr k B C c)))
    (z : completedTensor k B C) : Intertwines f (φ₁ z) (φ₂ z) := by
  refine intertwines_of_toCompletion φ₁ φ₂ f (fun s => ?_) z
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact intertwines_zero _
  | tmul b c =>
    change Intertwines f (φ₁ (tmul k b c)) (φ₂ (tmul k b c))
    rw [← inl_mul_inr, map_mul, map_mul]
    exact (hl b).mul (hr c)
  | add s s' hs hs' =>
    rw [map_add, map_add, map_add]
    exact hs.add hs'


/-- A map on the first factor of a completed tensor product can be applied first. -/
theorem comp_completedTensorMap_comp_left (T : completedTensor k B' C' →ₐ[k⟦X⟧] D)
    (f : B →ₐ[k⟦X⟧] B') (Δ : A₀ →ₐ[k⟦X⟧] B) (g : C →ₐ[k⟦X⟧] C')
    (w : completedTensor k A₀ C) :
    (T.comp (completedTensorMap k (f.comp Δ) g)) w =
      (T.comp (completedTensorMap k f g)) (completedTensorMap k Δ (AlgHom.id k⟦X⟧ C) w) := by
  have e := completedTensorMap_comp k f Δ g (AlgHom.id k⟦X⟧ C)
  rw [AlgHom.comp_id] at e
  rw [AlgHom.comp_apply, AlgHom.comp_apply, e, AlgHom.comp_apply]

/-- A map on the second factor of a completed tensor product can be applied first. -/
theorem comp_completedTensorMap_comp_right (T : completedTensor k B' C' →ₐ[k⟦X⟧] D)
    (f : B →ₐ[k⟦X⟧] B') (g : C →ₐ[k⟦X⟧] C') (Δ : A₀ →ₐ[k⟦X⟧] C)
    (w : completedTensor k B A₀) :
    (T.comp (completedTensorMap k f (g.comp Δ))) w =
      (T.comp (completedTensorMap k f g)) (completedTensorMap k (AlgHom.id k⟦X⟧ B) Δ w) := by
  have e := completedTensorMap_comp k f (AlgHom.id k⟦X⟧ B) g Δ
  rw [AlgHom.comp_id] at e
  rw [AlgHom.comp_apply, AlgHom.comp_apply, e, AlgHom.comp_apply]

end Density

section Triple

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]

open TopologicallyFreeModule

/-- The action of `End(U ⊗ V)[[h]] ⊗̂ End(W)[[h]]` on `((U ⊗ V) ⊗ W)[[h]]`, factor by factor. -/
noncomputable def tripleLiftLeft (M N P : TopologicallyFreeModule k A) :
    completedTensor k (FormalSeries (Module.End k (M.V ⊗[k] N.V)))
        (FormalSeries (Module.End k P.V)) →ₐ[k⟦X⟧]
      FormalSeries (Module.End k ((M.V ⊗[k] N.V) ⊗[k] P.V)) :=
  FormalSeries.tensorLift (Module.End.rTensorAlgHom k (M.V ⊗[k] N.V) P.V)
    (Module.End.lTensorAlgHom k P.V (M.V ⊗[k] N.V)) commute_rTensor_lTensor

/-- The action of `End(U)[[h]] ⊗̂ End(V ⊗ W)[[h]]` on `(U ⊗ (V ⊗ W))[[h]]`, factor by
factor. -/
noncomputable def tripleLiftRight (M N P : TopologicallyFreeModule k A) :
    completedTensor k (FormalSeries (Module.End k M.V))
        (FormalSeries (Module.End k (N.V ⊗[k] P.V))) →ₐ[k⟦X⟧]
      FormalSeries (Module.End k (M.V ⊗[k] (N.V ⊗[k] P.V))) :=
  FormalSeries.tensorLift (Module.End.rTensorAlgHom k M.V (N.V ⊗[k] P.V))
    (Module.End.lTensorAlgHom k (N.V ⊗[k] P.V) M.V) commute_rTensor_lTensor

/-- The action of `(A ⊗̂ A) ⊗̂ A` on `((U ⊗ V) ⊗ W)[[h]]`, factor by factor. -/
noncomputable def tripleActionLeft (M N P : TopologicallyFreeModule k A) :
    completedTensor k (completedTensor k A A) A →ₐ[k⟦X⟧]
      FormalSeries (Module.End k ((M.V ⊗[k] N.V) ⊗[k] P.V)) :=
  (tripleLiftLeft M N P).comp (completedTensorMap k (tensorAction M N) P.ρ)

/-- The action of `A ⊗̂ (A ⊗̂ A)` on `(U ⊗ (V ⊗ W))[[h]]`, factor by factor. -/
noncomputable def tripleActionRight (M N P : TopologicallyFreeModule k A) :
    completedTensor k A (completedTensor k A A) →ₐ[k⟦X⟧]
      FormalSeries (Module.End k (M.V ⊗[k] (N.V ⊗[k] P.V))) :=
  (tripleLiftRight M N P).comp (completedTensorMap k M.ρ (tensorAction N P))

/-- The series by which an element of `(A ⊗̂ A) ⊗̂ A` acts on `((U ⊗ V) ⊗ W)[[h]]`. -/
noncomputable def tripleActLeft (M N P : TopologicallyFreeModule k A)
    (w : completedTensor k (completedTensor k A A) A) :
    FormalSeries (Module.End k ((M.V ⊗[k] N.V) ⊗[k] P.V)) :=
  tripleActionLeft M N P w

/-- The series by which the image in `A ⊗̂ (A ⊗̂ A)` of an element of `(A ⊗̂ A) ⊗̂ A` acts on
`(U ⊗ (V ⊗ W))[[h]]`. -/
noncomputable def tripleActRight (M N P : TopologicallyFreeModule k A)
    (w : completedTensor k (completedTensor k A A) A) :
    FormalSeries (Module.End k (M.V ⊗[k] (N.V ⊗[k] P.V))) :=
  tripleActionRight M N P (completedTensorAssoc k A w)

/-- The associativity constraint of `k`-modules intertwines the action of an element of
`(A ⊗̂ A) ⊗̂ A` on `((U ⊗ V) ⊗ W)[[h]]` and the action of its image in `A ⊗̂ (A ⊗̂ A)` on
`(U ⊗ (V ⊗ W))[[h]]`. -/
theorem intertwines_assoc_tripleAct (M N P : TopologicallyFreeModule k A)
    (w : completedTensor k (completedTensor k A A) A) :
    Intertwines (FormalHom.const (TensorProduct.assoc k M.V N.V P.V).toLinearMap)
      (tripleActLeft M N P w) (tripleActRight M N P w) := by
  -- the two actions on pure tensors
  have hL : ∀ (z : completedTensor k A A) (c : A), tripleActionLeft M N P (tmul k z c) =
      FormalSeries.map (Module.End.rTensorAlgHom k (M.V ⊗[k] N.V) P.V) (tensorAction M N z) *
        FormalSeries.map (Module.End.lTensorAlgHom k P.V (M.V ⊗[k] N.V)) (P.ρ c) := fun z c => by
    have h1 : completedTensorMap k (tensorAction M N) P.ρ (tmul k z c) =
        tmul k (tensorAction M N z) (P.ρ c) := completedTensorMap_tmul k _ _ z c
    unfold tripleActionLeft tripleLiftLeft
    rw [AlgHom.comp_apply, h1, FormalSeries.tensorLift_tmul]
  have hR : ∀ (a : A) (z : completedTensor k A A), tripleActionRight M N P (tmul k a z) =
      FormalSeries.map (Module.End.rTensorAlgHom k M.V (N.V ⊗[k] P.V)) (M.ρ a) *
        FormalSeries.map (Module.End.lTensorAlgHom k (N.V ⊗[k] P.V) M.V)
          (tensorAction N P z) := fun a z => by
    have h1 : completedTensorMap k M.ρ (tensorAction N P) (tmul k a z) =
        tmul k (M.ρ a) (tensorAction N P z) := completedTensorMap_tmul k _ _ a z
    unfold tripleActionRight tripleLiftRight
    rw [AlgHom.comp_apply, h1, FormalSeries.tensorLift_tmul]
  -- the elements `(a ⊗̂ 1) ⊗̂ 1`, `(1 ⊗̂ b) ⊗̂ 1` and `1 ⊗̂ c` act on one factor each
  have hL₁ : ∀ a : A,
      tripleActionLeft M N P (inl k (completedTensor k A A) A (inl k A A a)) =
        FormalSeries.map (Module.End.rTensorAlgHom k (M.V ⊗[k] N.V) P.V)
          (FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V) (M.ρ a)) := fun a => by
    refine (hL (tmul k a 1) 1).trans ?_
    rw [tensorAction_tmul, map_one, map_one, mul_one, map_one, map_one]
    exact mul_one (M := FormalSeries (Module.End k ((M.V ⊗[k] N.V) ⊗[k] P.V))) _
  have hL₂ : ∀ b : A,
      tripleActionLeft M N P (inl k (completedTensor k A A) A (inr k A A b)) =
        FormalSeries.map (Module.End.rTensorAlgHom k (M.V ⊗[k] N.V) P.V)
          (FormalSeries.map (Module.End.lTensorAlgHom k N.V M.V) (N.ρ b)) := fun b => by
    refine (hL (tmul k 1 b) 1).trans ?_
    rw [tensorAction_tmul, map_one, map_one, one_mul, map_one, map_one]
    exact mul_one (M := FormalSeries (Module.End k ((M.V ⊗[k] N.V) ⊗[k] P.V))) _
  have hL₃ : ∀ c : A, tripleActionLeft M N P (inr k (completedTensor k A A) A c) =
      FormalSeries.map (Module.End.lTensorAlgHom k P.V (M.V ⊗[k] N.V)) (P.ρ c) := fun c => by
    refine (hL 1 c).trans ?_
    rw [map_one, map_one]
    exact one_mul (M := FormalSeries (Module.End k ((M.V ⊗[k] N.V) ⊗[k] P.V))) _
  have hR₁ : ∀ a : A, tripleActionRight M N P
      (completedTensorAssoc k A (inl k (completedTensor k A A) A (inl k A A a))) =
        FormalSeries.map (Module.End.rTensorAlgHom k M.V (N.V ⊗[k] P.V)) (M.ρ a) := fun a => by
    refine (congrArg (tripleActionRight M N P) (completedTensorAssoc_tmul k A a 1 1)).trans
      ((hR a (tmul k 1 1)).trans ?_)
    rw [tmul_one_one, map_one, map_one]
    exact mul_one (M := FormalSeries (Module.End k (M.V ⊗[k] (N.V ⊗[k] P.V)))) _
  have hR₂ : ∀ b : A, tripleActionRight M N P
      (completedTensorAssoc k A (inl k (completedTensor k A A) A (inr k A A b))) =
        FormalSeries.map (Module.End.lTensorAlgHom k (N.V ⊗[k] P.V) M.V)
          (FormalSeries.map (Module.End.rTensorAlgHom k N.V P.V) (N.ρ b)) := fun b => by
    refine (congrArg (tripleActionRight M N P) (completedTensorAssoc_tmul k A 1 b 1)).trans
      ((hR 1 (tmul k b 1)).trans ?_)
    simp only [tensorAction_tmul, map_one, mul_one]
    exact one_mul (M := FormalSeries (Module.End k (M.V ⊗[k] (N.V ⊗[k] P.V)))) _
  have hR₃ : ∀ c : A, tripleActionRight M N P
      (completedTensorAssoc k A (inr k (completedTensor k A A) A c)) =
        FormalSeries.map (Module.End.lTensorAlgHom k (N.V ⊗[k] P.V) M.V)
          (FormalSeries.map (Module.End.lTensorAlgHom k P.V N.V) (P.ρ c)) := fun c => by
    have e : inr k (completedTensor k A A) A c = tmul k (tmul k (1 : A) (1 : A)) c :=
      congrArg (fun z => tmul k z c) (tmul_one_one k).symm
    refine (congrArg (fun z => tripleActionRight M N P (completedTensorAssoc k A z)) e).trans
      ((congrArg (tripleActionRight M N P) (completedTensorAssoc_tmul k A 1 1 c)).trans
        ((hR 1 (tmul k 1 c)).trans ?_))
    simp only [tensorAction_tmul, map_one, one_mul]
  exact intertwines_of_inl_inr (tripleActionLeft M N P)
    ((tripleActionRight M N P).comp (completedTensorAssoc k A)) _
    (fun z => intertwines_of_inl_inr
      ((tripleActionLeft M N P).comp (inl k (completedTensor k A A) A))
      (((tripleActionRight M N P).comp (completedTensorAssoc k A)).comp
        (inl k (completedTensor k A A) A)) _
      (fun a => Eq.mpr (congrArg₂ (Intertwines _) (hL₁ a) (hR₁ a))
        (intertwines_assoc_fst (M.ρ a)))
      (fun b => Eq.mpr (congrArg₂ (Intertwines _) (hL₂ b) (hR₂ b))
        (intertwines_assoc_snd (N.ρ b))) z)
    (fun c => Eq.mpr (congrArg₂ (Intertwines _) (hL₃ c) (hR₃ c))
      (intertwines_assoc_thd (P.ρ c))) w

end Triple

section Unit

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]

open TopologicallyFreeModule

/-- The left unit constraint of `k`-modules intertwines the action on `(k ⊗ V)[[h]]` of an
element `z` of `A ⊗̂ A`, the first factor acting through `ε`, and the action of `a` on `V[[h]]`
when `(ε ⊗̂ id)(z) = 1 ⊗̂ a`. -/
theorem intertwines_lid_tensorAction (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (M : TopologicallyFreeModule k A)
    {z : completedTensor k A A} {a : A}
    (hz : completedTensorMap k ε (AlgHom.id k⟦X⟧ A) z = tmul k 1 a) :
    Intertwines (FormalHom.const (TensorProduct.lid k M.V).toLinearMap)
      (tensorAction (unit ε) M z) (M.ρ a) := by
  have e : tensorAction (unit ε) M z =
      FormalSeries.map (Module.End.lTensorAlgHom k M.V k) (M.ρ a) := by
    have e1 : completedTensorMap k (unit ε).ρ M.ρ z =
        completedTensorMap k (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k (unit ε).V))) M.ρ
          (tmul k 1 a) := by
      have e2 := completedTensorMap_comp k
        (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k (unit ε).V))) ε M.ρ (AlgHom.id k⟦X⟧ A)
      rw [AlgHom.comp_id] at e2
      exact (AlgHom.congr_fun e2 z).trans (congrArg (completedTensorMap k
        (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k (unit ε).V))) M.ρ) hz)
    unfold tensorAction
    rw [AlgHom.comp_apply, e1, completedTensorMap_tmul, FormalSeries.tensorLift_tmul, map_one,
      map_one, one_mul]
    rfl
  rw [e]
  have h := FormalHom.lid_intertwines (FormalSeries.toPowerSeries (M.ρ a))
  simp only [map_zero, zero_add] at h
  exact h

/-- The right unit constraint of `k`-modules intertwines the action on `(V ⊗ k)[[h]]` of an
element `z` of `A ⊗̂ A`, the second factor acting through `ε`, and the action of `a` on `V[[h]]`
when `(id ⊗̂ ε)(z) = a ⊗̂ 1`. -/
theorem intertwines_rid_tensorAction (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (M : TopologicallyFreeModule k A)
    {z : completedTensor k A A} {a : A}
    (hz : completedTensorMap k (AlgHom.id k⟦X⟧ A) ε z = tmul k a 1) :
    Intertwines (FormalHom.const (TensorProduct.rid k M.V).toLinearMap)
      (tensorAction M (unit ε) z) (M.ρ a) := by
  have e : tensorAction M (unit ε) z =
      FormalSeries.map (Module.End.rTensorAlgHom k M.V k) (M.ρ a) := by
    have e1 : completedTensorMap k M.ρ (unit ε).ρ z =
        completedTensorMap k M.ρ (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k (unit ε).V)))
          (tmul k a 1) := by
      have e2 := completedTensorMap_comp k M.ρ (AlgHom.id k⟦X⟧ A)
        (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k (unit ε).V))) ε
      rw [AlgHom.comp_id] at e2
      exact (AlgHom.congr_fun e2 z).trans (congrArg (completedTensorMap k M.ρ
        (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k (unit ε).V)))) hz)
    unfold tensorAction
    rw [AlgHom.comp_apply, e1, completedTensorMap_tmul, FormalSeries.tensorLift_tmul, map_one,
      map_one, mul_one]
    rfl
  rw [e]
  have h := FormalHom.rid_intertwines (FormalSeries.toPowerSeries (M.ρ a))
  simp only [map_zero, add_zero] at h
  exact h

end Unit

namespace IsBialgebra

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

open TopologicallyFreeModule

/-- For a bialgebra the left unit constraint `c ⊗ v ↦ c v` of `k`-modules commutes with the
actions on the tensor product of the unit module with `V[[h]]` and on `V[[h]]`. -/
theorem intertwines_lid (h : IsBialgebra k Δ ε) (M : TopologicallyFreeModule k A) (a : A) :
    Intertwines (FormalHom.const (TensorProduct.lid k M.V).toLinearMap)
      ((tensorObj Δ (unit ε) M).ρ a) (M.ρ a) :=
  intertwines_lid_tensorAction ε M (h.counit_comul a)

/-- For a bialgebra the right unit constraint `v ⊗ c ↦ c v` of `k`-modules commutes with the
actions on the tensor product of `V[[h]]` with the unit module and on `V[[h]]`. -/
theorem intertwines_rid (h : IsBialgebra k Δ ε) (M : TopologicallyFreeModule k A) (a : A) :
    Intertwines (FormalHom.const (TensorProduct.rid k M.V).toLinearMap)
      ((tensorObj Δ M (unit ε)).ρ a) (M.ρ a) :=
  intertwines_rid_tensorAction ε M (h.comul_counit a)

/-- For a bialgebra the associativity constraint `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)` of `k`-modules
commutes with the actions on the two iterated tensor products of three modules. -/
theorem intertwines_assoc (h : IsBialgebra k Δ ε) (M N P : TopologicallyFreeModule k A)
    (a : A) :
    Intertwines (FormalHom.const (TensorProduct.assoc k M.V N.V P.V).toLinearMap)
      ((tensorObj Δ (tensorObj Δ M N) P).ρ a) ((tensorObj Δ M (tensorObj Δ N P)).ρ a) := by
  have e1 : (tensorObj Δ (tensorObj Δ M N) P).ρ a =
      tripleActLeft M N P (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ a)) :=
    comp_completedTensorMap_comp_left (tripleLiftLeft M N P) (tensorAction M N) Δ P.ρ (Δ a)
  have e2 : (tensorObj Δ M (tensorObj Δ N P)).ρ a =
      tripleActRight M N P (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ a)) :=
    (comp_completedTensorMap_comp_right (tripleLiftRight M N P) M.ρ (tensorAction N P) Δ
      (Δ a)).trans (congrArg (tripleActionRight M N P) (IsCoassociative.apply k h.coassoc a)).symm
  exact Eq.mpr (congrArg₂ (Intertwines _) e1 e2) (intertwines_assoc_tripleAct M N P _)

end IsBialgebra

end Hadic

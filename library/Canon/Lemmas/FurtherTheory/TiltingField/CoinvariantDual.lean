/-
Functionals that vanish on the images of the lowering operators, and Weyl filtrations.
-/
import Canon.Lemmas.Tilting.Character.Filtration
import Canon.Lemmas.Tilting.FiltrationChain
import Canon.Lemmas.Tilting.Ribbon.WeylSpan
import Canon.Tilting.Basic

/-!
# Functionals that vanish on the images of the lowering operators

A functional on a Weyl module that vanishes on the images of the divided powers `F_i^(r)`, `r ≠ 0`,
is determined by its value at the highest weight vector.  So a module with a Weyl filtration has at
most as many independent functionals of this kind and of weight `z` as the filtration has factors of
highest weight `z`.

## Main definitions

* `FurtherTheory.TiltingField.coinvariantDual`: the functionals that vanish on the images of the
  `F_i^(r)`, `r ≠ 0`, and on all weight spaces but one.

## Main results

* `FurtherTheory.TiltingField.sum_finrank_coinvariantDual_mul_le`: the bound for the dimension of a
  module with a Weyl filtration.
-/

namespace FurtherTheory.TiltingField

open QuantumGroup Tilting Module

section Functionals

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]

/-- The functionals on a representation of the restricted quantum group that vanish on the images of
the `F_i^(r)`, `r ≠ 0`, and on the weight spaces of all weights except `z`. -/
def coinvariantDual (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (z : I → ℤ) : Submodule k (Module.Dual k V) where
  carrier := {φ | (∀ i (r : ℕ) (v : V), r ≠ 0 →
      φ (ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i r) v) = 0) ∧
    ∀ μ, μ ≠ z → ∀ v ∈ RestrictedUq.weightSpace ρ μ, φ v = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  add_mem' := fun {φ ψ} hφ hψ => ⟨fun i r v hr => by
      rw [LinearMap.add_apply, hφ.1 i r v hr, hψ.1 i r v hr, add_zero], fun μ hμ v hv => by
      rw [LinearMap.add_apply, hφ.2 μ hμ v hv, hψ.2 μ hμ v hv, add_zero]⟩
  smul_mem' := fun c φ hφ => ⟨fun i r v hr => by
      rw [LinearMap.smul_apply, hφ.1 i r v hr, smul_zero], fun μ hμ v hv => by
      rw [LinearMap.smul_apply, hφ.2 μ hμ v hv, smul_zero]⟩

variable {V' : Type*} [AddCommGroup V'] [Module k V']
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {ρ' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V'}

/-- The functionals `coinvariantDual` pull back under homomorphisms. -/
def coinvariantDual.comap {f : V' →ₗ[k] V} (hf : Hopf.IsRepHom ρ' ρ f) (z : I → ℤ) :
    coinvariantDual ρ z →ₗ[k] coinvariantDual ρ' z :=
  (f.dualMap ∘ₗ (coinvariantDual ρ z).subtype).codRestrict _ fun φ =>
    ⟨fun i r v hr => by
      change φ.1 (f (ρ' _ v)) = 0
      rw [hf.apply]
      exact φ.2.1 i r _ hr,
    fun μ hμ v hv => φ.2.2 μ hμ _ (RestrictedUq.map_weightSpace_le hf μ ⟨v, hv, rfl⟩)⟩

end Functionals

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- Let `V` be an extension of the Weyl module of highest weight `x` by an image of `V'`.  The
functionals of `V` of weight `z` that vanish on the images of the `F_i^(r)`, `r ≠ 0`, have at most
the dimension of those of `V'`, plus one if `z = x`. -/
theorem finrank_coinvariantDual_le {V V' : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup V'] [Module k V'] [Module.Finite k V']
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
    {ρ' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V'}
    (hρ : RestrictedUq.IsTypeOne ρ) {x : I → ℤ} {f : V' →ₗ[k] V}
    {g : V →ₗ[k] WeylModule C k ζ x} (hf : Hopf.IsRepHom ρ' ρ f)
    (hg : Hopf.IsRepHom ρ (WeylModule.action C k ζ x) g) (hs : Function.Surjective g)
    (hfg : LinearMap.ker g ≤ LinearMap.range f) (z : I → ℤ) [Decidable (z = x)] :
    finrank k (coinvariantDual ρ z) ≤
      finrank k (coinvariantDual ρ' z) + if z = x then 1 else 0 := by
  -- a weight vector above the highest weight vector
  obtain ⟨u, hu, hgu⟩ := hρ.exists_mem_weightSpace_of_surjective hg hs
    (WeylModule.highestWeightVector_mem_weightSpace C k ζ x)
  -- a functional that vanishes on the submodule and at `u` is zero
  have key (φ : Module.Dual k V) (hφ : φ ∈ coinvariantDual ρ z) (hφf : φ ∘ₗ f = 0)
      (hφu : φ u = 0) : φ = 0 := by
    have hker (v : V) (hv : g v = 0) : φ v = 0 := by
      obtain ⟨v', rfl⟩ := hfg hv
      exact LinearMap.congr_fun hφf v'
    have h (w : WeylModule C k ζ x) : ∀ v, g v = w → φ v = 0 := by
      refine WeylModule.induction_F C ζ x (p := fun w => ∀ v, g v = w → φ v = 0)
        (fun v hv => ?_) (fun a b ha hb v hv => ?_) (fun c a ha v hv => ?_)
        (fun i r a ha v hv => ?_) w
      · have h := hker (v - u) (by rw [map_sub, hv, hgu, sub_self])
        rwa [map_sub, hφu, sub_zero] at h
      · obtain ⟨v', rfl⟩ := hs a
        have h := hb (v - v') (by rw [map_sub, hv, add_sub_cancel_left])
        rwa [map_sub, ha v' rfl, sub_zero] at h
      · obtain ⟨v', rfl⟩ := hs a
        have h := hker (v - c • v') (by rw [map_sub, map_smul, hv, sub_self])
        rwa [map_sub, map_smul, ha v' rfl, smul_zero, sub_zero] at h
      · obtain ⟨v', rfl⟩ := hs a
        have h := hker (v - ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i r) v')
          (by rw [map_sub, hg.apply, hv, sub_self])
        rw [map_sub, sub_eq_zero] at h
        rw [h]
        rcases eq_or_ne r 0 with rfl | hr
        · rw [RestrictedUq.F_zero, map_one, Module.End.one_apply, ha v' rfl]
        · exact hφ.1 i r v' hr
    exact LinearMap.ext fun v => h _ v rfl
  let R := coinvariantDual.comap hf z
  have hR := LinearMap.finrank_range_add_finrank_ker (K := k) (V := coinvariantDual ρ z)
    (V₂ := coinvariantDual ρ' z) R
  have h1 : finrank k (LinearMap.range R) ≤ finrank k (coinvariantDual ρ' z) :=
    Submodule.finrank_le _
  have h2 : finrank k (LinearMap.ker R) ≤ if z = x then 1 else 0 := by
    let ev : LinearMap.ker R →ₗ[k] k :=
      (Module.Dual.eval k V u) ∘ₗ (coinvariantDual ρ z).subtype ∘ₗ (LinearMap.ker R).subtype
    have hev : Function.Injective ev := by
      intro φ ψ h
      have hφ : φ.1.1 ∘ₗ f = 0 := congrArg Subtype.val φ.2
      have hψ : ψ.1.1 ∘ₗ f = 0 := congrArg Subtype.val ψ.2
      refine Subtype.ext (Subtype.ext (sub_eq_zero.1 (key _ (sub_mem φ.1.2 ψ.1.2) ?_ ?_)))
      · rw [LinearMap.sub_comp, hφ, hψ, sub_zero]
      · rw [LinearMap.sub_apply, sub_eq_zero]
        exact h
    split_ifs with hz
    · exact (LinearMap.finrank_le_finrank_of_injective hev).trans_eq (finrank_self k)
    · have h0 : ev = 0 := LinearMap.ext fun φ => φ.1.2.2 x (Ne.symm hz) u hu
      have : Subsingleton (LinearMap.ker R) := ⟨fun a b => hev (by rw [h0]; rfl)⟩
      rw [finrank_zero_of_subsingleton]
  omega

/-- **A bound from functionals.**  In a finite-dimensional module of type 1 with a Weyl filtration
the functionals that vanish on the images of the `F_i^(r)`, `r ≠ 0`, have dominant weights, and the
sum over the weights `z` of the number of independent such functionals times the dimension of the
Weyl module of highest weight `z` is at most the dimension of the module. -/
theorem sum_finrank_coinvariantDual_mul_le {V : Type*} [AddCommGroup V]
    [Module k V] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]
    (hV : RestrictedUq.IsTypeOne (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (h : HasWeylFiltration C k ζ V) :
    (∀ z, ¬ C.IsDominant z → finrank k (coinvariantDual (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) z) = 0) ∧
    ∀ Z : Finset (I → ℤ), ∑ z ∈ Z, finrank k (coinvariantDual (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) z) *
        finrank k (WeylModule C k ζ z) ≤ finrank k V := by
  classical
  have h' : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
    (fun x : {x : I → ℤ // C.IsDominant x} => WeylModule C k ζ x.1) V := h
  rw [hasFiltration_iff_reflTransGen] at h'
  have key : ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V,
      Relation.ReflTransGen (IsFiltrationStep
        fun x : {x : I → ℤ // C.IsDominant x} => WeylModule C k ζ x.1) ⊥ N →
      (∀ z, ¬ C.IsDominant z → finrank k (coinvariantDual (Algebra.lsmul k k N :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N) z) = 0) ∧
      ∀ Z : Finset (I → ℤ), ∑ z ∈ Z, finrank k (coinvariantDual (Algebra.lsmul k k N :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N) z) *
          finrank k (WeylModule C k ζ z) ≤ finrank k N := by
    intro N hN
    induction hN with
    | refl =>
      have : Subsingleton (Module.Dual k
          (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V)) := inferInstance
      have h0 (z : I → ℤ) : finrank k (coinvariantDual (Algebra.lsmul k k
          (⊥ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V) :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) z) = 0 :=
        finrank_zero_of_subsingleton
      exact ⟨fun z _ => h0 z, fun Z => by simp [h0]⟩
    | @tail N N' _ hstep ih =>
      obtain ⟨hle, x, ⟨e⟩⟩ := hstep
      have hfin : Module.Finite k N := finite_submodule N
      have hfin' : Module.Finite k N' := finite_submodule N'
      have hN' : RestrictedUq.IsTypeOne (Algebra.lsmul k k N' :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N') :=
        RestrictedUq.IsTypeOne.of_injective (f := N'.subtype.restrictScalars k)
          (fun a => LinearMap.ext fun w => rfl) N'.injective_subtype hV
      have h1 (z : I → ℤ) := finrank_coinvariantDual_le C ζ hN' (x := x.1)
        (f := (Submodule.inclusion hle).restrictScalars k)
        (g := (e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ).restrictScalars k)
        (ρ' := Algebra.lsmul k k N)
        (fun a => LinearMap.ext fun w => rfl)
        (fun a => LinearMap.ext fun w => (e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ).map_smul a w)
        (e.surjective.comp (Submodule.mkQ_surjective _)) (by
          intro y hy
          have hy' : e ((N.submoduleOf N').mkQ y) = 0 := hy
          rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            at hy'
          exact ⟨⟨y.1, hy'⟩, rfl⟩) z
      have h2 := finrank_subquotient_add (k := k) hle
      rw [(e.restrictScalars k).finrank_eq] at h2
      refine ⟨fun z hz => ?_, fun Z => ?_⟩
      · have h3 := h1 z
        rwa [ih.1 z hz, if_neg (fun h : z = x.1 => hz (h ▸ x.2)), add_zero, Nat.le_zero] at h3
      · refine (Finset.sum_le_sum fun z _ => Nat.mul_le_mul_right _ (h1 z)).trans ?_
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
        rw [← h2, add_comm]
        refine add_le_add ?_ (ih.2 Z)
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
  obtain ⟨h1, h2⟩ := key ⊤ h'
  have h3 (z : I → ℤ) := LinearMap.finrank_le_finrank_of_injective
    (f := coinvariantDual.comap (ρ := (Algebra.lsmul k k V :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
      (ρ' := Algebra.lsmul k k (⊤ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V))
      (f := (Submodule.subtype ⊤).restrictScalars k) (fun a => LinearMap.ext fun w => rfl) z)
    fun φ ψ h => Subtype.ext (LinearMap.ext fun v =>
      LinearMap.congr_fun (congrArg Subtype.val h) ⟨v, trivial⟩)
  refine ⟨fun z hz => Nat.le_zero.1 ((h3 z).trans_eq (h1 z hz)), fun Z => ?_⟩
  refine (Finset.sum_le_sum fun z _ => Nat.mul_le_mul_right _ (h3 z)).trans ((h2 Z).trans_eq ?_)
  exact ((Submodule.topEquiv (R := RestrictedUq (RootDatum.rootLattice C) k ζ)
    (M := V)).restrictScalars k).finrank_eq

end FurtherTheory.TiltingField

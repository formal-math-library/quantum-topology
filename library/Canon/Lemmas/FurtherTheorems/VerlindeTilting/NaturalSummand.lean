/-
In rank one the tilting modules are the direct summands of sums of tensor powers of the natural
module.
-/
import Canon.Lemmas.Tilting.RankOneExistence
import Canon.Lemmas.BraidRep.Basic

/-!
# Tilting modules and tensor powers of the natural module, in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field of
characteristic zero, roots of unity included, and let `W` be its natural module, the Weyl module
of highest weight `1`.

* `FurtherTheorems.VerlindeTilting.IsNaturalSummand C ζ M`: the finite-dimensional representation `M`
  is a direct summand of a finite direct sum of tensor powers of `W`.
* `FurtherTheorems.VerlindeTilting.isTilting_tensorPow_natural`: the tensor power `W^{⊗ n}` is a
  tilting module with greatest weight `n`.
* `FurtherTheorems.VerlindeTilting.isTilting_iff_isNaturalSummand`: a finite-dimensional
  representation is a tilting module, that is of type 1 with a Weyl filtration and a dual Weyl
  filtration, if and only if it is such a direct summand.
-/

namespace FurtherTheorems.VerlindeTilting

open Tilting QuantumGroup CategoryTheory MonoidalCategory

universe u

variable {I : Type} [Unique I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- A finite-dimensional representation `M` of the restricted quantum group of rank one is a
*natural summand* when its identity is a finite sum of morphisms that factor through tensor powers
of the natural module; equivalently, when it is a direct summand of a finite direct sum of such
tensor powers. -/
def IsNaturalSummand (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → ℕ)
    (i : ∀ j, M ⟶ BraidRep.tensorPow (rankOneWeyl C ζ 1) (a j))
    (p : ∀ j, BraidRep.tensorPow (rankOneWeyl C ζ 1) (a j) ⟶ M), ∑ j, i j ≫ p j = 𝟙 M

variable {C ζ} {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}

/-- A retract of a natural summand is a natural summand. -/
theorem IsNaturalSummand.of_retract (hN : IsNaturalSummand C ζ N) (f : M ⟶ N) (g : N ⟶ M)
    (h : f ≫ g = 𝟙 M) : IsNaturalSummand C ζ M := by
  obtain ⟨J, _, a, i, p, hs⟩ := hN
  refine ⟨J, inferInstance, a, fun j => f ≫ i j, fun j => p j ≫ g, ?_⟩
  have e : ∑ j, (f ≫ i j) ≫ p j ≫ g = f ≫ (∑ j, i j ≫ p j) ≫ g := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
  rw [e, hs, Category.id_comp, h]

/-- The direct sum of two natural summands is a natural summand. -/
theorem IsNaturalSummand.prod (hM : IsNaturalSummand C ζ M) (hN : IsNaturalSummand C ζ N) :
    IsNaturalSummand C ζ (Hopf.FDRep.prod M N) := by
  obtain ⟨J, _, a, i, p, hs⟩ := hM
  obtain ⟨J', _, a', i', p', hs'⟩ := hN
  let fst : Hopf.FDRep.prod M N ⟶ M := ⟨LinearMap.fst k M.V N.V, Hopf.isRepHom_fst M.ρ N.ρ⟩
  let snd : Hopf.FDRep.prod M N ⟶ N := ⟨LinearMap.snd k M.V N.V, Hopf.isRepHom_snd M.ρ N.ρ⟩
  let inl : M ⟶ Hopf.FDRep.prod M N := ⟨LinearMap.inl k M.V N.V, Hopf.isRepHom_inl M.ρ N.ρ⟩
  let inr : N ⟶ Hopf.FDRep.prod M N := ⟨LinearMap.inr k M.V N.V, Hopf.isRepHom_inr M.ρ N.ρ⟩
  have key : fst ≫ inl + snd ≫ inr = 𝟙 (Hopf.FDRep.prod M N) :=
    Hopf.FDRep.hom_ext (LinearMap.ext fun v => Prod.ext (add_zero v.1) (zero_add v.2))
  refine ⟨J ⊕ J', inferInstance, Sum.elim a a', fun j => match j with
      | .inl j => fst ≫ i j
      | .inr j => snd ≫ i' j, fun j => match j with
      | .inl j => p j ≫ inl
      | .inr j => p' j ≫ inr, ?_⟩
  rw [Fintype.sum_sum_type]
  have e : ∑ j, (fst ≫ i j) ≫ p j ≫ inl = fst ≫ (∑ j, i j ≫ p j) ≫ inl := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
  have e' : ∑ j, (snd ≫ i' j) ≫ p' j ≫ inr = snd ≫ (∑ j, i' j ≫ p' j) ≫ inr := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
  rw [hs, Category.id_comp] at e
  rw [hs', Category.id_comp] at e'
  exact (congrArg₂ (· + ·) e e').trans key

variable (C ζ)

/-- The `n`-th tensor power of the natural module is a tilting module with greatest weight `n`. -/
theorem isTilting_tensorPow_natural (n : ℕ) :
    isTilting C ζ (BraidRep.tensorPow (rankOneWeyl C ζ 1) n) ∧
      RestrictedUq.weightSpace (BraidRep.tensorPow (rankOneWeyl C ζ 1) n).ρ (fun _ => (n : ℤ)) ≠
        ⊥ ∧
      ∀ y : I → ℤ, RestrictedUq.weightSpace (BraidRep.tensorPow (rankOneWeyl C ζ 1) n).ρ y ≠ ⊥ →
        (fun _ => (n : ℤ)) - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  induction n with
  | zero =>
    have h0 : (fun _ => ((0 : ℕ) : ℤ) : I → ℤ) = 0 := funext fun i => Nat.cast_zero
    refine ⟨isTilting_unit_of_unique C ζ, ?_, fun y hy => ?_⟩
    · rw [h0]
      exact fun h => top_ne_bot ((weightSpace_trivialRep_zero C k ζ).symm.trans h)
    · rw [h0, eq_zero_of_weightSpace_trivialRep_ne_bot C ζ hy, sub_zero]
      exact zero_mem _
  | succ n ih =>
    obtain ⟨hM, hx, hmax⟩ := ih
    have h1 : isTilting C ζ (rankOneWeyl C ζ 1) :=
      ⟨isTypeOne_weylModule_of_unique C k ζ _ 1 rfl, isTilting_natural C k ζ _ Nat.cast_one⟩
    obtain ⟨hw, hwmax⟩ := weightSpace_rankOneWeyl_ne_bot_and_sub_mem_closure C ζ 1
    have e : ((fun _ => ((1 : ℕ) : ℤ)) + fun _ => (n : ℤ) : I → ℤ) =
        fun _ => ((n + 1 : ℕ) : ℤ) := funext fun i => by
      rw [Pi.add_apply]
      push_cast
      ring
    have h := RestrictedUq.weightSpace_tensorRep_add_ne_bot_and_sub_mem_closure h1.1 hM.1
      hw hwmax hx hmax
    rw [e] at h
    exact ⟨isTilting_tensorObj C ζ h1 hM, h⟩

/-- For finitely many morphisms that factor through tilting modules, their sum factors through one
tilting module. -/
theorem exists_isTilting_comp_eq_sum {J : Type} (s : Finset J)
    (B : J → Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (hB : ∀ j, isTilting C ζ (B j)) (i : ∀ j, M ⟶ B j) (p : ∀ j, B j ⟶ M) :
    ∃ (T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) (f : M ⟶ T) (g : T ⟶ M),
      isTilting C ζ T ∧ f ≫ g = ∑ j ∈ s, i j ≫ p j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨𝟙_ _, 0, 0, isTilting_unit_of_unique C ζ, by simp⟩
  | insert j s hj ih =>
    obtain ⟨T, f, g, hT, h⟩ := ih
    refine ⟨Hopf.FDRep.prod T (B j), ⟨f.1.prod (i j).1, fun a => ?_⟩,
      ⟨g.1.coprod (p j).1, fun a => ?_⟩, (isTilting_prod_iff C ζ _ _).2 ⟨hT, hB j⟩, ?_⟩
    · exact LinearMap.ext fun v => Prod.ext (f.2.apply a v) ((i j).2.apply a v)
    · exact LinearMap.ext fun v => by
        change g.1 (T.ρ a v.1) + (p j).1 ((B j).ρ a v.2) = M.ρ a (g.1 v.1 + (p j).1 v.2)
        rw [map_add, g.2.apply, (p j).2.apply]
    · rw [Finset.sum_insert hj, ← h, add_comm]
      exact Hopf.FDRep.hom_ext (LinearMap.ext fun v => rfl)

/-- A retract of a tilting module is a tilting module. -/
theorem isTilting_of_retract (hN : isTilting C ζ N) (f : M ⟶ N) (g : N ⟶ M) (h : f ≫ g = 𝟙 M) :
    isTilting C ζ M := by
  have hv : ∀ v, g.1 (f.1 v) = v := fun v => LinearMap.congr_fun (congrArg Subtype.val h) v
  have hinj : Function.Injective f.1 := fun v w hvw => by rw [← hv v, hvw, hv]
  have hc : IsCompl (LinearMap.range f.1) (LinearMap.ker g.1) := by
    refine ⟨disjoint_iff_inf_le.2 ?_, codisjoint_iff_le_sup.2 fun w _ => ?_⟩
    · rintro _ ⟨⟨v, rfl⟩, hk⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hv] at hk
      rw [Submodule.mem_bot, hk, map_zero]
    · refine Submodule.mem_sup.2 ⟨f.1 (g.1 w), ⟨_, rfl⟩, w - f.1 (g.1 w), ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hv, sub_self]
  have iso : Hopf.FDRep.prod
      (Hopf.FDRep.sub N (LinearMap.range f.1) (Hopf.FDRep.isStable_range f))
      (Hopf.FDRep.sub N (LinearMap.ker g.1) (Hopf.FDRep.isStable_ker g)) ≅ N :=
    Hopf.FDRep.isoOfLinearEquiv (Submodule.prodEquivOfIsCompl _ _ hc)
      (fun a => LinearMap.ext fun p => (map_add (N.ρ a) p.1.1 p.2.1).symm)
  have hT := ((isTilting_prod_iff C ζ _ _).1 (isTilting_of_iso C ζ iso.symm hN)).1
  have iso' : M ≅ Hopf.FDRep.sub N (LinearMap.range f.1) (Hopf.FDRep.isStable_range f) :=
    Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofInjective f.1 hinj)
      (fun a => LinearMap.ext fun v => Subtype.ext (f.2.apply a v))
  exact isTilting_of_iso C ζ iso'.symm hT

/-- Every indecomposable tilting module of rank one is a natural summand: it is the summand of
greatest weight of a tensor power of the natural module. -/
theorem isNaturalSummand_of_isIndecomposableTilting {x : I → ℤ}
    (h : IsIndecomposableTilting C ζ x M) : IsNaturalSummand C ζ M := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x default = n :=
    ⟨(x default).toNat, (Int.toNat_of_nonneg
      (isDominant_of_isIndecomposableTilting C ζ h default)).symm⟩
  have hxn : x = fun _ => (n : ℤ) := funext fun i => by rw [Unique.eq_default i, hn]
  obtain ⟨hT, h1, h2⟩ := isTilting_tensorPow_natural C ζ n
  obtain ⟨M', hM', hQ⟩ := exists_isIndecomposableTilting_of_greatest C ζ (IsNaturalSummand C ζ)
    (fun A B hAB => ⟨hAB.of_retract ⟨LinearMap.inl k A.V B.V, Hopf.isRepHom_inl A.ρ B.ρ⟩
        ⟨LinearMap.fst k A.V B.V, Hopf.isRepHom_fst A.ρ B.ρ⟩
        (Hopf.FDRep.hom_ext (LinearMap.ext fun v => rfl)),
      hAB.of_retract ⟨LinearMap.inr k A.V B.V, Hopf.isRepHom_inr A.ρ B.ρ⟩
        ⟨LinearMap.snd k A.V B.V, Hopf.isRepHom_snd A.ρ B.ρ⟩
        (Hopf.FDRep.hom_ext (LinearMap.ext fun v => rfl))⟩)
    (fun A B ⟨e⟩ hB => hB.of_retract e.hom e.inv e.hom_inv_id) _ hT
    ⟨Unit, inferInstance, fun _ => n, fun _ => 𝟙 _, fun _ => 𝟙 _, by simp⟩ _ h1 h2
  obtain ⟨e⟩ := nonempty_iso_of_isIndecomposableTilting C ζ (hxn ▸ h) hM'
  exact hQ.of_retract e.hom e.inv e.hom_inv_id

/-- In rank one, over a field of characteristic zero and at every value of the parameter, a
finite-dimensional representation is a tilting module, that is of type 1 with a Weyl filtration
and a dual Weyl filtration, if and only if it is a direct summand of a finite direct sum of tensor
powers of the natural module. -/
theorem isTilting_iff_isNaturalSummand :
    isTilting C ζ M ↔ IsNaturalSummand C ζ M := by
  constructor
  · intro hM
    refine isTilting_induction C ζ (IsNaturalSummand C ζ) (fun A hA => ?_)
      (fun x A hA => isNaturalSummand_of_isIndecomposableTilting C ζ hA)
      (fun A B hA hB => hA.prod hB)
      (fun A B ⟨e⟩ hA => hA.of_retract e.inv e.hom e.inv_hom_id) M hM
    exact ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun _ => 0,
      Hopf.FDRep.hom_ext (LinearMap.ext fun v => Subsingleton.elim _ _)⟩
  · rintro ⟨J, _, a, i, p, h⟩
    obtain ⟨T, f, g, hT, hfg⟩ := exists_isTilting_comp_eq_sum C ζ Finset.univ _
      (fun j => (isTilting_tensorPow_natural C ζ (a j)).1) i p
    exact isTilting_of_retract C ζ hT f g (hfg.trans h)

end FurtherTheorems.VerlindeTilting

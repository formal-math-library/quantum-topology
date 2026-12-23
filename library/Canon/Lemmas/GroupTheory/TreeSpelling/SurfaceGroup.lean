/-
Surface groups are locally indicable.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.CoprodTree
import Canon.Lemmas.GroupTheory.TreeSpelling.Quotient
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Surface groups are locally indicable

If `A` and `B` are locally indicable, and `u` in `A` and `v` in `B` are not trivial, the element
`u * v` of `A * B` is primitive on an axis of length two, so the quotient by its normal closure is
locally indicable.  So the group of a closed orientable surface of genus at least two is locally
indicable, and the torus group is free abelian.

## Main results

* `TreeSpelling.isLocallyIndicable_coprod_quotient`: one-relator products of two letters.
* `TreeSpelling.isLocallyIndicable_orientableWord`: surface groups.
* `TreeSpelling.exists_not_commute_orientableWord`: genus at least two is not abelian.
* `TreeSpelling.IsLocallyIndicable.not_isOfFinOrder`: there is no torsion.

This file contains lemmas and auxiliary definitions only.
-/

open Monoid NormalSurfaces.Haken Port.SurfaceWord
open scoped commutatorElement

namespace TreeSpelling

/-- A locally indicable group has no torsion. -/
theorem IsLocallyIndicable.not_isOfFinOrder {A : Type*} [Group A] (hA : IsLocallyIndicable A)
    {x : A} (hx : x ≠ 1) : ¬IsOfFinOrder x := by
  intro hfin
  obtain ⟨n, hn, hxn⟩ := hfin.exists_pow_eq_one
  obtain ⟨ψ, hψ⟩ := hA (Subgroup.zpowers x) ⟨{x}, by simp [Subgroup.zpowers_eq_closure]⟩
    fun h => hx (Subgroup.zpowers_eq_bot.1 h)
  refine hψ (MonoidHom.ext fun y => ?_)
  obtain ⟨k, hk⟩ := y.2
  have hy : y ^ n = 1 := Subtype.ext (by
    show (y : A) ^ n = 1
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxn, one_zpow])
  exact (pow_eq_one_iff_left hn.ne').1 (by rw [← map_pow, hy, map_one])

/-- A group that embeds in a product of infinite cyclic groups is locally indicable. -/
theorem isLocallyIndicable_pi_int (ι : Type*) :
    IsLocallyIndicable (Multiplicative (ι → ℤ)) := by
  intro H _ hne
  obtain ⟨⟨h, hh⟩, hne⟩ := H.ne_bot_iff_exists_ne_one.1 hne
  obtain ⟨i, hi⟩ : ∃ i, h.toAdd i ≠ 0 := by
    by_contra! h0
    exact hne (Subtype.ext (Multiplicative.toAdd.injective (funext h0)))
  refine ⟨MonoidHom.mk' (fun x : H => Multiplicative.ofAdd ((x : Multiplicative (ι → ℤ)).toAdd i))
    fun a b => rfl, fun h1 => hi ?_⟩
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h1 ⟨h, hh⟩)

/-- **One-relator products of two letters.** -/
theorem isLocallyIndicable_coprod_quotient {A B : Type*} [Group A] [Group B]
    (hA : IsLocallyIndicable A) (hB : IsLocallyIndicable B) {u : A} {v : B} (hu : u ≠ 1)
    (hv : v ≠ 1) :
    IsLocallyIndicable (Coprod A B ⧸
      Subgroup.normalClosure ({Coprod.inl u * Coprod.inr v} : Set (Coprod A B))) := by
  set r : Coprod A B := Coprod.inl u * Coprod.inr v with hr
  let p : List (Coprod A B × Bool) := [(Coprod.inl u, true), (r, false)]
  obtain ⟨X, hper, hdart⟩ := (CoprodTree.tree A B).exists_axis_of_walk (r := r)
    (x := .inl ((1 : Coprod A B) : _ ⧸ _)) (p := p)
    ⟨congrArg Sum.inl (QuotientGroup.eq.2 (by simp)),
      congrArg Sum.inr (QuotientGroup.eq.2 ⟨v⁻¹, by simp [hr, mul_assoc]⟩),
      congrArg Sum.inl (QuotientGroup.eq.2 (by simp))⟩
    (List.isChain_pair.2 fun h => hv ((map_eq_one_iff _ Coprod.inr_injective).1
      (mul_eq_left.1 h.symm)))
    (List.cons_ne_nil _ _) fun h => hu ((map_eq_one_iff _ Coprod.inl_injective).1
      (mul_eq_left.1 h))
  refine X.isLocallyIndicable_quotient ?_ (CoprodTree.stabilizer_isLocallyIndicable hA hB)
  intro g τ hg
  rw [hper]
  by_contra hodd
  have h0 : (X.dart 0).2 = true := congrArg Prod.snd (hdart 0 (by simp [p]))
  have h1 : (X.dart 1).2 = false := congrArg Prod.snd (hdart 1 (by simp [p]))
  have hm := congrArg Prod.snd (X.translates_zpow (τ / 2) 1)
  have hg0 := congrArg Prod.snd (hg 0)
  rw [moveDart_snd, hper] at hm
  rw [moveDart_snd, h0, zero_add] at hg0
  rw [h1, show (1 : ℤ) + τ / 2 * ((p.length : ℕ) : ℤ) = τ by simp [p] at *; omega, ← hg0] at hm
  exact Bool.false_ne_true hm

/-- The quotient of a free group by a product of `g` commutators. -/
theorem isLocallyIndicable_orientableWord (g : ℕ) :
    IsLocallyIndicable (FreeGroup (Fin g × Fin 2) ⧸
      Subgroup.normalClosure ({orientableWord g} : Set (FreeGroup (Fin g × Fin 2)))) := by
  match g with
  | 0 =>
    intro H _ hne
    exact absurd ((Subgroup.eq_bot_iff_forall H).2 fun x _ => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      rw [Subsingleton.elim y 1]
      rfl) hne
  | 1 =>
    -- the torus
    let Q := FreeGroup (Fin 1 × Fin 2) ⧸
      Subgroup.normalClosure ({orientableWord 1} : Set (FreeGroup (Fin 1 × Fin 2)))
    let a : Fin 2 → Q := fun i => QuotientGroup.mk (FreeGroup.of ((0 : Fin 1), i))
    have hab : Commute (a 0) (a 1) := by
      refine (commutatorElement_eq_one_iff_commute (g₁ := a 0) (g₂ := a 1)).1 ?_
      rw [commutatorElement_def]
      refine Eq.trans ?_ ((QuotientGroup.eq_one_iff (orientableWord 1)).2
        (Subgroup.subset_normalClosure rfl))
      simp [orientableWord, a, commutatorElement_def]
      rfl
    let ab : FreeGroup (Fin 1 × Fin 2) →* Multiplicative (Fin 2 → ℤ) :=
      FreeGroup.lift fun x => Multiplicative.ofAdd (Pi.single x.2 1)
    let f : Q →* Multiplicative (Fin 2 → ℤ) := QuotientGroup.lift _ ab
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 (by
        simp [ab, orientableWord, commutatorElement_def]))))
    let back : Multiplicative (Fin 2 → ℤ) →* Q :=
      MonoidHom.mk' (fun z => a 0 ^ z.toAdd 0 * a 1 ^ z.toAdd 1) fun y z => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, mul_assoc]
        rw [← mul_assoc (a 0 ^ z.toAdd 0) (a 1 ^ y.toAdd 1), (hab.zpow_zpow _ _).eq, mul_assoc]
    have hback : back.comp f = MonoidHom.id Q := by
      refine QuotientGroup.monoidHom_ext _ (FreeGroup.ext_hom _ _ fun x => ?_)
      obtain ⟨i, j⟩ := x
      obtain rfl : i = 0 := Subsingleton.elim _ _
      fin_cases j <;> simp [f, ab, back, a] <;> rfl
    exact (isLocallyIndicable_pi_int (Fin 2)).of_injective f
      fun x y h => (DFunLike.congr_fun hback x).symm.trans
        ((congrArg back h).trans (DFunLike.congr_fun hback y))
  | g + 2 =>
    -- one handle and the others
    let F₁ := FreeGroup (Fin 2)
    let F₂ := FreeGroup (Fin (g + 1) × Fin 2)
    let φ : FreeGroup (Fin (g + 2) × Fin 2) →* Coprod F₁ F₂ := FreeGroup.lift fun x =>
      Fin.cases (Coprod.inl (FreeGroup.of x.2)) (fun j => Coprod.inr (FreeGroup.of (j, x.2))) x.1
    let ψ : Coprod F₁ F₂ →* FreeGroup (Fin (g + 2) × Fin 2) :=
      Coprod.lift (FreeGroup.map fun i => (0, i)) (FreeGroup.map fun x => (x.1.succ, x.2))
    have hψφ : ψ.comp φ = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun ⟨i, j⟩ => by
      induction i using Fin.cases <;> simp [φ, ψ, F₁, F₂]
    have hφψ : φ.comp ψ = MonoidHom.id _ := Coprod.hom_ext
      (FreeGroup.ext_hom _ _ fun i => by simp [φ, ψ, F₁])
      (FreeGroup.ext_hom _ _ fun i => by simp [φ, ψ, F₂])
    let e : FreeGroup (Fin (g + 2) × Fin 2) ≃* Coprod F₁ F₂ :=
      MonoidHom.toMulEquiv φ ψ hψφ hφψ
    set u : F₁ := ⁅(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1⁆
    have he : e (orientableWord (g + 2)) = Coprod.inl u * Coprod.inr (orientableWord (g + 1)) := by
      show φ _ = _
      rw [orientableWord, map_list_prod, List.map_ofFn, List.ofFn_succ, List.prod_cons,
        orientableWord, map_list_prod, List.map_ofFn]
      congr 1
      · simp [φ, u, commutatorElement_def, F₁, map_mul, map_inv]
      · congr 1
        refine congrArg List.ofFn (funext fun i => ?_)
        simp [φ, commutatorElement_def, F₂]
    have hu : u ≠ 1 := fun h => by
      have h' := congrArg (FreeGroup.lift ![(DihedralGroup.sr 0 : DihedralGroup 4), .r 1]) h
      simp only [u, map_commutatorElement, map_one, FreeGroup.lift_apply_of] at h'
      exact absurd h' (by decide)
    have hv : orientableWord (g + 1) ≠ 1 := fun h => hu <| by
      have h' := congrArg (FreeGroup.lift fun x : Fin (g + 1) × Fin 2 =>
        if x.1 = 0 then (FreeGroup.of x.2 : F₁) else 1) h
      rw [map_one, orientableWord, map_list_prod, List.map_ofFn, List.ofFn_succ, List.prod_cons,
        List.prod_eq_one fun p hp => ?_, mul_one] at h'
      · simpa [u, map_commutatorElement] using h'
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        simp [map_commutatorElement, Fin.succ_ne_zero]
    refine IsLocallyIndicable.of_injective
      (isLocallyIndicable_coprod_quotient (isLocallyIndicable_freeGroup _)
        (isLocallyIndicable_freeGroup _) hu hv)
      (QuotientGroup.congr _ _ e ?_).toMonoidHom
      (QuotientGroup.congr _ _ e ?_).injective
    all_goals refine (Subgroup.map_normalClosure _ _ e.surjective).trans ?_
    all_goals rw [Set.image_singleton]
    all_goals exact congrArg (fun z => Subgroup.normalClosure {z}) he

/-- The group of genus at least two is not abelian. -/
theorem exists_not_commute_orientableWord {g : ℕ} (hg : 2 ≤ g) :
    ∃ x y : FreeGroup (Fin g × Fin 2) ⧸
      Subgroup.normalClosure ({orientableWord g} : Set (FreeGroup (Fin g × Fin 2))),
      ¬Commute x y := by
  let i₀ : Fin g := ⟨0, by omega⟩
  let i₁ : Fin g := ⟨1, by omega⟩
  let f : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift fun x =>
    if x.2 = 0 then (if x.1 = i₀ then .of 0 else if x.1 = i₁ then .of 1 else 1) else 1
  have hf : f (orientableWord g) = 1 := by
    rw [orientableWord, map_list_prod]
    refine List.prod_eq_one fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    simp [map_commutatorElement, f]
  let F := QuotientGroup.lift _ f (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 hf)))
  refine ⟨QuotientGroup.mk (FreeGroup.of (i₀, 0)), QuotientGroup.mk (FreeGroup.of (i₁, 0)),
    fun hc => ?_⟩
  have hne : i₁ ≠ i₀ := Fin.ne_of_val_ne Nat.one_ne_zero
  have h := congrArg (FreeGroup.lift ![(DihedralGroup.sr 0 : DihedralGroup 4), .r 1])
    (hc.map F).eq
  simp [F, f, hne] at h
  exact absurd h (by decide)

end TreeSpelling

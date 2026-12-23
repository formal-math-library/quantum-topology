import Canon.DerivedGeometry.QuasiCoherentComplexes

/-!
# Multilinear maps of complexes with the variables in another order

Two numberings of a finite family of complexes give two orders of the variables of a multilinear
map.  The change from one to the other multiplies the values by the Koszul sign of the variables
that are exchanged.

## Main definitions and results

* `FurtherNotions.KFlatTuples.reorder`: a multilinear map with the variables in another order.
* `FurtherNotions.KFlatTuples.reorder_app`: its values.
* `FurtherNotions.KFlatTuples.reorder_reorder`: changes of order compose.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ComplexMultilinearMap

noncomputable section

namespace FurtherNotions.KFlatTuples

/-- A sum over pairs is even if the terms of equal entries are even and exchanging the entries of a
pair changes its term by an even number. -/
theorem even_sum_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {A : ι → ι → ℤ}
    (h : ∀ p, Even (A p p)) (h' : ∀ p q, p ≠ q → Even (A p q + A q p)) :
    Even (∑ p ∈ s, ∑ q ∈ s, A p q) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∑ p ∈ insert a s, ∑ q ∈ insert a s, A p q =
        A a a + (∑ q ∈ s, (A a q + A q a)) + ∑ p ∈ s, ∑ q ∈ s, A p q := by
      simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
      ring
    rw [hs]
    have hq : Even (∑ q ∈ s, (A a q + A q a)) :=
      Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun q hq =>
        h' a q fun e => ha (e ▸ hq)
    exact ((h a).add hq).add ih

variable {X Y : Scheme.{u}} {f : Y ⟶ X} {I κ κ' κ'' : Type} [Fintype κ] [LinearOrder κ]
  [Fintype κ'] [LinearOrder κ'] [Fintype κ''] [LinearOrder κ''] (e : κ ≃ I) (e' : κ' ≃ I)
  (e'' : κ'' ≃ I) {K : I → CochainComplex X.Modules ℤ} {L : CochainComplex Y.Modules ℤ}

omit [Fintype κ] [LinearOrder κ] in
/-- Sections of complexes numbered by `e` come from sections of the complexes. -/
theorem exists_sections {U : X.Opens} (x : ∀ a, GradedSection (K (e a)) U) :
    ∃ x' : ∀ i, GradedSection (K i) U, (fun a => x' (e a)) = x :=
  ⟨e.piCongrLeft _ x, funext (e.piCongrLeft_apply_apply (fun i => GradedSection (K i) U) x)⟩

/-- Two multilinear maps with the same values on sections of the complexes are equal. -/
theorem ext_sections {ψ ψ' : ComplexMultilinearMap f (fun a => K (e a)) L}
    (h : ∀ U (x : ∀ i, GradedSection (K i) U) n,
      ψ.app U (fun a => x (e a)) n = ψ'.app U (fun a => x (e a)) n) : ψ = ψ' := by
  ext U x n
  obtain ⟨x, rfl⟩ := exists_sections e x
  exact h U x n

/-- The values of a multilinear map with the variables in another order. -/
def reorderApp (ψ : ComplexMultilinearMap f (fun a => K (e a)) L) (U : X.Opens)
    (x : ∀ a, GradedSection (K (e' a)) U) (n : ℤ) : Γ(L.X n, f ⁻¹ᵁ U) :=
  (koszulExponent (fun a => e.symm (e' a)) fun a => (x a).1).negOnePow •
    ψ.app U (fun a => e'.piCongrLeft (fun i => GradedSection (K i) U) x (e a)) n

/-- The values on sections of the complexes. -/
theorem reorderApp_sections (ψ : ComplexMultilinearMap f (fun a => K (e a)) L) (U : X.Opens)
    (x : ∀ i, GradedSection (K i) U) (n : ℤ) :
    reorderApp e e' ψ U (fun a => x (e' a)) n =
      (koszulExponent (fun a => e.symm (e' a)) fun a => (x (e' a)).1).negOnePow •
        ψ.app U (fun a => x (e a)) n := by
  have h : e'.piCongrLeft (fun i => GradedSection (K i) U) (fun a => x (e' a)) = x :=
    (e'.piCongrLeft _).apply_symm_apply x
  rw [reorderApp, h]

/-- The values after a change of one variable. -/
theorem reorderApp_update (ψ : ComplexMultilinearMap f (fun a => K (e a)) L) (U : X.Opens)
    (x : ∀ i, GradedSection (K i) U) (a : κ) (a' : κ') (h : e' a' = e a)
    (v : GradedSection (K (e' a')) U) (n : ℤ) :
    reorderApp e e' ψ U (Function.update (fun b => x (e' b)) a' v) n =
      (koszulExponent (fun b => e.symm (e' b))
        (Function.update (fun b => (x (e' b)).1) a' v.1)).negOnePow •
        ψ.app U (Function.update (fun b => x (e b)) a (h ▸ v)) n := by
  classical
  have h₀ : Function.update (fun b => x (e' b)) a' v =
      fun b => Function.update x (e' a') v (e' b) :=
    (Function.update_comp_eq_of_injective' x e'.injective a' v).symm
  have h₁ : (fun b => (Function.update x (e' a') v (e' b)).1) =
      Function.update (fun b => (x (e' b)).1) a' v.1 := by
    funext b
    by_cases hb : b = a'
    · subst hb; simp
    · rw [Function.update_of_ne hb, Function.update_of_ne (e'.injective.ne hb)]
  have h₂ : (fun b => Function.update x (e' a') v (e b)) =
      Function.update (fun b => x (e b)) a (h ▸ v) := by
    refine Eq.trans ?_ (Function.update_comp_eq_of_injective' x e.injective a (h ▸ v))
    generalize e a = i at h
    subst h
    rfl
  rw [h₀, reorderApp_sections, h₁, h₂]

/-- The values are additive in each variable. -/
theorem reorderApp_add (ψ : ComplexMultilinearMap f (fun a => K (e a)) L) (U : X.Opens)
    (x : ∀ a, GradedSection (K (e' a)) U) (a : κ') (m : ℤ) (v w : Γ((K (e' a)).X m, U)) (n : ℤ) :
    reorderApp e e' ψ U (Function.update x a ⟨m, v + w⟩) n =
      reorderApp e e' ψ U (Function.update x a ⟨m, v⟩) n +
        reorderApp e e' ψ U (Function.update x a ⟨m, w⟩) n := by
  obtain ⟨x, rfl⟩ := exists_sections e' x
  obtain ⟨b, hb⟩ := e.surjective (e' a)
  rw [reorderApp_update e e' ψ U x b a hb.symm, reorderApp_update e e' ψ U x b a hb.symm,
    reorderApp_update e e' ψ U x b a hb.symm, ← smul_add]
  have key : ∀ (i : I) (h : i = e b) (v w : Γ((K i).X m, U)),
      ψ.app U (Function.update (fun c => x (e c)) b
          (h ▸ (⟨m, v + w⟩ : GradedSection (K i) U))) n =
        ψ.app U (Function.update (fun c => x (e c)) b
          (h ▸ (⟨m, v⟩ : GradedSection (K i) U))) n +
        ψ.app U (Function.update (fun c => x (e c)) b
          (h ▸ (⟨m, w⟩ : GradedSection (K i) U))) n := by
    rintro _ rfl v w
    exact ψ.map_add U _ _ m v w n
  exact congrArg _ (key _ hb.symm v w)

/-- The values are linear along `f` in each variable. -/
theorem reorderApp_smul (ψ : ComplexMultilinearMap f (fun a => K (e a)) L) (U : X.Opens)
    (x : ∀ a, GradedSection (K (e' a)) U) (a : κ') (m : ℤ) (r : Γ(X, U))
    (v : Γ((K (e' a)).X m, U)) (n : ℤ) :
    reorderApp e e' ψ U (Function.update x a ⟨m, r • v⟩) n =
      f.app U r • reorderApp e e' ψ U (Function.update x a ⟨m, v⟩) n := by
  obtain ⟨x, rfl⟩ := exists_sections e' x
  obtain ⟨b, hb⟩ := e.surjective (e' a)
  rw [reorderApp_update e e' ψ U x b a hb.symm, reorderApp_update e e' ψ U x b a hb.symm]
  have key : ∀ (i : I) (h : i = e b) (v : Γ((K i).X m, U)),
      ψ.app U (Function.update (fun c => x (e c)) b
          (h ▸ (⟨m, r • v⟩ : GradedSection (K i) U))) n =
        f.app U r • ψ.app U (Function.update (fun c => x (e c)) b
          (h ▸ (⟨m, v⟩ : GradedSection (K i) U))) n := by
    rintro _ rfl v
    exact ψ.map_smul U _ _ m r v n
  exact (congrArg _ (key _ hb.symm v)).trans (smul_comm (f.app U r) _ _).symm

/-- The values satisfy the Leibniz rule with the Koszul sign of the new order. -/
theorem reorderApp_leibniz (ψ : ComplexMultilinearMap f (fun a => K (e a)) L) (U : X.Opens)
    (x : ∀ a, GradedSection (K (e' a)) U) (n : ℤ) :
    (L.d n (n + 1)).app (f ⁻¹ᵁ U) (reorderApp e e' ψ U x n) =
      ∑ a, (∑ b ∈ Finset.univ.filter (· < a), (x b).1).negOnePow •
        reorderApp e e' ψ U (Function.update x a (x a).differential) (n + 1) := by
  obtain ⟨x, rfl⟩ := exists_sections e' x
  let τ : κ' ≃ κ := e'.trans e.symm
  rw [reorderApp_sections, Units.smul_def, map_zsmul, ← Units.smul_def, ψ.leibniz,
    Finset.smul_sum, ← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : e' a = e (τ a) := (e.apply_symm_apply _).symm
  have hd : ∀ (i : I) (h : i = e (τ a)),
      (x (e (τ a))).differential = h ▸ (x i).differential := by
    rintro _ rfl
    rfl
  rw [reorderApp_update e e' ψ U x _ a h, ← hd _ h, smul_smul, smul_smul, ← Int.negOnePow_add,
    ← Int.negOnePow_add]
  refine congrArg (· • _) (Eq.trans ?_ (koszulExponent_update_negOnePow (fun b => τ b)
    (fun b => (x (e' b)).1) a))
  refine congrArg Int.negOnePow (congrArg _ ?_)
  have hx : ∀ b, (x (e (τ b))).1 = (x (e' b)).1 := fun b =>
    congrArg (fun i => (x i).1) (e.apply_symm_apply _)
  have h₀ : (∑ q, if τ q = τ a ∧ q < a then (x (e' q)).1 else 0) = 0 :=
    Finset.sum_eq_zero fun q _ => if_neg fun h => h.2.ne (τ.injective h.1)
  rw [Finset.sum_filter, ← Equiv.sum_comp τ, h₀, add_zero]
  exact Finset.sum_congr rfl fun b _ => by rw [hx]

/-- A multilinear map in the variables numbered by `e`, as one in the variables numbered by `e'`,
with the Koszul sign of the change of order. -/
def reorder (ψ : ComplexMultilinearMap f (fun a => K (e a)) L) :
    ComplexMultilinearMap f (fun a => K (e' a)) L where
  app := reorderApp e e' ψ
  app_eq_zero U x n h := by
    obtain ⟨x, rfl⟩ := exists_sections e' x
    rw [reorderApp_sections, ψ.app_eq_zero U _ n ?_, smul_zero]
    rw [← Equiv.sum_comp (e'.trans e.symm)]
    exact fun h' => h (Eq.trans (Finset.sum_congr rfl fun b _ =>
      congrArg (fun i => (x i).1) (e.apply_symm_apply (e' b)).symm) h')
  map_add := reorderApp_add e e' ψ
  map_smul := reorderApp_smul e e' ψ
  naturality {U V} i x n := by
    obtain ⟨x, rfl⟩ := exists_sections e' x
    rw [reorderApp_sections]
    refine (map_zsmul _ _ _).trans ((congrArg _ (ψ.naturality i _ n)).trans ?_)
    exact (reorderApp_sections e e' ψ U (fun b => (x b).restrict i) n).symm
  leibniz := reorderApp_leibniz e e' ψ

/-- The values with the variables in another order have the Koszul sign of the change. -/
theorem reorder_app (ψ : ComplexMultilinearMap f (fun a => K (e a)) L) (U : X.Opens)
    (x : ∀ i, GradedSection (K i) U) (n : ℤ) :
    (reorder e e' ψ).app U (fun a => x (e' a)) n =
      (koszulExponent (fun a => e.symm (e' a)) fun a => (x (e' a)).1).negOnePow •
        ψ.app U (fun a => x (e a)) n :=
  reorderApp_sections e e' ψ U x n

omit [Fintype κ] in
/-- The exponent of the Koszul sign of a change of order, as a sum over pairs. -/
theorem koszulExponent_eq [Fintype I] (d : I → ℤ) :
    koszulExponent (fun a => e.symm (e' a)) (fun a => d (e' a)) =
      ∑ i, ∑ j, if e'.symm j < e'.symm i ∧ e.symm i < e.symm j then d i * d j else 0 := by
  rw [← Equiv.sum_comp e']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp e']
  simp only [Equiv.symm_apply_apply]

/-- Changes of order compose. -/
theorem reorder_reorder (ψ : ComplexMultilinearMap f (fun a => K (e a)) L) :
    reorder e' e'' (reorder e e' ψ) = reorder e e'' ψ := by
  refine ext_sections e'' fun U x n => ?_
  rw [reorder_app, reorder_app, reorder_app, smul_smul, ← Int.negOnePow_add]
  refine congrArg (· • _) ?_
  let := Fintype.ofEquiv κ e
  classical
  rw [koszulExponent_eq e' e'' fun i => (x i).1, koszulExponent_eq e e' fun i => (x i).1,
    koszulExponent_eq e e'' fun i => (x i).1, Int.negOnePow_eq_iff]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine even_sum_sum _ (fun p => by simp) fun p q hpq => ?_
  have h := e.symm.injective.ne hpq
  have h' := e'.symm.injective.ne hpq
  have h'' := e''.symm.injective.ne hpq
  rcases h.lt_or_gt with h | h <;> rcases h'.lt_or_gt with h' | h' <;>
    rcases h''.lt_or_gt with h'' | h'' <;>
    simp [h, h', h'', h.not_gt, h'.not_gt, h''.not_gt, mul_comm]

/-- The change to the same order changes nothing. -/
theorem reorder_self (ψ : ComplexMultilinearMap f (fun a => K (e a)) L) : reorder e e ψ = ψ := by
  refine ext_sections e fun U x n => ?_
  rw [reorder_app, KFlatTuple.koszulExponent_eq_zero _ _ fun p q h h' => ?_, Int.negOnePow_zero,
    one_smul]
  simp only [Equiv.symm_apply_apply] at h'
  exact lt_asymm h h'

end FurtherNotions.KFlatTuples

end

/-
Finite sets of singular triangles that are cycles modulo two.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cycles of singular triangles modulo two

A cochain of degree two with values in `ℤ/2` that is no coboundary takes the value one on a cycle
modulo two.  The sides of the triangles of such a cycle agree in pairs.

## Main definitions

* `RefinedNotions.IsModTwoCycle s`: the triangles of the finite set `s` are a cycle modulo two.

## Main results

* `RefinedNotions.exists_isModTwoCycle`: cocycles are detected by cycles.
* `RefinedNotions.IsModTwoCycle.exists_pairing`: the sides agree in pairs.
-/

open AlgebraicTopology CategoryTheory Simplicial

noncomputable section

namespace RefinedNotions

variable {X : Type*} [TopologicalSpace X]

/-- The coboundary modulo two is the sum over the faces. -/
theorem singularCoboundary_zmod_two (ψ : singularCochain X (ZMod 2) 1)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    singularCoboundary (ZMod 2) X (ZMod 2) 1 ψ σ =
      ∑ a : Fin 3, ψ ((TopCat.toSSet.obj (TopCat.of X)).δ a σ) := by
  have h : singularCoboundary (ZMod 2) X (ZMod 2) 1 ψ σ = ∑ a : Fin 3, ((-1) ^ (a : ℕ) : ℤ) •
      ψ ((TopCat.toSSet.obj (TopCat.of X)).δ a σ) := rfl
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases neg_one_pow_eq_or ℤ (a : ℕ) with h | h <;> rw [h]
  · exact one_smul _ _
  · rw [neg_smul, one_smul]
    exact ZMod.neg_eq_self_mod_two _

/-- The singular triangles of the finite set `s` are a *cycle modulo two*: every coboundary has the
sum zero on them. -/
def IsModTwoCycle (s : Finset ((TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌)) : Prop :=
  ∀ ψ : singularCochain X (ZMod 2) 1, ∑ σ ∈ s, singularCoboundary (ZMod 2) X (ZMod 2) 1 ψ σ = 0

/-- A cochain modulo two that is no coboundary has the value one on a cycle. -/
theorem exists_isModTwoCycle {φ : singularCochain X (ZMod 2) 2}
    (hφ : ∀ ψ, singularCoboundary (ZMod 2) X (ZMod 2) 1 ψ ≠ φ) :
    ∃ s : Finset ((TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌), IsModTwoCycle s ∧ ∑ σ ∈ s, φ σ ≠ 0 := by
  classical
  let S := TopCat.toSSet.obj (TopCat.of X)
  let D : (S _⦋2⦌ →₀ ZMod 2) →ₗ[ZMod 2] (S _⦋1⦌ →₀ ZMod 2) :=
    ∑ a : Fin 3, Finsupp.lmapDomain (ZMod 2) (ZMod 2) (S.δ a)
  have hD : ∀ ψ : singularCochain X (ZMod 2) 1, Finsupp.linearCombination (ZMod 2) ψ ∘ₗ D =
      Finsupp.linearCombination (ZMod 2) (singularCoboundary (ZMod 2) X (ZMod 2) 1 ψ) := fun ψ => by
    refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    simp [D, S, singularCoboundary_zmod_two, Finsupp.mapDomain_single]
  by_contra! h
  have h1 : Finsupp.linearCombination (ZMod 2) φ ∈ (LinearMap.ker D).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 fun z hz => ?_
    have e : ∀ f : S _⦋2⦌ → ZMod 2, Finsupp.linearCombination (ZMod 2) f z =
        ∑ σ ∈ z.support, f σ := fun f => by
      rw [Finsupp.linearCombination_apply]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [Fin.eq_one_of_ne_zero (z σ) (Finsupp.mem_support_iff.1 hσ)]
      exact one_smul _ _
    rw [e]
    refine h z.support fun ψ => ?_
    rw [← e, ← hD, LinearMap.comp_apply, LinearMap.mem_ker.1 hz, map_zero]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
  obtain ⟨Ψ, hΨ⟩ := h1
  refine hφ (fun e => Ψ (Finsupp.single e 1)) (funext fun σ => ?_)
  have h2 := LinearMap.congr_fun hΨ (Finsupp.single σ 1)
  rw [Finsupp.linearCombination_single, one_smul] at h2
  rw [singularCoboundary_zmod_two, ← h2]
  simp [D, S, Finsupp.mapDomain_single]

/-- The elements of a finite set on which a function has all values an even number of times form
pairs with the same value. -/
theorem exists_pairing {T E : Type*} [Finite T] (c : T → E)
    (h : ∀ e, Even (Nat.card {x // c x = e})) :
    ∃ p : T → T, (∀ x, p (p x) = x) ∧ (∀ x, p x ≠ x) ∧ ∀ x, c (p x) = c x := by
  choose m hm using h
  let q (e : E) : {x // c x = e} ≃ Fin (m e) ⊕ Fin (m e) :=
    (Finite.equivFinOfCardEq (hm e)).trans finSumFinEquiv.symm
  let r (e : E) : {x // c x = e} → {x // c x = e} := fun x => (q e).symm (q e x).swap
  have key : ∀ (e : E) (x : {x // c x = e}), (r (c x) ⟨x, rfl⟩ : T) = r e x := by
    rintro _ ⟨x, rfl⟩
    rfl
  refine ⟨fun x => r (c x) ⟨x, rfl⟩, fun x => ?_, fun x hx => ?_, fun x => (r (c x) ⟨x, rfl⟩).2⟩
  · show (r (c (r (c x) ⟨x, rfl⟩ : T)) ⟨_, rfl⟩ : T) = x
    rw [key]
    simp [r]
  · have h1 : r (c x) ⟨x, rfl⟩ = ⟨x, rfl⟩ := Subtype.ext hx
    have h2 : (q (c x) ⟨x, rfl⟩).swap = q (c x) ⟨x, rfl⟩ := (q (c x)).symm_apply_eq.1 h1
    cases h3 : q (c x) ⟨x, rfl⟩ <;> simp [h3] at h2

/-- The sides of the triangles of a cycle modulo two agree in pairs. -/
theorem IsModTwoCycle.exists_pairing {s : Finset ((TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌)}
    (hs : IsModTwoCycle s) :
    ∃ p : (Σ _ : s, Fin 3) → Σ _ : s, Fin 3, (∀ x, p (p x) = x) ∧ (∀ x, p x ≠ x) ∧
      ∀ x, (TopCat.toSSet.obj (TopCat.of X)).δ (p x).2 (p x).1.1 =
        (TopCat.toSSet.obj (TopCat.of X)).δ x.2 x.1.1 := by
  classical
  refine RefinedNotions.exists_pairing
    (fun x : Σ _ : s, Fin 3 => (TopCat.toSSet.obj (TopCat.of X)).δ x.2 x.1.1) fun e => ?_
  have h := hs fun e' => if e' = e then 1 else 0
  rw [← Finset.sum_coe_sort] at h
  simp only [singularCoboundary_zmod_two] at h
  rw [← Fintype.sum_sigma' (fun (σ : s) (a : Fin 3) =>
    (if (TopCat.toSSet.obj (TopCat.of X)).δ a σ.1 = e then 1 else 0 : ZMod 2)),
    Finset.sum_boole, ZMod.natCast_eq_zero_iff_even] at h
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]

end RefinedNotions

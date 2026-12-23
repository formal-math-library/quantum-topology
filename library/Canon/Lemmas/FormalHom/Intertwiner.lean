import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Canon.Lemmas.FormalHom.Basic
import Canon.Lemmas.PowerSeries.Extend

/-!
# Series of endomorphisms intertwined by a series of linear maps

A series `f` of linear maps from `V` to `W` intertwines a series `a` of endomorphisms of `V`
and a series `b` of endomorphisms of `W` when `f ∘ a = b ∘ f`.  The pairs `(a, b)` that `f`
intertwines form a subalgebra of the product of the two rings of series, and the relation
passes from the values of two ring homomorphisms to the values of their extensions to power
series.
-/

open Finset

namespace PowerSeries

variable {A A' B B' : Type*} [Semiring A] [Semiring A'] [Semiring B] [Semiring B']

/-- Extending after a change of coefficients is extending the composite. -/
theorem extend_map (θ : A' →+* PowerSeries B) (φ : A →+* A') (Ψ : PowerSeries A) :
    extend θ (map φ Ψ) = extend (θ.comp φ) Ψ := by
  ext N
  simp only [coeff_extend, coeff_map, RingHom.comp_apply]

/-- A change of coefficients after an extension is the extension of the composite. -/
theorem map_extend (ψ : B →+* B') (θ : A →+* PowerSeries B) (Ψ : PowerSeries A) :
    map ψ (extend θ Ψ) = extend ((map ψ).comp θ) Ψ := by
  ext N
  simp only [coeff_extend, coeff_map, RingHom.comp_apply, map_sum]

end PowerSeries

namespace FormalHom

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The pairs `(a, b)` of a series of endomorphisms of `V` and a series of endomorphisms of `W`
that the series `f` of linear maps from `V` to `W` intertwines: `f ∘ a = b ∘ f`. -/
noncomputable def intertwiner (f : ℕ → (V →ₗ[k] W)) :
    Subalgebra k (PowerSeries (Module.End k V) × PowerSeries (Module.End k W)) where
  carrier := {p | comp f (ofSeries p.1) = comp (ofSeries p.2) f}
  mul_mem' := fun {p q} hp hq => by
    change comp f (ofSeries (p.1 * q.1)) = comp (ofSeries (p.2 * q.2)) f
    change comp f (ofSeries p.1) = comp (ofSeries p.2) f at hp
    change comp f (ofSeries q.1) = comp (ofSeries q.2) f at hq
    rw [ofSeries_mul, ofSeries_mul, ← comp_assoc, hp, comp_assoc, hq, comp_assoc]
  add_mem' := fun {p q} hp hq => by
    change comp f (ofSeries (p.1 + q.1)) = comp (ofSeries (p.2 + q.2)) f
    change comp f (ofSeries p.1) = comp (ofSeries p.2) f at hp
    change comp f (ofSeries q.1) = comp (ofSeries q.2) f at hq
    rw [ofSeries_add, ofSeries_add, comp_add, add_comp, hp, hq]
  algebraMap_mem' := fun r => by
    change comp f (ofSeries (algebraMap k (PowerSeries (Module.End k V)) r)) =
      comp (ofSeries (algebraMap k (PowerSeries (Module.End k W)) r)) f
    have h := comp_ofSeries_map_algebraMap f (PowerSeries.C r : PowerSeries k)
    rw [PowerSeries.map_C, PowerSeries.map_C] at h
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
    exact h

theorem mem_intertwiner {f : ℕ → (V →ₗ[k] W)}
    {p : PowerSeries (Module.End k V) × PowerSeries (Module.End k W)} :
    p ∈ intertwiner f ↔ comp f (ofSeries p.1) = comp (ofSeries p.2) f :=
  Iff.rfl

/-- If a series of linear maps intertwines the values of two ring homomorphisms into series of
endomorphisms, it intertwines the values of their extensions to power series. -/
theorem comp_ofSeries_extend {A : Type*} [Semiring A] {f : ℕ → (V →ₗ[k] W)}
    {θ₁ : A →+* PowerSeries (Module.End k V)} {θ₂ : A →+* PowerSeries (Module.End k W)}
    (h : ∀ a, comp f (ofSeries (θ₁ a)) = comp (ofSeries (θ₂ a)) f) (Ψ : PowerSeries A) :
    comp f (ofSeries (PowerSeries.extend θ₁ Ψ)) =
      comp (ofSeries (PowerSeries.extend θ₂ Ψ)) f := by
  funext n
  have h₁ : comp f (ofSeries (PowerSeries.extend θ₁ Ψ)) n =
      ∑ p ∈ antidiagonal n, comp f (ofSeries (θ₁ (PowerSeries.coeff p.1 Ψ))) p.2 := by
    simp only [comp_apply, ofSeries_apply, PowerSeries.coeff_extend, comp_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_nbij' (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
      (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
    · rintro ⟨⟨i, s⟩, ⟨m, j⟩⟩ hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal]
      dsimp only at hx ⊢
      omega
    · rintro ⟨⟨m, r⟩, ⟨i, j⟩⟩ hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal]
      dsimp only at hx ⊢
      omega
    · rintro ⟨⟨i, s⟩, ⟨m, j⟩⟩ hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
      dsimp only at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      subst h2
      rfl
    · rintro ⟨⟨m, r⟩, ⟨i, j⟩⟩ hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
      dsimp only at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      subst h2
      rfl
    · rintro ⟨⟨i, s⟩, ⟨m, j⟩⟩ hx
      rfl
  have h₂ : comp (ofSeries (PowerSeries.extend θ₂ Ψ)) f n =
      ∑ p ∈ antidiagonal n, comp (ofSeries (θ₂ (PowerSeries.coeff p.1 Ψ))) f p.2 := by
    simp only [comp_apply, ofSeries_apply, PowerSeries.coeff_extend, sum_comp]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
      (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    · rintro ⟨⟨s, i⟩, ⟨m, j⟩⟩ hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal]
      dsimp only at hx ⊢
      omega
    · rintro ⟨⟨m, r⟩, ⟨j, i⟩⟩ hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal]
      dsimp only at hx ⊢
      omega
    · rintro ⟨⟨s, i⟩, ⟨m, j⟩⟩ hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
      dsimp only at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      subst h2
      rfl
    · rintro ⟨⟨m, r⟩, ⟨j, i⟩⟩ hx
      rw [mem_sigma, mem_antidiagonal, mem_antidiagonal] at hx
      dsimp only at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      subst h2
      rfl
    · rintro ⟨⟨s, i⟩, ⟨m, j⟩⟩ hx
      rfl
  rw [h₁, h₂]
  exact Finset.sum_congr rfl fun p _ => congrFun (h (PowerSeries.coeff p.1 Ψ)) p.2

/-- If a linear equivalence intertwines two series of endomorphisms, so does its inverse. -/
theorem comp_const_symm_of_const_comp (e : V ≃ₗ[k] W) {a : ℕ → (V →ₗ[k] V)}
    {b : ℕ → (W →ₗ[k] W)} (h : comp (const e.toLinearMap) a = comp b (const e.toLinearMap)) :
    comp a (const e.symm.toLinearMap) = comp (const e.symm.toLinearMap) b := by
  have h₁ : comp (const e.symm.toLinearMap) (const e.toLinearMap) =
      const (LinearMap.id : V →ₗ[k] V) := by
    rw [const_comp_const]
    congr 1
    ext v
    simp
  have h₂ : comp (const e.toLinearMap) (const e.symm.toLinearMap) =
      const (LinearMap.id : W →ₗ[k] W) := by
    rw [const_comp_const]
    congr 1
    ext w
    simp
  calc comp a (const e.symm.toLinearMap)
      = comp (comp (const e.symm.toLinearMap) (const e.toLinearMap))
          (comp a (const e.symm.toLinearMap)) := by rw [h₁, const_id_comp]
    _ = comp (const e.symm.toLinearMap)
          (comp (comp (const e.toLinearMap) a) (const e.symm.toLinearMap)) := by
        rw [comp_assoc, comp_assoc]
    _ = comp (const e.symm.toLinearMap) b := by
        rw [h, comp_assoc, h₂, comp_const_id]

end FormalHom

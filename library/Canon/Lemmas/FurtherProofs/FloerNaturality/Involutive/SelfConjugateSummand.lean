/-
One summand of a sum that an involution permutes keeps the top of a tower.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# The summand at rest

An object is a retract of a finite sum whose summands are permuted by an involution with one fixed
point.  An additive functor that carries the object to a line over the field with two elements does
not kill the maps to and from the summand at the fixed point: the other summands cancel in pairs.

## Main result

* `FurtherProofs.FloerNaturality.map_summand_ne_zero`: the summand at the fixed point.
-/

open CategoryTheory

universe u v

namespace FurtherProofs.FloerNaturality

/-- Endomorphisms of a line commute. -/
theorem comp_comm_of_finrank_eq_one {k : Type u} [Field k] {M : ModuleCat.{v} k}
    (hM : Module.finrank k M = 1) (f g : M ⟶ M) : f ≫ g = g ≫ f := by
  obtain ⟨x, -, hx⟩ := finrank_eq_one_iff'.1 hM
  obtain ⟨a, ha⟩ := hx (f x)
  obtain ⟨b, hb⟩ := hx (g x)
  ext y
  obtain ⟨c, rfl⟩ := hx y
  simp [← ha, ← hb, smul_comm a b]

/-- **The summand at the fixed point** of an involution of the summands keeps a line. -/
theorem map_summand_ne_zero {C : Type u} [Category.{v} C] [Preadditive C]
    (Θ : C ⥤ ModuleCat.{0} (ZMod 2)) [Θ.Additive] {S : Type} [Fintype S] {A C₀ : C} {B : S → C}
    {i : ∀ s, B s ⟶ A} {π : ∀ s, A ⟶ B s} (hA : ∑ s, π s ≫ i s = 𝟙 A) {τ : S → S}
    (hτ : Function.Involutive τ) {s₀ : S} (hs₀ : ∀ s, τ s = s ↔ s = s₀) {κ : A ⟶ A}
    (hκ : ∀ s, κ ≫ π (τ s) ≫ i (τ s) = π s ≫ i s ≫ κ) {ι₀ : C₀ ⟶ C₀} [IsIso ι₀]
    {G : C₀ ⟶ A} {G' : A ⟶ C₀} (hG : ι₀ ≫ G = G ≫ κ) (hG' : κ ≫ G' = G' ≫ ι₀)
    (h : G ≫ G' = 𝟙 C₀) (h1 : Module.finrank (ZMod 2) (Θ.obj C₀) = 1) :
    Θ.map (G ≫ π s₀) ≠ 0 ∧ Θ.map (i s₀ ≫ G') ≠ 0 := by
  classical
  let E := fun s => G ≫ π s ≫ i s ≫ G'
  have hE : ∀ s, Θ.map (E (τ s)) = Θ.map (E s) := fun s => by
    have e : ι₀ ≫ E (τ s) = E s ≫ ι₀ := by
      have h' := congrArg (fun g => G ≫ g ≫ G') (hκ s)
      simp only [Category.assoc, hG'] at h'
      simpa only [E, Category.assoc, reassoc_of% hG] using h'
    refine (cancel_epi (Θ.map ι₀)).1 ?_
    rw [← Θ.map_comp, e, Θ.map_comp, comp_comm_of_finrank_eq_one h1]
  have hsum : ∑ s, Θ.map (E s) = 𝟙 _ := by
    rw [← Θ.map_sum, ← Θ.map_id, ← h]
    congr 1
    simp only [E]
    rw [← Preadditive.comp_sum]
    congr 1
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, hA, Category.id_comp]
  have key : Θ.map (E s₀) = 𝟙 _ := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), left_eq_add]
    refine Finset.sum_involution (fun s _ => τ s) (fun s _ => ?_) (fun s hs _ => ?_)
      (fun s hs => ?_) fun s _ => hτ s
    · rw [hE, ← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
      exact zero_smul (ZMod 2) _
    · exact fun e => Finset.ne_of_mem_erase hs ((hs₀ s).1 e)
    · exact Finset.mem_erase.2 ⟨fun e => Finset.ne_of_mem_erase hs
        ((hτ s).symm.trans ((congrArg τ e).trans ((hs₀ s₀).2 rfl))), Finset.mem_univ _⟩
  have hne : (𝟙 (Θ.obj C₀) : Θ.obj C₀ ⟶ Θ.obj C₀) ≠ 0 := fun e => by
    obtain ⟨x, hx, -⟩ := finrank_eq_one_iff'.1 h1
    exact hx (congrArg (fun f : Θ.obj C₀ ⟶ Θ.obj C₀ => f x) e)
  have hcomp : Θ.map (G ≫ π s₀) ≫ Θ.map (i s₀ ≫ G') = 𝟙 _ := by
    rw [← Θ.map_comp, ← key]
    simp only [E, Category.assoc]
  exact ⟨fun e => hne (by rw [← hcomp, e, Limits.zero_comp]), fun e => hne (by
    rw [← hcomp, e, Limits.comp_zero])⟩

end FurtherProofs.FloerNaturality

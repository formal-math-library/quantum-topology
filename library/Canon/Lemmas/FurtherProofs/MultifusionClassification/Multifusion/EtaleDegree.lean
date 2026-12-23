import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.FunctorMultiplicity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.TraceForm
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The degree of a separable commutative algebra is invertible

Let `A` be a commutative algebra with a dual and a central copairing that the product carries to
the unit, in a linear symmetric monoidal category with a faithful monoidal functor to a finite
semisimple category.  An element killed by the degree of `A` would give algebras with arbitrarily
many points of `A` that differ everywhere, which the functor forbids.  So in characteristic zero
the degree is invertible and the unit splits off `A`.

* `FurtherProofs.MultifusionClassification.Etale.exists_bound_hasPoints`: the number of points is
  bounded.
* `FurtherProofs.MultifusionClassification.Etale.exists_one_comp_eq_id`: the unit splits off.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits MonoidalCategory MonObj

namespace FurtherProofs.MultifusionClassification.Etale


variable {k : Type w} [Field k] {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  [SymmetricCategory S] {T : Type u₂} [Category.{v₂} T] [MonoidalCategory T]
  [Preadditive T] [MonoidalPreadditive T] [Linear k T]

theorem act_comp_inclLeft {A B : S} [MonObj A] [MonObj B] [IsCommMonObj A] [IsCommMonObj B]
    (q : 𝟙_ S ⟶ B) : act (q ≫ inclLeft B A) = act q ▷ A := by
  rw [act_eq_left, act_eq_left, comp_whiskerRight_assoc, inclLeft_whiskerRight_mul,
    comp_whiskerRight, comp_whiskerRight]
  monoidal

variable [Preadditive S] [MonoidalPreadditive S] {A : S} [MonObj A] [IsCommMonObj A]
  {e : 𝟙_ S ⟶ A ⊗ A}

/-- A faithful monoidal functor to a finite semisimple category bounds the number of points. -/
theorem exists_bound_hasPoints (hd : e ≫ μ[A] = η[A]) (h : Linear.IsFiniteSemisimple k T)
    (U : S ⥤ T) [U.Monoidal] [U.Additive] [U.Faithful] (t : 𝟙_ S ⟶ 𝟙_ S) :
    ∃ c : ℕ, ∀ N, HasPoints e t N → N ≤ c := by
  obtain ⟨c, hc⟩ := exists_bound h (tensorRight (U.obj A))
  refine ⟨c, fun N ⟨B, _, _, x, q, hx, hq, _, hxq⟩ => ?_⟩
  let E (i : Fin N) := pair e (x i ≫ inclLeft B A) (inclRight B A)
  have hE (i j) : act q ≫ inclLeft B A ≫ act (E i) ≫ eval B A (x j) =
      act (q ≫ act (pair e (x i) (x j))) := by
    have := hx i
    have := hx j
    have h1 : E i ≫ eval B A (x j) = pair e (x i) (x j) := by
      rw [pair_comp, Category.assoc, inclLeft_eval, inclRight_eval, Category.comp_id]
    rw [act_comp_of_isMonHom (eval B A (x j)), h1, ← Category.assoc (inclLeft B A), inclLeft_eval,
      Category.id_comp, act_comp_act]
  refine hc (U.map (act q))
    (fun i => U.map (inclLeft B A ≫ act (E i)) ≫ Functor.OplaxMonoidal.δ U B A)
    (fun j => Functor.LaxMonoidal.μ U B A ≫ U.map (eval B A (x j))) ?_ ?_ ?_ ?_
  · intro h0
    refine hq ?_
    rw [← one_comp_act q, (U.map_eq_zero_iff).1 h0, comp_zero]
  · intro i
    change _ = _ ≫ U.map (act q) ▷ U.obj A
    rw [Category.assoc, Functor.OplaxMonoidal.δ_natural_left, ← U.map_comp_assoc,
      ← U.map_comp_assoc, ← Category.assoc (act q), act_comp_of_isMonHom, act_comp_inclLeft,
      Category.assoc, Category.assoc, ← act_comp_inclLeft, act_comm]
  · intro i
    have := hx i
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← U.map_comp]
    rw [hE, pair_self e hd, act_one, Category.comp_id]
  · intro i j hij
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← U.map_comp]
    rw [hE, hxq i j hij]
    simp [act]

/-- **A commutative algebra with an invertible pairing retracts onto the unit**, in characteristic
zero and as soon as its unit kills no element: its degree is a positive integer on every component
of the unit. -/
theorem exists_one_comp_eq_id [CharZero k] [Linear k S]
    (hc : (λ_ A).inv ≫ e ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ e ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hd : e ≫ μ[A] = η[A]) (A' : S) [ExactPairing A A']
    (h : Linear.IsFiniteSemisimple k T) (U : S ⥤ T) [U.Monoidal] [U.Additive] [U.Linear k]
    [U.Faithful] (hA : ∀ s : 𝟙_ S ⟶ 𝟙_ S, s ≫ η[A] = 0 → s = 0) :
    ∃ r : A ⟶ 𝟙_ S, η[A] ≫ r = 𝟙 (𝟙_ S) := by
  let τ := traceForm (A := A) A'
  let t := η[A] ≫ τ
  have hN {N : ℕ} {B : S} (q : 𝟙_ S ⟶ B) (h0 : (N + 1) • q = 0) : q = 0 := by
    have : ((N + 1 : ℕ) : k) • q = 0 := by rw [Nat.cast_smul_eq_nsmul, h0]
    exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 N.succ_ne_zero)
  have ht (s : 𝟙_ S ⟶ 𝟙_ S) (hs : t ≫ s = 0) : s = 0 := by
    refine hA s (by_contra fun hq => ?_)
    have h1 (N : ℕ) : HasPoints e t (N + 1) := by
      induction N with
      | zero => exact ⟨A, inferInstance, inferInstance, fun _ => 𝟙 A, s ≫ η[A],
          fun _ => inferInstance, hq, by rw [← Category.assoc, hs, zero_comp],
          fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim⟩
      | succ N ih => exact ih.succ hc hd (comp_traceForm A' hc hd) hN
    obtain ⟨c, hc'⟩ := exists_bound_hasPoints hd h U t
    exact absurd (hc' _ (h1 c)) (by simp)
  have := h.2.1 (U.obj (𝟙_ S)) (U.obj (𝟙_ S))
  have : Module.Finite k (𝟙_ S ⟶ 𝟙_ S) :=
    Module.Finite.of_injective (U.mapLinearMap k : (𝟙_ S ⟶ 𝟙_ S) →ₗ[k] _) U.map_injective
  have h2 : Function.Injective (Linear.leftComp k (𝟙_ S) t) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact ht
  obtain ⟨s, hs⟩ := (LinearMap.injective_iff_surjective.1 h2) (𝟙 _)
  exact ⟨τ ≫ s, by rw [← Category.assoc]; exact hs⟩

end FurtherProofs.MultifusionClassification.Etale

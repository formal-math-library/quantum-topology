/-
Homomorphisms that commute with the double bracket and the based cobracket.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.BasedCobracket

/-!
# Equivariant homomorphisms

A homomorphism commutes with the double bracket and the based cobracket as soon as it does so on
the generators, by their product rules.  Such a homomorphism commutes with both operations on
classes.

## Main definitions and results

* `GoldmanTuraev.Gap.IsEquivariant`.
* `GoldmanTuraev.Gap.isEquivariant_of_generators`: generators suffice.
* `GoldmanTuraev.Gap.IsEquivariant.classBracket_map`,
  `GoldmanTuraev.Gap.IsEquivariant.classCobracket_map`.
-/

open FreeGroup (of mk)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} (K : Type*) [Field K]

/-- The homomorphism commutes with the double bracket and the based cobracket. -/
structure IsEquivariant (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) : Prop where
  /-- It commutes with the double bracket. -/
  doubleBracket : ∀ a b, doubleBracket K (φ a) (φ b) =
    push K (Prod.map φ φ) (doubleBracket K a b)
  /-- It commutes with the based cobracket. -/
  basedCobracket : ∀ a, basedCobracket K (φ a) =
    push K (Prod.map (ConjClasses.map φ) φ) (basedCobracket K a)

variable {K} {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)}

theorem push_outR_map (b : FreeGroup (Fin n)) (u : Pairs K n) :
    push K (outR (φ b)) (push K (Prod.map φ φ) u) = push K (Prod.map φ φ) (push K (outR b) u) := by
  rw [push_push, push_push]
  congr 2
  funext z
  simp [outR]

theorem push_outL_map (b : FreeGroup (Fin n)) (u : Pairs K n) :
    push K (outL (φ b)) (push K (Prod.map φ φ) u) = push K (Prod.map φ φ) (push K (outL b) u) := by
  rw [push_push, push_push]
  congr 2
  funext z
  simp [outL]

theorem push_swap_map (u : Pairs K n) :
    push K Prod.swap (push K (Prod.map φ φ) u) = push K (Prod.map φ φ) (push K Prod.swap u) := by
  rw [push_push, push_push]
  rfl

theorem push_loopR_map (b : FreeGroup (Fin n))
    (u : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K) :
    push K (loopR (φ b)) (push K (Prod.map (ConjClasses.map φ) φ) u) =
      push K (Prod.map (ConjClasses.map φ) φ) (push K (loopR b) u) := by
  rw [push_push, push_push]
  congr 2
  funext z
  simp [loopR]

theorem push_loopL_map (b : FreeGroup (Fin n))
    (u : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K) :
    push K (loopL (φ b)) (push K (Prod.map (ConjClasses.map φ) φ) u) =
      push K (Prod.map (ConjClasses.map φ) φ) (push K (loopL b) u) := by
  rw [push_push, push_push]
  congr 2
  funext z
  simp [loopL]

theorem push_splitLoop_map (u : Pairs K n) :
    push K splitLoop (push K (Prod.map φ φ) u) =
      push K (Prod.map (ConjClasses.map φ) φ) (push K splitLoop u) := by
  rw [push_push, push_push]
  rfl

/-- The based cobracket of an inverse. -/
theorem basedCobracket_inv (a : FreeGroup (Fin n)) :
    basedCobracket K a⁻¹ = -push K (loopL a⁻¹ ∘ loopR a⁻¹) (basedCobracket K a) -
      push K (loopL a⁻¹ ∘ splitLoop) (doubleBracket K a a⁻¹) := by
  have h := basedCobracket_mul (K := K) a a⁻¹
  rw [mul_inv_cancel, basedCobracket_one] at h
  have h' := congrArg (push K (loopL a⁻¹)) h
  rw [map_zero, map_add, map_add, push_push, push_push, push_push,
    push_id K (loopL a⁻¹ ∘ loopL a) fun z => by simp [loopL]] at h'
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, h']
  abel

/-- Generators suffice. -/
theorem isEquivariant_of_generators
    (h₁ : ∀ i j, doubleBracket K (φ (of i)) (φ (of j)) =
      push K (Prod.map φ φ) (doubleBracket K (of i) (of j)))
    (h₂ : ∀ i, basedCobracket K (φ (of i)) =
      push K (Prod.map (ConjClasses.map φ) φ) (basedCobracket K (of i))) :
    IsEquivariant K φ := by
  have left : ∀ c, (∀ i, doubleBracket K (φ (of i)) (φ c) =
      push K (Prod.map φ φ) (doubleBracket K (of i) c)) → ∀ a, doubleBracket K (φ a) (φ c) =
      push K (Prod.map φ φ) (doubleBracket K a c) := fun c hc a => by
    induction a using FreeGroup.induction_on with
    | C1 => rw [map_one φ, doubleBracket_one_left, doubleBracket_one_left, map_zero]
    | of i => exact hc i
    | inv_of i ih =>
      rw [map_inv φ, doubleBracket_inv_left, doubleBracket_inv_left, ih, map_neg, ← push_push,
        ← push_push K (outL _), ← map_inv φ, push_outR_map, push_outL_map]
    | mul a b iha ihb =>
      rw [map_mul φ, doubleBracket_mul_left, doubleBracket_mul_left, iha, ihb, map_add,
        push_outR_map, push_outL_map]
  have all : ∀ a b, doubleBracket K (φ a) (φ b) =
      push K (Prod.map φ φ) (doubleBracket K a b) := fun a b =>
    left b (fun i => by
      rw [doubleBracket_swap (φ b), doubleBracket_swap b, left (of i) (fun j => h₁ j i) b, map_neg,
        push_swap_map]) a
  refine ⟨all, fun a => ?_⟩
  induction a using FreeGroup.induction_on with
  | C1 => rw [map_one φ, basedCobracket_one, map_zero]
  | of i => exact h₂ i
  | inv_of i ih =>
    rw [map_inv φ, basedCobracket_inv, basedCobracket_inv, ih, ← map_inv φ, all, map_sub, map_neg,
      ← push_push, ← push_push K (loopL _), ← push_push, ← push_push K (loopL _), push_loopR_map,
      push_loopL_map, push_splitLoop_map, push_loopL_map]
  | mul a b iha ihb =>
    rw [map_mul φ, basedCobracket_mul, basedCobracket_mul, iha, ihb, all, map_add, map_add,
      push_loopR_map, push_loopL_map, push_splitLoop_map]

theorem isEquivariant_id : IsEquivariant K (MonoidHom.id (FreeGroup (Fin n))) :=
  ⟨fun a b => (push_id K _ (fun _ => rfl) _).symm,
    fun a => (push_id K _ (fun z => by
      obtain ⟨x, hx⟩ := ConjClasses.mk_surjective z.1
      refine Prod.ext ?_ rfl
      rw [Prod.map_fst, ← hx]
      rfl) _).symm⟩

theorem IsEquivariant.comp {ψ : FreeGroup (Fin n) →* FreeGroup (Fin n)} (hφ : IsEquivariant K φ)
    (hψ : IsEquivariant K ψ) : IsEquivariant K (φ.comp ψ) := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hφ.doubleBracket, hψ.doubleBracket, push_push]
    rfl
  · rw [MonoidHom.comp_apply, hφ.basedCobracket, hψ.basedCobracket, push_push]
    congr 2
    funext z
    obtain ⟨x, hx⟩ := ConjClasses.mk_surjective z.1
    exact Prod.ext (by simp only [Function.comp_apply, Prod.map_fst, ← hx]; rfl) rfl

/-- The inverse of an equivariant automorphism is equivariant. -/
theorem IsEquivariant.of_inverse {ψ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    (hφ : IsEquivariant K φ) (hl : ∀ a, ψ (φ a) = a) (hr : ∀ a, φ (ψ a) = a) :
    IsEquivariant K ψ := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · conv_rhs => rw [← hr a, ← hr b, hφ.doubleBracket, push_push]
    exact (push_id K _ (fun z => Prod.ext (hl _) (hl _)) _).symm
  · conv_rhs => rw [← hr a, hφ.basedCobracket, push_push]
    refine (push_id K _ (fun z => Prod.ext ?_ (hl _)) _).symm
    obtain ⟨x, hx⟩ := ConjClasses.mk_surjective z.1
    rw [Function.comp_apply, Prod.map_fst, Prod.map_fst, ← hx]
    exact congrArg ConjClasses.mk (hl x)

/-- An equivariant homomorphism commutes with the bracket of classes. -/
theorem IsEquivariant.classBracket_map (hφ : IsEquivariant K φ)
    (x y : ConjClasses (FreeGroup (Fin n))) :
    classBracket K (ConjClasses.map φ x) (ConjClasses.map φ y) =
      Finsupp.mapDomain (ConjClasses.map φ) (classBracket K x y) := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective x
  obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective y
  change classBracket K (ConjClasses.mk (φ a)) (ConjClasses.mk (φ b)) =
    push K (ConjClasses.map φ) _
  rw [classBracket_mk, classBracket_mk, hφ.doubleBracket, push_push, push_push]
  congr 2
  funext z
  exact congrArg ConjClasses.mk (map_mul φ _ _).symm

/-- An equivariant homomorphism commutes with the cobracket of classes. -/
theorem IsEquivariant.classCobracket_map (hφ : IsEquivariant K φ)
    (x : ConjClasses (FreeGroup (Fin n))) :
    classCobracket K (ConjClasses.map φ x) =
      Finsupp.mapDomain (Prod.map (ConjClasses.map φ) (ConjClasses.map φ))
        (classCobracket K x) := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective x
  change classCobracket K (ConjClasses.mk (φ a)) = push K (Prod.map _ _) _
  rw [classCobracket_mk, classCobracket_mk, hφ.basedCobracket]
  simp only [skewClasses, LinearMap.sub_apply, map_sub, push_push]
  rfl

end GoldmanTuraev.Gap

end

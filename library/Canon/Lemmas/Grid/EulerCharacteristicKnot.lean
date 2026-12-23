/-
The graded Euler characteristic of the hat grid homology of a knot, in one variable.
-/
import Canon.Lemmas.Grid.EulerCharacteristic
import Canon.Lemmas.Grid.TotalAlexander
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Euler characteristic of the hat grid homology of a knot

For a grid diagram of a knot the Alexander multi-grading has one entry, which is an integer.
This file rewrites the multi-graded Euler characteristic of the hat version of grid homology as
a Laurent polynomial in one variable.

## Main results

* `Module.mapDomain_gradedEulerChar`: regrading a graded Euler characteristic along an injective
  map of the second grading.
* `Grid.Diagram.subsingleton_gridHomology_of_forall_ne`: for a grid diagram of a knot, grid
  homology vanishes in the Alexander gradings that are not integers.
* `Grid.Diagram.mapDomain_gradedEulerChar_gridHomology_int`: for a grid diagram of a knot, the
  graded Euler characteristic of grid homology over all Alexander gradings is the one over the
  integer gradings.
* `Grid.Diagram.gradedEulerChar_gridHomology_singleton_mul`: for a grid diagram of a knot, the
  graded Euler characteristic of the hat version of grid homology, times `(1 - t⁻¹) ^ (n - 1)`,
  is the state sum `∑ x, (-1) ^ M(x) * t ^ A(x)`.
-/

open LaurentPolynomial

namespace Module

open AddMonoidAlgebra

/-- **Regrading.** Let `H` be a family of modules with an integer degree and a second grading in
`B`, and let `ψ : A → B` be injective.  If the modules whose second grading is not a value of `ψ`
have rank zero, the graded Euler characteristic of `H` is the image, under `t ^ a ↦ t ^ ψ a`, of
the graded Euler characteristic of the family `H d (ψ a)` graded by `A`. -/
theorem mapDomain_gradedEulerChar {k : Type*} [Semiring k] {A B : Type*} (ψ : A → B)
    (hψ : Function.Injective ψ) (H : ℤ → B → Type*) [∀ d s, AddCommMonoid (H d s)]
    [∀ d s, Module k (H d s)] (h0 : ∀ d b, b ∉ Set.range ψ → finrank k (H d b) = 0) :
    AddMonoidAlgebra.mapDomain ψ (gradedEulerChar k fun d a => H d (ψ a)) =
      gradedEulerChar k H := by
  set f : ℤ × B → AddMonoidAlgebra ℤ B := fun p =>
    single p.2 ((p.1.negOnePow : ℤ) * (finrank k (H p.1 p.2) : ℤ)) with hf
  have hg : Function.Injective (Prod.map (id : ℤ → ℤ) ψ) := Function.injective_id.prodMap hψ
  have hsupp : ∀ p ∈ Function.support f, p ∈ Set.range (Prod.map (id : ℤ → ℤ) ψ) ↔
      p ∈ (Set.univ : Set (ℤ × B)) := by
    rintro ⟨d, b⟩ hp
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    by_contra hb
    have hb' : b ∉ Set.range ψ := fun ⟨a, ha⟩ => hb ⟨(d, a), by rw [Prod.map_apply, id, ha]⟩
    apply hp
    simp only [hf, h0 d b hb', Nat.cast_zero, mul_zero, single_zero]
  have h1 : gradedEulerChar k H = ∑ᶠ q : ℤ × A, f (Prod.map id ψ q) := by
    unfold gradedEulerChar
    rw [← finsum_mem_range hg, finsum_mem_inter_support_eq' f _ _ hsupp, finsum_mem_univ]
  set Φ : AddMonoidAlgebra ℤ A →+ AddMonoidAlgebra ℤ B :=
    AddMonoidHom.mk' (AddMonoidAlgebra.mapDomain ψ) (AddMonoidAlgebra.mapDomain_add ψ) with hΦ
  have hinj : Function.Injective Φ := AddMonoidAlgebra.mapDomain_injective hψ
  rw [h1]
  unfold gradedEulerChar
  refine (Φ.map_finsum_of_injective hinj _).trans (finsum_congr fun q => ?_)
  exact AddMonoidAlgebra.mapDomain_single

end Module

namespace Grid

namespace Diagram

open AddMonoidAlgebra

variable {n : ℕ} (G : Diagram n)

/-- A grid diagram all of whose columns lie on one component has at most one component. -/
theorem subsingleton_component_of_forall_comp_eq (hG : ∀ i j, G.comp i = G.comp j) :
    Subsingleton G.Component :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun i j => hG i j⟩

/-- On a grid diagram of a knot, every entry of the Alexander multi-grading of a grid state is
its total Alexander grading, an integer. -/
theorem alexander_eq_totalAlexander (hG : ∀ i j, G.comp i = G.comp j)
    (x : Equiv.Perm (Fin n)) (c : G.Component) :
    G.alexander x c = ((G.totalAlexander x : ℤ) : ℚ) := by
  have := G.subsingleton_component_of_forall_comp_eq hG
  rw [G.totalAlexander_cast x, Fintype.sum_subsingleton _ c]

/-- On a grid diagram of a knot, for signs that can serve over `k`, grid homology vanishes in
every Alexander multi-grading whose entry is not an integer. -/
theorem subsingleton_gridHomology_of_forall_ne (hG : ∀ i j, G.comp i = G.comp j)
    (k : Type*) [CommRing k] {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    (Z : Finset (Fin n)) (d : ℤ) (b : G.Component → ℚ)
    (hb : ∀ z : ℤ, b ≠ fun _ => (z : ℚ)) : Subsingleton (G.gridHomology k S Z d b) := by
  by_contra hne
  rw [not_subsingleton_iff_nontrivial, G.gridHomology_eq k S Z hS] at hne
  obtain ⟨⟨x, m⟩, -, hg⟩ := G.exists_generatorDegree_eq_of_nontrivial_blockedHomology k S Z d b
  have hb2 : b = fun c => G.alexander x c - ∑ j ∈ G.columns c, (m j : ℚ) :=
    (congrArg Prod.snd hg).symm
  have := G.subsingleton_component_of_forall_comp_eq hG
  rcases isEmpty_or_nonempty G.Component with h0 | ⟨⟨c₀⟩⟩
  · exact hb 0 (funext fun c => isEmptyElim c)
  · refine hb (G.totalAlexander x - ∑ j ∈ G.columns c₀, (m j : ℤ)) ?_
    rw [hb2]
    funext c
    rw [G.alexander_eq_totalAlexander hG x c, Subsingleton.elim c c₀]
    push_cast
    rfl

/-- **Regrading for a knot.**  On a grid diagram of a knot, for signs that can serve over `k`,
the graded Euler characteristic of grid homology over all Alexander multi-gradings is the image
of the one over the integer gradings. -/
theorem mapDomain_gradedEulerChar_gridHomology_int (hG : ∀ i j, G.comp i = G.comp j)
    [Nonempty G.Component] (k : Type*) [CommRing k] [Nontrivial k] {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) (Z : Finset (Fin n)) :
    mapDomain (fun (s : ℤ) (_ : G.Component) => (s : ℚ))
        (Module.gradedEulerChar k fun d s : ℤ => G.gridHomology k S Z d fun _ => (s : ℚ)) =
      Module.gradedEulerChar k fun (d : ℤ) (b : G.Component → ℚ) => G.gridHomology k S Z d b := by
  obtain ⟨c₀⟩ := ‹Nonempty G.Component›
  refine Module.mapDomain_gradedEulerChar (k := k) (fun (s : ℤ) (_ : G.Component) => (s : ℚ))
    (fun a b h => ?_) (fun d b => G.gridHomology k S Z d b) (fun d b hb => ?_)
  · have h1 : ((a : ℤ) : ℚ) = ((b : ℤ) : ℚ) := congrFun h c₀
    exact_mod_cast h1
  · have := G.subsingleton_gridHomology_of_forall_ne hG k hS Z d b
      (fun z hz => hb ⟨z, hz.symm⟩)
    exact Module.finrank_zero_of_subsingleton

/-- **The Euler characteristic of the hat grid homology of a knot, in one variable.**  Let `G`
be a grid diagram of a knot, of grid number `n`, and `i` a column.  Over a Noetherian domain
`k`, with signs that can serve over `k`, the graded Euler characteristic of the hat version of
grid homology, in which the variable of the column `i` is set to zero, satisfies
`χ(t) * (1 - t⁻¹) ^ (n - 1) = ∑ x, (-1) ^ M(x) * t ^ A(x)`, the sum over the grid states. -/
theorem gradedEulerChar_gridHomology_singleton_mul (hG : ∀ i j, G.comp i = G.comp j) (i : Fin n)
    (k : Type*) [CommRing k] [IsDomain k] [IsNoetherianRing k] {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) :
    Module.gradedEulerChar k (fun d s : ℤ => G.gridHomology k S {i} d fun _ => (s : ℚ)) *
        (1 - T (-1) : ℤ[T;T⁻¹]) ^ (n - 1) = G.stateSum := by
  classical
  have := G.subsingleton_component_of_forall_comp_eq hG
  let ψ : ℤ →+ (G.Component → ℚ) :=
    { toFun := fun s _ => (s : ℚ)
      map_zero' := by funext _; simp
      map_add' := fun a b => by funext _; simp }
  have hψ : Function.Injective ψ := fun a b h => by
    have h1 : ((a : ℤ) : ℚ) = ((b : ℤ) : ℚ) := congrFun h (G.comp i)
    exact_mod_cast h1
  have hZ : ∀ c : G.Component, ∃ z ∈ ({i} : Finset (Fin n)), G.comp z = c := fun c =>
    ⟨i, Finset.mem_singleton_self i, Subsingleton.elim _ _⟩
  -- the multi-graded Euler characteristic is the regraded one
  have : Nonempty G.Component := ⟨G.comp i⟩
  have hχ : AddMonoidAlgebra.mapDomain ψ
      (Module.gradedEulerChar k fun d s : ℤ => G.gridHomology k S {i} d fun _ => (s : ℚ)) =
      Module.gradedEulerChar k fun (d : ℤ) (b : G.Component → ℚ) => G.gridHomology k S {i} d b :=
    G.mapDomain_gradedEulerChar_gridHomology_int hG k hS {i}
  -- the factor
  have hfac : ∀ j : Fin n, (1 - single (-(Pi.single (G.comp j) 1 : G.Component → ℚ)) (1 : ℤ) :
      AddMonoidAlgebra ℤ (G.Component → ℚ)) =
      AddMonoidAlgebra.mapDomainRingHom ℤ ψ (1 - T (-1) : ℤ[T;T⁻¹]) := by
    intro j
    rw [map_sub, map_one]
    congr 1
    change _ = AddMonoidAlgebra.mapDomain ψ (single (-1 : ℤ) (1 : ℤ))
    rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    funext c
    change -((Pi.single (G.comp j) 1 : G.Component → ℚ) c) = (((-1 : ℤ)) : ℚ)
    rw [Subsingleton.elim c (G.comp j), Pi.single_eq_same]
    norm_num
  have hmain := G.gradedEulerChar_gridHomology_mul_prod k hS {i} hZ
  rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_const, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin, ← hχ, ← map_pow] at hmain
  apply AddMonoidAlgebra.mapDomain_injective hψ
  change AddMonoidAlgebra.mapDomainRingHom ℤ ψ _ = AddMonoidAlgebra.mapDomainRingHom ℤ ψ _
  rw [map_mul]
  refine hmain.trans ?_
  unfold stateSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_zsmul]
  change _ = _ • AddMonoidAlgebra.mapDomain ψ (single (G.totalAlexander x) (1 : ℤ))
  rw [AddMonoidAlgebra.mapDomain_single]
  have hA : G.alexander x = ψ (G.totalAlexander x) :=
    funext fun c => G.alexander_eq_totalAlexander hG x c
  rw [hA]
  ext
  simp

end Diagram

end Grid

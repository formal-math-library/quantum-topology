/-
Relabellings of the grid complexes with signs: differentials, gradings and homology.
-/
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.Relabel
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Relabelling the signed grid complexes

A bijection `e` of the grid states, a permutation `σ` of the columns and a bijection `ρ` of the
empty rectangles that are compatible with each other and with the decorations of two grid
diagrams `G` and `G'` of the same grid number carry each of the three signed counts of rectangles
of `G` (the differential of the grid complex, that of its associated graded object, and the
latter with some variables set to zero) to that of `G'`, the signs being carried along `ρ`.  When
moreover the relabelling is compatible with the gradings (`Grid.Diagram.IsGradedRelabelling`) it
carries the Maslov grading, the Alexander filtration and the bigrading of `G` to those of `G'`.

## Main definitions

* `Grid.Diagram.IsGradedRelabelling G G' e σ`: the relabelling keeps the Maslov and Alexander
  functions and carries components to components.
* `Grid.Diagram.relabelGenerators k e σ`: the relabelling of the generators `U^m x`.

## Main results

* `Grid.nonempty_linearEquiv_cyclesModBoundaries_of_ker_of_map`,
  `Grid.exists_semilinearEquiv_endHomology_of_ker_of_range`: an isomorphism of modules that
  carries the cycles of one endomorphism onto the cycles of another and boundaries onto
  boundaries induces an isomorphism of their homologies.
* `Grid.Diagram.relabelChains_differential_of_equiv`,
  `Grid.Diagram.relabelChains_gradedDifferential_of_equiv`,
  `Grid.Diagram.relabelGenerators_blockedBoundary`: relabellings commute with the signed
  differentials.
* `Grid.Diagram.signEquiv_gradedDifferential_of_mul`,
  `Grid.Diagram.generatorSignEquiv_blockedBoundary_of_mul`: changing the signs of the grid states
  before and after a signed count of rectangles.
-/

namespace Grid

/-! ### Homology of intertwined endomorphisms -/

/-- A linear isomorphism `e` of a module `V` onto a module `V'` that carries the kernel of an
endomorphism `d₁` of `V` onto the kernel of an endomorphism `d₂` of `V'`, a submodule `A` onto a
submodule `A'`, and the boundaries under `d₁` of the elements of a submodule `B` onto the
boundaries under `d₂` of the elements of a submodule `B'`, induces an isomorphism from the cycles
of `d₁` in `A` modulo the boundaries of elements of `B` to the cycles of `d₂` in `A'` modulo the
boundaries of elements of `B'`. -/
theorem nonempty_linearEquiv_cyclesModBoundaries_of_ker_of_map {k V V' : Type*} [Ring k]
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] {d₁ : V →ₗ[k] V}
    {d₂ : V' →ₗ[k] V'} (e : V ≃ₗ[k] V') {A B : Submodule k V} {A' B' : Submodule k V'}
    (hker : ∀ c, d₂ (e c) = 0 ↔ d₁ c = 0) (hA : ∀ c, e c ∈ A' ↔ c ∈ A)
    (hB : ∀ c, e c ∈ B'.map d₂ ↔ c ∈ B.map d₁) :
    Nonempty (cyclesModBoundaries d₁ A B ≃ₗ[k] cyclesModBoundaries d₂ A' B') := by
  have hmap : (LinearMap.ker d₁ ⊓ A).map (e : V →ₗ[k] V') = LinearMap.ker d₂ ⊓ A' := by
    ext c
    simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩
      exact ⟨(hker b).2 hb1, (hA b).2 hb2⟩
    · rintro ⟨hc1, hc2⟩
      refine ⟨e.symm c, ⟨?_, ?_⟩, e.apply_symm_apply c⟩
      · exact (hker _).1 (by rw [e.apply_symm_apply]; exact hc1)
      · exact (hA _).1 (by rw [e.apply_symm_apply]; exact hc2)
  refine ⟨Submodule.Quotient.equiv _ _
    ((e.submoduleMap (LinearMap.ker d₁ ⊓ A)).trans (LinearEquiv.ofEq _ _ hmap)) ?_⟩
  ext c
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact Submodule.mem_map.1 ((hB b).2 (Submodule.mem_map.2 hb))
  · intro hc
    obtain ⟨b, rfl⟩ :=
      ((e.submoduleMap (LinearMap.ker d₁ ⊓ A)).trans (LinearEquiv.ofEq _ _ hmap)).surjective c
    exact ⟨b, Submodule.mem_map.1 ((hB b).1 (Submodule.mem_map.2 hc)), rfl⟩

/-- A semilinear isomorphism `e` of a module `V` onto a module `V'` that carries the kernel of an
endomorphism `d₁` of `V` onto the kernel of an endomorphism `d₂` of `V'` and the range of `d₁`
onto the range of `d₂` induces a semilinear isomorphism of their homologies, under which the
classes of the cycles in a subgroup `P` of `V` correspond to the classes of the cycles in a
subgroup `P'` of `V'` as soon as `e` carries `P` onto `P'`. -/
theorem exists_semilinearEquiv_endHomology_of_ker_of_range {R R' V V' : Type*} [Ring R] [Ring R']
    [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R' V'] {ρ : R →+* R'} {ρ' : R' →+* R}
    [RingHomInvPair ρ ρ'] [RingHomInvPair ρ' ρ] {d₁ : V →ₗ[R] V} {d₂ : V' →ₗ[R'] V'}
    (e : V ≃ₛₗ[ρ] V') (hker : ∀ c, d₂ (e c) = 0 ↔ d₁ c = 0)
    (hrange : ∀ c, e c ∈ LinearMap.range d₂ ↔ c ∈ LinearMap.range d₁) :
    ∃ ε : endHomology d₁ ≃ₛₗ[ρ] endHomology d₂,
      ∀ (P : AddSubgroup V) (P' : AddSubgroup V'), (∀ c, e c ∈ P' ↔ c ∈ P) →
        ∀ ξ, ε ξ ∈ endHomologyClasses d₂ P' ↔ ξ ∈ endHomologyClasses d₁ P := by
  have hmap : (LinearMap.ker d₁).map (e : V →ₛₗ[ρ] V') = LinearMap.ker d₂ := by
    ext c
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (hker b).2 hb
    · intro hc
      exact ⟨e.symm c, (hker _).1 (by rw [e.apply_symm_apply]; exact hc), e.apply_symm_apply c⟩
  obtain ⟨e', he'⟩ : ∃ e' : ↥(LinearMap.ker d₁) ≃ₛₗ[ρ] ↥(LinearMap.ker d₂),
      ∀ c, (e' c : V') = e c :=
    ⟨LinearEquiv.ofSubmodules e _ _ hmap, fun c => rfl⟩
  have key : ((LinearMap.range d₁).comap (LinearMap.ker d₁).subtype).map
      (e' : ↥(LinearMap.ker d₁) →ₛₗ[ρ] ↥(LinearMap.ker d₂)) =
      (LinearMap.range d₂).comap (LinearMap.ker d₂).subtype := by
    ext c
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [he']
      exact (hrange b).2 hb
    · intro hc
      obtain ⟨b, rfl⟩ := e'.surjective c
      rw [he'] at hc
      exact ⟨b, (hrange b).1 hc, rfl⟩
  refine ⟨Submodule.Quotient.equiv _ _ e' key, fun P P' hP ξ => ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  constructor
  · rintro ⟨c, hc, hcξ⟩
    refine ⟨e'.symm c, ?_, ?_⟩
    · change ((e'.symm c : ↥(LinearMap.ker d₁)) : V) ∈ P
      rw [← hP, ← he', e'.apply_symm_apply]
      exact hc
    · apply (Submodule.Quotient.equiv _ _ e' key).injective
      rw [← hcξ]
      change Submodule.Quotient.mk (e' (e'.symm c)) = Submodule.Quotient.mk c
      rw [e'.apply_symm_apply]
  · rintro ⟨c, hc, hcb⟩
    rw [← hcb]
    refine ⟨e' c, ?_, rfl⟩
    change ((e' c : ↥(LinearMap.ker d₂)) : V') ∈ P'
    rw [he', hP]
    exact hc

open Equiv

variable {n : ℕ}

namespace Diagram

open MvPolynomial

/-! ### The signed differentials -/

section Differentials

variable (G : Diagram n) (k : Type*) [CommRing k]

/-- **A relabelling of the grid states and of the variables along a bijection of the empty
rectangles commutes with the signed differentials of the associated graded complexes.**  Let `e`
be a bijection of the grid states, `σ` a permutation of the columns and `ρ` a bijection of the
empty rectangles that carries a rectangle from `x` to `y` to a rectangle from `e x` to `e y`,
the rectangles without `X` of `G` to the rectangles without `X` of `G'`, and the `O` of the
column `i` of `G` in a rectangle to the `O` of the column `σ i` of `G'` in its image.  If the
sign `S' (ρ r)` is the sign `S r` for every rectangle `r`, the relabelling of the chains along `e`
and `σ` carries the count of rectangles of `G` with the signs `S` to that of `G'` with the signs
`S'`. -/
theorem relabelChains_gradedDifferential_of_equiv (G' : Diagram n)
    (e : Perm (Fin n) ≃ Perm (Fin n)) (σ : Perm (Fin n)) (ρ : EmptyRectB n ≃ EmptyRectB n)
    (S S' : EmptyRectB n → ℤˣ) (hsrc : ∀ r, (ρ r).src = e r.src) (htgt : ∀ r, (ρ r).tgt = e r.tgt)
    (hX : ∀ r, (∀ i, (ρ r).rect.chain (i, G'.X i) = 0) ↔ ∀ i, r.rect.chain (i, G.X i) = 0)
    (hO : ∀ r i, (ρ r).rect.chain (σ i, G'.O (σ i)) = r.rect.chain (i, G.O i))
    (hS : ∀ r, S' (ρ r) = S r) (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    relabelChains k e σ (G.gradedDifferential k S v) =
      G'.gradedDifferential k S' (relabelChains k e σ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]
  | single x p =>
    rw [relabelChains_single]
    unfold gradedDifferential
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, relabelChains_smul,
      map_sum]
    congr 1
    refine Finset.sum_equiv ρ (fun r => ?_) fun r _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsrc, e.apply_eq_iff_eq, hX]
    · rw [relabelChains_single, htgt, map_mul, map_intCast, hS, map_prod]
      congr 2
      refine Fintype.prod_equiv σ _ _ fun i => ?_
      rw [map_pow, rename_X, hO]

/-- **A relabelling of the grid states and of the variables along a bijection of the empty
rectangles commutes with the signed differentials of the grid complexes.**  Let `e` be a
bijection of the grid states, `σ` a permutation of the columns and `ρ` a bijection of the empty
rectangles that carries a rectangle from `x` to `y` to a rectangle from `e x` to `e y` and the
`O` of the column `i` of `G` in a rectangle to the `O` of the column `σ i` of `G'` in its image.
If the sign `S' (ρ r)` is the sign `S r` for every rectangle `r`, the relabelling of the chains
along `e` and `σ` carries the count of rectangles of `G` with the signs `S` to that of `G'` with
the signs `S'`. -/
theorem relabelChains_differential_of_equiv (G' : Diagram n)
    (e : Perm (Fin n) ≃ Perm (Fin n)) (σ : Perm (Fin n)) (ρ : EmptyRectB n ≃ EmptyRectB n)
    (S S' : EmptyRectB n → ℤˣ) (hsrc : ∀ r, (ρ r).src = e r.src) (htgt : ∀ r, (ρ r).tgt = e r.tgt)
    (hO : ∀ r i, (ρ r).rect.chain (σ i, G'.O (σ i)) = r.rect.chain (i, G.O i))
    (hS : ∀ r, S' (ρ r) = S r) (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    relabelChains k e σ (G.differential k S v) =
      G'.differential k S' (relabelChains k e σ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]
  | single x p =>
    rw [relabelChains_single]
    unfold differential
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, relabelChains_smul,
      map_sum]
    congr 1
    refine Finset.sum_equiv ρ (fun r => ?_) fun r _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsrc, e.apply_eq_iff_eq]
    · rw [relabelChains_single, htgt, map_mul, map_intCast, hS, map_prod]
      congr 2
      refine Fintype.prod_equiv σ _ _ fun i => ?_
      rw [map_pow, rename_X, hO]

/-- The relabelling of the generators `U^m x` of the grid complex along a bijection `e` of the
grid states and a permutation `σ` of the columns: the generator `(x, m)` goes to the generator
`(e x, m ∘ σ⁻¹)`, whose exponent at the column `σ i` is the exponent of `m` at the column `i`. -/
noncomputable def relabelGenerators (e : Perm (Fin n) ≃ Perm (Fin n)) (σ : Perm (Fin n)) :
    ((Perm (Fin n) × (Fin n → ℕ)) →₀ k) ≃ₗ[k] ((Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.domLCongr (e.prodCongr (σ.arrowCongr (Equiv.refl ℕ)))

/-- The relabelling on a multiple of a generator. -/
theorem relabelGenerators_single (e : Perm (Fin n) ≃ Perm (Fin n)) (σ : Perm (Fin n))
    (g : Perm (Fin n) × (Fin n → ℕ)) (a : k) :
    relabelGenerators k e σ (Finsupp.single g a) = Finsupp.single (e g.1, g.2 ∘ σ.symm) a := by
  unfold relabelGenerators
  rw [Finsupp.domLCongr_single]
  rfl

/-- **A relabelling of the generators along a bijection of the empty rectangles commutes with the
signed differentials in which some variables are set to zero.**  Let `e` be a bijection of the
grid states, `σ` a permutation of the columns and `ρ` a bijection of the empty rectangles that
carries a rectangle from `x` to `y` to a rectangle from `e x` to `e y`, the rectangles without
`X` of `G` to the rectangles without `X` of `G'`, and the `O` of the column `i` of `G` in a
rectangle to the `O` of the column `σ i` of `G'` in its image.  If the sign `S' (ρ r)` is the
sign `S r` for every rectangle `r`, the relabelling of the generators carries the count of
rectangles of `G` with the signs `S` and the variables of the columns of `Z` set to zero to that
of `G'` with the signs `S'` and the variables of the columns of the image of `Z` set to zero. -/
theorem relabelGenerators_blockedBoundary (G' : Diagram n) (e : Perm (Fin n) ≃ Perm (Fin n))
    (σ : Perm (Fin n)) (ρ : EmptyRectB n ≃ EmptyRectB n) (S S' : EmptyRectB n → ℤˣ)
    (hsrc : ∀ r, (ρ r).src = e r.src) (htgt : ∀ r, (ρ r).tgt = e r.tgt)
    (hX : ∀ r, (∀ i, (ρ r).rect.chain (i, G'.X i) = 0) ↔ ∀ i, r.rect.chain (i, G.X i) = 0)
    (hO : ∀ r i, (ρ r).rect.chain (σ i, G'.O (σ i)) = r.rect.chain (i, G.O i))
    (hS : ∀ r, S' (ρ r) = S r) (Z : Finset (Fin n))
    (c : (Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    relabelGenerators k e σ (G.blockedBoundary k S Z c) =
      G'.blockedBoundary k S' (Z.map σ.toEmbedding) (relabelGenerators k e σ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]
  | single g a =>
    rw [relabelGenerators_single]
    unfold blockedBoundary
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_equiv ρ (fun r => ?_) fun r _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsrc, e.apply_eq_iff_eq, hX,
        Finset.mem_map_equiv]
      refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h i hi => ?_, fun h i hi => ?_⟩)
      · have h2 := h (σ.symm i) hi
        rwa [← hO, Equiv.apply_symm_apply] at h2
      · have h2 := h (σ i) (by rwa [Equiv.symm_apply_apply])
        rwa [hO] at h2
    · rw [relabelGenerators_single, htgt, hS]
      congr 2
      funext j
      simp only [Function.comp_apply, Pi.add_apply, rectExponent]
      rw [← hO r (σ.symm j), Equiv.apply_symm_apply]

end Differentials

/-! ### Changes of signs -/

section Signs

variable (G : Diagram n) {k : Type*} [CommRing k]

/-- The change of signs by the constant function `1` is the identity. -/
theorem signEquiv_one (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    signEquiv n k (fun _ => 1) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single x p => rw [signEquiv_single, Units.val_one, Int.cast_one, mul_one]

/-- The change of signs of the generators by the constant function `1` is the identity. -/
theorem generatorSignEquiv_one (c : (Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    generatorSignEquiv n k (fun _ => 1) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single g a => rw [generatorSignEquiv_single, Units.val_one, Int.cast_one, mul_one]

/-- If `S₁ r * w y = v x * S₂ r` for every empty rectangle `r` from `x` to `y`, then the change
of signs by `w` after the count of rectangles with the signs `S₁` is the count with the signs
`S₂` after the change of signs by `v`, for the differential of the associated graded object. -/
theorem signEquiv_gradedDifferential_of_mul {S₁ S₂ : EmptyRectB n → ℤˣ}
    {v w : Perm (Fin n) → ℤˣ} (h : ∀ r : EmptyRectB n, S₁ r * w r.tgt = v r.src * S₂ r)
    (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    signEquiv n k w (G.gradedDifferential k S₁ c) =
      G.gradedDifferential k S₂ (signEquiv n k v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single x p =>
    rw [gradedDifferential_single, signEquiv_single, gradedDifferential_single, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hx : r.src = x := (Finset.mem_filter.1 hr).2
    split_ifs with hc
    · rw [signEquiv_single]
      congr 1
      have h2 : ((((S₁ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
          (((w r.tgt : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)) =
          (((v x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
            (((S₂ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) := by
        rw [← Int.cast_mul, ← Units.val_mul, h r, hx, Units.val_mul, Int.cast_mul]
      calc p * ((((S₁ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
            G.chainMonomial k r.rect.chain) * (((w r.tgt : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)
          = p * (((((S₁ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
              (((w r.tgt : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)) *
                G.chainMonomial k r.rect.chain) := by ring
        _ = p * (((v x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
              ((((S₂ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
                G.chainMonomial k r.rect.chain) := by
            rw [h2]; ring
    · rw [map_zero]

/-- If `S₁ r * w y = v x * S₂ r` for every empty rectangle `r` from `x` to `y`, then the change
of signs by `w` after the count of rectangles with the signs `S₁` is the count with the signs
`S₂` after the change of signs by `v`, for the differential in which the variables of the columns
of `Z` are set to zero. -/
theorem generatorSignEquiv_blockedBoundary_of_mul {S₁ S₂ : EmptyRectB n → ℤˣ}
    {v w : Perm (Fin n) → ℤˣ} (h : ∀ r : EmptyRectB n, S₁ r * w r.tgt = v r.src * S₂ r)
    (Z : Finset (Fin n)) (c : (Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    generatorSignEquiv n k w (G.blockedBoundary k S₁ Z c) =
      G.blockedBoundary k S₂ Z (generatorSignEquiv n k v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single g a =>
    rw [blockedBoundary_single, generatorSignEquiv_single, blockedBoundary_single, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hx : r.src = g.1 := (Finset.mem_filter.1 hr).2.1
    rw [generatorSignEquiv_single]
    congr 1
    rw [mul_assoc, mul_assoc, ← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul,
      h r, hx]

end Signs

/-! ### Gradings -/

/-- The bidegree of a generator is `(d, s)` exactly when its Maslov grading is `d` and its
Alexander grading on the component of every column `i` is the value of `s` there. -/
theorem generatorDegree_eq_iff (G : Diagram n) (g : Perm (Fin n) × (Fin n → ℕ)) (d : ℤ)
    (s : G.Component → ℚ) :
    G.generatorDegree g = (d, s) ↔
      G.maslov g.1 - 2 * ∑ i, (g.2 i : ℤ) = d ∧
        ∀ i, G.alexander g.1 (G.comp i) - ∑ j ∈ G.columns (G.comp i), (g.2 j : ℚ) =
          s (G.comp i) := by
  unfold generatorDegree
  rw [Prod.mk.injEq, funext_iff]
  refine and_congr Iff.rfl ⟨fun h i => h _, fun h c => ?_⟩
  obtain ⟨i, rfl⟩ := G.comp_surjective c
  exact h i

/-- The relabelling of the grid states along `e` and of the columns along `σ` is compatible with
the gradings of the diagrams `G` and `G'`: it keeps the Maslov function, `σ` carries the columns
of a component of `G` to the columns of a component of `G'`, and the Alexander function of the
component of a column `i` of `G` is that of the component of the column `σ i` of `G'`. -/
structure IsGradedRelabelling (G G' : Diagram n) (e : Perm (Fin n) ≃ Perm (Fin n))
    (σ : Perm (Fin n)) : Prop where
  /-- The relabelling keeps the Maslov function. -/
  maslov : ∀ x, G'.maslov (e x) = G.maslov x
  /-- The relabelling keeps the Alexander functions. -/
  alexander : ∀ x i, G'.alexander (e x) (G'.comp (σ i)) = G.alexander x (G.comp i)
  /-- The relabelling of the columns carries components to components. -/
  comp : ∀ i j, G'.comp (σ i) = G'.comp (σ j) ↔ G.comp i = G.comp j

namespace IsGradedRelabelling

variable {G G' : Diagram n} {e : Perm (Fin n) ≃ Perm (Fin n)} {σ : Perm (Fin n)}

/-- The inverse of a relabelling compatible with the gradings is compatible with them. -/
theorem symm (h : IsGradedRelabelling G G' e σ) : IsGradedRelabelling G' G e.symm σ.symm where
  maslov y := by rw [← h.maslov, Equiv.apply_symm_apply]
  alexander y j := by
    rw [← h.alexander, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  comp i j := by rw [← h.comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The sum of the exponents over the columns of a component, after the relabelling. -/
theorem sum_columns (h : IsGradedRelabelling G G' e σ) (m : Fin n → ℕ) (i : Fin n) :
    ∑ j ∈ G'.columns (G'.comp (σ i)), ((m ∘ σ.symm) j : ℚ) =
      ∑ j ∈ G.columns (G.comp i), (m j : ℚ) := by
  have h1 : G'.columns (G'.comp (σ i)) = (G.columns (G.comp i)).map σ.toEmbedding := by
    ext j
    rw [Finset.mem_map_equiv, G'.mem_columns, G.mem_columns, ← h.comp, Equiv.apply_symm_apply]
  rw [h1, Finset.sum_map]
  simp

/-- A relabelling compatible with the gradings carries the generators of bidegree `(d, s)` of
`G` to the generators of bidegree `(d, s')` of `G'`, when the multi-gradings `s` and `s'`
correspond along the relabelling of the components. -/
theorem generatorDegree_iff (h : IsGradedRelabelling G G' e σ) {s : G.Component → ℚ}
    {s' : G'.Component → ℚ} (hs : ∀ i, s' (G'.comp (σ i)) = s (G.comp i)) (d : ℤ)
    (x : Perm (Fin n)) (m : Fin n → ℕ) :
    G.generatorDegree (x, m) = (d, s) ↔ G'.generatorDegree (e x, m ∘ σ.symm) = (d, s') := by
  rw [generatorDegree_eq_iff, generatorDegree_eq_iff]
  have hsum : ∑ i, ((m ∘ σ.symm) i : ℤ) = ∑ i, (m i : ℤ) :=
    Equiv.sum_comp σ.symm fun i => (m i : ℤ)
  simp only [h.maslov, hsum]
  refine and_congr Iff.rfl ⟨fun h1 i => ?_, fun h1 i => ?_⟩
  · have h2 := h1 (σ.symm i)
    rw [← h.alexander x (σ.symm i), ← h.sum_columns m (σ.symm i), ← hs,
      Equiv.apply_symm_apply] at h2
    exact h2
  · have h2 := h1 (σ i)
    rwa [h.alexander, h.sum_columns, hs] at h2

variable {k : Type*} [CommRing k]

/-- A relabelling compatible with the gradings carries the summand of bidegree `(d, s)` of the
chains of `G` into the summand of bidegree `(d, s')` of the chains of `G'`. -/
theorem relabelChains_mem_bigradedPiece (h : IsGradedRelabelling G G' e σ)
    {s : G.Component → ℚ} {s' : G'.Component → ℚ} (hs : ∀ i, s' (G'.comp (σ i)) = s (G.comp i))
    {d : ℤ} {v : Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hv : v ∈ G.bigradedPiece k d s) :
    relabelChains k e σ v ∈ G'.bigradedPiece k d s' := by
  have h1 : relabelChains k e σ v ∈
      (G.bigradedPiece k d s).map (relabelChains k e σ).toLinearMap :=
    Submodule.mem_map_of_mem hv
  unfold bigradedPiece at h1 ⊢
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨x, m, hdeg, rfl⟩, rfl⟩
  refine ⟨e x, m.mapDomain σ, ?_, ?_⟩
  · have h2 : (fun i => (m.mapDomain σ) i) = (fun i => m i) ∘ σ.symm := by
      funext i
      exact Finsupp.mapDomain_equiv_apply m i
    rw [h2]
    exact (h.generatorDegree_iff hs d x _).1 hdeg
  · rw [LinearEquiv.coe_coe, relabelChains_single, rename_monomial]

/-- A relabelling compatible with the gradings carries the summand of bidegree `(d, s)` of the
chains of `G` onto the summand of bidegree `(d, s')` of the chains of `G'`. -/
theorem relabelChains_mem_bigradedPiece_iff (h : IsGradedRelabelling G G' e σ)
    {s : G.Component → ℚ} {s' : G'.Component → ℚ} (hs : ∀ i, s' (G'.comp (σ i)) = s (G.comp i))
    (d : ℤ) (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    relabelChains k e σ v ∈ G'.bigradedPiece k d s' ↔ v ∈ G.bigradedPiece k d s := by
  refine ⟨fun hv => ?_, h.relabelChains_mem_bigradedPiece hs⟩
  have hs' : ∀ j, s (G.comp (σ.symm j)) = s' (G'.comp j) := fun j => by
    rw [← hs, Equiv.apply_symm_apply]
  have h2 := h.symm.relabelChains_mem_bigradedPiece (k := k) hs' hv
  rwa [← relabelChains_symm, LinearEquiv.symm_apply_apply] at h2

/-- A relabelling compatible with the gradings carries the summand of Maslov grading `d` of the
grid complex of `G` into that of `G'`. -/
theorem relabelChains_mem_maslovPiece (h : IsGradedRelabelling G G' e σ) {d : ℤ}
    {v : Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hv : v ∈ G.maslovPiece k d) :
    relabelChains k e σ v ∈ G'.maslovPiece k d := by
  have h1 : relabelChains k e σ v ∈ (G.maslovPiece k d).map (relabelChains k e σ).toLinearMap :=
    Submodule.mem_map_of_mem hv
  unfold maslovPiece at h1 ⊢
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨x, m, hdeg, rfl⟩, rfl⟩
  refine ⟨e x, m.mapDomain σ, ?_, ?_⟩
  · have h2 : ∑ i, ((m.mapDomain σ) i : ℤ) = ∑ i, (m i : ℤ) := by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
    rw [h.maslov, h2]
    exact hdeg
  · rw [LinearEquiv.coe_coe, relabelChains_single, rename_monomial]

/-- A relabelling compatible with the gradings carries the summand of Maslov grading `d` of the
grid complex of `G` onto that of `G'`. -/
theorem relabelChains_mem_maslovPiece_iff (h : IsGradedRelabelling G G' e σ) (d : ℤ)
    (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    relabelChains k e σ v ∈ G'.maslovPiece k d ↔ v ∈ G.maslovPiece k d := by
  refine ⟨fun hv => ?_, h.relabelChains_mem_maslovPiece⟩
  have h2 := h.symm.relabelChains_mem_maslovPiece (k := k) hv
  rwa [← relabelChains_symm, LinearEquiv.symm_apply_apply] at h2

/-- A relabelling compatible with the gradings carries the level `s` of the Alexander filtration
of the grid complex of `G` into the level `s'` of that of `G'`, when the multi-gradings `s` and
`s'` correspond along the relabelling of the components. -/
theorem relabelChains_mem_alexanderFiltration (h : IsGradedRelabelling G G' e σ)
    {s : G.Component → ℚ} {s' : G'.Component → ℚ} (hs : ∀ i, s' (G'.comp (σ i)) = s (G.comp i))
    {v : Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hv : v ∈ G.alexanderFiltration k s) :
    relabelChains k e σ v ∈ G'.alexanderFiltration k s' := by
  unfold alexanderFiltration at hv
  induction hv using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hm, rfl⟩ := hc
    refine Submodule.subset_span ⟨e x, m.mapDomain σ, fun c' => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := G'.comp_surjective c'
      have h2 : (fun i => ((m.mapDomain σ) i : ℚ)) =
          fun i => (((fun i => m i) ∘ σ.symm) i : ℚ) := by
        funext i
        rw [Finsupp.mapDomain_equiv_apply]
        rfl
      have h3 := h.sum_columns (fun i => m i) (σ.symm j)
      rw [Equiv.apply_symm_apply] at h3
      have h4 := hm (G.comp (σ.symm j))
      rw [← h.alexander x (σ.symm j), ← hs, Equiv.apply_symm_apply] at h4
      rw [Finset.sum_congr rfl fun i _ => congrFun h2 i, h3]
      exact h4
    · rw [relabelChains_single, rename_monomial]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul p a _ ha => rw [relabelChains_smul]; exact Submodule.smul_mem _ _ ha

/-- A relabelling compatible with the gradings carries the level `s` of the Alexander filtration
of the grid complex of `G` onto the level `s'` of that of `G'`. -/
theorem relabelChains_mem_alexanderFiltration_iff (h : IsGradedRelabelling G G' e σ)
    {s : G.Component → ℚ} {s' : G'.Component → ℚ} (hs : ∀ i, s' (G'.comp (σ i)) = s (G.comp i))
    (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    relabelChains k e σ v ∈ G'.alexanderFiltration k s' ↔ v ∈ G.alexanderFiltration k s := by
  refine ⟨fun hv => ?_, h.relabelChains_mem_alexanderFiltration hs⟩
  have hs' : ∀ j, s (G.comp (σ.symm j)) = s' (G'.comp j) := fun j => by
    rw [← hs, Equiv.apply_symm_apply]
  have h2 := h.symm.relabelChains_mem_alexanderFiltration (k := k) hs' hv
  rwa [← relabelChains_symm, LinearEquiv.symm_apply_apply] at h2

end IsGradedRelabelling

variable {G : Diagram n} {k : Type*} [CommRing k]

/-- A relabelling compatible with the gradings carries the generators of bidegree `(d, s)` of `G`
without variables of the columns of `Z` to those of bidegree `(d, s')` of `G'` without variables
of the columns of the image of `Z`. -/
theorem IsGradedRelabelling.relabelGenerators_mem_gradedPiece_iff {G' : Diagram n}
    {e : Perm (Fin n) ≃ Perm (Fin n)} {σ : Perm (Fin n)} (h : IsGradedRelabelling G G' e σ)
    {s : G.Component → ℚ} {s' : G'.Component → ℚ} (hs : ∀ i, s' (G'.comp (σ i)) = s (G.comp i))
    (Z : Finset (Fin n)) (d : ℤ) (c : (Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    relabelGenerators k e σ c ∈ G'.gradedPiece k (Z.map σ.toEmbedding) d s' ↔
      c ∈ G.gradedPiece k Z d s := by
  unfold gradedPiece relabelGenerators
  rw [Finsupp.mem_supported, Finsupp.mem_supported, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_support_of_injective (Equiv.injective _), Finset.coe_image,
    Set.image_subset_iff]
  refine ⟨fun hc g hg => ?_, fun hc g hg => ?_⟩
  · have h2 := hc hg
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Equiv.prodCongr_apply,
      Prod.map_snd, Finset.mem_map_equiv] at h2 ⊢
    refine ⟨fun i hi => ?_, (h.generatorDegree_iff hs d g.1 g.2).2 h2.2⟩
    have h3 := h2.1 (σ i) (by rwa [Equiv.symm_apply_apply])
    simpa [Equiv.arrowCongr] using h3
  · have h2 := hc hg
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Equiv.prodCongr_apply,
      Prod.map_snd, Finset.mem_map_equiv] at h2 ⊢
    refine ⟨fun i hi => ?_, (h.generatorDegree_iff hs d g.1 g.2).1 h2.2⟩
    have h3 := h2.1 (σ.symm i) hi
    simpa [Equiv.arrowCongr] using h3

end Diagram

end Grid

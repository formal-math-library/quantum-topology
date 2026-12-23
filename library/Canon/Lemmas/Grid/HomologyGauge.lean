/-
Grid homology does not depend on the sign assignment.
-/
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.BlockedSq
import Canon.Lemmas.Grid.ComplexGauge

/-!
# Changing the sign assignment in grid homology

Two sign assignments differ by a gauge (`Grid.SignAssignment.exists_gauge`), and multiplying every
generator by the sign of its grid state intertwines the differentials of the associated graded
grid complexes of the two sign assignments.  Hence the homology groups
of the differentials `Grid.Diagram.blockedBoundary` and `Grid.Diagram.gradedDifferential`, with
their bigradings, do not depend on the sign assignment, over any ring of coefficients.  Over a
ring in which `2 = 0` the two differentials do not depend on the signs at all.
-/

namespace Grid

/-- A linear automorphism that intertwines two endomorphisms of a module and preserves two
submodules `A` and `B` induces an isomorphism between the cycles in `A` modulo the boundaries of
elements of `B` for the two endomorphisms. -/
theorem nonempty_linearEquiv_cyclesModBoundaries {k V : Type*} [Ring k] [AddCommGroup V]
    [Module k V] {d₁ d₂ : V →ₗ[k] V} (e : V ≃ₗ[k] V) (he : ∀ c, e (d₁ c) = d₂ (e c))
    {A B : Submodule k V} (hA : ∀ c, e c ∈ A ↔ c ∈ A) (hB : ∀ c, e c ∈ B ↔ c ∈ B) :
    Nonempty (cyclesModBoundaries d₁ A B ≃ₗ[k] cyclesModBoundaries d₂ A B) := by
  have hmap : (LinearMap.ker d₁ ⊓ A).map (e : V →ₗ[k] V) = LinearMap.ker d₂ ⊓ A := by
    ext c
    simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩
      exact ⟨by rw [← he, hb1, map_zero], (hA b).2 hb2⟩
    · rintro ⟨hc1, hc2⟩
      refine ⟨e.symm c, ⟨?_, ?_⟩, e.apply_symm_apply c⟩
      · apply e.injective
        rw [he, e.apply_symm_apply, hc1, map_zero]
      · exact (hA _).1 (by rw [e.apply_symm_apply]; exact hc2)
  refine ⟨Submodule.Quotient.equiv _ _
    ((e.submoduleMap (LinearMap.ker d₁ ⊓ A)).trans (LinearEquiv.ofEq _ _ hmap)) ?_⟩
  ext c
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨b, ⟨a, ha, hab⟩, rfl⟩
    exact ⟨e a, (hB a).2 ha, by rw [← he, hab]; rfl⟩
  · rintro ⟨a, ha, hac⟩
    obtain ⟨b, rfl⟩ :=
      ((e.submoduleMap (LinearMap.ker d₁ ⊓ A)).trans (LinearEquiv.ofEq _ _ hmap)).surjective c
    refine ⟨b, ⟨e.symm a, (hB _).1 (by rw [e.apply_symm_apply]; exact ha), ?_⟩, rfl⟩
    apply e.injective
    rw [he, e.apply_symm_apply, hac]
    rfl

/-- A linear automorphism `e` that intertwines two endomorphisms of a module induces an
isomorphism of their homologies, under which the classes of the cycles in a subgroup preserved by
`e` correspond. -/
theorem exists_linearEquiv_endHomology {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {d₁ d₂ : V →ₗ[R] V} (e : V ≃ₗ[R] V) (he : ∀ c, e (d₁ c) = d₂ (e c)) :
    ∃ ε : endHomology d₁ ≃ₗ[R] endHomology d₂,
      ∀ P : AddSubgroup V, (∀ c, e c ∈ P ↔ c ∈ P) →
        ∀ ξ, ε ξ ∈ endHomologyClasses d₂ P ↔ ξ ∈ endHomologyClasses d₁ P := by
  have hmap : (LinearMap.ker d₁).map (e : V →ₗ[R] V) = LinearMap.ker d₂ := by
    ext c
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [← he, hb, map_zero]
    · intro hc
      refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
      apply e.injective
      rw [he, e.apply_symm_apply, hc, map_zero]
  obtain ⟨e', he'⟩ : ∃ e' : ↥(LinearMap.ker d₁) ≃ₗ[R] ↥(LinearMap.ker d₂),
      ∀ c, (e' c : V) = e c :=
    ⟨(e.submoduleMap (LinearMap.ker d₁)).trans (LinearEquiv.ofEq _ _ hmap), fun c => rfl⟩
  have key : ((LinearMap.range d₁).comap (LinearMap.ker d₁).subtype).map
      (e' : ↥(LinearMap.ker d₁) →ₗ[R] ↥(LinearMap.ker d₂)) =
      (LinearMap.range d₂).comap (LinearMap.ker d₂).subtype := by
    ext c
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨b, ⟨a, hab⟩, rfl⟩
      exact ⟨e a, by rw [← he, hab, he']⟩
    · rintro ⟨a, hac⟩
      obtain ⟨b, rfl⟩ := e'.surjective c
      refine ⟨b, ⟨e.symm a, ?_⟩, rfl⟩
      apply e.injective
      rw [he, e.apply_symm_apply, hac, he']
  refine ⟨Submodule.Quotient.equiv _ _ e' key, fun P hP ξ => ?_⟩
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
    change ((e' c : ↥(LinearMap.ker d₂)) : V) ∈ P
    rw [he', hP]
    exact hc

/-- In a ring in which `2 = 0` every sign is `1`. -/
theorem intCast_units_eq_one_of_two_eq_zero {R : Type*} [Ring R] (h2 : (2 : R) = 0) (u : ℤˣ) :
    (((u : ℤˣ) : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [Units.val_one, Int.cast_one]
  · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_eq_iff_add_eq_zero,
      one_add_one_eq_two, h2]

namespace Diagram

open MvPolynomial

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]

/-! ### The differential with some variables set to zero -/

/-- Multiplying every generator `U^m x` by the sign `f x` is an involution of the module of the
generators. -/
theorem involutive_linearCombination_generatorSign (n : ℕ) (k : Type*) [CommRing k]
    (f : Equiv.Perm (Fin n) → ℤˣ) :
    Function.Involutive (Finsupp.linearCombination k
      fun g : Equiv.Perm (Fin n) × (Fin n → ℕ) => Finsupp.single g (((f g.1 : ℤˣ) : ℤ) : k)) := by
  intro c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g a =>
    rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
      Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_assoc,
      ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one,
      mul_one]

/-- The automorphism of the module of the generators `U^m x` multiplying every generator by the
sign `f x` of its grid state. -/
noncomputable def generatorSignEquiv (n : ℕ) (k : Type*) [CommRing k]
    (f : Equiv.Perm (Fin n) → ℤˣ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) ≃ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  LinearEquiv.ofInvolutive _ (involutive_linearCombination_generatorSign n k f)

variable {k}

/-- The value of `generatorSignEquiv` on a multiple of a generator. -/
theorem generatorSignEquiv_single (f : Equiv.Perm (Fin n) → ℤˣ)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (a : k) :
    generatorSignEquiv n k f (Finsupp.single g a) =
      Finsupp.single g (a * (((f g.1 : ℤˣ) : ℤ) : k)) := by
  change Finsupp.linearCombination k (fun g : Equiv.Perm (Fin n) × (Fin n → ℕ) =>
    Finsupp.single g (((f g.1 : ℤˣ) : ℤ) : k)) (Finsupp.single g a) = _
  rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- `generatorSignEquiv` multiplies the coefficient of every generator by a sign. -/
theorem generatorSignEquiv_apply (f : Equiv.Perm (Fin n) → ℤˣ)
    (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    generatorSignEquiv n k f c g = c g * (((f g.1 : ℤˣ) : ℤ) : k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply, add_mul]
  | single g' a =>
    rw [generatorSignEquiv_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]

/-- `generatorSignEquiv` is an involution. -/
theorem generatorSignEquiv_generatorSignEquiv (f : Equiv.Perm (Fin n) → ℤˣ)
    (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    generatorSignEquiv n k f (generatorSignEquiv n k f c) = c :=
  involutive_linearCombination_generatorSign n k f c

/-- `generatorSignEquiv` preserves the span of any set of generators. -/
theorem generatorSignEquiv_mem_supported_iff (f : Equiv.Perm (Fin n) → ℤˣ)
    (s : Set (Equiv.Perm (Fin n) × (Fin n → ℕ)))
    (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    generatorSignEquiv n k f c ∈ Finsupp.supported k k s ↔ c ∈ Finsupp.supported k k s := by
  have key : ∀ c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k, c ∈ Finsupp.supported k k s →
      generatorSignEquiv n k f c ∈ Finsupp.supported k k s := by
    intro c hc
    rw [Finsupp.mem_supported] at hc ⊢
    intro g hg
    refine hc ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hg ⊢
    intro h0
    exact hg (by rw [generatorSignEquiv_apply, h0, zero_mul])
  refine ⟨fun h => ?_, key c⟩
  rw [← generatorSignEquiv_generatorSignEquiv f c]
  exact key _ h

/-- If the signs `S₁` and `S₂` differ by the gauge `f`, then `generatorSignEquiv f` intertwines
the two differentials in which the variables of the columns in `Z` are set to zero. -/
theorem generatorSignEquiv_blockedBoundary {S₁ S₂ : EmptyRectB n → ℤˣ}
    {f : Equiv.Perm (Fin n) → ℤˣ} (h : ∀ r : EmptyRectB n, S₁ r = f r.src * f r.tgt * S₂ r)
    (Z : Finset (Fin n)) (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    generatorSignEquiv n k f (G.blockedBoundary k S₁ Z c) =
      G.blockedBoundary k S₂ Z (generatorSignEquiv n k f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single g a =>
    rw [blockedBoundary_single, generatorSignEquiv_single, blockedBoundary_single, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hx : r.src = g.1 := (Finset.mem_filter.1 hr).2.1
    rw [generatorSignEquiv_single]
    congr 1
    have h1 : S₁ r * f r.tgt = f g.1 * S₂ r := by
      rw [h r, hx, mul_right_comm (f g.1 * f r.tgt), mul_assoc (f g.1), Int.units_mul_self,
        mul_one]
    rw [mul_assoc, mul_assoc, ← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul,
      h1]

/-- **Grid homology does not depend on the sign assignment.**  For two sign assignments and any
ring of coefficients, the cycles of bidegree `(d, s)` modulo the boundaries of the elements of
bidegree `(d', s')` of the two differentials with the variables of the columns in `Z` set to
zero are isomorphic. -/
theorem nonempty_linearEquiv_cyclesModBoundaries_blockedBoundary (S₁ S₂ : SignAssignment n)
    (Z : Finset (Fin n)) (d d' : ℤ) (s s' : G.Component → ℚ) :
    Nonempty (cyclesModBoundaries (G.blockedBoundary k S₁.sign Z) (G.gradedPiece k Z d s)
        (G.gradedPiece k Z d' s') ≃ₗ[k]
      cyclesModBoundaries (G.blockedBoundary k S₂.sign Z) (G.gradedPiece k Z d s)
        (G.gradedPiece k Z d' s')) := by
  obtain ⟨f, hf⟩ := S₁.exists_gauge S₂
  exact nonempty_linearEquiv_cyclesModBoundaries (generatorSignEquiv n k f)
    (G.generatorSignEquiv_blockedBoundary hf Z)
    (fun c => generatorSignEquiv_mem_supported_iff f _ c)
    (fun c => generatorSignEquiv_mem_supported_iff f _ c)

/-- Over a ring in which `2 = 0` the differential with the variables of the columns in `Z` set to
zero does not depend on the signs. -/
theorem blockedBoundary_eq_of_two_eq_zero (h2 : (2 : k) = 0) (S S' : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) : G.blockedBoundary k S Z = G.blockedBoundary k S' Z := by
  unfold blockedBoundary
  simp only [intCast_units_eq_one_of_two_eq_zero h2]

/-! ### The differential over the polynomial ring -/

/-- If the signs `S₁` and `S₂` differ by the gauge `f`, then `Grid.Diagram.signEquiv` intertwines
the two differentials of the associated graded object of the grid complex. -/
theorem signEquiv_gradedDifferential {S₁ S₂ : EmptyRectB n → ℤˣ} {f : Equiv.Perm (Fin n) → ℤˣ}
    (h : ∀ r : EmptyRectB n, S₁ r = f r.src * f r.tgt * S₂ r)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    signEquiv n k f (G.gradedDifferential k S₁ c) =
      G.gradedDifferential k S₂ (signEquiv n k f c) := by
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
      have h1 : S₁ r * f r.tgt = f x * S₂ r := by
        rw [h r, hx, mul_right_comm (f x * f r.tgt), mul_assoc (f x), Int.units_mul_self,
          mul_one]
      have h2 : ((((S₁ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
          (((f r.tgt : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)) =
          (((f x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
            (((S₂ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) := by
        rw [← Int.cast_mul, ← Units.val_mul, h1, Units.val_mul, Int.cast_mul]
      calc p * ((((S₁ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
            G.chainMonomial k r.rect.chain) * (((f r.tgt : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)
          = p * (((((S₁ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
              (((f r.tgt : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)) *
                G.chainMonomial k r.rect.chain) := by ring
        _ = p * (((f x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
              ((((S₂ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
                G.chainMonomial k r.rect.chain) := by
            rw [h2]; ring
    · rw [map_zero]

/-- `Grid.Diagram.signEquiv` preserves the span of the generators of each bidegree. -/
theorem signEquiv_mem_bigradedPiece_iff (f : Equiv.Perm (Fin n) → ℤˣ) (d : ℤ)
    (s : G.Component → ℚ) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    signEquiv n k f c ∈ G.bigradedPiece k d s ↔ c ∈ G.bigradedPiece k d s := by
  have key : ∀ c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k, c ∈ G.bigradedPiece k d s →
      signEquiv n k f c ∈ G.bigradedPiece k d s := by
    intro c hc
    unfold bigradedPiece at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨x, m, hd, rfl⟩ := hc
      have h1 : signEquiv n k f (Finsupp.single x (monomial m (1 : k))) =
          (((f x : ℤˣ) : ℤ) : k) • Finsupp.single x (monomial m (1 : k)) := by
        rw [signEquiv_single, Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one,
          show (((f x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) = C (((f x : ℤˣ) : ℤ) : k) by simp,
          mul_comm, C_mul_monomial, mul_one]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, m, hd, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a c _ hc =>
      change (signEquiv n k f).toLinearMap (a • c) ∈ _
      rw [LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ _ hc
  refine ⟨fun h => ?_, key c⟩
  rw [← signEquiv_signEquiv f c]
  exact key _ h

/-- **The minus version of grid homology does not depend on the sign assignment.**  For two sign
assignments and any ring of coefficients, the homologies of the two differentials of the
associated graded object of the grid complex are isomorphic as modules over the polynomial ring,
by an isomorphism under which the classes of the cycles of each bidegree correspond. -/
theorem exists_linearEquiv_endHomology_gradedDifferential (S₁ S₂ : SignAssignment n) :
    ∃ ε : endHomology (G.gradedDifferential k S₁.sign) ≃ₗ[MvPolynomial (Fin n) k]
        endHomology (G.gradedDifferential k S₂.sign),
      ∀ (d : ℤ) (s : G.Component → ℚ) (ξ : endHomology (G.gradedDifferential k S₁.sign)),
        ε ξ ∈ endHomologyClasses (G.gradedDifferential k S₂.sign)
            (G.bigradedPiece k d s).toAddSubgroup ↔
          ξ ∈ endHomologyClasses (G.gradedDifferential k S₁.sign)
            (G.bigradedPiece k d s).toAddSubgroup := by
  obtain ⟨f, hf⟩ := S₁.exists_gauge S₂
  obtain ⟨ε, hε⟩ := exists_linearEquiv_endHomology (signEquiv n k f)
    (G.signEquiv_gradedDifferential hf)
  exact ⟨ε, fun d s ξ => hε _ (fun c => G.signEquiv_mem_bigradedPiece_iff f d s c) ξ⟩

/-- Over a ring in which `2 = 0` the differential of the associated graded object of the grid
complex does not depend on the signs. -/
theorem gradedDifferential_eq_of_two_eq_zero (h2 : (2 : k) = 0) (S S' : EmptyRectB n → ℤˣ) :
    G.gradedDifferential k S = G.gradedDifferential k S' := by
  have h2' : (2 : MvPolynomial (Fin n) k) = 0 := by
    rw [← map_ofNat (C : k →+* MvPolynomial (Fin n) k) 2, h2, map_zero]
  unfold gradedDifferential
  simp only [intCast_units_eq_one_of_two_eq_zero h2']

/-! ### The homology groups -/

/-- **Grid homology does not depend on the sign assignment.**  For two sign assignments and any
ring of coefficients, the grid homology groups of each bidegree, with the variables of the
columns in `Z` set to zero, are isomorphic. -/
theorem nonempty_gridHomology_linearEquiv_of_signAssignment (S₁ S₂ : SignAssignment n)
    (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S₁.sign Z d s ≃ₗ[k] G.gridHomology k S₂.sign Z d s) := by
  rw [G.gridHomology_eq k _ Z (S₁.isSignFunction k), G.gridHomology_eq k _ Z (S₂.isSignFunction k)]
  exact G.nonempty_linearEquiv_cyclesModBoundaries_blockedBoundary S₁ S₂ Z d (d + 1) s s

/-- Over a ring in which `2 = 0` the differential of the associated graded grid complex with the
variables of the columns in `Z` set to zero does not depend on the signs. -/
theorem gridBoundary_eq_of_two_eq_zero (h2 : (2 : k) = 0) (S S' : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) : G.gridBoundary k S Z = G.gridBoundary k S' Z := by
  rw [G.gridBoundary_eq k S Z (isSignFunction_of_two_eq_zero h2 S),
    G.gridBoundary_eq k S' Z (isSignFunction_of_two_eq_zero h2 S'),
    G.blockedBoundary_eq_of_two_eq_zero h2 S S' Z]

/-- Over a ring in which `2 = 0` grid homology does not depend on the signs. -/
theorem gridHomology_eq_of_two_eq_zero (h2 : (2 : k) = 0) (S S' : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) :
    G.gridHomology k S Z d s = G.gridHomology k S' Z d s := by
  unfold gridHomology
  rw [G.gridBoundary_eq_of_two_eq_zero h2 S S' Z]

/-- Over a ring in which `2 = 0` the differential of the associated graded object of the grid
complex does not depend on the signs. -/
theorem minusDifferential_eq_of_two_eq_zero (h2 : (2 : k) = 0) (S S' : EmptyRectB n → ℤˣ) :
    G.minusDifferential k S = G.minusDifferential k S' := by
  unfold minusDifferential
  rw [if_pos (isSignFunction_of_two_eq_zero h2 S), if_pos (isSignFunction_of_two_eq_zero h2 S'),
    G.gradedDifferential_eq_of_two_eq_zero h2 S S']

/-- Over a ring in which `2 = 0` the minus version of grid homology does not depend on the
signs. -/
theorem minusHomology_eq_of_two_eq_zero (h2 : (2 : k) = 0) (S S' : EmptyRectB n → ℤˣ) :
    G.minusHomology k S = G.minusHomology k S' := by
  unfold minusHomology
  rw [G.minusDifferential_eq_of_two_eq_zero h2 S S']

/-- **The minus version of grid homology does not depend on the sign assignment.**  For two sign
assignments and any ring of coefficients, the minus homology modules are isomorphic over the
polynomial ring, by an isomorphism under which the summands of each bidegree correspond. -/
theorem exists_minusHomology_linearEquiv_of_signAssignment (S₁ S₂ : SignAssignment n) :
    ∃ ε : G.minusHomology k S₁.sign ≃ₗ[MvPolynomial (Fin n) k] G.minusHomology k S₂.sign,
      ∀ (d : ℤ) (s : G.Component → ℚ) (ξ : G.minusHomology k S₁.sign),
        ε ξ ∈ G.minusHomologyPiece k S₂.sign d s ↔ ξ ∈ G.minusHomologyPiece k S₁.sign d s := by
  unfold minusHomologyPiece minusHomology minusDifferential
  rw [if_pos (S₁.isSignFunction k), if_pos (S₂.isSignFunction k)]
  exact G.exists_linearEquiv_endHomology_gradedDifferential S₁ S₂

end Diagram

end Grid

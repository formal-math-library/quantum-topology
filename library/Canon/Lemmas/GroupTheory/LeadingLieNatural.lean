import Canon.Lemmas.Algebra.Lie.BracketKernel
import Canon.Lemmas.GroupTheory.ExponentVector
import Canon.Lemmas.GroupTheory.LowerCentralFreeLie

/-!
# Naturality of the leading Lie element

A homomorphism of free groups acts on the free Lie rings through the exponent sums of the images
of the generators, and the leading Lie element commutes with that action. The induced map on
`H ⊗ L(H)` carries the kernel of the bracket map into the kernel of the bracket map.

## Main results

* `FreeGroup.leadingLie_map`: naturality.
* `FreeLieAlgebra.tensorMap_linearLift_mem_bracketKernelB`: the kernel of the bracket map is
  preserved by a linear change of generators.
-/

noncomputable section

open scoped commutatorElement TensorProduct

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X Y : Type*}

/-- The map of free Lie algebras that extends a linear map of the free modules on the
generators. -/
def linearLift (f : (X →₀ R) →ₗ[R] (Y →₀ R)) : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R Y :=
  lift R fun x => generators R Y (f (Finsupp.single x 1))

/-- The value of the extension at a generator. -/
theorem linearLift_of (f : (X →₀ R) →ₗ[R] (Y →₀ R)) (x : X) :
    linearLift f (of R x) = generators R Y (f (Finsupp.single x 1)) :=
  lift_of_apply _ _

/-- The extension commutes with the inclusion of the generators. -/
theorem linearLift_generators (f : (X →₀ R) →ₗ[R] (Y →₀ R)) (v : X →₀ R) :
    linearLift f (generators R X v) = generators R Y (f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single x c =>
    rw [generators_single, map_smul, linearLift_of, ← map_smul, ← map_smul, Finsupp.smul_single,
      smul_eq_mul, mul_one]

/-- The extension respects degrees. -/
theorem linearLift_mem_gradedPart (f : (X →₀ R) →ₗ[R] (Y →₀ R)) {n : ℕ}
    {ℓ : FreeLieAlgebra R X} (hℓ : ℓ ∈ gradedPart R X n) :
    linearLift f ℓ ∈ gradedPart R Y n := by
  rw [← weightPart_one] at hℓ
  refine map_mem_of_mem_weightPart _ (fun p q a ha b hb => lie_mem_gradedPart ha hb)
    (fun x => ?_) hℓ
  rw [linearLift_of, gradedPart_one]
  exact Finsupp.mem_span_range_iff_exists_finsupp.2
    ⟨f (Finsupp.single x 1), (Finsupp.linearCombination_apply R _).symm⟩

/-- The tensor square of the extension carries the kernel of the bracket map into itself. -/
theorem tensorMap_linearLift_mem_bracketKernelB (f : (X →₀ R) →ₗ[R] (Y →₀ R)) {k : ℕ}
    {t : (X →₀ R) ⊗[R] FreeLieAlgebra R X} (ht : t ∈ bracketKernelB R X k) :
    TensorProduct.map f (linearLift f : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R Y) t ∈
      bracketKernelB R Y k := by
  obtain ⟨⟨s, rfl⟩, h0⟩ := mem_bracketKernel_iff_tensorBracket.mp ht
  refine mem_bracketKernel_iff_tensorBracket.mpr ⟨?_, ?_⟩
  · clear ht h0
    induction s using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a y => exact ⟨f a ⊗ₜ ⟨_, linearLift_mem_gradedPart f y.2⟩, rfl⟩
    | add u v hu hv =>
      rw [map_add, map_add]
      exact add_mem hu hv
  · have key : ∀ u : (X →₀ R) ⊗[R] FreeLieAlgebra R X,
        tensorBracket R Y (TensorProduct.map f
          (linearLift f : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R Y) u) =
          linearLift f (tensorBracket R X u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a y =>
        rw [TensorProduct.map_tmul, tensorBracket_tmul, tensorBracket_tmul, LieHom.map_lie]
        exact congrArg (⁅·, _⁆) (linearLift_generators f a).symm
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [key, h0, map_zero]

end FreeLieAlgebra

namespace FreeGroup

open FreeLieAlgebra

variable {X Y : Type*}

/-- The map of free Lie rings induced by a homomorphism of free groups. -/
abbrev lieMap (φ : FreeGroup X →* FreeGroup Y) :=
  FreeLieAlgebra.linearLift (linMap φ)

/-- The value of the induced map at a generator. -/
theorem lieMap_of (φ : FreeGroup X →* FreeGroup Y) (x : X) :
    lieMap φ (FreeLieAlgebra.of ℤ x) = generators ℤ Y (exponentVector Y (φ (of x))).toAdd := by
  refine (FreeLieAlgebra.linearLift_of _ _).trans ?_
  rw [linMap, Finsupp.linearCombination_single, one_smul]

/-- An element leads in degree one with its exponent sums. -/
theorem leadsIn_exponentVector (g : FreeGroup Y) :
    LeadsIn ℤ Y 1 g (generators ℤ Y (exponentVector Y g).toAdd) := by
  induction g using FreeGroup.induction_on with
  | C1 => simpa using leadsIn_one 1
  | of x =>
    have e : generators ℤ Y (exponentVector Y (of x)).toAdd = FreeLieAlgebra.of ℤ x := by
      simp only [exponentVector, lift_apply_of, toAdd_ofAdd]
      exact (generators_single x 1).trans (one_smul ℤ _)
    exact e ▸ leadsIn_of (R := ℤ) x
  | inv_of x ih => simpa using ih.inv Nat.one_pos
  | mul g h hg hh => simpa using hg.mul Nat.one_pos hh

/-- A homomorphism of free groups commutes with leading Lie elements. -/
theorem leadsIn_map (φ : FreeGroup X →* FreeGroup Y) (k : ℕ) :
    ∀ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k, ∃ ℓ,
      LeadsIn ℤ X (k + 1) g ℓ ∧ LeadsIn ℤ Y (k + 1) (φ g) (lieMap φ ℓ) := by
  have hcl : ∀ k : ℕ, ∀ T : Set (FreeGroup X),
      (∀ g ∈ T, ∃ ℓ, LeadsIn ℤ X (k + 1) g ℓ ∧ LeadsIn ℤ Y (k + 1) (φ g) (lieMap φ ℓ)) →
      ∀ g ∈ Subgroup.closure T,
        ∃ ℓ, LeadsIn ℤ X (k + 1) g ℓ ∧ LeadsIn ℤ Y (k + 1) (φ g) (lieMap φ ℓ) := by
    intro k T hT g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hT g hg
    | one => exact ⟨0, leadsIn_one _, by rw [_root_.map_one, map_zero]; exact leadsIn_one _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨ℓ, h1, h2⟩ := ha
      obtain ⟨ℓ', h3, h4⟩ := hb
      exact ⟨ℓ + ℓ', h1.mul k.succ_pos h3, by
        rw [_root_.map_mul, map_add]; exact h2.mul k.succ_pos h4⟩
    | inv a _ ha =>
      obtain ⟨ℓ, h1, h2⟩ := ha
      exact ⟨-ℓ, h1.inv k.succ_pos, by rw [_root_.map_inv, map_neg]; exact h2.inv k.succ_pos⟩
  have h0 : ∀ g : FreeGroup X,
      ∃ ℓ, LeadsIn ℤ X 1 g ℓ ∧ LeadsIn ℤ Y 1 (φ g) (lieMap φ ℓ) := fun g => by
    refine hcl 0 (Set.range of) ?_ g (closure_range_of X ▸ Subgroup.mem_top g)
    rintro _ ⟨x, rfl⟩
    exact ⟨_, leadsIn_of x, by
      rw [lieMap_of]; exact leadsIn_exponentVector _⟩
  induction k with
  | zero => exact fun g _ => h0 g
  | succ k ih =>
    intro g hg
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hg
    refine hcl (k + 1) _ ?_ g hg
    rintro _ ⟨p, hp, q, -, rfl⟩
    obtain ⟨ℓ, h1, h2⟩ := ih p hp
    obtain ⟨ℓ', h3, h4⟩ := h0 q
    exact ⟨⁅ℓ, ℓ'⁆, h1.commutator h3, by
      rw [LieHom.map_lie, map_commutatorElement]
      exact h2.commutator h4⟩

/-- The leading Lie element of an image is the image of the leading Lie element. -/
theorem leadingLie_map (φ : FreeGroup X →* FreeGroup Y) {k : ℕ}
    (g : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
    (g' : (⊤ : Subgroup (FreeGroup Y)).lowerCentralSeries k) (hg : g'.1 = φ g.1) :
    ((leadingLie Y k g').toAdd : FreeLieAlgebra ℤ Y) =
      lieMap φ ((leadingLie X k g).toAdd : FreeLieAlgebra ℤ X) := by
  obtain ⟨ℓ, h1, h2⟩ := leadsIn_map φ k g.1 g.2
  rw [leadingLie_eq h1, leadingLie_eq (hg ▸ h2)]

end FreeGroup

end

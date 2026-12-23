/-
Independence and laws of the value of the equivariant intersection number on classes.
-/
import Canon.Lemmas.Knot.Blanchfield.AvoidingCycles
import Canon.Lemmas.Knot.Blanchfield.EquivariantIndex

/-!
# The value on homology classes

For a cycle `α`, a cycle `β` that avoids the translates of `α` and a chain `c` with `∂ c = Δ β`
the class of `(∑ₖ (α · tᵏ c) Tᵏ) / Δ̄` depends only on the classes of `α` and `β` when the homology
of the covering is torsion.  It is linear in the first class and Hermitian.

## Main results

* `Knot.pairingFraction_eq_of_cycleClass_eq`: independence.
* `Knot.exists_cycles_add`, `Knot.pairingFraction_add_left`: additivity.
* `Knot.exists_cross_mul_eq`: the Hermitian symmetry.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology LaurentPolynomial
open scoped Manifold

noncomputable section

namespace Knot

/-- Fractions with proportional terms are equal. -/
theorem pairingFraction_congr {P P' Δ Δ' : ℤ[T;T⁻¹]} (hΔ : Δ ≠ 0) (hΔ' : Δ' ≠ 0)
    (h : P * invert Δ' = P' * invert Δ) : pairingFraction P Δ = pairingFraction P' Δ' := by
  have h0 : ∀ {D : ℤ[T;T⁻¹]}, D ≠ 0 →
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert D) ≠ 0 := fun hD =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ((map_ne_zero_iff _ invert.injective).2 hD)
  rw [pairingFraction, pairingFraction]
  congr 1
  rw [div_eq_div_iff (h0 hΔ) (h0 hΔ'), ← map_mul, ← map_mul, h]

/-- A multiple of the denominator does not change the class. -/
theorem pairingFraction_add_mul {P Δ : ℤ[T;T⁻¹]} (hΔ : Δ ≠ 0) (L : ℤ[T;T⁻¹]) :
    pairingFraction (P + invert Δ * L) Δ = pairingFraction P Δ := by
  have h0 : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert Δ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ((map_ne_zero_iff _ invert.injective).2 hΔ)
  rw [pairingFraction, pairingFraction, Submodule.Quotient.eq]
  refine ⟨L, ?_⟩
  rw [Algebra.linearMap_apply, map_add, map_mul, add_div, mul_div_cancel_left₀ _ h0]
  ring

/-- Fractions with one denominator add. -/
theorem pairingFraction_add (P P' Δ : ℤ[T;T⁻¹]) :
    pairingFraction (P + P') Δ = pairingFraction P Δ + pairingFraction P' Δ := by
  rw [pairingFraction, pairingFraction, pairingFraction, map_add, add_div,
    Submodule.Quotient.mk_add]

/-- Multiples of a fraction. -/
theorem pairingFraction_mul (f P Δ : ℤ[T;T⁻¹]) :
    pairingFraction (f * P) Δ = f • pairingFraction P Δ := by
  rw [pairingFraction, pairingFraction, ← Submodule.Quotient.mk_smul, Algebra.smul_def, map_mul,
    mul_div_assoc]

variable {E : Type} [TopologicalSpace E] {t : E ≃ₜ E}

/-- The class of a finitely supported 1-chain in the homology of the covering. -/
def chainClass (t : E ≃ₜ E) (α : singularChain E 1) : t.homologyModule :=
  cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm α)

/-- Cycles of one class differ by a boundary. -/
theorem exists_boundary_eq_sub {α α' : singularChain E 1}
    (hα : singularChainBoundary E 1 α = 0) (hα' : singularChainBoundary E 1 α' = 0)
    (h : chainClass t α' = chainClass t α) :
    ∃ γ : singularChain E 2, singularChainBoundary E 2 γ = α' - α := by
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ (K := singularChainComplexB ℤ E) 1
    ((singularChainLinearEquivFinsupp ℤ E 1).symm (α' - α))
    (isCycle_of_boundary_eq_zero (by rw [map_sub, hα, hα', sub_zero])) (by
      rw [map_sub, cycleClass_sub ℤ 1 _ _ (isCycle_of_boundary_eq_zero hα')
        (isCycle_of_boundary_eq_zero hα)]
      exact sub_eq_zero.2 h)
  refine ⟨singularChainLinearEquivFinsupp ℤ E 2 y, ?_⟩
  apply (singularChainLinearEquivFinsupp ℤ E 1).symm.injective
  rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply]
  exact hy

/-- A multiple of a torsion class bounds. -/
theorem exists_boundary_eq_polynomialTranslate {δ : ℤ[T;T⁻¹]} {α : singularChain E 1}
    (hα : singularChainBoundary E 1 α = 0) (h : δ • chainClass t α = 0) :
    ∃ γ : singularChain E 2, singularChainBoundary E 2 γ = polynomialTranslate t δ α := by
  rw [smul_cycleClass_eq t δ hα (chainClass t α) rfl] at h
  have hδα : singularChainBoundary E 1 (polynomialTranslate t δ α) = 0 := by
    rw [singularChainBoundary_polynomialTranslate, hα]
    simp [polynomialTranslate]
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ (K := singularChainComplexB ℤ E) 1
    ((singularChainLinearEquivFinsupp ℤ E 1).symm (polynomialTranslate t δ α))
    (isCycle_of_boundary_eq_zero hδα) h
  refine ⟨singularChainLinearEquivFinsupp ℤ E 2 y, ?_⟩
  apply (singularChainLinearEquivFinsupp ℤ E 1).symm.injective
  rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply]
  exact hy

/-- The class of a sum. -/
theorem chainClass_add {α α' : singularChain E 1} (hα : singularChainBoundary E 1 α = 0)
    (hα' : singularChainBoundary E 1 α' = 0) :
    chainClass t (α + α') = chainClass t α + chainClass t α' := by
  rw [chainClass, map_add, cycleClass_add ℤ 1 _ _ (isCycle_of_boundary_eq_zero hα)
    (isCycle_of_boundary_eq_zero hα')]
  rfl

/-- The class of a translate. -/
theorem chainClass_polynomialTranslate (f : ℤ[T;T⁻¹]) {α : singularChain E 1}
    (hα : singularChainBoundary E 1 α = 0) :
    singularChainBoundary E 1 (polynomialTranslate t f α) = 0 ∧
      chainClass t (polynomialTranslate t f α) = f • chainClass t α :=
  ⟨by rw [singularChainBoundary_polynomialTranslate, hα]; simp [polynomialTranslate],
    (smul_cycleClass_eq t f hα _ rfl).symm⟩

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : E → K.complement}

/-- Chains that avoid each other's translates have disjoint images downstairs. -/
theorem Avoids.disjoint_image (hp : IsInfiniteCyclicCovering p t) {n m : ℕ}
    {a : singularChain E n} {b : singularChain E m} (h : Avoids t a b) :
    ∀ σ ∈ a.support, ∀ ρ ∈ b.support,
      Disjoint (p '' range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋n⦌) σ))
        (p '' range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋m⦌) ρ)) := by
  intro σ hσ ρ hρ
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, hxy⟩
  obtain ⟨k, hk⟩ := (hp.2.2.2.1 _ _).1 hxy
  have hmem : singularSimplexMap m ((t ^ k : E ≃ₜ E) : C(E, E)) ρ ∈
      (translate t k b).support := by
    classical
    rw [translate, singularChainPush, Finsupp.lmapDomain_apply, Finsupp.mem_support_iff,
      Finsupp.mapDomain_apply (singularSimplexMap_injective m (t ^ k).injective)]
    exact Finsupp.mem_support_iff.1 hρ
  exact Set.disjoint_left.1 (h k σ hσ _ hmem) (mem_range_self x) ⟨y, hk⟩

variable (hp : IsInfiniteCyclicCovering p t)
  (htor : Module.IsTorsion ℤ[T;T⁻¹] t.homologyModule)
include hp htor

omit hp in
/-- Every cycle has a multiple that bounds. -/
theorem exists_bound {β : singularChain E 1} (hβ : singularChainBoundary E 1 β = 0) :
    ∃ (Δ : ℤ[T;T⁻¹]) (c : singularChain E 2), Δ ≠ 0 ∧
      singularChainBoundary E 2 c = polynomialTranslate t Δ β := by
  obtain ⟨Δ, hΔ⟩ := @htor (chainClass t β)
  obtain ⟨c, hc⟩ := exists_boundary_eq_polynomialTranslate (δ := (Δ : ℤ[T;T⁻¹])) hβ hΔ
  exact ⟨Δ, c, nonZeroDivisors.coe_ne_zero Δ, hc⟩

variable {α α' β β' : singularChain E 1} {Δ Δ' : ℤ[T;T⁻¹]} {c c' : singularChain E 2}

/-- For one cycle `α` the value depends only on the class of `β`. -/
theorem pairingFraction_eq_of_eq_left (hα : singularChainBoundary E 1 α = 0)
    (hβ : singularChainBoundary E 1 β = 0) (hβ' : singularChainBoundary E 1 β' = 0)
    (hcls : chainClass t β' = chainClass t β) (h : Avoids t α β) (h' : Avoids t α β')
    (hΔ : Δ ≠ 0) (hΔ' : Δ' ≠ 0) (hc : singularChainBoundary E 2 c = polynomialTranslate t Δ β)
    (hc' : singularChainBoundary E 2 c' = polynomialTranslate t Δ' β') :
    pairingFraction (equivariantIndex hp α c) Δ =
      pairingFraction (equivariantIndex hp α c') Δ' := by
  obtain ⟨γ, hγ⟩ := exists_boundary_eq_sub hβ hβ' hcls
  obtain ⟨δ, γα, hδ, hγα⟩ := exists_bound htor hα
  have hadc : IsAdmissible t α c :=
    IsAdmissible.of_cycle hα (by rw [hc]; exact h.polynomialTranslate_right Δ)
  have hadc' : IsAdmissible t α c' :=
    IsAdmissible.of_cycle hα (by rw [hc']; exact h'.polynomialTranslate_right Δ')
  have hadγ : IsAdmissible t α γ := IsAdmissible.of_cycle hα (by rw [hγ]; exact h'.sub_right h)
  obtain ⟨hadm₁, e₁⟩ := equivariantIndex_polynomialTranslate_right hp hadc Δ'
  obtain ⟨hadm₂, e₂⟩ := equivariantIndex_polynomialTranslate_right hp hadγ (Δ' * Δ)
  obtain ⟨hadm₃, e₃⟩ := equivariantIndex_polynomialTranslate_right hp hadc' Δ
  -- a 2-cycle
  have hz : singularChainBoundary E 2 (polynomialTranslate t Δ' c +
      polynomialTranslate t (Δ' * Δ) γ + -polynomialTranslate t Δ c') = 0 := by
    rw [map_add, map_add, map_neg, singularChainBoundary_polynomialTranslate,
      singularChainBoundary_polynomialTranslate, singularChainBoundary_polynomialTranslate, hc,
      hc', hγ, polynomialTranslate_sub_right, ← polynomialTranslate_mul,
      ← polynomialTranslate_mul, mul_comm Δ Δ']
    abel
  have h0 := equivariantIndex_eq_zero_of_boundary_eq_zero hp hδ hα hγα hz
  have hadneg : IsAdmissible t α (-polynomialTranslate t Δ c') := by
    have := hadm₃.zsmul_right (-1)
    rwa [neg_smul, one_smul] at this
  rw [equivariantIndex_add_right hp (hadm₁.add_right hadm₂) hadneg,
    equivariantIndex_add_right hp hadm₁ hadm₂, equivariantIndex_neg_right hp hadm₃, e₁, e₂, e₃,
    map_mul] at h0
  rw [← pairingFraction_add_mul hΔ (equivariantIndex hp α γ)]
  exact pairingFraction_congr hΔ hΔ' (by linear_combination h0)

omit htor in
/-- For one cycle `β` the value depends only on the class of `α`. -/
theorem pairingFraction_eq_of_eq_right (hα : singularChainBoundary E 1 α = 0)
    (hα' : singularChainBoundary E 1 α' = 0) (hβ : singularChainBoundary E 1 β = 0)
    (hcls : chainClass t α' = chainClass t α) (h : Avoids t α β) (h' : Avoids t α' β)
    (hΔ : Δ ≠ 0) (hc : singularChainBoundary E 2 c = polynomialTranslate t Δ β) :
    pairingFraction (equivariantIndex hp α' c) Δ = pairingFraction (equivariantIndex hp α c) Δ := by
  obtain ⟨γ, hγ⟩ := exists_boundary_eq_sub hα hα' hcls
  have hadc : IsAdmissible t α c :=
    IsAdmissible.of_cycle hα (by rw [hc]; exact h.polynomialTranslate_right Δ)
  have hγc : Avoids t (singularChainBoundary E 2 γ) (singularChainBoundary E 2 c) := by
    rw [hγ, hc]
    exact (h'.sub_left h).polynomialTranslate_right Δ
  have hadγc : IsAdmissible t (singularChainBoundary E 2 γ) c :=
    IsAdmissible.of_cycle (Manifold.singularChainBoundary_boundary_eq_zero γ) hγc
  have hadβγ : IsAdmissible t β γ :=
    IsAdmissible.of_cycle hβ (by rw [hγ]; exact h'.symm.sub_right h.symm)
  have e : α' = α + singularChainBoundary E 2 γ := by rw [hγ]; abel
  rw [e, equivariantIndex_add_left hp hadc hadγc, equivariantIndex_boundary_symm hp hγc, hc,
    (equivariantIndex_polynomialTranslate_left hp hadβγ Δ).2, map_mul]
  exact pairingFraction_add_mul hΔ _

/-- **Independence of the choices.** -/
theorem pairingFraction_eq_of_cycleClass_eq (hα : singularChainBoundary E 1 α = 0)
    (hα' : singularChainBoundary E 1 α' = 0) (hβ : singularChainBoundary E 1 β = 0)
    (hβ' : singularChainBoundary E 1 β' = 0) (ha : chainClass t α' = chainClass t α)
    (hb : chainClass t β' = chainClass t β) (h : Avoids t α β) (h' : Avoids t α' β')
    (hΔ : Δ ≠ 0) (hΔ' : Δ' ≠ 0) (hc : singularChainBoundary E 2 c = polynomialTranslate t Δ β)
    (hc' : singularChainBoundary E 2 c' = polynomialTranslate t Δ' β') :
    pairingFraction (equivariantIndex hp α c) Δ =
      pairingFraction (equivariantIndex hp α' c') Δ' := by
  obtain ⟨α₁, β₁, β₃, hα₁, ha₁, hβ₁, hb₁, hβ₃, hb₃, d1, d2, d3, d4⟩ :=
    exists_avoiding_cycles hp α α' β β' hα hβ hβ' (h.disjoint_image hp) (h'.disjoint_image hp)
  replace d1 : Avoids t α β₁ := Avoids.of_disjoint_image hp d1
  replace d2 : Avoids t α₁ β₁ := Avoids.of_disjoint_image hp d2
  replace d3 : Avoids t α₁ β₃ := Avoids.of_disjoint_image hp d3
  replace d4 : Avoids t α' β₃ := Avoids.of_disjoint_image hp d4
  obtain ⟨Δ₁, c₁, hΔ₁, hc₁⟩ := exists_bound htor hβ₁
  obtain ⟨Δ₃, c₃, hΔ₃, hc₃⟩ := exists_bound htor hβ₃
  have hb13 : chainClass t β₃ = chainClass t β₁ := (hb₃.trans hb).trans hb₁.symm
  calc pairingFraction (equivariantIndex hp α c) Δ
      = pairingFraction (equivariantIndex hp α c₁) Δ₁ :=
        pairingFraction_eq_of_eq_left hp htor hα hβ hβ₁ hb₁ h d1 hΔ hΔ₁ hc hc₁
    _ = pairingFraction (equivariantIndex hp α₁ c₁) Δ₁ :=
        (pairingFraction_eq_of_eq_right hp hα hα₁ hβ₁ ha₁ d1 d2 hΔ₁ hc₁).symm
    _ = pairingFraction (equivariantIndex hp α₁ c₃) Δ₃ :=
        pairingFraction_eq_of_eq_left hp htor hα₁ hβ₁ hβ₃ hb13 d2 d3 hΔ₁ hΔ₃ hc₁ hc₃
    _ = pairingFraction (equivariantIndex hp α' c₃) Δ₃ :=
        (pairingFraction_eq_of_eq_right hp hα₁ hα' hβ₃ (ha.trans ha₁.symm) d3 d4 hΔ₃
          hc₃).symm
    _ = pairingFraction (equivariantIndex hp α' c') Δ' :=
        (pairingFraction_eq_of_eq_left hp htor hα' hβ' hβ₃ hb₃ h' d4 hΔ' hΔ₃ hc' hc₃).symm

omit htor in
/-- Two classes have cycles that avoid a common cycle of a third. -/
theorem exists_cycles_add (a a' b : t.homologyModule)
    (htor : Module.IsTorsion ℤ[T;T⁻¹] t.homologyModule) :
    ∃ α α' β : singularChain E 1, singularChainBoundary E 1 α = 0 ∧ chainClass t α = a ∧
      singularChainBoundary E 1 α' = 0 ∧ chainClass t α' = a' ∧
      singularChainBoundary E 1 β = 0 ∧ chainClass t β = b ∧ Avoids t α β ∧ Avoids t α' β := by
  obtain ⟨Δa, hΔa⟩ := @htor a
  obtain ⟨Δb, hΔb⟩ := @htor a'
  obtain ⟨β₀, α₀, -, hβ₀, hβ₀b, hα₀, hα₀a, hd, -⟩ := exists_generalPosition hp b a hΔa
  obtain ⟨β₂, α₂, -, -, -, hα₂, hα₂a, hd₂, -⟩ := exists_generalPosition hp b a' hΔb
  obtain ⟨β, α, α', hβ, hb, hα, ha, hα', ha', -, d, d', -⟩ :=
    exists_avoiding_cycles hp β₀ β₂ α₀ α₂ hβ₀ hα₀ hα₂ hd hd₂
  exact ⟨α, α', β, hα, ha.trans hα₀a, hα', ha'.trans hα₂a, hβ, hb.trans hβ₀b,
    (Avoids.of_disjoint_image hp d).symm, (Avoids.of_disjoint_image hp d').symm⟩

omit htor in
/-- The value of a sum of cycles is the sum of the values. -/
theorem pairingFraction_add_left (hα : singularChainBoundary E 1 α = 0)
    (hα' : singularChainBoundary E 1 α' = 0) (h : Avoids t α β) (h' : Avoids t α' β)
    (hc : singularChainBoundary E 2 c = polynomialTranslate t Δ β) :
    pairingFraction (equivariantIndex hp (α + α') c) Δ =
      pairingFraction (equivariantIndex hp α c) Δ +
        pairingFraction (equivariantIndex hp α' c) Δ := by
  rw [equivariantIndex_add_left hp
    (IsAdmissible.of_cycle hα (by rw [hc]; exact h.polynomialTranslate_right Δ))
    (IsAdmissible.of_cycle hα' (by rw [hc]; exact h'.polynomialTranslate_right Δ)),
    pairingFraction_add]

omit htor in
/-- **Hermitian symmetry.**  With `δ α = ∂ γ` and `Δ β = ∂ c` the numerators of the two values are
conjugate up to the denominators. -/
theorem exists_cross_mul_eq {γ : singularChain E 2} {δ : ℤ[T;T⁻¹]}
    (hα : singularChainBoundary E 1 α = 0) (hβ : singularChainBoundary E 1 β = 0)
    (h : Avoids t α β) (hγ : singularChainBoundary E 2 γ = polynomialTranslate t δ α)
    (hc : singularChainBoundary E 2 c = polynomialTranslate t Δ β) :
    δ * equivariantIndex hp α c = invert Δ * invert (equivariantIndex hp β γ) := by
  have hadc : IsAdmissible t α c :=
    IsAdmissible.of_cycle hα (by rw [hc]; exact h.polynomialTranslate_right Δ)
  have hadγ : IsAdmissible t β γ :=
    IsAdmissible.of_cycle hβ (by rw [hγ]; exact h.symm.polynomialTranslate_right δ)
  rw [← (equivariantIndex_polynomialTranslate_left hp hadc δ).2, ← hγ,
    equivariantIndex_boundary_symm hp (by
      rw [hγ, hc]
      exact (h.polynomialTranslate_left δ).polynomialTranslate_right Δ), hc,
    (equivariantIndex_polynomialTranslate_left hp hadγ Δ).2, map_mul]

end Knot

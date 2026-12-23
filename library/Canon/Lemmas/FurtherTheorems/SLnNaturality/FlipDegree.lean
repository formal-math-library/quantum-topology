/-
The automorphism of a diagonal exchange and the exponents on the boundary of the square.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlipEquiv
import Canon.Lemmas.FurtherTheorems.SLnNaturality.TorusNormal

/-!
# Degrees in a diagonal exchange

The automorphism of a diagonal exchange sends a monomial to a monomial with the rotated exponents on
the boundary of the square, up to a fraction of elements that have no exponents there.

## Main definitions

* `FurtherTheorems.SLnNaturality.innerLattice`: the exponents that vanish on the boundary.
* `FurtherTheorems.SLnNaturality.innerFraction`: the fractions of their monomials.

## Main results

* `FurtherTheorems.SLnNaturality.exists_innerFraction_mul`: the images of monomials.
* `FurtherTheorems.SLnNaturality.exists_innerFraction_mul_symm`: their preimages.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface SLnSkein Matrix QuantumGroup

variable {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] {F : Type*} [Fintype F] (w : Rˣ) (f₁ f₂ : F)
  (k₁ k₂ : Fin 3)

variable (n) in
/-- The exponents of a square that vanish on its boundary and on the other faces. -/
abbrev innerLattice : AddSubgroup (squareLattice n f₁ f₂ k₁ k₂) :=
  ((boundaryValue f₁ f₂ k₁ k₂).comp (squareLattice n f₁ f₂ k₁ k₂).subtype).ker

variable (n R) in
/-- The fractions of elements that vanish on the boundary of the square. -/
def innerFraction : QuantumTorus.FractionField R w (((squareForm n f₁ f₂ k₁ k₂).compl₂
      (innerLattice n f₁ f₂ k₁ k₂).subtype).comp (innerLattice n f₁ f₂ k₁ k₂).subtype) →ₐ[R]
    QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂) :=
  QuantumTorus.FractionField.mapLattice (innerLattice n f₁ f₂ k₁ k₂).subtype
    (QuantumTorus.restrict_apply _ _) (innerLattice n f₁ f₂ k₁ k₂).subtype_injective

variable {f₁ f₂}

/-- Monomials that vanish on the boundary. -/
theorem e_mem_range_innerFraction {x : squareLattice n f₁ f₂ k₁ k₂}
    (hx : boundaryValue f₁ f₂ k₁ k₂ x.1 = 0) :
    QuantumTorus.toFractionField w _ (QuantumTorus.e w (squareForm n f₁ f₂ k₁ k₂) x) ∈
      (innerFraction n R w f₁ f₂ k₁ k₂).range :=
  ⟨QuantumTorus.toFractionField w _ (QuantumTorus.e w _ ⟨x, hx⟩),
    QuantumTorus.FractionField.mapLattice_toFractionField_e _ _ _ _⟩

/-- A homogeneous element is a monomial of its degree, up to a fraction. -/
theorem exists_eq_innerFraction_mul {d : (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ)}
    {x : squareLattice n f₁ f₂ k₁ k₂} (hx : boundaryValue f₁ f₂ k₁ k₂ x.1 = d)
    {z : QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂)} (hz : z ∈ homogeneous w f₁ f₂ k₁ k₂ d) :
    ∃ c, QuantumTorus.toFractionField w _ z = innerFraction n R w f₁ f₂ k₁ k₂ c *
      QuantumTorus.toFractionField w _ (QuantumTorus.e w _ x) := by
  let M : Submodule R (QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂)) :=
    (innerFraction n R w f₁ f₂ k₁ k₂).range.toSubmodule.map
      (LinearMap.mulRight R (QuantumTorus.toFractionField w _ (QuantumTorus.e w _ x)))
  have hM : homogeneous w f₁ f₂ k₁ k₂ d ≤
      M.comap (QuantumTorus.toFractionField w _).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 := e_mem_range_innerFraction (R := R) w k₁ k₂ (x := y - x) (by
      rw [AddSubgroup.coe_sub, map_sub, hx, sub_eq_zero]
      exact hy)
    have h := QuantumTorus.e_add (R := R) (q := w) (squareForm n f₁ f₂ k₁ k₂) (y - x) x
    rw [sub_add_cancel] at h
    show QuantumTorus.toFractionField w _ (QuantumTorus.e w _ y) ∈ M
    rw [h, map_smul, map_mul]
    exact M.smul_mem _ ⟨_, h1, rfl⟩
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hM hz
  exact ⟨c, hc.symm⟩

/-- **The images of monomials** under the automorphism of a diagonal exchange. -/
theorem exists_innerFraction_mul (hn : 2 ≤ n) (hf : f₁ ≠ f₂)
    {ρ : QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂) →ₐ[R]
      QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂)}
    (hρ : ∀ a, ρ (QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 0 a)) =
        QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 1 a))
    (a : squareLattice n f₁ f₂ k₁ k₂) : ∃ x : squareLattice n f₁ f₂ k₁ k₂,
      boundaryValue f₁ f₂ k₁ k₂ a.1 = rotateValue (boundaryValue f₁ f₂ k₁ k₂ x.1) ∧
        ∃ c, ρ (QuantumTorus.toFractionField w _ (QuantumTorus.e w _ a)) =
          innerFraction n R w f₁ f₂ k₁ k₂ c *
            QuantumTorus.toFractionField w _ (QuantumTorus.e w _ x) := by
  let v : squareLattice n f₁ f₂ k₁ k₂ →+ (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ) :=
    (boundaryValue f₁ f₂ k₁ k₂).comp (squareLattice n f₁ f₂ k₁ k₂).subtype
  refine exists_map_e (QuantumTorus.restrict_apply _ (innerLattice n f₁ f₂ k₁ k₂))
    (innerLattice n f₁ f₂ k₁ k₂).subtype_injective ρ (closure_frame hn hf k₁ k₂)
    ((v.comp (AddMonoidHom.fst _ _)).eqLocus ((rotateValue.comp v).comp (AddMonoidHom.snd _ _)))
    ?_ a
  rintro _ ⟨a, rfl⟩
  obtain ⟨d, hd, h1⟩ := exists_frameValue_one_mem (R := R) w k₁ k₂ (by omega) hf a
  obtain ⟨x, hx⟩ : ∃ x : squareLattice n f₁ f₂ k₁ k₂, boundaryValue f₁ f₂ k₁ k₂ x.1 = d := by
    by_contra! hne
    refine frameValue_one_ne_zero w (by omega) hf k₁ k₂ a ?_
    rwa [homogeneous, show {x : squareLattice n f₁ f₂ k₁ k₂ | boundaryValue f₁ f₂ k₁ k₂ x.1 = d} = ∅
      from Set.eq_empty_iff_forall_notMem.2 hne, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot] at h1
  refine ⟨x, hd.trans (congrArg rotateValue hx.symm), ?_⟩
  rw [← frameValue_zero w k₁ k₂ (by omega) hf, hρ]
  exact exists_eq_innerFraction_mul w k₁ k₂ hx h1

omit [Fintype F] in
/-- Four quarter turns. -/
theorem rotateValue_four (d : (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ)) :
    rotateValue (rotateValue (rotateValue (rotateValue d))) = d :=
  Prod.ext (funext fun i => congrArg d.1 (by revert i; decide : i + 1 + 1 + 1 + 1 = i)) rfl

/-- **The preimages of monomials** under the automorphism of a diagonal exchange. -/
theorem exists_innerFraction_mul_symm (hn : 2 ≤ n) (hf : f₁ ≠ f₂)
    {ρ : QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂) ≃ₐ[R]
      QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂)}
    (hρ : ∀ a, ρ (QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 0 a)) =
        QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 1 a))
    (h4 : ∀ x, ρ (ρ (ρ (ρ x))) = x) (a : squareLattice n f₁ f₂ k₁ k₂) :
    ∃ x : squareLattice n f₁ f₂ k₁ k₂,
      boundaryValue f₁ f₂ k₁ k₂ x.1 = rotateValue (boundaryValue f₁ f₂ k₁ k₂ a.1) ∧
        ∃ c, ρ.symm (QuantumTorus.toFractionField w _ (QuantumTorus.e w _ a)) =
          innerFraction n R w f₁ f₂ k₁ k₂ c *
            QuantumTorus.toFractionField w _ (QuantumTorus.e w _ x) := by
  have h := exists_innerFraction_mul w k₁ k₂ hn hf (ρ := ρ.toAlgHom) hρ
  have hinner : ∀ c, ρ (innerFraction n R w f₁ f₂ k₁ k₂ c) ∈
      (innerFraction n R w f₁ f₂ k₁ k₂).range :=
    QuantumTorus.FractionField.map_mem_range_of_closure _
      (ρ.toAlgHom.comp (innerFraction n R w f₁ f₂ k₁ k₂)) Set.univ AddSubgroup.closure_univ
      fun y _ => by
        obtain ⟨x, hx, c, hc⟩ := h y.1
        have hy : boundaryValue f₁ f₂ k₁ k₂ y.1.1 = 0 := y.2
        rw [hy] at hx
        have hx0 : boundaryValue f₁ f₂ k₁ k₂ x.1 = 0 := by
          rw [← rotateValue_four (boundaryValue f₁ f₂ k₁ k₂ x.1), ← hx, map_zero, map_zero,
            map_zero]
        rw [AlgHom.comp_apply, innerFraction,
          QuantumTorus.FractionField.mapLattice_toFractionField_e]
        exact hc ▸ mul_mem ⟨c, rfl⟩ (e_mem_range_innerFraction w k₁ k₂ hx0)
  -- one more step
  have step : ∀ {u : QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂)}
      {y : squareLattice n f₁ f₂ k₁ k₂}, (∃ c, u = innerFraction n R w f₁ f₂ k₁ k₂ c *
        QuantumTorus.toFractionField w _ (QuantumTorus.e w _ y)) →
      ∃ x : squareLattice n f₁ f₂ k₁ k₂,
        boundaryValue f₁ f₂ k₁ k₂ y.1 = rotateValue (boundaryValue f₁ f₂ k₁ k₂ x.1) ∧
          ∃ c, ρ u = innerFraction n R w f₁ f₂ k₁ k₂ c *
            QuantumTorus.toFractionField w _ (QuantumTorus.e w _ x) := by
    rintro _ y ⟨c, rfl⟩
    obtain ⟨c', hc'⟩ := hinner c
    obtain ⟨x, hx, d, hd⟩ := h y
    exact ⟨x, hx, c' * d, by rw [map_mul, map_mul, mul_assoc]; exact congrArg₂ _ hc'.symm hd⟩
  obtain ⟨x₁, h1, e1⟩ := h a
  obtain ⟨x₂, h2, e2⟩ := step e1
  obtain ⟨x₃, h3, e3⟩ := step e2
  refine ⟨x₃, ?_, ?_⟩
  · rw [h1, h2, h3, rotateValue_four]
  · obtain ⟨c, hc⟩ := e3
    exact ⟨c, by rw [AlgEquiv.symm_apply_eq, ← hc]; exact (h4 _).symm⟩

end FurtherTheorems.SLnNaturality

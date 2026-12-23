import Canon.Lie.UniversalFormula

/-!
# Natural formulas and homomorphisms of Lie algebras

A natural formula in `t` commutes with every homomorphism of Lie algebras, and a family of
elements of `U(g)^{⊗ n}[[ℏ]]` that commutes with every homomorphism of Lie algebras is the
family of values of a natural formula: its expression is its value at the free Lie algebra on
the symbols and the tensor that is the sum of the `x i ⊗ y i`.

## Main results

* `LieAlgebra.NaturalFormula.natural`: the values of a natural formula commute with the
  homomorphisms of Lie algebras.
* `LieAlgebra.NaturalFormula.ofNatural`: the natural formula of a family that commutes with
  the homomorphisms of Lie algebras.
* `LieAlgebra.NaturalFormula.existsUnique_value_eq_iff`: such families are the same thing as
  natural formulas.
-/

open scoped TensorProduct

universe u

attribute [local instance] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable (k : Type u) [CommRing k] {g g' g'' : Type u} [LieRing g] [LieAlgebra k g] [LieRing g']
  [LieAlgebra k g'] [LieRing g''] [LieAlgebra k g'']

/-- The homomorphism of tensor powers induced by `f` sends an element `a` of `U(g)` placed in
the factor `i` to its image in `U(g')` placed in the factor `i`. -/
theorem mapTensorPower_single (f : g →ₗ⁅k⁆ g') (n : ℕ) (i : Fin n)
    (a : UniversalEnvelopingAlgebra k g) :
    mapTensorPower k f n (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i a) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g') i (lift k ((ι k).comp f) a) := by
  refine (PiTensorProduct.liftCommute_single _ _ i _).trans ?_
  rfl

/-- The homomorphism of tensor powers induced by a composite is the composite of the induced
homomorphisms. -/
theorem mapTensorPower_comp (f' : g' →ₗ⁅k⁆ g'') (f : g →ₗ⁅k⁆ g') (n : ℕ) :
    mapTensorPower k (f'.comp f) n = (mapTensorPower k f' n).comp (mapTensorPower k f n) := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  refine UniversalEnvelopingAlgebra.hom_ext (R := k) (L := g) ?_
  ext x
  simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply]
  rw [mapTensorPower_single, mapTensorPower_single, mapTensorPower_single, lift_ι_apply,
    lift_ι_apply, LieHom.comp_apply, LieHom.comp_apply, LieHom.comp_apply, lift_ι_apply]
  rfl

/-- The identity of a Lie algebra induces the identity of the tensor powers. -/
theorem mapTensorPower_id (n : ℕ) :
    mapTensorPower k (LieHom.id : g →ₗ⁅k⁆ g) n = AlgHom.id k _ := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  refine UniversalEnvelopingAlgebra.hom_ext (R := k) (L := g) ?_
  ext x
  simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply]
  rw [mapTensorPower_single, lift_ι_apply]
  rfl

end UniversalEnvelopingAlgebra

namespace LieAlgebra

variable {k : Type u} [CommRing k]

/-- Every tensor in `g ⊗ g` is a finite sum of terms `a i ⊗ b i`. -/
theorem exists_eq_sum_tmul {g : Type u} [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g) :
    ∃ (r : ℕ) (a b : Fin r → g), t = ∑ i, a i ⊗ₜ[k] b i := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul x y => exact ⟨1, fun _ => x, fun _ => y, by simp⟩
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨r₁, a₁, b₁, rfl⟩ := h₁
    obtain ⟨r₂, a₂, b₂, rfl⟩ := h₂
    refine ⟨r₁ + r₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp

namespace NaturalFormula

variable {n : ℕ}

/-- The values of a natural formula commute with the homomorphisms of Lie algebras: a
homomorphism `f : g → g'` carries the value at `(g, t)` to the value at `(g', (f ⊗ f) t)`. -/
theorem natural (Ψ : NaturalFormula k n) {g g' : Type u} [LieRing g] [LieAlgebra k g]
    [LieRing g'] [LieAlgebra k g'] (f : g →ₗ⁅k⁆ g') (t : g ⊗[k] g) :
    Ψ.value g' (TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') t) =
      PowerSeries.map (UniversalEnvelopingAlgebra.mapTensorPower k f n).toRingHom
        (Ψ.value g t) := by
  obtain ⟨r, a, b, rfl⟩ := exists_eq_sum_tmul t
  have h : TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') (∑ i, a i ⊗ₜ[k] b i) =
      ∑ i, (fun i => f (a i)) i ⊗ₜ[k] (fun i => f (b i)) i := by
    simp [map_sum]
  have hf : FreeLieAlgebra.lift k (Sum.elim (fun i => f (a i)) (fun i => f (b i))) =
      f.comp (FreeLieAlgebra.lift k (Sum.elim a b)) := by
    refine FreeLieAlgebra.hom_ext fun x => ?_
    rcases x with i | i <;> simp [FreeLieAlgebra.lift_of_apply]
  rw [h, Ψ.value_eq, Ψ.value_eq, hf, UniversalEnvelopingAlgebra.mapTensorPower_comp]
  ext m
  simp [PowerSeries.coeff_map]

/-- A family of elements of `U(g)^{⊗ n}[[ℏ]]`, one for each Lie algebra `g` and each tensor `t`,
that commutes with the homomorphisms of Lie algebras is a natural formula: its expression is
its value at the free Lie algebra on the symbols `x i`, `y i` and the sum of the
`x i ⊗ y i`. -/
noncomputable def ofNatural
    (value : ∀ (g : Type u) [LieRing g] [LieAlgebra k g],
      g ⊗[k] g → PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))
    (natural : ∀ {g g' : Type u} [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']
      (f : g →ₗ⁅k⁆ g') (t : g ⊗[k] g),
      value g' (TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') t) =
        PowerSeries.map (UniversalEnvelopingAlgebra.mapTensorPower k f n).toRingHom
          (value g t)) :
    NaturalFormula k n where
  expr r := value (FreeLieAlgebra k (Fin r ⊕ Fin r))
    (∑ i, FreeLieAlgebra.of k (Sum.inl i) ⊗ₜ[k] FreeLieAlgebra.of k (Sum.inr i))
  value := value
  value_eq g _ _ r a b := by
    rw [← natural]
    congr 1
    simp [map_sum, FreeLieAlgebra.lift_of_apply]

/-- The expression of a natural formula is its value at the free Lie algebra on the symbols. -/
theorem expr_eq (Ψ : NaturalFormula k n) (r : ℕ) :
    Ψ.expr r = Ψ.value (FreeLieAlgebra k (Fin r ⊕ Fin r))
      (∑ i, FreeLieAlgebra.of k (Sum.inl i) ⊗ₜ[k] FreeLieAlgebra.of k (Sum.inr i)) := by
  have h : FreeLieAlgebra.lift k (Sum.elim (fun i : Fin r => FreeLieAlgebra.of k (Sum.inl i))
      fun i => FreeLieAlgebra.of k (Sum.inr i)) =
      (LieHom.id : FreeLieAlgebra k (Fin r ⊕ Fin r) →ₗ⁅k⁆ _) :=
    FreeLieAlgebra.hom_ext fun x => by rcases x with i | i <;> simp [FreeLieAlgebra.lift_of_apply]
  rw [Ψ.value_eq, h, UniversalEnvelopingAlgebra.mapTensorPower_id]
  ext m
  simp

/-- A natural formula is determined by its values. -/
theorem ext_value {Ψ Ψ' : NaturalFormula k n} (h : ∀ (g : Type u) [LieRing g] [LieAlgebra k g]
    (t : g ⊗[k] g), Ψ.value g t = Ψ'.value g t) : Ψ = Ψ' := by
  have he : Ψ.expr = Ψ'.expr := funext fun r => by rw [expr_eq, expr_eq, h]
  have hv : @Ψ.value = @Ψ'.value := by
    funext g _ _ t
    exact h g t
  obtain ⟨_, _, _⟩ := Ψ
  obtain ⟨_, _, _⟩ := Ψ'
  congr

/-- **The natural formulas are the families that commute with the homomorphisms of Lie algebras.**
The elements `F g t` are the values of a natural formula, and then of exactly one, if and only if
every homomorphism `f : g → g'` carries `F g t` to `F g' ((f ⊗ f) t)`. -/
theorem existsUnique_value_eq_iff
    (F : ∀ (g : Type u) [LieRing g] [LieAlgebra k g],
      g ⊗[k] g → PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :
    (∃! Ψ : NaturalFormula k n, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
        Ψ.value g t = F g t) ↔
      ∀ (g g' : Type u) [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']
        (f : g →ₗ⁅k⁆ g') (t : g ⊗[k] g),
        F g' (TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') t) =
          PowerSeries.map (UniversalEnvelopingAlgebra.mapTensorPower k f n).toRingHom (F g t) :=
  ⟨fun ⟨Ψ, hΨ, _⟩ g g' _ _ _ _ f t => by rw [← hΨ, ← hΨ, Ψ.natural], fun h =>
    ⟨ofNatural F fun f t => h _ _ f t, fun _ _ _ _ => rfl, fun _ hΨ => ext_value hΨ⟩⟩

end NaturalFormula

section Symbols

variable {X : Type*} {n : ℕ}

theorem one_mem_symbolSpan : 1 ∈ symbolSpan k X n := Submodule.subset_span (Set.mem_insert _ _)

theorem legι_of_mem_symbolSpan (i : Fin n) (z : X) :
    UniversalEnvelopingAlgebra.legι k (FreeLieAlgebra k X) n i (FreeLieAlgebra.of k z) ∈
      symbolSpan k X n :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(i, z), rfl⟩)

/-- An element of degree at most `d` in the generators has degree at most `e` for `d ≤ e`. -/
theorem symbolSpan_pow_mono {d e : ℕ} (h : d ≤ e) :
    symbolSpan k X n ^ d ≤ symbolSpan k X n ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih =>
    refine ih.trans fun x hx => ?_
    rw [pow_succ, ← mul_one x]
    exact Submodule.mul_mem_mul hx one_mem_symbolSpan

end Symbols

end LieAlgebra

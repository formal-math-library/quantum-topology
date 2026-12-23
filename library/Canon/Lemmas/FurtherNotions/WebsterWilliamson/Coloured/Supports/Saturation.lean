import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedStack
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Space
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The translates of an open subspace

The translates of the open subspace where a function on the space of a quotient stack is invertible
form an open substack. Its complement consists of the points such that the function vanishes at all
translates.

## Main definitions

* `WebsterWilliamson.coefficientIdeal z`: the ideal of the coefficients of an element of a tensor
  product with a vector space.
* `WebsterWilliamson.QuotientStack.translateEquations hg f`: the equations of the complement.
-/

open TensorProduct

noncomputable section

namespace WebsterWilliamson

section Coefficients

variable {k H A B : Type} [Field k] [CommRing H] [Algebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] (z : A ⊗[k] H)

/-- The ideal of the coefficients of an element of a tensor product with a vector space. -/
def coefficientIdeal : Ideal A :=
  Ideal.span (Set.range ((Algebra.TensorProduct.basis A (Module.Free.chooseBasis k H)).repr z))

theorem apply_mem_coefficientIdeal (l : A ⊗[k] H →ₗ[A] A) : l z ∈ coefficientIdeal z := by
  have h := congrArg l
    ((Algebra.TensorProduct.basis A (Module.Free.chooseBasis k H)).linearCombination_repr z)
  rw [Finsupp.linearCombination_apply, map_finsuppSum] at h
  rw [← h]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  simp only [map_smul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem coefficientIdeal_apply_le (f : A ⊗[k] H →ₗ[A] A ⊗[k] H) :
    coefficientIdeal (f z) ≤ coefficientIdeal z := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  exact apply_mem_coefficientIdeal z
    ((Algebra.TensorProduct.basis A (Module.Free.chooseBasis k H)).coord i ∘ₗ f)

theorem map_coefficientIdeal (f : A →ₐ[k] B) : (coefficientIdeal z).map f =
    coefficientIdeal (Algebra.TensorProduct.map f (.id k H) z) := by
  have h : f ∘ (Algebra.TensorProduct.basis A (Module.Free.chooseBasis k H)).repr z =
      (Algebra.TensorProduct.basis B (Module.Free.chooseBasis k H)).repr
        (Algebra.TensorProduct.map f (.id k H) z) := by
    induction z with
    | zero => simp
    | add x y hx hy =>
      ext i
      simpa using congr($(congrFun hx i) + $(congrFun hy i))
    | tmul a x =>
      ext i
      simp [Algebra.TensorProduct.basis_repr_tmul]
  rw [coefficientIdeal, Ideal.map_span, ← Set.range_comp, h, coefficientIdeal]

end Coefficients

namespace QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {H : Type} [CommRing H] [Algebra k H]
  {g : S.Group H} (hg : ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Group B),
    ∃! f : H →ₐ[k] B, mapGroup f g = y) (f : SemiInvariant S.spaceStack)

variable (g) in
/-- The value of a function at the translate of a point by the universal element of the group. -/
def universalValue {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) : A ⊗[k] H :=
  f.value (S := S.spaceStack)
    (mapGroup (S := S) (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H) g •
      mapPoint (S := S) (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H) x)

theorem map_universalValue {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A ⊗[k] H →ₐ[k] B) (x : S.Points A) : φ (universalValue g f x) =
      f.value (S := S.spaceStack) (mapGroup (φ.comp Algebra.TensorProduct.includeRight) g •
        mapPoint (S := S) (φ.comp Algebra.TensorProduct.includeLeft) x) := by
  refine (f.map_value φ _).trans (congrArg f.value ?_)
  refine (mapPoint_smul (S := S) φ _ _).trans ?_
  rw [mapGroup_comp, mapPoint_comp]

/-- The equations of the points such that a function vanishes at all translates. -/
def translateEquations : Equations S where
  ideal x := coefficientIdeal (universalValue g f x)
  map_ideal φ x := by
    rw [map_coefficientIdeal]
    refine congrArg coefficientIdeal ((map_universalValue f _ x).trans ?_)
    rw [Algebra.TensorProduct.map_comp_includeRight, Algebra.TensorProduct.map_comp_includeLeft,
      AlgHom.comp_id, mapPoint_comp]
    rfl
  ideal_smul_le {A} _ _ t x := by
    obtain ⟨u, hu, -⟩ := hg (A ⊗[k] H) (mapGroup Algebra.TensorProduct.includeRight g *
      mapGroup Algebra.TensorProduct.includeLeft t)
    let τ : A ⊗[k] H →ₐ[A] A ⊗[k] H :=
      Algebra.TensorProduct.lift (Algebra.ofId A _) u fun _ _ ↦ Commute.all _ _
    have h₁ : (τ.restrictScalars k).comp Algebra.TensorProduct.includeRight = u :=
      AlgHom.ext fun a ↦ by simp [τ]
    have h₂ : (τ.restrictScalars k).comp Algebra.TensorProduct.includeLeft =
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H) :=
      AlgHom.ext fun a ↦ by simp [τ, Algebra.ofId_apply]
    refine (Eq.le (congrArg coefficientIdeal ?_)).trans (coefficientIdeal_apply_le
      (universalValue g f x) τ.toLinearMap)
    refine Eq.trans ?_ (map_universalValue f (τ.restrictScalars k) x).symm
    rw [h₁, h₂, hu, mul_smul, ← mapPoint_smul]
    rfl

variable {f}

/-- The function itself is one of the equations. -/
theorem value_mem_ideal_translateEquations {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) :
    f.value (S := S.spaceStack) x ∈ (translateEquations hg f).ideal x := by
  obtain ⟨u, hu, -⟩ := hg A 1
  let ε : A ⊗[k] H →ₐ[A] A := Algebra.TensorProduct.lift (.id A A) u fun _ _ ↦ Commute.all _ _
  have h₁ : (ε.restrictScalars k).comp Algebra.TensorProduct.includeRight = u :=
    AlgHom.ext fun a ↦ by simp [ε]
  have h₂ : (ε.restrictScalars k).comp Algebra.TensorProduct.includeLeft = .id k A :=
    AlgHom.ext fun a ↦ by simp [ε]
  have h₃ : ε (universalValue g f x) = f.value (S := S.spaceStack) x := by
    refine (map_universalValue f (ε.restrictScalars k) x).trans (congrArg f.value ?_)
    rw [h₁, h₂, hu, one_smul, mapPoint_id]
  exact h₃ ▸ apply_mem_coefficientIdeal _ ε.toLinearMap

/-- The translates contain the open subspace. -/
theorem mem_openPart_translateEquations {A : Type} [CommRing A] [Algebra k A] {x : S.Points A}
    (hx : IsUnit (f.value (S := S.spaceStack) x)) : x ∈ (translateEquations hg f).openPart.1 A :=
  Ideal.eq_top_of_isUnit_mem _ (value_mem_ideal_translateEquations hg x) hx

/-- Let the points of the group over `F` be dense. Then a point of the open substack over an algebra
over `F` has a translate where the function does not vanish. -/
theorem exists_value_smul_notMem {F : Type} [Field F] [Algebra k F]
    (hF : ∀ (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
      (z : L ⊗[k] H), z ≠ 0 → ∃ t : H →ₐ[k] F, Algebra.TensorProduct.productMap (.id k L)
        ((IsScalarTower.toAlgHom k F L).comp t) z ≠ 0)
    {A : Type} [CommRing A] [Algebra k A] [Algebra F A] [IsScalarTower k F A] {x : S.Points A}
    (hx : x ∈ (translateEquations hg f).openPart.1 A) (P : PrimeSpectrum A) :
    ∃ t : S.Group A, f.value (S := S.spaceStack) (t • x) ∉ P.asIdeal := by
  let L := P.asIdeal.ResidueField
  let ψ : A →ₐ[k] L := IsScalarTower.toAlgHom k A L
  have hψ (a : A) : ψ a = 0 ↔ a ∈ P.asIdeal := Ideal.algebraMap_residueField_eq_zero
  have h₁ : universalValue g f (mapPoint ψ x) ≠ 0 := fun h ↦ by
    have h₂ : coefficientIdeal (universalValue g f (mapPoint ψ x)) = ⊤ :=
      OpenPart.map (U := (translateEquations hg f).openPart) ψ hx
    refine top_ne_bot (h₂.symm.trans (Ideal.span_eq_bot.2 ?_))
    rintro _ ⟨i, rfl⟩
    rw [h, map_zero]
    rfl
  obtain ⟨t, ht⟩ := hF L _ h₁
  refine ⟨mapGroup ((IsScalarTower.toAlgHom k F A).comp t) g, fun h ↦ ht ?_⟩
  refine ((map_universalValue f _ _).trans (congrArg f.value ?_)).trans
    ((f.map_value ψ _).symm.trans ((hψ _).2 h))
  rw [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right, mapPoint_id]
  refine Eq.trans ?_ (mapPoint_smul (S := S) ψ _ x).symm
  rw [← mapGroup_comp]
  exact congrArg (mapGroup · g • mapPoint ψ x) (AlgHom.ext fun a ↦
    IsScalarTower.algebraMap_apply F A L (t a))

end QuotientStack

end WebsterWilliamson

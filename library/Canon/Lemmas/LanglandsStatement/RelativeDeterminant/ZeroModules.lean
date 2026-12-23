import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.SameQuotients

/-!
# The relative determinant of zero modules

Between zero modules the relative determinant is free on the element that is the identity of the
determinant of zero.  Its canonical maps send a multiple of this element to the multiple by the
image of the scalar, to the same multiple, and a product to the product.

## Main definitions

* `LanglandsStatement.RelativeDet.multiple`: the multiples.

## Main results

* `LanglandsStatement.RelativeDet.isPushedBy_multiple_iff`
* `LanglandsStatement.RelativeDet.isExtensionOf_iff_multiple`
* `LanglandsStatement.RelativeDet.isComposite_iff_multiple`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

section Scalar

variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- The exterior algebra of zero is the ring. -/
theorem algebraMap_algebraMapInv [Subsingleton M] (x : ExteriorAlgebra R M) :
    algebraMap R (ExteriorAlgebra R M) (algebraMapInv x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [algebraMap_leftInverse M r]
  | ι v => rw [Subsingleton.elim v 0, map_zero, map_zero, map_zero]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem mem_determinant_of_subsingleton [Subsingleton M] (x : ExteriorAlgebra R M) :
    x ∈ determinant R M := fun v => by
  rw [Subsingleton.elim v 0, map_zero, zero_mul]

theorem algebraMapInv_map (f : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    algebraMapInv (map f x) = algebraMapInv x :=
  AlgHom.congr_fun (ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by
    simp [algebraMapInv]) : algebraMapInv.comp (map f) = algebraMapInv) x

theorem algebraMapInv_exteriorMap {R' : Type u} [CommRing R'] {σ : R →+* R'} {M' : Type u}
    [AddCommGroup M'] [Module R' M'] (f : M →ₛₗ[σ] M') (x : ExteriorAlgebra R M) :
    algebraMapInv (exteriorMap f x) = σ (algebraMapInv x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [exteriorMap_algebraMap, algebraMap_leftInverse M' (σ r), algebraMap_leftInverse M r]
  | ι v => rw [exteriorMap_ι]; simp [algebraMapInv]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

end Scalar

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [Subsingleton N₀] [Subsingleton N₁]
  {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}

theorem isLattice_of_subsingleton (L : Submodule A N₀) : IsLattice R J L :=
  ⟨inferInstance, inferInstance, 0, (Subsingleton.elim _ _).le⟩

/-- Between zero modules there is one common lattice. -/
local instance uniqueCommonLattice : Unique (CommonLattice R J Γ) where
  default := ⟨Γ, le_rfl, isLattice_of_subsingleton _, isLattice_of_subsingleton _⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

variable (R J Γ) in
/-- The family that multiplies by a scalar in degree zero. -/
def scalarFamily (c : R) : Family R J Γ := fun _ =>
  LinearMap.codRestrict _ (Algebra.linearMap R _ ∘ₗ LinearMap.mulLeft R c ∘ₗ
    algebraMapInv.toLinearMap ∘ₗ Submodule.subtype _) fun _ => mem_determinant_of_subsingleton _

/-- A scalar carries exactly the elements with a multiple in degree zero. -/
theorem carries_scalarFamily_iff {c : R} {L : CommonLattice R J Γ} {x : ExteriorAlgebra R N₀}
    {y : ExteriorAlgebra R N₁} :
    Carries (scalarFamily R J Γ c) L x y ↔ algebraMapInv y = c * algebraMapInv x := by
  rw [← algebraMapInv_map (L.left.mkQ.restrictScalars R) x,
    ← algebraMapInv_map (L.right.mkQ.restrictScalars R) y]
  refine (exists_prop_of_true (mem_determinant_of_subsingleton _)).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact (congrArg algebraMapInv h).symm.trans (algebraMap_leftInverse _ _)
  · exact (congrArg (algebraMap R _) h).symm.trans (algebraMap_algebraMapInv _)

variable (R J Γ) in
/-- **The relative determinant of zero modules** is the ring: the multiples of the element that is
the identity of the determinant of zero. -/
def multiple : R ≃ₗ[R] relativeDetLine R J Γ where
  toFun c := ⟨scalarFamily R J Γ c, fun L L' _ u _ x _ => ⟨algebraMap R _ (c * algebraMapInv x),
    carries_scalarFamily_iff.2 (algebraMap_leftInverse _ _), carries_scalarFamily_iff.2
      ((map_mul _ _ _).trans ((congrArg₂ (· * ·) (algebraMap_leftInverse _ _)
        ((algebraMapInv_map _ u).trans (algebraMapInv_map _ u).symm)).trans
          ((mul_assoc _ _ _).trans (congrArg (c * ·) (map_mul _ _ _).symm))))⟩⟩
  map_add' a b := Subtype.ext (funext fun L => LinearMap.ext fun x => Subtype.ext
    ((congrArg (algebraMap R _) (add_mul a b (algebraMapInv x.1))).trans (map_add _ _ _)))
  map_smul' a b := Subtype.ext (funext fun L => LinearMap.ext fun x => Subtype.ext
    ((congrArg (algebraMap R _) (mul_assoc a b (algebraMapInv x.1))).trans
      ((Algebra.linearMap R _).map_smul a _)))
  invFun ω := algebraMapInv (ω.1 default ⟨1, mem_determinant_of_subsingleton _⟩).1
  left_inv c := (algebraMap_leftInverse _ _).trans
    ((congrArg (c * ·) (map_one (algebraMapInv (R := R)))).trans (mul_one c))
  right_inv ω := Subtype.ext (funext fun L => LinearMap.ext fun x => Subtype.ext (by
    obtain rfl := Subsingleton.elim default L
    have e : x = algebraMapInv x.1 • ⟨1, mem_determinant_of_subsingleton _⟩ := Subtype.ext
      ((algebraMap_algebraMapInv x.1).symm.trans (Algebra.algebraMap_eq_smul_one _))
    conv_rhs => rw [e, map_smul]
    exact ((congrArg _ (mul_comm _ _)).trans (map_mul _ _ _)).trans
      ((congrArg (algebraMap R _ (algebraMapInv x.1) * ·) (algebraMap_algebraMapInv _)).trans
        (Algebra.smul_def _ _).symm)))

theorem carries_multiple_iff {c : R} {L : CommonLattice R J Γ} {x : ExteriorAlgebra R N₀}
    {y : ExteriorAlgebra R N₁} :
    Carries (multiple R J Γ c).1 L x y ↔ algebraMapInv y = c * algebraMapInv x :=
  carries_scalarFamily_iff

theorem carries_multiple_one (c : R) (L : CommonLattice R J Γ) :
    Carries (multiple R J Γ c).1 L 1 (algebraMap R _ c) :=
  carries_multiple_iff.2 ((algebraMap_leftInverse N₁ c).trans
    ((congrArg (c * ·) (map_one (algebraMapInv (R := R)))).trans (mul_one c)).symm)


section Push

variable {R' A' : Type u} [CommRing R'] [CommRing A'] [Algebra R' A'] {N₀' N₁' : Type u}
  [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀'] [IsScalarTower R' A' N₀'] [AddCommGroup N₁']
  [Module A' N₁'] [Module R' N₁'] [IsScalarTower R' A' N₁'] [Subsingleton N₀'] [Subsingleton N₁']
  {J' : Ideal A'} {Γ' : Submodule A' (N₀' × N₁')} {σ : R →+* R'} {f₀ : N₀ →ₛₗ[σ] N₀'}
  {f₁ : N₁ →ₛₗ[σ] N₁'}

theorem isExtendedQuotient_of_subsingleton (L : Submodule A N₀) (L' : Submodule A' N₀') :
    IsExtendedQuotient f₀ L L' := by
  let _ : Algebra R R' := σ.toAlgebra
  let _ : Module R (N₀' ⧸ L') := Module.compHom _ σ
  have _ : IsScalarTower R R' (N₀' ⧸ L') := ⟨fun r s v => mul_smul (σ r) s v⟩
  exact ⟨0, fun _ => Subsingleton.elim _ _, Function.injective_of_subsingleton _, fun y =>
    ⟨0, Subsingleton.elim _ _⟩⟩

theorem isImage_of_subsingleton (L : CommonLattice R J Γ) (L' : CommonLattice R' J' Γ') :
    L.IsImage f₀ f₁ L' :=
  ⟨fun p _ => Subsingleton.elim 0 (f₀ p.1, f₁ p.2) ▸ zero_mem _,
    isExtendedQuotient_of_subsingleton _ _, isExtendedQuotient_of_subsingleton _ _⟩

/-- **A multiple is pushed to the multiple by the image of the scalar** alone. -/
theorem isPushedBy_multiple_iff {c : R} {c' : R'} :
    IsPushedBy f₀ f₁ (multiple R J Γ c).1 (multiple R' J' Γ' c').1 ↔ c' = σ c := by
  refine ⟨fun h => ?_, fun h L => ⟨default, isImage_of_subsingleton _ _, fun x y hxy => ?_⟩⟩
  · obtain ⟨L', -, hL'⟩ := h default
    have e := carries_multiple_iff.1 (hL' _ _ (carries_multiple_one c default))
    rw [algebraMapInv_exteriorMap, algebraMapInv_exteriorMap, algebraMap_leftInverse N₁ c, map_one,
      map_one, mul_one] at e
    exact e.symm
  · rw [carries_multiple_iff] at hxy ⊢
    rw [algebraMapInv_exteriorMap, algebraMapInv_exteriorMap, hxy, map_mul, h]

end Push

variable {B : Type u} [CommRing B] [Algebra R B] {P₀ P₁ P₂ : Type u} [AddCommGroup P₀] [Module B P₀]
  [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂] [IsScalarTower R B P₂]
  [Subsingleton P₀] [Subsingleton P₁] [Subsingleton P₂] {JB : Ideal B}

omit [Subsingleton P₂] [AddCommGroup P₂] [Module B P₂] [Module R P₂] [IsScalarTower R B P₂] in
/-- **The canonical isomorphism for a larger disc keeps the scalars.** -/
theorem isExtensionOf_iff_multiple {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀}
    {π₁ : P₁ →ₗ[R] N₁} {e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB} :
    IsExtensionOf π₀ π₁ e ↔ ∀ c, e (multiple R J Γ c) = multiple R JB ΓB c := by
  refine isExtensionOf_iff.trans ⟨fun h c => ?_, fun h => ⟨fun p _ => ?_, fun L =>
    ⟨default, isImage_of_subsingleton _ _, fun p _ _ => ?_, fun ω x y hxy => ?_⟩⟩⟩
  · obtain ⟨d, hd⟩ := (multiple R JB ΓB).surjective (e (multiple R J Γ c))
    obtain ⟨K, -, -, hK⟩ := h.2 default
    have e₁ := carries_multiple_iff.1 (hK (multiple R J Γ c) _ _ (hd ▸ carries_multiple_one d K))
    rw [algebraMapInv_exteriorMap, algebraMapInv_exteriorMap, algebraMap_leftInverse P₁ d, map_one,
      map_one, mul_one] at e₁
    exact hd.symm.trans (congrArg _ e₁)
  · exact Subsingleton.elim 0 (π₀ p.1, π₁ p.2) ▸ zero_mem _
  · exact Subsingleton.elim 0 p ▸ zero_mem _
  · obtain ⟨c, rfl⟩ := (multiple R J Γ).surjective ω
    rw [h, carries_multiple_iff] at hxy
    rw [carries_multiple_iff, algebraMapInv_exteriorMap, algebraMapInv_exteriorMap]
    exact hxy

section Composite

variable {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)} {Γ₀₂ : Submodule B (P₀ × P₂)}

omit [Subsingleton N₀] [Subsingleton N₁] in
/-- What multiples carry in succession is carried by the multiple by the product alone. -/
theorem eq_multiple_iff {L₀₁ : CommonLattice R JB Γ₀₁} {L₁₂ : CommonLattice R JB Γ₁₂}
    {L₀₂ : CommonLattice R JB Γ₀₂} {c d : R} {ω : relativeDetLine R JB Γ₀₂} :
    ω = multiple R JB Γ₀₂ (c * d) ↔ ∀ x y z, Carries (multiple R JB Γ₀₁ c).1 L₀₁ x y →
      Carries (multiple R JB Γ₁₂ d).1 L₁₂ y z → Carries ω.1 L₀₂ x z := by
  constructor
  · rintro rfl x y z hy hz
    rw [carries_multiple_iff] at hy hz ⊢
    rw [hz, hy, mul_left_comm, mul_assoc]
  · intro h
    obtain ⟨e, rfl⟩ := (multiple R JB Γ₀₂).surjective ω
    have e₁ := h 1 (algebraMap R _ c) (algebraMap R _ (d * c)) (carries_multiple_one c L₀₁)
      (carries_multiple_iff.2 (by rw [algebraMap_leftInverse P₂, algebraMap_leftInverse P₁]))
    rw [carries_multiple_iff, algebraMap_leftInverse P₂, map_one, mul_one] at e₁
    rw [← e₁, mul_comm]

omit [Subsingleton N₀] [Subsingleton N₁] in
/-- **The canonical isomorphism for three lattices multiplies the scalars.** -/
theorem isComposite_iff_multiple {γ : relativeDetLine R JB Γ₀₁ ⊗[R] relativeDetLine R JB Γ₁₂ ≃ₗ[R]
      relativeDetLine R JB Γ₀₂} :
    IsComposite γ ↔ ∀ c d, γ (multiple R JB Γ₀₁ c ⊗ₜ multiple R JB Γ₁₂ d) =
      multiple R JB Γ₀₂ (c * d) := by
  constructor
  · intro h c d
    obtain ⟨T, L, L', L'', -, -, -, h⟩ := h
    exact eq_multiple_iff.2 (h (multiple R JB Γ₀₁ c) (multiple R JB Γ₁₂ d))
  · intro h
    refine ⟨⊥, default, default, default, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _, (multiple R JB Γ₀₁).surjective.forall.2 fun c =>
        (multiple R JB Γ₁₂).surjective.forall.2 fun d => ?_⟩
    exact eq_multiple_iff.1 (h c d)

end Composite

end LanglandsStatement.RelativeDet

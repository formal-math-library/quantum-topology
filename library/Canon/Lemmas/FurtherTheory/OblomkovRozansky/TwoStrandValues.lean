/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TwoStrandKoszul
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ClassesDistinct
import Canon.Lemmas.StatementNotions.OblomkovRozansky.MatrixStabilisation

/-!
# The closures of the unit and of the crossings of two strands

On two strands the complexes of the unit and of the two crossings on the triples `(X, Y, v)` are
Koszul complexes: that of the entry of the commutator of `X` and `Y` for the unit, and that of the
difference of the eigenvalues of `X` for the crossings.

## Main definitions

* `FurtherTheory.TwoStrands.eigenvalueComplex`: the complexes of the crossings.
* `FurtherTheory.TwoStrands.commutatorComplex`: the complex of the unit.

## Main results

* `FurtherTheory.TwoStrands.nonempty_closure_iso`: the closure of a Koszul matrix.
* `FurtherTheory.TwoStrands.nonempty_closure_negativeCrossing`,
  `FurtherTheory.TwoStrands.nonempty_closure_positiveCrossing`: the crossings.
* `FurtherTheory.TwoStrands.nonempty_closure_unit`: the unit.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions entry)

open scoped symmDiff

namespace FurtherTheory

namespace TwoStrands

/-- The root of the first copy. -/
def firstRoot : Root 2 2 := ⟨0, 0, 1, by decide⟩

/-- The root of the second copy. -/
def secondRoot : Root 2 2 := ⟨1, 0, 1, by decide⟩

theorem univ_root_pair : (Finset.univ : Finset (Root 2 2)) = {firstRoot, secondRoot} := by decide

theorem eq_first_or_second (k : Root 2 2) : k = firstRoot ∨ k = secondRoot := by
  revert k
  decide

theorem forall_root_sets {p : Finset (Root 2 2) → Prop} (h : p ∅) (h₀ : p {firstRoot})
    (h₁ : p {secondRoot}) (h₀₁ : p {firstRoot, secondRoot}) (A : Finset (Root 2 2)) : p A := by
  rcases OblomkovRozansky.ClassesDistinct.rootSets_two A with rfl | rfl | rfl | rfl
  exacts [h, h₀, h₁, h₀₁]

section Coordinates

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (e : Module.Basis (Finset (Root 2 2)) ℂ V)

/-- The coordinates in a basis of monomials in two generators: first the multiples of the first
generator. -/
def halves : V ≃ₗ[ℂ] (ℂ × ℂ) × ℂ × ℂ :=
  LinearEquiv.ofLinearMap
    (((e.coord {firstRoot}).prod (e.coord {firstRoot, secondRoot})).prod
      ((e.coord ∅).prod (e.coord {secondRoot})))
    (((LinearMap.toSpanSingleton ℂ V (e {firstRoot})).coprod
      (LinearMap.toSpanSingleton ℂ V (e {firstRoot, secondRoot}))).coprod
        ((LinearMap.toSpanSingleton ℂ V (e ∅)).coprod
          (LinearMap.toSpanSingleton ℂ V (e {secondRoot}))))
    (by ext <;> simp [Finsupp.single_apply] <;> decide)
    (e.ext (forall_root_sets (by simp)
      (by simp [show secondRoot ≠ firstRoot by decide,
        show ({firstRoot} : Finset (Root 2 2)) ≠ {firstRoot, secondRoot} by decide])
      (by simp [show firstRoot ≠ secondRoot by decide])
      (by simp [show ({firstRoot, secondRoot} : Finset (Root 2 2)) ≠ {firstRoot} by decide,
        show ({firstRoot, secondRoot} : Finset (Root 2 2)) ≠ {secondRoot} by decide])))

theorem halves_symm (p : (ℂ × ℂ) × ℂ × ℂ) : (halves e).symm p =
    p.1.1 • e {firstRoot} + p.1.2 • e {firstRoot, secondRoot} +
      (p.2.1 • e ∅ + p.2.2 • e {secondRoot}) :=
  rfl

theorem halves_empty : halves e (e ∅) = (0, 1, 0) :=
  (halves e).eq_symm_apply.1 (by simp [halves_symm])

theorem halves_first : halves e (e {firstRoot}) = ((1, 0), 0) :=
  (halves e).eq_symm_apply.1 (by simp [halves_symm])

theorem halves_second : halves e (e {secondRoot}) = (0, 0, 1) :=
  (halves e).eq_symm_apply.1 (by simp [halves_symm])

theorem halves_pair : halves e (e {firstRoot, secondRoot}) = ((0, 1), 0) :=
  (halves e).eq_symm_apply.1 (by simp [halves_symm])

end Coordinates

/-! ### The closure of a Koszul matrix -/

section Closure

variable {X : MixedFactorization (configurationSpace 2 2) (potential 2)} {f : functions 2}
  {χ₀ χ₁ : EquivGroup Unit 2 1 →* ℂˣ}
  (h₀ : (fun h => (χ₀ h : ℂ)) ∈ equivGroupRing unitFunctions 2 1)
  (h₁ : (fun h => (χ₁ h : ℂ)) ∈ equivGroupRing unitFunctions 2 1)
  (hf : ∀ h p, (χ₁ h : ℂ) * f.1 (h • p) = (h.2.2.2 : ℂ) * (χ₀ h : ℂ) * f.1 p)

/-- The closure of a factorization with a basis on which it is a Koszul complex. -/
theorem nonempty_closure_iso_of_basis (e : Module.Basis (Finset (Root 2 2)) ℂ X.carrier)
    {row col : Root 2 2 → (configurationSpace 2 2).Point → ℂ}
    (hsign : ∀ A, X.sign (e A) = (-1 : ℂ) ^ (1 + A.card) • e A)
    (hrep : ∀ h A, closureRep X h (e A) = ((χ₀ h * ∏ k ∈ A,
      if k = firstRoot then (differenceCharacter h)⁻¹ else χ₁ h * (χ₀ h)⁻¹ : ℂˣ) : ℂ) • e A)
    (hdiff : ∀ z A A', e.repr (X.diff ∅ z (e A)) A' =
      koszulCoeff row z A A' + koszulCoeff col z A' A)
    (hcol : ∀ k (q : RestrictedPoint 2), col k (closurePoint q) = 0)
    (hfirst : ∀ q : RestrictedPoint 2,
      row firstRoot (closurePoint q) = q.Y' 0 1 - q.triple.Y 0 1)
    (hsecond : ∀ q : RestrictedPoint 2, row secondRoot (closurePoint q) = f.1 q.triple)
    {k : ℕ} (hk : k ≤ 1) (hχ : ∀ τ : ℂˣ, (χ₀ (strongIncl Unit 2 1 (torusElement τ)) : ℂ) =
      (τ : ℂ) ^ k * χ₁ (strongIncl Unit 2 1 (torusElement τ))) :
    Nonempty ((stableQuasiIsos 2).Q.obj (invariantComplex (restrictToClosureObj X)) ≅
      (stableQuasiIsos 2).Q.obj (koszulComplex f h₀ h₁ hf)) := by
  have hd : ∀ (q : RestrictedPoint 2) A, X.diff ∅ (closurePoint q) (e A) =
      ∑ k, (Forms.shuffle {k} A * if k ∈ A then row k (closurePoint q) else 0) • e (A ∆ {k}) :=
    fun q A => e.repr.injective (Finsupp.ext fun A' => by
      have h := ExteriorMonomial.repr_koszul e row col (closurePoint q) A A'
      simp only [hcol] at h
      exact (hdiff _ A A').trans h.symm)
  have hs : ∀ w, halves e (closureSign X w) =
      ((-(halves e w).1.1, (halves e w).1.2), (halves e w).2.1, -(halves e w).2.2) := fun w => by
    have h : ∀ A, closureSign X (e A) = (-1 : ℂ) ^ A.card • e A := fun A => by
      rw [closureSign, LinearMap.smul_apply, hsign, smul_smul, pow_add, ← mul_assoc]
      simp [lowerCount]
    obtain ⟨p, rfl⟩ := (halves e).symm.surjective w
    rw [LinearEquiv.apply_symm_apply, halves_symm]
    simp only [map_add, map_smul, h, halves_empty, halves_first, halves_second, halves_pair]
    rw [Finset.card_pair (by decide)]
    simp
  have hr : ∀ h w, halves e (closureRep X h w) =
      ((differenceCharacter h : ℂ)⁻¹ •
        ((χ₀ h : ℂ) * (halves e w).1.1, (χ₁ h : ℂ) * (halves e w).1.2),
          (χ₀ h : ℂ) * (halves e w).2.1, (χ₁ h : ℂ) * (halves e w).2.2) := fun h w => by
    obtain ⟨p, rfl⟩ := (halves e).symm.surjective w
    rw [LinearEquiv.apply_symm_apply, halves_symm]
    simp only [map_add, map_smul, hrep, halves_empty, halves_first, halves_second, halves_pair]
    rw [Finset.prod_pair (by decide)]
    have hne : secondRoot ≠ firstRoot := by decide
    have hc := (χ₀ h).ne_zero
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [hne] <;> field_simp
  have hD : ∀ (q : RestrictedPoint 2) w, halves e (X.diff ∅ (closurePoint q) w) =
      (-koszulMap f q.triple (halves e w).1, (q.Y' 0 1 - q.triple.Y 0 1) • (halves e w).1 +
        koszulMap f q.triple (halves e w).2) := fun q w => by
    obtain ⟨p, rfl⟩ := (halves e).symm.surjective w
    rw [LinearEquiv.apply_symm_apply, halves_symm]
    have h₀ : ({firstRoot} : Finset (Root 2 2)) ∆ {firstRoot} = ∅ := by decide
    have h₁ : ({secondRoot} : Finset (Root 2 2)) ∆ {secondRoot} = ∅ := by decide
    have h₂ : ({firstRoot, secondRoot} : Finset (Root 2 2)) ∆ {firstRoot} = {secondRoot} := by
      decide
    have h₃ : ({firstRoot, secondRoot} : Finset (Root 2 2)) ∆ {secondRoot} = {firstRoot} := by
      decide
    have hne : firstRoot ≠ secondRoot := by decide
    have hk : ∀ {S T : Finset (Root 2 2)} {k : ℕ},
        ((S ×ˢ T).filter fun p => p.2 < p.1).card = k → Forms.shuffle S T = (-1) ^ k :=
      congrArg ((-1 : ℂ) ^ ·)
    have s₀ : Forms.shuffle {firstRoot} {firstRoot} = (-1) ^ 0 := hk (by decide)
    have s₁ : Forms.shuffle {secondRoot} {secondRoot} = (-1) ^ 0 := hk (by decide)
    have s₂ : Forms.shuffle {firstRoot} {firstRoot, secondRoot} = (-1) ^ 0 := hk (by decide)
    have s₃ : Forms.shuffle {secondRoot} {firstRoot, secondRoot} = (-1) ^ 1 := hk (by decide)
    simp only [map_add, map_smul, hd, univ_root_pair, Finset.sum_pair hne, h₀, h₁, h₂, h₃,
      s₀, s₁, s₂, s₃]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [hne, hne.symm, koszulMap, hfirst, hsecond, halves_empty, halves_first, halves_second]
    all_goals ring
  refine (nonempty_closure_iso_of_split (K := koszulObj f h₀ h₁ hf) (halves e)
    (fun w => (hs w).trans (Prod.ext (Prod.ext rfl (neg_neg _).symm) rfl)) hr (fun q w => ?_)
    (fun T hT => restrictField_eq_zero (halves e) hs hr hk hχ hT)
    (fun T hT => koszulObj_diff_ne f h₀ h₁ hf hT) (isStrict_koszulObj f h₀ h₁ hf)).map (· ≪≫
      (stableQuasiIsos 2).Q.mapIso (sectionsKoszulIso f h₀ h₁ hf))
  exact (hD q w).trans (congrArg₂ (fun u v : ℂ × ℂ =>
    (-u, (q.Y' 0 1 - q.triple.Y 0 1) • (halves e w).1 + v))
      (koszulObj_diff f h₀ h₁ hf _ _).symm (koszulObj_diff f h₀ h₁ hf _ _).symm)

/-- The characters of the monomials, in terms of those of the Koszul complex. -/
theorem mul_prod_weights {w : Root 2 2 → StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ}
    {s : StrongGroup (GL (Fin 2) ℂ) 2 2} {x₀ x₁ d : ℂˣ} (h₀ : w firstRoot s = d)
    (h₁ : x₀ * w secondRoot s = x₁) (A : Finset (Root 2 2)) :
    x₁ * ((∏ k ∈ {secondRoot}, (w k s)⁻¹) *
      ∏ k ∈ A, (if k ∈ ({secondRoot} : Finset (Root 2 2)) then w k else (w k)⁻¹) s) =
        x₀ * ∏ k ∈ A, if k = firstRoot then d⁻¹ else x₁ * x₀⁻¹ := by
  rw [Finset.prod_singleton, ← mul_assoc, ← h₁, mul_inv_cancel_right]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain rfl | rfl := eq_first_or_second k
  · rw [if_neg (show firstRoot ∉ ({secondRoot} : Finset (Root 2 2)) by decide), if_pos rfl,
      Pi.inv_apply, h₀]
  · rw [if_pos (Finset.mem_singleton_self _), if_neg (show secondRoot ≠ firstRoot by decide),
      mul_comm x₀, mul_inv_cancel_right]

/-- **The closure of a Koszul matrix on two strands**, twisted by a character `ψ`.  If at the points
`(X, 1, Y', 1, Y)` the matrix has the rows `[0 | Y' - Y]` and `[f | 0]`, then the closure is the
Koszul complex of `f`. -/
theorem nonempty_closure_iso {a b : Root 2 2 → (configurationSpace 2 2).Point → ℂ}
    {χ : Root 2 2 → StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ}
    (P : KoszulPresentation a b (weightAction χ) X) {ψ : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}
    (hψ : (fun h => (ψ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2)
    (hχ₁ : ∀ h, closureCharacter 2 h * ψ (closureHom 2 h) = χ₁ h)
    (hχ₀ : ∀ h, χ₀ h * χ secondRoot (strongProj _ 2 2 (closureHom 2 h)) = χ₁ h)
    (hχ : ∀ h, χ firstRoot (strongProj _ 2 2 (closureHom 2 h)) = differenceCharacter h)
    (ha : ∀ q : RestrictedPoint 2,
      a firstRoot (closurePoint q) = 0 ∧ a secondRoot (closurePoint q) = f.1 q.triple)
    (hb : ∀ q : RestrictedPoint 2, b firstRoot (closurePoint q) = q.Y' 0 1 - q.triple.Y 0 1 ∧
      b secondRoot (closurePoint q) = 0)
    {k : ℕ} (hk : k ≤ 1) (hτ : ∀ τ : ℂˣ, (χ₀ (strongIncl Unit 2 1 (torusElement τ)) : ℂ) =
      (τ : ℂ) ^ k * χ₁ (strongIncl Unit 2 1 (torusElement τ))) :
    Nonempty ((stableQuasiIsos 2).Q.obj
        (invariantComplex (restrictToClosureObj ((characterTwist ψ hψ).obj X))) ≅
      (stableQuasiIsos 2).Q.obj (koszulComplex f h₀ h₁ hf)) := by
  obtain ⟨e, -, he, hs, hd, -⟩ := P.exists_basis {secondRoot}
  refine nonempty_closure_iso_of_basis (X := (characterTwist ψ hψ).obj X) h₀ h₁ hf e hs
    (fun h A => ?_) hd (fun k q => ?_) (fun q => (hb q).1) (fun q => (ha q).2) hk hτ
  · have key : (closureCharacter 2 h : ℂ) • (ψ (closureHom 2 h) : ℂ) •
        X.rep (closureHom 2 h) (e A) = ((χ₀ h * ∏ k ∈ A, if k = firstRoot then
          (differenceCharacter h)⁻¹ else χ₁ h * (χ₀ h)⁻¹ : ℂˣ) : ℂ) • e A := by
      rw [he, smul_smul, smul_smul, ← Units.val_mul, hχ₁, ← Units.val_mul]
      exact congrArg (fun x : ℂˣ => (x : ℂ) • e A) (mul_prod_weights (hχ h) (hχ₀ h) A)
    exact key
  · obtain rfl | rfl := eq_first_or_second k
    exacts [(ha q).1, (hb q).2]

end Closure

/-! ### The matrices at the points of the closure -/

theorem transition_closurePoint (q : RestrictedPoint 2) : transition (closurePoint q) = 1 := by
  simp [transition, closurePoint]

theorem framedX_closurePoint (q : RestrictedPoint 2) : framedX (closurePoint q) = q.triple.X := by
  simp [framedX, closurePoint]

theorem framedColumn_closurePoint (q : RestrictedPoint 2) :
    framedColumn 0 1 (closurePoint q) = q.Y' 0 1 - q.triple.Y 0 1 := by
  simp [framedColumn, inverseTransition, transition, closurePoint]

theorem framedX_first_closurePoint (q : RestrictedPoint 2) : framedX (closurePoint q) 1 0 = 0 := by
  rw [framedX_closurePoint]
  exact q.triple.upper (by decide)

/-- The character `λ ^ a * μ ^ b * (b₂₂ / b₁₁) ^ c`. -/
def weightCharacter (a b c : ℤ) : EquivGroup Unit 2 1 →* ℂˣ :=
  (scaleCharacter Unit 2 1 ^ a * muCharacter Unit 2 1 ^ b *
    (torusEntry Unit 0 1 * (torusEntry Unit 0 0)⁻¹) ^ c).comp (strongProj Unit 2 1)

theorem weightCharacter_mem (a b c : ℤ) :
    (fun h => (weightCharacter a b c h : ℂ)) ∈ equivGroupRing unitFunctions 2 1 :=
  (mul_mem (mul_mem (zpow_mem scaleCharacter_mem a) (zpow_mem muCharacter_mem b))
    (zpow_mem (mul_mem (torusEntry_mem 0 1) (inv_mem (torusEntry_mem 0 0))) c)).2.1

theorem weightCharacter_apply (a b c : ℤ) (h : EquivGroup Unit 2 1) :
    weightCharacter a b c h = h.2.2.1 ^ a * h.2.2.2 ^ b *
      (OblomkovRozansky.borelEntry 1 (h.2.1 0) * (OblomkovRozansky.borelEntry 0 (h.2.1 0))⁻¹) ^ c :=
  rfl

theorem weightCharacter_torusElement (a b c : ℤ) (τ : ℂˣ) :
    weightCharacter a b c (strongIncl Unit 2 1 (torusElement τ)) = τ ^ (-c) := by
  have h : ∀ i, OblomkovRozansky.borelEntry i (borelDiag ![τ, 1]) = ![τ, 1] i := fun i =>
    Units.ext (Matrix.diagonal_apply_eq _ i)
  have e : weightCharacter a b c (strongIncl Unit 2 1 (torusElement τ)) = 1 ^ a * 1 ^ b *
    (OblomkovRozansky.borelEntry 1 (borelDiag ![τ, 1]) *
      (OblomkovRozansky.borelEntry 0 (borelDiag ![τ, 1]))⁻¹) ^ c := rfl
  rw [e, h, h]
  simp

theorem closureCharacter_two : closureCharacter 2 = weightCharacter (-2) (-1) 1 := by
  ext h
  have e : closureCharacter 2 h =
    (∏ a : Root 2 1, OblomkovRozansky.borelEntry a.col (h.2.1 0) *
      (OblomkovRozansky.borelEntry a.row (h.2.1 0))⁻¹) *
        (h.2.2.1⁻¹ ^ (2 * lowerCount 2) * h.2.2.2⁻¹ ^ lowerCount 2) := rfl
  rw [e, KnorrerPair.univ_root_two, Finset.prod_singleton, weightCharacter_apply, mul_comm]
  simp [lowerCount]

theorem X_smul_diag (h : EquivGroup Unit 2 1) (p : FreeTriple 2) (i : Fin 2) :
    (h • p).X i i = ((h.2.2.1 : ℂ) ^ 2)⁻¹ * p.X i i := by
  have e : (h • p).X i i = ((h.2.2.1 : ℂ) ^ 2)⁻¹ *
      ((h.2.1 0 : GL (Fin 2) ℂ).val * p.X * ((h.2.1 0 : GL (Fin 2) ℂ)⁻¹).val) i i := rfl
  have hX : p.X 1 0 = 0 := p.upper (by decide)
  have h₁ := borel_diag_mul_inv (h.2.1 0) i
  have h₀ : (h.2.1 0 : GL (Fin 2) ℂ).val 1 0 = 0 :=
    FreeTriple.blockTriangular_matrixPart h (by decide : id (0 : Fin 2) < id 1)
  have h₀' : ((h.2.1 0 : GL (Fin 2) ℂ)⁻¹).val 1 0 = 0 :=
    FreeTriple.blockTriangular_matrixPart h⁻¹ (by decide : id (0 : Fin 2) < id 1)
  rw [e]
  congr 1
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hX, h₀, h₀', -Matrix.coe_units_inv] at h₁ ⊢
  · linear_combination p.X 0 0 * h₁
  · linear_combination p.X 1 1 * h₁

/-! ### The crossings -/

/-- The difference of the eigenvalues of `X`. -/
def eigenvalueDifference : functions 2 :=
  entry 0 0 0 - entry 0 1 1

/-- The Koszul complex of the difference of the eigenvalues of `X`, with the degrees of the closures
of the crossings, twisted by the character `(b₂₂ / b₁₁) ^ k`. -/
def eigenvalueComplex (k : ℤ) : PeriodicComplex 2 :=
  koszulComplex eigenvalueDifference (weightCharacter_mem (-3) (-1) k)
    (weightCharacter_mem (-1) 0 k) fun h p => by
      show _ * ((h • p).X 0 0 - (h • p).X 1 1) = _ * (p.X 0 0 - p.X 1 1)
      have hl := h.2.2.1.ne_zero
      have hm := h.2.2.2.ne_zero
      rw [X_smul_diag, X_smul_diag, weightCharacter_apply, weightCharacter_apply]
      push_cast
      field_simp

/-- The closure of a factorization of the matrix of the crossings, twisted by a character. -/
theorem nonempty_closure_crossing
    {X : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (hX : HasCrossingMatrix 0 X) {ψ : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}
    (hψ : (fun h => (ψ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2) {k : ℤ}
    (hk : ∀ h, closureCharacter 2 h * ψ (closureHom 2 h) = weightCharacter (-1) 0 k h) :
    Nonempty ((stableQuasiIsos 2).Q.obj
        (invariantComplex (restrictToClosureObj ((characterTwist ψ hψ).obj X))) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueComplex k)) := by
  obtain ⟨β, P, -⟩ := hX
  refine nonempty_closure_iso _ _ _ P hψ hk (fun h => ?_) (fun h => rfl) (fun q => ⟨?_, ?_⟩)
    (fun q => ⟨framedColumn_closurePoint q, ?_⟩) zero_le_one fun τ => ?_
  · have e : crossingWeight 0 secondRoot (strongProj _ 2 2 (closureHom 2 h)) = h.2.2.1 ^ 2 *
      h.2.2.2 * OblomkovRozansky.borelEntry 0 (h.2.1 0) *
        (OblomkovRozansky.borelEntry 0 (h.2.1 0))⁻¹ := rfl
    rw [e, mul_inv_cancel_right, weightCharacter_apply, weightCharacter_apply]
    have hl := h.2.2.1.ne_zero
    have hm := h.2.2.2.ne_zero
    refine Units.ext ?_
    push_cast
    field_simp
  · exact framedX_first_closurePoint q
  · show transition (closurePoint q) 0 0 *
        (framedX (closurePoint q) 0 0 - framedX (closurePoint q) 1 1) +
      transition (closurePoint q) 1 0 * framedX (closurePoint q) 0 1 =
        q.triple.X 0 0 - q.triple.X 1 1
    simp [transition_closurePoint, framedX_closurePoint]
  · have h : transition (closurePoint q) 1 0 = 0 := by simp [transition_closurePoint]
    exact (congrArg (· * _ * _) h).trans (by simp)
  · rw [weightCharacter_torusElement, weightCharacter_torusElement, pow_zero, one_mul]

/-- **The closure of the negative crossing of two strands.** -/
theorem nonempty_closure_negativeCrossing : Nonempty ((stableQuasiIsos 2).Q.obj
    (invariantComplex (restrictToClosureObj (negativeCrossingFactorization (n := 2) 0))) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueComplex 1)) := by
  obtain ⟨X, hX, e⟩ := exists_shift_eq_negativeCrossingFactorization (n := 2) 0
  rw [← e]
  refine nonempty_closure_crossing hX _ fun h => ?_
  have hl := h.2.2.1.ne_zero
  have hm := h.2.2.2.ne_zero
  have e : (scaleCharacter _ 2 2 * muCharacter _ 2 2).comp (strongProj _ 2 2) (closureHom 2 h) =
    h.2.2.1 * h.2.2.2 := rfl
  rw [e, closureCharacter_two, weightCharacter_apply, weightCharacter_apply]
  refine Units.ext ?_
  push_cast
  field_simp

/-- **The closure of the positive crossing of two strands.** -/
theorem nonempty_closure_positiveCrossing : Nonempty ((stableQuasiIsos 2).Q.obj
    (invariantComplex (restrictToClosureObj (positiveCrossingFactorization (n := 2) 0))) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueComplex 0)) := by
  let ψ := copyEntry (GL (Fin 2) ℂ) (ℓ := 2) 0 (leftStrand (n := 2) 0) *
    (copyEntry (GL (Fin 2) ℂ) 1 (rightStrand (n := 2) 0))⁻¹
  let φ := (scaleCharacter (GL (Fin 2) ℂ) 2 2 * muCharacter _ 2 2).comp (strongProj _ 2 2)
  let R := equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2
  have hψ : (fun h => (ψ h : ℂ)) ∈ R := (positiveCharacter (n := 2) 0).regular
  have hφ : (fun h => (φ h : ℂ)) ∈ R := (mul_mem scaleCharacter_mem muCharacter_mem).2.1
  obtain ⟨X, hX, e⟩ := exists_shift_eq_negativeCrossingFactorization (n := 2) 0
  have e' : positiveCrossingFactorization (n := 2) 0 =
      (characterTwist (ψ * φ) (mul_mem hψ hφ)).obj X := by
    rw [← twist_negativeCrossingFactorization, ← e]
    exact characterTwist_characterTwist _ hψ hφ
  rw [e']
  refine nonempty_closure_crossing hX _ fun h => ?_
  have hl := h.2.2.1.ne_zero
  have hm := h.2.2.2.ne_zero
  have h₀ := (OblomkovRozansky.borelEntry 0 (h.2.1 0)).ne_zero
  have h₁ := (OblomkovRozansky.borelEntry 1 (h.2.1 0)).ne_zero
  have e' : (ψ * φ) (closureHom 2 h) = OblomkovRozansky.borelEntry 0 (h.2.1 0) *
    (OblomkovRozansky.borelEntry 1 (h.2.1 0))⁻¹ * (h.2.2.1 * h.2.2.2) := rfl
  rw [e', closureCharacter_two, weightCharacter_apply, weightCharacter_apply]
  refine Units.ext ?_
  push_cast
  field_simp

/-! ### The unit -/

/-- The entry of the commutator of `X` and `Y` above the diagonal. -/
def commutatorEntry : functions 2 :=
  entry 1 0 1 * eigenvalueDifference

theorem commutatorEntry_apply (p : FreeTriple 2) :
    commutatorEntry.1 p = (p.X * p.Y - p.Y * p.X) 0 1 := by
  have h₀ : p.Y 0 0 = 0 := p.strictlyUpper le_rfl
  have h₁ : p.Y 1 1 = 0 := p.strictlyUpper le_rfl
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h₀,
    h₁]
  show p.Y 0 1 * (p.X 0 0 - p.X 1 1) = _
  ring

/-- The Koszul complex of the commutator of `X` and `Y`, with the degrees of the closure of the
unit. -/
def commutatorComplex : PeriodicComplex 2 :=
  koszulComplex commutatorEntry (weightCharacter_mem (-2) 0 0) (weightCharacter_mem (-2) (-1) 1)
    fun h p => by
      have hY : (h • p).Y 0 1 = ((differenceCharacter h * h.2.2.2 : ℂˣ) : ℂ) * p.Y 0 1 :=
        (congrArg (fun A : strictUpper 2 => A.1 0 1) (lastStrict_smul h p)).trans
          (diagonalHom_smul_apply h (lastStrict p))
      show _ * ((h • p).Y 0 1 * ((h • p).X 0 0 - (h • p).X 1 1)) =
        _ * (p.Y 0 1 * (p.X 0 0 - p.X 1 1))
      have h₀ := (OblomkovRozansky.borelEntry 0 (h.2.1 0)).ne_zero
      have h₁ := (OblomkovRozansky.borelEntry 1 (h.2.1 0)).ne_zero
      have hl := h.2.2.1.ne_zero
      have hm := h.2.2.2.ne_zero
      rw [hY, X_smul_diag, X_smul_diag, weightCharacter_apply, weightCharacter_apply]
      simp only [differenceCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
      push_cast
      field_simp

/-- The lower unipotent matrix with the entry `t`. -/
def lowerUnipotent (t : ℂ) : GL (Fin 2) ℂ where
  val := !![1, 0; t, 1]
  inv := !![1, 0; -t, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The points `(X, 1, Y', u, Y)` for a lower unipotent matrix `u`. -/
def unfoldPoint (q : RestrictedPoint 2) (t : ℂ) : (configurationSpace 2 2).Point :=
  (⟨q.triple.X, ![1, lowerUnipotent t], ![q.Y', q.triple.Y], fun k i j h => by
    fin_cases k
    exacts [q.Y'_strict i j h, q.triple.strictlyUpper h]⟩ : ConfigPoint 2 2)

theorem unfoldPoint_zero (q : RestrictedPoint 2) : unfoldPoint q 0 = closurePoint q := by
  refine ConfigPoint.ext rfl (funext fun k => ?_) rfl
  fin_cases k
  · rfl
  · refine Units.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

theorem exists_polynomial_unfoldPoint (q : RestrictedPoint 2) {a : ConfigPoint 2 2 → ℂ}
    (ha : a ∈ configRing 2 2) : ∃ p : Polynomial ℂ, ∀ t, a (unfoldPoint q t) = p.eval t := by
  have hconst : ∀ c : ℂ, ∃ p : Polynomial ℂ, ∀ t : ℂ, c = p.eval t :=
    fun c => ⟨Polynomial.C c, fun t => Polynomial.eval_C.symm⟩
  refine exists_polynomial_of_adjoin (fun x hx => ?_) ha
  rcases hx with ((⟨⟨i, j⟩, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
  · exact hconst _
  · fin_cases k
    · exact hconst _
    · fin_cases i <;> fin_cases j
      exacts [hconst _, hconst _, ⟨Polynomial.X, fun t => Polynomial.eval_X.symm⟩, hconst _]
  · refine ⟨1, fun t => ?_⟩
    fin_cases k <;> simp [unfoldPoint, lowerUnipotent]
  · exact hconst _

theorem potential_unfoldPoint (q : RestrictedPoint 2) (t : ℂ) : potential 2 (unfoldPoint q t) =
    t * (q.triple.Y 0 1 * (q.triple.X 0 0 - q.triple.X 1 1) +
      t * (q.triple.Y 0 1 * q.triple.X 0 1)) := by
  have hX : q.triple.X 1 0 = 0 := q.triple.upper (by decide)
  have h₀ : q.triple.Y 0 0 = 0 := q.triple.strictlyUpper le_rfl
  have h₁ : q.triple.Y 1 1 = 0 := q.triple.strictlyUpper le_rfl
  have h₂ : q.triple.Y 1 0 = 0 := q.triple.strictlyUpper (by decide)
  have h₀' : q.Y' 0 0 = 0 := q.Y'_strict 0 0 le_rfl
  have h₁' : q.Y' 1 1 = 0 := q.Y'_strict 1 1 le_rfl
  have h₂' : q.Y' 1 0 = 0 := q.Y'_strict 1 0 (by decide)
  have e : potential 2 (unfoldPoint q t) = (q.triple.X * (1 * q.Y' * 1 -
    !![1, 0; t, 1] * q.triple.Y * !![1, 0; -t, 1])).trace := rfl
  rw [e, Matrix.eta_fin_two q.triple.X, Matrix.eta_fin_two q.triple.Y, Matrix.eta_fin_two q.Y', hX,
    h₀, h₁, h₂, h₀', h₁', h₂']
  simp [Matrix.trace_fin_two]
  ring

/-- The column of the unit without a printed value, at the points of the closure. -/
theorem column_closurePoint {β : (configurationSpace 2 2).Point → ℂ}
    (hβ : β ∈ (configurationSpace 2 2).ring)
    (h : ∀ z, framedX z 1 0 * framedColumn 0 1 z + β z * transition z 1 0 = potential 2 z)
    (q : RestrictedPoint 2) :
    β (closurePoint q) = q.triple.Y 0 1 * (q.triple.X 0 0 - q.triple.X 1 1) := by
  obtain ⟨p, hp⟩ := exists_polynomial_unfoldPoint q hβ
  let c := q.triple.Y 0 1 * (q.triple.X 0 0 - q.triple.X 1 1)
  let d := q.triple.Y 0 1 * q.triple.X 0 1
  have key : Polynomial.X * p = Polynomial.X * (Polynomial.C c + Polynomial.X * Polynomial.C d) :=
    Polynomial.funext fun t => by
      have h₁ : framedX (unfoldPoint q t) 1 0 = 0 := by
        have e : framedX (unfoldPoint q t) = (1 : GL (Fin 2) ℂ)⁻¹.val * q.triple.X *
          (1 : GL (Fin 2) ℂ).val := rfl
        rw [e, inv_one, Units.val_one, one_mul, mul_one]
        exact q.triple.upper (by decide)
      have h₂ : transition (unfoldPoint q t) 1 0 = t := by
        have e : transition (unfoldPoint q t) = ((1 : GL (Fin 2) ℂ)⁻¹ * lowerUnipotent t).val := rfl
        rw [e, inv_one, one_mul]
        rfl
      have e := h (unfoldPoint q t)
      rw [h₁, h₂, zero_mul, zero_add, hp, potential_unfoldPoint] at e
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
      exact (mul_comm _ _).trans e
  have hz := congrArg (Polynomial.eval 0) (mul_left_cancel₀ Polynomial.X_ne_zero key)
  rw [← hp, unfoldPoint_zero] at hz
  simpa using hz

/-- The trivial character changes nothing. -/
theorem characterTwist_one {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (X : MixedFactorization S F)
    (h : (fun h => ((1 : EquivGroup G n ℓ →* ℂˣ) h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    (characterTwist 1 h).obj X = X := by
  have e : ∀ g, ((1 : EquivGroup G n ℓ →* ℂˣ) g : ℂ) • X.rep g = X.rep g := fun g => by simp
  simp only [characterTwist, e]
  rfl

/-- **The closure of the unit of two strands.** -/
theorem nonempty_closure_unit : Nonempty ((stableQuasiIsos 2).Q.obj
    (invariantComplex (restrictToClosureObj (unitMatrixFactorization 2))) ≅
      (stableQuasiIsos 2).Q.obj commutatorComplex) := by
  obtain ⟨β, P, -⟩ := hasUnitMatrix_unitMatrixFactorization 2
  have hβ : ∀ z, framedX z 1 0 * framedColumn 0 1 z + β secondRoot z * transition z 1 0 =
      potential 2 z := fun z => by
    have h := P.sum_mul z
    rw [univ_root_pair, Finset.sum_pair (by decide)] at h
    exact h
  let R := equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2
  have h1 : (fun h => ((1 : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ) h : ℂ)) ∈ R := one_mem R
  rw [← characterTwist_one (unitMatrixFactorization 2) h1]
  refine nonempty_closure_iso _ _ _ P h1 (fun h => ?_) (fun h => ?_) (fun h => rfl)
    (fun q => ⟨framedX_first_closurePoint q,
      column_closurePoint (P.left_mem secondRoot) hβ q⟩)
    (fun q => ⟨framedColumn_closurePoint q, ?_⟩) le_rfl fun τ => ?_
  · rw [MonoidHom.one_apply, mul_one, closureCharacter_two]
  · have e : unitWeight secondRoot (strongProj _ 2 2 (closureHom 2 h)) =
      h.2.2.2⁻¹ * OblomkovRozansky.borelEntry 1 (h.2.1 0) *
        (OblomkovRozansky.borelEntry 0 (h.2.1 0))⁻¹ := rfl
    have hl := h.2.2.1.ne_zero
    have hm := h.2.2.2.ne_zero
    have hb := (OblomkovRozansky.borelEntry 0 (h.2.1 0)).ne_zero
    rw [e, weightCharacter_apply, weightCharacter_apply]
    refine Units.ext ?_
    push_cast
    field_simp
  · exact (congrFun₂ (transition_closurePoint q) 1 0).trans (by simp)
  · rw [weightCharacter_torusElement, weightCharacter_torusElement]
    simp

end TwoStrands

end FurtherTheory

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ClosureSplit

/-!
# Koszul complexes of one function, and corrections on two strands

The Koszul complex of one semi-invariant function on the triples `(X, Y, v)` is the complex of a
factorization without corrections.

On two strands a torus acts on the space of the closure without negative weights.  So the
corrections of a factorization with few weights vanish, as far as the closure needs it.

## Main definitions

* `FurtherTheory.TwoStrands.koszulComplex`: the Koszul complex of a function.

## Main results

* `FurtherTheory.TwoStrands.sectionsKoszulIso`: it is given by a factorization.
* `FurtherTheory.TwoStrands.restrictField_eq_zero`: the corrections that vanish.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions)

namespace FurtherTheory.TwoStrands

variable {n : ℕ} (f : functions n) (χ₀ χ₁ : EquivGroup Unit n 1 →* ℂˣ)

/-- The action on two copies of a representation, twisted by two characters. -/
def pairTwist {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup Unit n 1) W) :
    Representation ℂ (EquivGroup Unit n 1) (W × W) where
  toFun h := LinearMap.prodMap ((χ₀ h : ℂ) • ρ h) ((χ₁ h : ℂ) • ρ h)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [smul_smul, mul_comm]

variable {χ₀ χ₁} (h₀ : (fun h => (χ₀ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
  (h₁ : (fun h => (χ₁ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)

include h₀ h₁ in
theorem isRationalRep_pairTwist {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ) :
    IsRationalRep unitFunctions (pairTwist χ₀ χ₁ ρ) := fun w => by
  have h := add_mem
    (linearMap_comp_mem_regularMaps (LinearMap.inl ℂ W W) (smul_mem_regularMaps h₀ (hρ w.1)))
    (linearMap_comp_mem_regularMaps (LinearMap.inr ℂ W W) (smul_mem_regularMaps h₁ (hρ w.2)))
  convert h using 1
  exact funext fun h => by simp [pairTwist]

variable (hf : ∀ h p, (χ₁ h : ℂ) * f.1 (h • p) = (h.2.2.2 : ℂ) * (χ₀ h : ℂ) * f.1 p)

/-- The Koszul complex of a function `f`: the pairs of an even and an odd regular function, with the
multiplication by `f` from odd to even.  The group acts on the two coefficients by characters that
make this a differential of degree `t`. -/
def koszulComplex : PeriodicComplex n where
  carrier := functions n × functions n
  rep := pairTwist χ₀ χ₁ (functionRep n)
  rational := isRationalRep_pairTwist h₀ h₁ isRationalRep_functionRep
  rep_smul h g m := Prod.ext
    ((congrArg ((χ₀ h : ℂ) • ·) (functionRep_mul h g m.1)).trans (mul_smul_comm _ _ _).symm)
    ((congrArg ((χ₁ h : ℂ) • ·) (functionRep_mul h g m.2)).trans (mul_smul_comm _ _ _).symm)
  sign := LinearMap.prodMap LinearMap.id (-LinearMap.id)
  sign_sign m := by simp
  sign_rep h m := by simp [pairTwist]
  differential := LinearMap.inl _ _ _ ∘ₗ LinearMap.mulLeft (functions n) f ∘ₗ LinearMap.snd _ _ _
  differential_differential m := by simp
  sign_differential m := Prod.ext
    ((congrArg Neg.neg (mul_neg f m.2)).trans (neg_neg (f * m.2))).symm (by simp)
  differential_rep h m := Prod.ext (Subtype.ext (funext fun p => by
    have e := hf h (h⁻¹ • p)
    rw [smul_inv_smul] at e
    show f.1 p * ((χ₁ h : ℂ) * m.2.1 (h⁻¹ • p)) =
      (h.2.2.2 : ℂ) * ((χ₀ h : ℂ) * (f.1 (h⁻¹ • p) * m.2.1 (h⁻¹ • p)))
    linear_combination m.2.1 (h⁻¹ • p) * e)) (by simp [pairTwist])

/-- The multiplication by `f`, from odd to even vectors. -/
def koszulMap (p : FreeTriple n) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.inl ℂ ℂ ℂ ∘ₗ (f.1 p • LinearMap.snd ℂ ℂ ℂ)

include hf in
theorem koszulMap_smul (h : EquivGroup Unit n 1) (p : FreeTriple n) (w : ℂ × ℂ) :
    koszulMap f (h • p) (pairTwist χ₀ χ₁ (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) h w) =
      (h.2.2.2 : ℂ) • pairTwist χ₀ χ₁ (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) h
        (koszulMap f p w) :=
  Prod.ext (by
    show f.1 (h • p) * ((χ₁ h : ℂ) * w.2) = (h.2.2.2 : ℂ) * ((χ₀ h : ℂ) * (f.1 p * w.2))
    linear_combination w.2 * hf h p) (by simp [koszulMap, pairTwist])

/-- The factorization of zero whose regular maps are the Koszul complex. -/
def koszulObj : MixedFactorization (freeTripleSpace n) fun _ => 0 :=
  EquivariantFactorization.ofStrict (freeTripleSpace n) _ (pairTwist χ₀ χ₁ 1)
    (isRationalRep_pairTwist h₀ h₁ isRationalRep_trivial)
    (LinearMap.prodMap LinearMap.id (-LinearMap.id) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (fun w => by simp)
    (fun h w => by simp [pairTwist]) (koszulMap f)
    (fun w => by
      have h := smul_vec_mem_regularMaps (R := (freeTripleSpace n).ring) f.2 ((w.2, 0) : ℂ × ℂ)
      convert h using 1
      exact funext fun p => by simp [koszulMap])
    (fun p w => by simp [koszulMap])
    (fun s => koszulMap_smul f hf (strongIncl Unit n 1 s))
    (fun a t p w => by
      have h := koszulMap_smul f hf (rootSubgroup a t) p w
      have hμ : (rootSubgroup a t : EquivGroup Unit n 1).2.2.2 = 1 := rfl
      rwa [hμ, Units.val_one, one_smul] at h)
    (fun p w => by simp [koszulMap])

theorem koszulObj_diff_ne {T : Finset (Root n 1)} (hT : T ≠ ∅) :
    (koszulObj f h₀ h₁ hf).diff T = 0 :=
  Forms.single_apply_ne hT _

theorem koszulObj_diff (p : FreeTriple n) (w : ℂ × ℂ) :
    (koszulObj f h₀ h₁ hf).diff ∅ p w = koszulMap f p w :=
  LinearMap.congr_fun (congrFun (Forms.single_apply_self ∅ (koszulMap f)) p) w

theorem isStrict_koszulObj : IsStrict (koszulObj f h₀ h₁ hf).rep (koszulObj f h₀ h₁ hf).rep 1
    (koszulObj f h₀ h₁ hf).diff := fun h p w => by
  rw [zpow_one]
  exact (koszulObj_diff f h₀ h₁ hf _ _).trans ((koszulMap_smul f hf h p w).trans
    (congrArg (fun v => (h.2.2.2 : ℂ) • (koszulObj f h₀ h₁ hf).rep h v)
      (koszulObj_diff f h₀ h₁ hf p w).symm))

theorem prod_mem_regularMaps {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {a b : Z → ℂ} (ha : a ∈ R)
    (hb : b ∈ R) : (fun z => (a z, b z)) ∈ regularMaps R (ℂ × ℂ) := by
  convert add_mem
    (linearMap_comp_mem_regularMaps (LinearMap.inl ℂ ℂ ℂ) (regularMaps_complex.2 ha))
    (linearMap_comp_mem_regularMaps (LinearMap.inr ℂ ℂ ℂ) (regularMaps_complex.2 hb)) using 1
  exact funext fun z => by simp

/-- The regular maps to `ℂ²` are pairs of regular functions. -/
def sectionsKoszulIso : sectionsComplex (koszulObj f h₀ h₁ hf) (isStrict_koszulObj f h₀ h₁ hf) ≅
    koszulComplex f h₀ h₁ hf :=
  isoOfEquiv (Q := sectionsComplex (koszulObj f h₀ h₁ hf) (isStrict_koszulObj f h₀ h₁ hf))
    (Q' := koszulComplex f h₀ h₁ hf)
    { toFun := fun m => (⟨fun p => (m.1 p : ℂ × ℂ).1, regularMaps_complex.1
          (linearMap_comp_mem_regularMaps (LinearMap.fst ℂ ℂ ℂ) m.2)⟩,
        ⟨fun p => (m.1 p : ℂ × ℂ).2, regularMaps_complex.1
          (linearMap_comp_mem_regularMaps (LinearMap.snd ℂ ℂ ℂ) m.2)⟩)
      invFun := fun g => ⟨fun p => (g.1.1 p, g.2.1 p), prod_mem_regularMaps g.1.2 g.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun h m => rfl) (fun m => rfl) fun m => by
      have e : ∀ p, (koszulObj f h₀ h₁ hf).diff ∅ p (m.1 p) = (f.1 p * (m.1 p : ℂ × ℂ).2, 0) :=
        fun p => koszulObj_diff f h₀ h₁ hf p (m.1 p)
      exact Prod.ext (Subtype.ext (funext fun p => congrArg Prod.fst (e p)))
        (Subtype.ext (funext fun p => congrArg Prod.snd (e p)))

/-! ### Weights on the space of the closure -/

/-- A regular function is a polynomial along a curve if the generators are. -/
theorem exists_polynomial_of_adjoin {Z : Type*} {s : Set (Z → ℂ)} {c : ℂ → Z}
    (h : ∀ a ∈ s, ∃ p : Polynomial ℂ, ∀ t, a (c t) = p.eval t) {a : Z → ℂ}
    (ha : a ∈ Algebra.adjoin ℂ s) : ∃ p : Polynomial ℂ, ∀ t, a (c t) = p.eval t := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact ⟨Polynomial.C r, fun t => Polynomial.eval_C.symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨p, hp⟩, r, hr⟩ := And.intro hx hy
    exact ⟨p + r, fun t => (congrArg₂ (· + ·) (hp t) (hr t)).trans Polynomial.eval_add.symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨p, hp⟩, r, hr⟩ := And.intro hx hy
    exact ⟨p * r, fun t => (congrArg₂ (· * ·) (hp t) (hr t)).trans Polynomial.eval_mul.symm⟩

/-- The torus element `(τ, 1)`. -/
def torusElement (τ : ℂˣ) : StrongGroup Unit 2 1 :=
  ((), fun _ => ![τ, 1], 1, 1)

/-- The point with the entries above the diagonal and the first coordinate of the vector multiplied
by `τ`. -/
def contractPoint (q : RestrictedPoint 2) (τ : ℂ) : RestrictedPoint 2 :=
  (⟨!![q.triple.X 0 0, τ * q.triple.X 0 1; 0, q.triple.X 1 1], !![0, τ * q.triple.Y 0 1; 0, 0],
    ![τ * q.triple.v 0, q.triple.v 1], fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢,
    fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢⟩,
    ⟨!![0, τ * q.Y' 0 1; 0, 0], fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢⟩)

theorem contractPoint_units (q : RestrictedPoint 2) (τ : ℂˣ) :
    contractPoint q τ = strongIncl Unit 2 1 (torusElement τ) • q := by
  have hc : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) i j, ((borelDiag ![τ, 1] : GL (Fin 2) ℂ).val * A *
      ((borelDiag ![τ, 1] : GL (Fin 2) ℂ)⁻¹).val) i j =
        (![τ, 1] i : ℂ) * A i j * (((![τ, 1] j)⁻¹ : ℂˣ) : ℂ) := fun A i j => by
    refine (Matrix.mul_diagonal _ _ _ _).trans ?_
    rw [coe_borelDiag, Matrix.diagonal_mul]
  have hX : ∀ i j, (strongIncl Unit 2 1 (torusElement τ) • q).triple.X i j =
      (((1 : ℂˣ) : ℂ) ^ 2)⁻¹ * ((![τ, 1] i : ℂ) * q.triple.X i j * (((![τ, 1] j)⁻¹ : ℂˣ) : ℂ)) :=
    fun i j => congrArg ((((1 : ℂˣ) : ℂ) ^ 2)⁻¹ * ·) (hc q.triple.X i j)
  have hY : ∀ i j, (strongIncl Unit 2 1 (torusElement τ) • q).triple.Y i j =
      ((1 : ℂˣ) : ℂ) ^ 2 * ((1 : ℂˣ) : ℂ) ^ 2 *
        ((![τ, 1] i : ℂ) * q.triple.Y i j * (((![τ, 1] j)⁻¹ : ℂˣ) : ℂ)) :=
    fun i j => congrArg (((1 : ℂˣ) : ℂ) ^ 2 * ((1 : ℂˣ) : ℂ) ^ 2 * ·) (hc q.triple.Y i j)
  have hY' : ∀ i j, (strongIncl Unit 2 1 (torusElement τ) • q).Y' i j =
      ((1 : ℂˣ) : ℂ) ^ 2 * ((1 : ℂˣ) : ℂ) ^ 2 *
        ((![τ, 1] i : ℂ) * q.Y' i j * (((![τ, 1] j)⁻¹ : ℂˣ) : ℂ)) :=
    fun i j => congrArg (((1 : ℂˣ) : ℂ) ^ 2 * ((1 : ℂˣ) : ℂ) ^ 2 * ·) (hc q.Y' i j)
  have h10 : q.triple.X 1 0 = 0 := q.triple.upper (by decide)
  have h0 : q.triple.Y 0 0 = 0 ∧ q.triple.Y 1 0 = 0 ∧ q.triple.Y 1 1 = 0 :=
    ⟨q.triple.strictlyUpper le_rfl, q.triple.strictlyUpper (by decide),
      q.triple.strictlyUpper le_rfl⟩
  have h0' : q.Y' 0 0 = 0 ∧ q.Y' 1 0 = 0 ∧ q.Y' 1 1 = 0 :=
    ⟨q.Y'_strict 0 0 le_rfl, q.Y'_strict 1 0 (by decide), q.Y'_strict 1 1 le_rfl⟩
  refine RestrictedPoint.ext (FreeTriple.ext ?_ ?_ (funext fun i => ?_)) ?_
  · ext i j
    rw [hX]
    fin_cases i <;> fin_cases j <;> simp [contractPoint, h10, mul_right_comm]
  · ext i j
    rw [hY]
    fin_cases i <;> fin_cases j <;> simp [contractPoint, h0]
  · have hv : (strongIncl Unit 2 1 (torusElement τ) • q).triple.v i =
        ((1 : ℂˣ) : ℂ) * ((![τ, 1] i : ℂ) * q.triple.v i) :=
      congrArg (((1 : ℂˣ) : ℂ) * ·) (Matrix.mulVec_diagonal _ _ i)
    rw [hv]
    fin_cases i <;> simp [contractPoint]
  · ext i j
    rw [hY', show (contractPoint q τ).Y' = !![0, τ * q.Y' 0 1; 0, 0] from rfl]
    fin_cases i <;> fin_cases j <;> simp [h0']

theorem exists_polynomial_contractPoint (q : RestrictedPoint 2) {a : RestrictedPoint 2 → ℂ}
    (ha : a ∈ restrictedRing 2) : ∃ p : Polynomial ℂ, ∀ τ, a (contractPoint q τ) = p.eval τ := by
  have hconst : ∀ c : ℂ, ∃ p : Polynomial ℂ, ∀ τ : ℂ, c = p.eval τ :=
    fun c => ⟨Polynomial.C c, fun τ => Polynomial.eval_C.symm⟩
  have hlin : ∀ c : ℂ, ∃ p : Polynomial ℂ, ∀ τ : ℂ, τ * c = p.eval τ :=
    fun c => ⟨Polynomial.X * Polynomial.C c, fun τ => by
      rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]⟩
  refine exists_polynomial_of_adjoin (fun x hx => ?_) ha
  rcases hx with ⟨b, hb, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
  · refine exists_polynomial_of_adjoin (c := fun τ => (contractPoint q τ).triple)
      (fun y hy => ?_) hb
    rcases hy with ⟨⟨k, i, j⟩, rfl⟩ | ⟨i, rfl⟩
    · fin_cases k <;> fin_cases i <;> fin_cases j
      exacts [hconst _, hlin _, hconst _, hconst _, hconst _, hlin _, hconst _, hconst _]
    · fin_cases i
      exacts [hlin _, hconst _]
  · fin_cases i <;> fin_cases j
    exacts [hconst _, hlin _, hconst _, hconst _]

/-- A regular function with negative weights for the torus elements vanishes. -/
theorem eq_zero_of_negative_weight {a : RestrictedPoint 2 → ℂ} (ha : a ∈ restrictedRing 2) {k : ℕ}
    (hk : k ≠ 0) (hw : ∀ (τ : ℂˣ) q,
      (τ : ℂ) ^ k * a (strongIncl Unit 2 1 (torusElement τ) • q) = a q)
    (q : RestrictedPoint 2) : a q = 0 := by
  obtain ⟨p, hp⟩ := exists_polynomial_contractPoint q ha
  have h : Polynomial.X ^ k * p = Polynomial.C (a q) := Polynomial.eq_of_infinite_eval_eq _ _
    (Set.Infinite.mono (s := {x : ℂ | x ≠ 0}) (fun x hx => by
      have e := hw (Units.mk0 x hx) q
      rw [← contractPoint_units, hp] at e
      simpa using e) (Set.finite_singleton (0 : ℂ)).infinite_compl)
  simpa [hk] using (congrArg (Polynomial.eval 0) h).symm

variable {X : MixedFactorization (configurationSpace 2 2) (potential 2)}

theorem eq_univ_of_ne_empty {T : Finset (Root 2 1)} (hT : T ≠ ∅) : T = Finset.univ := by
  have h := KnorrerPair.univ_root_two
  rw [h]
  exact (Finset.subset_singleton_iff.1 (h ▸ Finset.subset_univ T)).resolve_left hT

theorem monomialWeight_torusElement {T : Finset (Root 2 1)} (hT : T ≠ ∅) (τ : ℂˣ) :
    monomialWeight Unit T (torusElement τ) = τ⁻¹ := by
  rw [eq_univ_of_ne_empty hT, KnorrerPair.univ_root_two, monomialWeight, Finset.prod_singleton]
  simp [rootWeight, torusElement]

theorem isHomogeneous_restrictField : (restrictedSpace 2).IsHomogeneous (closureRep X)
    (closureSign X) (closureRep X) (closureSign X) 1 (OblomkovRozansky.restrictField X.diff) :=
  (restrictToClosureObj X).homogeneous

/-- A coordinate of a correction of a vector vanishes if the torus elements act on the vector with a
weight that is at least that of the coordinate. -/
theorem coordinate_restrictField_eq_zero {T : Finset (Root 2 1)} (hT : T ≠ ∅)
    (c : X.carrier →ₗ[ℂ] ℂ) (w : X.carrier) {ψ : ℂˣ → ℂ} (hψ : ∀ τ, ψ τ ≠ 0)
    (hc : ∀ τ u, c (closureRep X (strongIncl Unit 2 1 (torusElement τ)) u) = ψ τ * c u) (j : ℕ)
    (hw : ∀ τ, closureRep X (strongIncl Unit 2 1 (torusElement τ)) w = ((τ : ℂ) ^ j * ψ τ) • w)
    (q : RestrictedPoint 2) : c (OblomkovRozansky.restrictField X.diff T q w) = 0 := by
  have hh := isHomogeneous_restrictField (X := X)
  refine eq_zero_of_negative_weight (k := j + 1)
    (regularMaps_complex.1 (linearMap_comp_mem_regularMaps c (hh.regular T w))) j.succ_ne_zero
    (fun τ q => ?_) q
  have h := congrArg c (hh.equivariant (torusElement τ) T q w)
  have hμ : (torusElement τ).2.2.2 = 1 := rfl
  rw [hw, map_smul, map_smul, map_smul, hc, monomialWeight_torusElement hT, hμ, Units.val_one,
    one_zpow, mul_one, smul_eq_mul, smul_eq_mul, Units.val_inv_eq_inv_val] at h
  have hτ := τ.ne_zero
  refine mul_left_cancel₀ (hψ τ) ?_
  field_simp at h
  linear_combination h

theorem differenceCharacter_torusElement (τ : ℂˣ) :
    differenceCharacter (strongIncl Unit 2 1 (torusElement τ)) = τ := by
  have h : ∀ i, OblomkovRozansky.borelEntry i (borelDiag ![τ, 1]) = ![τ, 1] i := fun i =>
    Units.ext (Matrix.diagonal_apply_eq _ i)
  have e : differenceCharacter (strongIncl Unit 2 1 (torusElement τ)) =
    1 ^ 2 * 1 * OblomkovRozansky.borelEntry 0 (borelDiag ![τ, 1]) *
      (OblomkovRozansky.borelEntry 1 (borelDiag ![τ, 1]))⁻¹ := rfl
  rw [e, h, h]
  simp

/-- The corrections of the second half vanish. -/
theorem restrictField_eq_zero
    (φ : X.carrier ≃ₗ[ℂ] (ℂ × ℂ) × ℂ × ℂ) {χ₀ χ₁ : EquivGroup Unit 2 1 →* ℂˣ}
    (hsign : ∀ w, φ (closureSign X w) =
      ((-(φ w).1.1, (φ w).1.2), (φ w).2.1, -(φ w).2.2))
    (hrep : ∀ h w, φ (closureRep X h w) =
      ((differenceCharacter h : ℂ)⁻¹ • ((χ₀ h : ℂ) * (φ w).1.1, (χ₁ h : ℂ) * (φ w).1.2),
        (χ₀ h : ℂ) * (φ w).2.1, (χ₁ h : ℂ) * (φ w).2.2))
    {k : ℕ} (hk : k ≤ 1) (hχ : ∀ τ : ℂˣ, (χ₀ (strongIncl Unit 2 1 (torusElement τ)) : ℂ) =
      (τ : ℂ) ^ k * χ₁ (strongIncl Unit 2 1 (torusElement τ)))
    {T : Finset (Root 2 1)} (hT : T ≠ ∅) (q : RestrictedPoint 2) (v : ℂ × ℂ) :
    OblomkovRozansky.restrictField X.diff T q (φ.symm (0, v)) = 0 := by
  let s : ℂˣ → EquivGroup Unit 2 1 := fun τ => strongIncl Unit 2 1 (torusElement τ)
  have hδ : ∀ τ, differenceCharacter (s τ) = τ := differenceCharacter_torusElement
  have h₀ : ∀ τ, closureRep X (s τ) (φ.symm (0, 1, 0)) = (χ₀ (s τ) : ℂ) • φ.symm (0, 1, 0) :=
    fun τ => φ.injective (by rw [hrep, map_smul]; simp)
  have h₁ : ∀ τ, closureRep X (s τ) (φ.symm (0, 0, 1)) = (χ₁ (s τ) : ℂ) • φ.symm (0, 0, 1) :=
    fun τ => φ.injective (by rw [hrep, map_smul]; simp)
  have e : ∀ (τ : ℂˣ) u, φ (closureRep X (s τ) u) =
      (((τ : ℂ)⁻¹ * χ₀ (s τ) * (φ u).1.1, (τ : ℂ)⁻¹ * χ₁ (s τ) * (φ u).1.2),
        (χ₀ (s τ) : ℂ) * (φ u).2.1, (χ₁ (s τ) : ℂ) * (φ u).2.2) := fun τ u => by
    rw [hrep, hδ, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]
  let c₀ := LinearMap.fst ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ φ.toLinearMap
  let c₁ := LinearMap.snd ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ φ.toLinearMap
  let c₂ := LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ φ.toLinearMap
  let c₃ := LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ φ.toLinearMap
  have hc₀ : ∀ τ u, c₀ (closureRep X (s τ) u) = (τ : ℂ)⁻¹ * χ₀ (s τ) * c₀ u := fun τ u =>
    congrArg (fun v => v.1.1) (e τ u)
  have hc₁ : ∀ τ u, c₁ (closureRep X (s τ) u) = (τ : ℂ)⁻¹ * χ₁ (s τ) * c₁ u := fun τ u =>
    congrArg (fun v => v.1.2) (e τ u)
  have hc₂ : ∀ τ u, c₂ (closureRep X (s τ) u) = χ₀ (s τ) * c₂ u := fun τ u =>
    congrArg (fun v => v.2.1) (e τ u)
  have hc₃ : ∀ τ u, c₃ (closureRep X (s τ) u) = χ₁ (s τ) * c₃ u := fun τ u =>
    congrArg (fun v => v.2.2) (e τ u)
  have hτ : ∀ (χ : EquivGroup Unit 2 1 →* ℂˣ) (τ : ℂˣ), (τ : ℂ)⁻¹ * χ (s τ) ≠ 0 := fun χ τ =>
    mul_ne_zero (inv_ne_zero τ.ne_zero) (χ (s τ)).ne_zero
  let D := OblomkovRozansky.restrictField X.diff T q
  have hev : D (φ.symm (0, 1, 0)) = 0 := φ.injective <| by
    rw [map_zero]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · refine coordinate_restrictField_eq_zero hT c₀ _ (hτ χ₀) hc₀ 1 (fun τ => ?_) q
      rw [h₀, pow_one, mul_inv_cancel_left₀ τ.ne_zero]
    · refine coordinate_restrictField_eq_zero hT c₁ _ (hτ χ₁) hc₁ (k + 1) (fun τ => ?_) q
      rw [h₀, pow_succ, mul_assoc, mul_inv_cancel_left₀ τ.ne_zero, hχ]
    · refine coordinate_restrictField_eq_zero hT c₂ _ (fun τ => (χ₀ (s τ)).ne_zero) hc₂ 0
        (fun τ => ?_) q
      rw [h₀, pow_zero, one_mul]
    · refine coordinate_restrictField_eq_zero hT c₃ _ (fun τ => (χ₁ (s τ)).ne_zero) hc₃ k
        (fun τ => ?_) q
      rw [h₀, hχ]
  have hodd : D (φ.symm (0, 0, 1)) = 0 := φ.injective <| by
    rw [map_zero]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · refine coordinate_restrictField_eq_zero hT c₀ _ (hτ χ₀) hc₀ (1 - k) (fun τ => ?_) q
      obtain rfl | rfl : k = 0 ∨ k = 1 := by lia
      · rw [h₁, hχ, pow_zero, one_mul, Nat.sub_zero, pow_one, mul_inv_cancel_left₀ τ.ne_zero]
      · rw [h₁, hχ, pow_one, inv_mul_cancel_left₀ τ.ne_zero, Nat.sub_self, pow_zero, one_mul]
    · refine coordinate_restrictField_eq_zero hT c₁ _ (hτ χ₁) hc₁ 1 (fun τ => ?_) q
      rw [h₁, pow_one, mul_inv_cancel_left₀ τ.ne_zero]
    · have h := congrArg c₂ ((isHomogeneous_restrictField (X := X)).parity T q (φ.symm (0, 0, 1)))
      have hs : closureSign X (φ.symm (0, 0, 1)) = -φ.symm (0, 0, 1) :=
        φ.injective (by rw [hsign, map_neg]; simp)
      have hs' : ∀ u, c₂ (closureSign X u) = c₂ u := fun u => congrArg (fun v => v.2.1) (hsign u)
      have hT' : T.card = 1 := by
        rw [eq_univ_of_ne_empty hT, KnorrerPair.univ_root_two, Finset.card_singleton]
      rw [hs, hs', hT', map_smul, map_neg, map_neg, Nat.cast_one, one_add_one_eq_two,
        even_two.neg_one_zpow, one_smul] at h
      exact self_eq_neg.1 h
    · refine coordinate_restrictField_eq_zero hT c₃ _ (fun τ => (χ₁ (s τ)).ne_zero) hc₃ 0
        (fun τ => ?_) q
      rw [h₁, pow_zero, one_mul]
  have hv : φ.symm (0, v) = v.1 • φ.symm (0, 1, 0) + v.2 • φ.symm (0, 0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  exact (congrArg D hv).trans (by rw [map_add, map_smul, map_smul, hev, hodd, smul_zero, smul_zero,
    add_zero])

end FurtherTheory.TwoStrands

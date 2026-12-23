/-
Complexes over Laurent polynomials that split along every variable.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Contraction
import Canon.Lemmas.FloerTheory.TwistedInfinity.LinesAlong

/-!
# Complexes that split along every variable

## Main results

* `FloerTheory.TwistedInfinity.IsSplitAlong.exists_isLineAlong`: the homology of a complex that splits
  along a variable, over a face with one line, is a line along that variable.
* `FloerTheory.TwistedInfinity.exists_hasOneLine`: a complex that splits so along every variable has
  one line.
-/

open Matrix Function FloerTheory.TorsionNonvanishing LaurentPolynomial

noncomputable section

namespace FloerTheory.TwistedInfinity

section Cone

variable {A R : Type*} [CommRing A] [CommRing R] (Φ : R ≃+* A[T;T⁻¹]) {G₁ G₂ : Type*} [Fintype G₁]
  [Fintype G₂] {D₁ : Matrix G₁ G₁ A} {D₂ : Matrix G₂ G₂ A} {v h : Matrix G₂ G₁ A}

/-- The square of a cone. -/
theorem cone_mul_cone (D₁ : Matrix G₁ G₁ A) (D₂ : Matrix G₂ G₂ A) (v : Matrix G₂ G₁ A) :
    cone D₁ D₂ v * cone D₁ D₂ v = fromBlocks (D₁ * D₁) 0 (v * D₁ + D₂ * v) (D₂ * D₂) := by
  simp [cone, fromBlocks_multiply]

omit [Fintype G₁] [Fintype G₂] in
/-- Matrices over the constants are zero if their combination with the variable is. -/
theorem eq_zero_of_laurentEdge_eq_zero {X Y : Matrix G₂ G₁ A} (hXY : laurentEdge Φ X Y = 0) :
    X = 0 ∧ Y = 0 := by
  have h (i : G₂) (j : G₁) : C (X i j) + T 1 * C (Y i j) = 0 := by
    have h := congrArg Φ (congrFun (congrFun hXY i) j)
    simpa [laurentEdge, map_constants] using h
  have h' (i : G₂) (j : G₁) (n : ℤ) :
      (C (X i j)).coeff n + (C (Y i j)).coeff (n - 1) = 0 := by
    rw [← coeff_T_mul, ← Finsupp.add_apply, ← AddMonoidAlgebra.coeff_add, h]
    rfl
  exact ⟨Matrix.ext fun i j => by simpa using h' i j 0,
    Matrix.ext fun i j => by simpa using h' i j 1⟩

theorem constants_injective : Injective (constants Φ) := fun a b h => by
  have h' := congrArg (fun f => (Φ f).coeff 0) h
  simpa [map_constants] using h'

variable {Φ} in
/-- The conditions on the edges of a cone whose square is zero. -/
theorem of_cone_mul_cone_eq_zero (hM : cone (D₁.map (constants Φ)) (D₂.map (constants Φ))
    (laurentEdge Φ v h) * cone (D₁.map (constants Φ)) (D₂.map (constants Φ))
      (laurentEdge Φ v h) = 0) : D₁ * D₁ = 0 ∧ D₂ * D₂ = 0 ∧ D₂ * v + v * D₁ = 0 ∧
        D₂ * h + h * D₁ = 0 := by
  rw [cone_mul_cone, ← fromBlocks_zero, fromBlocks_inj, add_comm, laurentEdge_comm,
    ← Matrix.map_mul, ← Matrix.map_mul] at hM
  exact ⟨Matrix.map_injective (constants_injective Φ)
      (hM.1.trans (Matrix.map_zero _ (map_zero (constants Φ))).symm),
    Matrix.map_injective (constants_injective Φ)
      (hM.2.2.2.trans (Matrix.map_zero _ (map_zero (constants Φ))).symm),
    eq_zero_of_laurentEdge_eq_zero Φ hM.2.2.1⟩

end Cone

variable {G : Type*} [Fintype G]

/-- Renaming the generators keeps exactness. -/
theorem isExact_submatrix {A : Type*} [CommRing A] {G' : Type*} [Fintype G'] {D : Matrix G G A}
    (hD : IsExact D) (e : G' ≃ G) : IsExact (D.submatrix e e) := fun z hz => by
  rw [submatrix_mulVec_equiv] at hz
  obtain ⟨w, hw⟩ := hD (z ∘ e.symm) (e.surjective.injective_comp_right hz)
  exact ⟨w ∘ e, by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id, hw,
      Function.comp_assoc, e.symm_comp_self, Function.comp_id]⟩

open scoped Classical in
/-- A split complex is a line along the variable. -/
theorem IsSplitAlong.exists_isLineAlong [DecidableEq G] {s : ℕ} {i : Fin (s + 1)} {r : G → Prop}
    {M : Matrix G G (Laurent (s + 1))} {M' : Matrix G G (Laurent s)} (h : IsSplitAlong i r M M')
    {χ : Laurent s →+* ℤ}
    (hχ : HasOneLine χ (M'.submatrix (Subtype.val : {x // r x} → G) Subtype.val))
    {D P : Matrix G G (Laurent (s + 1))} (hD : D * D = 0) (hP : IsUnit P) (hPD : M * P = P * D) :
    ∃ χ' a c, χ'.comp (laurentFace i) = χ ∧ IsLineAlong (laurentSplit i)
      ((LinearMap.ker D.mulVecLin).map (boundaryClass D)) χ' a c := by
  obtain ⟨M₀, M₁, rfl, h₀₁, h₁, h', hex⟩ := h
  obtain ⟨p₀, hp₀⟩ := hχ.exists_isLine
  let e : {x // r x} ⊕ {x // ¬r x} ≃ G := Equiv.sumCompl r
  have h₁' {y x : G} (hyx : ¬(r x ∧ ¬r y)) : M₁ y x = 0 := by_contra fun hne => hyx (h₁ y x hne)
  let D₁ : Matrix {x // r x} {x // r x} (Laurent s) := M'.submatrix Subtype.val Subtype.val
  let D₂ : Matrix {x // ¬r x} {x // ¬r x} (Laurent s) := M₀.submatrix Subtype.val Subtype.val
  let v : Matrix {x // ¬r x} {x // r x} (Laurent s) := M₀.submatrix Subtype.val Subtype.val
  let h : Matrix {x // ¬r x} {x // r x} (Laurent s) := M₁.submatrix Subtype.val Subtype.val
  have hv : M₀.submatrix e e = cone D₁ D₂ v := by
    refine Matrix.ext fun y x => ?_
    rcases y with y | y <;> rcases x with x | x
    · exact h' y x y.2 x.2
    · exact h₀₁ y x y.2 x.2
    · rfl
    · rfl
  have hh : (Matrix.of fun y x => if r x ∧ ¬r y then M₁ y x else M₀ y x).submatrix e e =
      cone D₁ D₂ h := by
    refine Matrix.ext fun y x => ?_
    rcases y with y | y <;> rcases x with x | x
    · exact (if_neg fun h => h.2 y.2).trans (h' y x y.2 x.2)
    · exact (if_neg fun h => h.2 y.2).trans (h₀₁ y x y.2 x.2)
    · exact if_pos ⟨x.2, y.2⟩
    · exact if_neg fun h => x.2 h.1
  have hM : (M₀.map (laurentFace i) + ((laurentUnit i : (Laurent (s + 1))ˣ) : Laurent (s + 1)) •
      M₁.map (laurentFace i)).submatrix e e = cone (D₁.map (constants (laurentSplit i)))
        (D₂.map (constants (laurentSplit i))) (laurentEdge (laurentSplit i) v h) := by
    have h₂ {y x : G} (hyx : ¬(r x ∧ ¬r y)) : laurentFace i (M₀ y x) +
        ((laurentUnit i : (Laurent (s + 1))ˣ) : Laurent (s + 1)) * laurentFace i (M₁ y x) =
          laurentFace i (M₀ y x) := by
      rw [h₁' hyx, map_zero, mul_zero, add_zero]
    rw [laurentEdge, constants_laurentSplit, laurentSplit_symm_T]
    refine Matrix.ext fun y x => ?_
    rcases y with y | y <;> rcases x with x | x
    · exact (h₂ fun h => h.2 y.2).trans (congrArg _ (h' y x y.2 x.2))
    · exact (h₂ fun h => h.2 y.2).trans ((congrArg _ (h₀₁ y x y.2 x.2)).trans (map_zero _))
    · rfl
    · exact h₂ fun h => x.2 h.1
  set M := M₀.map (laurentFace i) + ((laurentUnit i : (Laurent (s + 1))ˣ) : Laurent (s + 1)) •
      M₁.map (laurentFace i)
  obtain ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩ := hP
  simp only at hPD
  have hQM : D * Q = Q * M := by
    calc D * Q = Q * P * D * Q := by rw [hQP, Matrix.one_mul]
      _ = Q * (M * P) * Q := by rw [Matrix.mul_assoc Q P, ← hPD]
      _ = Q * M := by rw [Matrix.mul_assoc, Matrix.mul_assoc M, hPQ, Matrix.mul_one]
  have hMM : M * M = 0 := by
    calc M * M = M * P * (D * Q) := by
          rw [hQM, ← Matrix.mul_assoc, Matrix.mul_assoc M, hPQ, Matrix.mul_one]
      _ = 0 := by rw [hPD, Matrix.mul_assoc, ← Matrix.mul_assoc D, hD, Matrix.zero_mul,
            Matrix.mul_zero]
  obtain ⟨hD₁, hD₂, hv₁, hh₁⟩ := of_cone_mul_cone_eq_zero (Φ := laurentSplit i) (D₁ := D₁)
    (D₂ := D₂) (v := v) (h := h) (by rw [← hM, submatrix_mul_equiv, hMM]; rfl)
  have hsq {X : Matrix {x // ¬r x} {x // r x} (Laurent s)} (hX : D₂ * X + X * D₁ = 0) :
      cone D₁ D₂ X * cone D₁ D₂ X = 0 := by
    rw [cone_mul_cone, hD₁, hD₂, add_comm, hX, fromBlocks_zero]
  obtain ⟨a, ha, hav⟩ := exists_smul_of_isExact_map χ (hsq hv₁)
    (by rw [← hv]; exact isExact_submatrix (hex χ).1 e)
  obtain ⟨b, hb, hbh⟩ := exists_smul_of_isExact_map χ (hsq hh₁)
    (by rw [← hh]; exact isExact_submatrix (hex χ).2 e)
  let π : ({x // r x} ⊕ {x // ¬r x} → Laurent (s + 1)) →ₗ[Laurent (s + 1)] _ :=
    boundaryClass D ∘ₗ Q.mulVecLin ∘ₗ LinearMap.funLeft _ _ e.symm
  have hπ (x) : π x = boundaryClass D (Q *ᵥ (x ∘ e.symm)) := rfl
  have hQ {x : G → Laurent (s + 1)} : P *ᵥ (Q *ᵥ x) = x := by rw [mulVec_mulVec, hPQ, one_mulVec]
  have hx (x : {x // r x} ⊕ {x // ¬r x} → Laurent (s + 1)) : (x ∘ e.symm) ∘ e = x := by
    rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  have hx' (x : G → Laurent (s + 1)) : (x ∘ e) ∘ e.symm = x := by
    rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  refine (hp₀.exists_isLineAlong (Φ := laurentSplit i) hv₁ hh₁ (a := a * b)
    (by rw [map_mul, ha, hb, mul_one])
    (fun z hz => (hav z hz).imp' (b • ·) fun w hw => by
      rw [mulVec_smul, hw, smul_smul, mul_comm])
    (fun z hz => (hbh z hz).imp' (a • ·) fun w hw => by rw [mulVec_smul, hw, smul_smul])
    (π := π) (H := (LinearMap.ker D.mulVecLin).map (boundaryClass D)) (fun x => ?_)
      fun z => ?_).imp fun _ ⟨c, h, hc⟩ => ⟨_, c, constants_laurentSplit i ▸ h, hc⟩
  · rw [hπ, boundaryClass_eq_zero, ← hM]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨(P *ᵥ w) ∘ e, ?_⟩
      rw [submatrix_mulVec_equiv, hx', mulVec_mulVec, hPD, ← mulVec_mulVec, hw, hQ, hx]
    · rintro ⟨w, rfl⟩
      refine ⟨Q *ᵥ (w ∘ e.symm), ?_⟩
      rw [submatrix_mulVec_equiv, hx', mulVec_mulVec, hQM, mulVec_mulVec]
  · rw [← hM]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(P *ᵥ y) ∘ e, ?_, ?_⟩
      · rw [submatrix_mulVec_equiv, hx', mulVec_mulVec, hPD, ← mulVec_mulVec,
          show D *ᵥ y = 0 from hy, mulVec_zero]
        rfl
      · rw [hπ, hx', mulVec_mulVec, hQP, one_mulVec]
    · rintro ⟨x, hx₀, rfl⟩
      refine ⟨Q *ᵥ (x ∘ e.symm), ?_, rfl⟩
      rw [submatrix_mulVec_equiv] at hx₀
      have h₀ : M *ᵥ (x ∘ e.symm) = 0 := e.surjective.injective_comp_right hx₀
      change D *ᵥ (Q *ᵥ (x ∘ e.symm)) = 0
      rw [mulVec_mulVec, hQM, ← mulVec_mulVec, h₀, mulVec_zero]

open scoped Classical in
/-- **A complex over the Laurent polynomials that splits along every variable has one line.**  The
polynomials without a variable act on it as on the line of the face. -/
theorem exists_hasOneLine {s : ℕ} [DecidableEq G] {D : Matrix G G (Laurent (s + 1))}
    (hD : D * D = 0) {χ : Fin (s + 1) → Laurent s →+* ℤ}
    (h : ∀ i : Fin (s + 1), ∃ (P : Matrix G G (Laurent (s + 1))) (r : G → Prop)
      (M : Matrix G G (Laurent (s + 1))) (M' : Matrix G G (Laurent s)),
      IsUnit P ∧ M * P = P * D ∧ IsSplitAlong i r M M' ∧
        HasOneLine (χ i) (M'.submatrix (Subtype.val : {x // r x} → G) Subtype.val)) :
    ∃ χ' : Laurent (s + 1) →+* ℤ, (∀ i, χ'.comp (laurentFace i) = χ i) ∧ HasOneLine χ' D := by
  choose P r M M' hP hPD hM hχ using h
  choose χ' a c hχ' h using fun i => (hM i).exists_isLineAlong (hχ i) hD (hP i) (hPD i)
  have heq (i) : χ' 0 = χ' i := RingHom.ext fun f => by
    obtain ⟨n, hn⟩ := exists_line h (h i).mem
    refine sub_eq_zero.1 ((h i).eq_zero ?_)
    rw [sub_smul, ← (h i).smul, hn, smul_comm f, (h 0).smul, smul_comm, sub_self]
  obtain ⟨y, hy, hyc⟩ := (h 0).mem
  exact ⟨χ' 0, fun i => heq i ▸ hχ' i, IsLine.hasOneLine (c := y) ⟨hy, fun f => by
    rw [hyc, (h 0).smul], fun hn => (h 0).eq_zero (by rwa [hyc] at hn), fun {z} hz => by
      rw [hyc]
      exact exists_line h ⟨z, hz, rfl⟩⟩⟩

end FloerTheory.TwistedInfinity

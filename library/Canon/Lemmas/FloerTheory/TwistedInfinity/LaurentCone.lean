/-
Cones over Laurent polynomials that split along the variable.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Coefficients

/-!
# Cones over Laurent polynomials

## Main definitions

* `FloerTheory.TwistedInfinity.laurentEdge Φ v h`: the edge `v + T h`.
* `FloerTheory.TwistedInfinity.IsLineAlong Φ H χ a c`: the module `H` is a line along the variable.

## Main results

* `FloerTheory.TwistedInfinity.IsLine.exists_isLineAlong`: if `v` and `h` are quasi-isomorphisms up to
  an element with the value one, the homology of the cone of `v + T h` is a line along the variable.
-/

open Matrix FloerTheory.TorsionNonvanishing LaurentPolynomial Filter

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {A R : Type*} [CommRing A] [CommRing R] {Φ : R ≃+* A[T;T⁻¹]} {G : Type*} [Fintype G]

/-- A vector is a boundary if its coefficients are. -/
theorem exists_mulVec_eq {D : Matrix G G A} {x : G → R}
    (h : ∀ n, boundaryClass D (laurentCoeff Φ n x) = 0) : ∃ w, D.map (constants Φ) *ᵥ w = x := by
  obtain ⟨w, hw⟩ := exists_laurentCoeff (Φ := Φ)
    (P := fun n w => D *ᵥ w = laurentCoeff Φ n x) (fun n => boundaryClass_eq_zero.1 (h n))
    ((eventually_laurentCoeff_eq_zero x).mono fun n hn => by rw [hn, mulVec_zero])
  exact ⟨w, laurentCoeff_ext fun n => (laurentCoeff_mulVec D w n).trans (hw n)⟩

/-- Constant cycles. -/
theorem map_constants_mulVec {D : Matrix G G A} {y : G → A} (hy : D *ᵥ y = 0) :
    D.map (constants Φ) *ᵥ (constants Φ ∘ y) = 0 := by
  ext i
  rw [← RingHom.map_mulVec, hy, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- The coefficients of a multiple of a class. -/
theorem exists_coeff_eq {V : Type*} [AddCommGroup V] {b : V} {c : ℤ → V}
    (h : ∀ n, ∃ m : ℤ, c n = m • b) (h₀ : ∀ᶠ n in cofinite, c n = 0) :
    ∃ e : ℤ[T;T⁻¹], ∀ n, c n = e.coeff n • b := by
  obtain ⟨x, hx⟩ := exists_laurentCoeff (Φ := RingEquiv.refl ℤ[T;T⁻¹]) (G := Unit)
    (P := fun n m => c n = m () • b) (fun n => (h n).imp' (fun m _ => m) fun _ hm => hm)
    (h₀.mono fun n hn => by rw [hn, Pi.zero_apply, zero_smul])
  exact ⟨x (), hx⟩

variable {G₁ G₂ : Type*} [Fintype G₁] [Fintype G₂] {D₁ : Matrix G₁ G₁ A} {D₂ : Matrix G₂ G₂ A}

variable (Φ) in
/-- The edge of a cone over the Laurent polynomials. -/
def laurentEdge (v h : Matrix G₂ G₁ A) : Matrix G₂ G₁ R :=
  v.map (constants Φ) + Φ.symm (T 1) • h.map (constants Φ)

variable {v h : Matrix G₂ G₁ A}

omit [Fintype G₂] in
/-- The coefficients of a value of the edge. -/
theorem laurentCoeff_laurentEdge (p : G₁ → R) (n : ℤ) :
    laurentCoeff Φ n (laurentEdge Φ v h *ᵥ p) =
      v *ᵥ laurentCoeff Φ n p + h *ᵥ laurentCoeff Φ (n - 1) p := by
  rw [laurentEdge, add_mulVec, map_add, laurentCoeff_mulVec, smul_mulVec, laurentCoeff_var_smul,
    laurentCoeff_mulVec]

/-- The edge anticommutes with the differentials if both parts do. -/
theorem laurentEdge_comm : D₂.map (constants Φ) * laurentEdge Φ v h +
    laurentEdge Φ v h * D₁.map (constants Φ) =
      laurentEdge Φ (D₂ * v + v * D₁) (D₂ * h + h * D₁) := by
  simp only [laurentEdge, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.map_mul, Matrix.map_add _ (map_add (constants Φ)), smul_add]
  exact add_add_add_comm _ _ _ _

variable {χ : A →+* ℤ} {p₀ : G₁ → A} (hl : IsLine χ D₁ p₀) (hv : D₂ * v + v * D₁ = 0)
  (hh : D₂ * h + h * D₁ = 0) {u : ℤˣ}
  (hu : boundaryClass D₂ (h *ᵥ p₀) = (u : ℤ) • boundaryClass D₂ (v *ᵥ p₀))

include hl hv hh hu in
/-- The values of the edge at a cycle. -/
theorem IsLine.exists_laurentEdge_eq {p : G₁ → R} (hp : D₁.map (constants Φ) *ᵥ p = 0) :
    ∃ e : ℤ[T;T⁻¹], (∀ n, boundaryClass D₁ (laurentCoeff Φ n p) = e.coeff n • boundaryClass D₁ p₀) ∧
      ∀ n, boundaryClass D₂ (laurentCoeff Φ n (laurentEdge Φ v h *ᵥ p)) =
        ((1 + C (u : ℤ) * T 1) * e).coeff n • boundaryClass D₂ (v *ᵥ p₀) := by
  obtain ⟨e, he⟩ := exists_coeff_eq (b := boundaryClass D₁ p₀)
    (c := fun n => boundaryClass D₁ (laurentCoeff Φ n p))
    (fun n => hl.exists_eq (by rw [← laurentCoeff_mulVec, hp, map_zero]))
    ((eventually_laurentCoeff_eq_zero p).mono fun n hn =>
      (congrArg (boundaryClass D₁) hn).trans (map_zero _))
  refine ⟨e, he, fun n => ?_⟩
  rw [laurentCoeff_laurentEdge, map_add, ← edgeMap_boundaryClass hv, he, map_zsmul,
    edgeMap_boundaryClass, ← edgeMap_boundaryClass hh, he, map_zsmul, edgeMap_boundaryClass, hu,
    smul_smul, ← add_smul, add_mul, one_mul, mul_assoc, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_C_mul, coeff_T_mul, mul_comm (u : ℤ)]

/-- Along one variable a module is a line on which the ring acts through `χ`, spanned by `c`, up to
a module of Laurent polynomials on which `a` is zero. -/
structure IsLineAlong (Φ : R ≃+* A[T;T⁻¹]) {V : Type*} [AddCommGroup V] [Module R V]
    (H : Submodule R V) (χ : R →+* ℤ) (a : R) (c : V) : Prop where
  /-- The line lies in the module. -/
  mem : c ∈ H
  /-- The ring acts through the character. -/
  smul (f : R) : f • c = χ f • c
  /-- The line is free. -/
  eq_zero {n : ℤ} : n • c = 0 → n = 0
  /-- The element acts as one on the line. -/
  map_eq_one : χ a = 1
  /-- It has values in the line. -/
  exists_eq {z : V} : z ∈ H → ∃ n : ℤ, a • z = n • c
  /-- If a polynomial is zero on the other part, so are its coefficients. -/
  coeff_smul {f : R} : (∀ z ∈ H, a • z = 0 → f • z = 0) →
    ∀ n, ∀ z ∈ H, a • z = 0 → constants Φ ((Φ f).coeff n) • z = 0
  /-- On the other part the variable has no eigenvalues that are signs. -/
  eq_zero_of_smul {z : V} : z ∈ H → a • z = 0 →
    ∀ u : ℤˣ, Φ.symm (T 1) • z = (u : ℤ) • z → z = 0

include hl hv hh in
/-- **A cone that splits along the variable is a line along it.** -/
theorem IsLine.exists_isLineAlong {a : A} (ha : χ a = 1)
    (hkv : ∀ z, cone D₁ D₂ v *ᵥ z = 0 → ∃ w, cone D₁ D₂ v *ᵥ w = a • z)
    (hkh : ∀ z, cone D₁ D₂ h *ᵥ z = 0 → ∃ w, cone D₁ D₂ h *ᵥ w = a • z)
    {V : Type*} [AddCommGroup V] [Module R V] {π : (G₁ ⊕ G₂ → R) →ₗ[R] V}
    (hπ : ∀ x, π x = 0 ↔ ∃ w, cone (D₁.map (constants Φ)) (D₂.map (constants Φ))
      (laurentEdge Φ v h) *ᵥ w = x) {H : Submodule R V}
    (hH : ∀ z, z ∈ H ↔ ∃ x, cone (D₁.map (constants Φ)) (D₂.map (constants Φ))
      (laurentEdge Φ v h) *ᵥ x = 0 ∧ π x = z) :
    ∃ χ' c, χ'.comp (constants Φ) = χ ∧ IsLineAlong Φ H χ' (constants Φ a) c := by
  obtain ⟨u, hu⟩ := hl.exists_edge_eq hv hh ha hkv hkh
  obtain ⟨hβ, hy⟩ := hl.edge hv ha hkv
  set b := boundaryClass D₂ (v *ᵥ p₀) with hb
  let ι : (G₂ → R) →ₗ[R] V := π ∘ₗ (LinearEquiv.sumArrowLequivProdArrow G₁ G₂ R R).symm.toLinearMap
    ∘ₗ LinearMap.inr R _ _
  have hι (y) : ι y = π (Sum.elim 0 y) := rfl
  -- boundaries
  have hι₁ (w : G₂ → R) : ι (D₂.map (constants Φ) *ᵥ w) = 0 := by
    rw [hι, hπ]
    exact ⟨Sum.elim 0 w, by rw [cone_mulVec, mulVec_zero, mulVec_zero, zero_add]⟩
  have hι₂ {p : G₁ → R} (hp : D₁.map (constants Φ) *ᵥ p = 0) : ι (laurentEdge Φ v h *ᵥ p) = 0 := by
    rw [hι, hπ]
    exact ⟨Sum.elim p 0, by rw [cone_mulVec, hp, mulVec_zero, add_zero]⟩
  have hι₃ {y : G₂ → R} (h₀ : ι y = 0) : ∃ p q, D₁.map (constants Φ) *ᵥ p = 0 ∧
      laurentEdge Φ v h *ᵥ p + D₂.map (constants Φ) *ᵥ q = y := by
    rw [hι, hπ] at h₀
    obtain ⟨w, hw⟩ := h₀
    rw [← Sum.elim_comp_inl_inr w, cone_mulVec, Sum.elim_eq_iff] at hw
    exact ⟨_, _, hw⟩
  have hι₄ {y : G₂ → R} (h₀ : ∀ n, boundaryClass D₂ (laurentCoeff Φ n y) = 0) : ι y = 0 := by
    obtain ⟨w, rfl⟩ := exists_mulVec_eq h₀
    exact hι₁ w
  have hE : D₂.map (constants Φ) * laurentEdge Φ v h + laurentEdge Φ v h * D₁.map (constants Φ) =
      0 := by
    rw [laurentEdge_comm, hv, hh, laurentEdge, Matrix.map_zero _ (map_zero _), smul_zero, add_zero]
  have hE' (p : G₁ → R) : D₂.map (constants Φ) *ᵥ (laurentEdge Φ v h *ᵥ p) =
      -(laurentEdge Φ v h *ᵥ (D₁.map (constants Φ) *ᵥ p)) := by
    rw [mulVec_mulVec, eq_neg_of_add_eq_zero_left hE, neg_mulVec, mulVec_mulVec]
  have hmem {y : G₂ → R} (h₀ : D₂.map (constants Φ) *ᵥ y = 0) : ι y ∈ H := (hH _).2
    ⟨Sum.elim 0 y, by
      rw [cone_mulVec, mulVec_zero, mulVec_zero, h₀, add_zero, Sum.elim_zero_zero], rfl⟩
  have hT : (1 + C (u : ℤ) * T 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h₀ => by
    have h₁ := congrArg (eval₂ (RingHom.id ℤ) u) h₀
    rw [map_add, map_mul, eval₂_C, eval₂_T, zpow_one, RingHom.id_apply, map_one, map_zero,
      ← Units.val_mul, Int.units_mul_self] at h₁
    exact absurd h₁ (by decide)
  have hsurj {z : V} (hz : z ∈ H) : ∃ y, D₂.map (constants Φ) *ᵥ y = 0 ∧ ι y = z := by
    obtain ⟨x, hx, rfl⟩ := (hH z).1 hz
    obtain ⟨p, q, rfl⟩ : ∃ p q, x = Sum.elim p q := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
    rw [cone_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at hx
    obtain ⟨e, he, he'⟩ := hl.exists_laurentEdge_eq hv hh hu hx.1
    have h₀ : (1 + C (u : ℤ) * T 1) * e = 0 := LaurentPolynomial.ext fun n => hβ (by
      rw [← he', eq_neg_of_add_eq_zero_left hx.2, map_neg, map_neg, laurentCoeff_mulVec,
        boundaryClass_eq_zero.2 ⟨_, rfl⟩, neg_zero])
    obtain ⟨p', rfl⟩ := exists_mulVec_eq (Φ := Φ) (D := D₁) (x := p) fun n => by
      rw [he, (mul_eq_zero.1 h₀).resolve_left hT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        zero_smul]
    refine ⟨q - laurentEdge Φ v h *ᵥ p', ?_, ?_⟩
    · rw [mulVec_sub, hE', sub_neg_eq_add, add_comm, hx.2]
    · rw [hι, ← sub_eq_zero, ← map_sub, hπ]
      refine ⟨Sum.elim (-p') 0, ?_⟩
      rw [cone_mulVec]
      ext (i | i) <;> simp [mulVec_neg]
  have hcoef {y : G₂ → R} (h₀ : ι y = 0) : ∃ e : ℤ[T;T⁻¹], ∀ n,
      boundaryClass D₂ (laurentCoeff Φ n y) = ((1 + C (u : ℤ) * T 1) * e).coeff n • b := by
    obtain ⟨p, q, hp, rfl⟩ := hι₃ h₀
    obtain ⟨e, -, he⟩ := hl.exists_laurentEdge_eq hv hh hu hp
    exact ⟨e, fun n => by
      rw [map_add, map_add, he, laurentCoeff_mulVec, boundaryClass_eq_zero.2 ⟨_, rfl⟩, add_zero]⟩
  have hχb (f : A) : f • b = χ f • b := by
    rw [hb, ← edgeMap_boundaryClass hv, ← map_smul, hl.smul, map_zsmul]
  have hab : a • b = b := by rw [hχb, ha, one_smul]
  have hzero {y : G₂ → R} (h₀ : ι y = 0)
      (h₁ : ∀ n, a • boundaryClass D₂ (laurentCoeff Φ n y) = 0) (n : ℤ) :
      boundaryClass D₂ (laurentCoeff Φ n y) = 0 := by
    obtain ⟨e, he⟩ := hcoef h₀
    have h₂ := h₁ n
    rwa [he, smul_comm, hab, ← he] at h₂
  have hrest {z : V} (hz : z ∈ H) (hz' : constants Φ a • z = 0) :
      ∃ y, D₂.map (constants Φ) *ᵥ y = 0 ∧ ι y = z ∧
        ∀ n, a • boundaryClass D₂ (laurentCoeff Φ n y) = 0 := by
    obtain ⟨y, hy₀, rfl⟩ := hsurj hz
    rw [← map_smul] at hz'
    obtain ⟨p, q, hp, hpq⟩ := hι₃ hz'
    obtain ⟨e, -, he⟩ := hl.exists_laurentEdge_eq hv hh hu hp
    refine ⟨y - laurentEdge Φ v h *ᵥ p, ?_, ?_, fun n => ?_⟩
    · rw [mulVec_sub, hy₀, hE', hp, mulVec_zero, neg_zero, sub_zero]
    · rw [map_sub, hι₂ hp, sub_zero]
    · rw [map_sub, map_sub, smul_sub, he, smul_comm, hab, ← he, ← map_smul,
        ← laurentCoeff_constants_smul, ← hpq, map_add, map_add, laurentCoeff_mulVec,
        boundaryClass_eq_zero.2 ⟨_, rfl⟩, add_zero, sub_self]
  -- the line
  have hcoef' (f : R) (y : G₂ → A) (n : ℤ) :
      boundaryClass D₂ (laurentCoeff Φ n (f • constants Φ ∘ y)) =
        (Φ f).coeff n • boundaryClass D₂ y := by
    rw [laurentCoeff_smul_constants, map_smul]
  have hvp : D₂ *ᵥ (v *ᵥ p₀) = 0 := by
    rw [mulVec_mulVec, eq_neg_of_add_eq_zero_left hv, neg_mulVec, ← mulVec_mulVec, hl.cycle,
      mulVec_zero, neg_zero]
  let χ₀ : A[T;T⁻¹] →+* ℤ := eval₂ χ (-u)
  let c := ι (constants Φ ∘ (v *ᵥ p₀))
  have hcC (f : A) : constants Φ f • c = χ f • c := by
    rw [← sub_eq_zero, ← map_smul, ← map_zsmul, ← map_sub]
    refine hι₄ fun n => ?_
    rw [map_sub, map_sub, map_zsmul, map_zsmul, laurentCoeff_constants_smul, map_smul,
      ← one_smul R (constants Φ ∘ _), hcoef', smul_comm, hχb, smul_comm, sub_self]
  have hcT : Φ.symm (T 1) • c = ((-u : ℤˣ) : ℤ) • c := by
    have h₁ := hι₂ (map_constants_mulVec hl.cycle)
    have h₂ : laurentEdge Φ v h *ᵥ (constants Φ ∘ p₀) =
        constants Φ ∘ (v *ᵥ p₀) + Φ.symm (T 1) • constants Φ ∘ (h *ᵥ p₀) := by
      ext i
      simp [laurentEdge, add_mulVec, smul_mulVec, RingHom.map_mulVec, Function.comp_def]
    have h₃ : ι (constants Φ ∘ (h *ᵥ p₀)) = (u : ℤ) • c := by
      rw [← sub_eq_zero, ← map_zsmul, ← map_sub]
      refine hι₄ fun n => ?_
      rw [map_sub, map_sub, map_zsmul, map_zsmul, ← one_smul R (constants Φ ∘ (h *ᵥ p₀)), hcoef',
        hu, ← one_smul R (constants Φ ∘ (v *ᵥ p₀)), hcoef', smul_comm, sub_self]
    rw [h₂, map_add, map_smul, h₃] at h₁
    rw [Units.val_neg, neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right h₁,
      smul_comm (u : ℤ) (Φ.symm (T 1)), smul_smul (u : ℤ), ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul]
  have hcT' : Φ.symm (T (-1)) • c = ((-u : ℤˣ) : ℤ) • c := by
    have h₁ : Φ.symm (T (-1)) • Φ.symm (T 1) • c = c := by
      rw [smul_smul, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one, one_smul]
    nth_rw 2 [← h₁]
    rw [smul_comm (_ : ℤ) (Φ.symm (T (-1))), hcT, smul_smul (_ : ℤ), ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
  have hχT : χ₀ (T 1) = ((-u : ℤˣ) : ℤ) := (eval₂_T _ _ _).trans (by rw [zpow_one])
  have hχT' : χ₀ (T (-1)) = ((-u : ℤˣ) : ℤ) :=
    (eval₂_T _ _ _).trans (by rw [zpow_neg_one, Int.units_inv_eq_self])
  have hc (f : R) : f • c = χ₀ (Φ f) • c := by
    obtain ⟨f, rfl⟩ := Φ.symm.surjective f
    rw [Φ.apply_symm_apply]
    induction f using LaurentPolynomial.induction_on with
    | h_C f => exact (hcC f).trans (by rw [eval₂_C])
    | h_add hp hq => rw [map_add, add_smul, hp, hq, map_add, add_smul]
    | h_C_mul_T n f hf =>
      rw [T_add, ← mul_assoc, map_mul, mul_smul, hcT, smul_comm, hf, smul_smul,
        map_mul χ₀ _ (T 1), hχT, mul_comm]
    | h_C_mul_T_Z n f hf =>
      rw [T_sub, ← mul_assoc, map_mul, mul_smul, hcT', smul_comm, hf, smul_smul,
        map_mul χ₀ _ (T (-1)), hχT', mul_comm]
  refine ⟨χ₀.comp Φ.toRingHom, c,
    RingHom.ext fun f => (congrArg χ₀ (map_constants f)).trans (eval₂_C _ _ _),
    hmem (map_constants_mulVec hvp), hc, fun {n} hn => ?_, ?_,
    fun {z} hz => ?_, fun {f} hf n z hz hz' => ?_, fun {z} hz hz' u' hu' => ?_⟩
  · have h₀ : ι ((n : R) • constants Φ ∘ (v *ᵥ p₀)) = 0 := by
      rw [map_smul, Int.cast_smul_eq_zsmul]
      exact hn
    obtain ⟨e, he⟩ := hcoef h₀
    have h₁ : (1 + C (u : ℤ) * T 1) * e = C n := LaurentPolynomial.ext fun k =>
      sub_eq_zero.1 (hβ (by
        rw [sub_smul, ← he, hcoef', map_intCast, hχb, ← sub_smul,
          ← map_intCast (C : A →+* A[T;T⁻¹]), C_apply, C_apply]
        split <;> simp))
    have h₂ := congrArg (eval₂ (RingHom.id ℤ) (-u)) h₁
    rw [map_mul, map_add, map_mul, eval₂_C, eval₂_C, eval₂_T, zpow_one, map_one] at h₂
    simpa [← Units.val_mul] using h₂.symm
  · exact (congrArg χ₀ (map_constants a)).trans ((eval₂_C _ _ _).trans ha)
  · obtain ⟨y, hy₀, rfl⟩ := hsurj hz
    obtain ⟨m, hm⟩ := exists_coeff_eq (b := b)
      (c := fun n => a • boundaryClass D₂ (laurentCoeff Φ n y))
      (fun n => hy (by rw [← laurentCoeff_mulVec, hy₀, map_zero]))
      ((eventually_laurentCoeff_eq_zero y).mono fun n hn => by
        rw [hn, map_zero, smul_zero])
    let m' : R := Φ.symm (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom A) m)
    have h₀ : constants Φ a • ι y = m' • c := by
      rw [← sub_eq_zero, ← map_smul, ← map_smul, ← map_sub]
      refine hι₄ fun n => ?_
      rw [map_sub, map_sub, laurentCoeff_constants_smul, map_smul, hm, hcoef', Φ.apply_symm_apply,
        AddMonoidAlgebra.coeff_mapRingHom, eq_intCast (Int.castRingHom A), Int.cast_smul_eq_zsmul,
        sub_self]
    exact ⟨_, h₀.trans (hc _)⟩
  · obtain ⟨y, hy₀, rfl, hya⟩ := hrest hz hz'
    rw [← map_smul]
    refine hι₄ fun m => ?_
    have h₀ : ι (constants Φ ∘ laurentCoeff Φ m y) ∈ H :=
      hmem (map_constants_mulVec (by rw [← laurentCoeff_mulVec, hy₀, map_zero]))
    have h₁ := hf _ h₀ (by
      rw [← map_smul]
      refine hι₄ fun k => ?_
      rw [hcoef', map_constants, C_apply]
      split
      · exact hya m
      · exact zero_smul _ _)
    rw [← map_smul] at h₁
    have h₂ := hzero h₁ (fun k => by rw [hcoef', smul_comm, hya, smul_zero]) n
    rwa [hcoef', ← map_smul, ← laurentCoeff_constants_smul] at h₂
  · obtain ⟨y, hy₀, rfl, hya⟩ := hrest hz hz'
    rw [← sub_eq_zero, ← map_smul, ← map_zsmul, ← map_sub] at hu'
    have h₀ (n : ℤ) : boundaryClass D₂ (laurentCoeff Φ (n - 1) y) =
        (u' : ℤ) • boundaryClass D₂ (laurentCoeff Φ n y) := by
      have h₁ := hzero hu' (fun k => by
        rw [map_sub, map_sub, smul_sub, map_zsmul, map_zsmul, smul_comm, hya, smul_zero,
          laurentCoeff_var_smul, hya, sub_zero]) n
      rwa [map_sub, map_sub, map_zsmul, map_zsmul, laurentCoeff_var_smul, sub_eq_zero] at h₁
    obtain ⟨m, hm⟩ := (eventually_laurentCoeff_eq_zero (Φ := Φ) y).exists
    refine hι₄ fun n => Int.inductionOn' n m (by rw [hm, map_zero]) (fun k _ hk => ?_)
      fun k _ hk => by rw [h₀, hk, smul_zero]
    have h₁ := congrArg ((u' : ℤ) • ·) (h₀ (k + 1))
    simp only [add_sub_cancel_right, hk, smul_zero, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul] at h₁
    exact h₁.symm

end FloerTheory.TwistedInfinity

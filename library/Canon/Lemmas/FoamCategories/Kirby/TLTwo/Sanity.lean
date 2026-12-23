/-
Tests of the rings that are Temperley–Lieb algebras.
-/
import Canon.Lemmas.FoamCategories.Kirby.TLTwo
import Canon.Lemmas.FoamCategories.Kirby.TLTwo.Relations
import Canon.TemperleyLieb.Presented.Sanity
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of `FoamCat.Kirby.TLTwo`

The presented algebra over any commutative ring and the algebra of diagrams have the property, with
their generators.  A ring has it if it is isomorphic to the presented algebra over any commutative
ring; for the complex numbers these are the algebras of the source.

On one strand the algebras are the commutative rings.  On two strands a pair of rational numbers is
a generator of `ℚ × ℚ` exactly if one of them is the loop value and the other zero, and the integers
are no algebra at all, although `β` satisfies the relation.  Two matrices with the relations of
three strands do not make the ring of matrices an algebra, since further relations hold there.  The
algebra on three strands is none on two strands with the first of its generators.

Reflecting the strands reverses the generators, and changing their signs changes the sign of the
loop value.
-/

namespace FoamCat.Kirby.TLTwoTests

open TemperleyLiebB

universe u

/-- **Any scalars**: a ring with chosen elements is a Temperley–Lieb algebra exactly if it is
isomorphic to the presented algebra over some commutative ring, its scalars. -/
theorem tlTwo_iff_exists_algebra {A : Type u} [Ring A] {n : ℕ} (e : Fin n → A)
    (β : Subring.center A) :
    TLTwo e β ↔ ∃ (k : Type u) (_ : CommRing k) (_ : Algebra k A) (b : k)
      (φ : PresentedTL k b (n + 1) ≃ₐ[k] A), algebraMap k A b = β ∧
        ∀ i : Fin n, φ (PresentedTL.gen k b (n + 1) i) = e i := by
  constructor
  · rintro ⟨R, b, φ, rfl, hφ⟩
    exact ⟨R, inferInstance, inferInstance, b, φ, rfl, hφ⟩
  · rintro ⟨k, _, _, b, φ, hb, hφ⟩
    exact .of_algEquiv φ hφ hb.symm

section Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}

/-- A scalar of an algebra as an element of its centre. -/
def scalar (β : R) : Subring.center A :=
  ⟨algebraMap R A β, Subring.mem_center_iff.2 fun x => (Algebra.commutes β x).symm⟩

/-- The presented algebra with its generators. -/
theorem tlTwo_gen (β : R) (n : ℕ) :
    TLTwo (fun i : Fin n => PresentedTL.gen R β (n + 1) i) (scalar β) :=
  .of_algEquiv .refl (fun _ => rfl) rfl

/-- The algebra of diagrams, with the diagrams that join two neighbouring points on either side. -/
theorem tlTwo_diagrams (β : R) (n : ℕ) :
    TLTwo (fun i : Fin n => TL.gen R β (i : ℕ) (Nat.succ_lt_succ i.2)) (scalar β) := by
  obtain ⟨φ, hφ⟩ := PresentedSanity.exists_algEquiv_diagram R β (n + 1)
  exact .of_algEquiv φ hφ rfl

end Algebra

/-- **The defining relations** hold between the generators. -/
theorem relations {A : Type*} [Ring A] {n : ℕ} {e : Fin n → A} {β : Subring.center A}
    (he : TLTwo e β) (i j : Fin n) : e i * e i = β * e i ∧
      ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → e i * e j * e i = e i) ∧
        ((i : ℕ) + 1 < j → e i * e j = e j * e i) :=
  ⟨he.mul_self i, he.zigzag i j, he.comm i j⟩

/-- The generator on two strands is neither zero nor the loop value. -/
theorem ne_zero_and_ne_loop {A : Type} [Ring A] [Nontrivial A] {c : A} {β : Subring.center A}
    (h : TLTwo ![c] β) : c ≠ 0 ∧ c ≠ β := by
  obtain ⟨R, b, φ, rfl, hφ⟩ := h
  have hc : φ (PresentedTL.gen R b 2 0) = c := hφ 0
  obtain ⟨p, -, hp⟩ := PresentedSanity.existsUnique_eq_smul_one_add_smul_gen
    (PresentedTL.gen R b 2 0)
  have h1 := hp (0, 1) (by simp)
  constructor
  · rintro rfl
    have h2 := hp (0, 0) (by simpa using hc)
    exact one_ne_zero (congrArg Prod.snd (h1.trans h2.symm))
  · intro e
    have h2 := hp (b, 0) (by
      apply φ.injective
      rw [hc, e]
      simp [Algebra.smul_def]
      rfl)
    exact one_ne_zero (congrArg Prod.snd (h1.trans h2.symm))

/-- The integers are no Temperley–Lieb algebra on two strands, although the integer `β` satisfies
the relation of a generator. -/
theorem not_tlTwo_int (c β : ℤ) : ¬ TLTwo ![c] (scalar β) := fun h =>
  (mul_eq_mul_right_iff.1 (h.mul_self 0)).elim (ne_zero_and_ne_loop h).2 (ne_zero_and_ne_loop h).1

/-- **Two strands.**  Pairs of rational numbers are the algebra on two strands exactly for a loop
value that is not zero, and then its generator has the loop value in one place and zero in the
other. -/
theorem tlTwo_two_strands_iff (c : ℚ × ℚ) (β : ℚ) :
    TLTwo ![c] (scalar β) ↔ β ≠ 0 ∧ (c = (β, 0) ∨ c = (0, β)) := by
  constructor
  · intro h
    have h1 : c * c = (β, β) * c := h.mul_self 0
    obtain ⟨h2, h3⟩ := ne_zero_and_ne_loop h
    have h3 : c ≠ (β, β) := h3
    obtain ⟨a, b⟩ := c
    simp only [Prod.mk_mul_mk, Prod.mk.injEq, mul_eq_mul_right_iff, ne_eq, Prod.mk_eq_zero] at *
    grind
  · rintro ⟨hβ, h⟩
    obtain ⟨f, hf⟩ := PresentedTL.exists_algHom (k := ℚ) (τ := β) (n := 2) (fun _ => c)
      (fun _ => by rcases h with rfl | rfl <;> simp) (fun i j h => by omega) (fun i j h => by omega)
    have hx (a b : ℚ) : f (a • 1 + b • PresentedTL.gen ℚ β 2 0) = a • 1 + b • c := by
      rw [map_add, map_smul, map_smul, map_one, hf]
    refine .of_algEquiv (.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun x h0 => ?_, ?_⟩)
      (fun i => (hf i).trans (congrArg ![c] (Subsingleton.elim (0 : Fin 1) i))) rfl
    · obtain ⟨⟨a, b⟩, rfl, -⟩ := PresentedSanity.existsUnique_eq_smul_one_add_smul_gen x
      rw [hx] at h0
      have h1 : a = 0 ∧ b = 0 := by
        rcases h with rfl | rfl <;> simp [Prod.ext_iff] at h0 <;> grind
      simp [h1]
    · rintro ⟨u, v⟩
      rcases h with rfl | rfl
      · exact ⟨v • 1 + ((u - v) / β) • PresentedTL.gen ℚ β 2 0, by
          rw [hx]
          ext <;> simp [hβ]⟩
      · exact ⟨u • 1 + ((v - u) / β) • PresentedTL.gen ℚ β 2 0, by
          rw [hx]
          ext <;> simp [hβ]⟩

/-- **The loop value is two** if none is given: the generators are then the pairs of `2` and
zero. -/
theorem tlTwo_default_iff (c : ℚ × ℚ) : TLTwo ![c] ↔ c = (2, 0) ∨ c = (0, 2) := by
  have h := tlTwo_two_strands_iff c 2
  rw [show (scalar (2 : ℚ) : Subring.center (ℚ × ℚ)) = 2 from Subtype.ext (map_ofNat _ 2)] at h
  rw [h, and_iff_right two_ne_zero]

/-- The first of the two generators on three strands makes their algebra no algebra on two
strands. -/
theorem not_tlTwo_first (β : ℚ) : ¬ TLTwo ![PresentedTL.gen ℚ β 3 0] (scalar β) := by
  rintro ⟨R, b, φ, -, -⟩
  refine PresentedSanity.gen_mul_gen_ne β (φ.symm.injective ?_)
  rw [map_mul, map_mul]
  exact PresentedSanity.mul_comm_two _ _

/-- On three strands the two generators do not commute. -/
theorem mul_ne_mul {A : Type*} [Ring A] [Nontrivial A] {e : Fin 2 → A} {β : Subring.center A}
    (he : TLTwo e β) : e 0 * e 1 ≠ e 1 * e 0 := by
  obtain ⟨R, b, φ, -, hφ⟩ := he
  rw [← hφ 0, ← hφ 1, ← map_mul, ← map_mul]
  exact fun h => PresentedSanity.gen_mul_gen_ne b (φ.injective h)

/-- Two matrices have the relations of three strands, and the ring of matrices is not the algebra:
it has no homomorphism to a commutative ring. -/
theorem not_tlTwo_matrices (β : ℚ) :
    let e : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![!![β, 1; 0, 0], !![0, 0; 1, β]]
    (∀ i, e i * e i = β • e i) ∧ e 0 * e 1 * e 0 = e 0 ∧ e 1 * e 0 * e 1 = e 1 ∧
      ¬ TLTwo e (scalar β) := by
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · ext a c
    fin_cases i <;> fin_cases a <;> fin_cases c <;> simp
  · ext a c
    fin_cases a <;> fin_cases c <;> simp
  · ext a c
    fin_cases a <;> fin_cases c <;> simp
  · rintro ⟨R, b, φ, -, -⟩
    obtain ⟨ε, -⟩ := PresentedTL.exists_algHom (k := R) (τ := b) (n := 3) (fun _ => (0 : R))
      (by simp) (by simp) (by simp)
    let ψ : Matrix (Fin 2) (Fin 2) ℚ →+* R := (ε.comp φ.symm.toAlgHom : _ →+* R)
    have h : ψ ((!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]) ^ 2) = 0 := by
      rw [map_pow, map_sub, map_mul, map_mul, mul_comm, sub_self, zero_pow two_ne_zero]
    have h1 : (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]) ^ 2 =
        (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      ext a c
      fin_cases a <;> fin_cases c <;> simp [sq]
    rw [h1, map_one] at h
    exact one_ne_zero h

/-- Reflecting the strands reverses the generators. -/
theorem tlTwo_rev {A : Type*} [Ring A] {n : ℕ} {e : Fin n → A} {β : Subring.center A}
    (he : TLTwo e β) : TLTwo (fun i => e i.rev) β := by
  obtain ⟨R, b, φ, rfl, hφ⟩ := he
  obtain ⟨f, hf⟩ := PresentedTL.exists_algHom (k := R) (τ := b) (n := n + 1)
    (fun i : Fin n => PresentedTL.gen R b (n + 1) i.rev) (fun i => PresentedTL.gen_mul_self _)
    (fun i j h => PresentedTL.gen_mul_gen_mul_gen _ _ (by simp only [Fin.val_rev]; omega))
    (fun i j h => (PresentedTL.gen_mul_gen_comm _ _ (by simp only [Fin.val_rev]; omega)).symm)
  have h : f.comp f = .id R _ := PresentedTL.algHom_ext fun i => by
    rw [AlgHom.comp_apply, hf, hf, Fin.rev_rev, AlgHom.id_apply]
  exact ⟨R, b, (AlgEquiv.ofAlgHom f f h h).trans φ, rfl, fun i => (congrArg φ (hf i)).trans (hφ _)⟩

/-- Changing all signs changes the sign of the loop value. -/
theorem tlTwo_neg {A : Type*} [Ring A] {n : ℕ} {e : Fin n → A} {β : Subring.center A}
    (he : TLTwo e β) : TLTwo (fun i => -e i) (-β) := by
  obtain ⟨R, b, φ, rfl, hφ⟩ := he
  have key (b b' : R) (h : b' = -b) : ∃ f : PresentedTL R b' (n + 1) →ₐ[R] PresentedTL R b (n + 1),
      ∀ i, f (PresentedTL.gen R b' (n + 1) i) = -PresentedTL.gen R b (n + 1) i :=
    PresentedTL.exists_algHom _ (fun i => by rw [neg_mul_neg, PresentedTL.gen_mul_self, h, smul_neg,
        neg_smul, neg_neg])
      (fun i j h => by rw [neg_mul_neg, mul_neg, PresentedTL.gen_mul_gen_mul_gen i j h])
      (fun i j h => by rw [neg_mul_neg, neg_mul_neg, PresentedTL.gen_mul_gen_comm i j h])
  obtain ⟨f, hf⟩ := key b (-b) rfl
  obtain ⟨g, hg⟩ := key (-b) b (neg_neg b).symm
  have h₁ : f.comp g = .id R _ := PresentedTL.algHom_ext fun i => by
    rw [AlgHom.comp_apply, hg, map_neg, hf, neg_neg, AlgHom.id_apply]
  have h₂ : g.comp f = .id R _ := PresentedTL.algHom_ext fun i => by
    rw [AlgHom.comp_apply, hf, map_neg, hg, neg_neg, AlgHom.id_apply]
  exact ⟨R, -b, (AlgEquiv.ofAlgHom f g h₁ h₂).trans φ, rfl, fun i => by
    rw [AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply, hf, map_neg, hφ]⟩

/-- On one strand there is no generator: the commutative rings are the algebras. -/
theorem tlTwo_one_strand_iff {A : Type} [Ring A] (e : Fin 0 → A) (β : Subring.center A) :
    TLTwo e β ↔ ∀ x y : A, x * y = y * x := by
  constructor
  · rintro ⟨R, b, φ, -, -⟩ x y
    obtain ⟨r, hr⟩ := (PresentedSanity.bijective_algebraMap_of_le_one R b le_rfl).2 (φ.symm x)
    rw [← φ.apply_symm_apply x, ← hr, φ.commutes, Algebra.commutes]
  · intro h
    let : CommRing A := { ‹Ring A› with mul_comm := h }
    let φ : PresentedTL A (β : A) 1 ≃ₐ[A] A := (AlgEquiv.ofBijective (Algebra.ofId A _)
      (PresentedSanity.bijective_algebraMap_of_le_one A (β : A) le_rfl)).symm
    exact .of_algEquiv φ (fun i => i.elim0) rfl

end FoamCat.Kirby.TLTwoTests

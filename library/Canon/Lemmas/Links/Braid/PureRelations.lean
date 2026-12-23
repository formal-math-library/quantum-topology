/-
The pure braid group is presented by the relations between the braids `A i j`.
-/
import Canon.Published.Braid.PureRelations
import Canon.Lemmas.Braid.PureGenerators
import Mathlib.Data.Fin.VecNotation

/-!
# The relations between the braids `A i j` present the pure braid group

The braids `A i j`, `i < j`, satisfy the relations `Published.Braid.PureBraidRelations`, and every
family of elements of a group that satisfies them is the image of the braids `A i j` under one
homomorphism from the pure braid group.  The proof combs the last strand: the pure braid group on
`n + 1` strands is the semidirect product of the free group on the braids `A k n` and the pure
braid group on `n` strands, and the relations with last strand `n` are Artin's action.

## Main results

* `Published.Braid.pureBraidRelations_A`: the braids `A i j` satisfy the relations.
* `Published.Braid.PureBraidRelations.exists_hom`: the universal property.
* `Published.Braid.pureBraidRelations_iff`: a family satisfies the relations exactly when it is
  the image of the braids `A i j` under a homomorphism.
* `Published.Braid.pureBraidRelations_threeStrands`: on three strands any two elements `a` and `b`,
  together with `(a b)⁻¹`, satisfy the relations.
-/

namespace Published.Braid

open _root_.Braid _root_.Braid.PureBraidGroup

variable {G : Type*} [Group G] {n : ℕ}

/-- The braids `A i j` satisfy the defining relations of the pure braid group. -/
theorem pureBraidRelations_A (n : ℕ) : PureBraidRelations (PureBraidGroup.A (n := n)) where
  of_lt := inv_mul_A_mul_of_lt
  of_nested := inv_mul_A_mul_of_nested
  of_eq_right := inv_mul_A_right_mul
  of_eq_left := inv_mul_A_left_mul
  of_between := inv_mul_A_mid_mul

/-- The braids `A i j` satisfy the relations in the pure braid group itself. -/
theorem pureBraidRelations_mk_A (n : ℕ) :
    PureBraidRelations fun i j : Fin n => (⟨A i j, A_mem i j⟩ : ↥(PureBraidGroup n)) where
  of_lt h1 h2 h3 := Subtype.ext (inv_mul_A_mul_of_lt h1 h2 h3)
  of_nested h1 h2 h3 := Subtype.ext (inv_mul_A_mul_of_nested h1 h2 h3)
  of_eq_right h1 h2 := Subtype.ext (inv_mul_A_right_mul h1 h2)
  of_eq_left h1 h2 := Subtype.ext (inv_mul_A_left_mul h1 h2)
  of_between h1 h2 h3 := Subtype.ext (inv_mul_A_mid_mul h1 h2 h3)

/-- The relations only see the elements `x i j` with `i < j`. -/
theorem PureBraidRelations.congr {x y : Fin n → Fin n → G} (h : PureBraidRelations x)
    (hxy : ∀ i j, i < j → x i j = y i j) : PureBraidRelations y where
  of_lt h1 h2 h3 := by
    simpa only [hxy _ _ h1, hxy _ _ h3] using h.of_lt h1 h2 h3
  of_nested h1 h2 h3 := by
    simpa only [hxy _ _ h2, hxy _ _ (h1.trans (h2.trans h3))] using h.of_nested h1 h2 h3
  of_eq_right h1 h2 := by
    simpa only [hxy _ _ h1, hxy _ _ h2, hxy _ _ (h1.trans h2)] using h.of_eq_right h1 h2
  of_eq_left h1 h2 := by
    simpa only [hxy _ _ h1, hxy _ _ h2, hxy _ _ (h1.trans h2)] using h.of_eq_left h1 h2
  of_between h1 h2 h3 := by
    simpa only [hxy _ _ (h1.trans h2), hxy _ _ h3, hxy _ _ (h2.trans h3),
      hxy _ _ (h1.trans (h2.trans h3))] using h.of_between h1 h2 h3

/-- The relations are preserved by homomorphisms. -/
theorem PureBraidRelations.map {H : Type*} [Group H] {x : Fin n → Fin n → G}
    (h : PureBraidRelations x) (f : G →* H) : PureBraidRelations fun i j => f (x i j) where
  of_lt h1 h2 h3 := by simpa using congrArg f (h.of_lt h1 h2 h3)
  of_nested h1 h2 h3 := by simpa using congrArg f (h.of_nested h1 h2 h3)
  of_eq_right h1 h2 := by simpa using congrArg f (h.of_eq_right h1 h2)
  of_eq_left h1 h2 := by simpa using congrArg f (h.of_eq_left h1 h2)
  of_between h1 h2 h3 := by simpa using congrArg f (h.of_between h1 h2 h3)

/-- The elements of the first `n` of `n + 1` strands satisfy the relations. -/
theorem PureBraidRelations.castSucc {x : Fin (n + 1) → Fin (n + 1) → G}
    (h : PureBraidRelations x) : PureBraidRelations fun i j : Fin n => x i.castSucc j.castSucc where
  of_lt h1 h2 h3 := h.of_lt h1 h2 h3
  of_nested h1 h2 h3 := h.of_nested h1 h2 h3
  of_eq_right h1 h2 := h.of_eq_right h1 h2
  of_eq_left h1 h2 := h.of_eq_left h1 h2
  of_between h1 h2 h3 := h.of_between h1 h2 h3

/-- In a commutative group every family satisfies the relations. -/
theorem pureBraidRelations_of_comm {H : Type*} [CommGroup H] (x : Fin n → Fin n → H) :
    PureBraidRelations x where
  of_lt _ _ _ := inv_mul_cancel_comm _ _
  of_nested _ _ _ := inv_mul_cancel_comm _ _
  of_eq_right _ _ := (inv_mul_cancel_comm _ _).trans (mul_inv_cancel_comm _ _).symm
  of_eq_left _ _ := (inv_mul_cancel_comm _ _).trans (mul_inv_cancel_comm _ _).symm
  of_between _ _ _ := (inv_mul_cancel_comm _ _).trans (mul_inv_cancel_comm _ _).symm

/-- The family for three strands with `a` and `b` at the pairs `{0, 2}` and `{1, 2}`, and `(a b)⁻¹`
at the pair `{0, 1}`. -/
def threeStrands (a b : G) : Fin 3 → Fin 3 → G :=
  ![![1, (a * b)⁻¹, a], ![(a * b)⁻¹, 1, b], ![a, b, 1]]

/-- The relations of three strands hold for any two elements `a` and `b`, with `(a b)⁻¹`. -/
theorem pureBraidRelations_threeStrands (a b : G) : PureBraidRelations (threeStrands a b) where
  of_lt {r s i j} h1 h2 h3 := by omega
  of_nested {r s i j} h1 h2 h3 := by omega
  of_eq_right {r s j} h1 h2 := by
    obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ s = 1 ∧ j = 2 := by omega
    simp [threeStrands]
  of_eq_left {r s j} h1 h2 := by
    obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ s = 1 ∧ j = 2 := by omega
    simp [threeStrands]
  of_between {r s i j} h1 h2 h3 := by omega

/-- The elements `x k n` with last strand `n`, as a homomorphism of the free group. -/
def lastRow (x : Fin (n + 1) → Fin (n + 1) → G) : FreeGroup (Fin n) →* G :=
  FreeGroup.lift fun k => x k.castSucc (Fin.last n)

/-- The homomorphism `lastRow x` sends the letter `k` to `x k n`. -/
@[simp]
theorem lastRow_of (x : Fin (n + 1) → Fin (n + 1) → G) (k : Fin n) :
    lastRow x (FreeGroup.of k) = x k.castSucc (Fin.last n) :=
  FreeGroup.lift_apply_of

/-- The relations with last strand `n` say that the conjugation by the inverse of `x r s` is
Artin's action of the inverse of `A r s`. -/
theorem PureBraidRelations.conj_lastRow {x : Fin (n + 1) → Fin (n + 1) → G}
    (h : PureBraidRelations x) {r s : Fin n} (hrs : r < s) (w : FreeGroup (Fin n)) :
    (x r.castSucc s.castSucc)⁻¹ * lastRow x w * x r.castSucc s.castSucc =
      lastRow x (BraidGroup.artin n (A r s)⁻¹ w) := by
  have hrs' : r.castSucc < s.castSucc := hrs
  have hs := Fin.castSucc_lt_last s
  have key : (MulAut.conj (x r.castSucc s.castSucc)⁻¹).toMonoidHom.comp (lastRow x) =
      (lastRow x).comp (BraidGroup.artin n (A r s)⁻¹).toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      lastRow_of]
    rcases lt_trichotomy i r with hir | rfl | hri
    · rw [artin_A_inv_of_lt_or_lt hrs (Or.inl hir), lastRow_of]
      exact h.of_nested hir hrs' hs
    · rw [artin_A_inv_left hrs, h.of_eq_left hrs' hs]
      simp
    rcases lt_trichotomy i s with his | rfl | hsi
    · rw [artin_A_inv_mid hri his, h.of_between hri his hs]
      simp
    · rw [artin_A_inv_right hrs, h.of_eq_right hrs' hs]
      simp
    · rw [artin_A_inv_of_lt_or_lt hrs (Or.inr hsi), lastRow_of]
      exact h.of_lt hrs' hsi (Fin.castSucc_lt_last i)
  have h1 := DFunLike.congr_fun key w
  simpa using h1

/-- **The relations present the pure braid group.**  Every family of elements of a group that
satisfies the relations is the image of the braids `A i j` under a homomorphism from the pure
braid group. -/
theorem PureBraidRelations.exists_hom : ∀ {n : ℕ} {x : Fin n → Fin n → G},
    PureBraidRelations x → ∃ φ : ↥(PureBraidGroup n) →* G,
      ∀ i j, i < j → φ ⟨A i j, A_mem i j⟩ = x i j
  | 0, _, _ => ⟨1, fun i => i.elim0⟩
  | n + 1, x, h => by
    obtain ⟨ψ, hψ⟩ := PureBraidRelations.exists_hom h.castSucc
    have hact : ∀ β ∈ Subgroup.closure {y : BraidGroup n | ∃ s t : Fin n, s < t ∧ y = A s t},
        ∀ (hβ : β ∈ PureBraidGroup n) (w : FreeGroup (Fin n)),
          lastRow x (BraidGroup.artin n β w) = ψ ⟨β, hβ⟩ * lastRow x w * (ψ ⟨β, hβ⟩)⁻¹ := by
      intro β hβ
      induction hβ using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨r, s, hrs, rfl⟩ := hy
        intro hβ w
        have h1 := h.conj_lastRow hrs (BraidGroup.artin n (A r s) w)
        rw [map_inv, MulAut.inv_apply_self] at h1
        rw [show (⟨A r s, hβ⟩ : ↥(PureBraidGroup n)) = ⟨A r s, A_mem r s⟩ from rfl, hψ r s hrs,
          ← h1]
        group
      | one =>
        intro hβ w
        rw [show (⟨1, hβ⟩ : ↥(PureBraidGroup n)) = 1 from rfl]
        simp
      | mul a b ha hb iha ihb =>
        intro hβ w
        have ha' : a ∈ PureBraidGroup n := closure_A_of_lt n ▸ ha
        have hb' : b ∈ PureBraidGroup n := closure_A_of_lt n ▸ hb
        rw [show (⟨a * b, hβ⟩ : ↥(PureBraidGroup n)) = ⟨a, ha'⟩ * ⟨b, hb'⟩ from rfl, map_mul,
          map_mul, MulAut.mul_apply, iha ha', ihb hb']
        group
      | inv a ha iha =>
        intro hβ w
        have ha' : a ∈ PureBraidGroup n := closure_A_of_lt n ▸ ha
        have h1 := iha ha' (BraidGroup.artin n a⁻¹ w)
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h1
        rw [show (⟨a⁻¹, hβ⟩ : ↥(PureBraidGroup n)) = ⟨a, ha'⟩⁻¹ from rfl, map_inv ψ, h1]
        group
    refine ⟨(SemidirectProduct.lift (lastRow x) ψ fun p => ?_).comp (combing n).toMonoidHom,
      fun i j hij => ?_⟩
    · refine MonoidHom.ext fun w => ?_
      have h1 := hact p (by rw [closure_A_of_lt]; exact p.2) p.2 w
      simpa [pureArtin_apply] using h1
    · obtain ⟨i, rfl⟩ := exists_castSucc_eq_of_lt hij
      induction j using Fin.lastCases with
      | last =>
        have h1 : (⟨A i.castSucc (Fin.last n), A_mem _ _⟩ : ↥(PureBraidGroup (n + 1))) =
            (combing n).symm (SemidirectProduct.inl (FreeGroup.of i)) :=
          Subtype.ext (combing_symm_inl_of n i).symm
        rw [h1]
        simp
      | cast j =>
        have h1 : (⟨A i.castSucc j.castSucc, A_mem _ _⟩ : ↥(PureBraidGroup (n + 1))) =
            (combing n).symm (SemidirectProduct.inr ⟨A i j, A_mem i j⟩) :=
          Subtype.ext (by rw [combing_symm_inr, Combing.inclSucc_A])
        rw [h1]
        simpa using hψ i j hij

/-- A family of elements of a group satisfies the relations exactly when it is the image of the
braids `A i j` under a homomorphism from the pure braid group. -/
theorem pureBraidRelations_iff {x : Fin n → Fin n → G} :
    PureBraidRelations x ↔ ∃ φ : ↥(PureBraidGroup n) →* G,
      ∀ i j, i < j → φ ⟨A i j, A_mem i j⟩ = x i j := by
  refine ⟨PureBraidRelations.exists_hom, ?_⟩
  rintro ⟨φ, hφ⟩
  exact (pureBraidRelations_mk_A n).map φ |>.congr hφ

end Published.Braid

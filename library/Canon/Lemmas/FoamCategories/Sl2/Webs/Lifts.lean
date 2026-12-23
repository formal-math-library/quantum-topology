/-
Webs with heights that are congruent modulo two.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.Movies
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LocalSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickLiftWeights

/-!
# Heights modulo two

Raising a brick by `2` is a membrane labelled `2`.  If both webs have labels at most `2`, it is an
isomorphism.  So webs whose heights are congruent modulo `2` are isomorphic, in the set of bricks
at which they differ.

* `FoamCat.Sl2.webIso_lift`: one brick.
* `FoamCat.Sl2.webIso_of_modEq`: **congruent heights.**
-/

open GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {R : Set (ℤ × ℤ)}
  {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- A family over the raised height is the lift of each family from which it is reached. -/
theorem eq_liftEquiv_iff (hp : IsLow H p) (hb : IsBounded 2 H) (b : HeightFamily H 2)
    (a : HeightFamily (H + single p ((2 : ℕ) : ℤ)) 2) : a = liftEquiv hp hb b ↔
      ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then 1 else 0) := by
  constructor
  · rintro rfl x
    simp [liftEquiv]
  · intro h
    have hs : a.1 0 p + a.1 1 p = b.1 0 p + b.1 1 p + 2 := by
      have h₁ := a.2.sum_apply p
      have h₂ := b.2.sum_apply p
      simp only [Fin.sum_univ_two, Finsupp.add_apply, Finsupp.single_eq_same] at h₁ h₂
      push_cast at h₁
      omega
    have h₀ := congrArg (fun g : ℤ × ℤ →₀ ℤ => g p) (h 0)
    have h₁ := congrArg (fun g : ℤ × ℤ →₀ ℤ => g p) (h 1)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h₀ h₁
    have key : ∀ x, a.1 x p ≠ b.1 x p := by
      intro x
      fin_cases x
      · intro e
        change a.1 0 p = b.1 0 p at e
        split_ifs at h₁ <;> omega
      · intro e
        change a.1 1 p = b.1 1 p at e
        split_ifs at h₀ <;> omega
    refine Subtype.ext (funext fun x => ?_)
    rw [h x, if_pos (key x)]
    rfl

/-- A step back is a step. -/
theorem step_symm_iff (b a : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (ε : ℤ) :
    b = a + single p (if b p ≠ a p then -ε else 0) ↔
      a = b + single p (if a p ≠ b p then ε else 0) := by
  by_cases h : a p = b p
  · simp [h, eq_comm]
  · rw [if_pos (Ne.symm h), if_pos h, Finsupp.single_neg]
    constructor <;> intro e
    · rw [e]; abel
    · rw [e]; abel

/-- **A membrane that leads from each family to one family** is an isomorphism, if it is labelled
`2`, or it is labelled `1` and two lines labelled `1` reach its brick. -/
theorem webIso_of_equiv (hφ : φ (X 0) ≠ φ (X 1)) {m : ℤ}
    (hm : m = 2 ∨ m = 1 ∧ (Finset.univ.filter fun k : Fin 6 =>
      Odd (H (hexNeighbour p k) - H (hexNeighbour p (k - 1)))).card = 2)
    (hF : stepMatrix φ p 1 H (H + single p m) ∈ movieHom φ R H (H + single p m) 0)
    (hG : stepMatrix φ p (-1) (H + single p m) H ∈ movieHom φ R (H + single p m) H 0)
    (e : HeightFamily H 2 ≃ HeightFamily (H + single p m) 2) (he : ∀ b a, a = e b ↔
      ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then 1 else 0)) :
    WebIso φ R H (H + single p m) := by
  classical
  obtain ⟨ε, hε⟩ := exists_back_weight hm
  have hF' : ∀ b a, stepMatrix φ p 1 H (H + single p m) b a =
      if a = e b then specialValue φ (stepWeight p b.1 a.1) else 0 := fun b a =>
    if_congr (he b a).symm rfl rfl
  have hG' : ∀ a b, stepMatrix φ p (-1) (H + single p m) H a b =
      if a = e b then specialValue φ (stepWeight p a.1 b.1) else 0 := fun a b =>
    if_congr ((forall_congr' fun x => step_symm_iff (b.1 x) (a.1 x) p 1).trans (he b a).symm)
      rfl rfl
  have hw : ∀ b, specialValue φ (stepWeight p b.1 (e b).1) *
      specialValue φ (stepWeight p (e b).1 b.1) = ((ε : ℤ) : K) := fun b => by
    have hu : ∀ b a, stepWeight p b a ∈ specialisable φ := fun b a =>
      (isSpecialUnit_signedPower (injective_of_ne hφ) _ _).1
    rw [← specialValue_mul (hu _ _) (hu _ _), hε b _ ((he b _).1 rfl)]
    simpa using specialValue_algebraMap φ ((ε : ℤ) : MvPolynomial (Fin 2) ℤ)
  have hε₂ : ((ε : ℤ) : K) * ((ε : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  refine ⟨_, hF, (ε : ℤ) • _, Submodule.smul_mem _ _ hG, ?_, ?_⟩
  · ext b b'
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single (e b)]
    · rw [hF', hG', if_pos rfl, Matrix.one_apply]
      by_cases h : b = b'
      · subst h
        rw [if_pos rfl, if_pos rfl, hw, zsmul_eq_mul, hε₂]
      · rw [if_neg (fun h' => h (e.injective h')), if_neg h, mul_zero, smul_zero]
    · intro a _ ha
      rw [hF', if_neg ha, zero_mul]
    · simp
  · ext a a'
    obtain ⟨b, rfl⟩ := e.surjective a
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [hF', hG', if_pos rfl, Matrix.one_apply]
      by_cases h : e b = a'
      · subst h
        rw [if_pos rfl, if_pos rfl, mul_comm, hw, zsmul_eq_mul, hε₂]
      · rw [if_neg (fun h' => h h'.symm), if_neg h, mul_zero, smul_zero]
    · intro b' _ hb'
      rw [hG', if_neg fun h => hb' (e.injective h).symm, zero_mul]
    · simp

/-- **Raising a brick by two is an isomorphism.** -/
theorem webIso_lift (hφ : φ (X 0) ≠ φ (X 1)) (hR : p ∈ R) (hp : IsLow H p) (hb : IsBounded 2 H) :
    WebIso φ R H (H + single p ((2 : ℕ) : ℤ)) := by
  refine webIso_of_equiv hφ (Or.inl rfl) ?_ ?_ (liftEquiv hp hb) (eq_liftEquiv_iff hp hb)
  · simpa using (IsMovie.one.thick hR (Or.inl rfl) (by simp)).mem_movieHom
  · simpa using (IsMovie.one.thick hR (Or.inr rfl) (by simp [add_assoc])).mem_movieHom

/-- Webs with congruent heights, the second above the first. -/
theorem webIso_of_le (hφ : φ (X 0) ≠ φ (X 1)) (hb : IsBounded 2 H) (hb' : IsBounded 2 H')
    (hle : ∀ q, H q ≤ H' q) (hd : ∀ q, (2 : ℤ) ∣ H' q - H q) (hR : ∀ q ∉ R, H' q = H q) :
    WebIso φ R H H' := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℤ × ℤ), ∀ q ∉ S, H' q = H q :=
    ⟨(H' - H).support, fun q hq => sub_eq_zero.1 (Finsupp.notMem_support_iff.1 hq)⟩
  induction hn : ∑ q ∈ S, (H' q - H q).toNat using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases h : ∃ q, H q < H' q
    · obtain ⟨q₀, hq₀⟩ := h
      obtain ⟨q, hq, hlow⟩ := exists_isLow hb' hd hq₀
      push_cast at hq
      have hmem : ∀ {T : Set (ℤ × ℤ)}, (∀ r ∉ T, H' r = H r) → q ∈ T := fun hT => by
        by_contra hqT
        have := hT q hqT
        omega
      have hval : ∀ r, (H + single q ((2 : ℕ) : ℤ)) r = H r + if r = q then 2 else 0 := fun r => by
        simp [Finsupp.single_apply, eq_comm]
      have hoff : ∀ {T : Set (ℤ × ℤ)}, (∀ r ∉ T, H' r = H r) →
          ∀ r ∉ T, H' r = (H + single q ((2 : ℕ) : ℤ)) r := fun hT r hr => by
        rw [hval, if_neg (by rintro rfl; exact hr (hmem hT)), add_zero, hT r hr]
      refine (webIso_lift hφ (hmem hR) hlow hb).trans (ih _ ?_ (hb.add_single hlow) (fun r => ?_)
        (fun r => ?_) (hoff hR) (hoff hS) rfl)
      · rw [← hn]
        refine Finset.sum_lt_sum (fun r _ => ?_) ⟨q, hmem hS, ?_⟩
        · rw [hval]
          split_ifs <;> omega
        · rw [hval, if_pos rfl]
          omega
      · rw [hval]
        split_ifs with h
        · subst h; omega
        · simpa using hle r
      · rw [hval]
        split_ifs with h
        · have := hd r
          omega
        · simpa using hd r
    · rw [show H = H' from Finsupp.ext fun q => le_antisymm (hle q) (not_lt.1 fun h' => h ⟨q, h'⟩)]
      exact WebIso.refl H'

/-- **Webs whose heights are congruent modulo two are isomorphic** in the set of bricks at which
they differ. -/
theorem webIso_of_modEq (hφ : φ (X 0) ≠ φ (X 1)) (hb : IsBounded 2 H) (hb' : IsBounded 2 H')
    (hd : ∀ q, (2 : ℤ) ∣ H' q - H q) (hR : ∀ q ∉ R, H' q = H q) : WebIso φ R H H' := by
  have hs : ∀ q, (H ⊔ H') q = max (H q) (H' q) := fun q => Finsupp.sup_apply _ _ _
  have hbs : IsBounded 2 (H ⊔ H') := fun s => by
    have h₁ := hb s
    have h₂ := hb' s
    simp only [jump, hs] at h₁ h₂ ⊢
    omega
  refine (webIso_of_le hφ hb hbs (fun q => by simp [hs]) (fun q => ?_) fun q hq => ?_).trans
    (webIso_of_le hφ hb' hbs (fun q => by simp [hs]) (fun q => ?_) fun q hq => ?_).symm
  · have := hd q
    rw [hs]
    omega
  · rw [hs, hR q hq, max_self]
  · have := hd q
    rw [hs]
    omega
  · rw [hs, hR q hq, max_self]

end FoamCat.Sl2

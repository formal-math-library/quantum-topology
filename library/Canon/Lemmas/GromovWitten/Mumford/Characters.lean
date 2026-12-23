/-
The Chern characters of the Hodge bundle from the laws of its Chern classes.
-/
import Canon.Lemmas.GromovWitten.Mumford.Classification
import Canon.Lemmas.GromovWitten.Mumford.HodgeFamily
import Canon.Lemmas.GromovWitten.Mumford.Insertion
import Canon.Lemmas.GromovWitten.Mumford.Logarithm

/-!
# The Chern characters of the Hodge bundle

The parts of the logarithm of the total Chern class of the Hodge bundle are its Chern characters up
to factorials and signs.  By the laws of the Chern classes they are additive, so those of even
degree vanish and those of odd degree are, up to numbers, Mumford's classes.  What is used is that
the classes `κ` and `ψ` generate the cohomology of the smooth curves of large genus freely.

## Main definitions

* `GromovWitten.logClass lam i`: the part of degree `2 (i + 1)` of the logarithm of `∑ λ_j`.
* `GromovWitten.hodgeCharacter lam p`: the Chern character of degree `2 (2 p + 1)`.

## Main results

* `GromovWitten.IsHodgeFamily.isHodgeCharacter`: the laws of the Chern characters.
* `GromovWitten.IsHodgeFamily.exists_hodgeCharacter_eq_smul`: Mumford's formula up to the numbers.
* `GromovWitten.IsHodgeFamily.eq_aeval_hodgeCharacter`: the `λ_j` as polynomials in the characters.
* `GromovWitten.IsHodgeFamily.eq_of_hodgeCharacter_zero`: the first of the numbers is `1/12`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset

noncomputable section

namespace GromovWitten

section Logarithm

variable {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pullbacks respect logarithms. -/
theorem evenPullback_logSeq (f : C(X, Y)) {e : ℕ → evenRing Y} {e' : ℕ → evenRing X} (he : e 0 = 1)
    (h : ∀ j, evenPullback f (e j) = e' j) (m : ℕ) :
    evenPullback f (logSeq e m) = logSeq e' m :=
  map_logSeq (evenPullback f) he h m

/-- The logarithm of a product of even classes. -/
theorem logSeq_mul_of_even {e f h : ℕ → evenRing X} (he : e 0 = 1) (hf : f 0 = 1)
    (hh : ∀ m, (h m : ComplexCohomology X) =
      ∑ p ∈ antidiagonal m, (e p.1 : ComplexCohomology X) * f p.2) (m : ℕ) :
    logSeq h m = logSeq e m + logSeq f m :=
  logSeq_mul he hf (fun i x => Subtype.ext ((logSeq f i).2.commute x))
    (fun m => Subtype.ext (by rw [hh, AddSubmonoidClass.coe_finsetSum]; rfl)) m

end Logarithm

variable {M : ModuliIntersectionData.{1}} (lam : ∀ g n, ℕ → evenRing (M.space g n)) {g n : ℕ}

/-- The part of degree `2 (i + 1)` of the logarithm of the total Chern class, times `i + 1`. -/
def logClass (i g n : ℕ) : evenRing (M.space g n) := logSeq (lam g n) i

/-- The Chern character of degree `2 (2 p + 1)`. -/
def hodgeCharacter (p g n : ℕ) : evenRing (M.space g n) :=
  ((2 * p + 1).factorial : ℂ)⁻¹ • logClass lam (2 * p) g n

variable {lam}

namespace IsHodgeFamily

variable (H : IsHodgeFamily M lam)
include H

/-- Forgetting a point. -/
theorem evenPullback_forget_logClass (h : 2 < 2 * g + n) (i : ℕ) :
    evenPullback (M.forget h) (logClass lam i g n) = logClass lam i g (n + 1) :=
  evenPullback_logSeq (e := lam g n) _ (H.zero g n h) (H.forget g n h) i

/-- A non-separating node. -/
theorem evenPullback_glueNonsep_logClass {g' : ℕ} (h : g' + 1 = g) (hs : 2 < 2 * g' + (n + 2))
    (i : ℕ) :
    evenPullback (M.glueNonsep (n := n) h).hom (logClass lam i g n) = logClass lam i g' (n + 2) :=
  evenPullback_logSeq (e := lam g n) _ (H.zero g n (by omega)) (H.glueNonsep g n g' h hs) i

/-- A relabelling. -/
theorem evenPullback_relabel_logClass (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    evenPullback (M.relabel (g := g) σ).hom (logClass lam i g n) = logClass lam i g n :=
  evenPullback_logSeq (e := lam g n) _ (H.zero g n h) (H.relabel g n h σ) i

/-- A separating node. -/
theorem evenPullback_labelGlue_logClass {g₁ n₁ g₂ n₂ : ℕ} (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (i : ℕ) :
    evenPullback (StableMappingClass.Recon.labelGlue M hg e) (logClass lam i g n) =
      evenFst (logClass lam i g₁ (n₁ + 1)) + evenSnd (logClass lam i g₂ (n₂ + 1)) := by
  have hgn : 2 < 2 * g + n := by have := card_labels e; omega
  have h0 : evenPullback (StableMappingClass.Recon.labelGlue M hg e) (logClass lam i g n) =
      logSeq (fun j => evenPullback (StableMappingClass.Recon.labelGlue M hg e) (lam g n j)) i :=
    evenPullback_logSeq (e := lam g n) _ (H.zero g n hgn) (fun _ => rfl) i
  have h1 : evenFst (Y := M.space g₂ (n₂ + 1)) (logClass lam i g₁ (n₁ + 1)) =
      logSeq (fun j => evenFst (lam g₁ (n₁ + 1) j)) i :=
    evenPullback_logSeq (e := lam g₁ (n₁ + 1)) _ (H.zero g₁ _ h₁) (fun _ => rfl) i
  have h2 : evenSnd (X := M.space g₁ (n₁ + 1)) (logClass lam i g₂ (n₂ + 1)) =
      logSeq (fun j => evenSnd (lam g₂ (n₂ + 1) j)) i :=
    evenPullback_logSeq (e := lam g₂ (n₂ + 1)) _ (H.zero g₂ _ h₂) (fun _ => rfl) i
  have e₁ : evenFst (Y := M.space g₂ (n₂ + 1)) (lam g₁ (n₁ + 1) 0) = 1 := by
    rw [H.zero g₁ _ h₁, map_one]
  have e₂ : evenSnd (X := M.space g₁ (n₁ + 1)) (lam g₂ (n₂ + 1) 0) = 1 := by
    rw [H.zero g₂ _ h₂, map_one]
  rw [h0, h1, h2]
  refine logSeq_mul_of_even e₁ e₂ (fun j => ?_) i
  rw [H.labelGlue hg e h₁ h₂ j, AddSubmonoidClass.coe_finsetSum]
  rfl

/-- The logarithm is homogeneous. -/
theorem isPureDegree_logClass (h : 2 < 2 * g + n) (i : ℕ) :
    IsPureDegree (2 * (i + 1)) (logClass lam i g n : ComplexCohomology (M.space g n)) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rw [logClass, logSeq, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
  refine .sub (.smul _ (H.isPureDegree g n h (i + 1))) (.sum fun j _ => ?_)
  have := (ih j j.2).mul (H.isPureDegree g n h (i - j))
  rwa [show 2 * ((j : ℕ) + 1) + 2 * (i - j) = 2 * (i + 1) by have := j.2; omega,
    ← MulMemClass.coe_mul] at this

/-- **The parts of the logarithm are additive classes.** -/
theorem isAdditiveFamily_logClass (i : ℕ) : IsAdditiveFamily M (2 * (i + 1))
    fun g n => (logClass lam i g n : ComplexCohomology (M.space g n)) where
  isPureDegree _ _ h := H.isPureDegree_logClass h i
  relabel _ _ h σ := congrArg Subtype.val (H.evenPullback_relabel_logClass h σ i)
  glueSep _ _ _ _ _ _ h h' h₁ h₂ := by
    rw [← labelGlue_blockLabel]
    exact congrArg Subtype.val (H.evenPullback_labelGlue_logClass h (blockLabel h') h₁ h₂ i)
  glueNonsep _ _ _ h hn :=
    congrArg Subtype.val (H.evenPullback_glueNonsep_logClass h (by omega) i)

/-- **The laws of the Chern characters.** -/
theorem isHodgeCharacter (p : ℕ) : IsHodgeCharacter M (hodgeCharacter lam p) where
  forget g n h := by
    rw [hodgeCharacter, map_smul, H.evenPullback_forget_logClass h, hodgeCharacter]
  labelGlue g n g₁ n₁ g₂ n₂ hg e h₁ h₂ := by
    rw [hodgeCharacter, map_smul, H.evenPullback_labelGlue_logClass hg e h₁ h₂, smul_add,
      hodgeCharacter, hodgeCharacter, map_smul, map_smul]
  glueNonsep g n g' h hs := by
    rw [hodgeCharacter, map_smul, H.evenPullback_glueNonsep_logClass h hs, hodgeCharacter]

omit H in
/-- Pulling back along the forgetting of a point is injective. -/
theorem eq_zero_of_pullback_forget (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
    {x : ComplexCohomology (M.space g n)} (hx : ComplexCohomology.pullback (M.forget h) x = 0) :
    x = 0 := by
  refine eq_zero_of_integral_mul hM h fun c => ?_
  have hκ := isPushforward_kappaClass (j := 0) M h (exists_isPushforward_space hM h _ _ _) (x * c)
  rw [map_mul (ComplexCohomology.pullback _), hx, zero_mul, mul_zero, map_zero,
    kappaClass_zero_eq hM (psiGluingFacts_of_isDeligneMumford hM)
      (forgetFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM) h,
    smul_one_mul, map_smul, smul_eq_mul] at hκ
  refine (mul_eq_zero.1 hκ).resolve_left fun h0 => ?_
  have : (2 * g + n : ℂ) = 2 := by linear_combination h0
  have : 2 * g + n = 2 := by exact_mod_cast this
  omega

omit H in
/-- The first Chern character is the first Chern class. -/
theorem hodgeCharacter_zero : hodgeCharacter lam 0 g n = lam g n 1 := by
  have e : logClass lam 0 g n = lam g n 1 := by
    rw [logClass, logSeq, Finset.univ_eq_empty, sum_empty, sub_zero, zero_add, Nat.cast_one,
      one_smul]
  rw [hodgeCharacter, mul_zero, e, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]

omit H in
/-- **The first number in Mumford's formula**, from the integral of `λ_1` over the elliptic
curves. -/
theorem eq_of_hodgeCharacter_zero (hM : M.IsDeligneMumford) {a : ℂ}
    (ha : (lam 1 1 1 : ComplexCohomology (M.space 1 1)) = a • mumfordClass M 1 1 1)
    (h1 : M.integral 1 1 (lam 1 1 1) = 1 / 24) : a = 1 / 12 := by
  have e := FurtherTheory.integral_hodgeClass_one_one hM
  have hb : ∀ {R : Type 1} [Ring R] (x y : R), branchSum 1 x y = 1 := fun x y => by simp [branchSum]
  have hT : FurtherTheory.hodgeClass M 1 1 = (1 / 12 : ℂ) • mumfordClass M 1 1 1 := by
    rw [FurtherTheory.hodgeClass, mumfordClass, mumfordNode, FurtherTheory.nodeClass]
    simp only [sepBranchSum, loopBranchSum, hb, pow_one]
  rw [hT, map_smul, smul_eq_mul] at e
  rw [ha, map_smul, smul_eq_mul] at h1
  have h2 : M.integral 1 1 (mumfordClass M 1 1 1) = 1 / 2 := by linear_combination 12 * e
  rw [h2] at h1
  linear_combination 2 * h1

variable (hM : M.IsDeligneMumford) (hfree : HasFreeClasses M)
include hM hfree

/-- **The even Chern characters vanish.** -/
theorem logClass_eq_zero_of_odd {i : ℕ} (hi : Odd i) (h : 2 < 2 * g + n) :
    logClass lam i g n = 0 := by
  have key : ∀ n, 1 ≤ n → 2 < 2 * g + n → logClass lam i g n = 0 := fun n hn h => Subtype.ext <|
    (H.isAdditiveFamily_logClass i).eq_zero_of_even hM hfree (by simpa [Nat.even_add_one] using hi)
      (Nat.succ_ne_zero i)
      (fun g h => congrArg Subtype.val (H.evenPullback_forget_logClass h i)) hn h
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · refine Subtype.ext (eq_zero_of_pullback_forget hM h ?_)
    rw [← coe_evenPullback, H.evenPullback_forget_logClass h, key 1 le_rfl (by omega)]
    rfl
  · exact key n hn h

/-- **The odd Chern characters are multiples of Mumford's classes.** -/
theorem exists_hodgeCharacter_eq_smul (p : ℕ) : ∃ a : ℂ, ∀ g n, 1 ≤ n → 2 < 2 * g + n →
    (hodgeCharacter lam p g n : ComplexCohomology (M.space g n)) =
      a • mumfordClass M (2 * p + 1) g n := by
  obtain ⟨a, ha⟩ := (H.isAdditiveFamily_logClass (2 * p)).exists_eq_smul_mumfordClass hM hfree
    (odd_two_mul_add_one p) fun _ h => congrArg Subtype.val (H.evenPullback_forget_logClass h _)
  refine ⟨((2 * p + 1).factorial : ℂ)⁻¹ * a, fun g n hn h => ?_⟩
  rw [mul_smul, ← ha g n hn h]
  rfl

/-- **The Chern classes are polynomials in the Chern characters of odd degree.** -/
theorem eq_aeval_hodgeCharacter (h : 2 < 2 * g + n) (j : ℕ) : lam g n j =
    MvPolynomial.aeval (fun p => hodgeCharacter lam p g n)
      (MvPolynomial.map (algebraMap ℚ ℂ) (chernClassPolynomial j)) := by
  refine eq_aeval_chernClassPolynomial (e := lam g n) (H.zero g n h) (fun p => ?_)
    (fun i hi => H.logClass_eq_zero_of_odd hM hfree hi h) j
  rw [hodgeCharacter, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
    one_smul]
  rfl

end IsHodgeFamily

end GromovWitten

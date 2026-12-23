import Canon.KnotContact.AugmentationCurve
import Canon.Lemmas.APolynomial.Basic
import Canon.Lemmas.AlgebraicSet.PlaneVanishing
import Canon.Lemmas.KnotContact.AugmentationSet

/-!
# The augmentation polynomial in two variables

At `U = V = μ = 1` the zero character augments every scaled braid, so the line `μ = -1` (in Ng's
sign) lies in the augmentation variety. A ring map carries augmented characters to augmented
characters, so the variety is stable under the automorphisms of `ℂ` and every word closing to a
knot has an augmentation polynomial in two variables.
-/

noncomputable section

namespace KnotContact

open NgDGA MvPolynomial

section Zero

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The zero character is fixed by the twist of a braid. -/
theorem zeroChar_comp_braidTwist (β : Braid.BraidGroup n) :
    (FreeAlgebra.lift R (fun _ => 0 : OffDiag (Fin n) → R)).comp
        (braidTwist R n β : Twist R (Fin n)).φ = FreeAlgebra.lift R fun _ => 0 := by
  have key : ∀ {p q : Fin n} (hpq : p ≠ q),
      (FreeAlgebra.lift R (fun _ => 0 : OffDiag (Fin n) → R)).comp (swapTwist R hpq).φ =
        FreeAlgebra.lift R fun _ => 0 := fun hpq => by
    ext x
    simp [swapTwist, swapVal, apply_ite, apply_dite]
  induction β using braid_induction with
  | h1 => simp
  | hmul a b ha hb => rw [map_mul, Units.val_mul, Twist.mul_φ, ← AlgHom.comp_assoc, ha, hb]
  | hσ i => rw [braidTwist_σ]; exact key _
  | hσ' i =>
    rw [map_inv, braidTwist, Braid.BraidGroup.lift_σ]
    exact key _

/-- At `μ = U = V = 1` the zero character augments every scaled braid. -/
theorem isAugmentablePoint_zeroChar (lam : Rˣ) (β : Braid.BraidGroup n) :
    IsAugmentablePoint lam 1 1 1 β := by
  set ε : CordAlg R (Fin n) →ₐ[R] R := FreeAlgebra.lift R fun _ => 0 with hε
  have hA : (augWeight ((1 : Rˣ) : R) (1 : Rˣ) (1 : Rˣ) n).mA.map ε = 0 := by
    rw [Weight.mA, weighted_map]
    ext i j
    simp [weighted, augWeight, hε]
  have hH : (augWeight ((1 : Rˣ) : R) (1 : Rˣ) (1 : Rˣ) n).mH.map ε = 0 := by
    rw [Weight.mH, weighted_map]
    ext i j
    simp [weighted, augWeight, hε]
  refine ⟨ε, ⟨?_, ?_, ?_⟩⟩
  · rw [Twist.mul_φ, ← AlgHom.comp_assoc, hε, zeroChar_comp_braidTwist]
    ext x
    simp [scaleTwist]
  · rw [hA, hH, Matrix.mul_zero]
  · rw [hA, hH, Matrix.zero_mul]

end Zero

section Map

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- A character followed by a ring map, as a character over the new ring. -/
def charMap (σ : R →+* S) (ε : CordAlg R (Fin n) →ₐ[R] R) : CordAlg S (Fin n) →ₐ[S] S :=
  FreeAlgebra.lift S fun p => σ (ε (FreeAlgebra.ι R p))

/-- The new character on a cord. -/
@[simp]
theorem charMap_ι (σ : R →+* S) (ε : CordAlg R (Fin n) →ₐ[R] R) (p : OffDiag (Fin n)) :
    charMap σ ε (FreeAlgebra.ι S p) = σ (ε (FreeAlgebra.ι R p)) := by
  simp [charMap]

/-- Twists of braids commute with ring maps of the coefficients. -/
theorem charMap_braidTwist (σ : R →+* S) (β : Braid.BraidGroup n) :
    ∀ ε : CordAlg R (Fin n) →ₐ[R] R,
      charMap σ (ε.comp (braidTwist R n β : Twist R (Fin n)).φ) =
          (charMap σ ε).comp (braidTwist S n β : Twist S (Fin n)).φ ∧
        (((braidTwist R n β : Twist R (Fin n)).L).map ε).map σ =
          ((braidTwist S n β : Twist S (Fin n)).L).map (charMap σ ε) ∧
        (((braidTwist R n β : Twist R (Fin n)).R').map ε).map σ =
          ((braidTwist S n β : Twist S (Fin n)).R').map (charMap σ ε) := by
  have key : ∀ {p q : Fin n} (hpq : p ≠ q) (ε : CordAlg R (Fin n) →ₐ[R] R),
      charMap σ (ε.comp (swapTwist R hpq).φ) = (charMap σ ε).comp (swapTwist S hpq).φ ∧
        ((swapTwist R hpq).L.map ε).map σ = (swapTwist S hpq).L.map (charMap σ ε) ∧
        ((swapTwist R hpq).R'.map ε).map σ = (swapTwist S hpq).R'.map (charMap σ ε) := by
    intro p q hpq ε
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [Function.comp_apply, AlgHom.comp_apply, charMap_ι, swapTwist,
        FreeAlgebra.lift_ι_apply, swapVal]
      split_ifs <;> simp
    · ext i j
      simp only [swapTwist, swapMat, Matrix.map_apply, map_sub]
      split_ifs <;> simp
    · ext i j
      simp only [swapTwist, swapMat, Matrix.map_apply, map_sub]
      split_ifs <;> simp
  induction β using braid_induction with
  | h1 =>
    intro ε
    simp only [map_one, Units.val_one, Twist.one_φ, Twist.one_L, Twist.one_R', AlgHom.comp_id,
      true_and]
    refine ⟨?_, ?_⟩ <;>
    · ext i j
      by_cases hij : i = j <;> simp [hij]
  | hmul a b ha hb =>
    intro ε
    set ε' := ε.comp (braidTwist R n a : Twist R (Fin n)).φ
    obtain ⟨a1, a2, a3⟩ := ha ε
    obtain ⟨b1, b2, b3⟩ := hb ε'
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    have hm : ∀ M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n)),
        (M.map (braidTwist R n a : Twist R (Fin n)).φ).map ε = M.map ε' := fun M => by
      ext i j
      rfl
    have hm' : ∀ M : Matrix (Fin n) (Fin n) (CordAlg S (Fin n)),
        (M.map (braidTwist S n a : Twist S (Fin n)).φ).map (charMap σ ε) =
          M.map (charMap σ ε') := fun M => by
      rw [a1]
      ext i j
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [Twist.mul_φ, Twist.mul_φ, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← a1, b1]
    · rw [Twist.mul_L, Twist.mul_L, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hm, hm', a2, b2]
    · rw [Twist.mul_R', Twist.mul_R', Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hm, hm', a3,
        b3]
  | hσ i =>
    rw [braidTwist_σ, braidTwist_σ]
    exact key _
  | hσ' i =>
    intro ε
    rw [map_inv, map_inv, braidTwist, braidTwist, Braid.BraidGroup.lift_σ,
      Braid.BraidGroup.lift_σ]
    exact key _ ε

/-- A ring map carries augmentable points to augmentable points. -/
theorem IsAugmentablePoint.map (σ : R →+* S) {lam μ U V : Rˣ} {β : Braid.BraidGroup n}
    (h : IsAugmentablePoint lam μ U V β) :
    IsAugmentablePoint (Units.map (σ : R →* S) lam) (Units.map (σ : R →* S) μ)
      (Units.map (σ : R →* S) U) (Units.map (σ : R →* S) V) β := by
  obtain ⟨ε, hε⟩ := h
  obtain ⟨h1, h2, h3⟩ := charMap_braidTwist σ β ε
  set c := longitudeScale lam μ U V β
  have hc : longitudeScale (Units.map (σ : R →* S) lam) (Units.map (σ : R →* S) μ)
      (Units.map (σ : R →* S) U) (Units.map (σ : R →* S) V) β =
      fun i => Units.map (σ : R →* S) (c i) := by
    funext i
    by_cases hi : (i : ℕ) = 0 <;> simp [c, longitudeScale, hi]
  have hA : ((augWeight (μ : R) U V n).mA.map ε).map σ =
      (augWeight (σ μ) (σ U) (σ V) n).mA.map (charMap σ ε) := by
    ext i j
    by_cases hij : i = j
    · simp [Weight.mA, weighted, augWeight, hij]
    · by_cases hlt : i < j <;> simp [Weight.mA, weighted, augWeight, hij, hlt]
  have hH : ((augWeight (μ : R) U V n).mH.map ε).map σ =
      (augWeight (σ μ) (σ U) (σ V) n).mH.map (charMap σ ε) := by
    ext i j
    by_cases hij : i = j
    · simp [Weight.mH, weighted, augWeight, hij]
    · by_cases hlt : i < j <;> simp [Weight.mH, weighted, augWeight, hij, hlt]
  have hdiag : ∀ (f : Fin n → R),
      (((Matrix.diagonal fun i => algebraMap R (CordAlg R (Fin n)) (f i)).map
        (braidTwist R n β : Twist R (Fin n)).φ).map ε).map σ =
      ((Matrix.diagonal fun i => algebraMap S (CordAlg S (Fin n)) (σ (f i))).map
        (braidTwist S n β : Twist S (Fin n)).φ).map (charMap σ ε) := fun f => by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  refine ⟨charMap σ ε, ?_, ?_, ?_⟩
  · rw [hc]
    refine FreeAlgebra.hom_ext (funext fun p => ?_)
    have h := congrArg σ (DFunLike.congr_fun hε.fix (FreeAlgebra.ι R p))
    have h' := DFunLike.congr_fun h1 (FreeAlgebra.ι S p)
    simp [scaleTwist] at h h' ⊢
    rw [← h', h]
  · have h := congrArg (fun M => M.map σ) hε.left
    simp only [Twist.mul_L, Matrix.map_mul, scaleTwist, hdiag, h2, hA, hH] at h
    simp only [hc, Twist.mul_L, Matrix.map_mul, scaleTwist]
    exact h
  · have h := congrArg (fun M => M.map σ) hε.right
    simp only [Twist.mul_R', Matrix.map_mul, scaleTwist, hdiag, h3, hA, hH] at h
    simp only [hc, Twist.mul_R', Matrix.map_mul, scaleTwist]
    simpa using h

end Map

/-- The pairs `(λ, μ)` of Ng at which the algebra with `U = V = 1` has an augmentation are
stable under the automorphisms of `ℂ`. -/
theorem comp_mem_augmentationPairs {n : ℕ} {w : List (Fin (n - 1) × Bool)} (σ : ℂ ≃+* ℂ)
    {p : Fin 2 → ℂ} (hp : ![p 0, -p 1, 1, 1] ∈ augmentationSet n w) :
    ![σ (p 0), -σ (p 1), 1, 1] ∈ augmentationSet n w := by
  rw [mem_augmentationSet_iff] at hp ⊢
  obtain ⟨hw, lam, μ, U, V, he, h⟩ := hp
  refine ⟨hw, _, _, _, _, ?_, h.map σ.toRingHom⟩
  funext i
  have hi := congrArg σ (congrFun he i)
  fin_cases i <;> simpa using hi

/-- The variety consists of the pairs at which the algebra with `U = V = 1` has an
augmentation. -/
theorem augmentationVariety_eq (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    augmentationVariety n w = {p | ![p 0, -p 1, 1, 1] ∈ augmentationSet n w} :=
  Set.ext fun _ => ⟨And.right, fun h => ⟨h.1, h⟩⟩

/-- The augmentation polynomial in terms of the curves alone: a component of dimension two is the
whole plane and leaves no curve. -/
theorem isTwoVariableAugmentationPolynomial_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {A : MvPolynomial (Fin 2) ℤ} :
    IsTwoVariableAugmentationPolynomial n w A ↔
      IsKnotWord n w ∧ ((purePart ℂ 1 (augmentationVariety n w) = ∅ ∧ A = 0) ∨
        ((purePart ℂ 1 (augmentationVariety n w)).Nonempty ∧
          (∀ d : ℤ, C d ∣ A → IsUnit d) ∧ Squarefree (map (Int.castRingHom ℂ) A) ∧
            zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) =
              purePart ℂ 1 (augmentationVariety n w))) := by
  have h : (purePart ℂ 2 (augmentationVariety n w)).Nonempty →
      purePart ℂ 1 (augmentationVariety n w) = ∅ := fun h => purePart_one_eq_empty h
  have h' : (purePart ℂ 1 (augmentationVariety n w)).Nonempty →
      purePart ℂ 2 (augmentationVariety n w) = ∅ := fun h₁ =>
    Set.not_nonempty_iff_eq_empty.1 fun h₂ => h₁.ne_empty (h h₂)
  refine and_congr_right fun _ => or_congr (and_congr_left fun _ => ?_) ?_
  · exact ⟨fun h₁ => h₁.elim h id, Or.inr⟩
  · exact ⟨And.right, fun h₁ => ⟨h' h₁.1, h₁⟩⟩

/-- Every word closing to a knot has an augmentation polynomial in two variables. -/
theorem exists_isTwoVariableAugmentationPolynomial {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) : ∃ A, IsTwoVariableAugmentationPolynomial n w A := by
  simp only [isTwoVariableAugmentationPolynomial_iff]
  rcases (purePart ℂ 1 (augmentationVariety n w)).eq_empty_or_nonempty with h | h
  · exact ⟨0, hw, Or.inl ⟨h, rfl⟩⟩
  · obtain ⟨A, hd, hsq, hz⟩ := PlaneLocus.exists_int_zeroLocus_eq_purePart_one
      (V := {p : Fin 2 → ℂ | ![p 0, -p 1, 1, 1] ∈ augmentationSet n w})
      fun σ p hp => comp_mem_augmentationPairs σ hp
    rw [← augmentationVariety_eq] at hz
    exact ⟨A, hw, Or.inr ⟨h, hd, hsq, hz⟩⟩

/-- The point `(λ, -1)` is a pair of an augmentation. -/
theorem line_mem_augmentationPairs {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w)
    (lam : ℂˣ) : ![(lam : ℂ), 1, 1, 1] ∈ augmentationSet n w :=
  (mem_augmentationSet_iff w _).2 ⟨hw, lam, 1, 1, 1, by simp, isAugmentablePoint_zeroChar lam _⟩

end KnotContact

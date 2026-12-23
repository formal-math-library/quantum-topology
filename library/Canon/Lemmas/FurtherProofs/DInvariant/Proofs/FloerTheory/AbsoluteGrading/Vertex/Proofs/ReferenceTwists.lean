import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.CircleTwist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.BandTwist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.TwistValues

/-!
# The reference twists in every genus

Let `d` have coboundary `ω(k α⁻¹, k β) + 3 τ` and vanish on the twists about the curves that cut off
one handle. Then it is `3` at the twist on each standard circle in every positive genus, and `-3` at
the twist of the second side of the first circle around the first side of the second, which is
conjugate to the twist on the first circle already in genus two. So the vertex function is `-1 / 4`
and `0` there.

## Main definitions

* `FloerTheory.AbsoluteGrading.sidesTwist n`: the twist of the two sides in genus `2 + n`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.apply_circleTwist_of_blockTwist`: the value
  `3`.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.vertexFun_sidesTwist`: the value `0`. -/

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB autOfImages)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {g n : ℕ}

/-- The twist on the first circle is inverse to the twist about the first meridian. -/
theorem circleTwist_eq_firstTwist_inv :
    circleTwist (g := 1 + n) (Fin.castAdd n 0) = (firstTwist n)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom
      ((circleTwist (g := 1 + n) (Fin.castAdd n 0) : Aut (1 + n)) *
        (firstTwist n : Aut (1 + n))).toMonoidHom (MonoidHom.id _) fun a => ?_) x))
  have key : ∀ x y : Fin (1 + n) ⊕ Fin (1 + n),
      FreeGroup.mk [(x, true), (y, false)] = FreeGroup.of x * (FreeGroup.of y)⁻¹ := fun _ _ => rfl
  simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply, MonoidHom.id_apply, firstTwist,
    coe_addHandles, addHandlesAut_of]
  rcases a with j | j <;> induction j using Fin.addCases with
  | left i =>
    fin_cases i
    simp [addImages, inclusion, circleTwistImages, genA, genB, torusTwist, torusTwistAut,
      autOfImages, twistImages, key]
  | right i =>
    have : Fin.natAdd 1 i ≠ Fin.castAdd n (0 : Fin 1) := fun e => by
      simpa using congrArg Fin.val e
    simp [addImages, circleTwistImages, genA, genB, this]

/-- The twists on all circles have one value. -/
theorem apply_circleTwist_eq {r : ℚ} {d : wordStabilizer g → ℚ} (hd : IsCoreFun r d) (i : Fin g) :
    d (circleTwist i) = d (circleTwist ⟨0, i.pos⟩) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ m ih =>
    obtain ⟨γ, hγ⟩ := isConj_circleTwist hi
    have h := (isClassTwist_circleTwist ⟨m + 1, hi⟩).apply_conj_eq hd (by norm_num) γ
    have h₁ := ((isClassTwist_circleTwist ⟨m + 1, hi⟩).conj γ).crossed_eq
    rw [hγ, (isClassTwist_circleTwist _).crossed_eq] at h₁
    have h₂ := congrFun h₁ (.inl ⟨m, by omega⟩)
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h₂
    rw [hγ, ih] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one h₂.symm with hc | hc <;> rw [hc] at h <;>
      push_cast at h <;> linarith

/-- **The value on the circle twists.** -/
theorem apply_circleTwist_of_blockTwist {d : wordStabilizer g → ℚ} (hd : IsCoreFun 3 d)
    (hd₀ : ∀ (p : ℕ) (hp : p + 1 ≤ g), d (blockTwist p 1 hp) = 0) (i : Fin g) :
    d (circleTwist i) = 3 := by
  rw [apply_circleTwist_eq hd]
  obtain ⟨n, rfl⟩ : ∃ n, g = 1 + n := Nat.exists_eq_add_of_le i.pos
  rw [show (⟨0, i.pos⟩ : Fin (1 + n)) = Fin.castAdd n 0 from Fin.ext rfl,
    circleTwist_eq_firstTwist_inv, hd.apply_inv]
  have h := apply_torusTwist (hd.comp_addHandles (g := 1) (n := n)) (by
    show d (handleTwist 1 n) = 0
    rw [handleTwist_eq_blockTwist]
    exact hd₀ 0 _)
  exact (congrArg Neg.neg h).trans (neg_neg 3)

/-- **The vertex function on the circle twists.** -/
theorem vertexFun_circleTwist_of_blockTwist {d : wordStabilizer g → ℚ} (hd : IsCoreFun 3 d)
    (hd₀ : ∀ (p : ℕ) (hp : p + 1 ≤ g), d (blockTwist p 1 hp) = 0) (i : Fin g) :
    vertexFun d (circleTwist i) = -(1 / 4) := by
  rw [(isClassTwist_circleTwist i).vertexFun_eq d (by norm_num) (fun j => by simp) (by simp),
    omega_fieldShift_single, apply_circleTwist_of_blockTwist hd hd₀]
  norm_num

/-! ### The twist of two sides -/

/-- The word of the two sides in genus two. -/
def sidesWord : List ((Fin 2 ⊕ Fin 2) × Bool) :=
  [(.inr 0, true), (.inl 0, false), (.inr 0, false), (.inl 1, true)]

/-- The images under the twist of the two sides, from its word and the inverse word. -/
def sidesImages (W W' : List ((Fin 2 ⊕ Fin 2) × Bool)) :
    Fin 2 ⊕ Fin 2 → FreeGroup (Fin 2 ⊕ Fin 2) :=
  Sum.elim ![FreeGroup.mk [(.inl 0, true)], FreeGroup.mk (W ++ [(.inl 1, true)] ++ W')]
    ![FreeGroup.mk (W ++ [(.inr 0, true)]), FreeGroup.mk ([(.inr 1, true)] ++ W')]

/-- The twist of the two sides in genus two, as an automorphism. -/
def sidesTwistAut : Aut 2 :=
  autOfImages (sidesImages sidesWord (FreeGroup.invRev sidesWord))
    (sidesImages (FreeGroup.invRev sidesWord) sidesWord) (by decide +kernel) (by decide +kernel)

/-- It fixes the surface word. -/
theorem sidesTwistAut_mem : sidesTwistAut ∈ wordStabilizer 2 := by
  change FreeGroup.lift (sidesImages sidesWord (FreeGroup.invRev sidesWord))
    (Surface.surfaceRelator 2) = Surface.surfaceRelator 2
  decide +kernel

/-- The twist of the two sides in genus two. -/
def sidesTwistTwo : wordStabilizer 2 := ⟨sidesTwistAut, sidesTwistAut_mem⟩

/-- An element that carries the twist about the first meridian to the twist of the two sides. -/
def sidesCarrier : wordStabilizer 2 :=
  addHandles 1 1 torusDualTwist * sidesTwistTwo * firstTwist 1 * addHandles 1 1 torusDualTwist

/-- **The twist of the two sides is conjugate to the twist about the first meridian.** -/
theorem sidesTwistTwo_eq_conj :
    sidesTwistTwo = sidesCarrier * firstTwist 1 * sidesCarrier⁻¹ := by
  refine eq_mul_inv_of_mul_eq (Subtype.ext (MulEquiv.toMonoidHom_injective
    (FreeGroup.ext_hom _ _ fun a => ?_)))
  revert a
  decide +kernel

/-- The class of the twist of the two sides. -/
def sidesClass : Vec 2 := Pi.single (.inl 1) 1 - Pi.single (.inl 0) 1

/-- The twist about the first meridian, as the inverse of a twist on a circle. -/
theorem isClassTwist_firstTwist_one :
    IsClassTwist (firstTwist 1) 1 1 (Pi.single (.inl (0 : Fin 2)) 1) := by
  have h := (isClassTwist_circleTwist (g := 2) 0).inv
  rwa [neg_neg, show (0 : Fin 2) = Fin.castAdd 1 0 from rfl, circleTwist_eq_firstTwist_inv,
    inv_inv] at h

/-- The carrier moves the first meridian to the class of the twist of the two sides. -/
theorem classMatrix_sidesCarrier :
    classMatrix (sidesCarrier : Aut 2) *ᵥ Pi.single (.inl 0) 1 = sidesClass := by
  decide +kernel

/-- Its data. -/
theorem isClassTwist_sidesTwistTwo : IsClassTwist sidesTwistTwo 1 (-1) sidesClass := by
  have hc : crossed (sidesTwistTwo : Aut 2) = (-1 : ℤ) • sidesClass := by decide +kernel
  have h := isClassTwist_firstTwist_one.conj sidesCarrier
  rw [← sidesTwistTwo_eq_conj, classMatrix_sidesCarrier] at h
  exact ⟨h.mulVec_eq, hc⟩

/-- **The twist of the two sides** in genus `2 + n`. -/
def sidesTwist (n : ℕ) : wordStabilizer (2 + n) := addHandles 2 n sidesTwistTwo

/-- The class of the twist in genus `2 + n`. -/
theorem sidesClass_inr (i : Fin (2 + n)) :
    (inclusionMatrix 2 n *ᵥ sidesClass) (.inr i) = 0 := by
  simp [sidesClass, mulVec_sub, inclusionMatrix, inclusion]

/-- **The value of a core function at the twist of the two sides.** -/
theorem apply_sidesTwist {d : wordStabilizer (2 + n) → ℚ} (hd : IsCoreFun 3 d)
    (hd₀ : ∀ (p : ℕ) (hp : p + 1 ≤ 2 + n), d (blockTwist p 1 hp) = 0) :
    d (sidesTwist n) = -3 := by
  set d₂ : wordStabilizer 2 → ℚ := fun α => d (addHandles 2 n α) with hd₂
  have hd' : IsCoreFun 3 d₂ := hd.comp_addHandles
  have hT : d₂ (firstTwist 1) = -3 := by
    rw [← inv_inv (firstTwist 1), ← circleTwist_eq_firstTwist_inv, hd'.apply_inv,
      apply_circleTwist_of_blockTwist hd' fun p hp => by
        show d (addHandles 2 n _) = 0
        rw [addHandles_blockTwist]; exact hd₀ p _]
  have hconj := isClassTwist_firstTwist_one.conj sidesCarrier
  have h := isClassTwist_firstTwist_one.apply_conj_eq hd' (by norm_num) sidesCarrier
  rw [← sidesTwistTwo_eq_conj, classMatrix_sidesCarrier] at h hconj
  have hc : (1 : ℤ) - 1 * omega (crossed (sidesCarrier : Aut 2)) sidesClass = -1 := by
    simpa [sidesClass] using congrFun
      (hconj.crossed_eq.symm.trans isClassTwist_sidesTwistTwo.crossed_eq) (.inl 1)
  rw [hc, hT] at h
  push_cast at h
  show d₂ sidesTwistTwo = -3
  linarith

/-- **The vertex function at the twist of the two sides.** -/
theorem vertexFun_sidesTwist {d : wordStabilizer (2 + n) → ℚ} (hd : IsCoreFun 3 d)
    (hd₀ : ∀ (p : ℕ) (hp : p + 1 ≤ 2 + n), d (blockTwist p 1 hp) = 0) :
    vertexFun d (sidesTwist n) = 0 := by
  have hv₀ : inclusionMatrix 2 n *ᵥ sidesClass ≠ 0 := fun e => by
    simpa [sidesClass, Pi.single_apply] using (inclusionMatrix_mulVec_old (n := n) sidesClass
      (.inl 1)).symm.trans (congrFun e _)
  have hp : omega (fieldShift (2 + n)) (inclusionMatrix 2 n *ᵥ sidesClass) = 0 := by
    simp [sidesClass, mulVec_sub, fieldShift, inclusionMatrix, inclusion, map_sub, omega_apply]
  rw [sidesTwist, isClassTwist_sidesTwistTwo.addHandles.vertexFun_eq d (by norm_num) sidesClass_inr
    hv₀, hp, show d (addHandles 2 n sidesTwistTwo) = -3 from apply_sidesTwist hd hd₀]
  norm_num

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

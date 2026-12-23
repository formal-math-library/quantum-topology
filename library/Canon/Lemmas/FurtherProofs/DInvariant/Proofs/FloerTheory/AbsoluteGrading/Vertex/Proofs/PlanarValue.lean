import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Framing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.References
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.ReferenceTwists

/-!
# The vertex function on planar elements

A planar element fixes the span of the first generators, and its winding vector lies in it, as
every side has one value of `f - ω(e, ·)` for the sum `e` of the second generators.  The vertex
function and the planar value are additive there and agree on the twists on the circles and on
two reference twists of sides, so they are equal.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.mem_vertexStabilizer_of_planar`: the
  inclusion.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.vertexFun_eq_planarValue`: the equality. -/

open FreeGroup hiding map_mul map_inv map_one

open Braid Braid.PureBraidGroup FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore Matrix

open FurtherProofs.DInvariant.Surface.Johnson (genA genB wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {g : ℕ}

/-! ### The stabiliser -/

/-- The winding vector against a class. -/
theorem omega_windingCrossed (α : wordStabilizer g) (y : FreeGroup (Fin g ⊕ Fin g)) :
    omega (windingCrossed α) (cl y) = formFun y - omega (fieldShift g) (cl y) -
      (formFun ((α : Aut g)⁻¹ y) - omega (fieldShift g) (cl ((α : Aut g)⁻¹ y))) := by
  have h := omega_mulVec α (fieldShift g) (cl ((α : Aut g)⁻¹ y))
  rw [← cl_apply, MulAut.apply_inv_self] at h
  rw [windingCrossed, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    omega_crossed, h]
  ring

/-- The words in the sides have classes that pair to zero. -/
theorem omega_cl_sideHom (u v : FreeGroup (Fin (g * 2))) :
    omega (cl (sideHom g u)) (cl (sideHom g v)) = 0 := by
  simp [omega_apply, cl_sideHom_inr]

/-- Every side, moved in the planar surface, has the value one. -/
theorem formFun_sub_omega_conj (u : FreeGroup (Fin (g * 2))) (k : Fin (g * 2)) :
    formFun (sideHom g u * sideWord k * (sideHom g u)⁻¹) -
      omega (fieldShift g) (cl (sideHom g u * sideWord k * (sideHom g u)⁻¹)) = 1 := by
  have hz := omega_cl_sideHom u (of k)
  rw [sideHom_of] at hz
  have hz' := omega_cl_sideHom (of k) u
  rw [sideHom_of] at hz'
  have h1 : formFun (sideWord k) - omega (fieldShift g) (cl (sideWord k)) = 1 := by
    obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
      simp [formFun, quadraticLift_mul, quadraticLift_inv, genA, genB, fieldShift, freeClass_mul,
        freeClass_inv]
  have hi : formFun (sideHom g u)⁻¹ = -formFun (sideHom g u) := by
    simp [formFun, quadraticLift_inv]
  rw [formFun_mul, formFun_mul, hi]
  simp only [cl_mul, cl_inv, map_add, map_neg, LinearMap.add_apply, omega_self, hz, hz']
  linear_combination h1

/-- The images of the first generators are moved sides. -/
theorem exists_conj_genA (x : planarStabilizer g) (i : Fin g) :
    ∃ u k, ((x : wordStabilizer g) : Aut g) (genA i) =
      sideHom g u * sideWord k * (sideHom g u)⁻¹ := by
  obtain ⟨u, hu⟩ := isConj_iff.1 (isConj_artinRepresentation_of (planarBraid g x) (sideA i))
  exact ⟨u, planarPerm g x (sideA i),
    by simpa [planarPerm, ← hu] using planarBraid_spec x (of (sideA i))⟩

/-- The image of the span of the first generators lies in it. -/
theorem frameSpace_le_of_planar (x : planarStabilizer g) :
    frameSpace (x : wordStabilizer g) ≤ meridianSpace g := by
  rintro _ ⟨v, hv, rfl⟩ i
  have hM : ∀ j, classMatrix ((x : wordStabilizer g) : Aut g) (.inr i) (.inl j) = 0 := fun j => by
    obtain ⟨u, k, hk⟩ := exists_conj_genA x j
    change cl (((x : wordStabilizer g) : Aut g) (genA j)) (.inr i) = 0
    have := cl_sideHom_inr (of k) i
    rw [sideHom_of] at this
    simp [hk, this, cl_sideHom_inr]
  simp [realEquiv, coe_realHom, Matrix.linearEquivHom_apply, mulVec, dotProduct,
    Fintype.sum_sum_type, hM, mem_meridianSpace.1 hv]

/-- **Planar elements are in the stabiliser of the standard system.** -/
theorem mem_vertexStabilizer_of_planar (x : planarStabilizer g) :
    (x : wordStabilizer g) ∈ vertexStabilizer g := by
  refine ⟨le_antisymm (frameSpace_le_of_planar x) ?_, fun i => ?_⟩
  · calc meridianSpace g
        = frameSpace ((x : wordStabilizer g) *
          ((x⁻¹ : planarStabilizer g) : wordStabilizer g)) := by simp
      _ ≤ frameSpace (x : wordStabilizer g) := by
        rw [frameSpace_mul]
        exact Submodule.map_mono (frameSpace_le_of_planar x⁻¹)
  · have h := omega_windingCrossed (x : wordStabilizer g) (genA i)
    obtain ⟨u, k, hk⟩ := exists_conj_genA x⁻¹ i
    rw [Subgroup.coe_inv, Subgroup.coe_inv] at hk
    rw [hk, formFun_sub_omega_conj] at h
    simp [genA, formFun, fieldShift] at h
    simp [realVec, h]

/-- **The vertex function is additive on planar elements.** -/
theorem vertexFun_mul_of_planar {d : wordStabilizer g → ℚ} (hd : IsCoreFun 3 d)
    (x y : planarStabilizer g) :
    vertexFun d ((x * y : planarStabilizer g) : wordStabilizer g) =
      vertexFun d (x : wordStabilizer g) + vertexFun d (y : wordStabilizer g) := by
  rw [Subgroup.coe_mul, vertexFun_mul_of_mem hd _ (mem_vertexStabilizer_of_planar y),
    omega_windingCrossed_of_mem (mem_vertexStabilizer_of_planar x)
      (mem_vertexStabilizer_of_planar y)]
  simp

/-! ### Elements with given framings -/

/-- An element with given images of the generators is planar, with the given braid and value. -/
theorem exists_planar_of_images (x : wordStabilizer g)
    (U : Fin (g * 2) → FreeGroup (Fin (g * 2))) (β : BraidGroup (g * 2))
    (hπ : BraidGroup.toPerm (g * 2) β = 1)
    (hβ : ∀ k, artinRepresentation (g * 2) β (of k) = U k * of k * (U k)⁻¹)
    (hA : ∀ i, (x : Aut g) (genA i) =
      sideHom g (U (sideA i)) * genA i * (sideHom g (U (sideA i)))⁻¹)
    (hB : ∀ i, (x : Aut g) (genB i) =
      sideHom g (U (sideB i)) * genB i * (sideHom g (U (sideA i)))⁻¹) :
    ∃ y : planarStabilizer g, (y : wordStabilizer g) = x ∧ planarBraid g y = β ∧
      planarValue y = ((∑ k, sideDegree (U k) : ℤ) -
        2 * (Multiplicative.toAdd (BraidGroup.exponentSum _ β) : ℤ)) / 4 := by
  have hside : ∀ k, (x : Aut g) (sideWord k) =
      sideHom g (U k) * sideWord k * (sideHom g (U k))⁻¹ := fun k => by
    obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
    · simpa using hA i
    · simp only [sideWord_sideB, map_mul, map_inv, hA, hB]
      group
  have hmem : x ∈ planarStabilizer g := mem_planarStabilizer_of_forall fun k => ⟨_, _, hside k⟩
  have hbr : planarBraid g ⟨x, hmem⟩ = β := planarBraid_eq_of_forall fun k => by
    simp [hside, hβ]
  have hperm : planarPerm g ⟨x, hmem⟩ = 1 := by simp [planarPerm, hbr, hπ]
  refine ⟨⟨x, hmem⟩, rfl, hbr, ?_⟩
  rw [planarValue_eq (U := U) ⟨fun k => ?_, fun k => ?_⟩, hbr]
  · simp [hbr, hperm, hβ]
  · obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
    · simp [hperm, sideFlip_sideA, hB, mul_assoc]
    · simp [hperm, sideFlip_sideB, hB]

/-- The conjugators of the twist of two neighbouring sides. -/
def pairWords {n : ℕ} (p q : Fin n) (k : Fin n) : FreeGroup (Fin n) :=
  if k = p ∨ k = q then of p * of q else 1

/-- The twist of two neighbouring strands on the letters. -/
theorem artinRepresentation_A_adjacent {n : ℕ} {p q : Fin n} (h : p.val + 1 = q.val) (k : Fin n) :
    artinRepresentation n (A p q) (of k) = pairWords p q k * of k * (pairWords p q k)⁻¹ := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  simp only at h
  subst h
  have hne : (⟨p, hp⟩ : Fin n) ≠ ⟨p + 1, hq⟩ := by simp
  rw [A_adjacent ⟨p, by omega⟩, sq, map_mul, MulAut.mul_apply, artinRepresentation_σ_apply,
    artinRepresentation_σ_apply, artinEndomorphism]
  rcases eq_or_ne k ⟨p, hp⟩ with rfl | h₁
  · simp [pairWords, artinHom_of_left, artinHom_of_right hne, mul_assoc]
  rcases eq_or_ne k ⟨p + 1, hq⟩ with rfl | h₂
  · simp [pairWords, artinHom_of_left, artinHom_of_right hne, mul_assoc]
  · simp [pairWords, h₁, h₂, artinHom_of_ne h₁ h₂]

/-- An element with the images of the twist of two neighbouring sides has planar value zero. -/
theorem exists_planar_of_pair (x : wordStabilizer g) {p q : Fin (g * 2)}
    (h : p.val + 1 = q.val)
    (hA : ∀ i, (x : Aut g) (genA i) = sideHom g (pairWords p q (sideA i)) * genA i *
      (sideHom g (pairWords p q (sideA i)))⁻¹)
    (hB : ∀ i, (x : Aut g) (genB i) = sideHom g (pairWords p q (sideB i)) * genB i *
      (sideHom g (pairWords p q (sideA i)))⁻¹) :
    ∃ y : planarStabilizer g, (y : wordStabilizer g) = x ∧ planarBraid g y = A p q ∧
      planarValue y = 0 := by
  have hπ : BraidGroup.toPerm (g * 2) (A p q) = 1 := mem_iff.1 (A_mem p q)
  have hpq : p ≠ q := fun e => by rw [e] at h; omega
  obtain ⟨y, hy, hb, hv⟩ := exists_planar_of_images x (pairWords p q) (A p q) hπ
    (artinRepresentation_A_adjacent h) hA hB
  refine ⟨y, hy, hb, ?_⟩
  have hS : ∑ k, sideDegree (pairWords p q k) = 4 := by
    rw [Finset.sum_eq_add p q hpq (fun k _ hk => by simp [pairWords, hk.1, hk.2]) (by simp)
      (by simp)]
    simp [pairWords, sideDegree]
  rw [hv, hS, exponentSum_A hpq, toAdd_ofAdd]
  norm_num

/-! ### The equality -/

/-- The twists on the circles. -/
theorem areCircleTwists_circleTwist : AreCircleTwists (circleTwist (g := g)) where
  genA_eq i j := by simp [genA, circleTwistImages]
  genB_eq_of_ne i j hj := by simp [genB, circleTwistImages, hj]
  genB_eq i := by simp [genA, genB, circleTwistImages]

/-- The planar value at the twist on a circle. -/
theorem exists_planar_circleTwist (i : Fin g) :
    ∃ y : planarStabilizer g, (y : wordStabilizer g) = circleTwist i ∧
      planarValue y = -(1 / 4) := by
  have hne : ∀ j, j ≠ i → sideA j ≠ sideA i := fun j hj e => hj (sideA_injective e)
  obtain ⟨y, hy, -, hv⟩ := exists_planar_of_images (circleTwist i)
    (fun k => if k = sideA i then (of k)⁻¹ else 1) 1 (map_one _)
    (fun k => by by_cases hk : k = sideA i <;> simp [hk])
    (fun j => by
      by_cases hj : j = i
      · simp [hj, genA, circleTwistImages]
      · simp [hne j hj, genA, circleTwistImages])
    (fun j => by
      by_cases hj : j = i
      · simp [hj, genA, genB, circleTwistImages, (sideA_ne_sideB i i).symm]
      · simp [hj, hne j hj, genB, circleTwistImages, (sideA_ne_sideB i j).symm])
  refine ⟨y, hy, ?_⟩
  rw [hv, Finset.sum_eq_single (sideA i) (fun k _ hk => by simp [hk]) (by simp)]
  simp [sideDegree]
  norm_num

/-- **The vertex function on the planar elements is the planar value.** -/
theorem vertexFun_eq_planarValue {d : wordStabilizer g → ℚ} (hd : IsCoreFun 3 d)
    (hd₀ : ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1))
    (x : planarStabilizer g) : vertexFun d (x : wordStabilizer g) = planarValue x := by
  have hd₁ : ∀ (p : ℕ) (hp : p + 1 ≤ g), d (blockTwist p 1 hp) = 0 := fun p hp => by
    simp [hd₀]
  refine sub_eq_zero.1 (eq_zero_of_two_references
    (ψ := fun z => vertexFun d (z : wordStabilizer g) - planarValue z)
    (fun a b => by rw [vertexFun_mul_of_planar hd, planarValue_mul]; exact add_sub_add_comm _ _ _ _)
    areCircleTwists_circleTwist (fun i h => ?_) (fun hg => ?_) (fun hg => ?_) x)
  · obtain ⟨y, hy, hv⟩ := exists_planar_circleTwist i
    obtain rfl : y = ⟨circleTwist i, h⟩ := Subtype.ext hy
    rw [hv, vertexFun_circleTwist_of_blockTwist hd hd₁, sub_self]
  · set i₀ : Fin g := ⟨0, hg⟩ with hi₀
    have hW : blockWord g 0 1 = sideHom g (of (sideA i₀) * of (sideB i₀)) := by
      simp [handleWord, hg, hi₀, commutatorElement_def, mul_assoc]
    obtain ⟨y, hy, hb, hv⟩ := exists_planar_of_pair (blockTwist 0 1 hg) (p := sideA i₀)
      (q := sideB i₀) (by simp [sideA, sideB, hi₀])
      (fun i => by
        by_cases hi : i = i₀
        · subst hi
          simp [pairWords, blockTwist, genA, blockTwistAut_of, blockImages, hW, handle, i₀]
        · have : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
          simp [pairWords, blockTwist, genA, blockTwistAut_of, blockImages, handle, this,
            sideA_injective.ne hi, sideA_ne_sideB])
      (fun i => by
        by_cases hi : i = i₀
        · subst hi
          simp [pairWords, blockTwist, genB, blockTwistAut_of, blockImages, hW, handle, i₀]
        · have : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
          simp [pairWords, blockTwist, genB, blockTwistAut_of, blockImages, handle, this,
            sideA_injective.ne hi, sideB_injective.ne hi, sideA_ne_sideB,
            (sideA_ne_sideB i₀ i).symm])
    refine ⟨y, hb, ?_⟩
    obtain ⟨-, hv'⟩ := vertexFun_conj_blockTwist hd hd₀ 1 (p := 0) (h := 1) hg
    rw [one_mul, inv_one, mul_one] at hv'
    simp [hy, hv', hv]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hg
    set i₀ : Fin (2 + n) := Fin.castAdd n 0 with hi₀
    set i₁ : Fin (2 + n) := Fin.castAdd n 1 with hi₁
    have hne : i₁ ≠ i₀ := by simp [hi₀, hi₁, Fin.ext_iff]
    have h2 : ∀ a, (sidesTwistTwo : Aut 2) (of a) = Sum.elim
        ![genA 0, genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹ * genA 1 * genA 1 *
          (genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹ * genA 1)⁻¹]
        ![genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹ * genA 1 * genB 0,
          genB 1 * (genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹ * genA 1)⁻¹] a := by
      decide +kernel
    have hnat : ∀ k : Fin n, Fin.natAdd 2 k ≠ i₀ ∧ Fin.natAdd 2 k ≠ i₁ := fun k => by
      simp [hi₀, hi₁, Fin.ext_iff]
      omega
    obtain ⟨y, hy, hb, hv⟩ := exists_planar_of_pair (sidesTwist n) (p := sideB i₀)
      (q := sideA i₁) (by simp [sideA, sideB, hi₀, hi₁])
      (fun i => by
        rw [sidesTwist, coe_addHandles, genA, addHandlesAut_of]
        induction i using Fin.addCases with
        | left k =>
          fin_cases k <;> simp [addImages, h2, pairWords, inclusion, genA, genB,
            sideA_ne_sideB, sideA_injective.eq_iff, hi₀, hi₁]
        | right k =>
          simp [addImages, pairWords, genA, sideA_ne_sideB, sideA_injective.eq_iff,
            (hnat k).2])
      (fun i => by
        rw [sidesTwist, coe_addHandles, genB, addHandlesAut_of]
        induction i using Fin.addCases with
        | left k =>
          fin_cases k <;> simp [addImages, h2, pairWords, inclusion, genA, genB,
            sideA_ne_sideB, (sideA_ne_sideB _ _).symm, sideA_injective.eq_iff,
            sideB_injective.eq_iff, hi₀, hi₁, mul_assoc]
        | right k =>
          simp [addImages, pairWords, genB, sideA_ne_sideB, (sideA_ne_sideB _ _).symm,
            sideA_injective.eq_iff, sideB_injective.eq_iff, (hnat k).1, (hnat k).2])
    refine ⟨y, ?_, ?_⟩
    · rw [hb, hi₀, hi₁]
      rfl
    · simp [hy, hv, vertexFun_sidesTwist hd hd₁]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

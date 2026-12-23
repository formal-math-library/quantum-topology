/-
The augmentation set of a knot does not change when its braid word is read backwards.
-/
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.FurtherTheory.AugmentationSlice.Inversion
import Canon.Lemmas.KnotContact.AugmentationSet
import Canon.Lemmas.NgDGA.Relabel
import Canon.Lemmas.FurtherProofs.KnotContact.Top.ReversedWords

/-!
# The augmentation set of a reversed word

A braid word that is read backwards closes to the knot with the other orientation.  The inverse of
its braid is the braid itself with the strands counted from the other end, up to conjugation by the
half twist.  So an augmentation at `(λ, μ, U, V)` gives one of the reversed word at
`(λ⁻¹, μ⁻¹, V, U)`, and hence one at `(λ, μ, U, V)`.

## Main result

* `FurtherTheorems.ConormalAugmentation.augmentationSet_reverse`
-/

noncomputable section

namespace FurtherTheorems.ConormalAugmentation

open Braid KnotContact NgDGA

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The twist of a braid with the strands counted from the other end. -/
theorem relabel_braidTwist (β : BraidGroup n) :
    (braidTwist R n β : Twist R (Fin n)).relabel Fin.revPerm =
      braidTwist R n ((garside n)⁻¹ * (BraidGroup.reverse n β).unop⁻¹ * garside n) := by
  have hσ (i : Fin (n - 1)) : (garside n)⁻¹ * BraidGroup.σ i * garside n = BraidGroup.σ i.rev := by
    rw [mul_assoc, σ_mul_garside, inv_mul_cancel_left]
  have hσ' (i : Fin (n - 1)) : (garside n)⁻¹ * (BraidGroup.σ i)⁻¹ * garside n =
      (BraidGroup.σ i.rev)⁻¹ := by
    rw [← hσ]
    group
  obtain ⟨w, rfl⟩ := BraidGroup.mk_surjective n β
  induction w using FreeGroup.induction_on with
  | C1 => simp [Twist.relabel_one]
  | of i =>
    change (braidTwist R n (BraidGroup.σ i) : Twist R (Fin n)).relabel Fin.revPerm =
      braidTwist R n ((garside n)⁻¹ * (BraidGroup.reverse n (BraidGroup.σ i)).unop⁻¹ * garside n)
    have e : (BraidGroup.reverse n (BraidGroup.σ i)).unop = BraidGroup.σ i := by simp
    rw [e, hσ', braidTwist_σ, braidTwist_σ_inv, Twist.relabel_swapTwist]
    congr 1 <;> ext <;> simp <;> omega
  | inv_of i _ =>
    rw [map_inv]
    change (braidTwist R n (BraidGroup.σ i)⁻¹ : Twist R (Fin n)).relabel Fin.revPerm =
      braidTwist R n ((garside n)⁻¹ * (BraidGroup.reverse n (BraidGroup.σ i)⁻¹).unop⁻¹ * garside n)
    have e : (BraidGroup.reverse n (BraidGroup.σ i)⁻¹).unop = (BraidGroup.σ i)⁻¹ := by simp
    rw [e, inv_inv, hσ, braidTwist_σ, braidTwist_σ_inv, Twist.relabel_swapTwist]
    congr 1 <;> ext <;> simp <;> omega
  | mul x y hx hy =>
    rw [map_mul, map_mul, Units.val_mul, Twist.relabel_mul, hx, hy, ← Units.val_mul, ← map_mul]
    congr 2
    simp only [map_mul, MulOpposite.unop_mul, mul_inv_rev]
    group

/-- The character with the values of the cords between the strands counted from the other end. -/
def flipCords (ε : CordAlg R (Fin n) →ₐ[R] R) : CordAlg R (Fin n) →ₐ[R] R :=
  ε.comp (rename R (pairMap Fin.revPerm))

/-- Counting the strands from the other end exchanges the two cord matrices, up to the factor
`-μ⁻¹`. -/
theorem map_flipCords_augWeight (μ : Rˣ) (U V : R) (ε : CordAlg R (Fin n) →ₐ[R] R) :
    (augWeight ((μ⁻¹ : Rˣ) : R) V U n).mA.map (flipCords ε) =
        -((μ⁻¹ : Rˣ) : R) •
          ((augWeight (μ : R) U V n).mH.map ε).submatrix Fin.revPerm Fin.revPerm ∧
      (augWeight ((μ⁻¹ : Rˣ) : R) V U n).mH.map (flipCords ε) =
        -((μ⁻¹ : Rˣ) : R) •
          ((augWeight (μ : R) U V n).mA.map ε).submatrix Fin.revPerm Fin.revPerm := by
  have hμ : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  constructor <;> ext i j <;> obtain rfl | hij := eq_or_ne i j
  · simp [Weight.mA, Weight.mH, augWeight]
    linear_combination -hμ
  · rcases hij.lt_or_gt with h | h
    · simp [Weight.mA, Weight.mH, augWeight, weighted, hij, h, h.not_gt, flipCords, pairMap]
    · simp [Weight.mA, Weight.mH, augWeight, weighted, hij, h, h.not_gt, flipCords, pairMap]
      ring
  · simp [Weight.mA, Weight.mH, augWeight]
    linear_combination -V * hμ
  · rcases hij.lt_or_gt with h | h
    · simp [Weight.mA, Weight.mH, augWeight, weighted, hij, h, h.not_gt, flipCords, pairMap]
      linear_combination -V * ε (FreeAlgebra.ι R ⟨(i.rev, j.rev), by simpa using hij⟩) * hμ
    · simp [Weight.mA, Weight.mH, augWeight, weighted, hij, h, h.not_gt, flipCords, pairMap]

/-- Counting twice from the other end changes nothing. -/
theorem pairMap_rev_comp : pairMap (Fin.revPerm (n := n)) ∘ pairMap Fin.revPerm = id := by
  ext x <;> simp [pairMap]

/-- An augmentation gives one of the inverse twist with the strands counted from the other end. -/
theorem augments_flipCords {μ : Rˣ} {U V : R} {s t : Twist R (Fin n)}
    {ε : CordAlg R (Fin n) →ₐ[R] R} (h : Augments (augWeight (μ : R) U V n) t ε) (hst : t * s = 1) :
    Augments (augWeight ((μ⁻¹ : Rˣ) : R) V U n) (s.relabel Fin.revPerm) (flipCords ε) := by
  have hfix (x : CordAlg R (Fin n)) : ε (t.φ x) = ε x := DFunLike.congr_fun h.fix x
  have hmap (M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) : (M.map t.φ).map ε = M.map ε := by
    ext i j
    simp [hfix]
  have h1 (x : CordAlg R (Fin n)) : ε (s.φ x) = ε x := by
    rw [← hfix (s.φ x)]
    exact congrArg ε (DFunLike.congr_fun (congrArg Twist.φ hst) x)
  have h2 : s.L.map ε * t.L.map ε = 1 := by
    have := congrArg (fun u : Twist R (Fin n) => u.L.map ε) hst
    simpa [Twist.mul_L, Matrix.map_mul, hmap] using this
  have h3 : t.R'.map ε * s.R'.map ε = 1 := by
    have := congrArg (fun u : Twist R (Fin n) => u.R'.map ε) hst
    simpa [Twist.mul_R', Matrix.map_mul, hmap] using this
  have h4 (x : CordAlg R (Fin n)) : flipCords ε (rename R (pairMap Fin.revPerm) x) = ε x := by
    simp [flipCords, rename_rename, pairMap_rev_comp]
  have h5 (M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) :
      ((M.map (rename R (pairMap Fin.revPerm))).submatrix Fin.revPerm.symm Fin.revPerm.symm).map
        (flipCords ε) = (M.map ε).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    exact h4 _
  refine ⟨?_, ?_, ?_⟩
  · refine AlgHom.ext fun x => ?_
    change flipCords ε (rename R (pairMap Fin.revPerm) (s.φ (rename R (pairMap Fin.revPerm) x))) = _
    rw [h4, h1]
    rfl
  · rw [(map_flipCords_augWeight μ U V ε).1, (map_flipCords_augWeight μ U V ε).2, Twist.relabel, h5,
      Matrix.mul_smul, Matrix.submatrix_mul_equiv, h.left, ← mul_assoc, h2, one_mul]
  · rw [(map_flipCords_augWeight μ U V ε).1, (map_flipCords_augWeight μ U V ε).2, Twist.relabel, h5,
      Matrix.smul_mul, Matrix.submatrix_mul_equiv, h.right, mul_assoc, h3, mul_one]

/-- If a point is augmentable for a knot braid, its inverse is for the reversed braid, with `U` and
`V` exchanged. -/
theorem isAugmentablePoint_reverse {β : BraidGroup n} {lam μ U V : Rˣ}
    (hβ : ∀ x y, (BraidGroup.toPerm n β).SameCycle x y) (h : IsAugmentablePoint lam μ U V β) :
    IsAugmentablePoint lam⁻¹ μ⁻¹ V U (BraidGroup.reverse n β).unop := by
  obtain ⟨ε, hε⟩ := h
  set c := longitudeScale lam μ U V β
  have hst : (braidTwist R n β : Twist R (Fin n)) * scaleTwist c *
      (scaleTwist c⁻¹ * (braidTwist R n β⁻¹ : Twist R (Fin n))) = 1 := by
    have h1 : scaleTwist (1 : Fin n → Rˣ) = 1 := by
      refine Twist.ext ?_ ?_ ?_
      · ext x
        simp [scaleTwist]
      all_goals simp [scaleTwist]
    rw [mul_assoc, ← mul_assoc (scaleTwist c), scaleTwist_mul, mul_inv_cancel, h1, one_mul,
      ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have h1 := augments_flipCords hε hst
  rw [Twist.relabel_mul, Twist.relabel_scaleTwist, relabel_braidTwist,
    scaleTwist_mul_braidTwist] at h1
  have h2 : Augmentable (augWeight _ _ _ n) _ := ⟨_, h1⟩
  have h3 := h2.conj_braid (garside n)⁻¹
  have e : (garside n)⁻¹⁻¹ * ((garside n)⁻¹ * (BraidGroup.reverse n β⁻¹).unop⁻¹ * garside n) *
      (garside n)⁻¹ = (BraidGroup.reverse n β).unop := by
    simp [mul_assoc]
  rw [e] at h3
  refine h3.of_prod_eq (fun i j => ?_) ?_
  · rw [BraidGroup.toPerm_reverse, Equiv.Perm.sameCycle_inv]
    exact hβ i j
  · have hs : BraidGroup.exponentSum n (BraidGroup.reverse n β).unop =
        BraidGroup.exponentSum n β := by
      have h : ((BraidGroup.exponentSum n).op : (BraidGroup n)ᵐᵒᵖ →* (Multiplicative ℤ)ᵐᵒᵖ).comp
          (BraidGroup.reverse n) = MulOpposite.opMulEquiv.toMonoidHom.comp
            (BraidGroup.exponentSum n) := by
        ext i : 1
        simp
      exact congrArg MulOpposite.unop (DFunLike.congr_fun h β)
    have hc (i : Fin n) : longitudeScale lam⁻¹ μ⁻¹ V U (BraidGroup.reverse n β).unop i =
        c⁻¹ i := by
      simp only [c, longitudeScale, hs, Pi.inv_apply]
      split_ifs
      · rw [mul_inv, mul_inv, ← inv_zpow, ← inv_zpow, mul_inv, inv_inv, mul_comm V U⁻¹]
      · rw [inv_one]
    simp only [hc, Function.comp_apply]
    rw [Equiv.prod_comp (BraidGroup.toPerm n (garside n)⁻¹) fun i => c⁻¹ (Fin.revPerm.symm
        (BraidGroup.toPerm n ((garside n)⁻¹ * (BraidGroup.reverse n β⁻¹).unop⁻¹ * garside n) i)),
      Equiv.prod_comp (BraidGroup.toPerm n _) fun i => c⁻¹ (Fin.revPerm.symm i),
      Equiv.prod_comp Fin.revPerm.symm c⁻¹]

/-- A word that closes to a knot does so read backwards. -/
theorem isKnotWord_reverse {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w) :
    IsKnotWord n w.reverse := by
  refine ⟨hw.1, fun i j => ?_⟩
  rw [← BraidGroup.reverse_mk, BraidGroup.toPerm_reverse, Equiv.Perm.sameCycle_inv]
  exact hw.2 i j

/-- **The augmentation set of a knot** is also that of the word, read backwards. -/
theorem augmentationSet_reverse {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w) :
    augmentationSet n w.reverse = augmentationSet n w := by
  have key {v : List (Fin (n - 1) × Bool)} (hv : IsKnotWord n v) {p : Fin 4 → ℂ}
      (hp : p ∈ augmentationSet n v) : p ∈ augmentationSet n v.reverse := by
    obtain ⟨-, lam, μ, U, V, rfl, h⟩ := (mem_augmentationSet_iff v p).1 hp
    refine FurtherTheory.mem_augmentationSet_inv_iff.1 ((mem_augmentationSet_iff _ _).2
      ⟨isKnotWord_reverse hv, lam⁻¹, μ⁻¹, V, U, by simp, ?_⟩)
    rw [← BraidGroup.reverse_mk]
    exact isAugmentablePoint_reverse hv.2 h
  refine Set.ext fun p => ⟨fun hp => ?_, key hw⟩
  have h := key ((mem_augmentationSet_iff _ p).1 hp).1 hp
  rwa [List.reverse_reverse] at h

end FurtherTheorems.ConormalAugmentation

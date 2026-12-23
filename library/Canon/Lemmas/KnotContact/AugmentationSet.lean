import Canon.KnotContact.Augmentation
import Canon.Lemmas.KnotContact.Augments

/-!
# The augmentation set as a set of augmented twists

The action and the two matrices of a braid word are those of the twist of its braid. Hence a point
is in the augmentation set of the word exactly when the twist of the braid, scaled by the
longitude, is augmentable: the set depends on the word only through the braid.
-/

noncomputable section

namespace KnotContact

open NgDGA

variable {R : Type*} [CommRing R]

section

variable {n : ℕ}

/-- A letter as a braid. -/
private def letterBraid : Fin (n - 1) × Bool → Braid.BraidGroup n
  | (k, true) => Braid.BraidGroup.σ k
  | (k, false) => (Braid.BraidGroup.σ k)⁻¹

private theorem mk_cons (g : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    Braid.BraidGroup.mk n (FreeGroup.mk (g :: w)) =
      letterBraid g * Braid.BraidGroup.mk n (FreeGroup.mk w) := by
  have : FreeGroup.mk (g :: w) = FreeGroup.mk [g] * FreeGroup.mk w := by
    rw [FreeGroup.mul_mk, List.singleton_append]
  rw [this, map_mul]
  congr 1
  obtain ⟨k, _ | _⟩ := g
  · show Braid.BraidGroup.mk n (FreeGroup.of k)⁻¹ = _
    rw [map_inv]
    rfl
  · rfl

private theorem letterFst_ne_letterSnd (k : Fin (n - 1)) : letterFst k ≠ letterSnd k := by
  simp [letterFst, letterSnd, Fin.ext_iff]

private theorem twist_letterBraid : ∀ g : Fin (n - 1) × Bool,
    (braidTwist R n (letterBraid g) : Twist R (Fin n)) =
      ⟨letterAction R n g, letterLeft R n g, letterRight R n g⟩
  | (k, true) => by
    have hne := letterFst_ne_letterSnd k
    have e : (braidTwist R n (letterBraid (k, true)) : Twist R (Fin n)) = swapTwist R hne := by
      rw [letterBraid, braidTwist_σ]
      rfl
    refine Twist.ext ?_ ?_ ?_ <;> rw [e]
    · ext ⟨⟨i, j⟩, hij⟩
      simp only [letterAction, swapTwist, Function.comp_apply, FreeAlgebra.lift_ι_apply]
      show swapVal R hne _ = crossingImage R (letterFst k) (letterSnd k) i j
      simp only [swapVal, crossingImage, cord, Equiv.swap_apply_def]
      grind
    · ext i j
      show swapMat (letterFst k) (letterSnd k) _ i j = _
      simp only [letterLeft, blockMatrix, swapMat, cord, hne.symm, ↓reduceDIte,
        Equiv.swap_apply_def]
      grind
    · ext i j
      show swapMat (letterFst k) (letterSnd k) _ i j = _
      simp only [letterRight, blockMatrix, swapMat, cord, hne, ↓reduceDIte,
        Equiv.swap_apply_def]
      grind
  | (k, false) => by
    have hne := letterFst_ne_letterSnd k
    have e : (braidTwist R n (letterBraid (k, false)) : Twist R (Fin n)) =
        swapTwist R hne.symm := by
      simp only [letterBraid, map_inv, braidTwist, Braid.BraidGroup.lift_σ]
      rfl
    refine Twist.ext ?_ ?_ ?_ <;> rw [e]
    · ext ⟨⟨i, j⟩, hij⟩
      simp only [letterAction, swapTwist, Function.comp_apply, FreeAlgebra.lift_ι_apply]
      show swapVal R hne.symm _ = inverseCrossingImage R (letterFst k) (letterSnd k) i j
      simp only [swapVal, inverseCrossingImage, cord, Equiv.swap_apply_def]
      grind
    · ext i j
      show swapMat (letterSnd k) (letterFst k) _ i j = _
      simp only [letterLeft, blockMatrix, swapMat, cord, hne, ↓reduceDIte,
        Equiv.swap_apply_def]
      grind
    · ext i j
      show swapMat (letterSnd k) (letterFst k) _ i j = _
      simp only [letterRight, blockMatrix, swapMat, cord, hne.symm, ↓reduceDIte,
        Equiv.swap_apply_def]
      grind

/-- The twist of a braid is the action of a word for it with the two matrices. -/
theorem braidTwist_mk : ∀ w : List (Fin (n - 1) × Bool),
    (braidTwist R n (Braid.BraidGroup.mk n (FreeGroup.mk w)) : Twist R (Fin n)) =
      ⟨braidAction R n w, leftMatrix R n w, rightMatrix R n w⟩
  | [] => by
    rw [← FreeGroup.one_eq_mk, map_one, map_one]
    rfl
  | g :: w => by
    rw [mk_cons, map_mul, Units.val_mul, braidTwist_mk w, twist_letterBraid]
    rfl

end

/-- The scaling of the first strand that makes the twist of a braid give the knot algebra. -/
def longitudeScale {n : ℕ} (lam μ U V : Rˣ) (β : Braid.BraidGroup n) (i : Fin n) : Rˣ :=
  if (i : ℕ) = 0 then
    let e : ℤ := Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)
    lam * μ ^ e * (U * V⁻¹) ^ (-((e - n + 1) / 2))
  else 1

/-- The parameters at which the knot algebra of the braid is augmentable. -/
def IsAugmentablePoint {n : ℕ} (lam μ U V : Rˣ) (β : Braid.BraidGroup n) : Prop :=
  Augmentable (augWeight (μ : R) U V n)
    ((braidTwist R n β : Twist R (Fin n)) * scaleTwist (longitudeScale lam μ U V β))

private theorem triangleMatrix_eq {S : Type*} [Ring S] [Algebra R S] {n : ℕ} (a b d : R)
    (v : {p : Fin n × Fin n // p.1 ≠ p.2} → S) :
    triangleMatrix a b d v = weighted (fun i j => if i < j then a else b) d v :=
  rfl

/-- A map to the ring that is zero on the generators of other degrees than zero is an augmentation
exactly if its values on the cords augment the twist of the braid, scaled by the longitude. -/
theorem forall_differentialGen_iff {n : ℕ} (lam μ U V : Rˣ)
    (w : List (Fin (n - 1) × Bool)) {ε : FreeAlgebra R (Generator (Fin n)) →ₐ[R] R}
    (hdeg : ∀ g : Generator (Fin n), g.degree ≠ 0 → ε (FreeAlgebra.ι R g) = 0) :
    (∀ g, ε (differentialGen n lam μ U V w g) = 0) ↔
      Augments (augWeight (μ : R) U V n)
        ((braidTwist R n (Braid.BraidGroup.mk n (FreeGroup.mk w)) : Twist R (Fin n)) *
          scaleTwist (longitudeScale lam μ U V (Braid.BraidGroup.mk n (FreeGroup.mk w))))
        (ε.comp ofCord) := by
  rw [braidTwist_mk]
  set c := longitudeScale lam μ U V (Braid.BraidGroup.mk n (FreeGroup.mk w))
  have hc : longitudeDiagonal n lam μ U V w = c := rfl
  set ε₀ := ε.comp ofCord
  have ha : ε ∘ (fun p => FreeAlgebra.ι R (Generator.a p)) = ε₀ ∘ FreeAlgebra.ι R := by
    ext p
    simp [ε₀, ofCord]
  have hA : ∀ a b d : R, (triangleMatrix a b d fun p => FreeAlgebra.ι R (Generator.a p)).map ε =
      (weighted (fun i j : Fin n => if i < j then a else b) d (FreeAlgebra.ι R)).map ε₀ := by
    intro a b d
    rw [triangleMatrix_eq, weighted_map, weighted_map, ha]
  have hB : ∀ a b : R, (triangleMatrix a b 0 fun p => FreeAlgebra.ι R (Generator.b p) :
      Matrix (Fin n) (Fin n) _).map ε = 0 := fun a b => by
    ext i j
    by_cases hij : i = j
    · simp [triangleMatrix, hij]
    · have h1 := hdeg (.b ⟨(i, j), hij⟩) one_ne_zero
      simp [triangleMatrix, hij, apply_ite ε, h1]
  have hL : ∀ M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n)),
      (M.map ofCord).map ε = M.map ε₀ := fun M => by
    ext i j
    simp [ε₀]
  let mC : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) := fun i j =>
    FreeAlgebra.ι R (Generator.c i j)
  let mD : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) := fun i j =>
    FreeAlgebra.ι R (Generator.d i j)
  have hC : mC.map ε = 0 := by
    ext i j
    exact hdeg (.c i j) one_ne_zero
  have hD : mD.map ε = 0 := by
    ext i j
    exact hdeg (.d i j) one_ne_zero
  have hΛ : ∀ f : Fin n → R, (Matrix.diagonal fun i =>
      algebraMap R (FreeAlgebra R (Generator (Fin n))) (f i)).map ε = Matrix.diagonal f := fun f => by
    rw [Matrix.diagonal_map (map_zero _)]
    simp
  have hS : ∀ (f : Fin n → R) (ψ : CordAlg R (Fin n) →ₐ[R] CordAlg R (Fin n)),
      ((Matrix.diagonal fun i => algebraMap R (CordAlg R (Fin n)) (f i)).map ψ).map ε₀ =
        Matrix.diagonal f := fun f ψ => by
    rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
    simp
  have hsub : ∀ M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))),
      (M - N).map ε = M.map ε - N.map ε := fun M N => Matrix.map_sub _ (map_sub _) M N
  have hE : ∀ (a b : R) (M : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n)))),
      ((triangleMatrix a b 0 fun p => FreeAlgebra.ι R (Generator.b p)) - mC - M * mD).map ε = 0 := by
    intro a b M
    rw [hsub, hsub, Matrix.map_mul, hB, hC, hD]
    simp
  have hF : ∀ (a b : R) (M : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n)))),
      ((triangleMatrix a b 0 fun p => FreeAlgebra.ι R (Generator.b p)) - mD - mC * M).map ε = 0 := by
    intro a b M
    rw [hsub, hsub, Matrix.map_mul, hB, hC, hD]
    simp
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext p
      have hb := h (.b p)
      simp [differentialGen, hc, scaleTwist, sub_eq_zero, ofCord, ε₀] at hb ⊢
      exact hb.symm
    · have := Matrix.ext (M := (Matrix.of fun i j => differentialGen n lam μ U V w (.c i j)).map ε)
        (N := 0) fun i j => h (.c i j)
      simp only [differentialGen, hc] at this
      change Matrix.map (_ - _) ε = 0 at this
      simp only [hsub, Matrix.map_mul, hA, hL, hΛ, sub_eq_zero] at this
      simpa only [Twist.mul_L, scaleTwist, Matrix.map_mul, hS, Weight.mA, Weight.mH, augWeight]
        using this
    · have := Matrix.ext (M := (Matrix.of fun i j => differentialGen n lam μ U V w (.d i j)).map ε)
        (N := 0) fun i j => h (.d i j)
      simp only [differentialGen, hc] at this
      change Matrix.map (_ - _) ε = 0 at this
      simp only [hsub, Matrix.map_mul, hA, hL, hΛ, sub_eq_zero] at this
      simpa only [Twist.mul_R', scaleTwist, Matrix.map_mul, hS, Weight.mA, Weight.mH, augWeight]
        using this
  · rintro ⟨hfix, hleft, hright⟩ g
    simp only [Twist.mul_L, Twist.mul_R', scaleTwist, Matrix.map_mul, hS] at hleft hright
    cases g with
    | a p => simp [differentialGen]
    | b p =>
      have hb := DFunLike.congr_fun hfix (FreeAlgebra.ι R p)
      simp [differentialGen, hc, scaleTwist, sub_eq_zero, ofCord, ε₀] at hb ⊢
      exact hb.symm
    | c i j =>
      refine congrFun (congrFun (?_ : Matrix.map (_ - _) ε = 0) i) j
      simp only [hc, hsub, Matrix.map_mul, hA, hL, hΛ, sub_eq_zero]
      exact hleft
    | d i j =>
      refine congrFun (congrFun (?_ : Matrix.map (_ - _) ε = 0) i) j
      simp only [hc, hsub, Matrix.map_mul, hA, hL, hΛ, sub_eq_zero]
      exact hright
    | e i j => exact congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) (hE _ _ _)
    | f i j => exact congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) (hF _ _ _)

/-- The augmentation set of a word closing to a knot consists of the points at which the twist of
its braid, scaled by the longitude, is augmentable. -/
theorem mem_augmentationSet_iff {n : ℕ} (w : List (Fin (n - 1) × Bool)) (p : Fin 4 → ℂ) :
    p ∈ augmentationSet n w ↔ IsKnotWord n w ∧ ∃ lam μ U V : ℂˣ, p = ![(lam : ℂ), μ, U, V] ∧
      IsAugmentablePoint lam μ U V (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  refine and_congr_right fun _ => exists_congr fun lam => exists_congr fun μ =>
    exists_congr fun U => exists_congr fun V => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ε, hdeg, hd⟩
    refine ⟨_, (forall_differentialGen_iff lam μ U V w hdeg).1 fun g => ?_⟩
    simpa [differential] using hd (FreeAlgebra.ι ℂ g)
  · rintro ⟨ε₀, h₀⟩
    let val : Generator (Fin n) → ℂ := fun
      | .a p => ε₀ (FreeAlgebra.ι ℂ p)
      | _ => 0
    let ε : FreeAlgebra ℂ (Generator (Fin n)) →ₐ[ℂ] ℂ := FreeAlgebra.lift ℂ val
    have hdeg : ∀ g : Generator (Fin n), g.degree ≠ 0 → ε (FreeAlgebra.ι ℂ g) = 0 := fun g h => by
      cases g <;> simp [ε, val, Generator.degree] at h ⊢
    have he : ε.comp ofCord = ε₀ := by
      ext p
      simp [ε, val, ofCord]
    refine ⟨ε, hdeg, fun x => ?_⟩
    induction x using FreeAlgebra.induction with
    | grade0 r => simp [differential]
    | grade1 g =>
      simpa [differential] using (forall_differentialGen_iff lam μ U V w hdeg).2 (he ▸ h₀) g
    | mul a b ha hb =>
      rw [differential] at ha hb ⊢
      rw [signedDer_mul]
      simp [ha, hb]
    | add a b ha hb => simp [ha, hb]

end KnotContact

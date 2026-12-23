/-
Changes of the slopes of the solid tori in a small Seifert manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Mirror
import Canon.Lemmas.FurtherProofs.GraphManifold.Moves
import Canon.Lemmas.FurtherProofs.GraphManifold.NoLSpace
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsMaps
import Canon.Lemmas.FurtherProofs.GraphManifold.SolidCoordinates

/-!
# Moves of the slopes

The three solid tori of a small Seifert manifold may be permuted, integers with sum zero may be
added to their slopes, and all the slopes may be replaced by their negatives.

## Main definition and results

* `GraphManifold.Gluing.shear`: a gluing followed by a twist along the fibres.
* `GraphManifold.ClosedCode.Realises.of_hasSlope`: the gluing of a solid torus matters only through
  the slope of the meridian.
* `GraphManifold.ClosedCode.Realises.shear`: twists along the fibres.
* `GraphManifold.Gluing.exists_hasSlope`: every rational number is a slope.
* `GraphManifold.IsSmallSeifert.comp_perm`, `GraphManifold.IsSmallSeifert.add_intCast`,
  `GraphManifold.IsSmallSeifert.neg`: the moves.
-/

open Topology Manifold3 Metric Function

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The gluing followed by a twist of the first torus along its fibres. -/
def Gluing.shear (A : Gluing) (n : ℤ) : Gluing :=
  ⟨!![A.1 0 0, A.1 0 1; A.1 1 0 + n * A.1 0 0, A.1 1 1 + n * A.1 0 1], by
    have := A.2
    rw [Matrix.det_fin_two] at this ⊢
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith⟩

theorem Gluing.monomialMap_shear (A : Gluing) (n : ℤ) (x : Circle × Circle) :
    Torus.monomialMap (A.shear n).1 x = ((Torus.monomialMap A.1 x).1,
      (Torus.monomialMap A.1 x).2 * (Torus.monomialMap A.1 x).1 ^ n) := by
  simp only [Gluing.shear, Torus.monomialMap_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zpow, ← zpow_mul,
    zpow_add, mul_comm n]
  exact Prod.ext rfl (mul_mul_mul_comm _ _ _ _)

/-- The gluing of a solid torus matters only through the slope of the meridian. -/
theorem ClosedCode.Realises.of_hasSlope {c : Code} {B B' : Gluing} {r : ℚ} (h : B.HasSlope r)
    (h' : B'.HasSlope r) {Y : Type u} [TopologicalSpace Y]
    (hY : (⟨c, B, .solid⟩ : ClosedCode).Realises Y) :
    (⟨c, B', .solid⟩ : ClosedCode).Realises Y := by
  obtain ⟨K, L, f, g, hK, hL, hf, hg, hcov, hKL, hfg⟩ := hY
  have hP : (B.symm.1 * B'.1) 1 0 = 0 := by
    have h1 : (B.1 0 0 : ℚ) * B'.1 1 0 = B'.1 0 0 * B.1 1 0 := by
      unfold Gluing.HasSlope at h h'
      linear_combination (B.1 0 0 : ℚ) * h' - (B'.1 0 0 : ℚ) * h
    have h2 : B.1 0 0 * B'.1 1 0 = B'.1 0 0 * B.1 1 0 := mod_cast h1
    simp [Gluing.symm, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -h2
  refine ⟨K, L, f, _, hK, hL, hf, hg.solid_comp hP (by simp [Matrix.det_mul, B.symm.2, B'.2]), hcov,
    hKL, fun x => ?_⟩
  rw [comp_apply, hfg, ← ContinuousMap.comp_apply, ← Torus.monomialMap_mul, ← mul_assoc]
  simp [Gluing.symm, Matrix.mul_adjugate, B.2]

/-- A turn of the fibres over the pair of pants, by `u ^ (-a)` over the boundary circle `i`, changes
the gluing at the torus `i` by a twist. -/
theorem IsAttached.shear {M : Type u} [TopologicalSpace M] {j : holedAnnulus 1 × Circle → M}
    {i : Fin 3} {A : Gluing} {K : Set M} {f : Circle × Circle → K} (h : IsAttached j i A K f)
    {θ : holedAnnulus 1 → Circle} {a : ℤ} (hθ : ∀ u, θ (boundaryCircle 1 i u) = u ^ (-a)) :
    IsAttached (fun x => j (x.1, x.2 * θ x.1)) i (A.shear a) K f where
  isClosed := h.isClosed
  range_inter_eq := by
    have h1 : Set.range (fun x : holedAnnulus 1 × Circle => j (x.1, x.2 * θ x.1)) = Set.range j :=
      (show Surjective fun x : holedAnnulus 1 × Circle => (x.1, x.2 * θ x.1) from
        fun x => ⟨(x.1, x.2 * (θ x.1)⁻¹), by simp⟩).range_comp j
    have h2 : Surjective fun x : Circle × Circle => (x.1, x.2 * x.1 ^ (-a)) :=
      fun x => ⟨(x.1, x.2 * x.1 ^ a), by simp⟩
    rw [h1, h.range_inter_eq, ← h2.range_comp]
    exact congrArg Set.range (funext fun x : Circle × Circle =>
      congrArg j (Prod.ext rfl (congrArg (x.2 * ·) (hθ _).symm)))
  apply_eq x := by
    rw [h.apply_eq, A.monomialMap_shear]
    refine congrArg j (Prod.ext rfl ?_)
    simp [pantsTorus, hθ]

/-- The coordinates of a pair of pants times the circle may be changed by twists along the fibres
whose numbers have the sum zero. -/
theorem ClosedCode.Realises.shear {r s t : Code} {A B C : Gluing} {Y : Type u}
    [TopologicalSpace Y] (h : (⟨.node A s B t, C, r⟩ : ClosedCode).Realises Y) {a b c : ℤ}
    (habc : a + b + c = 0) :
    (⟨.node (A.shear a) s (B.shear b) t, C.shear c, r⟩ : ClosedCode).Realises Y := by
  obtain ⟨K, L, f, g, hK, hL, ⟨j, K', L', f', g', hj, hK', hs, hL', ht, hKL', hcov', rfl⟩, hr, hcov,
    hKL, hfg⟩ := h
  obtain ⟨θ, hθ⟩ := exists_pantsMap ![-c, -a, -b] (by
    rw [Fin.sum_univ_three]
    simp
    linarith)
  let H : holedAnnulus 1 × Circle ≃ₜ holedAnnulus 1 × Circle :=
    { toFun := fun x => (x.1, x.2 * θ x.1)
      invFun := fun x => (x.1, x.2 * (θ x.1)⁻¹)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hsurj : Surjective fun x : Circle × Circle => (x.1, x.2 * x.1 ^ (-c)) :=
    fun x => ⟨(x.1, x.2 * x.1 ^ c), by simp⟩
  have h0 : (j ∘ H) ∘ pantsTorus 0 =
      (j ∘ pantsTorus 0) ∘ fun x : Circle × Circle => (x.1, x.2 * x.1 ^ (-c)) :=
    funext fun x => congrArg j (Prod.ext rfl (congrArg (x.2 * ·) (hθ 0 _)))
  refine ⟨K, L, (j ∘ H) ∘ pantsTorus 0, g, hK, hL,
    ⟨j ∘ H, K', L', f', g', hj.comp H.isClosedEmbedding, hK'.shear (hθ 1), hs, hL'.shear (hθ 2), ht,
      hKL', ?_, rfl⟩, hr, hcov, ?_, fun x => ?_⟩
  · rw [H.surjective.range_comp, hcov']
  · rw [hKL, h0]
    exact (hsurj.range_comp fun x => ((j ∘ pantsTorus 0) x : Y)).symm
  · rw [hfg, h0]
    refine congrArg Subtype.val (congrArg (j ∘ pantsTorus 0) ?_)
    change _ = ((Torus.monomialMap (C.shear c).1 x).1, _)
    rw [C.monomialMap_shear]
    simp

/-- Every rational number is the slope of a solid torus. -/
theorem Gluing.exists_hasSlope (r : ℚ) : ∃ B : Gluing, B.HasSlope r := by
  obtain ⟨x, y, h⟩ := Rat.isCoprime_num_den r
  refine ⟨⟨!![(r.den : ℤ), -x; -r.num, -y], ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination -h
  · simp [Gluing.HasSlope, Rat.den_mul_eq_num]

variable {t : Fin 3 → ℚ} {Y : Type u} [TopologicalSpace Y]

/-- The three solid tori of a small Seifert manifold may be permuted. -/
theorem IsSmallSeifert.comp_perm (h : IsSmallSeifert t Y) (e : Equiv.Perm (Fin 3)) :
    IsSmallSeifert (t ∘ e) Y := by
  have hr {t : Fin 3 → ℚ} (h : IsSmallSeifert t Y) : IsSmallSeifert (t ∘ finRotate 3) Y := by
    obtain ⟨C, A, B, hC, hA, hB, hY⟩ := h
    exact ⟨A, B, C, hA, hB, hC, hY.rotate⟩
  have hs {t : Fin 3 → ℚ} (h : IsSmallSeifert t Y) : IsSmallSeifert (t ∘ Equiv.swap 1 2) Y := by
    obtain ⟨C, A, B, hC, hA, hB, hY⟩ := h
    exact ⟨C, B, A, hC, hB, hA, hY.swap⟩
  have he : ∀ e : Equiv.Perm (Fin 3), e = 1 ∨ e = finRotate 3 ∨ e = finRotate 3 * finRotate 3 ∨
      e = Equiv.swap 1 2 ∨ e = finRotate 3 * Equiv.swap 1 2 ∨
      e = finRotate 3 * finRotate 3 * Equiv.swap 1 2 := by decide
  obtain rfl | rfl | rfl | rfl | rfl | rfl := he e
  exacts [h, hr h, hr (hr h), hs h, hs (hr h), hs (hr (hr h))]

/-- Integers with sum zero may be added to the slopes. -/
theorem IsSmallSeifert.add_intCast (h : IsSmallSeifert t Y) {n : Fin 3 → ℤ} (hn : ∑ j, n j = 0) :
    IsSmallSeifert (fun j => t j + n j) Y := by
  obtain ⟨C, A, B, hC, hA, hB, hY⟩ := h
  have key {A : Gluing} {r : ℚ} (h : A.HasSlope r) (n : ℤ) : (A.shear (-n)).HasSlope (r + n) := by
    simp only [Gluing.HasSlope, Gluing.shear, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
    push_cast
    linear_combination h
  rw [Fin.sum_univ_three] at hn
  exact ⟨_, _, _, key hC _, key hA _, key hB _, hY.shear (by linarith)⟩

/-- The slopes may all be replaced by their negatives. -/
theorem IsSmallSeifert.neg (h : IsSmallSeifert t Y) : IsSmallSeifert (-t) Y := by
  obtain ⟨C, A, B, hC, hA, hB, K, L, f, g, hK, hL, hf, hg, hcov, hKL, hfg⟩ := h
  have key {A : Gluing} {r : ℚ} (h : A.HasSlope r) : A.mirror.HasSlope (-r) := by
    simp only [Gluing.HasSlope, Gluing.mirror, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
    push_cast
    linear_combination -h
  refine ⟨_, _, _, key hC, key hA, key hB, K, L, _, _, hK, hL, hf.mirror, hg.mirror, hcov, ?_,
    fun x => ?_⟩
  · rw [hKL]
    exact (((Equiv.refl Circle).prodCongr (Equiv.inv Circle)).surjective.range_comp
      fun x => (f x : Y)).symm
  · rw [hfg, C.monomialMap_mirror]
    simp

end FurtherProofs.GraphManifold

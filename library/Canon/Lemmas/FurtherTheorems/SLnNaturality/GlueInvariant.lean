/-
The exponents of a triangulated surface on its faces before and after a diagonal exchange.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FrameRotation
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange

/-!
# Glued exponents and diagonal exchanges

An exponent of the faces comes from the surface if it agrees along glued sides.  For exponents that
agree along the diagonal of a square this only depends on the values on the boundary of the square
and on the other faces, and it is preserved when these are turned by a quarter together with the
labels of the sides.

## Main results

* `FurtherTheorems.SLnNaturality.isGlueInvariant_faceExponent`: exponents of the surface agree along
  glued sides.
* `FurtherTheorems.SLnNaturality.isGlueInvariant_iff_of_rotate`: the quarter turn.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface Skein.SnakePaths DiagonalExchange

variable {n : ℕ} {S : Type*} [TopologicalSpace S] {F E : Type*}
  {lam lam' : IdealTriangulation S F E}

/-- The values of an exponent of the faces on a side. -/
def sideValue (x : F × SmallVertex n → ℤ) (p : F × Fin 3) (t : Set.Ioo 0 n) : ℤ :=
  x (p.1, sideVertex p.2 t t.2.1 t.2.2)

/-- The same position on a side, counted from the other end. -/
def oppositePosition (t : Set.Ioo 0 n) : Set.Ioo 0 n :=
  ⟨n - t, by have := t.2.1; have := t.2.2; exact ⟨by omega, by omega⟩⟩

/-- The coordinates of a small vertex on a side. -/
theorem sideVertex_coord (k : Fin 3) {j : ℕ} (h0 : 0 < j) (hj : j < n) :
    ((sideVertex k j h0 hj).1 k : ℕ) = j ∧ ((sideVertex k j h0 hj).1 (k + 1) : ℕ) = n - j ∧
      ((sideVertex k j h0 hj).1 (k + 2) : ℕ) = 0 := by
  have h : k + 1 ≠ k := by revert k; decide
  refine ⟨?_, ?_, ?_⟩ <;> rw [sideVertex_apply]
  · rw [if_pos rfl]
  · rw [if_neg h, if_pos rfl]
  · rw [if_neg (fin_three_ne k).1, if_neg (fin_three_ne k).2]

/-- A small vertex on a side. -/
theorem exists_eq_sideVertex {k : Fin 3} {b : SmallVertex n} (hb : (b.1 (k + 2) : ℕ) = 0) :
    ∃ t : Set.Ioo 0 n, (b.1 k : ℕ) = t ∧ (b.1 (k + 1) : ℕ) = n - t ∧
      b = sideVertex k t t.2.1 t.2.2 := by
  have hs := coord_sum k b
  have h1 := (b.1 k).2
  have h2 := (b.1 (k + 1)).2
  refine ⟨⟨b.1 k, by omega, h1⟩, rfl, by dsimp only; omega,
    Subtype.ext (funext fun i => Fin.ext ?_)⟩
  obtain ⟨e1, e2, e3⟩ := sideVertex_coord k (show 0 < (b.1 k : ℕ) by omega) h1
  rcases Surface.fin_three_cases k i with h | h | h <;> rw [h]
  · exact e1.symm
  · rw [e2]
    omega
  · rw [e3, hb]

/-- An exponent agrees along glued sides if its values on them are opposite to each other. -/
theorem isGlueInvariant_iff {x : F × SmallVertex n → ℤ} :
    IsGlueInvariant lam x ↔ ∀ p q : F × Fin 3, p ≠ q → lam.side p.1 p.2 = lam.side q.1 q.2 →
      ∀ t, sideValue x p t = sideValue x q (oppositePosition t) := by
  constructor
  · intro h p q hpq hs t
    obtain ⟨-, b2, b3⟩ := sideVertex_coord p.2 t.2.1 t.2.2
    obtain ⟨c1, -, c3⟩ := sideVertex_coord q.2 (oppositePosition t).2.1 (oppositePosition t).2.2
    exact h p.1 q.1 p.2 q.2 _ _ hpq hs b3 c3 (c1.trans b2.symm)
  · intro h f g k l b c hne hs hb hc hbc
    obtain ⟨t, -, b2, hb'⟩ := exists_eq_sideVertex hb
    obtain ⟨u, c1, -, hc'⟩ := exists_eq_sideVertex hc
    obtain rfl : u = oppositePosition t := Subtype.ext (c1.symm.trans (hbc.trans b2))
    rw [hb', hc']
    exact h (f, k) (g, l) hne hs t

/-- **Exponents of the surface agree along glued sides.** -/
theorem isGlueInvariant_faceExponent (a : lam.smallVertices n → ℤ) :
    IsGlueInvariant lam (faceExponent n lam a) := by
  intro f g k l b c hne hs hb hc hbc
  rw [faceExponent_apply, faceExponent_apply]
  have h1 := coord_sum k b
  have h2 := coord_sum l c
  have hp : ∀ {b c : SmallVertex n} {i j : Fin 3}, (b.1 i : ℕ) = c.1 j →
      (b.point : Fin 3 → ℝ) i = (c.point : Fin 3 → ℝ) j := fun h =>
    congrArg (fun m : ℕ => (m : ℝ) / n) h
  have h0 : ∀ {b : SmallVertex n} {i : Fin 3}, (b.1 i : ℕ) = 0 →
      (b.point : Fin 3 → ℝ) i = 0 := fun {b i} h => by
    show ((b.1 i : ℕ) : ℝ) / n = 0
    rw [h, Nat.cast_zero, zero_div]
  exact congrArg a (Subtype.ext (lam.faceMap_eq_faceMap_iff.2 (.inr ⟨k, l, hne, hs, h0 hb, h0 hc,
    hp hbc, hp (show (c.1 (l + 1) : ℕ) = b.1 k by omega)⟩)))

variable {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- Exponents that agree along a diagonal need only be compared along the other sides. -/
theorem isGlueInvariant_iff_of_mem (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    {x : F × SmallVertex n → ℤ} (hx : x ∈ squareLattice n f₁ f₂ k₁ k₂) :
    IsGlueInvariant lam x ↔ ∀ p q : F × Fin 3, p ≠ (f₁, k₁) → p ≠ (f₂, k₂) → q ≠ (f₁, k₁) →
      q ≠ (f₂, k₂) → p ≠ q → lam.side p.1 p.2 = lam.side q.1 q.2 →
        ∀ t, sideValue x p t = sideValue x q (oppositePosition t) := by
  rw [isGlueInvariant_iff]
  refine ⟨fun h p q _ _ _ _ => h p q, fun h p q hpq hs t => ?_⟩
  have hdiag : ∀ t, sideValue x (f₁, k₁) t = sideValue x (f₂, k₂) (oppositePosition t) := by
    intro t
    obtain ⟨-, b2, b3⟩ := sideVertex_coord k₁ t.2.1 t.2.2
    obtain ⟨c1, -, c3⟩ := sideVertex_coord k₂ (oppositePosition t).2.1 (oppositePosition t).2.2
    exact hx.2.2 _ _ b3 c3 (c1.trans b2.symm)
  have hopp : ∀ t : Set.Ioo 0 n, oppositePosition (oppositePosition t) = t := fun t =>
    Subtype.ext (Nat.sub_sub_self t.2.2.le)
  have hne : ((f₁, k₁) : F × Fin 3) ≠ (f₂, k₂) := fun e => hf (congrArg Prod.fst e)
  have hd₁ : ∀ q : F × Fin 3, lam.side q.1 q.2 = lam.side f₁ k₁ → q = (f₁, k₁) ∨ q = (f₂, k₂) :=
    fun q hq => (lam.side_le_two q (f₁, k₁) (f₂, k₂) hq hd).imp_right (Or.resolve_left · hne)
  by_cases hp₁ : p = (f₁, k₁)
  · subst hp₁
    obtain rfl := (hd₁ q hs.symm).resolve_left hpq.symm
    exact hdiag t
  by_cases hp₂ : p = (f₂, k₂)
  · subst hp₂
    obtain rfl := (hd₁ q (hs.symm.trans hd.symm)).resolve_right hpq.symm
    rw [hdiag, hopp]
  have hq : lam.side q.1 q.2 ≠ lam.side f₁ k₁ := fun h =>
    (hd₁ p (hs.trans h)).elim hp₁ hp₂
  exact h p q hp₁ hp₂ (by rintro rfl; exact hq rfl) (by rintro rfl; exact hq hd.symm) hpq hs t

variable [DecidableEq F]

/-- A diagonal exchange does not move the sides of the diagonal. -/
theorem perm_diagonal (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) :
    perm f₁ k₁ f₂ k₂ (f₁, k₁) = (f₁, k₁) ∧ perm f₁ k₁ f₂ k₂ (f₂, k₂) = (f₂, k₂) := by
  have h := squareSide_ne hf k₁ k₂
  exact ⟨perm_of_ne k₁ k₂ (h 0).1.symm (h 1).1.symm (h 2).1.symm (h 3).1.symm,
    perm_of_ne k₁ k₂ (h 0).2.symm (h 1).2.symm (h 2).2.symm (h 3).2.symm⟩

/-- **Glued exponents and diagonal exchanges.** -/
theorem isGlueInvariant_iff_of_rotate (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (h : ∀ p : F × Fin 3, lam'.side p.1 p.2 =
      lam.side (perm f₁ k₁ f₂ k₂ p).1 (perm f₁ k₁ f₂ k₂ p).2)
    {x y : F × SmallVertex n → ℤ} (hx : x ∈ squareLattice n f₁ f₂ k₁ k₂)
    (hy : y ∈ squareLattice n f₁ f₂ k₁ k₂)
    (hxy : boundaryValue f₁ f₂ k₁ k₂ x = rotateValue (boundaryValue f₁ f₂ k₁ k₂ y)) :
    IsGlueInvariant lam' x ↔ IsGlueInvariant lam y := by
  set σ := perm f₁ k₁ f₂ k₂
  have hσ : ∀ i, σ (squareSide f₁ f₂ k₁ k₂ i) = squareSide f₁ f₂ k₁ k₂ (i + 1) := fun i => by
    fin_cases i
    exacts [perm_fst_add_one k₁ k₂ hf, perm_fst_add_two k₁ k₂ hf, perm_snd_add_one k₁ k₂ hf,
      perm_snd_add_two k₁ k₂]
  obtain ⟨h1, h2⟩ : σ (f₁, k₁) = (f₁, k₁) ∧ σ (f₂, k₂) = (f₂, k₂) := perm_diagonal hf k₁ k₂
  have hd' : lam'.side f₁ k₁ = lam'.side f₂ k₂ := by
    rw [h (f₁, k₁), h (f₂, k₂), h1, h2]
    exact hd
  have hval : ∀ p : F × Fin 3, p ≠ (f₁, k₁) → p ≠ (f₂, k₂) → ∀ t,
      sideValue x p t = sideValue y (σ p) t := fun p hp₁ hp₂ t => by
    by_cases hp : ∃ i, squareSide f₁ f₂ k₁ k₂ i = p
    · obtain ⟨i, rfl⟩ := hp
      rw [hσ]
      exact congrFun (congrFun (congrArg Prod.fst hxy) i) t
    · push Not at hp
      have hpf : ¬(p.1 = f₁ ∨ p.1 = f₂) := by
        obtain ⟨f, k⟩ := p
        rintro (rfl | rfl)
        · rcases Surface.fin_three_cases k₁ k with rfl | rfl | rfl
          exacts [hp₁ rfl, hp 0 rfl, hp 1 rfl]
        · rcases Surface.fin_three_cases k₂ k with rfl | rfl | rfl
          exacts [hp₂ rfl, hp 2 rfl, hp 3 rfl]
      rw [show σ p = p from perm_of_ne k₁ k₂ (hp 0).symm (hp 1).symm (hp 2).symm (hp 3).symm]
      have e := congrFun (congrArg Prod.snd hxy) (p.1, sideVertex p.2 t t.2.1 t.2.2)
      exact (if_neg hpf).symm.trans (e.trans (if_neg hpf))
  have hne₁ : ∀ p, σ p ≠ (f₁, k₁) ↔ p ≠ (f₁, k₁) := fun p => by
    rw [← σ.injective.ne_iff (x := p), h1]
  have hne₂ : ∀ p, σ p ≠ (f₂, k₂) ↔ p ≠ (f₂, k₂) := fun p => by
    rw [← σ.injective.ne_iff (x := p), h2]
  rw [isGlueInvariant_iff_of_mem hf hd hy, isGlueInvariant_iff_of_mem hf hd' hx, Iff.comm,
    ← σ.forall_congr_right]
  refine forall_congr' fun p => ?_
  rw [← σ.forall_congr_right]
  refine forall_congr' fun q => ?_
  rw [hne₁, hne₂, hne₁, hne₂, σ.injective.ne_iff, h, h]
  refine forall_congr' fun hp₁ => forall_congr' fun hp₂ => forall_congr' fun hq₁ =>
    forall_congr' fun hq₂ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun t => ?_
  rw [hval p hp₁ hp₂, hval q hq₁ hq₂]

end FurtherTheorems.SLnNaturality

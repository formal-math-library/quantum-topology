/-
The degrees on the bimodules of words and on their trace quotients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylTowers

/-!
# Degrees

The variables have degree two and each letter lowers the degree by one: the element
`1 ⊗ u + xᵢ ⊗ v` of a thick edge has degree `d` when `u` has degree `d + 1` and `v` degree
`d - 1`. The trace quotient is moved down by `(N - 1) k`, which makes it symmetric about zero.

* `GlFoam.Vinyl.homogeneousPart`, `GlFoam.Vinyl.tracePart`: the two gradings.
* `GlFoam.Vinyl.variable_smul_mem_homogeneousPart`: the variables raise the degree by two.
* `GlFoam.Vinyl.towerEquiv_mem_homogeneousPart_iff`, `GlFoam.Vinyl.map_towerTrace`: they are the
  gradings of the towers.
-/

open MvPolynomial Soergel.BimoduleComplex

namespace GlFoam

namespace Vinyl

variable {k m : ℕ}

/-- The elements `1 ⊗ u + xᵢ ⊗ v` of a thick edge with `u` in the part of degree `d + 1` and `v`
in that of degree `d - 1`. -/
noncomputable def thickPart (i j : Fin k) {M : Bimodule k} (P : ℤ → Submodule ℚ M) (d : ℤ) :
    Submodule ℚ (thick i j M) :=
  (P (d + 1)).comap thick.fst.toRatLinearMap ⊓ (P (d - 1)).comap thick.snd.toRatLinearMap

/-- Degree `d` of a thick edge means degrees `d + 1` and `d - 1` of the two coefficients. -/
theorem mem_thickPart {i j : Fin k} {M : Bimodule k} {P : ℤ → Submodule ℚ M} {d : ℤ}
    {u : thick i j M} :
    u ∈ thickPart i j P d ↔ thick.fst u ∈ P (d + 1) ∧ thick.snd u ∈ P (d - 1) :=
  Iff.rfl

/-- The elements of one degree of the bimodule of a word. -/
noncomputable def homogeneousPart :
    ∀ (w : List ℕ), ℤ → Submodule ℚ (bottSamelson k w)
  | [], d => (Soergel.polyPiece ℚ k d).comap
      (toPolynomial (k := k)).toAddMonoidHom.toRatLinearMap
  | a :: w, d =>
    if h : a + 1 < k then
      (thickPart ⟨a, by omega⟩ ⟨a + 1, h⟩ (homogeneousPart w) d).comap
        ((consEquiv w h).restrictScalars ℚ).toLinearMap
    else
      (homogeneousPart w d).comap
        ((eqEquiv (bottSamelson_cons_of_le h)).restrictScalars ℚ).toLinearMap

/-- On the empty word the grading is that of polynomials. -/
theorem mem_homogeneousPart_nil {d : ℤ} {u : bottSamelson k []} :
    u ∈ homogeneousPart [] d ↔ toPolynomial u ∈ Soergel.polyPiece ℚ k d :=
  Iff.rfl

/-- Below a letter the two coefficients are one degree above and below. -/
theorem mem_homogeneousPart_cons {a : ℕ} {w : List ℕ} (h : a + 1 < k) {d : ℤ}
    {u : bottSamelson k (a :: w)} :
    u ∈ homogeneousPart (a :: w) d ↔
      thick.fst (consEquiv w h u) ∈ homogeneousPart w (d + 1) ∧
        thick.snd (consEquiv w h u) ∈ homogeneousPart w (d - 1) := by
  rw [homogeneousPart, dif_pos h]
  exact Iff.rfl

/-- A letter out of range does not change the grading. -/
theorem mem_homogeneousPart_cons_of_le {a : ℕ} {w : List ℕ} (h : ¬ a + 1 < k) {d : ℤ}
    {u : bottSamelson k (a :: w)} :
    u ∈ homogeneousPart (a :: w) d ↔
      eqEquiv (bottSamelson_cons_of_le h) u ∈ homogeneousPart w d := by
  rw [homogeneousPart, dif_neg h]
  exact Iff.rfl

/-- The variables raise the degree by two. -/
theorem variable_smul_mem_homogeneousPart : ∀ (w : List ℕ) (x : Fin k ⊕ Fin k) {d : ℤ}
    {u : bottSamelson k w}, u ∈ homogeneousPart w d →
    (X x : Sides k) • u ∈ homogeneousPart w (d + 2)
  | [], x, d, u, hu => by
    rw [mem_homogeneousPart_nil] at hu ⊢
    refine Eq.subst (motive := fun q => q ∈ Soergel.polyPiece ℚ k (d + 2))
      (toPolynomial_smul (X x) u).symm ?_
    cases x <;> simpa [fold] using Soergel.X_mul_mem_polyPiece ℚ k _ d _ hu
  | a :: w, x, d, u, hu => by
    by_cases h : a + 1 < k
    · rw [mem_homogeneousPart_cons h] at hu ⊢
      rw [map_smul]
      generalize consEquiv w h u = v at hu ⊢
      obtain ⟨h₀, h₁⟩ := hu
      have e₁ : d + 1 + 2 = d + 2 + 1 := by ring
      have e₂ : d - 1 + 2 = d + 2 - 1 := by ring
      have e₃ : d - 1 + 2 + 2 = d + 2 + 1 := by ring
      have e₄ : d + 1 = d + 2 - 1 := by ring
      have f₀ : ∀ y, (X y : Sides k) • thick.fst v ∈ homogeneousPart w (d + 2 + 1) := fun y =>
        e₁ ▸ variable_smul_mem_homogeneousPart w y h₀
      have f₁ : ∀ y, (X y : Sides k) • thick.snd v ∈ homogeneousPart w (d + 2 - 1) := fun y =>
        e₂ ▸ variable_smul_mem_homogeneousPart w y h₁
      have hsum : sumLeft ⟨a, by omega⟩ ⟨a + 1, h⟩ • thick.fst v ∈
          homogeneousPart w (d + 2 + 1) := by
        rw [sumLeft, add_smul]
        exact add_mem (f₀ _) (f₀ _)
      have hsum' : sumLeft ⟨a, by omega⟩ ⟨a + 1, h⟩ • thick.snd v ∈
          homogeneousPart w (d + 2 - 1) := by
        rw [sumLeft, add_smul]
        exact add_mem (f₁ _) (f₁ _)
      have hprod : prodLeft ⟨a, by omega⟩ ⟨a + 1, h⟩ • thick.snd v ∈
          homogeneousPart w (d + 2 + 1) := by
        rw [prodLeft, mul_smul]
        exact e₃ ▸ variable_smul_mem_homogeneousPart w _
          (variable_smul_mem_homogeneousPart w _ h₁)
      rw [e₄] at h₀
      rcases x with p | p
      · by_cases hi : p = ⟨a, by omega⟩
        · subst hi
          rw [thick.variable_left_self, thick.fst_mk, thick.snd_mk]
          exact ⟨neg_mem hprod, add_mem h₀ hsum'⟩
        by_cases hj : p = ⟨a + 1, h⟩
        · subst hj
          rw [thick.variable_left_other (by simp), thick.fst_mk, thick.snd_mk]
          exact ⟨add_mem hsum hprod, neg_mem h₀⟩
        rw [thick.variable_left_of_ne hi hj, thick.fst_mk, thick.snd_mk]
        exact ⟨f₀ _, f₁ _⟩
      · rw [thick.variable_right, thick.fst_mk, thick.snd_mk]
        exact ⟨f₀ _, f₁ _⟩
    · rw [mem_homogeneousPart_cons_of_le h] at hu ⊢
      rw [map_smul]
      exact variable_smul_mem_homogeneousPart w x hu

/-- The grading of a word on the strands is that of its tower. -/
theorem towerEquiv_mem_homogeneousPart_iff (v : List (Fin (m - 1))) {d : ℤ}
    {x : (bsOn v (Soergel.regular ℚ m)).carrier} :
    towerEquiv v x ∈ homogeneousPart (v.map Fin.val) d ↔
      x ∈ (bsOn v (Soergel.regular ℚ m)).piece d 0 := by
  induction v generalizing d with
  | nil =>
    show toPolynomial (regularTower m x) ∈ Soergel.polyPiece ℚ m d ↔
      x ∈ (if (0 : ℤ) = 0 then Soergel.polyPiece ℚ m d else ⊥)
    rw [if_pos rfl]
    exact Iff.rfl
  | cons i v ih =>
    have h : (i : ℕ) + 1 < m := by omega
    show _ ∈ homogeneousPart ((i : ℕ) :: v.map Fin.val) d ↔ _
    rw [mem_homogeneousPart_cons h]
    have e : consEquiv (v.map Fin.val) h (towerEquiv (i :: v) x) =
        thickTower (Soergel.lo m i) (Soergel.hi m i) (towerEquiv v) x :=
      (consEquiv (v.map Fin.val) h).apply_symm_apply _
    refine (iff_of_eq (congrArg (fun z => thick.fst z ∈ homogeneousPart (v.map Fin.val) (d + 1) ∧
      thick.snd z ∈ homogeneousPart (v.map Fin.val) (d - 1)) e)).trans ?_
    exact and_congr ih ih

/-- The classes of one degree in the trace quotient: those of the invariant elements of that
degree plus `(N - 1) k`. -/
noncomputable def tracePart (N : ℕ) (w : List ℕ) (d : ℤ) :
    Submodule ℚ (traceQuotient N (bottSamelson k w)) :=
  ((homogeneousPart w (d + ((N : ℤ) - 1) * k)).comap
      ((invariants (bottSamelson k w)).subtype.restrictScalars ℚ)).map
    ((pairingKernel N (bottSamelson k w)).mkQ.restrictScalars ℚ)

/-- The grading of the trace quotient is that of the tower. -/
theorem map_towerTrace (N : ℕ) (v : List (Fin (m - 1))) (d : ℤ) :
    (((bsOn v (Soergel.regular ℚ m)).piece (d + ((N : ℤ) - 1) * m) 0).comap
        (towerCycles v).subtype).map (towerTrace N v) = tracePart N (v.map Fin.val) d := by
  ext u
  simp only [tracePart, Submodule.mem_map, Submodule.mem_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨_, towerEquiv_mem_invariants_iff.2 x.2⟩,
      (towerEquiv_mem_homogeneousPart_iff v).2 hx, rfl⟩
  · rintro ⟨⟨y, hy⟩, hd, rfl⟩
    obtain ⟨x, rfl⟩ := (towerEquiv v).surjective y
    exact ⟨⟨x, towerEquiv_mem_invariants_iff.1 hy⟩,
      (towerEquiv_mem_homogeneousPart_iff v).1 hd, rfl⟩

end Vinyl

end GlFoam

import Canon.Lemmas.Cluster.FlipRun
import Canon.Lemmas.FockGoncharov.Transition.PositiveMinors

/-!
# The minors of four flags along a flip

Let four frames `A, B, C, D` follow each other counterclockwise.  After `i` steps of the flip of
the diagonal `AC` a vertex of the quadrilateral carries a minor of the four frames; only the
centres of a step change theirs, and they do by the octahedron relation.

## Main statements

* `GarsideBaxter.DonaldsonThomas.stageMinor`: the minor of a vertex after some steps.
* `GarsideBaxter.DonaldsonThomas.stageMinor_succ`: a vertex that is not a centre keeps it.
* `GarsideBaxter.DonaldsonThomas.stageMinor_exchange`: the octahedron relation at a centre.
-/

open Cluster Cluster.FlipSeed FockGoncharov

namespace GarsideBaxter.DonaldsonThomas

/-- The total weight at the two corners off the old diagonal of a vertex after `i` steps. -/
def stageExcess (m i : ℤ) (p : ℤ × ℤ) : ℤ :=
  let f := max (max p.2 (-p.2)) (min (i + 1) (m - max (p.1 - p.2) (p.2 - p.1)))
  f - (f - p.2) % 2

/-- The weights at the four corners of a vertex after `i` steps. -/
def stageWeight (m i : ℤ) (p : ℤ × ℤ) : Fin 4 → ℕ :=
  ![((m - p.1 + p.2 - stageExcess m i p) / 2).toNat, ((stageExcess m i p + p.2) / 2).toNat,
    ((m + p.1 - p.2 - stageExcess m i p) / 2).toNat, ((stageExcess m i p - p.2) / 2).toNat]

variable {K : Type*} [Field K] {m : ℕ}

/-- The minor of a vertex after `i` steps. -/
def stageMinor (G : Fin 4 → Matrix (Fin m) (Fin m) K) (i : ℕ) (p : ℤ × ℤ) : K :=
  quadMinor (G 0) (G 1) (G 2) (G 3) (stageWeight m i p 0) (stageWeight m i p 1)
    (stageWeight m i p 2) (stageWeight m i p 3)

/-- The minor at given weights is that of a vertex whose weights they are. -/
theorem stageMinor_eq (G : Fin 4 → Matrix (Fin m) (Fin m) K) {i : ℕ} {p : ℤ × ℤ} {a b c d : ℕ}
    (h : a + b + c + d = m) (hb : (b : ℤ) - d = p.2) (hc : (c : ℤ) - a = p.1 - p.2)
    (he : (b : ℤ) + d = stageExcess m i p) :
    stageMinor G i p = quadMinor (G 0) (G 1) (G 2) (G 3) a b c d := by
  simp only [stageMinor, stageWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ← he]
  congr 1 <;> omega

/-- A centre of a step changes, no other vertex does. -/
theorem stageMinor_succ (G : Fin 4 → Matrix (Fin m) (Fin m) K) {i : ℕ} {p : ℤ × ℤ}
    (hp : InQuad (m : ℤ) p) (hn : ¬InStep (m : ℤ) ((i : ℤ) + 1) p) :
    stageMinor G (i + 1) p = stageMinor G i p := by
  have he : stageExcess m ((i + 1 : ℕ) : ℤ) p = stageExcess m i p := by
    obtain ⟨σ, x⟩ := p
    simp only [InQuad, InStep] at hp hn
    simp only [stageExcess]
    push_cast
    omega
  simp only [stageMinor, stageWeight, he]

/-- The two monomials at a centre `k`: the neighbours on its line and the two others. -/
def squareSum (G : Fin 4 → Matrix (Fin m) (Fin m) K) (i : ℕ) (k : ℤ × ℤ) : K :=
  stageMinor G i (k.1 + 2, k.2 + 1) * stageMinor G i (k.1 - 2, k.2 - 1) +
    stageMinor G i (k.1, k.2 + 1) * stageMinor G i (k.1, k.2 - 1)

/-- The neighbours of a centre are vertices. -/
theorem inQuad_neighbours {i : ℕ} {k : ℤ × ℤ}
    (hk : InStep (m : ℤ) ((i : ℤ) + 1) k) :
    InQuad (m : ℤ) (k.1 + 2, k.2 + 1) ∧ InQuad (m : ℤ) (k.1 - 2, k.2 - 1) ∧
      InQuad (m : ℤ) (k.1, k.2 + 1) ∧ InQuad (m : ℤ) (k.1, k.2 - 1) := by
  simp only [InStep] at hk
  simp only [InQuad]
  omega

/-- The weights off the diagonal at a centre and its neighbours. -/
theorem stageExcess_centre {i : ℕ} {σ y : ℤ} (hk : InStep (m : ℤ) ((i : ℤ) + 1) (σ, y)) :
    stageExcess m i (σ, y) = i ∧ stageExcess m ((i + 1 : ℕ) : ℤ) (σ, y) = i + 2 ∧
      stageExcess m i (σ, y + 1) = i + 1 ∧ stageExcess m i (σ, y - 1) = i + 1 ∧
      stageExcess m i (σ + 2, y + 1) = i + 1 ∧ stageExcess m i (σ - 2, y - 1) = i + 1 := by
  simp only [InStep] at hk
  simp only [stageExcess]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The octahedron relation at a centre.** -/
theorem stageMinor_exchange (G : Fin 4 → Matrix (Fin m) (Fin m) K) {i : ℕ}
    {k : ℤ × ℤ} (hk : InStep (m : ℤ) ((i : ℤ) + 1) k)
    (h0 : stageMinor G i (k.1, k.2 + 1) ≠ 0) :
    stageMinor G i k * stageMinor G (i + 1) k = squareSum G i k := by
  obtain ⟨σ, y⟩ := k
  obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅⟩ := stageExcess_centre hk
  simp only [InStep] at hk
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = ((m : ℤ) - σ + y - i) / 2 - 1 := ⟨_, Int.toNat_of_nonneg
    (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = ((i : ℤ) + y) / 2 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = ((m : ℤ) + σ - y - i) / 2 - 1 := ⟨_, Int.toNat_of_nonneg
    (by omega)⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = ((i : ℤ) - y) / 2 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have la : 2 * (a : ℤ) = m - σ + y - i - 2 := by omega
  have lb : 2 * (b : ℤ) = i + y := by omega
  have lc : 2 * (c : ℤ) = m + σ - y - i - 2 := by omega
  have ld : 2 * (d : ℤ) = i - y := by omega
  clear hk ha hb hc hd
  have hs : a + b + c + d + 2 = m := by omega
  have E : ∀ (j : ℕ) (p : ℤ × ℤ) (a' b' c' d' : ℕ), a' + b' + c' + d' = m →
      (b' : ℤ) - d' = p.2 → (c' : ℤ) - a' = p.1 - p.2 →
      (b' : ℤ) + d' = stageExcess m j p →
      stageMinor G j p = quadMinor (G 0) (G 1) (G 2) (G 3) a' b' c' d' :=
    fun j p a' b' c' d' h₁ h₂ h₃ h₄ => stageMinor_eq G h₁ h₂ h₃ h₄
  have f₀ := E i (σ, y) (a + 1) b (c + 1) d (by omega) (by omega) (by omega) (by rw [e₀]; omega)
  have f₁ := E (i + 1) (σ, y) a (b + 1) c (d + 1) (by omega) (by omega) (by omega)
    (by rw [e₁]; omega)
  have f₂ := E i (σ, y + 1) (a + 1) (b + 1) c d (by omega) (by omega) (by omega)
    (by rw [e₂]; omega)
  have f₃ := E i (σ, y - 1) a b (c + 1) (d + 1) (by omega) (by omega) (by omega)
    (by rw [e₃]; omega)
  have f₄ := E i (σ + 2, y + 1) a (b + 1) (c + 1) d (by omega) (by omega) (by omega)
    (by rw [e₄]; omega)
  have f₅ := E i (σ - 2, y - 1) (a + 1) b c (d + 1) (by omega) (by omega) (by omega)
    (by rw [e₅]; omega)
  have hrel := quadMinor_octahedron (G 0) (G 1) (G 2) (G 3) hs
    fun h => h0 (f₂.trans h)
  rw [← f₀, ← f₁, ← f₂, ← f₃, ← f₄, ← f₅] at hrel
  rw [squareSum]
  linear_combination hrel

end GarsideBaxter.DonaldsonThomas

import Canon.Lemmas.Links2.Paragroup.SimpleEdges
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Biunitarity from orthonormal rows

When there are as many paths either way around the square, the blocks of a connection are square
matrices, and orthonormal rows suffice for biunitarity. For a connection that is given on the cells
with upper left corner in `V₀` and extended by renormalisation this is a condition on finite sums.

## Main results

* `Published2.Paragroup.FourGraphs.isBiunitary_of_rows`
* `Published2.Paragroup.FourGraphs.isBiunitary_renormalized`
* `Published2.Paragroup.FourGraphs.sum_eq_zero_of_isBiunitary`: the converse, off the diagonal.
-/

open scoped ComplexConjugate Matrix

namespace Published2.Paragroup.FourGraphs

variable {V W : Type} {Γ : FourGraphs V W} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Biunitarity when there are as many paths either way around the square: it is enough that the
rows of every block are orthonormal. -/
theorem isBiunitary_of_rows (h : Γ.IsSimple) (α : Γ.Connection) (f : V → V → W → W → ℂ)
    (hα : ∀ ⦃a b : V⦄ ⦃c d : W⦄ (k : Fin (Γ.upper.adj a b)) (m : Γ.Edge a c) (n : Γ.Edge b d)
      (l : Fin (Γ.lower.adj c d)), α k m n l = f a b c d)
    (hcard : ∀ a d, ∑ c, Fintype.card (Γ.Edge a c) * Γ.lower.adj c d =
      ∑ b, Γ.upper.adj a b * Fintype.card (Γ.Edge b d))
    (hrow : ∀ a d c c', Fintype.card (Γ.Edge a c) * Γ.lower.adj c d ≠ 0 →
      Fintype.card (Γ.Edge a c') * Γ.lower.adj c' d ≠ 0 →
      ∑ b, (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) * (f a b c d * conj (f a b c' d)) =
        if c = c' then 1 else 0)
    (hmirror : ∀ a b c d, Γ.upper.adj a b * Fintype.card (Γ.Edge a c) * Fintype.card (Γ.Edge b d) *
      Γ.lower.adj c d ≠ 0 → f b a d c =
        (√(Γ.upperWeight a * Γ.lowerWeight d / (Γ.upperWeight b * Γ.lowerWeight c)) : ℝ) *
          conj (f a b c d)) :
    α.IsBiunitary := by
  have key (a : V) (d : W) : α.block a d * (α.block a d)ᴴ = 1 := by
    ext ⟨c, m, l⟩ ⟨c', m', l'⟩
    have hc : Fintype.card (Γ.Edge a c) * Γ.lower.adj c d ≠ 0 :=
      mul_ne_zero ((Fintype.card_pos_iff.2 ⟨m⟩).ne') (l.pos).ne'
    have hc' : Fintype.card (Γ.Edge a c') * Γ.lower.adj c' d ≠ 0 :=
      mul_ne_zero ((Fintype.card_pos_iff.2 ⟨m'⟩).ne') (l'.pos).ne'
    rw [block_mul_conjTranspose_apply α f hα, hrow a d c c' hc hc', Matrix.one_apply]
    refine if_congr ⟨?_, fun e => congrArg Sigma.fst e⟩ rfl rfl
    rintro rfl
    have := h.subsingleton_edge a c
    have := h.subsingleton_lower c d
    rw [Subsingleton.elim m m', Subsingleton.elim l l']
  refine ⟨key, fun a d => ?_, fun a b c d k m n l => ?_⟩
  · refine (Matrix.mul_eq_one_comm_of_card_eq _ _ _ ?_).1 (key a d)
    simpa [Fintype.card_sigma] using hcard a d
  · rw [hα, hα]
    exact hmirror a b c d (mul_ne_zero (mul_ne_zero (mul_ne_zero k.pos.ne'
      ((Fintype.card_pos_iff.2 ⟨m⟩).ne')) ((Fintype.card_pos_iff.2 ⟨n⟩).ne')) l.pos.ne')

omit [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- The product of two rows of a block of mirrored cells. -/
theorem sum_mirrored (g : V → V → W → W → ℂ) (a : V) (d c c' : W) :
    ∑ b, (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) *
      ((√(Γ.upperWeight b * Γ.lowerWeight c / (Γ.upperWeight a * Γ.lowerWeight d)) : ℝ) *
        conj (g b a d c) *
        conj ((√(Γ.upperWeight b * Γ.lowerWeight c' /
          (Γ.upperWeight a * Γ.lowerWeight d)) : ℝ) * conj (g b a d c'))) =
      (√(Γ.lowerWeight c * Γ.lowerWeight c') / (Γ.upperWeight a * Γ.lowerWeight d) : ℝ) *
        ∑ b, (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) *
          (Γ.upperWeight b * (conj (g b a d c) * g b a d c')) := by
  have hpa := Γ.upperWeight_pos a
  have hpd := Γ.lowerWeight_pos d
  have hpc := Γ.lowerWeight_pos c
  have hpc' := Γ.lowerWeight_pos c'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hpb := Γ.upperWeight_pos b
  have key : √(Γ.upperWeight b * Γ.lowerWeight c / (Γ.upperWeight a * Γ.lowerWeight d)) *
      √(Γ.upperWeight b * Γ.lowerWeight c' / (Γ.upperWeight a * Γ.lowerWeight d)) =
      √(Γ.lowerWeight c * Γ.lowerWeight c') / (Γ.upperWeight a * Γ.lowerWeight d) *
        Γ.upperWeight b := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (mul_pos hpa hpd).le,
      ← Real.sqrt_div (by positivity), ← Real.sqrt_sq hpb.le, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_sq hpb.le, Real.sqrt_sq (mul_pos hpa hpd).le]
    field_simp
  rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  have := congrArg (fun x : ℝ => (x : ℂ)) key
  push_cast at this ⊢
  linear_combination (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) * conj (g b a d c) *
    g b a d c' * this

/-- The orthogonality relations for the values `g` of a biunitary connection on the cells whose
upper left corner is in `V₀`. -/
theorem sum_eq_zero_of_isBiunitary (g : V → V → W → W → ℂ)
    (h : (Connection.renormalized (Γ := Γ) fun a b c d _ _ _ _ => g a b c d).IsBiunitary)
    {a : V} {d c c' : W} (m : Γ.Edge a c) (l : Fin (Γ.lower.adj c d)) (m' : Γ.Edge a c')
    (l' : Fin (Γ.lower.adj c' d)) (hc : c ≠ c') :
    (Γ.upper.side a = false → ∑ b, (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) *
      (g a b c d * conj (g a b c' d)) = 0) ∧
    (Γ.upper.side a = true → ∑ b, (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) *
      (Γ.upperWeight b * (conj (g b a d c) * g b a d c')) = 0) := by
  have h1 := (block_mul_conjTranspose_apply _ (fun a b c d => if Γ.upper.side a = false then
    g a b c d else (√(Γ.upperWeight b * Γ.lowerWeight c /
      (Γ.upperWeight a * Γ.lowerWeight d)) : ℝ) * conj (g b a d c)) (fun _ _ _ _ _ _ _ _ => rfl)
    a d ⟨c, m, l⟩ ⟨c', m', l'⟩).symm.trans
    ((congrFun (congrFun (h.block_mul_conjTranspose a d) ⟨c, m, l⟩) ⟨c', m', l'⟩).trans
      (Matrix.one_apply_ne fun e => hc (congrArg Sigma.fst e)))
  refine ⟨fun ha => by simpa [ha] using h1, fun ha => ?_⟩
  simp only [ha, Bool.true_eq_false, if_false] at h1
  rw [sum_mirrored] at h1
  refine (mul_eq_zero.1 h1).resolve_left ?_
  have hpa := Γ.upperWeight_pos a
  have hpd := Γ.lowerWeight_pos d
  have hpc := Γ.lowerWeight_pos c
  have hpc' := Γ.lowerWeight_pos c'
  exact Complex.ofReal_ne_zero.2 (by positivity)

/-- Biunitarity of a connection that is given by the values `g` on the cells whose upper left corner
is in `V₀` and extended by renormalisation: the rows of these cells are orthonormal, and so are,
with the weights, the rows of the mirrored cells. -/
theorem isBiunitary_renormalized (h : Γ.IsSimple) (g : V → V → W → W → ℂ)
    (hcard : ∀ a d, ∑ c, Fintype.card (Γ.Edge a c) * Γ.lower.adj c d =
      ∑ b, Γ.upper.adj a b * Fintype.card (Γ.Edge b d))
    (hrow : ∀ a d c c', Γ.upper.side a = false →
      Fintype.card (Γ.Edge a c) * Γ.lower.adj c d ≠ 0 →
      Fintype.card (Γ.Edge a c') * Γ.lower.adj c' d ≠ 0 →
      ∑ b, (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) * (g a b c d * conj (g a b c' d)) =
        if c = c' then 1 else 0)
    (hcol : ∀ a d c c', Γ.upper.side a = true →
      Fintype.card (Γ.Edge a c) * Γ.lower.adj c d ≠ 0 →
      Fintype.card (Γ.Edge a c') * Γ.lower.adj c' d ≠ 0 →
      ∑ b, (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) *
        (Γ.upperWeight b * (conj (g b a d c) * g b a d c')) =
        if c = c' then (Γ.upperWeight a * Γ.lowerWeight d / Γ.lowerWeight c : ℂ) else 0) :
    (Connection.renormalized (Γ := Γ) fun a b c d _ _ _ _ => g a b c d).IsBiunitary := by
  refine isBiunitary_of_rows h _ (fun a b c d => if Γ.upper.side a = false then g a b c d else
    (√(Γ.upperWeight b * Γ.lowerWeight c / (Γ.upperWeight a * Γ.lowerWeight d)) : ℝ) *
      conj (g b a d c)) (fun _ _ _ _ _ _ _ _ => rfl) hcard (fun a d c c' hc hc' => ?_)
    fun a b c d hne => ?_
  · cases ha : Γ.upper.side a
    · simpa using hrow a d c c' ha hc hc'
    · have hpa := Γ.upperWeight_pos a
      have hpd := Γ.lowerWeight_pos d
      have hpc := Γ.lowerWeight_pos c
      simp only [Bool.true_eq_false, if_false]
      rw [sum_mirrored, hcol a d c c' ha hc hc']
      split_ifs with hcc
      · subst hcc
        rw [Real.sqrt_mul_self hpc.le]
        have : Γ.lowerWeight c / (Γ.upperWeight a * Γ.lowerWeight d) *
            (Γ.upperWeight a * Γ.lowerWeight d / Γ.lowerWeight c) = 1 := by
          field_simp
        exact_mod_cast this
      · rw [mul_zero]
  · simp only [ne_eq, mul_eq_zero, not_or] at hne
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hne
    obtain ⟨m⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h2)
    obtain ⟨n⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h3)
    exact Connection.renormalized_cast (fun a b c d _ _ _ _ => g a b c d)
      ⟨0, Nat.pos_of_ne_zero h1⟩ m n ⟨0, Nat.pos_of_ne_zero h4⟩

end Published2.Paragroup.FourGraphs

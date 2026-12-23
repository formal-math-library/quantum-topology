/-
The normalised gradings of a doubly pointed diagram are unique.
-/
import Canon.Lemmas.FloerAnalysis.Grid.BigradedSymmetry
import Canon.Lemmas.FloerAnalysis.MINUS.KnotGradings

/-!
# Uniqueness of the normalised gradings

Two pairs of normalised gradings of one complex `CF⁻` differ by constants as soon as any two
generators are joined by a class with an index and with multiplicities at the basepoints.  The
top class fixes the constant of the Maslov grading.  The totals of the bigraded hat homology are
then symmetric about two centres, so they are periodic with twice the difference of the centres;
as they are supported at finitely many values, one non-zero group makes the centres equal.

## Main results

* `KnotFloer.IsUpsilon.eq_zero_of_symmetric_totals`: two centres of symmetry agree.
* `KnotFloer.IsUpsilon.eq_of_isGrading`: the gradings are unique.
-/

open HeegaardFloer Module
open scoped Manifold ContDiff

noncomputable section

namespace KnotFloer.IsUpsilon

section Totals

variable {G : Type*} [Finite G] {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {M : G → ℤ}
  {A : G → Fin 1 → ℚ}

omit [Finite G] in
/-- A bidegree without generators has no homology. -/
private theorem subsingleton_bigradedHomology {e : ℤ} {s : Fin 1 → ℚ}
    (h : ∀ x, ¬ (M x = e ∧ A x = s)) : Subsingleton (bigradedHomology δ M A e s) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => ?_)
  have hv : (v : G →₀ ZMod 2) = 0 := Finsupp.ext fun y => by
    by_contra hy
    exact h y ((Finsupp.mem_supported _ _).1 v.2.1 (Finsupp.mem_support_iff.2 hy))
  rw [show v = 0 from Subtype.ext hv]
  exact zero_mem _

/-- A group that is not zero makes the total over the Maslov gradings non-zero. -/
private theorem total_ne_zero {e : ℤ} {s : Fin 1 → ℚ}
    (h : Nontrivial (bigradedHomology δ M A e s)) :
    ∑ᶠ k : ℤ, finrank (ZMod 2) (bigradedHomology δ M A k s) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfi : Module.Finite (ZMod 2) (bigradedHomology δ M A e s) :=
    Module.Finite.of_surjective
      (Submodule.mkQ _ : ↥(bigradedPiece M A e s ⊓ LinearMap.ker δ) →ₗ[ZMod 2]
        bigradedHomology δ M A e s) (Submodule.mkQ_surjective _)
  have hfin : (Function.support fun k : ℤ =>
      finrank (ZMod 2) (bigradedHomology δ M A k s)).Finite := by
    refine (Set.finite_range M).subset fun k hk => ?_
    by_contra hne
    have := subsingleton_bigradedHomology (δ := δ) (A := A) (s := s)
      fun x hx => hne ⟨x, hx.1⟩
    exact hk Module.finrank_zero_of_subsingleton
  have hpos : 0 < finrank (ZMod 2) (bigradedHomology δ M A e s) := Module.finrank_pos
  exact (Nat.lt_of_lt_of_le hpos
    (single_le_finsum e hfin fun _ => Nat.zero_le _)).ne'

/-- **Two centres of symmetry agree.** -/
theorem eq_zero_of_symmetric_totals {b : ℚ}
    (hT : ∀ s : ℚ, ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ M A e fun _ => s) =
      ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ M A e fun _ => -s))
    (hT' : ∀ s : ℚ, ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ M A e fun _ => b + s) =
      ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ M A e fun _ => b + -s))
    {e : ℤ} {s₀ : ℚ} (hne : Nontrivial (bigradedHomology δ M A e fun _ => s₀)) : b = 0 := by
  set T : ℚ → ℕ := fun s => ∑ᶠ k : ℤ, finrank (ZMod 2) (bigradedHomology δ M A k fun _ => s)
    with hTdef
  have hper : ∀ s, T (s + 2 * b) = T s := fun s => by
    have h1 : T (b + (b + s)) = T (b + -(b + s)) := hT' (b + s)
    have h2 : T s = T (-s) := hT s
    rw [show b + (b + s) = s + 2 * b by ring, show b + -(b + s) = -s by ring] at h1
    rw [h1, h2]
  have hk : ∀ k : ℕ, T (s₀ + k * (2 * b)) ≠ 0 := fun k => by
    induction k with
    | zero => simpa [hTdef] using total_ne_zero hne
    | succ k ih =>
      rwa [show s₀ + ((k + 1 : ℕ) : ℚ) * (2 * b) = s₀ + k * (2 * b) + 2 * b by push_cast; ring,
        hper]
  have hmem : ∀ k : ℕ, s₀ + k * (2 * b) ∈ Set.range fun x => A x 0 := fun k => by
    by_contra hnot
    refine hk k ?_
    have hz : ∀ j : ℤ, finrank (ZMod 2)
        (bigradedHomology δ M A j fun _ => s₀ + k * (2 * b)) = 0 := fun j => by
      have := subsingleton_bigradedHomology (δ := δ) (M := M) (A := A) (e := j)
        (s := fun _ => s₀ + k * (2 * b)) fun x hx => hnot ⟨x, congrFun hx.2 0⟩
      exact Module.finrank_zero_of_subsingleton
    simp only [hTdef, hz, finsum_zero]
  by_contra hb
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ => s₀ + (k : ℚ) * (2 * b))
    (fun i j hij => by simpa [hb] using hij) hmem (Set.finite_range _)

end Totals

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : Fin 1 → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The normalised gradings are unique**, when the generators are joined by classes and the hat
homology is not zero. -/
theorem eq_of_isGrading [Finite ↥(torus a ∩ torus b)]
    {M M' : ↥(torus a ∩ torus b) → ℤ} {A A' : ↥(torus a ∩ torus b) → Fin 1 → ℚ}
    (hjoin : ∀ x y : ↥(torus a ∩ torus b),
      ∃ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
        (nw nz : Fin 1 → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ∧
          (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) ∧
          ∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ (nz i))
    (h : IsGrading a b w z J (id : Fin 1 → Fin 1) M A)
    (h' : IsGrading a b w z J (id : Fin 1 → Fin 1) M' A') {e : ℤ} {s₀ : ℚ}
    (hne : Nontrivial (bigradedHomology (hatFloerDifferential SymmetricProductSpace.mk a b w z J)
      M A e fun _ => s₀)) : M' = M ∧ A' = A := by
  obtain ⟨hM, hA, ⟨c, hc, hdc, hnc⟩, htop, hsym⟩ := h
  obtain ⟨hM', hA', ⟨c', hc', hdc', hnc'⟩, htop', hsym'⟩ := h'
  obtain ⟨x₀⟩ : Nonempty ↥(torus a ∩ torus b) := by
    by_contra hem
    rw [not_nonempty_iff] at hem
    exact hnc (Subsingleton.elim (0 : ↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) c ▸
      Submodule.zero_mem _)
  have hrel : ∀ x, M' x = M x - (M x₀ - M' x₀) ∧
      A' x = fun j => A x j - (A x₀ 0 - A' x₀ 0) := fun x => by
    obtain ⟨φ, μ, nw, nz, hμ, hw, hz⟩ := hjoin x x₀
    have h1 := hM x x₀ φ μ nw hμ hw
    have h2 := hM' x x₀ φ μ nw hμ hw
    refine ⟨by omega, funext fun j => ?_⟩
    have h3 := hA x x₀ φ j nw nz (fun i _ => hw i) fun i _ => hz i
    have h4 := hA' x x₀ φ j nw nz (fun i _ => hw i) fun i _ => hz i
    rw [Subsingleton.elim j 0] at h3 h4 ⊢
    linarith
  obtain ⟨k, r, rfl, rfl⟩ : ∃ (k : ℤ) (r : ℚ),
      (M' = fun x => M x - k) ∧ A' = fun x j => A x j - r :=
    ⟨_, _, funext fun x => (hrel x).1, funext fun x => (hrel x).2⟩
  clear hrel
  have hshift : ∀ (f : ↥(torus a ∩ torus b) → ℤ) (i j : ℤ)
      (v : ↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)), v ∈ maslovPiece f i →
      v ∈ maslovPiece (fun x => f x - j) (i - j) := fun f i j v hv => by
    rw [FloerAnalysis.MinusLaws.mem_maslovPiece_iff] at hv ⊢
    intro x m hm
    linarith [hv x m hm]
  have h1 : ¬ 0 < k := fun hpos => hnc' (htop k hpos c' (by
    have h3 := hshift _ 0 (-k) c' hc'
    simp only [sub_neg_eq_add, sub_add_cancel, zero_add] at h3
    exact h3) hdc')
  have h2 : ¬ 0 < -k := fun hpos => hnc (htop' (-k) hpos c (by
    have h3 := hshift _ 0 k c hc
    simp only [zero_sub] at h3
    exact h3) hdc)
  obtain rfl : k = 0 := by omega
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  have hr0 : r = 0 := by
    refine eq_zero_of_symmetric_totals (fun s => ?_) (fun s => ?_) hne
    · have h3 := hsym fun _ => s
      rw [FloerAnalysis.Grid.alexanderReflection_id] at h3
      exact h3
    · have h3 := hsym' fun _ => s
      rw [FloerAnalysis.Grid.alexanderReflection_id] at h3
      have key : ∀ (δ : (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2]
            (↥(torus a ∩ torus b) →₀ ZMod 2)) (e : ℤ) (u : Fin 1 → ℚ),
          finrank (ZMod 2) (bigradedHomology δ (fun x => M x - 0) (fun x j => A x j - r) e u) =
            finrank (ZMod 2) (bigradedHomology δ M A e fun j => r + u j) := fun δ e u => by
        rw [FloerAnalysis.MinusLaws.finrank_bigradedHomology_sub δ M A 0 r e u, add_zero]
      exact (finsum_congr fun e => (key _ e fun _ => s).symm).trans
        (h3.trans (finsum_congr fun e => key _ e fun _ => -s))
  exact ⟨funext fun x => sub_zero _, funext fun x => funext fun j => by rw [hr0, sub_zero]⟩

end KnotFloer.IsUpsilon

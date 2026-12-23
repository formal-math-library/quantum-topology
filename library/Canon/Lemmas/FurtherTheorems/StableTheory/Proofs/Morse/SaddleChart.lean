/-
A Morse chart as a saddle.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.Saddle

/-!
# Morse charts and saddles

A Morse chart of index `p + 1` on a manifold of dimension `p + q + 2` is a saddle, near the critical
point.

## Main definitions

* `FurtherTheorems.StableTheory.indexForm`: the quadratic form of a given index.

## Main results

* `FurtherTheorems.StableTheory.exists_isSaddle`: the saddle.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The form of index `i`: the squares of the first `i` coordinates are taken away, those of the
others added. -/
def indexForm (i : ℕ) {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ l : Fin n, (if (l : ℕ) < i then -1 else 1) * y l ^ 2

/-- The form of index `p + 1` in the two groups of coordinates. -/
theorem indexForm_finAddEquivProd {p q : ℕ} (y : EuclideanSpace ℝ (Fin (p + 1 + (q + 1)))) :
    indexForm (p + 1) y = ‖(EuclideanSpace.finAddEquivProd y).2‖ ^ 2 -
      ‖(EuclideanSpace.finAddEquivProd y).1‖ ^ 2 := by
  have h1 : ∀ l : Fin (p + 1), (if (Fin.castAdd (q + 1) l : ℕ) < p + 1 then (-1 : ℝ) else 1) = -1 :=
    fun l => if_pos l.2
  have h2 : ∀ l : Fin (q + 1), (if (Fin.natAdd (p + 1) l : ℕ) < p + 1 then (-1 : ℝ) else 1) = 1 :=
    fun l => if_neg (by rw [Fin.val_natAdd]; omega)
  rw [indexForm, Fin.sum_univ_add, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [h1, h2, neg_one_mul, one_mul, Finset.sum_neg_distrib, Real.norm_eq_abs, sq_abs]
  exact neg_add_eq_sub _ _

/-- **Morse charts are saddles.** -/
theorem exists_isSaddle {m p q : ℕ} (hm : m = p + 1 + q) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] {f : X → ℝ} {x : X}
    {φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1)))} (hx : x ∈ φ.source)
    (hx0 : φ x = 0) (hφ : ContMDiffOn (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ φ φ.source)
    (hφ' : ContMDiffOn (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ φ.symm φ.target)
    (hf : ∀ y ∈ φ.source, f y = f x + indexForm (p + 1) (φ y)) {O : Set X} (hO : IsOpen O)
    (hxO : x ∈ O) :
    ∃ (ψ : OpenPartialHomeomorph X
        (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))) (R : ℝ),
      IsSaddle m (fun y => f y - f x) ψ R ∧ x ∈ ψ.source ∧ ψ x = 0 ∧ ψ.source ⊆ O := by
  subst hm
  let A : EuclideanSpace ℝ (Fin (p + 1 + q + 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) :=
    EuclideanSpace.finAddEquivProd (n := p + 1) (m := q + 1)
  let φ' := φ.restrOpen O hO
  let ψ := φ'.transHomeomorph A.toHomeomorph
  have hxs : x ∈ ψ.source := ⟨hx, hxO⟩
  have hψx : ψ x = 0 := (congrArg A hx0).trans (map_zero A)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ψ.open_target 0 (hψx ▸ ψ.map_source hxs)
  refine ⟨ψ, ε ^ 2, ⟨by positivity, ?_, ?_, fun w hw => hball ?_, fun y hy => ?_⟩, hxs, hψx,
    fun y hy => hy.2⟩
  · exact A.contDiff.contMDiff.comp_contMDiffOn (hφ.mono fun y hy => hy.1)
  · exact (hφ'.mono fun w hw => hw.1 : ContMDiffOn _ _ ∞ φ'.symm φ'.target).comp
      A.symm.contDiff.contMDiff.contMDiffOn fun w hw => hw
  · have hw' : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < ε ^ 2 := hw
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith [sq_nonneg ‖w.2‖]),
      lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith [sq_nonneg ‖w.1‖])⟩
  · rw [hf y hy.1, add_sub_cancel_left]
    exact indexForm_finAddEquivProd (p := p) (q := q) (φ y)

end FurtherTheorems.StableTheory

/-
The link minus complexes of two pairs of a quadruple are equivalent.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.ChainClasses
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star

/-!
# The link minus complexes of two pairs of a quadruple

Let a quadruple with numbered pairs `w i`, `z i` have, at the set of all further points, the facts
that give the equivalence of the hat complexes of its pairs `(0, 1)` and `(0, 2)`, and let the
triangles of the first three families count into the minus complexes with `θ` a cycle.  An entry
at zero variables does not raise the level of any component, so it keeps the sum of the levels
exactly when it keeps each.  So the triangle map is bijective on the homology of the associated
graded complexes and the minus complexes of the two pairs are equivalent up to shifts.  If `θ` has
periodic classes of all jumps whose multiplicities vanish on every component, the classes of
triangles are rigid when the pairs are valid.

## Main results

* `FloerAnalysis.Link.LinkPointed.triangle_maslov_rigid_of_joined`: the index at every corner.
-/

open scoped Manifold ContDiff TensorProduct
open HeegaardFloer Set

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Link

open _root_.FloerAnalysis

namespace LinkPointed

variable {k r : ℕ} {Q : MultiDiagram 4} {w z : Fin k → Q.Surface} {hrange : range w = range Q.w}

variable {θ : Q.Generator 1 2}

/-- Two classes of triangles through `θ` with the same corners differ, after a periodic class
`π` with all jumps is added to the second, by a loop at the third corner. -/
theorem exists_loop_difference (hθ : HS.HasPrescribedJumps Q θ) {x : Q.Generator 0 1}
    {v : Q.Generator 0 2}
    {ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1} {μ μ' : ℤ}
    (hμ : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ') :
    ∃ (π : WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2)) θ.1 θ.1)
      (g : Q.Surface → ℤ)
      (φ : WhitneyClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 2)) v.1 v.1),
      FloerAnalysis.IsDomain (range ∘ Q.curve 1) (range ∘ Q.curve 2) π g ∧ (∀ m, g (Q.w m) = 0) ∧
      IsMaslovIndex (range ∘ Q.curve 0) (range ∘ Q.curve 2) φ (μ' - μ) ∧
      ∀ q, (∀ i c, q ∉ range (Q.curve i c)) → ∀ {a a' : ℤ}, IsTriangleMultiplicity q ψ a →
        IsTriangleMultiplicity q ψ' a' →
          IsClassMultiplicity (range ∘ Q.curve 0) (range ∘ Q.curve 2) q φ (g q + a' - a) := by
  have ha := Q.isCurveFamily_curve 0
  have hb := Q.isCurveFamily_curve 1
  have hc := Q.isCurveFamily_curve 2
  have hab := HS.crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 1 by decide)
  have hbc := HS.crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 2 by decide)
  have hac := HS.crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 2 by decide)
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities ψ'
  choose t hta htc using fun k => HS.exists_angle_notMem_two ha hb hc
    (HS.crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 0 by decide)) hbc k
  choose s hs using fun k => HS.exists_hasJump_second ha hb hc hf (hta k) (htc k)
  choose s' hs' using fun k => HS.exists_hasJump_second ha hb hc hf' (hta k) (htc k)
  obtain ⟨π₀, fπ, hfπ, hμπ, hwπ, hjπ⟩ := hθ.1 fun k => s k - s' k
  have hF : HS.IsTriangleMultiplicities (Q.curve 0) (Q.curve 1) (Q.curve 2)
      (spliceSecond π₀ ψ') (fπ + f') := fun q h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceSecond (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
      (c := range ∘ Q.curve 2) h₁ h₂ h₃
      ((hfπ q (HS.mem_offCurves_of_forall h₂ h₃) _).2 rfl) (hf' q h₁ h₂ h₃)
  obtain ⟨φ, hμφ, hφ⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2
    θ.2.1 θ.2.2 v.2.1 v.2.2 v.2.1 v.2.2 hμ
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμπ hμ') hf hF fun k =>
      ⟨t k, s k, hta k, htc k, by
        have h := (hjπ k (t k) (htc k)).add (hs' k)
        rwa [sub_add_cancel] at h, hs k⟩
  refine ⟨π₀, fπ, φ, hfπ, hwπ, by simpa using hμφ, fun q hq a a' ha' ha'' => ?_⟩
  rw [(existsUnique_isTriangleMultiplicity (hq 0) (hq 1) (hq 2) _).unique ha'
      (hf q (hq 0) (hq 1) (hq 2)),
    (existsUnique_isTriangleMultiplicity (hq 0) (hq 1) (hq 2) _).unique ha''
      (hf' q (hq 0) (hq 1) (hq 2))]
  exact hφ q (hq 0) (hq 1) (hq 2)

/-- **The index is rigid at `θ`.**  With periodic classes of all jumps at `θ` and a relative
Maslov grading of the pair `(0, 2)` at `w`, two classes with the same corners have the same
`μ - 2 ∑ n_w`. -/
theorem triangle_maslov_rigid (hθ : HS.HasPrescribedJumps Q θ) (hrange : range w = range Q.w)
    {M : Q.Generator 0 2 → ℤ}
    (hM : ∀ (x y : Q.Generator 0 2)
      (φ : WhitneyClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 2)) x.1 y.1) (μ : ℤ)
      (nw : Fin k → ℤ), IsMaslovIndex (range ∘ Q.curve 0) (range ∘ Q.curve 2) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ Q.curve 0) (range ∘ Q.curve 2) (w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw)
    {x : Q.Generator 0 1} {v : Q.Generator 0 2}
    {ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1} {μ μ' : ℤ} {nw nw' : Fin k → ℤ}
    (hμ : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ')
    (hn : ∀ i, IsTriangleMultiplicity (w i) ψ (nw i))
    (hn' : ∀ i, IsTriangleMultiplicity (w i) ψ' (nw' i)) :
    maslovDifference μ nw = maslovDifference μ' nw' := by
  obtain ⟨π, g, φ, -, hgw, hμφ, hφ⟩ := exists_loop_difference hθ hμ hμ'
  have hg : ∀ a, g (w a) = 0 ∧ ∀ i c, w a ∉ range (Q.curve i c) := fun a => by
    obtain ⟨m, hm⟩ : w a ∈ range Q.w := hrange ▸ mem_range_self a
    exact hm ▸ ⟨hgw m, HS.w_notMem_range m⟩
  have h := hM v v φ _ (fun a => g (w a) + nw' a - nw a) hμφ
    fun a => hφ _ (hg a).2 (hn a) (hn' a)
  simp only [maslovDifference, fun a => (hg a).1, zero_add, Finset.sum_sub_distrib, sub_self] at h ⊢
  linarith

/-- **The index is rigid at every corner.**  When some class leads from `θ` to every generator of
its pair, classes of triangles with any middle corner and the same corners have the same
`μ - 2 ∑ n_w`. -/
theorem triangle_maslov_rigid_of_joined (hθ : HS.HasPrescribedJumps Q θ)
    (hrange : range w = range Q.w) {M : Q.Generator 0 2 → ℤ}
    (hM : ∀ (x y : Q.Generator 0 2)
      (φ : WhitneyClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 2)) x.1 y.1) (μ : ℤ)
      (nw : Fin k → ℤ), IsMaslovIndex (range ∘ Q.curve 0) (range ∘ Q.curve 2) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ Q.curve 0) (range ∘ Q.curve 2) (w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw)
    (hjoin : ∀ y : Q.Generator 1 2,
      Nonempty (WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2)) θ.1 y.1))
    {x : Q.Generator 0 1} {y : Q.Generator 1 2} {v : Q.Generator 0 2}
    {ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 y.1 v.1} {μ μ' : ℤ} {nw nw' : Fin k → ℤ}
    (hμ : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ')
    (hn : ∀ i, IsTriangleMultiplicity (w i) ψ (nw i))
    (hn' : ∀ i, IsTriangleMultiplicity (w i) ψ' (nw' i)) :
    maslovDifference μ nw = maslovDifference μ' nw' := by
  have ha := Q.isCurveFamily_curve 0
  have hb := Q.isCurveFamily_curve 1
  have hc := Q.isCurveFamily_curve 2
  have hab := HS.crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 1 by decide)
  have hbc := HS.crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 2 by decide)
  have hac := HS.crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 2 by decide)
  have hwoff : ∀ a i c, w a ∉ range (Q.curve i c) := fun a => by
    obtain ⟨m, hm⟩ : w a ∈ range Q.w := hrange ▸ mem_range_self a
    exact hm ▸ HS.w_notMem_range m
  obtain ⟨π⟩ := hjoin y
  obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc π
  choose n₀ hn₀ using fun a => CLS.exists_hasClassMultiplicity
    (a := range ∘ Q.curve 1) (b := range ∘ Q.curve 2) (hwoff a 1) (hwoff a 2) π
  have h := triangle_maslov_rigid hθ hrange hM (nw := fun a => n₀ a + nw a)
    (nw' := fun a => n₀ a + nw' a)
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμ₀ hμ)
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμ₀ hμ')
    (fun a => isTriangleMultiplicity_spliceSecond (hwoff a 0) (hwoff a 1) (hwoff a 2) (hn₀ a)
      (hn a))
    fun a => isTriangleMultiplicity_spliceSecond (hwoff a 0) (hwoff a 1) (hwoff a 2) (hn₀ a)
      (hn' a)
  simp only [maslovDifference, Finset.sum_add_distrib] at h ⊢
  linarith

end LinkPointed

end FurtherProofs.RationalSurgery.FloerAnalysis.Link

end

/-
The output corners of triangles through corners of one degree differ by the degree of the inputs.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk

/-!
# Degrees along triangles

Let two classes of triangles of index zero, of multiplicities `N`, `N'` at a point, lead from
`x`, `q` to `v` and from `x'`, `q'` to `v'`.  Classes of disks from `x` to `x'` and from `q` to
`q'` spliced on the second, and a loop at a torsion corner that makes the jumps across the middle
family those of the first, give a class from `v` to `v'`.  Its number `μ - 2 n` is the sum of
those of the two classes corrected by `2 (N - N')` (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 8).

## Main results

* `FloerTheory.ConjugationDegree.exists_class_third_of_torsion_second`: the torsion corner second.
* `FloerTheory.ConjugationDegree.exists_class_third_of_torsion_first`: the torsion corner first.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis FloerAnalysis.HS
open scoped Manifold

namespace FloerTheory.ConjugationDegree

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x x' q q' v v' : SymmetricProductSpace S d} {w : S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off two families is off their curves. -/
theorem mem_offCurves {a b : Fin d → Circle → S} (hwa : ∀ k, w ∉ range (a k))
    (hwb : ∀ k, w ∉ range (b k)) : w ∈ offCurves (range ∘ a) (range ∘ b) := by
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨hwa, hwb⟩

variable (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
  (hc : CurveFamily.IsCurveFamily c) (hab : CurveFamily.Crosses a b)
  (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
  (hwa : ∀ k, w ∉ range (a k)) (hwb : ∀ k, w ∉ range (b k)) (hwc : ∀ k, w ∉ range (c k))
include ha hb hc hab hbc hac hwa hwb hwc

/-- Two triangles with the same first corners and the same jumps across the middle family, after
a loop at a corner is spliced on, differ by a class. -/
theorem exists_class_difference {x q v v' : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hq : q ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hv' : v' ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x q v}
    {Ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x q v'}
    {N μ M : ℤ} {fψ : S → ℤ}
    (hμψ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0)
    (hnψ : IsTriangleMultiplicity w ψ N) (hfψ : IsTriangleMultiplicities a b c ψ fψ)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) Ψ' μ)
    (hn : IsTriangleMultiplicity w Ψ' M) {f : S → ℤ} (hf : IsTriangleMultiplicities a b c Ψ' f)
    (hjump : ∀ k, ∃ t j, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧ HasJump f (b k) t j ∧ HasJump fψ (b k) t j) :
    ∃ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') (μ' n' : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) χ μ' ∧
        IsClassMultiplicity (range ∘ a) (range ∘ c) w χ n' ∧
          μ' - 2 * n' = μ - 2 * M + 2 * N := by
  obtain ⟨χ, hχμ, hχ⟩ := exists_class_difference_second ha hb hc hab hbc hac hx.1 hx.2 hq.1 hq.2
    hv.1 hv.2 hv'.1 hv'.2 hμψ hμ hfψ hf hjump
  refine ⟨χ, μ, f w - fψ w, by simpa using hχμ, hχ w hwa hwb hwc, ?_⟩
  rw [(existsUnique_isTriangleMultiplicity hwa hwb hwc ψ).unique (hfψ w hwa hwb hwc) hnψ,
    (existsUnique_isTriangleMultiplicity hwa hwb hwc Ψ').unique (hf w hwa hwb hwc) hn]
  ring

variable (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
  (hq : q ∈ torus (range ∘ b) ∩ torus (range ∘ c))
  (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
  (hv' : v' ∈ torus (range ∘ a) ∩ torus (range ∘ c))
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x'}
  {π : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) q q'}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x q v}
  {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' q' v'}
  {μ n ν m N N' : ℤ} (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
  (hn : IsClassMultiplicity (range ∘ a) (range ∘ b) w φ n)
  (hν : IsMaslovIndex (range ∘ b) (range ∘ c) π ν)
  (hm : IsClassMultiplicity (range ∘ b) (range ∘ c) w π m)
  (hψ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0)
  (hN : IsTriangleMultiplicity w ψ N)
  (hψ' : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ' 0)
  (hN' : IsTriangleMultiplicity w ψ' N')
include hx hq hv hv' hμ hn hν hm hψ hN hψ' hN'

/-- **Degrees along triangles, the torsion corner second.** -/
theorem exists_class_third_of_torsion_second
    (htor : IsTorsionGenerator (range ∘ b) (range ∘ c) w ⟨q, hq⟩)
    (hloop : ∀ p : Fin d → ℤ, ∃ π₀ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) q q,
      ∀ f, IsDomain (range ∘ b) (range ∘ c) π₀ f →
        ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump f (b k) t (p k)) :
    ∃ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') (μ' n' : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) χ μ' ∧
        IsClassMultiplicity (range ∘ a) (range ∘ c) w χ n' ∧
          μ' - 2 * n' = (μ - 2 * n) + (ν - 2 * m) + 2 * (N - N') := by
  choose t hta htc using fun k => exists_angle_notMem_two ha hb hc (Duality.crosses_symm hab) hbc k
  obtain ⟨fψ, hfψ⟩ := exists_isTriangleMultiplicities ψ
  set Φ := spliceFirst φ (spliceSecond π ψ')
  have hΦμ := Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hμ
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hν hψ')
  have hΦn : IsTriangleMultiplicity w Φ (n + (m + N')) :=
    isTriangleMultiplicity_spliceFirst hwa hwb hwc hn
      (isTriangleMultiplicity_spliceSecond hwa hwb hwc hm hN')
  obtain ⟨fΦ, hfΦ⟩ := exists_isTriangleMultiplicities Φ
  choose jψ hjψ using fun k => exists_hasJump_second ha hb hc hfψ (hta k) (htc k)
  choose jΦ hjΦ using fun k => exists_hasJump_second ha hb hc hfΦ (hta k) (htc k)
  obtain ⟨π₀, hπ₀⟩ := hloop fun k => jψ k - jΦ k
  obtain ⟨f₀, hf₀⟩ := exists_isDomain π₀
  obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc π₀
  have hn₀ : IsClassMultiplicity (range ∘ b) (range ∘ c) w π₀ (f₀ w) :=
    (hf₀ w (mem_offCurves hwb hwc) _).2 rfl
  have h0 : μ₀ = 2 * f₀ w := htor π₀ μ₀ (f₀ w) hμ₀ hn₀
  have hF : IsTriangleMultiplicities a b c (spliceSecond π₀ Φ) (f₀ + fΦ) := fun p h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceSecond (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      h₁ h₂ h₃ ((hf₀ p (mem_offCurves h₂ h₃) _).2 rfl) (hfΦ p h₁ h₂ h₃)
  obtain ⟨χ, μ', n', h1, h2, h3⟩ := exists_class_difference ha hb hc hab hbc hac hwa hwb hwc
    hx hq hv hv' hψ hN hfψ
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμ₀ hΦμ)
    (isTriangleMultiplicity_spliceSecond hwa hwb hwc hn₀ hΦn) hF fun k =>
      ⟨t k, jψ k, hta k, htc k, by
        simpa using (hπ₀ f₀ hf₀ k (t k) (htc k)).add (hjΦ k), hjψ k⟩
  exact ⟨χ, μ', n', h1, h2, by omega⟩

/-- **Degrees along triangles, the torsion corner first.** -/
theorem exists_class_third_of_torsion_first
    (htor : IsTorsionGenerator (range ∘ a) (range ∘ b) w ⟨x, hx⟩)
    (hloop : ∀ p : Fin d → ℤ, ∃ π₀ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x,
      ∀ f, IsDomain (range ∘ a) (range ∘ b) π₀ f →
        ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump f (b k) t (p k)) :
    ∃ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') (μ' n' : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) χ μ' ∧
        IsClassMultiplicity (range ∘ a) (range ∘ c) w χ n' ∧
          μ' - 2 * n' = (μ - 2 * n) + (ν - 2 * m) + 2 * (N - N') := by
  choose t hta htc using fun k => exists_angle_notMem_two ha hb hc (Duality.crosses_symm hab) hbc k
  obtain ⟨fψ, hfψ⟩ := exists_isTriangleMultiplicities ψ
  set Φ := spliceFirst φ (spliceSecond π ψ')
  have hΦμ := Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hμ
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hν hψ')
  have hΦn : IsTriangleMultiplicity w Φ (n + (m + N')) :=
    isTriangleMultiplicity_spliceFirst hwa hwb hwc hn
      (isTriangleMultiplicity_spliceSecond hwa hwb hwc hm hN')
  obtain ⟨fΦ, hfΦ⟩ := exists_isTriangleMultiplicities Φ
  choose jψ hjψ using fun k => exists_hasJump_second ha hb hc hfψ (hta k) (htc k)
  choose jΦ hjΦ using fun k => exists_hasJump_second ha hb hc hfΦ (hta k) (htc k)
  obtain ⟨π₀, hπ₀⟩ := hloop fun k => jψ k - jΦ k
  obtain ⟨f₀, hf₀⟩ := exists_isDomain π₀
  obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab π₀
  have hn₀ : IsClassMultiplicity (range ∘ a) (range ∘ b) w π₀ (f₀ w) :=
    (hf₀ w (mem_offCurves hwa hwb) _).2 rfl
  have h0 : μ₀ = 2 * f₀ w := htor π₀ μ₀ (f₀ w) hμ₀ hn₀
  have hF : IsTriangleMultiplicities a b c (spliceFirst π₀ Φ) (f₀ + fΦ) := fun p h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceFirst (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      h₁ h₂ h₃ ((hf₀ p (mem_offCurves h₁ h₂) _).2 rfl) (hfΦ p h₁ h₂ h₃)
  obtain ⟨χ, μ', n', h1, h2, h3⟩ := exists_class_difference ha hb hc hab hbc hac hwa hwb hwc
    hx hq hv hv' hψ hN hfψ
    (Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hμ₀ hΦμ)
    (isTriangleMultiplicity_spliceFirst hwa hwb hwc hn₀ hΦn) hF fun k =>
      ⟨t k, jψ k, hta k, htc k, by
        simpa using (hπ₀ f₀ hf₀ k (t k) (hta k)).add (hjΦ k), hjψ k⟩
  exact ⟨χ, μ', n', h1, h2, by omega⟩

end FloerTheory.ConjugationDegree

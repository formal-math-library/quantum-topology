/-
The triangles through a generator with periodic classes of all jumps pass relative degrees.
-/
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer

/-!
# Relative degrees along triangles through a top generator

Let `θ` be a generator of the middle pair of a quadruple with periodic classes of index zero, zero
at the basepoints, of all jumps, and let two classes of triangles of index zero go from `x` and
from `y` through `θ` to `x'` and to `y'`.  A class of disks from `x` to `y` spliced on and a
periodic class turn the second into one with the jumps of the first, and so give a class from `x'`
to `y'`; the same holds backwards.  So the degree of `x'` over `y'` is that of `x` over `y`,
shifted by twice the difference of the multiplicities (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 8).

## Main results

* `FloerAnalysis.HS.hasDegreeDifference_iff_of_triangles`: the passage of degrees.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold

namespace FloerAnalysis.HS

variable {Q : MultiDiagram 4} {θ : Q.Generator 1 2}

/-- **Triangles through `θ` pass degrees.** -/
theorem hasDegreeDifference_iff_of_triangles (hθ : HasPrescribedJumps Q θ)
    {x y : Q.Generator 0 1} {x' y' : Q.Generator 0 2}
    {ψx : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 θ.1 x'.1}
    {ψy : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) y.1 θ.1 y'.1}
    (hμx : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψx 0)
    (hμy : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψy 0)
    {nx ny : Fin Q.k → ℤ} (hnx : ∀ i, IsTriangleMultiplicity (Q.w i) ψx (nx i))
    (hny : ∀ i, IsTriangleMultiplicity (Q.w i) ψy (ny i)) (d : ℤ) :
    (Q.pair 0 2 (by decide)).HasDegreeDifference x' y' (d + 2 * ∑ i, (nx i - ny i)) ↔
      (Q.pair 0 1 (by decide)).HasDegreeDifference x y d := by
  have ha := Q.isCurveFamily_curve 0
  have hb := Q.isCurveFamily_curve 1
  have hc := Q.isCurveFamily_curve 2
  have hab := crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 1 by decide)
  have hbc := crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 2 by decide)
  have hac := crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 2 by decide)
  have h₀ := fun i => w_notMem_range (Q := Q) i 0
  have h₁ := fun i => w_notMem_range (Q := Q) i 1
  have h₂ := fun i => w_notMem_range (Q := Q) i 2
  obtain ⟨fx, hfx⟩ := exists_isTriangleMultiplicities ψx
  obtain ⟨fy, hfy⟩ := exists_isTriangleMultiplicities ψy
  have hfnx : ∀ i, fx (Q.w i) = nx i := fun i =>
    (existsUnique_isTriangleMultiplicity (h₀ i) (h₁ i) (h₂ i) ψx).unique
      (hfx _ (h₀ i) (h₁ i) (h₂ i)) (hnx i)
  have hfny : ∀ i, fy (Q.w i) = ny i := fun i =>
    (existsUnique_isTriangleMultiplicity (h₀ i) (h₁ i) (h₂ i) ψy).unique
      (hfy _ (h₀ i) (h₁ i) (h₂ i)) (hny i)
  constructor
  · rintro ⟨φ, μ, nw, hμ, hnw, hd⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have hfw : ∀ i, nw i = f (Q.w i) := fun i =>
      (hf _ (mem_offCurves_of_forall (h₀ i) (h₂ i)) _).1 (hnw i)
    choose t hta htb using fun k => exists_angle_notMem_two ha hc hb
      (crosses_curve (Q := Q) (show (2 : Fin 4) ≠ 0 by decide))
      (crosses_curve (Q := Q) (show (2 : Fin 4) ≠ 1 by decide)) k
    choose jx hjx using fun k => exists_hasJump_third ha hb hc hfx (hta k) (htb k)
    choose jy hjy using fun k => exists_hasJump_third ha hb hc hfy (hta k) (htb k)
    obtain ⟨-, -, s', t', -, -, -, -, -, hjf⟩ := exists_boundary_jumps ha hc hf
    obtain ⟨π₀, fπ, hfπ, hμπ, hwπ, hjπ⟩ :=
      hθ.2 fun k => jy k - (jx k + crossCount (t k) (s' k) (t' k))
    have hμ' := Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμπ
      (Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac hμx hμ)
    have hF : IsTriangleMultiplicities (Q.curve 0) (Q.curve 1) (Q.curve 2)
        (spliceSecond π₀ (spliceThird ψx φ)) (fπ + (fx + f)) := fun p h₁ h₂ h₃ =>
      isTriangleMultiplicity_spliceSecond (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
        (c := range ∘ Q.curve 2) h₁ h₂ h₃
        ((hfπ p (mem_offCurves_of_forall h₂ h₃) _).2 rfl)
        (isTriangleMultiplicity_spliceThird (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
          (c := range ∘ Q.curve 2) h₁ h₂ h₃ (hfx p h₁ h₂ h₃)
          ((hf p (mem_offCurves_of_forall h₁ h₃) _).2 rfl))
    obtain ⟨χ, hμχ, hχ⟩ := exists_class_difference_third ha hb hc hab hbc hac x.2.1 x.2.2
      y.2.1 y.2.2 θ.2.1 θ.2.2 y'.2.1 y'.2.2 hμy hμ' hfy hF fun k =>
        ⟨t k, jy k, hta k, htb k, by
          have h := (hjπ k (t k) (htb k)).add ((hjx k).add (hjf k (t k) (hta k)))
          rwa [sub_add_cancel] at h, hjy k⟩
    refine ⟨χ, μ, fun i => nx i + nw i - ny i, by simpa using hμχ, fun i => ?_, ?_⟩
    · have := hχ _ (h₀ i) (h₁ i) (h₂ i)
      simp only [Pi.add_apply, hwπ i, zero_add, hfnx, hfny, ← hfw] at this
      exact this
    · simp only [maslovDifference, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hd ⊢
      omega
  · rintro ⟨φ, μ, nw, hμ, hnw, hd⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have hfw : ∀ i, nw i = f (Q.w i) := fun i =>
      (hf _ (mem_offCurves_of_forall (h₀ i) (h₁ i)) _).1 (hnw i)
    choose t hta htc using fun k => exists_angle_notMem_two ha hb hc
      (crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 0 by decide)) hbc k
    choose jx hjx using fun k => exists_hasJump_second ha hb hc hfx (hta k) (htc k)
    choose jy hjy using fun k => exists_hasJump_second ha hb hc hfy (hta k) (htc k)
    obtain ⟨-, -, s', t', -, -, -, -, -, hjf⟩ := exists_boundary_jumps ha hb hf
    obtain ⟨π₀, fπ, hfπ, hμπ, hwπ, hjπ⟩ :=
      hθ.1 fun k => jx k - (crossCount (t k) (s' k) (t' k) + jy k)
    have hμ' := Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμπ
      (Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hμ hμy)
    have hF : IsTriangleMultiplicities (Q.curve 0) (Q.curve 1) (Q.curve 2)
        (spliceSecond π₀ (spliceFirst φ ψy)) (fπ + (f + fy)) := fun p h₁ h₂ h₃ =>
      isTriangleMultiplicity_spliceSecond (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
        (c := range ∘ Q.curve 2) h₁ h₂ h₃
        ((hfπ p (mem_offCurves_of_forall h₂ h₃) _).2 rfl)
        (isTriangleMultiplicity_spliceFirst (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
          (c := range ∘ Q.curve 2) h₁ h₂ h₃
          ((hf p (mem_offCurves_of_forall h₁ h₂) _).2 rfl) (hfy p h₁ h₂ h₃))
    obtain ⟨χ, hμχ, hχ⟩ := exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2
      θ.2.1 θ.2.2 x'.2.1 x'.2.2 y'.2.1 y'.2.2 hμx hμ' hfx hF fun k =>
        ⟨t k, jx k, hta k, htc k, by
          have h := (hjπ k (t k) (htc k)).add ((hjf k (t k) (hta k)).add (hjy k))
          rwa [sub_add_cancel] at h, hjx k⟩
    refine ⟨χ, μ, fun i => nw i + ny i - nx i, by simpa using hμχ, fun i => ?_, ?_⟩
    · have := hχ _ (h₀ i) (h₁ i) (h₂ i)
      simp only [Pi.add_apply, hwπ i, zero_add, hfnx, hfny, ← hfw] at this
      exact this
    · simp only [maslovDifference, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hd ⊢
      omega

end FloerAnalysis.HS

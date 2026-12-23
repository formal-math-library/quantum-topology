/-
Chains of discs spliced at the vertices of a class of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedAssociativity
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.BoundedCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.RectangleSpliceTurns

/-!
# Chains at the vertices of a rectangle

Splicing a chain of non-constant discs of positive index at a vertex of a class of rectangles does
not lower the index, adds the multiplicities and moves the value of the angles at the vertex by
the turns of the discs.

## Main results

* `FloerAnalysis.MultiDiagram.exists_spliceRectangleFirst_chain` and its three companions.
-/

open Complex Set Metric HeegaardFloer
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MultiDiagram

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}
  {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {q : D.Surface} {κ : Type*} {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)}
  {θ : κ → Fin 4 → ℝ} {m L : ℕ} {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
  {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {ι : Fin L → Fin m} {μ n₀ : ℤ} {n : Fin m → ℤ} {f : Fin m → κ → ℝ}

/-- A chain of discs at the first vertex splices into a class of rectangles, to whose index it
adds nothing negative. -/
theorem exists_spliceRectangleFirst_chain (hij : i ≠ j) (hq : ∀ a k, q ∉ (range ∘ D.curve a) k)
    (h1 : D.HasPositiveIndex i j P)
    {x x' : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o}
    {p : Fin (L + 1) → D.Generator i j} (hch : D.IsDiscChain P x x' xs ys w ι p)
    (hw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (xs k) (ys k)
      (w k))
    (hn : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) q (Quot.mk _ ⟨w k, hw k⟩) (n k))
    {c : D.RectClass x' y z v} (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j)
      (D.curve l) (D.curve o) c μ) (hn₀ : HasRectangleWinding q c n₀)
    (hf : ∀ k a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ s, Circle.exp (Θ s) = h a (w k s)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f k a)
    (ht : HasRectangleTurns h c θ) :
    ∃ c' : D.RectClass x y z v, (∃ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j)
        (D.curve l) (D.curve o) c' ν ∧ μ ≤ ν) ∧
      HasRectangleWinding q c' (n₀ + ∑ k, n (ι k)) ∧
      HasRectangleTurns h c' fun a => ![θ a 0 - ∑ k, f (ι k) a, θ a 1, θ a 2, θ a 3] := by
  induction L generalizing x with
  | zero =>
    obtain rfl : x = x' := hch.first.symm.trans hch.last
    refine ⟨c, ⟨μ, hμ, le_rfl⟩, by simpa using hn₀, ?_⟩
    convert ht using 1
    funext a k
    fin_cases k <;> simp
  | succ L ih =>
    have hch' : D.IsDiscChain P (p (0 : Fin (L + 1)).succ) x' xs ys w (ι ∘ Fin.succ)
        (p ∘ Fin.succ) :=
      { injective := hch.injective.comp (Fin.succ_injective _)
        first := rfl
        last := by simpa [Fin.succ_last] using hch.last
        source := fun k => by simpa [Fin.castSucc_succ] using hch.source k.succ
        target := fun k => hch.target k.succ
        mem := fun k => by simpa [Fin.castSucc_succ] using hch.mem k.succ }
    obtain ⟨c₁, ⟨ν, hν, hle⟩, hn₁, ht₁⟩ := ih hch'
    obtain rfl : p (0 : Fin (L + 1)).castSucc = x := by simpa using hch.first
    obtain ⟨hwd, hmem, hne⟩ := hch.mem 0
    obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.transverse i j hij)
      (Quot.mk _ ⟨w (ι 0), hwd⟩ :
        D.DiscClass (p (0 : Fin (L + 1)).castSucc) (p (0 : Fin (L + 1)).succ))
    have hρ₁ := h1 _ _ _ _ hmem (exists_apply_ne_apply (Or.inr hwd.2.1) hne) ρ hρ
    refine ⟨spliceRectangleFirst (Quot.mk _ ⟨w (ι 0), hwd⟩) c₁, ⟨ρ + ν,
      Polygon.isRectangleClassIndex_spliceRectangleFirst (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.pair i j hij).crosses hρ hν, by linarith⟩, ?_, ?_⟩
    · rw [show n₀ + ∑ k, n (ι k) = n (ι 0) + (n₀ + ∑ k, n ((ι ∘ Fin.succ) k)) by
        rw [Fin.sum_univ_succ]; simp only [Function.comp_apply]; ring]
      exact hasRectangleWinding_spliceRectangleFirst (hq i) (hq j) (hq l) (hq o)
        (hasClassMultiplicity_congr_ends (hch.source 0) (hch.target 0) (hw _) hwd (hn _)) hn₁
    · convert ht₁.spliceFirst (hf (ι 0)) hwd using 1
      funext a k
      fin_cases k <;> simp [Fin.sum_univ_succ]
      ring

/-- A chain of discs at the second vertex splices into a class of rectangles, to whose index it
adds nothing negative. -/
theorem exists_spliceRectangleSecond_chain (hjl : j ≠ l) (hq : ∀ a k, q ∉ (range ∘ D.curve a) k)
    (h1 : D.HasPositiveIndex j l P)
    {x : D.Generator i j} {y y' : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o}
    {p : Fin (L + 1) → D.Generator j l} (hch : D.IsDiscChain P y y' xs ys w ι p)
    (hw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (xs k) (ys k)
      (w k))
    (hn : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve l) q (Quot.mk _ ⟨w k, hw k⟩) (n k))
    {c : D.RectClass x y' z v} (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j)
      (D.curve l) (D.curve o) c μ) (hn₀ : HasRectangleWinding q c n₀)
    (hf : ∀ k a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ s, Circle.exp (Θ s) = h a (w k s)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f k a)
    (ht : HasRectangleTurns h c θ) :
    ∃ c' : D.RectClass x y z v, (∃ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j)
        (D.curve l) (D.curve o) c' ν ∧ μ ≤ ν) ∧
      HasRectangleWinding q c' (n₀ + ∑ k, n (ι k)) ∧
      HasRectangleTurns h c' fun a => ![θ a 0, θ a 1 - ∑ k, f (ι k) a, θ a 2, θ a 3] := by
  induction L generalizing y with
  | zero =>
    obtain rfl : y = y' := hch.first.symm.trans hch.last
    refine ⟨c, ⟨μ, hμ, le_rfl⟩, by simpa using hn₀, ?_⟩
    convert ht using 1
    funext a k
    fin_cases k <;> simp
  | succ L ih =>
    have hch' : D.IsDiscChain P (p (0 : Fin (L + 1)).succ) y' xs ys w (ι ∘ Fin.succ)
        (p ∘ Fin.succ) :=
      { injective := hch.injective.comp (Fin.succ_injective _)
        first := rfl
        last := by simpa [Fin.succ_last] using hch.last
        source := fun k => by simpa [Fin.castSucc_succ] using hch.source k.succ
        target := fun k => hch.target k.succ
        mem := fun k => by simpa [Fin.castSucc_succ] using hch.mem k.succ }
    obtain ⟨c₁, ⟨ν, hν, hle⟩, hn₁, ht₁⟩ := ih hch'
    obtain rfl : p (0 : Fin (L + 1)).castSucc = y := by simpa using hch.first
    obtain ⟨hwd, hmem, hne⟩ := hch.mem 0
    obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse j l hjl)
      (Quot.mk _ ⟨w (ι 0), hwd⟩ :
        D.DiscClass (p (0 : Fin (L + 1)).castSucc) (p (0 : Fin (L + 1)).succ))
    have hρ₁ := h1 _ _ _ _ hmem (exists_apply_ne_apply (Or.inr hwd.2.1) hne) ρ hρ
    refine ⟨spliceRectangleSecond (Quot.mk _ ⟨w (ι 0), hwd⟩) c₁, ⟨ρ + ν,
      Polygon.isRectangleClassIndex_spliceRectangleSecond (D.isCurveFamily_curve j)
        (D.isCurveFamily_curve l) (D.pair j l hjl).crosses hρ hν, by linarith⟩, ?_, ?_⟩
    · rw [show n₀ + ∑ k, n (ι k) = n (ι 0) + (n₀ + ∑ k, n ((ι ∘ Fin.succ) k)) by
        rw [Fin.sum_univ_succ]; simp only [Function.comp_apply]; ring]
      exact hasRectangleWinding_spliceRectangleSecond (hq i) (hq j) (hq l) (hq o)
        (hasClassMultiplicity_congr_ends (hch.source 0) (hch.target 0) (hw _) hwd (hn _)) hn₁
    · convert ht₁.spliceSecond (hf (ι 0)) hwd using 1
      funext a k
      fin_cases k <;> simp [Fin.sum_univ_succ]
      ring

/-- A chain of discs at the third vertex splices into a class of rectangles, to whose index it
adds nothing negative. -/
theorem exists_spliceRectangleThird_chain (hlo : l ≠ o) (hq : ∀ a k, q ∉ (range ∘ D.curve a) k)
    (h1 : D.HasPositiveIndex l o P)
    {x : D.Generator i j} {y : D.Generator j l}
    {z z' : D.Generator l o} {v : D.Generator i o}
    {p : Fin (L + 1) → D.Generator l o} (hch : D.IsDiscChain P z z' xs ys w ι p)
    (hw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (xs k) (ys k)
      (w k))
    (hn : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve l)
      (range ∘ D.curve o) q (Quot.mk _ ⟨w k, hw k⟩) (n k))
    {c : D.RectClass x y z' v} (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j)
      (D.curve l) (D.curve o) c μ) (hn₀ : HasRectangleWinding q c n₀)
    (hf : ∀ k a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ s, Circle.exp (Θ s) = h a (w k s)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f k a)
    (ht : HasRectangleTurns h c θ) :
    ∃ c' : D.RectClass x y z v, (∃ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j)
        (D.curve l) (D.curve o) c' ν ∧ μ ≤ ν) ∧
      HasRectangleWinding q c' (n₀ + ∑ k, n (ι k)) ∧
      HasRectangleTurns h c' fun a => ![θ a 0, θ a 1, θ a 2 - ∑ k, f (ι k) a, θ a 3] := by
  induction L generalizing z with
  | zero =>
    obtain rfl : z = z' := hch.first.symm.trans hch.last
    refine ⟨c, ⟨μ, hμ, le_rfl⟩, by simpa using hn₀, ?_⟩
    convert ht using 1
    funext a k
    fin_cases k <;> simp
  | succ L ih =>
    have hch' : D.IsDiscChain P (p (0 : Fin (L + 1)).succ) z' xs ys w (ι ∘ Fin.succ)
        (p ∘ Fin.succ) :=
      { injective := hch.injective.comp (Fin.succ_injective _)
        first := rfl
        last := by simpa [Fin.succ_last] using hch.last
        source := fun k => by simpa [Fin.castSucc_succ] using hch.source k.succ
        target := fun k => hch.target k.succ
        mem := fun k => by simpa [Fin.castSucc_succ] using hch.mem k.succ }
    obtain ⟨c₁, ⟨ν, hν, hle⟩, hn₁, ht₁⟩ := ih hch'
    obtain rfl : p (0 : Fin (L + 1)).castSucc = z := by simpa using hch.first
    obtain ⟨hwd, hmem, hne⟩ := hch.mem 0
    obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve l)
      (D.isCurveFamily_curve o) (D.transverse l o hlo)
      (Quot.mk _ ⟨w (ι 0), hwd⟩ :
        D.DiscClass (p (0 : Fin (L + 1)).castSucc) (p (0 : Fin (L + 1)).succ))
    have hρ₁ := h1 _ _ _ _ hmem (exists_apply_ne_apply (Or.inr hwd.2.1) hne) ρ hρ
    refine ⟨spliceRectangleThird (Quot.mk _ ⟨w (ι 0), hwd⟩) c₁, ⟨ρ + ν,
      Polygon.isRectangleClassIndex_spliceRectangleThird (D.isCurveFamily_curve l)
        (D.isCurveFamily_curve o) (D.pair l o hlo).crosses hρ hν, by linarith⟩, ?_, ?_⟩
    · rw [show n₀ + ∑ k, n (ι k) = n (ι 0) + (n₀ + ∑ k, n ((ι ∘ Fin.succ) k)) by
        rw [Fin.sum_univ_succ]; simp only [Function.comp_apply]; ring]
      exact hasRectangleWinding_spliceRectangleThird (hq i) (hq j) (hq l) (hq o)
        (hasClassMultiplicity_congr_ends (hch.source 0) (hch.target 0) (hw _) hwd (hn _)) hn₁
    · convert ht₁.spliceThird (hf (ι 0)) hwd using 1
      funext a k
      fin_cases k <;> simp [Fin.sum_univ_succ]
      ring

/-- A chain of discs at the last vertex splices into a class of rectangles, to whose index it
adds nothing negative. -/
theorem exists_spliceRectangleLast_chain (hio : i ≠ o) (hq : ∀ a k, q ∉ (range ∘ D.curve a) k)
    (h1 : D.HasPositiveIndex i o P)
    {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v v' : D.Generator i o}
    {p : Fin (L + 1) → D.Generator i o} (hch : D.IsDiscChain P v' v xs ys w ι p)
    (hw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o)) (xs k) (ys k)
      (w k))
    (hn : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve o) q (Quot.mk _ ⟨w k, hw k⟩) (n k))
    {c : D.RectClass x y z v'} (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j)
      (D.curve l) (D.curve o) c μ) (hn₀ : HasRectangleWinding q c n₀)
    (hf : ∀ k a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ s, Circle.exp (Θ s) = h a (w k s)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f k a)
    (ht : HasRectangleTurns h c θ) :
    ∃ c' : D.RectClass x y z v, (∃ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j)
        (D.curve l) (D.curve o) c' ν ∧ μ ≤ ν) ∧
      HasRectangleWinding q c' (n₀ + ∑ k, n (ι k)) ∧
      HasRectangleTurns h c' fun a => ![θ a 0, θ a 1, θ a 2, θ a 3 + ∑ k, f (ι k) a] := by
  induction L generalizing v with
  | zero =>
    obtain rfl : v' = v := hch.first.symm.trans hch.last
    refine ⟨c, ⟨μ, hμ, le_rfl⟩, by simpa using hn₀, ?_⟩
    convert ht using 1
    funext a k
    fin_cases k <;> simp
  | succ L ih =>
    have hch' : D.IsDiscChain P v' (p (Fin.last L).castSucc) xs ys w (ι ∘ Fin.castSucc)
        (p ∘ Fin.castSucc) :=
      { injective := hch.injective.comp (Fin.castSucc_injective _)
        first := by simpa using hch.first
        last := rfl
        source := fun k => hch.source k.castSucc
        target := fun k => by simpa [← Fin.castSucc_succ] using hch.target k.castSucc
        mem := fun k => by simpa [← Fin.castSucc_succ] using hch.mem k.castSucc }
    obtain ⟨c₁, ⟨ν, hν, hle⟩, hn₁, ht₁⟩ := ih hch'
    obtain rfl : p (Fin.last L).succ = v := by simpa [Fin.succ_last] using hch.last
    obtain ⟨hwd, hmem, ζ, hne⟩ := hch.mem (Fin.last L)
    obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve o) (D.transverse i o hio)
      (Quot.mk _ ⟨w (ι (Fin.last L)), hwd⟩ :
        D.DiscClass (p (Fin.last L).castSucc) (p (Fin.last L).succ))
    have hρ₁ := h1 _ _ _ _ hmem (exists_apply_ne_apply (Or.inr hwd.2.1) ⟨ζ, hne⟩) ρ hρ
    refine ⟨spliceRectangleLast c₁ (Quot.mk _ ⟨w (ι (Fin.last L)), hwd⟩), ⟨ν + ρ,
      Polygon.isRectangleClassIndex_spliceRectangleLast (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve o) (D.pair i o hio).crosses hν hρ, by linarith⟩, ?_, ?_⟩
    · rw [show n₀ + ∑ k, n (ι k) =
          (n₀ + ∑ k, n ((ι ∘ Fin.castSucc) k)) + n (ι (Fin.last L)) by
        rw [Fin.sum_univ_castSucc]; simp only [Function.comp_apply]; ring]
      exact hasRectangleWinding_spliceRectangleLast (hq i) (hq j) (hq l) (hq o) hn₁
        (hasClassMultiplicity_congr_ends (hch.source _) (hch.target _) (hw _) hwd (hn _))
    · convert ht₁.spliceLast (hf (ι (Fin.last L))) hwd using 1
      funext a k
      fin_cases k <;> simp [Fin.sum_univ_castSucc]
      ring

end FurtherProofs.RationalSurgery.FloerAnalysis.MultiDiagram

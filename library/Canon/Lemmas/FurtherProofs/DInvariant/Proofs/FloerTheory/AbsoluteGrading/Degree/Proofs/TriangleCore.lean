import Canon.Lemmas.FloerTheory.AbsoluteGrading.Algebra.TriangleValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.MovedPair
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.TripleMaslov

/-!
# The degrees at the vertices of a triangle

For a triple of a model given by the standard system and those moved by `s` and by `s` after `u`,
the degrees of the three vertices of a class of triangles differ from its shifted index by half the
genus, a quarter of the square of the first Chern class and three quarters of the signature, as
soon as the index of every translate is read on the classes and numbers of the vertices.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.translatedIndex_zero_sub_chernSquare`: the
  square of the first Chern class through the centred values.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.degreeOf_triangle`: the
  identity of the degrees. -/

open Set Function Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FiniteTypeFoundations.MoritaCore Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

section Square

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S}
  {x y v : SymmetricProductSpace S d}
  {w : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} {ka kb kc lx ly : H1 S →ₗ[ℤ] ℚ} {gx gy gv c₀ : ℚ}

omit [CompactSpace S] [Nonempty S] in
/-- The classes of a periodic boundary sum to zero. -/
theorem sum_circleClass_periodicBoundary (hT : IsPointedTriple a b c z) {P : S → ℤ}
    {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    ∑ i, (ja i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap (hT.2.1.1 i)) +
      ∑ i, (jb i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap (hT.2.2.1.1 i)) +
      ∑ i, (jc i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap
          (hT.2.2.2.1.1 i)) = 0 := by
  refine LinearMap.ext fun u => ?_
  have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hP) u
  simp only [LinearMap.add_apply, sum_smul_circleClass_apply, LinearMap.zero_apply] at h ⊢
  rw [← Int.cast_add, ← Int.cast_add]
  exact_mod_cast h

/-- **The index less a quarter of the square of the first Chern class** is the sum of the centred
values, when the index of every translate is read on the classes and numbers of the vertices. -/
theorem translatedIndex_zero_sub_chernSquare (hQ : IsIntersectionForm ℚ w) (halt : w.IsAlt)
    (hT : IsPointedTriple a b c z) (hd : 0 < d)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (hx : IsCentred (systemSpan ℚ hT.2.1) (systemSpan ℚ hT.2.2.1) ka kb lx)
    (hy : IsCentred (systemSpan ℚ hT.2.2.1) (systemSpan ℚ hT.2.2.2.1) kb kc ly)
    (hv : IsCentred (systemSpan ℚ hT.2.1) (systemSpan ℚ hT.2.2.2.1) ka kc (lx + ly))
    (hindex : ∀ (P : S → ℤ) (ja jb jc : Fin d → ℤ) ψ' (F : ℤ),
      HasPeriodicBoundary a b c z P ja jb jc → IsTranslatedBy ψ ψ' P → HasShiftedIndex z ψ' F →
        (F : ℚ) + c₀ = translatedIndex w ka kb kc lx ly gx gy gv
          (∑ i, (ja i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap (hT.2.1.1 i)))
          (∑ i, (jb i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap (hT.2.2.1.1 i)))
          (∑ i, (jc i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap (hT.2.2.2.1.1 i))))
    {q : ℚ} (hq : HasTriangleChernSquare z ψ q) :
    translatedIndex w ka kb kc lx ly gx gy gv 0 0 0 - q / 4 =
      pairValue w (systemSpan ℚ hT.2.1) (systemSpan ℚ hT.2.2.1) ka kb lx gx +
        pairValue w (systemSpan ℚ hT.2.2.1) (systemSpan ℚ hT.2.2.2.1) kb kc ly gy -
        pairValue w (systemSpan ℚ hT.2.1) (systemSpan ℚ hT.2.2.2.1) ka kc (lx + ly) gv := by
  obtain ⟨R, m, N, hm, hRR, hdual, rfl⟩ := hq
  obtain ⟨ra, rb, rc, -, -, -, hR, -, -⟩ := id hRR
  obtain ⟨-, -, hb, hc, -, -, hbc, -⟩ := id hT
  have hS := hasFreeSides_of_isPointedTriple hT
  have hN := hRR.eq_sum hS hR hR (eqOn_refl _ _) (eqOn_refl _ _)
  have hmem : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) (j : Fin d → ℤ),
      ∑ i, (j i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap
          (hg.1 i)) ∈ systemSpan ℚ hg := fun hg j =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hN, ← hQ.sum_apply hb hc hbc]
  refine translatedIndex_zero_sub_sq_div_four halt (hQ.systemSpan_isotropic _)
    (hQ.systemSpan_isotropic _) (hQ.systemSpan_isotropic _) hx hy hv (hmem hT.2.1 ra)
    (hmem hb rb) (hmem hc rc) (sum_circleClass_periodicBoundary hT hR)
    (Int.cast_ne_zero.2 hm.ne') fun A hA B hB C hC h => ?_
  obtain ⟨t, ja, jb, jc, P, ht, eA, eB, eC, hP, -⟩ :=
    exists_periodicBoundary_of_sum_eq_zero hT hd ψ hA hB hC h
  refine ⟨t, Int.cast_ne_zero.2 ht, ?_⟩
  obtain ⟨l, ⟨ψ₁, ψ₂, F₁, F₂, h₁, h₂, hF₁, hF₂, hl⟩, hRP⟩ := hdual P ⟨ja, jb, jc, hP⟩
  have hP' : HasPeriodicBoundary a b c z (-P) (-ja) (-jb) (-jc) := by
    simpa using hP.combination (-1) 0 hP
  have e₁ := hindex P ja jb jc ψ₁ F₁ hP h₁ hF₁
  have e₂ := hindex (-P) _ _ _ ψ₂ F₂ hP' h₂ hF₂
  rw [← eA, ← eB, ← eC] at e₁
  simp only [Pi.neg_apply, Int.cast_neg, neg_smul, Finset.sum_neg_distrib, ← eA, ← eB, ← eC] at e₂
  rw [← e₁, ← e₂, eC, hQ.sum_apply hb hc hbc,
    ← hRP.eq_sum hS hR hP (eqOn_refl _ _) (eqOn_refl _ _)]
  have hl' : (2 * l : ℚ) = F₁ - F₂ := by exact_mod_cast hl
  push_cast
  linear_combination (m : ℚ) * hl'

end Square

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x θ v : SymmetricProductSpace M.Surface n} {lx lθ : H1 M.Surface →ₗ[ℤ] ℚ} {gx gθ gv : ℚ}

/-- **The degrees at the vertices of a triangle.** -/
theorem degreeOf_triangle (hs : s ∈ M.fixedGroup) (hu : u ∈ M.fixedGroup) (hn : 0 < n)
    (hT : IsPointedTriple M.circle (M.movedCircle s) (M.movedCircle (u.trans s)) M.base)
    {ψ : TriangleClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s))
      (torus (range ∘ M.movedCircle (u.trans s))) x θ v}
    (hlx : IsCentred (M.standardSpan ℚ) (M.movedSpan s ℚ) (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading s))) lx)
    (hlθ : IsCentred (M.standardSpan ℚ) (M.movedSpan u ℚ) (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading u))) lθ)
    (hlv : IsCentred (M.standardSpan ℚ) (M.movedSpan (u.trans s) ℚ)
      (M.classMap ℚ (frameWinding 1)) (M.classMap ℚ (frameWinding (M.reading (u.trans s))))
      (lx + M.pushClass s lθ))
    (hindex : ∀ (P : M.Surface → ℤ) (ja jb jc : Fin n → ℤ) ψ' (F : ℤ),
      HasPeriodicBoundary M.circle (M.movedCircle s) (M.movedCircle (u.trans s)) M.base P ja jb jc →
      IsTranslatedBy ψ ψ' P → HasShiftedIndex M.base ψ' F →
        (F : ℚ) + n / 2 = translatedIndex M.form (M.classMap ℚ (frameWinding 1))
          (M.classMap ℚ (frameWinding (M.reading s)))
          (M.classMap ℚ (frameWinding (M.reading (u.trans s)))) lx (M.pushClass s lθ) gx
          (gθ - M.form (M.classMap ℚ (windingCrossed (M.reading s))) (M.pushClass s lθ)) gv
          (∑ i, (ja i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap (hT.2.1.1 i)))
          (∑ i, (jb i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap (hT.2.2.1.1 i)))
          (∑ i, (jc i : ℚ) • circleClass ℚ (FloerTheory.AbsoluteGrading.circleMap (hT.2.2.2.1.1 i))))
    {F : ℤ} (hF : (F : ℚ) + n / 2 = translatedIndex M.form (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading s)))
      (M.classMap ℚ (frameWinding (M.reading (u.trans s)))) lx (M.pushClass s lθ) gx
      (gθ - M.form (M.classMap ℚ (windingCrossed (M.reading s))) (M.pushClass s lθ)) gv 0 0 0)
    {q : ℚ} (hq : HasTriangleChernSquare M.base ψ q) {σ : ℤ}
    (hσ : IsTripleSignature M.circle (M.movedCircle s) (M.movedCircle (u.trans s)) M.base σ) :
    M.degreeOf s lx gx + M.degreeOf u lθ gθ - M.degreeOf (u.trans s) (lx + M.pushClass s lθ) gv =
      F + n / 2 - q / 4 + 3 / 4 * σ := by
  have hmoved := pairValue_moved hs hu hlθ gθ
  have hsq := translatedIndex_zero_sub_chernSquare M.form_spec.1 M.form_spec.2.1 hT hn
    (ψ := ψ) hlx (isCentred_moved hs hu hlθ) hlv hindex hq
  have hμ : (σ : ℚ) =
      -(frameMaslov 1 (M.reading s) (M.reading (u.trans s)) : ℚ) := by
    exact_mod_cast (isTripleSignature_iff_frameMaslov hs hu hn hT ψ).1 hσ
  have hspan : systemSpan ℚ hT.2.1 = M.standardSpan ℚ := rfl
  have hspan' : systemSpan ℚ hT.2.2.1 = M.movedSpan s ℚ := rfl
  have hspan'' : systemSpan ℚ hT.2.2.2.1 = M.movedSpan (u.trans s) ℚ := rfl
  rw [hspan, hspan', hspan''] at hsq
  have hfr := framePair_trans (d := coreFun n) 1 (M.reading s) (M.reading (u.trans s))
  simp only [degreeOf]
  linear_combination -hsq - hmoved - hfr - hF - (3 / 4 : ℚ) * hμ

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

/-
Lemmas of `OnceCrossing`, with lighter imports.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowNice
import Canon.Bridge.Proofs.Waldhausen.DiagonalPairs
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SmallFacts.Proofs.MeetsOnce
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CutSystem.Action.Proofs.Transitive
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Order.CompletePartialOrder

/-!
# Stabilisation maps from circles that cross once

The lemmas of `DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.OnceCrossing`
that the proofs of the Floer groups use.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_meetsOnce'`
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_preserves_carry_pair'`
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.span_pair_eq_top'`
-/

open Set Function Metric Topology FloerAnalysis HeegaardFloer

open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- Two vectors with nonzero area span the plane. -/
theorem span_pair_eq_top' {v w : ℂ} (h : (conj v * w).im ≠ 0) :
    Submodule.span ℝ ({v, w} : Set ℂ) = ⊤ := by
  refine eq_top_iff.2 fun z _ => Submodule.mem_span_pair.2
    ⟨(conj z * w).im / (conj v * w).im, (conj v * z).im / (conj v * w).im, ?_⟩
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring

/-- Circles that cross once transversally, read over the real plane, meet once. -/
theorem exists_meetsOnce' {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) {a c : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {x₀ : S}
    (hone : range a ∩ range c = {x₀})
    (htr : ∀ s t, a s = c t → (conj (velocity a s) * velocity c t).im ≠ 0) :
    ∃ x y : Canon.SimpleClosedCurve (𝓡 2) F, x.MeetsOnce y ∧ x.range = d '' range a ∧
      y.range = d '' range c := by
  have := SmoothEmbedding.isManifold_real S
  have hemb : ∀ {k : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ k →
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (d ∘ k) := fun {k} hk => by
    obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hk
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨d.contMDiff.comp h₁, d.injective.comp h₂, fun x => ?_⟩
    rw [mfderiv_comp x (d.contMDiff.mdifferentiable (by simp) _)
      (h₁.mdifferentiable (by simp) _), ← d.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (d.mfderivToContinuousLinearEquiv (by simp) (k x)).injective.comp (h₃ x)
  have hvel : ∀ {k : Circle → S} (hk : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ k) (t : ℝ),
      (Canon.SimpleClosedCurve.ofCircle (d ∘ k) (hemb hk)).velocity t =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d (k (Circle.exp (2 * π * t))) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
          ((2 * π) • velocity k (Circle.exp (2 * π * t))) := by
    intro k hk t
    set s := Circle.exp (2 * π * t)
    have hin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => 2 * π * (u - t)) t
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) := by
      have := ((hasDerivAt_id' t).sub_const t).const_mul (2 * π)
      rw [mul_one] at this
      exact this.hasFDerivAt.hasMFDerivAt
    have hk0 := MOV.mdifferentiableAt_angle hk.contMDiff s 0
    have hfun : (fun u => (d ∘ k) (Circle.exp (2 * π * u))) =
        d ∘ ((fun θ => k (s * Circle.exp θ)) ∘ fun u => 2 * π * (u - t)) := funext fun u => by
      simp only [s, Function.comp_apply]
      rw [← Circle.exp_add]
      ring_nf
    have h0 : 2 * π * (t - t) = 0 := by ring
    have hk1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => k (s * Circle.exp θ))
        (2 * π * (t - t)) := MOV.mdifferentiableAt_angle hk.contMDiff s _
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => (d ∘ k) (Circle.exp (2 * π * u))) t (1 : ℝ) = _
    rw [hfun, MOV.velocity_eq_mfderiv hk0]
    refine (mfderiv_comp_apply t (d.contMDiff.mdifferentiable (by simp) _)
      (hk1.comp t hin.mdifferentiableAt) _).trans ?_
    refine (congrArg _ ((mfderiv_comp_apply t hk1 hin.mdifferentiableAt _).trans
      (congrArg _ (DFunLike.congr_fun hin.mfderiv _)))).trans ?_
    have hD : ∀ (θ : ℝ) (p : S), θ = 0 → p = k s →
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d p : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
          ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => k (s * Circle.exp θ)) θ : ℝ →L[ℝ] ℂ) (2 * π)) =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d (k s) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
          ((2 * π) • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => k (s * Circle.exp θ)) 0
            : ℝ →L[ℝ] ℂ) 1) := by
      rintro _ _ rfl rfl
      have key : ∀ (L : ℝ →L[ℝ] ℂ) (r : ℝ), L r = r • L 1 := fun L r => by
        rw [← L.map_smul, smul_eq_mul, mul_one]
      exact congrArg _ (key _ _)
    have hone' : (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) (1 : ℝ) = 2 * π := by simp
    refine Eq.trans ?_ (hD _ _ h0
      (show k (s * Circle.exp (2 * π * (t - t))) = k s by rw [h0, Circle.exp_zero, mul_one]))
    exact congrArg (fun x : ℝ => (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d _ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => k (s * Circle.exp θ)) (2 * π * (t - t)) : ℝ →L[ℝ] ℂ) x))
      hone'
  refine ⟨.ofCircle (d ∘ a) (hemb ha), .ofCircle (d ∘ c) (hemb hc), ⟨fun s t hst => ?_, ?_⟩,
    ?_, ?_⟩
  · have hp : a (Circle.exp (2 * π * s)) = c (Circle.exp (2 * π * t)) := d.injective hst
    rw [hvel ha, hvel hc, ← hp]
    set L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d (a (Circle.exp (2 * π * s)))
    have hL : Surjective L := (d.mfderivToContinuousLinearEquiv (by simp) _).surjective
    set v := (2 * π) • velocity a (Circle.exp (2 * π * s))
    set w := (2 * π) • velocity c (Circle.exp (2 * π * t))
    have hvw : (conj v * w).im ≠ 0 := by
      have hne := htr _ _ hp
      simp only [v, w, Complex.real_smul, map_mul, Complex.conj_ofReal]
      rw [show ((2 * π : ℝ) : ℂ) * conj (velocity a (Circle.exp (2 * π * s))) *
          (((2 * π : ℝ) : ℂ) * velocity c (Circle.exp (2 * π * t))) =
          (((2 * π) ^ 2 : ℝ) : ℂ) * (conj (velocity a (Circle.exp (2 * π * s))) *
            velocity c (Circle.exp (2 * π * t))) by push_cast; ring, Complex.im_ofReal_mul]
      exact mul_ne_zero (by positivity) hne
    show Submodule.span ℝ ({L v, L w} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤
    rw [← image_pair, ← ContinuousLinearMap.coe_coe L, ← Submodule.map_span, span_pair_eq_top' hvw,
      Submodule.map_top]
    exact LinearMap.range_eq_top.2 hL
  · rw [Canon.SimpleClosedCurve.range_ofCircle, Canon.SimpleClosedCurve.range_ofCircle,
      range_comp, range_comp, ← image_inter (f := ⇑d) d.injective, hone,
        image_singleton, ncard_singleton]
  all_goals rw [Canon.SimpleClosedCurve.range_ofCircle, range_comp]

/-- A positive diffeomorphism of a connected surface carries one pair of smooth circles meeting
once to another: a product of twists matches the second circles, a product that keeps these then
matches the first ones. -/
theorem exists_preserves_carry_pair' {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F]
    (o : Manifold.Orientation (𝓡 2) F) {x y x₀ y₀ : Canon.SimpleClosedCurve (𝓡 2) F}
    (h : x.MeetsOnce y) (h₀ : x₀.MeetsOnce y₀) :
    ∃ φ : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F, o.Preserves o φ ∧ φ '' x.range = x₀.range ∧
      φ '' y.range = y₀.range := by
  have hsys : ∀ u v : Canon.SimpleClosedCurve (𝓡 2) F, u.MeetsOnce v →
      Canon.IsCutSystem fun _ : Fin 1 => v := by
    intro u v huv
    refine ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
    rw [iUnion_const, compl_eq_univ_sdiff]
    refine ⟨?_, Canon.isPreconnected_diff_of_odd o.toOther isOpen_univ isPreconnected_univ
      (subset_univ _) (subset_univ _) huv.1.symm (by rw [inter_comm, huv.2]; exact odd_one)⟩
    obtain ⟨c, hc⟩ := ncard_eq_one.1 huv.2
    by_contra hv
    have heq : ∀ t, u t = c := fun t => hc.subset ⟨mem_range_self t,
      by_contra fun ht => hv ⟨u t, mem_univ _, ht⟩⟩
    obtain ⟨n, hn⟩ := u.injective_mod 0 (1 / 2) ((heq _).trans (heq _).symm)
    have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
    omega
  obtain ⟨_, hT, hTy⟩ :=
    Canon.exists_isTwistGenerated_image_eq o.toOther (hsys _ _ h₀) (hsys _ _ h)
  obtain ⟨s, rfl, -⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o hT
  obtain ⟨u, hu, k, hk, hky, hkx⟩ := Canon.CarriedKeeping.of_meetsOnce o.toOther isOpen_univ
    (subset_univ _) (subset_univ _) (subset_univ _)
    (FurtherProofs.DInvariant.SmallFacts.meetsOnce_of_image h s (x.range_mapDiffeomorph s)
        (hTy 0).symm) h₀
  obtain ⟨φ, hφ, hφo⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o
    ((Canon.IsTwistGenerated.of_isotopy hk.isCompactlyIsotopicToId).comp
      ((Canon.TwistWord.isTwistGenerated_toDiffeomorph u).comp hT))
  exact ⟨φ, hφo, by rw [hφ, image_comp, image_comp, ← x.range_mapDiffeomorph s, hkx],
    by rw [hφ, image_comp, image_comp, hTy 0, (Canon.toDiffeomorph_keeps hu).2, hky]⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end

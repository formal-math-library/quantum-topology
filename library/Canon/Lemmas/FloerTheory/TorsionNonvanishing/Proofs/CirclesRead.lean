/-
Intersection numbers and relative degrees of circles read on another surface.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.MovedTriple
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Reparametrisation
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusTransport

/-!
# Circles read on another surface

The matrix of intersection numbers of two systems read by a positive diffeomorphism, with the
circles reordered and reparametrised, changes by permutations and signs of its rows and columns.
It does not change when a circle moves by a homotopy.  A pointed diffeomorphism gives a map of
generators that keeps the relative degrees.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_units_intersectionMatrix_read`: the matrix read.
* `FloerTheory.TorsionNonvanishing.algebraicIntersection_eq_of_homotopic`: homotopies.
* `FloerTheory.TorsionNonvanishing.exists_generatorMap`: the map of generators.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.GenusDetection FloerTheory.GradingAgreement

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Two circles with the same points have the same intersection numbers up to one sign. -/
theorem exists_units_algebraicIntersection {γ γ' : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ') (hr : range γ' = range γ) :
    ∃ ε : ℤˣ, ∀ δ : Circle → S, algebraicIntersection γ' δ = ε * algebraicIntersection γ δ := by
  obtain ⟨ε, hε, hv⟩ := MirrorDegree.exists_sign_velocity hγ hγ' hr
  choose t r ht hr' hvel using hv
  have hε' : (ε : ℤ) * (ε : ℤ) = 1 := by cases ε <;> simp_all
  refine ⟨⟨(ε : ℤ), (ε : ℤ), hε', hε'⟩, fun δ => ?_⟩
  rw [algebraicIntersection, algebraicIntersection, mul_finsum_mem]
  refine finsum_mem_eq_of_bijOn (fun p => (t p.1, p.2))
    ⟨fun p hp => show γ (t p.1) = δ p.2 from (ht p.1).symm.trans hp, fun p hp q hq e => ?_,
      fun q hq => ?_⟩ fun p hp => ?_
  · rw [Prod.mk.injEq] at e
    exact Prod.ext (hγ'.isEmbedding.injective ((ht p.1).trans (e.1 ▸ (ht q.1).symm))) e.2
  · obtain ⟨s, hs⟩ := hr.ge (mem_range_self q.1)
    refine ⟨(s, q.2), show γ' s = δ q.2 from hs.trans hq, Prod.ext ?_ rfl⟩
    exact hγ.isEmbedding.injective ((ht s).symm.trans hs)
  · show crossingSign γ' δ p.1 p.2 = (ε : ℤ) * crossingSign γ δ (t p.1) p.2
    unfold crossingSign
    rw [hvel, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, sign_mul, hr']
    generalize SignType.sign (starRingEnd ℂ (velocity γ (t p.1)) * velocity δ p.2).im = σ
    cases ε <;> cases σ <;> rfl

/-- **The matrix read on another surface.** -/
theorem exists_units_intersectionMatrix_read {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] {d : ℕ} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)
    {a b : Fin d → Circle → S} {a' b' : Fin d → Circle → T}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (ha' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i))
    (hb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hda : Pairwise fun i j => Disjoint (range (a' i)) (range (a' j)))
    (hdb : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j)))
    (hl : range (fun i => range (e ∘ a i)) = range (range ∘ a'))
    (hu : range (fun i => range (e ∘ b i)) = range (range ∘ b')) :
    ∃ (σ τ : Equiv.Perm (Fin d)) (εa εb : Fin d → ℤˣ), ∀ i j,
      intersectionMatrix a' b' (σ i) (τ j) = εa i * εb j * intersectionMatrix a b i j := by
  obtain ⟨σ, hσ⟩ := GradingDefect.exists_perm_range_eq hda (γ' := fun i => e ∘ a i) hl
  obtain ⟨τ, hτ⟩ := GradingDefect.exists_perm_range_eq hdb (γ' := fun i => e ∘ b i) hu
  choose εa hεa using fun i => exists_units_algebraicIntersection ((ha i).diffeomorph_comp e)
    (ha' (σ i)) (hσ i).symm
  choose εb hεb using fun j => exists_units_algebraicIntersection ((hb j).diffeomorph_comp e)
    (hb' (τ j)) (hτ j).symm
  refine ⟨σ, τ, εa, εb, fun i j => ?_⟩
  rw [intersectionMatrix_apply, intersectionMatrix_apply, hεa i,
    algebraicIntersection_swap (b' (τ j)), hεb j, algebraicIntersection_swap (e ∘ a i),
    MirrorDegree.algebraicIntersection_moved he (ha i).contMDiff (hb j).contMDiff]
  ring

/-- **Homotopic circles** have the same intersection number with a circle they cross
transversally. -/
theorem algebraicIntersection_eq_of_homotopic [CompactSpace S] {c γ γ' : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ')
    (hx : ∀ s t, c s = γ t → crossingSign c γ s t ≠ 0)
    (hx' : ∀ s t, c s = γ' t → crossingSign c γ' s t ≠ 0) {H : ℝ × Circle → S}
    (hH : Continuous H) (h0 : ∀ u, H (0, u) = γ u) (h1 : ∀ u, H (1, u) = γ' u) :
    algebraicIntersection c γ = algebraicIntersection c γ' := by
  obtain ⟨u, hu⟩ := exists_isDualMap hc
  rw [← degree_eq_algebraicIntersection hc hγ hx hu,
    ← degree_eq_algebraicIntersection hc hγ' hx' hu]
  refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => u (H (p.1, p.2)),
    u.continuous.comp (hH.comp (by fun_prop))⟩, fun v => ?_, fun v => ?_⟩⟩
  · exact congrArg u (h0 v)
  · exact congrArg u (h1 v)

/-- **Generators follow a pointed diffeomorphism** with their relative degrees. -/
theorem exists_generatorMap {D D' : PointedDiagram}
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (he : D.IsPointedDiffeomorphism D' e)
    (h : D'.d = D.d) : ∃ G : D.Generator → D'.Generator,
      (∀ x y m, D'.HasDegreeDifference (G x) (G y) m ↔ D.HasDegreeDifference x y m) ∧
      ∀ x q, x.1 = SymmetricProductSpace.mk q →
        (G x).1 = SymmetricProductSpace.mk fun i => e (q (Fin.cast h i)) := by
  obtain ⟨g', k', d', hd1', hd0', T, hT, lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  obtain ⟨hor, hl, hu, hw⟩ := he
  dsimp only at h
  subst h
  let σ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T := Diffeomorph.refl 𝓘(ℂ) T ∞
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq (σ := ⇑σ) σ.injective
    (γ := (D.pushforward e hor).lower) (D.pushforward e hor).lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq (σ := ⇑σ) σ.injective
    (γ := (D.pushforward e hor).upper) (D.pushforward e hor).upper_disjoint hud' hu
  refine ⟨fun x => Transport.generatorMap ha hb (D.pushGenerator e hor x), fun x y m => ?_,
    fun x q hx => ?_⟩
  swap
  · refine (Transport.coe_generatorMap ha hb _).trans ?_
    show Transport.symMap σ (SymFamily.symmetricMap e x.1) = _
    rw [hx, SymFamily.symmetricMap_mk, Transport.symMap_mk]
    rfl
  refine (FlavourLevels.hasDegreeDifference_iff_of_biholomorphism (σ := σ)
    (D := D.pushforward e hor)
    (D' := ⟨g', k', D.d, hd1', hd0', T, hT, lo', up', w', hls', hus', hld', hud', htr', hwi',
      hwn', hlc', huc'⟩)
    hl hu ?_ (Transport.generatorMap ha hb) (fun _ z q hz => ?_) _ _ m).trans
      (D.hasDegreeDifference_pushforward_iff e hor x y m)
  · show σ '' range (⇑e ∘ D.w) = _
    rw [range_comp, hw]
    exact image_id _
  · rw [Transport.coe_generatorMap, hz, Transport.symMap_mk]
    rfl

end FloerTheory.TorsionNonvanishing

end

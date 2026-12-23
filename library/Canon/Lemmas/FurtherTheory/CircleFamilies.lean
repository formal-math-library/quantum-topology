/-
Lemmas only: families of circles that cross, and those that a diffeotopy carries.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Segment

/-!
# Crossing families of circles and diffeotopies

Whether two families of embedded circles cross depends on the circles as sets only, and the circles
that a diffeotopy carries along move by an isotopy.

## Main results

* `FurtherTheory.crosses_of_range_eq`: crossing depends on the set of the circles.
* `FurtherTheory.isSmoothCircleIsotopy_of_diffeotopy`: the isotopy.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}

/-- Crossing a family depends only on the set of its circles. -/
theorem crosses_of_range_eq [SigmaCompactSpace S] {a b b' : Fin n → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hbd' : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j)))
    (h : CurveFamily.Crosses a b) (hr : range (range ∘ b') = range (range ∘ b)) :
    CurveFamily.Crosses a b' := by
  have hexp : ∀ (c : Circle → S), range (c ∘ Circle.exp) = range c :=
    fun c => Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩) c
  have hα := isCircleSystem_comp_exp (K := ∅) ha had fun i => disjoint_empty _
  have hγ := isCircleSystem_comp_exp (K := ∅) hb' hbd' fun i => disjoint_empty _
  have ht := (isTransverse_comp_exp ha hb h).of_range_eq
    (isCircleSystem_comp_exp (K := ∅) hb hbd fun i => disjoint_empty _) hγ fun i => by
      obtain ⟨j, hj⟩ := hr.le (mem_range_self i)
      exact ⟨j, (hexp _).trans (hj.symm.trans (hexp _).symm)⟩
  intro i j s u hsu
  have := ht.velocity_circleDescent hα hγ i j s u
    (by simpa [Manifold.circleDescent_comp_exp] using hsu)
  simpa [Manifold.circleDescent_comp_exp] using this

/-- The circles carried by a diffeotopy move by an isotopy. -/
theorem isSmoothCircleIsotopy_of_diffeotopy {A : Set S} {γ : Fin n → Circle → S}
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hA : ∀ i, Disjoint (range (γ i)) A) (Φ : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × S => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (hfix : ∀ s, ∀ x ∈ A, Φ s x = x) :
    IsSmoothCircleIsotopy A γ fun i => Φ 1 ∘ γ i := by
  refine ⟨fun i p => Φ p.1 (γ i p.2),
    fun i => hΦ.comp (contMDiff_fst.prodMk ((hγ i).contMDiff.comp contMDiff_snd)), ?_, rfl,
    fun t _ => ⟨fun i => ⟨(hγ i).diffeomorph_comp (Φ t), ?_⟩, fun i j hij => ?_⟩⟩
  · simp only [h0]
    rfl
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hu
    have he : Φ t (γ i u) = γ i u := (Φ t).injective (hfix t _ hu)
    exact disjoint_left.1 (hA i) (mem_range_self u) (he ▸ hu)
  · change Disjoint (range (⇑(Φ t) ∘ γ i)) (range (⇑(Φ t) ∘ γ j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective (Φ t).injective (hd hij)

end FurtherTheory

end

import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceCounts
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.Links2.Proofs.BasedDiagram.Basic
import Canon.Published2.NiceDiagram.PolygonCounts

/-!
# Holomorphic discs counted by bigons and squares

In a nice pointed Heegaard diagram the holomorphic discs of index one that avoid the basepoints are
counted by empty embedded bigons and squares. With coefficients in `ℤ / 2` the number of discs of
such a polygon is odd; with signs it is one.

## Main results

* `Published2.Links.BasedDiagram.hasPolygonCounts_iff`
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace Published2.Links.BasedDiagram

section Congr

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Set S}
  {x y : SymmetricProductSpace S d} {f g : S → ℤ} {n : ℕ}

/-- Whether a function is a polygon domain depends only on its values off the curves. -/
theorem isPolygonDomain_congr (h : EqOn f g (offCurves a b)) (hf : IsPolygonDomain a b n x y f) :
    IsPolygonDomain a b n x y g := by
  have hs : {p ∈ offCurves a b | f p = 1} = {p ∈ offCurves a b | g p = 1} :=
    ext fun p => and_congr_right fun hp => by rw [h hp]
  obtain ⟨⟨φ, hφ⟩, h₁, h₂, h₃, h₄, h₅⟩ := hf
  rw [hs] at h₂ h₅
  simp only [pointMeasureAt_congr h] at h₃ h₄
  exact ⟨⟨φ, fun p hp m => by rw [← h hp]; exact hφ p hp m⟩, fun p hp => h hp ▸ h₁ p hp, h₂, h₃, h₄,
    h₅⟩

end Congr

/-- **The counts of discs by polygons agree.** For a pointed Heegaard diagram and a path of almost
complex structures the discs of index one are counted by polygons in the sense of the proofs exactly
when for every domain of index one that avoids the basepoints the following holds: an empty embedded
bigon or square has the count function one and at most one disc, and otherwise there are no
discs. -/
theorem hasPolygonCounts_iff (D : PointedDiagram)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    FarFloer.Based.HasPolygonCounts (equiv D).1 J ↔
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (f : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
          ((∃ n ∈ ({1, 2} : Set ℕ),
              IsEmptyPolygon (range ∘ D.lower) (range ∘ D.upper) D.w n x.1 y.1 f) →
            NiceDiagram.countFunction (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1 f = 1 ∧
            (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
                (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
              unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard ≤ 1) ∧
          ((¬ ∃ n ∈ ({1, 2} : Set ℕ),
              IsEmptyPolygon (range ∘ D.lower) (range ∘ D.upper) D.w n x.1 y.1 f) →
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 φ = ∅) := by
  refine ⟨fun h x y φ f hf hw hm => ⟨fun ⟨n, hn, hp⟩ => ?_, fun hp => ?_⟩,
    fun h x y φ hw hm => ⟨fun f hf hp => ?_, fun hp => ?_⟩⟩
  · have h₁ := (h x y φ hw hm).1 f hf (by
      rcases hn with rfl | rfl
      exacts [Or.inl hp.1, Or.inr hp.1])
    exact ⟨(congrArg Nat.cast h₁).trans Nat.cast_one, h₁.le⟩
  · refine (h x y φ hw hm).2 fun ⟨g, hg, hp'⟩ => hp ?_
    have e := hg.eqOn hf
    rcases hp' with hp' | hp'
    exacts [⟨1, Or.inl rfl, isPolygonDomain_congr e hp', φ, hf, hw⟩,
      ⟨2, Or.inr rfl, isPolygonDomain_congr e hp', φ, hf, hw⟩]
  · obtain ⟨h₁, h₂⟩ := (h x y φ f hf hw hm).1 (by
      rcases hp with hp | hp
      exacts [⟨1, Or.inl rfl, hp, φ, hf, hw⟩, ⟨2, Or.inr rfl, hp, φ, hf, hw⟩])
    exact le_antisymm h₂ (ZMod.natCast_eq_one_iff_odd.1 h₁).pos
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    refine (h x y φ f hf hw hm).2 fun ⟨n, hn, hp'⟩ => hp ⟨f, hf, ?_⟩
    rcases hn with rfl | rfl
    exacts [Or.inl hp'.1, Or.inr hp'.1]

end Published2.Links.BasedDiagram

import Canon.Lemmas.FloerAnalysis.BP.PolygonDifferential
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Published2.NiceDiagram.PolygonCounts

/-!
# Discs counted by polygons

In a nice Heegaard diagram the holomorphic discs of index one are counted by the empty bigons and
squares.  The proofs state this for classes with some domain of this shape.  Officially this is a
statement about the count function of every domain.  Each class has a domain, unique off the curves,
and so the two agree.

## Main results

* `Published2.Links.FloerAnalysis.countsAsNice_iff`: discs counted by polygons.
* `Published2.Links.FloerAnalysis.isPolygonClass_iff`: the domains that count.
-/

open FloerAnalysis HeegaardFloer Set
open scoped Manifold ContDiff

namespace Published2.Links.FloerAnalysis

variable {D : PointedDiagram}

/-- **The domains that count.**  For every pointed diagram a function is a polygon of the proofs
exactly when it is an official empty bigon or square which is the domain of a class of index one. -/
theorem isPolygonClass_iff {x y : D.Generator} {f : D.Surface → ℤ} : BP.IsPolygonClass D x y f ↔
    (∃ n ∈ ({1, 2} : Set ℕ),
      IsEmptyPolygon (range ∘ D.lower) (range ∘ D.upper) D.w n x.1 y.1 f) ∧
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := by
  constructor
  · rintro ⟨⟨φ, hφ, hμ⟩, hw, hp⟩
    have hfree := (hφ.isWFree_iff fun m => D.w_notMem m).2 hw
    exact ⟨hp.elim (fun h => ⟨1, by simp, h, φ, hφ, hfree⟩) fun h => ⟨2, by simp, h, φ, hφ, hfree⟩,
      φ, hφ, hμ⟩
  · rintro ⟨⟨n, hn, hp, ψ, hψ, hfree⟩, φ, hφ, hμ⟩
    refine ⟨⟨φ, hφ, hμ⟩, (hψ.isWFree_iff fun m => D.w_notMem m).1 hfree, ?_⟩
    rcases hn with rfl | rfl
    exacts [Or.inl hp, Or.inr hp]

/-- **Discs counted by polygons.**  For every pointed diagram and every path of almost complex
structures the discs are counted as in a nice diagram in the sense of the proofs exactly when for
every domain of index one that avoids the basepoints the following holds: if it is an empty embedded
bigon or square, its count function is one, and otherwise there are no discs. -/
theorem countsAsNice_iff {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} :
    BP.CountsAsNice D J ↔ ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        ((∃ n ∈ ({1, 2} : Set ℕ),
            IsEmptyPolygon (range ∘ D.lower) (range ∘ D.upper) D.w n x.1 y.1 f) →
          NiceDiagram.countFunction (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1 f = 1) ∧
        ((¬ ∃ n ∈ ({1, 2} : Set ℕ),
            IsEmptyPolygon (range ∘ D.lower) (range ∘ D.upper) D.w n x.1 y.1 f) →
          unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ = ∅) := by
  have hpoly : ∀ {x y : D.Generator}
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
      {f : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ((∃ n ∈ ({1, 2} : Set ℕ),
        IsEmptyPolygon (range ∘ D.lower) (range ∘ D.upper) D.w n x.1 y.1 f) ↔
      (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) :=
    fun {x y φ f} hf hw => by
      simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
      exact or_congr (and_iff_left ⟨φ, hf, hw⟩) (and_iff_left ⟨φ, hf, hw⟩)
  have hempty : ∀ {x y : D.Generator}
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1},
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ = ∅ ↔
      moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ = ∅ := fun {x y φ} =>
    ⟨fun h => eq_empty_of_forall_notMem fun u hu => h.le ⟨u, hu, rfl⟩,
      fun h => eq_empty_of_forall_notMem fun _ ⟨u, hu, _⟩ => h.le hu⟩
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun φ => ?_
  constructor
  · intro h f hf hw hμ
    rw [hpoly hf hw, hempty]
    refine ⟨fun hp => ZMod.natCast_eq_one_iff_odd.2 ((h hw hμ).1 f hf hp),
      fun hn => (h hw hμ).2 fun ⟨g, hg, hgp⟩ => hn ?_⟩
    have hgf : EqOn g f (offCurves (range ∘ D.lower) (range ∘ D.upper)) := fun p hp =>
      (hf p hp _).1 ((hg p hp _).2 rfl)
    exact hgp.imp (BP.isEmptyPolygon_congr hgf) (BP.isEmptyPolygon_congr hgf)
  · intro h hw hμ
    refine ⟨fun f hf hp => ZMod.natCast_eq_one_iff_odd.1 ((h f hf hw hμ).1 ((hpoly hf hw).2 hp)),
      fun hn => ?_⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    exact hempty.1 ((h f hf hw hμ).2 fun hp => hn ⟨f, hf, (hpoly hf hw).1 hp⟩)

end Published2.Links.FloerAnalysis

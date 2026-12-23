/-
The counts of discs on the surfaces of a trivialised family.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Pushed
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Counts
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.ClassCounts

/-!
# The counts of discs on nearby surfaces

The diffeomorphism `Φ a` of a trivialised family of surfaces matches the discs of a path on the
symmetric product of the surface at the parameter `a` with those of the pulled back path, in the
classes that the map of the surfaces gives.  Hence both paths have the same counts.

## Main results

* `FurtherProofs.FloerNaturality.matchesDisks_of_isTrivialisedFamily`: the discs.
* `FurtherProofs.FloerNaturality.classCount_of_isTrivialisedFamily`: the counts.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality Metric

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ a : E} {W : Set (SymmetricProductSpace D.Surface D.d)} {r : ℝ}

/-- **The discs of a nearby surface.**  The diffeomorphism `Φ a` of a trivialised family matches
the discs of the pullback of a path at the parameter `a` with those of the path. -/
theorem matchesDisks_of_isTrivialisedFamily (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W)
    (hWV : W ⊆ A.nearDiagonal) (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r)
    (hh : IsOrientationPreservingOn (h a) univ)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (R a) D.d)) :
    ComplexTransport.MatchesDisks (q := SymmetricProductSpace.mk) (q' := SymmetricProductSpace.mk)
      (g := D.pushGenerator (h a) hh)
      (fun x y : D.Generator => D.pushClass (h a) hh x.1 y.1) (pullbackPath (Φ a) J) J := by
  have hoff : ∀ z ∉ W, Φ a z = symmetricHomeomorph (d := D.d) (h a) z := fun z hz => by
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective z
    exact (hF.apply_of_notMem _ (hr ha) q hz).trans (symmetricMap_mk _ q).symm
  have hlW : Disjoint (torus (range ∘ D.lower)) W := disjoint_left.2 fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) (Or.inl hs)
  have huW : Disjoint (torus (range ∘ D.upper)) W := disjoint_left.2 fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) (Or.inr hs)
  refine D.matchesDisks_pushforward_of_intertwines (h a) hh
    (fun s hs => hoff s (disjoint_left.1 hlW hs)) (fun s hs => hoff s (disjoint_left.1 huW hs))
    (fun x y u hu => ?_) (intertwines_pullbackPath (Φ a) J)
  obtain ⟨w, hwc, -, hhom⟩ := hF.exists_homotopicWith_comparisonMap hr ha hlW huW hu
  have h1 : ((Φ a).toHomeomorph : C(_, _)).comp u = (symmetricMap (h a)).comp w :=
    ContinuousMap.ext fun z => by
      show Φ a (u z) = SymmetricProductSpace.map (h a) (w z)
      rw [hwc z, map_comparisonMap]
  rw [h1]
  exact MaslovTransport.homotopicWith_comp (symmetricMap (h a)) (D.mapsTo_push (h a) D.lower)
    (D.mapsTo_push (h a) D.upper) rfl rfl hhom.symm

variable {Z : Type*} (f : Z → D.Surface) (Q : (ℤ → Prop) → (Z → ℤ → Prop) → Prop)

/-- **The counts of a nearby surface** are those of the pulled back path. -/
theorem classCount_of_isTrivialisedFamily (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W)
    (hWV : W ⊆ A.nearDiagonal) (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r)
    (hh : IsOrientationPreservingOn (h a) univ)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (R a) D.d))
    (x y : D.Generator) :
    classCount (h a ∘ f) (range ∘ (D.pushforward (h a) hh).lower)
        (range ∘ (D.pushforward (h a) hh).upper) J (D.pushGenerator (h a) hh x).1
        (D.pushGenerator (h a) hh y).1 Q =
      classCount f (range ∘ D.lower) (range ∘ D.upper) (pullbackPath (Φ a) J) x.1 y.1 Q := by
  have hm := matchesDisks_of_isTrivialisedFamily hF hWV hr ha hh J
  refine ComplexTransport.diskCount_eq_of_matchesDisks hm x y fun φ => iff_of_eq ?_
  exact congrArg₂ Q (funext fun μ => propext ((hm x y φ).1 μ)) (funext₂ fun z k =>
    propext (D.isClassMultiplicity_pushClass_iff (h a) hh x.1 y.1 φ (f z) k))

/-- The counts agree for two paths with as many discs in every class of index one. -/
theorem classCount_congr {x y : D.Generator}
    {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : ∀ φ : Degeneration.Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (Degeneration.Orbits D.lower D.upper J φ).ncard =
          (Degeneration.Orbits D.lower D.upper J' φ).ncard) :
    classCount f (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1 Q =
      classCount f (range ∘ D.lower) (range ∘ D.upper) J' x.1 y.1 Q := by
  refine finsum_congr fun φ => ?_
  split_ifs with hφ
  · exact congrArg Nat.cast (h φ hφ.1)
  · rfl

end FurtherProofs.FloerNaturality

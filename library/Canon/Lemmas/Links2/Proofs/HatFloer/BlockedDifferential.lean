/-
The signed differential without multiplicity at further points.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Published2.HatFloer.Differential

/-!
# The differential that avoids further points

The proofs about pointed Heegaard diagrams with further points count, with signs, the rigid discs
that meet neither the basepoints nor the further points.  This is the official differential of the
hat complex over the integers, for the basepoints and the further points together.

## Main results

* `Published2.Links.HatFloer.isBlockedClass_iff`: the classes that count.
* `Published2.Links.HatFloer.blockedDifferential_eq`: the differential.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace Published2.Links.HatFloer

/-- The entries of a signed differential on finitely many generators. -/
theorem signedDifferential_single_apply {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X} (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) {G : Set ↥(Tα ∩ Tβ)} [Finite G]
    (x y : G) :
    o.signedDifferential J P G (Finsupp.single x 1) y = o.signedCount J x y (P x y) := by
  classical
  have := Fintype.ofFinite G
  simp [CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finsupp.single_apply]

variable {D : PointedDiagram} {z : Finset D.Surface} {l : ℕ} {p : Fin l → D.Surface}

/-- The classes that meet neither the basepoints nor the points of `z` are those that the official
differential counts for the basepoints followed by the points of `z`. -/
theorem isBlockedClass_iff (hp : range p = z) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) :
    FarFloer.Signs.IsBlockedClass D z x y φ ↔
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ ↔
        μ = 1) ∧
      ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        (Fin.append D.w p i) φ n ↔ n = 0 := by
  obtain ⟨μ, hμ, hμ'⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  refine and_congr ⟨fun h ν => ⟨h ν, ?_⟩, fun h ν => (h ν).1⟩ ⟨fun h i => ?_, fun h => ⟨fun i => ?_,
    fun q hq => ?_⟩⟩
  · rintro rfl
    exact h μ hμ ▸ hμ
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact h.1 i
    · rw [Fin.append_right]
      exact h.2 _ (hp.subset (mem_range_self i))
  · have := h (Fin.castAdd l i)
    rwa [Fin.append_left] at this
  · obtain ⟨i, rfl⟩ := hp.superset hq
    have := h (Fin.natAdd D.k i)
    rwa [Fin.append_right] at this

/-- **The differential that avoids further points.** For every pointed diagram, all finitely many
further points `p 0, …, p (l - 1)`, every coherent system of orientations and every path of almost
complex structures, the signed count of the proofs is the official differential of the hat complex
on all generators, for the basepoints and the further points together. -/
theorem blockedDifferential_eq (hp : range p = z)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    FarFloer.Signs.blockedDifferential z o J =
      (Finsupp.domLCongr (Equiv.Set.univ D.Generator)).conj
        (Published2.HatFloer.hatDifferential (range ∘ D.lower) (range ∘ D.upper)
          (Fin.append D.w p) o J univ) := by
  have := D.finite_generator
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  have h := signedDifferential_single_apply o J (fun x y φ =>
    (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ ↔
      μ = 1) ∧ ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) (Fin.append D.w p i) φ n ↔ n = 0)
    (⟨x, mem_univ x⟩ : ↥univ) ⟨y, mem_univ y⟩
  refine (FarFloer.Signs.blockedDifferential_single_apply o J x y).trans
    (Eq.trans ?_ (h.symm.trans ?_))
  · exact congrArg _ (funext fun φ => propext (isBlockedClass_iff hp φ))
  · change Published2.HatFloer.hatDifferential (range ∘ D.lower) (range ∘ D.upper)
      (Fin.append D.w p) o J univ (Finsupp.single ⟨x, mem_univ x⟩ 1) ⟨y, mem_univ y⟩ = _
    simp [LinearEquiv.conj_apply]

end Published2.Links.HatFloer

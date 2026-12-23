/-
On a diagram without circles every system of orientations is canonical.
-/
import Canon.HeegaardFloer.PlusHomology
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Laurent
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree
import Canon.Lemmas.Manifold3.Heegaard

/-!
# Orientations of diagrams without circles

A Heegaard diagram of genus zero has no circles.  Its twisted complex has no differential and one
triple at each level, so each system of orientations is canonical.

## Main result

* `HeegaardFloer.isCanonicalOrientation_of_genus_eq_zero`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace HeegaardFloer

/-- In a symmetric product of dimension zero the twisted complex has the homology of Laurent
polynomials, whatever the signs. -/
theorem hasLaurentHomology_of_dim_eq_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] (a b : Fin 0 → Set S) (z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))
    (w : ∀ x y : ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b),
      WhitneyClass (torus.model SymmetricProductSpace.mk a) (torus.model SymmetricProductSpace.mk b)
        (x : SymmetricProductSpace S 0) y →
          Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S 0) → ℤ)
    (G : Set ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b))
    {x₀ : ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b)}
    (hx₀ : x₀ ∈ G) :
    HasLaurentHomology
      (AnalyticDiagram.twistedInfinityDifferential.model SymmetricProductSpace.mk a b z J w G)
      (AnalyticDiagram.twistedBasis.model SymmetricProductSpace.mk a b z G x₀)
      (AnalyticDiagram.IsUPowerShift.model SymmetricProductSpace.mk a b z x₀) := by
  have := SphereDiagram.subsingleton_symmetricProduct S
  have h0 : AnalyticDiagram.twistedInfinityDifferential.model SymmetricProductSpace.mk a b z J w G =
      0 := by
    refine Finsupp.lhom_ext fun t r => ?_
    rw [AnalyticDiagram.twistedInfinityDifferential.model, Finsupp.linearCombination_single,
      finsum_eq_zero_of_forall_eq_zero fun u => ?_, smul_zero, LinearMap.zero_apply]
    rw [Finsupp.single_eq_zero]
    unfold AnalyticDiagram.twistedInfinityDifferential.count
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => one_ne_zero
        ((SphereDiagram.index_eq_zero_and_multiplicity_eq_zero a b z φ).1 1 ((h.1.1 1).2 rfl))
    · rfl
  have hdom {x y : SymmetricProductSpace S 0} {φ : WhitneyClass
      (torus.model SymmetricProductSpace.mk a) (torus.model SymmetricProductSpace.mk b) x y} {n : ℤ}
      {P : S → ℤ} (h : AnalyticDiagram.HasNormalizedDomain SymmetricProductSpace.mk a b z φ n P) :
      n = 0 ∧ P = 0 := by
    have hn := (SphereDiagram.index_eq_zero_and_multiplicity_eq_zero a b z φ).2 n h.1
    refine ⟨hn, funext fun p => ?_⟩
    have := (SphereDiagram.index_eq_zero_and_multiplicity_eq_zero a b p φ).2 _ (h.2.1 p (by simp))
    simpa [hn] using this
  rw [h0]
  refine hasLaurentHomology_zero (f := fun t => -t.2.1) ⟨fun _ _ => mem_univ _, ?_, ?_⟩ ?_
  · rintro ⟨x, i, P⟩ ⟨-, ψ, n, h⟩ ⟨x', i', P'⟩ ⟨-, ψ', n', h'⟩ e
    exact Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (neg_injective e) ((hdom h).2.trans (hdom h').2.symm))
  · refine fun m _ => ⟨(x₀, -m, 0), ⟨hx₀, Quot.mk _ ⟨PointModel.disk _,
      PointModel.isWhitneyDisk_disk _ a b _ _⟩, 0,
      (PointModel.hasClassMultiplicity_iff _ a b z _ 0).2 rfl,
      fun p _ => (PointModel.hasClassMultiplicity_iff _ a b p _ _).2 rfl, fun _ _ => rfl⟩,
      neg_neg m⟩
  · rintro t k (⟨rfl, rfl⟩ | ⟨ψ, n, P, hP, hk, rfl⟩) v -
    · change -(v.2.1 - 1) = -v.2.1 + 1
      ring
    · have h1 := (SphereDiagram.index_eq_zero_and_multiplicity_eq_zero a b z ψ).1 _ hk
      have h2 := (hdom hP).1
      change -(v.2.1 - n) = -v.2.1 + k
      omega

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [CompactSpace M] in
/-- Without circles there is no periodic domain, as the surface is connected. -/
theorem eq_zero_of_isPeriodicDomain_of_genus_eq_zero {D : AnalyticDiagram o} (h0 : D.genus = 0)
    {φ : M → ℤ} (hφ : Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ)
    {y : M} (hy : y ∈ (D.lowerBody ∩ D.upperBody) \
      (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i)) : φ y = 0 := by
  have hC := D.isDiagram.complexStructure
  have : IsEmpty (Fin D.genus) := h0 ▸ Fin.isEmpty
  have hc : Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
      Manifold3.circleSet (fun i => D.inclusion ∘ D.upper i) = ∅ := by
    simp [Manifold3.circleSet]
  refine (hφ.1 y hy _ ?_).symm.trans (hφ.2.1 _ rfl)
  rw [hc, sdiff_empty]
  exact hC.isHeegaardSplitting.isConnected_inter.isPreconnected.subset_connectedComponentIn hy.1
    subset_rfl (hC.range_eq ▸ mem_range_self _)

/-- **Without circles every system of orientations is canonical**, for a structure with a
generator. -/
theorem isCanonicalOrientation_of_genus_eq_zero {D : AnalyticDiagram o} (h0 : D.genus = 0)
    (or : D.Orientations) {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hs : (D.spinGenerators s).Nonempty) : D.IsCanonicalOrientation or s := by
  have key (G : Set D.Generator) (J : D.StructurePath) (x₀ : D.Generator) (hx₀ : x₀ ∈ G) :
      HasLaurentHomology (D.twistedInfinityDifferential or J G) (D.twistedBasis G x₀)
        (D.IsUPowerShift x₀) := by
    obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
    dsimp only at h0
    subst h0
    exact hasLaurentHomology_of_dim_eq_zero (S := S) _ _ z J _ _ hx₀
  have hadm : D.IsAdmissibleFor .infinity s :=
    ⟨fun _ φ hφ ⟨_, hy, hne⟩ =>
      absurd (eq_zero_of_isPeriodicDomain_of_genus_eq_zero h0 hφ hy) hne,
    fun _ φ hφ ⟨_, hy, hne⟩ =>
      absurd (eq_zero_of_isPeriodicDomain_of_genus_eq_zero h0 hφ hy) hne⟩
  exact ⟨hadm, hs, univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun J _ => key _ J.1⟩

end HeegaardFloer

end

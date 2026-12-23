/-
Degree-one triangulations with ordered vertices as cycles of decorated tetrahedra.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.LocalDegreeOne
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SmallSimplex
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.FlattenedClass
import Canon.Lemmas.FurtherNotions.UnorderedGluing.DecoratedCycle
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Permutation

/-!
# Ordered triangulations as decorated cycles

Flattenings of an idealization of a map of degree one decorate its lifts. The cycle that they form
has the standard class at every point of the manifold.

## Main results

* `FurtherNotions.UnorderedGluing.exists_isDecoratedCycle`
* `FurtherNotions.UnorderedGluing.relativeClass_hatLift`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision Finsupp Hyperbolic Hyperbolic.CompleteStructure DecoratedSimplex
  Hyperbolic.CompleteStructure.IsCuspCoordinates
open scoped MatrixGroups

namespace FurtherNotions.UnorderedGluing

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {K : OrderedGluing} {ε : Fin K.numTet → ℤ}

/-- **Strong flattenings decorate the lifts.** -/
theorem exists_isDecoratedCycle (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {v : S.Cusp → SignedVec}
    (hv : letI := cuspAction hΓ; ∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p)
    (hvp : ∀ p, (v p).point = p.1) {φ : K.Space → CuspCompactification S.Γ} (hφ : Continuous φ)
    (I : IdealizationData S.Γ K φ) (hε : K.IsOrientation ε)
    {F : Fin K.numTet → FlattenedBloch.Flattening} (hF : ∀ t, (F t).z = I.shape t)
    (hs : FlattenedBloch.IsStrongFlattening K ε F) :
    letI := cuspAction hΓ
    ∃ D : Fin K.numTet → DecoratedSimplex.Simplex 4, (∀ t, flattening (D t) = F t) ∧
      IsDecoratedCycle (h.ballSystem hΓ) (lift hΓ) v (h.hatLift hΓ hφ I) D ε := by
  let _ := cuspAction hΓ
  obtain ⟨V, hVp, hVc, hne, hVg⟩ := h.exists_vertexVectors hΓ v hv hvp hφ I
  let G : Fin K.numTet → Fin 4 → Fin K.numTet → Fin 4 → SL(2, ℂ) → Prop :=
    fun j i j' i' B => K.partner (j, i) = (j', i') ∧
      ∀ n : Fin 3, B • V j (i.succAbove n) = V j' (i'.succAbove n)
  obtain ⟨c, s, hs, hc, hg⟩ := StrongFlattening.exists_potentials_of_isStrongFlattening hε hs
  obtain ⟨σ, hσv, hσ, hσf⟩ := StrongFlattening.exists_decoration G hne
    (fun j i j' i' B hB => hB.2) (fun t => (F t).z.1)
    (fun t => by rw [hF]; exact ratio_vertexVectors I hVp hne t)
    (fun t => (F t).p) (fun t => (F t).q) c s hs
    (fun j i j' i' B hB n => by simpa only [hB.1] using hc (j, i) n)
    (fun j i j' i' B hB => by simpa only [hB.1] using hg (j, i))
  refine ⟨σ, fun t => ?_, fun t => ⟨fun x ⟨e, e', hee, he, he'⟩ => ?_, fun e p hp => ?_⟩,
    K.partner, K.partner_partner, hε.2, fun f => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hσ t
    rw [flattening]
    simp only [h1, h2, h3]
  · exact ⟨_, congrArg (h.hatHomeomorph hΓ).symm
      (h.closedLift_eq hΓ hφ I t x (stdSimplex.ne_vertex_of_ne_zero hee he he')).symm⟩
  · rw [hσv]
    exact hVc t e p hp
  · obtain ⟨γ, hγ, -⟩ := h.exists_smul_face_eq hΓ hφ I f
    exact ⟨γ, hγ, (hσf _ _ _ _ _ ⟨rfl, hVg f γ hγ⟩).symm⟩

/-- **The cycle of a map of degree one has the standard class** at every point of the manifold. -/
theorem relativeClass_hatLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {φ : C(K.Space, CuspCompactification S.Γ)} (hφ : HasDegreeOne K ε φ)
    (I : IdealizationData S.Γ K φ) {c : ℤ}
    (hc : ∀ u ∈ openSimplex, simplexClass u = c • stdClass u)
    {ν : ClassFamily 3 (CuspCompactification S.Γ)}
    (hν : ∀ p : UpperHalfSpace, Carries stdClass ν (AdmissibleData.projCoord S) p.coordinates)
    (p : UpperHalfSpace) :
    relativeClass ({CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)}ᶜ : Set _)
        (push (h.hatProj hΓ) 3 (∑ t, single (h.hatLift hΓ φ.continuous I t) (ε t))) =
      c • ν (CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)) := by
  obtain ⟨s, v, P, hv, rfl, hP, hinj, -⟩ := S.exists_smallSimplex hΓ p
  obtain rfl : P = projectedSimplex S.Γ s := ContinuousMap.ext hP
  obtain ⟨hs, hcl⟩ := relativeClass_ofPoint_comp hc hν s _ hP hinj v hv
  rw [h.push_hatLift hΓ φ.continuous I ε, ← hP, ← K.localClass_eq_relativeClass_imageChain]
  show K.localClass ε φ _ = _
  rw [hφ.localClass_eq s v hinj hv, ← relativeClass_single, hcl, smul_comm c, smul_smul]
  rcases hs with e | e <;> simp [e]

end FurtherNotions.UnorderedGluing

/-
The holomorphic discs of a class at a long neck.
-/
import Canon.Lemmas.ComplementaryLemmas.NeckModuli
import Canon.Lemmas.Sutured.PathClamp

/-!
# The holomorphic discs of a class at a long neck

A long neck identifies the unparametrised discs of index one for all classes together. If a class
of the diagram and one of the connected sum correspond to no other class, then their spaces of
holomorphic discs are homeomorphic, by a map that commutes with the translations of the strip.

## Main results

* `FloerAnalysis.IsLongNeck.exists_homeomorph_moduliSpace`
-/

open HeegaardFloer ComplementaryLemmas
open scoped Manifold

namespace FloerAnalysis

/-- A homeomorphism of disjoint unions that carries one summand onto one summand gives a
homeomorphism of the two. -/
theorem nonempty_homeomorph_of_sigma {ι κ : Type*} {A : ι → Type*} {B : κ → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ k, TopologicalSpace (B k)] (e : (Σ i, A i) ≃ₜ Σ k, B k) {i : ι}
    {k : κ} (h : ∀ u, u.1 = i ↔ (e u).1 = k) : Nonempty (A i ≃ₜ B k) := by
  have key : e '' Set.range (Sigma.mk i) = Set.range (Sigma.mk k) := by
    rw [Set.range_sigmaMk, Set.range_sigmaMk]
    ext v
    obtain ⟨u, rfl⟩ := e.surjective v
    simp [h]
  exact ⟨((Topology.IsEmbedding.sigmaMk.toHomeomorph).trans (e.image _)).trans
    ((Homeomorph.setCongr key).trans Topology.IsEmbedding.sigmaMk.toHomeomorph.symm)⟩

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J}

/-- The path of a stabilisation is nearly symmetric for the data of the diagram. -/
theorem StabilisationDatum.isNearlySymmetric (K : StabilisationDatum D J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J :=
  (K.isNearlySymmetric_interp 1).congr fun r hr => (K.interp_of_one_le 1 le_rfl r hr).symm

/-- At a long neck, and at every longer one, a class `φ` of the diagram and a class `φ'` of the
connected sum, of index one and determined by one another through their multiplicities, have
homeomorphic spaces of holomorphic discs, by a map that commutes with translations. -/
theorem IsLongNeck.exists_homeomorph_moduliSpace {ε : ℝ} {s : X.SpinClass}
    (h : IsLongNeck K ε s J') {η : Set.Ioo (0 : ℝ) (1 / 4)} (hle : (η : ℝ) ≤ ε)
    {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s)
    {x' y' : SymmetricProductSpace (K.ConnectedSum η) (D.genus + 1)}
    (hx' : K.AppendsCrossing η id x.1 x') (hy' : K.AppendsCrossing η id y.1 y')
    {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1}
    {φ' : WhitneyClass (torus (K.lowerCurves η)) (torus (K.upperCurves η)) x' y'}
    (hφ : IsMaslovIndex _ _ φ 1) (hφ' : IsMaslovIndex _ _ φ' 1)
    (hmult : ∀ φ₁ φ₁', K.IsCorrespondingClass η φ₁ φ₁' → (φ₁ = φ ↔ φ₁' = φ')) :
    ∃ e : moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J _ _ _ _ φ ≃ₜ
        moduliSpace 𝓘(ℝ, Fin (D.genus + 1) → ℂ) (K.path η) _ _ _ _ φ',
      ∀ u v τ, translate τ u.1 = v.1 → translate τ (e u).1 = (e v).1 := by
  obtain ⟨η', h', hid⟩ := h.2.2 η η.2.1 hle
  obtain rfl := Subtype.ext h'
  obtain ⟨hlow, -, e, he⟩ := hid x hx y hy x' y' hx' hy'
  obtain ⟨a⟩ := nonempty_homeomorph_of_sigma e (i := ⟨φ, hφ⟩) (k := ⟨φ', hφ'⟩) fun u => by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact hmult _ _ (he u)
  have := NeckModuli.discreteTopology K.isNearlySymmetric hφ (hlow φ 1 le_rfl hφ)
  obtain ⟨b, hb⟩ := ModuliSplitting.exists_homeomorph_of_unparametrized
    (fun u => NeckModuli.exists_ne_of_diagram hφ) (fun u => NeckModuli.exists_ne hφ') a
  refine ⟨b, fun u v τ huv => ?_⟩
  obtain rfl : ModuliSplitting.shift u τ = v := Subtype.ext huv
  exact (congrArg Subtype.val ((hb u).2 τ)).symm

end FloerAnalysis

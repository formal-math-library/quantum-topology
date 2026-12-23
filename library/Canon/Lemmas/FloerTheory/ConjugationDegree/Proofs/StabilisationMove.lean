/-
The chain maps of stabilisations are homotopic to homogeneous maps.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.PlacedSum
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.StripMoves

/-!
# The degree of stabilisation maps

The map `x ↦ x × {c}` keeps the differences of relative degrees in a torsion structure, as classes
go to classes of the same index and multiplicity at the basepoint, and so does the count of the
strips of a family.  So the chain map of a stabilisation is homotopic to a homogeneous map.

## Main results

* `FloerTheory.ConjugationDegree.isHomogeneousUpToHomotopy_stabilisation`: the move.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis HeegaardFloer HeegaardFloer.Involutive.LocalMap
open FloerTheory.NaturalityStabilisation (exists_generatorEquiv)
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerTheory.ConjugationDegree

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
  (ht : HasTorsionChernClass X.orientation s)
include ht

/-- **Adding the crossing keeps the differences of relative degrees.** -/
theorem sub_eq_of_appendsCrossing (hh : K.IsPlacedBy ε D' J' h) (hgen : D'.genus = D.genus + 1)
    {M : D.Generator → ℤ} (hM : D.IsRelativeGrading (D.spinGenerators s) M)
    {M' : D'.Generator → ℤ} (hM' : D'.IsRelativeGrading (D'.spinGenerators s) M')
    {x x' : D.Generator} (hx : x ∈ D.spinGenerators s) (hx' : x' ∈ D.spinGenerators s)
    {y y' : D'.Generator} (hy : y ∈ D'.spinGenerators s) (hy' : y' ∈ D'.spinGenerators s)
    (h₁ : K.AppendsCrossing ε h x.1 y.1) (h₂ : K.AppendsCrossing ε h x'.1 y'.1) :
    M' y - M' y' = M x - M x' := by
  rcases Nat.eq_zero_or_pos D.genus with h0 | h0
  · obtain ⟨-, ⟨u⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero h0 (D.spinGenerators s)
    obtain ⟨e, he⟩ := exists_generatorEquiv hh
    have hxx : x = x' := (u.uniq x).trans (u.uniq x').symm
    rw [(he x y).1 h₁, (he x' y').1 h₂, hxx, sub_self, sub_self]
  · obtain ⟨φ, μ, k, hμ, hk⟩ := exists_class hx hx'
    obtain ⟨ψ, hμ', hk'⟩ := exists_class_appendsCrossing hh hgen h0 h₁ h₂ hμ hk
    rw [sub_eq_shiftedIndex ht hM hx hx' φ hμ hk, sub_eq_shiftedIndex ht hM' hy hy' ψ hμ' hk']

/-- **The map of a stabilisation.** -/
theorem isHomogeneousUpToHomotopy_stabilisation {n n' : FloerVertex X f s}
    {M : n.diagram.Generator → ℤ} {M' : n'.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n'.diagram.IsRelativeGrading (n'.diagram.spinGenerators s) M')
    {K₀ : StabilisationDatum n.diagram n.path} {δ : ℝ} {J₁ : n'.diagram.StructurePath}
    (stretched : IsStretchedStabilisation K₀ δ n'.diagram J₁)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsStabilisationChainMap n n' K₀ δ J₁ φ) :
    IsHomogeneousUpToHomotopy n n' M M' φ := by
  obtain ⟨hδ, k, ψ, -, hk, rfl, -, T, L, -, -, e⟩ := hφ
  obtain ⟨a, ha⟩ := exists_shiftsBy (M := fun x : n.diagram.spinGenerators s => M x.1)
    (M' := fun y : n'.diagram.spinGenerators s => M' y.1)
    (c := pointCoefficient fun (x : n.diagram.spinGenerators s)
      (y : n'.diagram.spinGenerators s) => K₀.AppendsCrossing ⟨δ, hδ⟩ k x.1.1 y.1.1)
    fun x y m x' y' m' h₁ h₂ => by
      simp only [pointCoefficient, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at h₁ h₂
      have := sub_eq_of_appendsCrossing ht hk stretched.1 hM hM' x.2 x'.2 y.2 y'.2 h₁.2 h₂.2
      omega
  obtain ⟨b, hb⟩ := exists_shiftsBy (M := fun x : n'.diagram.spinGenerators s => M' x.1)
    (M' := fun y : n'.diagram.spinGenerators s => M' y.1)
    (c := fun x y : n'.diagram.spinGenerators s => continuationCount (range ∘ n'.diagram.lower)
      (range ∘ n'.diagram.upper) n'.diagram.basepoint L x.1.1 y.1.1)
    fun x y m x' y' m' h₁ h₂ => by
      have e₁ := (sub_eq_of_continuationCount ht hM' x.2 h₁).2
      have e₂ := (sub_eq_of_continuationCount ht hM' x'.2 h₂).2
      omega
  exact .of_homotopic e
    (.of_isHomogeneous e.2.1 (isHomogeneous_comp ha.isHomogeneous hb.isHomogeneous))

end FloerTheory.ConjugationDegree

end

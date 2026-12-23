/-
Lemmas only: triangle maps without circles and their conjugates.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.FlavourMaps
import Canon.Lemmas.FloerTheory.TriangleChainMaps.GenusZeroCounts
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.OutputPair
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.ConjugateMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.TriangleSteps

/-!
# Counts of triangles in genus zero

Without circles the differentials vanish and the count of triangles does not depend on the family.
So all families over the triangle give one map of a change of circles, and conjugation carries
triangle maps to triangle maps.

## Main results

* `FurtherProofs.FloerNaturality.isLowerChainMap_conjugate_of_genus_eq_zero`: the upper circles.
* `FurtherProofs.FloerNaturality.isUpperChainMap_conjugate_of_genus_eq_zero`: the lower circles.
-/

open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FloerTheory.TriangleEdges
open FurtherTheory.FloerNaturality.Associativity (HasFlavour)
open FloerTheory.TriangleChainMaps
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A generic property of families over the triangle holds for some family. -/
theorem exists_of_holdsForGeneric {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {P : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop}
    (hP : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P) : ∃ K, P K := by
  obtain ⟨⟨K, hK⟩, G, -, hd, hG⟩ := hP 1 le_rfl
  have : Nonempty {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac 1 K} := ⟨⟨K, hK⟩⟩
  obtain ⟨K, hK⟩ := hd.nonempty
  exact ⟨K.1, hG K hK⟩

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n m : FloerVertex X f s}

/-- A matching of the generators of vertices without circles is homotopic to itself. -/
theorem areHomotopic_of_genus_eq_zero (hn : n.diagram.genus = 0) (hm : m.diagram.genus = 0)
    (r : n.diagram.spinGenerators s → m.diagram.spinGenerators s → Prop) :
    n.AreHomotopic m (levelMap (pointCoefficient r) f.levels)
      (levelMap (pointCoefficient r) f.levels) := by
  have := AnalyticBridge.finite_generator m.diagram
  have hf : HasFlavour f (pointCoefficient r) :=
    ⟨fun x y k hk => if_neg fun h => hk.ne h.1, fun _ x y => (finite_singleton 0).subset fun k hk =>
      by_contra fun h => hk (if_neg fun h' => h h'.1)⟩
  have h₁ : n.chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero n.diagram hn n.path _ _
  have h₂ : m.chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero m.diagram hm m.path _ _
  refine IsEquivariantChainMap.homotopic ⟨hf.levelMap_lowerLevel, ?_⟩
  rw [h₁, h₂]
  exact (LinearMap.comp_zero _).trans (LinearMap.zero_comp _).symm

/-- Without circles all families give one map of a change of the upper circles. -/
theorem areHomotopic_upper_of_genus_eq_zero
    (σ : UpperTriangleStep f s n.diagram n.path m.diagram m.path) (h0 : n.diagram.genus = 0)
    (p : ↥(torus (range ∘ n.diagram.upper) ∩ torus (range ∘ σ.third))) {θ}
    (hθ : θ = Finsupp.single (p, ⟨0, mem_Iic.2 le_rfl⟩) 1) (K K') :
    n.AreHomotopic m (levelMap (σ.coefficient K θ) f.levels)
      (levelMap (σ.coefficient K' θ) f.levels) := by
  rw [hθ, upper_coefficient_eq σ h0, upper_coefficient_eq σ h0]
  exact areHomotopic_of_genus_eq_zero h0 ((genus_eq_of_homeomorph σ.surfaceEquiv).trans h0) _

/-- Without circles all families give one map of a change of the lower circles. -/
theorem areHomotopic_lower_of_genus_eq_zero
    (σ : LowerTriangleStep f s n.diagram n.path m.diagram m.path) (h0 : n.diagram.genus = 0)
    (p : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ n.diagram.lower))) {θ}
    (hθ : θ = Finsupp.single (p, ⟨0, mem_Iic.2 le_rfl⟩) 1) (K K') :
    n.AreHomotopic m (levelMap (σ.coefficient K θ) f.levels)
      (levelMap (σ.coefficient K' θ) f.levels) := by
  rw [hθ, lower_coefficient_eq σ h0, lower_coefficient_eq σ h0]
  exact areHomotopic_of_genus_eq_zero h0 ((genus_eq_of_homeomorph σ.surfaceEquiv).trans h0) _

variable {s' : Manifold.VectorFieldClass (𝓡 3) X.carrier} (hs : SmoothEulerStructure.conj s = s')

/-- Without circles, conjugation carries triangle maps of the upper circles to those of the
lower. -/
theorem isLowerChainMap_conjugate_of_genus_eq_zero
    (σ : UpperTriangleStep f s n.diagram n.path m.diagram m.path) (h0 : n.diagram.genus = 0)
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} (hφ : IsUpperChainMap n m σ φ) :
    IsLowerChainMap (conjugateVertex hs n) (conjugateVertex hs m) (conjugateUpper hs σ)
      (conjugateMap hs φ) := by
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  have : IsEmpty (Fin (n.diagram.genus + 1 - 1)) := hd ▸ Fin.isEmpty
  refine (σ.toTripleData.isConjugateTriple_image n.diagram.upper σ.third).holdsForGenericPath
    (fun J₂ _ hJ => ?_) hφ
  obtain ⟨⟨θ, hθ⟩, hall⟩ := hJ
  obtain ⟨K, hK⟩ := exists_of_holdsForGeneric (hall θ hθ)
  replace hK : n.AreHomotopic m φ (levelMap (σ.coefficient K θ) f.levels) := hK
  have hφK := areHomotopic_conjugateMap hs hK
  rw [conjugateMap_levelMap hs fun x y x' y' hx hy i => coefficient_conjugateUpper hs
    (fun _ _ _ _ => Subsingleton.elim (α := Fin (n.diagram.genus + 1 - 1) → ℂ) _ _) hx hy σ θ i]
    at hφK
  obtain ⟨u⟩ := nonempty_unique_generator (a := range ∘ n.diagram.upper) (b := range ∘ σ.third) hd
  obtain rfl := (isTopGenerator_iff hd default _ _).1 hθ
  have key := fun θ' => isTopGenerator_iff (z := (conjugateDiagram n.diagram).basepoint)
    (a := range ∘ σ.toTripleData.conjugate.third)
    (b := range ∘ (conjugateDiagram n.diagram).lower) hd
    (σ.toTripleData.isConjugateCurves_upper.generatorEquiv default)
    (conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) J₂) θ'
  obtain ⟨F, h₁, -, h₃⟩ := (conjugateUpper hs σ).exists_isNearlySymmetric
  refine ⟨⟨_, (key _).2 rfl⟩, fun θ' hθ' T hT => ?_⟩
  obtain ⟨hex, G, hG, hGd, -⟩ := (holdsForGenericTriangleFamily_const_iff hd h₃ h₁
    (conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) J₂) (conjugateVertex hs n).path
    (conjugateUpper hs σ).output True).2 trivial T hT
  have e : σ.toTripleData.isConjugateCurves_upper.chainMap (Iic (0 : ℤ))
      (Finsupp.single (default, ⟨0, mem_Iic.2 le_rfl⟩) 1) = θ' :=
    (Finsupp.domLCongr_single _ _ _).trans ((key θ').1 hθ').symm
  rw [e] at hφK
  exact ⟨hex, G, hG, hGd, fun K' _ => hφK.trans (areHomotopic_lower_of_genus_eq_zero
    (n := conjugateVertex hs n) (m := conjugateVertex hs m) (conjugateUpper hs σ) h0 _
    ((key θ').1 hθ') _ _)⟩

/-- Without circles, conjugation carries triangle maps of the lower circles to those of the
upper. -/
theorem isUpperChainMap_conjugate_of_genus_eq_zero
    (σ : LowerTriangleStep f s n.diagram n.path m.diagram m.path) (h0 : n.diagram.genus = 0)
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} (hφ : IsLowerChainMap n m σ φ) :
    IsUpperChainMap (conjugateVertex hs n) (conjugateVertex hs m) (conjugateLower hs σ)
      (conjugateMap hs φ) := by
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  have : IsEmpty (Fin (n.diagram.genus + 1 - 1)) := hd ▸ Fin.isEmpty
  refine (σ.toTripleData.isConjugateTriple_image σ.third n.diagram.lower).holdsForGenericPath
    (fun J₂ _ hJ => ?_) hφ
  obtain ⟨⟨θ, hθ⟩, hall⟩ := hJ
  obtain ⟨K, hK⟩ := exists_of_holdsForGeneric (hall θ hθ)
  replace hK : n.AreHomotopic m φ (levelMap (σ.coefficient K θ) f.levels) := hK
  have hφK := areHomotopic_conjugateMap hs hK
  rw [conjugateMap_levelMap hs fun x y x' y' hx hy i => coefficient_conjugateLower hs
    (fun _ _ _ _ => Subsingleton.elim (α := Fin (n.diagram.genus + 1 - 1) → ℂ) _ _) hx hy σ θ i]
    at hφK
  obtain ⟨u⟩ := nonempty_unique_generator (a := range ∘ σ.third) (b := range ∘ n.diagram.lower) hd
  obtain rfl := (isTopGenerator_iff hd default _ _).1 hθ
  have key := fun θ' => isTopGenerator_iff (z := (conjugateDiagram n.diagram).basepoint)
    (a := range ∘ (conjugateDiagram n.diagram).upper)
    (b := range ∘ σ.toTripleData.conjugate.third) hd
    (σ.toTripleData.isConjugateCurves_third_lower.generatorEquiv default)
    (conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) J₂) θ'
  obtain ⟨F, h₁, h₂, -⟩ := (conjugateLower hs σ).exists_isNearlySymmetric
  refine ⟨⟨_, (key _).2 rfl⟩, fun θ' hθ' T hT => ?_⟩
  obtain ⟨hex, G, hG, hGd, -⟩ := (holdsForGenericTriangleFamily_const_iff hd h₁ h₂
    (conjugateVertex hs n).path (conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) J₂)
    (conjugateLower hs σ).output True).2 trivial T hT
  have e : σ.toTripleData.isConjugateCurves_third_lower.chainMap (Iic (0 : ℤ))
      (Finsupp.single (default, ⟨0, mem_Iic.2 le_rfl⟩) 1) = θ' :=
    (Finsupp.domLCongr_single _ _ _).trans ((key θ').1 hθ').symm
  rw [e] at hφK
  exact ⟨hex, G, hG, hGd, fun K' _ => hφK.trans (areHomotopic_upper_of_genus_eq_zero
    (n := conjugateVertex hs n) (m := conjugateVertex hs m) (conjugateLower hs σ) h0 _
    ((key θ').1 hθ') _ _)⟩

end FurtherProofs.FloerNaturality

end

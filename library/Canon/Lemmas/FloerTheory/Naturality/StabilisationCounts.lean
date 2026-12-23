/-
Corresponding discs of index one give equal coefficients of the differentials.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts

/-!
# Counts of corresponding discs

Classes that correspond, with homeomorphic spaces of unparametrised discs, give homeomorphic spaces
of all discs of index one.  If the discs of index one on two diagrams correspond, with equal
multiplicities at the basepoints, and those of one multiplicity are finitely many, then the
coefficients of the two differentials are equal.

## Main results

* `FloerTheory.NaturalityStabilisation.exists_homeomorph_indexOneModuli`: the discs of index one.
* `FloerTheory.NaturalityStabilisation.levelCount_eq`: equal coefficients.
-/

open Set Function
open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NaturalityStabilisation

/-- Homeomorphisms of the summands over a bijection of the indices give one of the disjoint
unions. -/
private def sigmaHomeomorph {α α' : Type*} {β : α → Type*} {β' : α' → Type*}
    [∀ a, TopologicalSpace (β a)] [∀ a, TopologicalSpace (β' a)] (e : α ≃ α')
    (F : ∀ a, β a ≃ₜ β' (e a)) : (Σ a, β a) ≃ₜ Σ a, β' a :=
  (Equiv.sigmaCongr e fun a => (F a).toEquiv).toHomeomorphOfContinuousOpen
    (continuous_sigma_map.2 fun a => (F a).continuous : Continuous (Sigma.map e fun a => F a))
    (isOpenMap_sigma_map.2 fun a => (F a).isOpenMap)

section Classes

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {n n' : ℕ}
  {a b : Fin n → Set S} {a' b' : Fin n' → Set S'}
  {J : ℝ → ∀ x : SymmetricProductSpace S n,
    TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' n',
    TangentSpace 𝓘(ℝ, Fin n' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n' → ℂ) x}
  {x y : SymmetricProductSpace S n} {x' y' : SymmetricProductSpace S' n'}

/-- **The discs of index one of corresponding classes** form homeomorphic spaces. -/
theorem exists_homeomorph_indexOneModuli
    (Ψ : WhitneyClass (torus a) (torus b) x y ≃ WhitneyClass (torus a') (torus b') x' y')
    (hμ : ∀ φ, IsMaslovIndex a b φ 1 ↔ IsMaslovIndex a' b' (Ψ φ) 1)
    (hF : ∀ φ, Nonempty
      (UnparametrizedModuliSpace 𝓘(ℝ, Fin n → ℂ) J (torus a) (torus b) x y φ ≃ₜ
        UnparametrizedModuliSpace 𝓘(ℝ, Fin n' → ℂ) J' (torus a') (torus b') x' y' (Ψ φ))) :
    ∃ Θ : IndexOneModuli a b J x y ≃ₜ IndexOneModuli a' b' J' x' y', ∀ u, (Θ u).1.1 = Ψ u.1.1 := by
  exact ⟨sigmaHomeomorph (Ψ.subtypeEquiv hμ) fun φ => (hF φ.1).some, fun _ => rfl⟩

end Classes

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {x y : D.Generator} {x' y' : D'.Generator}

/-- Membership off the curves of a diagram. -/
theorem mem_offCurves_iff {z : D.Surface} :
    z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ↔
      (∀ i, z ∉ range (D.lower i)) ∧ ∀ i, z ∉ range (D.upper i) := by
  simp [offCurves, curveUnion]

/-- The basepoint is off the curves. -/
theorem basepoint_mem_offCurves :
    D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  have h := fun j => DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ : Fin 1 => D.basepoint) (fun _ => rfl) 0 j
  exact mem_offCurves_iff.2 ⟨fun j => (h j).1, fun j => (h j).2⟩

/-- **Corresponding discs give equal coefficients.** -/
theorem levelCount_eq
    (Θ : IndexOneModuli (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1 ≃
      IndexOneModuli (range ∘ D'.lower) (range ∘ D'.upper) J' x'.1 y'.1)
    (hΘ : ∀ u m, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint u.1.1 m ↔
      IsClassMultiplicity (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint (Θ u).1.1 m) {n : ℤ}
    (hfin : Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n)) :
    levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
        x'.1 y'.1 n =
      levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        x.1 y.1 n := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨ha', hb', hab'⟩ := DiagramClasses.isCurveFamily_and_crosses D'.isDiagram (a := D'.lower)
    (b := D'.upper) fun _ _ => ⟨rfl, rfl⟩
  let e : DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n ≃
      DiscLevels.LevelDisc D'.lower D'.upper D'.basepoint J' x' y' n :=
    Θ.subtypeEquiv fun u => hΘ u n
  have hfin' := Finite.of_equiv _ e
  rcases lt_or_ge n 0 with hn | hn
  · exact (if_pos hn).trans (if_pos hn).symm
  · exact (DiscLevels.levelCount_eq_natCard ha' hb' hab' basepoint_mem_offCurves hn hfin').trans
      ((congrArg Nat.cast (Nat.card_congr e).symm).trans
        (DiscLevels.levelCount_eq_natCard ha hb hab basepoint_mem_offCurves hn hfin).symm)

end FloerTheory.NaturalityStabilisation

end

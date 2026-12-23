/-
Moves whose maps lift to the groups over the integers.
-/
import Canon.FloerAnalysis.Naturality.IntegralLift
import Canon.HeegaardFloer.OrientationClass
import Canon.Lemmas.FloerTheory.Naturality.InducedBijection
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Vertex

/-!
# Moves over the integers

A map of Floer groups over the field with two elements lifts to the integers when the coherent
orientations at its two ends correspond, with the same differences, and each has an isomorphism over
the integers with this reduction.  The lift may carry the classes on one set of generators to classes
on another one, as the map itself may.  Such lifts compose.  They are defined for diagrams with any
paths of almost complex structures, and so for vertices.

## Main definitions

* `FurtherProofs.ContactClass.orientedCount or J`: the coefficients over the integers.
* `FurtherProofs.ContactClass.IsIntegralClassOn n o T h`: the class `h` over the integers has a
  cycle on the generators in `T`.
* `FurtherProofs.ContactClass.KeepsDifferences s μ`: a correspondence of orientations.
* `FurtherProofs.ContactClass.IsSignedLift T T' m`: the map `m` lifts and carries classes.
* `FurtherProofs.ContactClass.HasSignedLift n T n' T' m`: the same between two vertices.

## Main results

* `FurtherProofs.ContactClass.IsSignedLift.trans`: lifts compose.
* `FurtherProofs.ContactClass.isModTwoReduction_map`: maps given by coefficients and reductions.
* `FurtherProofs.ContactClass.exists_lift_of_coefficients`: lifts given by coefficients.
-/

open FloerAnalysis HeegaardFloer Set
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

section Coefficients

variable {G G' : Type*} {L : Set ℤ} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
  {d : G → G → ℤ → ZMod 2} {d' : G' → G' → ℤ → ZMod 2} {F : G → G' → ℤ → ℤ}

/-- The map with reduced coefficients is the reduction of the map. -/
theorem levelMap_cast_mapRange [Finite G'] (hF : FlavourLevels.IsSummable F L) (v : G × L →₀ ℤ) :
    levelMap (fun x y k => (F x y k : ZMod 2)) L
        (v.mapRange (Int.cast : ℤ → ZMod 2) Int.cast_zero) =
      (levelMap F L v).mapRange (Int.cast : ℤ → ZMod 2) Int.cast_zero := by
  have hF' : FlavourLevels.IsSummable (fun x y k => (F x y k : ZMod 2)) L := fun x y i hi =>
    (hF x y i hi).subset fun k hk => ⟨hk.1, fun h => hk.2 (by simp [h])⟩
  ext ⟨y, k⟩
  rw [Finsupp.mapRange_apply, FlavourLevels.levelMap_apply hF, FlavourLevels.levelMap_apply hF',
    Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun p _ => (Int.cast_mul _ _).symm

/-- **Reductions are carried to reductions** by maps whose coefficients reduce to each other. -/
theorem isModTwoReduction_map [Finite G'] (hF : FlavourLevels.IsSummable F L)
    {e : levelHomology c L →ₗ[ℤ[X]] levelHomology c' L}
    {m : levelHomology d L →ₗ[(ZMod 2)[X]] levelHomology d' L}
    (he : InducesOnHomology (levelMap F L) e)
    (hm : InducesOnHomology (levelMap (fun x y k => (F x y k : ZMod 2)) L) m)
    {h : levelHomology c L} {g : levelHomology d L} (hg : IsModTwoReduction h g) :
    IsModTwoReduction (e h) (m g) := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, rfl⟩ := hg
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw
  obtain ⟨hv', ev⟩ := he.2.2 v hv
  obtain ⟨hw', ew⟩ := hm.2.2 w hw
  exact ⟨⟨_, hv'⟩, ⟨_, hw'⟩, ev.symm, by simp [hvw, levelMap_cast_mapRange hF], ew.symm⟩

end Coefficients

section Paths

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D D' D'' : AnalyticDiagram o}
  {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- The coefficients of the differential over the integers of a diagram at a path. -/
abbrev orientedCount (or : D.Orientations) (J : D.StructurePath) {S : Set D.Generator} (x y : S)
    (k : ℤ) : ℤ :=
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
    (fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O) k

/-- The class `h` over the integers is represented by a cycle whose generators lie in `T`. -/
def IsIntegralClass (or : D.Orientations) (J : D.StructurePath) (T : Set D.Generator)
    (h : D.integralHomology or J f (D.spinGenerators s)) : Prop :=
  IsClassOn (c := orientedCount or J) (L := f.levels) {y : D.spinGenerators s | y.1 ∈ T} h

/-- The correspondence `μ` of the orientations of two diagrams with generators keeps their
differences. -/
def KeepsDifferences (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (μ : D.Orientations → D'.Orientations) : Prop :=
  (D.spinGenerators s).Nonempty → (D'.spinGenerators s).Nonempty →
    ∀ or or' δ, AnalyticDiagram.HasOrientationDifference or or' (D.spinGenerators s) δ →
      AnalyticDiagram.HasOrientationDifference (μ or) (μ or') (D'.spinGenerators s) δ

/-- The map `m` of the Floer groups at two paths *lifts to the integers*, carrying the classes on
`T` to classes on `T'`: for corresponding orientations an isomorphism over the integers has it as its
reduction. -/
def IsSignedLift {J : D.StructurePath} (T : Set D.Generator) {J' : D'.StructurePath}
    (T' : Set D'.Generator) (m : D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)) : Prop :=
  ∃ μ : D.Orientations → D'.Orientations, KeepsDifferences s μ ∧
    ∀ or, ∃ e : D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
        D'.integralHomology (μ or) J' f (D'.spinGenerators s),
      (∀ h g, IsModTwoReduction h g → IsModTwoReduction (e h) (m g)) ∧
        ∀ h, IsIntegralClass or J T h → IsIntegralClass (μ or) J' T' (e h)

variable {J : D.StructurePath} {J' : D'.StructurePath} {J'' : D''.StructurePath}
  {T U : Set D.Generator} {T' : Set D'.Generator} {T'' : Set D''.Generator}
  {m : D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]] D'.homology J' f (D'.spinGenerators s)}
  {m' : D'.homology J' f (D'.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
    D''.homology J'' f (D''.spinGenerators s)}

theorem IsSignedLift.refl (h : T ⊆ U) :
    IsSignedLift (J := J) (J' := J) (f := f) (s := s) T U (.refl _ _) :=
  ⟨id, fun _ _ _ _ _ => id,
    fun _ => ⟨.refl _ _, fun _ _ => id, fun _ hh => hh.mono fun _ hy => h hy⟩⟩

/-- **Lifts compose**, if the diagram in the middle has generators. -/
theorem IsSignedLift.trans (hs : (D'.spinGenerators s).Nonempty) (h : IsSignedLift T T' m)
    (h' : IsSignedLift T' T'' m') : IsSignedLift T T'' (m.trans m') := by
  obtain ⟨μ, hμ, H⟩ := h
  obtain ⟨ν, hν, H'⟩ := h'
  refine ⟨ν ∘ μ, fun h₁ h₂ o o' δ hδ => hν hs h₂ _ _ δ (hμ h₁ hs o o' δ hδ), fun o => ?_⟩
  obtain ⟨e, he, hT⟩ := H o
  obtain ⟨e', he', hT'⟩ := H' (μ o)
  exact ⟨e.trans e', fun a g hg => he' _ _ (he a g hg), fun a ha => hT' _ (hT a ha)⟩

/-- **Lifts given by coefficients.**  A bijective map over the integers whose coefficients reduce to
those of the map `m`, and lead from `T` to `T'`. -/
theorem exists_lift_of_coefficients {or : D.Orientations} {or' : D'.Orientations}
    {F : D.spinGenerators s → D'.spinGenerators s → ℤ → ℤ}
    (hF : FlavourLevels.IsSummable F f.levels)
    {e : D.integralHomology or J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology or' J' f (D'.spinGenerators s)} (hb : Function.Bijective e)
    (he : InducesOnHomology (cG := orientedCount or J) (cG' := orientedCount or' J')
      (levelMap F f.levels) e)
    (hm : InducesOnHomology (levelMap (fun x y k => (F x y k : ZMod 2)) f.levels) m.toLinearMap)
    (hT : ∀ x y, x.1 ∈ T → y.1 ∉ T' → ∀ i ∈ f.levels, ∀ j ∈ f.levels, F x y (i - j) = 0) :
    ∃ e : D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
        D'.integralHomology or' J' f (D'.spinGenerators s),
      (∀ h g, IsModTwoReduction h g → IsModTwoReduction (e h) (m g)) ∧
        ∀ h, IsIntegralClass or J T h → IsIntegralClass or' J' T' (e h) := by
  have := AnalyticBridge.finite_generator D'
  exact ⟨.ofBijective e hb, fun _ _ hg => isModTwoReduction_map hF he hm hg,
    fun _ hh => IsClassOn.map he (fun x hx y hy => hT x y hx hy) hh⟩

end Paths

section Vertices

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The coefficients of the differential over the integers at a vertex. -/
abbrev signedCoefficient (n : FloerVertex X f s) (o : n.diagram.Orientations) :
    n.diagram.spinGenerators s → n.diagram.spinGenerators s → ℤ → ℤ :=
  orientedCount o n.path

/-- The Floer group over the integers at a vertex. -/
abbrev integralGroup (n : FloerVertex X f s) (o : n.diagram.Orientations) : ModuleCat ℤ[X] :=
  n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s)

/-- The class `h` over the integers at the vertex `n` is represented by a cycle whose generators lie
in `T`. -/
abbrev IsIntegralClassOn (n : FloerVertex X f s) (o : n.diagram.Orientations)
    (T : Set n.diagram.Generator) (h : integralGroup n o) : Prop :=
  IsIntegralClass o n.path T h

/-- The map `m` between the Floer groups of two vertices *lifts to the integers*, carrying the
classes on `T` to classes on `T'`. -/
abbrev HasSignedLift (n : FloerVertex X f s) (T : Set n.diagram.Generator) (n' : FloerVertex X f s)
    (T' : Set n'.diagram.Generator) (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop :=
  IsSignedLift T T' m

end Vertices

end FurtherProofs.ContactClass

end

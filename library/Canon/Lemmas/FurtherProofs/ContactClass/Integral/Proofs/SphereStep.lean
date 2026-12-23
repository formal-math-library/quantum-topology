/-
Over the integers the vertices of genus zero have stabilisations.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingCarrying
import Canon.Lemmas.FloerApplications.ContactIndependence.SignedStabilisation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.SphereEdge
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.PathChange
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StabilisationClasses
import Canon.StatementNotions.SignedStepMap

/-!
# Stabilisations in genus zero over the integers

A vertex of genus zero has one generator, and so does its stabilisation, where all discs are
constant.  So for any systems of orientations at the two vertices the matching of the generators,
followed by a change of the path, is an isomorphism over the integers.

## Main results

* `FurtherProofs.ContactClass.orientedCount_eq_zero_of_forall_eq`: constant discs do not count.
* `FurtherProofs.ContactClass.exists_isSignedStepMap_of_genus_eq_zero`: the isomorphism.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set
open FurtherTheory.FloerNaturality.Placement StatementNotions
open FloerAnalysis.AnalyticBridge (IsRegular)
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {D : AnalyticDiagram X.orientation}

/-- **Constant discs do not count** in the differential over the integers. -/
theorem orientedCount_eq_zero_of_forall_eq {J : D.StructurePath}
    (h : ∀ x y φ, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x y φ, ∀ w, u w = x)
    (or : D.Orientations) {S : Set D.Generator} (x y : S) (k : ℤ) :
    orientedCount or J x y k = 0 := by
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  unfold orientedCount AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with hφ
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun O ⟨u, hu, _⟩ => ?_
    obtain ⟨-, hW, hu', -⟩ := id hu
    obtain ⟨c, c', hc⟩ := GLUA.exists_ne_of_isMaslovIndex ha hb hab x.1.2 ((hφ.1 1).2 rfl)
      one_ne_zero hW hu'
    exact absurd ((h _ _ φ u hu c).trans (h _ _ φ u hu c').symm) hc
  · rfl

/-- The complex structure is a nearly symmetric path of every diagram. -/
theorem isNearlySymmetricPathFor_complexStructure (D : AnalyticDiagram X.orientation) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
      (fun _ => complexStructure D.SymProduct) := by
  obtain ⟨_, ⟨_, _, _, h, _⟩, _⟩ := D.exists_isNearlySymmetric
  exact ComplexStructurePath.isNearlySymmetricPathFor_smul_I h D.metric

/-- From a point to a crossing, in dimensions that are equal to zero and one. -/
private theorem carriesOrientation_of_dim_eq {d d' : ℕ} (hd : d = 0) (hd' : d' = 1)
    {X₀ X : Type*} [TopologicalSpace X₀] [ChartedSpace (Fin d → ℂ) X₀]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X₀] [Subsingleton X₀] [TopologicalSpace X]
    [ChartedSpace (Fin d' → ℂ) X] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X]
    {𝒥₀ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X₀)}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X)} {Tα₀ Tβ₀ : Set X₀} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥₀ Tα₀ Tβ₀) (o' : CoherentOrientation 𝒥 Tα Tβ) (U : Set X₀)
    (F : X₀ → X) (h₀ : complexStructurePath X₀ ∈ 𝒥₀) (h : complexStructurePath X ∈ 𝒥)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d' → ℂ) (complexStructurePath X))
    (ε : ↥(Tα₀ ∩ Tβ₀) → ℤˣ) :
    CarriesOrientation U F (fun _ => complexStructurePath X₀) (complexStructurePath X) o o' ε := by
  subst hd hd'
  exact carriesOrientation_crossing o o' U F h₀ h hac (fun _ _ _ => rfl) ε

/-- **Stabilisations in genus zero over the integers.**  From a vertex of genus zero a step leads to
one of positive genus, for all systems of orientations at the two vertices. -/
theorem exists_isSignedStepMap_of_genus_eq_zero (n : FloerVertex X Flavour.hat s)
    (hn : n.diagram.genus = 0) :
    ∃ n' : FloerVertex X Flavour.hat s, 0 < n'.diagram.genus ∧
      ∀ (o : n.diagram.Orientations) (o' : n'.diagram.Orientations),
        ∃ e, IsSignedStepMap n n' o o' e := by
  obtain ⟨n', K, ε, J', h0, hs, hgen, hstr, hlong, hconst⟩ :=
    exists_stabilisation_of_genus_eq_zero FloerTheory.GenericPaths.nonempty_genericPaths n hn
  refine ⟨n', h0, fun o o' => ?_⟩
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  have hd₁ : n'.diagram.genus + 1 - 1 = 1 := by rw [hstr.1, hn]
  have hd' : 0 < n'.diagram.genus + 1 - 1 := hd₁.symm ▸ one_pos
  have hI : IsEmpty (Fin (n.diagram.genus + 1 - 1)) := hd ▸ Fin.isEmpty
  have hsub : Subsingleton (SymmetricProductSpace n.diagram.Surface (n.diagram.genus + 1 - 1)) :=
    hd ▸ inferInstance
  let g : n.diagram.Generator :=
    ⟨SymmetricProductSpace.mk hI.elim, ⟨_, hI.elim, rfl⟩, _, hI.elim, rfl⟩
  obtain ⟨hε, h, hp⟩ := hstr.2
  obtain ⟨e₀, he₀⟩ := FloerTheory.NaturalityStabilisation.exists_generatorEquiv hp
  have : Subsingleton n'.diagram.Generator := e₀.symm.injective.subsingleton
  have hr : IsRegular n'.diagram hd' J' :=
    ⟨hlong.2.1, fun x y φ u hu ⟨t, ht⟩ => absurd (hconst x y φ u hu t) ht⟩
  obtain ⟨c, hc, -⟩ := exists_isSignedStripCount.{0} hd' n'.isAdmissible hr
    (FloerTheory.GenericPaths.isRegular_of_mem hd' n'.mem_generic) o'
  set r := fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
    K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1
  have h1 : ∀ x y, r x y → signedPointCoefficient r (fun _ _ => 1) x y 0 = 1 := fun x y hxy => by
    simp [signedPointCoefficient, hxy]
  have h2 : ∀ x y k, ¬(k = 0 ∧ r x y) → signedPointCoefficient r (fun _ _ => 1) x y k = 0 :=
    fun x y k hxy => if_neg hxy
  obtain ⟨σ, hσ⟩ := exists_inducesOnHomology_of_appendsCrossing hp (or := o) (or' := o')
    (fun x y x' y' _ _ => (orientedCount_eq_zero_of_forall_eq hconst o' x' y' 0).trans
      (orientedCount_eq_zero_of_forall_eq (fun _ _ _ _ _ _ => Subsingleton.elim _ _) o x y 0).symm)
    h1 h2
  have hF : IsStabilisedOrientation K ⟨ε, hε⟩ h o o' := ⟨fun _ => (e₀ g).1,
    fun x _ => Subsingleton.elim g.1 x ▸ (he₀ g _).2 rfl,
    hasProductSigns_of_carriesOrientation (carriesOrientation_of_dim_eq hd hd₁ o o' _ _
      (isNearlySymmetricPathFor_complexStructure _) (isNearlySymmetricPathFor_complexStructure _)
      ComplexStructurePath.isAlmostComplexPath_smul_I _) hd⟩
  exact ⟨σ.trans c, .stabilisation K hs hgen ε J' hstr hlong σ.toLinearMap
    ⟨hstr.1, hε, h, hp, hF, hσ⟩ c.toLinearMap hc _ rfl⟩

end FurtherProofs.ContactClass

end

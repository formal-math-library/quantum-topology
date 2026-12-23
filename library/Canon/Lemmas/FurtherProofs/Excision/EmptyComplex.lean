/-
Excisions whose complex has no generators.
-/
import Canon.Lemmas.FurtherProofs.Excision.FramedPoints
import Canon.Lemmas.FurtherProofs.Excision.IrreducibleRegion
import Canon.Lemmas.FurtherProofs.Excision.OrbitClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Irreducible
import Canon.Lemmas.FurtherProofs.Orbifold.Components.OfficialTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ExistsDivision
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsRegular

/-!
# Excisions without generators

The complex of twisted singular instanton homology may have no generators.  Then there are no
critical connections over some component.  The perturbations over the other components may be
changed such that the data are regular over each component.

## Main result

* `FarTopology.Excision.TwistedFloerData.exists_division_of_isEmpty`
-/

open scoped Manifold Quaternion
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.TwistedFloerData

variable {X X' : TwistedLink} {E : TorusExcision X X'} [Nonempty X.Y]
  {a : TwistedFloerData X (dualClasses E.tori)} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas univ X.curve} {S : SliceTerm (a.bundleSlice hA c).quaternions}

/-- Data without generators have no critical connections. -/
private theorem not_isCritical [IsEmpty a.OrientedPoint] (hS : IsTerm S)
    (B : (a.bundleSlice hA c).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ¬ S.IsCritical B := by
  intro hB
  obtain ⟨b, hb⟩ := SlowOperators.exists_isFraming (𝒮 := BifoldSlice.slowOperators a.field hS)
    (A := ⟨B, hB⟩)
  exact IsEmpty.false (⟨ofCritical (a := a.webData) hS ⟨B, hB⟩, b,
    BifoldSlice.endOperator_ofForm a.field hS hB.1 ▸ hb⟩ : a.OrientedPoint)

/-- **Data without generators**: there are none over some component, for a perturbation which is
regular over each component. -/
theorem exists_division_of_isEmpty (hE : E.IsNonIntegralAway)
    (a : TwistedFloerData X (dualClasses E.tori)) [IsEmpty a.OrientedPoint]
    (hA : ∀ i, Convex ℝ (a.atlas.domain i)) (c : MarkedConnection a.atlas univ X.curve) :
    ∃ (S : SliceTerm (a.bundleSlice hA c).quaternions)
      (D : BifoldSlice.Division a.field S (E.toriᶜ : Set X.Y)
        (ConnectedComponents (a.bundleSlice hA c).Slice)), IsEmpty (∀ i, (D.symmetry i).Orbit) := by
  let N := a.bundleSlice hA c
  obtain ⟨S₀, ⟨hS₀, -⟩, hS⟩ := exists_isSmoothTerm N.metric N.isOriented N.convex_domain
    a.perturbation c.spin N.isConnection
  let N₀ : SliceDatum (𝓡 3) := N.datum S₀
  have hl : N₀.term.IsLocal := hS.isLocal
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ B, ¬ (N₀.component k₀).term.IsCritical B := by
    by_contra! h
    choose B hB using h
    exact not_isCritical hS _ ((SliceDatum.isCritical_iff_component hl).2 fun k => by
      rw [SliceDatum.glue_comp_inclusion]
      exact hB k)
  have h0 : IsEmpty (N₀.component k₀).CriticalClass := ⟨fun x => hk₀ _ x.out.2⟩
  let _ := borel X.Y
  have : BorelSpace X.Y := ⟨rfl⟩
  obtain ⟨Ω, hΩ, hd, hc, hΩ0, hirr⟩ := TorusExcision.exists_irreducible_part hE a.bifold hA a.metric
  -- the perturbation is changed over the other components
  have key (k : ConnectedComponents N₀.Slice) : ∃ T : SliceTerm (N₀.component k).bundle,
      let N' : SliceDatum (𝓡 3) := { N₀.component k with term := T }
      (T.IsSmoothTerm ∧ T.IsRegular ∧
        (∀ x, N'.perturbation.problem.IsRegularTo {z | z.2 ∈ N'.cylinder.withLimits x} 2) ∧
        N'.IsSymmetryGroup (N'.bundle.innerOver {y | N₀.inclusion k y ∈ E.toriᶜ})) ∧
      (k = k₀ → ∀ B, ¬ T.IsCritical B) := by
    rcases eq_or_ne k k₀ with rfl | hk
    · exact ⟨(N₀.component k).term, ⟨SliceDatum.isSmoothTerm_component hS₀ k,
        fun B hB => absurd hB (hk₀ B), fun x => (h0.false (x (.inl 0))).elim,
          (IsTerm.isSymmetryGroup hS).component hl fun h => h0.elim h.some⟩, fun _ => hk₀⟩
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
      have h := N₀.isClopenPart_component x
      have h1 : Ω ∩ connectedComponent x ⊆ range (N₀.inclusion x) := fun y hy =>
        ⟨⟨y, ConnectedComponents.coe_eq_coe'.2 hy.2⟩, rfl⟩
      have h2 : N₀.inclusion x ⁻¹' (Ω ∩ connectedComponent x) = N₀.inclusion x ⁻¹' Ω :=
        Set.ext fun y => and_iff_left (ConnectedComponents.coe_eq_coe'.1 y.2)
      obtain ⟨T, hT⟩ := (N₀.component x).exists_isSymmetryGroup
        ((N₀.component x).frame.isSlight_compl_regular (by simp))
        (h2 ▸ hΩ.preimage h.isOpenEmbedding.continuous)
        ((hc x).preimage_of_isOpenMap h.injective h.isOpenEmbedding.isOpenMap h1)
        ((hΩ0 x).preimage' h1) (O := {y | N₀.inclusion x y ∈ E.toriᶜ})
        (fun y hy hy' => hd.le_bot ⟨hy.1, .inr hy'⟩)
        fun b hb => h2 ▸ SliceDatum.isIrreducibleOver_component (N := N₀) (hirr c) x hb
      exact ⟨T, hT, fun h => absurd h hk⟩
  choose T hT hT₀ using key
  obtain ⟨S, h⟩ := N₀.exists_areLocalParts T
  obtain ⟨D⟩ := BifoldSlice.exists_division (N := N) a.field (O := (E.toriᶜ : Set X.Y))
    (isSlight_compl_regular a.atlas) h (fun k => (hT k).1) (fun k => (hT k).2.1)
      (fun k => (hT k).2.2.1) fun k => (hT k).2.2.2
  refine ⟨S, D, ⟨fun o => ?_⟩⟩
  choose x hx using fun i => (o i).exists_rep
  choose B hB using fun i => (x i).exists_rep
  obtain ⟨A, -⟩ := D.hasParts.toAreLocalParts.exists_restrict_eq B
  exact hT₀ k₀ rfl _ (h.restrict k₀ A).2

end FarTopology.Excision.TwistedFloerData

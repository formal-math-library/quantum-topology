/-
Admissible coloured triples of the proofs are the official admissible triples.
-/
import Canon.Bridge.Proofs.CGP.State.ValueCompatible
import Canon.Bridge.Proofs.Export.CGP.TripleValue
import Canon.Lemmas.Links2.Proofs.CGP.TripleReading

/-!
# Admissible triples

Let a coloured triple of the proofs read an official triple of the same manifold, in the sense of
`CGP.IsTripleReading`, for `r ≥ 2`. Then one is admissible exactly when the other is. The manifold
need not be connected: both notions ask, on every connected component, for a strand with a
projective colour or a closed curve on which the class is not integral.

## Main results

* `Published2.Links.ColouredTriple.isCompatible_iff`
* `Published2.Links.ColouredTriple.isAdmissible_iff`
-/

open CategoryTheory Set AlgebraicTopology QuantumGroup UnrolledSl2 CGP
open scoped Manifold ContDiff

namespace Published2.Links.ColouredTriple

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {Y : Canon.ColouredTriple r}
  {T : RibbonGraphB.InManifold (WeightModuleB r)
    (Manifold.Orientation.ofOther Y.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- Compatibility agrees. -/
theorem isCompatible_iff (hY : IsTripleReading Y T w) : Y.IsCompatible ↔ IsCompatible r T w :=
  ⟨hY.isCompatible_of, hY.isCompatible⟩

/-- A strand of a reading passes, at each of its parameters, through a point of a ribbon of the same
colour. -/
theorem exists_mem_strands (hY : IsTripleReading Y T w) (e : Y.graph.Strand) {t : ℝ}
    (ht : t ∈ Y.graph.domain e) :
    ∃ z ∈ T.strands, z.1 = Y.graph.curve e t ∧
      Bridge.toOtherObj z.2.2.2 = Y.graph.strandColour e := by
  obtain ⟨P, R, rfl, hc, -⟩ := hY
  obtain ⟨e', ρ, -, -, hmaps, hcol, hcurve⟩ := hc.exists_strand e
  have hp := R.isParam_embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty (hmaps ht)
  have hx := hcurve t ht
  rw [id, R.curve_embedded] at hx
  rw [R.strandColour_embedded] at hcol
  set k := R.strandRibbon (weightLabelling P.diagram.colouring) P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty e'
  obtain ⟨s, hs, hsf⟩ := P.diagram.exists_param hp
  have hstr := hsf (P.diagram.strand k) fun hr => (P.diagram.annular_periodic k hr).1
  refine ⟨_, ⟨(P.diagram.strand k s, P.diagram.dirVel k s, P.diagram.framing k s,
    P.diagram.colouring.ribbon k), ⟨k, s, hs, 1, one_pos, 1, one_pos, 0, by
      simp [RibbonGraphB.Diagram.dirVel]⟩, rfl⟩, ?_, hcol⟩
  exact (congrArg P.chart hstr).trans hx.symm

/-- Every point of a ribbon lies on a strand of the same colour of the reading. -/
theorem exists_strand (hY : IsTripleReading Y T w)
    {z : Σ x : Y.manifold.carrier,
      TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × WeightModuleB r} (hz : z ∈ T.strands) :
    ∃ e, ∃ t ∈ Y.graph.domain e, Y.graph.curve e t = z.1 ∧
      Y.graph.strandColour e = Bridge.toOtherObj z.2.2.2 := by
  obtain ⟨P, R, rfl, hc, -⟩ := hY
  obtain ⟨_, ⟨k, s, hs, a, -, b, -, c, rfl⟩, rfl⟩ := hz
  obtain ⟨e', t, ht, rfl, hts⟩ := R.exists_strand_embedded (weightLabelling P.diagram.colouring)
    P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty k hs
  obtain ⟨e, ρ, -, -, hmaps, hcol, hcurve⟩ :=
    (Canon.EmbeddedRibbonGraph.IsCarriedBy.symm
      (φ := Diffeomorph.refl (𝓡 3) Y.manifold.carrier ∞) hc).exists_strand e'
  refine ⟨e, ρ t, hmaps ht, (hcurve t ht).symm.trans ?_, hcol.trans ?_⟩
  · show (R.embedded _ _ _ _).1.curve e' t = _
    rw [R.curve_embedded, hts]
  · rw [R.strandColour_embedded]
    rfl

/-- **Admissibility agrees.** For `r ≥ 2`, a coloured triple of the proofs which reads an official
triple is admissible exactly when the official triple is. -/
theorem isAdmissible_iff (hY : IsTripleReading Y T w) : Y.IsAdmissible ↔ IsAdmissible r T w := by
  have himg := hY.image_eq
  obtain ⟨-, -, -, -, hω⟩ := id hY
  refine and_congr (isCompatible_iff hY) (forall_congr' fun x => ?_)
  rw [or_comm]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨γ, hγx, hγ⟩
    let γ' : C(Circle, ↥(T.support)ᶜ) := ⟨fun z => ⟨γ z, fun h => (γ z).2 (himg.superset h)⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    exact ⟨γ' 1, FundamentalGroup.circleLoop γ', hγx, fun n hn =>
      hγ n ((hω γ γ' fun _ => rfl).trans hn)⟩
  · rintro ⟨y, γ, hyx, hγ⟩
    obtain ⟨γ', hγ'⟩ := FundamentalGroup.exists_circleMap γ
    obtain rfl : γ' 1 = y := by simpa using hγ' 0
    rw [show γ = FundamentalGroup.circleLoop γ' from Path.ext (funext fun t => (hγ' t).symm)] at hγ
    let δ : C(Circle, ↥Y.graph.imageᶜ) := ⟨fun z => ⟨γ' z, fun h => (γ' z).2 (himg.subset h)⟩,
      (continuous_subtype_val.comp γ'.continuous).subtype_mk _⟩
    exact ⟨δ, hyx, fun n hn => hγ n ((hω δ γ' fun _ => rfl).symm.trans hn)⟩
  · rintro ⟨e, he, hex⟩
    obtain ⟨z, hz, hzx, hcol⟩ := exists_mem_strands hY e (t := 0) (by
      rcases e with i | i <;> simp [Canon.EmbeddedRibbonGraph.domain])
    exact ⟨z, hz, hzx ▸ hex, (Bridge.projective_toOtherObj_iff _).1 (hcol ▸ he)⟩
  · rintro ⟨z, hz, hzx, hp⟩
    obtain ⟨e, t, ht, htz, hcol⟩ := exists_strand hY hz
    refine ⟨e, hcol ▸ (Bridge.projective_toOtherObj_iff _).2 hp, ?_⟩
    have hpre : IsPreconnected (Y.graph.curve e '' Y.graph.domain e) := by
      refine IsPreconnected.image ?_ _ ?_
      · rcases e with i | i
        · exact isPreconnected_univ
        · exact isPreconnected_Icc
      · exact fun u hu => (Y.graph.mdifferentiableWithinAt_curve e hu).continuousWithinAt
    have h0 : (0 : ℝ) ∈ Y.graph.domain e := by
      rcases e with i | i <;> simp [Canon.EmbeddedRibbonGraph.domain]
    rw [connectedComponent_eq hzx]
    exact hpre.subset_connectedComponent ⟨t, ht, htz⟩ ⟨0, h0, rfl⟩

end Published2.Links.ColouredTriple

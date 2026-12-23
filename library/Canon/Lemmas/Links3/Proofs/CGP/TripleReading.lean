/-
Every coloured triple reads a ribbon graph with a class.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.ClassOfValues
import Canon.Bridge.Proofs.CGP.State.ValueCompatible
import Canon.Bridge.Proofs.CGP.State.ValueModification.Insert
import Canon.CGP.AdmissibleTriple
import Canon.Lemmas.RibbonGraph.VoidComplement

/-!
# Coloured triples and ribbon graphs with a class

A coloured triple of the proofs consists of a closed oriented 3-manifold, a coloured ribbon graph
given by its cores and a homomorphism on the first homology of the complement.  It reads a ribbon
graph of the same manifold, in the official sense, with a class of the first cohomology of the
complement (`CGP.IsTripleReading`).  Every coloured triple reads such a graph, and it is
compatible, or admissible, exactly when the graph with the class is.

## Main results

* `Published3.Links.exists_isTripleReading`
* `Published3.Links.isCompatible_iff_of_isTripleReading`
* `Published3.Links.hasProjectiveEdge_iff_of_isTripleReading`
* `Published3.Links.isAdmissible_iff_of_isTripleReading`
-/

open CategoryTheory MonoidalCategory Set Function AlgebraicTopology QuantumGroup UnrolledSl2
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (exists_isUprightIn exists_isPictureOf)
open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph)

noncomputable section

namespace Published3.Links

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- **Every coloured triple reads a ribbon graph with a class.** -/
theorem exists_isTripleReading (X : Canon.ColouredTriple r) [Nonempty X.manifold.carrier] :
    ∃ (T : RibbonGraphB.InManifold (WeightModuleB r)
        (Manifold.Orientation.ofOther X.manifold.orientation))
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      CGP.IsTripleReading X T w := by
  obtain ⟨f, g, h₁, h₂, h₃, h₄⟩ := Canon.exists_inverse_mapColours
    (f := (CGP.Bridge.toOtherModule r).obj) (g := (CGP.Bridge.transfer r).translateCoupon)
    (CGP.Bridge.moduleEquiv r).bijective fun s t =>
      ⟨(CGP.Bridge.transfer r).translateCoupon_injective,
        (CGP.Bridge.transfer r).translateCoupon_surjective⟩
  let S : ClosedEmbeddedRibbonGraph (WeightModuleB r) (CouponColour (WeightModuleB r)) (𝓡 3)
      X.manifold.carrier := Canon.ClosedEmbeddedRibbonGraph.substitute f g ⟨X.graph, X.isClosed⟩
  have hS : EmbeddedRibbonGraph.IsCarriedBy id X.graph
      (S.substitute (CGP.Bridge.toOtherModule r).obj
        (CGP.Bridge.transfer r).translateCoupon).1 := by
    refine EmbeddedRibbonGraph.isCarriedBy_id_of_strandsAlong_eq ?_ ?_
    · rw [CGP.ModelBox.strandsAlong_substitute, CGP.ModelBox.strandsAlong_substitute, image_image]
      refine Eq.symm ((image_congr (g := id) ?_).trans (image_id _))
      exact fun q _ => Prod.ext (h₂ q.1) rfl
    · rw [CGP.ModelBox.couponsAlong_substitute, CGP.ModelBox.couponsAlong_substitute, image_image]
      refine Eq.symm ((image_congr (g := id) ?_).trans (image_id _))
      exact fun q _ => Prod.ext (h₃ q.1) rfl
  obtain ⟨χ, hχ⟩ := exists_isUprightIn (Manifold.Orientation.ofOther X.manifold.orientation) S
  obtain ⟨T, hT⟩ := exists_isPictureOf hχ
  obtain ⟨hi, P, R, hP, hc⟩ := CGP.exists_drawing_of_isPictureOf hS hT
  let j : C(↥(T.support)ᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun p => ⟨p, fun hp => p.2 (hi.subset hp)⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨w, hw⟩ := singularCohomologyB.exists_evalLoop_eq_hom
    (X.omega.comp (Canon.singularHomologyMap 1 j))
  refine ⟨T, w, P, R, hP, hc, fun γ γ' h => ?_⟩
  rw [hw γ', AddMonoidHom.comp_apply, Canon.singularHomologyMap_loopHomologyClass]
  exact congrArg _ (congrArg _ (ContinuousMap.ext fun z => Subtype.ext (h z).symm))

variable {X : Canon.ColouredTriple r}
  {T : RibbonGraphB.InManifold (WeightModuleB r)
    (Manifold.Orientation.ofOther X.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- A coloured triple is compatible exactly when the ribbon graph with a class that it reads is. -/
theorem isCompatible_iff_of_isTripleReading (hX : CGP.IsTripleReading X T w) :
    X.IsCompatible ↔ CGP.IsCompatible r T w :=
  ⟨hX.isCompatible_of, hX.isCompatible⟩

/-- Every point of a strand of a coloured triple is a point of the ribbon graph that it reads, of
the same colour. -/
theorem exists_mem_strands_of_isTripleReading (hX : CGP.IsTripleReading X T w)
    (e : X.graph.Strand) {t : ℝ} (ht : t ∈ X.graph.domain e) :
    ∃ z ∈ T.strands, z.1 = X.graph.curve e t ∧
      CGP.Bridge.toOtherObj z.2.2.2 = X.graph.strandColour e := by
  obtain ⟨P, R, rfl, hc, -⟩ := hX
  obtain ⟨e', h, -, -, hh, hcol, hcur⟩ := hc.exists_strand e
  set ρ := R.strandRibbon (CGP.weightLabelling P.diagram.colouring) P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty e'
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (0 : ℝ) 1, P.chart (P.diagram.strand ρ s) =
      X.graph.curve e t := by
    have hcur := hcur t ht
    rw [id, R.curve_embedded] at hcur
    rcases R.isParam_embedded _ _ _ _ (hh ht) with ha | hs
    · exact ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
        rw [P.diagram.strand_fract ha, hcur]⟩
    · exact ⟨_, hs, hcur.symm⟩
  refine ⟨_, P.mem_strands_graph_iff.2 ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hst, ?_⟩
  rw [← hcol, R.strandColour_embedded]
  rfl

/-- Every point of the ribbon graph is a point of a strand of the coloured triple, of the same
colour. -/
theorem exists_strand_of_isTripleReading (hX : CGP.IsTripleReading X T w)
    {z : Σ x : X.manifold.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × WeightModuleB r}
    (hz : z ∈ T.strands) :
    ∃ (e : X.graph.Strand) (t : ℝ), t ∈ X.graph.domain e ∧ z.1 = X.graph.curve e t ∧
      CGP.Bridge.toOtherObj z.2.2.2 = X.graph.strandColour e := by
  obtain ⟨P, R, rfl, hc, -⟩ := hX
  obtain ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ := P.mem_strands_graph_iff.1 hz
  obtain ⟨e', t, ht, rfl, rfl⟩ := R.exists_strand_embedded
    (CGP.weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty ρ hs
  obtain ⟨e, h, -, -, hh, hcol, hcur⟩ := (EmbeddedRibbonGraph.IsCarriedBy.symm
    (φ := Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) hc).exists_strand e'
  refine ⟨e, h t, hh ht, ?_, ?_⟩
  · rw [← hcur t ht, R.curve_embedded]
    rfl
  · rw [hcol, R.strandColour_embedded]
    rfl

/-- A coloured triple has a projective strand exactly when the ribbon graph that it reads has a
point of projective colour. -/
theorem hasProjectiveEdge_iff_of_isTripleReading (hX : CGP.IsTripleReading X T w) :
    X.HasProjectiveEdge ↔ ∃ z ∈ T.strands, Projective z.2.2.2 := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨z, hz, -, hcol⟩ := exists_mem_strands_of_isTripleReading hX e (t := 0)
      (by rcases e with e | e; exacts [mem_univ _, left_mem_Icc.2 zero_le_one])
    exact ⟨z, hz, (CGP.Bridge.projective_toOtherObj_iff _).1 (hcol ▸ he)⟩
  · rintro ⟨z, hz, hp⟩
    obtain ⟨e, t, -, -, hcol⟩ := exists_strand_of_isTripleReading hX hz
    exact ⟨e, hcol ▸ (CGP.Bridge.projective_toOtherObj_iff _).2 hp⟩

/-- **A coloured triple is admissible exactly when the ribbon graph with a class that it reads
is.** -/
theorem isAdmissible_iff_of_isTripleReading (hX : CGP.IsTripleReading X T w) :
    X.IsAdmissible ↔ CGP.IsAdmissible r T w := by
  have hω := hX.choose_spec.choose_spec.2.2
  have hi : X.graph.image = T.support := hX.image_eq
  refine and_congr (isCompatible_iff_of_isTripleReading hX) (forall_congr' fun x => ?_)
  rw [or_comm]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, hne⟩
    let γ' : C(Circle, ↥(T.support)ᶜ) :=
      ⟨fun z => ⟨γ z, fun h => (γ z).2 (hi.superset h)⟩,
        (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    exact ⟨_, FundamentalGroup.circleLoop γ', hγ, fun n hn =>
      hne n ((hω γ γ' fun _ => rfl).trans hn)⟩
  · rintro ⟨y, p, hy, hne⟩
    let γ : C(Circle, ↥X.graph.imageᶜ) :=
      ⟨fun z => ⟨p.circleCurve z, fun h => (p.circleCurve z).2 (hi.subset h)⟩,
        (continuous_subtype_val.comp p.circleCurve.continuous).subtype_mk _⟩
    refine ⟨γ, ?_, fun n hn =>
      hne n (Eq.trans ?_ ((hω γ p.circleCurve fun _ => rfl).symm.trans hn))⟩
    · have h := p.circleCurve_exp 0
      rw [Set.Icc.coe_zero, mul_zero, Circle.exp_zero, p.source] at h
      exact (congrArg Subtype.val h).symm ▸ hy
    · refine singularCohomologyB.evalLoop_congr _ _ (fun s => ?_) w
      exact (p.circleCurve_exp s).symm
  · rintro ⟨e, hp, he⟩
    obtain ⟨z, hz, hze, hcol⟩ := exists_mem_strands_of_isTripleReading hX e (t := 0)
      (by rcases e with e | e; exacts [mem_univ _, left_mem_Icc.2 zero_le_one])
    exact ⟨z, hz, hze ▸ he, (CGP.Bridge.projective_toOtherObj_iff _).1 (hcol ▸ hp)⟩
  · rintro ⟨z, hz, hx, hp⟩
    obtain ⟨e, t, ht, hze, hcol⟩ := exists_strand_of_isTripleReading hX hz
    refine ⟨e, hcol ▸ (CGP.Bridge.projective_toOtherObj_iff _).2 hp, ?_⟩
    have hpre : _root_.IsPreconnected (X.graph.domain e) := by
      rcases e with e | e; exacts [isPreconnected_univ, isPreconnected_Icc]
    have h0 : (0 : ℝ) ∈ X.graph.domain e := by
      rcases e with e | e; exacts [mem_univ _, left_mem_Icc.2 zero_le_one]
    have hsub := (hpre.image _ (RibbonSkein.OtherBridge.contMDiffOn_curve
      (T := ⟨X.graph, X.isClosed⟩) e).continuousOn).subset_connectedComponent
        (mem_image_of_mem _ ht)
    rw [← hze, ← connectedComponent_eq hx] at hsub
    exact hsub (mem_image_of_mem _ h0)

end Published3.Links

end

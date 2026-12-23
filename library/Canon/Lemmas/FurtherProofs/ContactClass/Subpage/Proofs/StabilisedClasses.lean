/-
The classes on the middles of a page are matched by the map of a stabilisation.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.AppendedMiddles
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.CarriedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.MatchedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.StripClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationInverse

/-!
# Stabilisations match the classes on the middles

The map of a stabilisation with a long neck appends the crossing of the new circles and then counts
strips.  The first matches the generators through the middles of the strips of a page, and the
second keeps them.  In the hat flavour there are finitely many chains on them, so the classes on the
middles are matched.

## Main results

* `FurtherProofs.ContactClass.exists_matchesMiddles_stabilisation`: the isomorphism of the edge.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X Flavour.hat s}
  {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {J' : n'.diagram.StructurePath} {κ : Type*}
  {Q : Set X.carrier} {G : κ → ℂ → X.carrier}

/-- **Stabilisations match the classes on the middles** of the strips of a page. -/
theorem exists_matchesMiddles_stabilisation (hlong : IsLongNeck K ε s J') {T : ℝ}
    {L : StripFamily 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) n'.diagram.SymProduct}
    (hL : IsStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) n'.diagram.marked
      n'.diagram.nearDiagonal n'.diagram.metric univ J' n'.path T L)
    (hreg : IsRegularStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) L)
    (hQ : HasPage n.diagram Q G) (hQ' : HasPage n'.diagram Q G) :
    ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsStabilisationEdgeMap n n' K ε J' m.toLinearMap ∧ MatchesMiddles G n n' m := by
  obtain ⟨σ, hσ', hσb, -⟩ := existsUnique_isStabilisationMap_of_isLongNeck n hlong
  obtain ⟨hg, hε, h, hp, hσ⟩ := id hσ'
  obtain ⟨c, hc, hcb⟩ := exists_bijective_continuationChainMap (f := Flavour.hat) hlong hL hreg
  have hd : 0 < n'.diagram.genus + 1 - 1 := by omega
  have hcbij := FloerTheory.InducesOnHomology.bijective_of_bijective hc hcb
  refine ⟨LinearEquiv.ofBijective (c ∘ₗ σ) (hcbij.comp hσb), ⟨σ, c, hσ', ⟨T, L, hL, hreg, hc⟩, rfl⟩,
    fun a => ?_⟩
  -- the crossing is appended
  obtain ⟨e₀, he₀⟩ := FloerTheory.NaturalityStabilisation.exists_generatorEquiv hp
  let e : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s := e₀.subtypeEquiv fun x =>
    CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s ((he₀ x _).2 rfl)
  have he : levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
      (y : n'.diagram.spinGenerators s) => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1)
        Flavour.hat.levels = Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id) :=
    levelMap_pointCoefficient_equiv e (fun x y => (he₀ x.1 y.1).trans
      ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩) _
  have hei : Injective (Prod.map e id : n.diagram.spinGenerators s × Flavour.hat.levels → _) :=
    e.injective.prodMap injective_id
  have hmid : ∀ x : n.diagram.spinGenerators s,
      x.1 ∈ middles n.diagram G ↔ (e x).1 ∈ middles n'.diagram G := fun x =>
    hQ.mem_middles_iff_of_appendsCrossing hp ((he₀ x.1 _).2 rfl)
  have hbij : Bijective (levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
      (y : n'.diagram.spinGenerators s) => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1)
        Flavour.hat.levels) := by
    rw [he]
    convert (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2)
      (e.prodCongr (Equiv.refl Flavour.hat.levels))).bijective using 1
    funext v
    simp [Finsupp.equivMapDomain_eq_mapDomain]
  set T' : Set (n'.diagram.spinGenerators s) := {y | y.1 ∈ middles n'.diagram G}
  -- strips are counted
  have hL0 : ∀ i ∈ Flavour.hat.levels, i = 0 := fun i hi => hi
  have hcT : ∀ v : n'.diagram.spinGenerators s × Flavour.hat.levels →₀ ZMod 2,
      (∀ p ∈ v.support, p.1 ∈ T') →
      ∀ p ∈ (continuationChainMap n'.diagram Flavour.hat s L v).support, p.1 ∈ T' := fun v hv => by
    rw [continuationChainMap_eq_levelMap]
    refine mem_of_mem_support_levelMap (fun x hx y hy i hi j hj => ?_) hv
    by_contra hne
    rw [hL0 i hi, hL0 j hj, sub_zero] at hne
    exact hy (hQ'.mem_middles_of_continuationCount hd hL hne hx)
  have : Finite n'.diagram.Generator := (AnalyticBridge.pointed n'.diagram hd).finite_generator
  have : Finite Flavour.hat.levels := Set.Finite.subset (finite_singleton (0 : ℤ)) hL0
  refine (isClassOn_iff (T := {y | y.1 ∈ middles n.diagram G}) (T' := T') hσ hbij (fun v hv => ?_)
    (fun w hw => ?_) a).trans (isClassOn_iff (T := T') (T' := T') hc hcb hcT
      (fun w hw => exists_eq_of_injective hcb.1 hcT hw) (σ a))
  · refine mem_of_mem_support_levelMap (fun x hx y hy i _ j _ => ?_) hv
    exact if_neg fun hxy => hy ((hQ.mem_middles_iff_of_appendsCrossing hp hxy.2).1 hx)
  · obtain ⟨v, rfl⟩ := hbij.2 w
    refine ⟨v, fun p hp => (hmid p.1).2 (hw (Prod.map e id p) ?_), rfl⟩
    rw [he, Finsupp.mem_support_iff, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply hei]
    exact Finsupp.mem_support_iff.1 hp

end FurtherProofs.ContactClass

end

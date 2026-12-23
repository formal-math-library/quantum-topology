/-
Vertices over one side are related by the moves on their surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.OneSurface.Proofs.VertexSystems
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.OtherSide
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.StrongVertex

/-!
# Vertices over one side

Two vertices of positive genus with one lower handlebody have one Heegaard surface.  Their lower
systems bound in the one handlebody and their upper systems in the other one, so they are
equivalent, and a relation along the moves on the surface holds for the vertices.

## Main results

* `FurtherProofs.FloerNaturality.systemsJoined_of_boundsIn`: systems that bound on one side.
* `FurtherProofs.FloerNaturality.IsSurfaceRelation.of_hasCirclesIn`: the relation.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.MOV HeegaardFloer.CurveFamily
open FurtherTheory.FloerNaturality.OneSurface
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {A : Stage X.toClosed}

/-- Joined systems are equivalent. -/
theorem areEquivalent_of_systemsJoined {n : ℕ} {a b : Fin n → Circle → A.diagram.Surface}
    (h : SystemsJoined (range A.diagram.w) a b) : A.AreEquivalent a b := by
  induction h with
  | refl => exact .refl a
  | @tail b c _ hs ih =>
    refine ih.trans ?_
    obtain ⟨hb, hc, h | h⟩ := hs
    · exact .of_isotopy subset_rfl h
    · intro m
      rw [Stage.range_w_eq m] at h hb hc
      exact ⟨.single (.inr ⟨_, h, hc.isSmoothCircleIsotopy rfl⟩),
        .single (.inr ⟨_, isSmoothHandleslide_symm h, hb.isSmoothCircleIsotopy rfl⟩)⟩

/-- **Systems that bound on one side are joined.** -/
theorem systemsJoined_of_boundsIn (hside : MOV.IsSide A.side)
    {a b : Fin A.diagram.d → Circle → A.diagram.Surface} (ha : IsSystem (range A.diagram.w) a)
    (hb : IsSystem (range A.diagram.w) b)
    (h : A.BoundsIn (closure A.side) a ∧ A.BoundsIn (closure A.side) b ∨
      A.BoundsIn A.sideᶜ a ∧ A.BoundsIn A.sideᶜ b) : SystemsJoined (range A.diagram.w) a b := by
  have hS : Surface.IsOfType A.diagram.Surface A.diagram.d 0 0 := by
    have h := A.diagram.isOfType
    have e := A.d_eq_genus_add_one_sub_one
    rwa [show A.diagram.genus = A.diagram.d by omega] at h
  have hdisc : ∀ {T : Set X.carrier} {c : Fin A.diagram.d → Circle → A.diagram.Surface},
      IsSystem (range A.diagram.w) c → A.BoundsIn T c → ∀ i, BoundsDiscIn T (A.map ∘ c i) := by
    intro T c hc h i
    obtain ⟨F, hF, hFT, hFe⟩ := h i (A.map ∘ c i)
      (A.placed.isEmbedding.comp (hc.isSmoothEmbedding i).isEmbedding) (range_comp _ _)
    exact ⟨⟨F, hF⟩, range_subset_iff.2 hFT, hFe⟩
  have hw := Stage.range_w_eq (A := A) (Fin.cast A.k_eq_one.symm 0)
  have ha' := hw ▸ ha
  have hb' := hw ▸ hb
  have := A.diagram.isOfType.compactSpace
  have := A.diagram.isOfType.connectedSpace
  have := SmoothEmbedding.isManifold_real A.diagram.Surface
  rw [hw]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact systemsJoined_of_boundsDiscIn hside hS A.placed.contMDiff A.placed.isEmbedding.injective
      A.placed.injective_mfderiv A.placed.range_eq ha' hb' (hdisc ha h) (hdisc hb h')
  · obtain ⟨hrev, hcl, hfr⟩ := hside.reverse
    exact systemsJoined_of_boundsDiscIn (M := X.toClosed.reverse) hrev hS A.placed.contMDiff
      A.placed.isEmbedding.injective A.placed.injective_mfderiv (A.placed.range_eq.trans hfr.symm)
      ha' hb' (hcl.symm ▸ hdisc ha h) (hcl.symm ▸ hdisc hb h')

/-- **Systems that bound on one side are equivalent.** -/
theorem areEquivalent_of_boundsIn (hside : MOV.IsSide A.side)
    {a b : Fin A.diagram.d → Circle → A.diagram.Surface} (ha : IsSystem (range A.diagram.w) a)
    (hb : IsSystem (range A.diagram.w) b)
    (h : A.BoundsIn (closure A.side) a ∧ A.BoundsIn (closure A.side) b ∨
      A.BoundsIn A.sideᶜ a ∧ A.BoundsIn A.sideᶜ b) : A.AreEquivalent a b :=
  areEquivalent_of_systemsJoined (systemsJoined_of_boundsIn hside ha hb h)

/-- The lower handlebody determines the upper one. -/
theorem upperBody_eq_of_lowerBody_eq {D D' : AnalyticDiagram X.orientation}
    (h : D.lowerBody = D'.lowerBody) : D.upperBody = D'.upperBody := by
  rw [← compl_inj_iff, ← interior_fst_eq D.isDiagram.complexStructure.isHeegaardSplitting, h,
    interior_fst_eq D'.isDiagram.complexStructure.isHeegaardSplitting]

/-- The lower handlebody determines the genus. -/
theorem genus_eq_of_lowerBody_eq {D D' : AnalyticDiagram X.orientation}
    (h : D.lowerBody = D'.lowerBody) : D.genus = D'.genus := by
  have e := D.isDiagram.complexStructure.isHeegaardSplitting.isOfType_inter
  rw [h, upperBody_eq_of_lowerBody_eq h] at e
  exact e.genus_unique D'.isDiagram.complexStructure.isHeegaardSplitting.isOfType_inter

/-- **The relation holds for all vertices of positive genus over one side** with circles in the
given classes, when systems in these classes can be wound round others and be moved into general
position. -/
theorem IsSurfaceRelation.of_hasCirclesIn {n n' : FloerVertex X f s} {H : Set X.carrier}
    {p q : Set (Set (Set X.carrier))} {R : FloerVertex X f s → FloerVertex X f s → Prop}
    (hR : IsSurfaceRelation H p q R)
    (hpq : ∀ A : Stage X.toClosed, IsSide A.side → closure A.side = H →
      A.map '' range A.diagram.w = {X.basepoint} →
      HasWoundSystems A f s p q ∧ HasWoundSystems A f s q p ∧ HasGeneralPosition A p q)
    (hg : 0 < n.diagram.genus) (hn : HasCirclesIn H p q n.diagram)
    (hn' : HasCirclesIn H p q n'.diagram) : R n n' := by
  have key : ∀ {n : FloerVertex X f s}, 0 < n.diagram.genus → HasCirclesIn H p q n.diagram →
      ∃ m : FloerVertex X f s, HasCirclesIn H p q m.diagram ∧ m.diagram.IsAdmissibleFor .minus s ∧
        R n m ∧ R m n := by
    rintro n hg hn
    obtain rfl := hn.lowerBody_eq
    have hover := n.isOver_stage hg
    obtain ⟨-, h2, h3⟩ := hpq (n.stage hg) hover.isSide hover.lowerBody_eq.symm
      (by rw [hover.basepoint_eq, n.inclusion_basepoint])
    exact hR.exists_stronglyAdmissible hg hn h2 h3
  obtain ⟨m, hm, hms, e, -⟩ := key hg hn
  obtain ⟨m', hm', hms', -, e'⟩ :=
    key (genus_eq_of_lowerBody_eq (hn.lowerBody_eq.trans hn'.lowerBody_eq.symm) ▸ hg) hn'
  refine hR.trans e (hR.trans ?_ e')
  have hmm := hm.lowerBody_eq.trans hm'.lowerBody_eq.symm
  have hgm : 0 < m.diagram.genus :=
    genus_eq_of_lowerBody_eq (hm.lowerBody_eq.trans hn.lowerBody_eq.symm) ▸ hg
  have hover := m.isOver_stage hgm
  have hside := hover.isSide
  have hw : (m.stage hgm).map '' range (m.stage hgm).diagram.w = {X.basepoint} := by
    rw [hover.basepoint_eq, m.inclusion_basepoint]
  have hup := (upperBody_eq_of_lowerBody_eq hmm).symm.trans hover.upperBody_eq
  obtain ⟨c, φ, hφ, g'⟩ := exists_isSystemPair (m.stage hgm) hw m'
    (genus_eq_of_lowerBody_eq hmm ▸ hgm) hup
  have g := (m.stage hgm).isSystemPair_self
  have o : g.stage.IsOver m.diagram := ⟨hover.1, hover.2, hover.3, hover.4, hover.5⟩
  have hr : ∀ u : Fin (m'.diagram.genus + 1 - 1) → Circle → m'.diagram.Surface,
      (range fun i => range (m'.diagram.inclusion ∘ u i)) =
        range fun i => range ((m.stage hgm).map ∘ φ ∘ u (Fin.cast c i)) := fun u => by
    simp only [← comp_assoc, hφ]
    exact ((finCongr c).surjective.range_comp fun i => range (m'.diagram.inclusion ∘ u i)).symm
  have o' : g'.stage.IsOver m'.diagram := ⟨hmm.symm.trans hover.lowerBody_eq, hup, hr _, hr _,
    hw.trans (congrArg _ m'.inclusion_basepoint.symm)⟩
  have hH : closure (m.stage hgm).side = H := hover.lowerBody_eq.symm.trans hm.lowerBody_eq
  obtain ⟨h1, h2, -⟩ := hpq _ hside hH hw
  have mem : ∀ {T T' : Set (Set X.carrier)} {r : Set (Set (Set X.carrier))}, T = T' → T ∈ r →
      T' ∈ r := fun h h' => h ▸ h'
  have i : IsStrongPair f s p q g := ⟨mem o.lower_eq hm.lower_mem, mem o.upper_eq hm.upper_mem,
    (o.isDiagramOverStage.isAdmissibleFor_iff hside).1 hms, o.stage_isAdmissibleFor hside⟩
  have i' : IsStrongPair f s p q g' :=
    ⟨mem o'.lower_eq hm'.lower_mem, mem o'.upper_eq hm'.upper_mem,
      (o'.isDiagramOverStage.isAdmissibleFor_iff hside).1 hms', o'.stage_isAdmissibleFor hside⟩
  subst hH
  exact (hR.of_equivalent h1 h2 hw i i'
    (areEquivalent_of_boundsIn hside g.lower g'.lower (.inl ⟨g.lower_bounds, g'.lower_bounds⟩))
    (areEquivalent_of_boundsIn hside g.upper g'.upper (.inr ⟨g.upper_bounds, g'.upper_bounds⟩))
    m m' o o').1

end FurtherProofs.FloerNaturality

end

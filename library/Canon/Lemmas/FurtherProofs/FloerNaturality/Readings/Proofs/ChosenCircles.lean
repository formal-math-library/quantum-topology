/-
One choice of circles on the surface of a diagram for all diagrams with the same embedded surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.PulledMulti
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ExistsReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.SideReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinVertices

/-!
# Chosen circles

The circles of the diagrams on one embedded surface are read on the surface of one of them.  The
families there are chosen by their images in the manifold, so that diagrams with the same circles
get the same families.  The families of a triangle step are in general position, and the new one is
related to the old one.

## Main definitions

* `FurtherProofs.FloerNaturality.familyOf`: a family of circles with given images.
* `FurtherProofs.FloerNaturality.lowerOf`, `FurtherProofs.FloerNaturality.upperOf`: the circles
  of a diagram.

## Main results

* `FurtherProofs.FloerNaturality.isPair_of`: they are the circles of a diagram.
* `FurtherProofs.FloerNaturality.areFamilies_third`: the families of a triangle step.
* `FurtherProofs.FloerNaturality.areEquivalentFamilies_of_inclusion`: related circles.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Circles carried back by a bijection. -/
theorem range_range_symm_comp {S S' ι ι' : Type*} (Φ : S ≃ S') {γ : ι → Circle → S}
    {δ : ι' → Circle → S'} (h : (range fun i => range (Φ ∘ γ i)) = range (range ∘ δ)) :
    range (range ∘ fun i => Φ.symm ∘ δ i) = range (range ∘ γ) := by
  refine Φ.injective.image_injective.image_injective ?_
  rw [← range_comp, ← range_comp]
  refine (congrArg range (funext fun i => ?_)).trans (h.symm.trans
    (congrArg range (funext fun i => range_comp Φ (γ i))))
  exact (range_comp Φ _).symm.trans (congrArg range (funext fun t => Φ.apply_symm_apply _))

section Families

variable {E : PointedDiagram} {N : ℕ} (M : MultiDiagram N)
  {Φ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface} {c : Fin N → CircleFamily E}

/-- **Families with the circles of a multi-diagram**, carried by a diffeomorphism, are in general
position. -/
theorem areFamilies_of_range_eq (hΦ : IsOrientationPreservingOn Φ univ)
    (hc : ∀ a, IsDiagramFamily E (c a))
    (h : ∀ a, (range fun i => range (Φ ∘ c a i)) = range (range ∘ M.curve a)) :
    AreFamilies E c := by
  have : CompactSpace E.Surface := E.isOfType.compactSpace
  let P := pulledMulti M Φ hΦ
  have hP : ∀ a, range (range ∘ P.curve a) = range (range ∘ c a) := fun a =>
    range_range_symm_comp Φ.toEquiv (h a)
  choose e he using fun a => IsConjugateDiagram.exists_equiv_of_range_eq (P.curve_disjoint a)
    (hc a).disjoint (fun _ => range_nonempty _) (fun _ => range_nonempty _) (hP a).symm
  have hcc : ∀ a b, a ≠ b → CurveFamily.Crosses (fun i => P.curve a (e a i)) (c b) :=
    fun a b hab i j s t hst => HS.transverse_of_range_eq (P.curve_isSmoothEmbedding a (e a i))
      (P.curve_isSmoothEmbedding b (e b j)) ((hc b).isSmoothEmbedding j) (he b j)
      (P.transverse a b hab (e a i) (e b j)) hst
  refine ⟨M.two_le, hc, fun a b hab i j s t hst => HS.transverse_of_range_eq
    ((hc a).isSmoothEmbedding i) (P.curve_isSmoothEmbedding b (e b j))
    ((hc b).isSmoothEmbedding j) (he b j) (Isotopy.crosses_swap (hcc b a hab.symm) i j) hst,
    fun i j l hij hjl hil => ?_⟩
  have hU : ∀ a, circleSet (c a) = circleSet (P.curve a) := fun a =>
    circleSet_eq_of_range_eq (hP a).symm
  rw [hU, hU, hU]
  exact circleSet_inter_eq_empty P hij hjl hil

end Families

variable {X : BasedThreeManifold} {B : AnalyticDiagram X.orientation}
  (hd : 0 < B.genus + 1 - 1)

/-- A family of circles on the surface of `B` with given images in the manifold. -/
def familyOf (A : Set (Set X.carrier)) : CircleFamily (AnalyticBridge.pointed B hd) :=
  have : Nonempty B.Surface := ⟨B.basepoint⟩
  Classical.epsilon fun c => IsDiagramFamily (AnalyticBridge.pointed B hd) c ∧
    (range fun i => range (B.inclusion ∘ c i)) = A

/-- The chosen family has the given images. -/
theorem familyOf_spec {A : Set (Set X.carrier)} {c : CircleFamily (AnalyticBridge.pointed B hd)}
    (hc : IsDiagramFamily (AnalyticBridge.pointed B hd) c)
    (h : (range fun i => range (B.inclusion ∘ c i)) = A) :
    IsDiagramFamily (AnalyticBridge.pointed B hd) (familyOf hd A) ∧
      (range fun i => range (B.inclusion ∘ familyOf hd A i)) = A :=
  Classical.epsilon_spec (p := fun c => IsDiagramFamily (AnalyticBridge.pointed B hd) c ∧
    (range fun i => range (B.inclusion ∘ c i)) = A) ⟨c, hc, h⟩

/-- The lower circles of a diagram, read on the surface of `B`. -/
abbrev lowerOf (D : AnalyticDiagram X.orientation) : CircleFamily (AnalyticBridge.pointed B hd) :=
  familyOf hd (range fun i => range (D.inclusion ∘ D.lower i))

/-- The upper circles of a diagram, read on the surface of `B`. -/
abbrev upperOf (D : AnalyticDiagram X.orientation) : CircleFamily (AnalyticBridge.pointed B hd) :=
  familyOf hd (range fun i => range (D.inclusion ∘ D.upper i))

variable {D : AnalyticDiagram X.orientation} (h₁ : D.lowerBody = B.lowerBody)
  (h₂ : D.upperBody = B.upperBody) (hz : D.inclusion D.basepoint = B.inclusion B.basepoint)
include h₁ h₂ hz

/-- **The circles of a diagram on the embedded surface of `B`**, read on the surface of `B`. -/
theorem isPair_of : IsPair hd (lowerOf hd D) (upperOf hd D) ∧
    (range fun i => range (B.inclusion ∘ lowerOf hd D i)) =
      (range fun i => range (D.inclusion ∘ D.lower i)) ∧
    (range fun i => range (B.inclusion ∘ upperOf hd D i)) =
      range fun i => range (D.inclusion ∘ D.upper i) := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_isPair hd h₁ h₂ hz
  obtain ⟨hl, hla⟩ := familyOf_spec hd hab.lower ha
  obtain ⟨hu, hub⟩ := familyOf_spec hd hab.upper hb
  have hinj := B.isDiagram.complexStructure.isEmbedding.injective
  have h : AreFamilies (AnalyticBridge.pointed B hd) ![lowerOf hd D, upperOf hd D] :=
    hab.areFamilies.of_range_eq (Fin.forall_fin_two.2 ⟨hl, hu⟩) (Fin.forall_fin_two.2
      ⟨range_range_eq_of_inclusion hinj (h := id) rfl (hla.trans ha.symm),
        range_range_eq_of_inclusion hinj (h := id) rfl (hub.trans hb.symm)⟩)
  exact ⟨⟨hl, hu, h.crosses 0 1 zero_ne_one⟩, hla, hub⟩

/-- **The families of a triangle step** are in general position. -/
theorem areFamilies_third (τ : TripleData D)
    {c : CircleFamily (AnalyticBridge.pointed B hd)}
    (hc : IsDiagramFamily (AnalyticBridge.pointed B hd) c)
    (h : (range fun i => range (B.inclusion ∘ c i)) =
      range fun i => range (D.inclusion ∘ τ.third i)) :
    AreFamilies (AnalyticBridge.pointed B hd) ![lowerOf hd D, upperOf hd D, c] := by
  obtain ⟨hp, ha, hb⟩ := isPair_of hd h₁ h₂ hz
  obtain ⟨Φ, hΦ, hι⟩ := exists_marking hd h₁ h₂
  have hd' : 0 < D.genus + 1 - 1 := by
    rwa [FloerTheory.TriangleEdges.genus_eq_of_homeomorph Φ.toHomeomorph]
  have hinj := D.isDiagram.complexStructure.isEmbedding.injective
  exact areFamilies_of_range_eq (FloerTheory.TriangleEdges.triple τ hd') hΦ
    (Fin.forall_fin_succ.2 ⟨hp.lower, Fin.forall_fin_two.2 ⟨hp.upper, hc⟩⟩)
    (Fin.forall_fin_succ.2 ⟨range_range_eq_of_inclusion hinj hι ha, Fin.forall_fin_two.2
      ⟨range_range_eq_of_inclusion hinj hι hb, range_range_eq_of_inclusion hinj hι h⟩⟩)

/-- **Related circles** on the surface of a diagram are related on the surface of `B`. -/
theorem areEquivalentFamilies_of_inclusion {a c : CircleFamily (AnalyticBridge.pointed B hd)}
    (ha : IsDiagramFamily (AnalyticBridge.pointed B hd) a)
    (hc : IsDiagramFamily (AnalyticBridge.pointed B hd) c)
    {γ δ : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hγ : (range fun i => range (B.inclusion ∘ a i)) = range fun i => range (D.inclusion ∘ γ i))
    (hδ : (range fun i => range (B.inclusion ∘ c i)) = range fun i => range (D.inclusion ∘ δ i))
    (h : AreEquivalentFamilies D.basepoint γ δ) : AreEquivalentFamilies B.basepoint a c := by
  obtain ⟨Φ, hΦ, hι⟩ := exists_marking hd h₁ h₂
  have hg := FloerTheory.TriangleEdges.genus_eq_of_homeomorph Φ.toHomeomorph
  have hinj := D.isDiagram.complexStructure.isEmbedding.injective
  have hw : Φ.symm D.basepoint = B.basepoint :=
    Φ.toEquiv.symm_apply_eq.2 (hinj (hz.trans (congrFun hι _).symm))
  have hs : ∀ {a : CircleFamily (AnalyticBridge.pointed B hd)},
      IsDiagramFamily (AnalyticBridge.pointed B hd) a → MOV.IsSystem {B.basepoint} a := fun ha =>
    (show range (AnalyticBridge.pointed B hd).w = {B.basepoint} from range_const) ▸
      (isDiagramFamily_iff_isSystem rfl).1 ha
  have hγ' := range_range_symm_comp Φ.toEquiv (range_range_eq_of_inclusion hinj hι hγ)
  have hδ' := range_range_symm_comp Φ.toEquiv (range_range_eq_of_inclusion hinj hι hδ)
  have h' := areEquivalentFamilies_map Φ.symm h
  rw [hw] at h'
  have key : ∀ {d : ℕ} (e : d = B.genus + 1 - 1) {γ δ : Fin d → Circle → B.Surface},
      range (range ∘ γ) = range (range ∘ a) → range (range ∘ δ) = range (range ∘ c) →
      AreEquivalentFamilies B.basepoint γ δ → AreEquivalentFamilies B.basepoint a c := by
    rintro _ rfl γ δ hγ hδ h
    exact .head (.inl ((hs ha).isSmoothCircleIsotopy hγ))
      (h.tail (.inl (MOV.isSmoothCircleIsotopy_symm ((hs hc).isSmoothCircleIsotopy hδ))))
  exact key (congrArg (· + 1 - 1) hg) hγ' hδ' h'

end FurtherProofs.FloerNaturality

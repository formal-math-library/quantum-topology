/-
The horizontal composite of bordisms with corners, in the proofs and officially.
-/
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique
import Canon.Lemmas.Links2.Proofs.Bordism.Comp
import Canon.Lemmas.Links2.Proofs.CornerBordism.Seam
import Canon.Lemmas.Links2.Proofs.CornerBordism.Structure
import Canon.Other.Proofs.TQFT.CornerBordism.Horizontal

/-!
# Horizontal composition of bordisms with corners

The proofs construct the horizontal composite `Canon.CornerBordism.hcomp M N` of two bordisms with
corners; officially a horizontal composite is recognised, by
`BordismB.TwoBordism.IsHorizontalGluing` or, for classes, by `BordismB.TwoBordism.Class.IsHComp`.

## Main results

* `Published2.Links.CornerBordism.isHorizontalGluing_official_hcomp`: the composite of the proofs is
  an official horizontal gluing of the two bordisms.
* `Published2.Links.CornerBordism.isHComp_iff`: its class is the only official horizontal composite
  of the two classes.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Published2.Links.CornerBordism

open BordismB.ClosedOrientedManifold (ofOther)

variable {m : ℕ} {X Y Z : Canon.ClosedOrientedManifold m} {W W' : Canon.Bordism X Y}
  {V V' : Canon.Bordism Y Z}

/-- The parameters of a side: officially `[0, 1]` comes first, with another parameter near its
ends. -/
def sideParameter (X : Canon.ClosedOrientedManifold m) :
    (BordismB.cylinder (ofOther X)).carrier
      ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯ X.carrier × Icc (0 : ℝ) 1 :=
  (BordismB.cylinderDiffeomorph (ofOther X)).trans
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) X.carrier ∞).trans
      (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡 m) X.carrier ∞) BordismB.intervalReparam))

variable (M : Canon.CornerBordism W W') (N : Canon.CornerBordism V V')

/-- The inclusion of the first of two bordisms with corners in their horizontal composite, between
the official bordisms. -/
def hcompInl : (official M).carrier → (official (M.hcomp N)).carrier :=
  cornerPoint m (M.hcomp N).carrier ∘ (M.hgluing N).inl ∘ (cornerPoint m M.carrier).symm

/-- The inclusion of the second of two bordisms with corners in their horizontal composite, between
the official bordisms. -/
def hcompInr : (official N).carrier → (official (M.hcomp N)).carrier :=
  cornerPoint m (M.hcomp N).carrier ∘ (M.hgluing N).inr ∘ (cornerPoint m N.carrier).symm

/-- **Horizontal composition.**  The horizontal composite of two bordisms with corners of the proofs
is an official horizontal gluing of them, over the composites of their bottoms and of their tops, by
the inclusions of the two pieces. -/
theorem isHorizontalGluing_official_hcomp :
    BordismB.TwoBordism.IsHorizontalGluing (official M) (official N) (official (M.hcomp N))
      (Bordism.officialInl W V) (Bordism.officialInr W V) (Bordism.officialInl W' V')
      (Bordism.officialInr W' V') (hcompInl M N) (hcompInr M N) := by
  refine ⟨Bordism.isGluing_official_comp W V, Bordism.isGluing_official_comp W' V',
    isSeamGluing_of_collarGluing (M.hgluing N) (sideParameter Y)
      (fun _ hw => (M.hgluing N).preservesOrientationAt_inl
        (hc₁ := M.isOrientationPreserving_outSide) (hc₂ := N.isOrientationReversing_inSide) hw)
      (fun _ hw => (M.hgluing N).preservesOrientationAt_inr
        (hc₁ := M.isOrientationPreserving_outSide) (hc₂ := N.isOrientationReversing_inSide) hw),
    ⟨1, one_pos, fun p _ => rfl⟩, ⟨1, one_pos, fun p _ => rfl⟩,
    ⟨(M.botFace N).width / 8, by linarith [(M.botFace N).width_pos], fun t ht => ⟨fun p => ?_,
      fun p => ?_⟩⟩,
    ⟨(M.topFace N).width / 8, by linarith [(M.topFace N).width_pos], fun t ht => ⟨fun p => ?_,
      fun p => ?_⟩⟩⟩
  · exact congrArg (cornerPoint m (M.hcomp N).carrier) ((M.botFace N).collar_inl_of_le ht.le).symm
  · exact congrArg (cornerPoint m (M.hcomp N).carrier) ((M.botFace N).collar_inr_of_le ht.le).symm
  · exact congrArg (cornerPoint m (M.hcomp N).carrier) ((M.topFace N).collar_inl_of_le ht.le).symm
  · exact congrArg (cornerPoint m (M.hcomp N).carrier) ((M.topFace N).collar_inr_of_le ht.le).symm

/-- **Horizontal composites of classes.**  The class of the horizontal composite of the proofs is
the only official horizontal composite of the classes of the two bordisms with corners. -/
theorem isHComp_iff (c : BordismB.TwoBordism.Class (Bordism.official (W.comp V))
      (Bordism.official (W'.comp V'))) :
    BordismB.TwoBordism.Class.IsHComp (Bordism.officialInl W V) (Bordism.officialInr W V)
      (Bordism.officialInl W' V') (Bordism.officialInr W' V') (.mk (official M))
      (.mk (official N)) c ↔ c = .mk (official (M.hcomp N)) := by
  have h : BordismB.TwoBordism.Class.IsHComp (Bordism.officialInl W V) (Bordism.officialInr W V)
      (Bordism.officialInl W' V') (Bordism.officialInr W' V') (.mk (official M))
      (.mk (official N)) (.mk (official (M.hcomp N))) :=
    ⟨_, _, _, _, _, rfl, rfl, rfl, isHorizontalGluing_official_hcomp M N⟩
  exact ⟨fun hc => hc.unique h, fun hc => hc ▸ h⟩

end Published2.Links.CornerBordism

end

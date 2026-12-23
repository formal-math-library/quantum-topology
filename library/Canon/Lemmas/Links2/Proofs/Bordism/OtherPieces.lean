/-
The pieces of a glued surface bordism, in the proofs and officially.
-/
import Canon.Bridge.Proofs.CGP.State.GluedPieces
import Canon.Lemmas.Links2.Proofs.Bordism.Linked
import Canon.Published2.Bordism.Composite

/-!
# The pieces of a composite of surface bordisms

The proofs describe the two inclusions of the pieces of a glued bordism of surfaces between the
same spaces with other charts (`BordismB.IsGluing.OtherPieces`).  The official notion is
`Published2.Bordism.IsComposite`.  Read in the official charts, the conditions on the two maps are
the same, for all bordisms and all maps.

## Main results

* `Published2.Links.Bordism.otherPieces_iff`
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.IsGluing

namespace Published2.Links.Bordism

variable {A B C D : ClosedOrientedManifold 2} {W : BordismB A B} {Z : BordismB C D}
  {f : W.carrier → Z.carrier}

/-- A map of bordisms of surfaces is smooth exactly when it is so in the other charts. -/
theorem contMDiff_toOtherPoint_iff :
    ContMDiff (Canon.collarModel 2) (Canon.collarModel 2) ∞
        (Z.toOtherPoint ∘ f ∘ W.toOtherPoint.symm) ↔
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f := by
  refine ⟨fun h => ?_, fun h => Z.toOtherDiffeomorph.contMDiff.comp
    (h.comp W.toOtherDiffeomorph.symm.contMDiff)⟩
  refine (Z.toOtherDiffeomorph.symm.contMDiff.comp
    (h.comp W.toOtherDiffeomorph.contMDiff)).congr fun x => ?_
  exact ((congrArg (fun y => Z.toOtherPoint.symm (Z.toOtherPoint (f y)))
    (W.toOtherPoint.symm_apply_apply x)).trans (Z.toOtherPoint.symm_apply_apply _)).symm

/-- A smooth map of bordisms of surfaces preserves the orientations exactly when it does so in the
other charts. -/
theorem isOrientationPreserving_toOtherPoint_iff (hf : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f) :
    Canon.IsOrientationPreserving W.toOther.orientation Z.toOther.orientation
        (Z.toOtherPoint ∘ f ∘ W.toOtherPoint.symm) ↔
      W.orientation.Preserves Z.orientation f :=
  W.toOtherPoint.surjective.forall.trans <| forall_congr' fun _ =>
    LinkedBordism.preservesAt_toOtherPoint_iff (hf.mdifferentiable (by simp) _)

/-- The outgoing end of a bordism of surfaces in the other charts. -/
theorem toOtherPoint_outEnd (W : BordismB A B) (y : B.carrier) :
    W.toOtherPoint (W.outEnd y) = W.toOther.outFace y :=
  congrArg (fun t => W.toOtherPoint (W.outCollar (t, y))) halfLineMk_zero

/-- The incoming end of a bordism of surfaces in the other charts. -/
theorem toOtherPoint_inEnd (W : BordismB A B) (x : A.carrier) :
    W.toOtherPoint (W.inEnd x) = W.toOther.inFace x :=
  congrArg (fun t => W.toOtherPoint (W.inCollar (t, x))) halfLineMk_zero

variable {S T U : ClosedOrientedManifold 2} {W₁ : BordismB S T} {W₂ : BordismB T U}
  {X : BordismB S U} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- Two maps into a bordism of surfaces are the inclusions of an official composite exactly when,
read in the charts of the proofs, they satisfy the conditions of the proofs. -/
theorem otherPieces_otherLeft_otherRight_iff :
    OtherPieces W₁ W₂ X (otherLeft W₁ X j₁) (otherRight W₂ X j₂) ↔
      Published2.Bordism.IsComposite W₁ W₂ X j₁ j₂ := by
  have hl (w : W₁.carrier) : otherLeft W₁ X j₁ (W₁.toOtherPoint w) = X.toOtherPoint (j₁ w) :=
    congrArg (fun v => X.toOtherPoint (j₁ v)) (W₁.toOtherPoint.symm_apply_apply w)
  have hr (w : W₂.carrier) : otherRight W₂ X j₂ (W₂.toOtherPoint w) = X.toOtherPoint (j₂ w) :=
    congrArg (fun v => X.toOtherPoint (j₂ v)) (W₂.toOtherPoint.symm_apply_apply w)
  have hlo (y : T.carrier) : otherLeft W₁ X j₁ (W₁.toOther.outFace y) =
      X.toOtherPoint (j₁ (W₁.outEnd y)) := by rw [← toOtherPoint_outEnd, hl]
  have hri (y : T.carrier) : otherRight W₂ X j₂ (W₂.toOther.inFace y) =
      X.toOtherPoint (j₂ (W₂.inEnd y)) := by rw [← toOtherPoint_inEnd, hr]
  have hcover : range (otherLeft W₁ X j₁) ∪ range (otherRight W₂ X j₂) =
      X.toOtherPoint '' (range j₁ ∪ range j₂) := by
    rw [image_union, ← range_comp, ← range_comp]
    exact congrArg₂ _ (W₁.toOtherPoint.symm.surjective.range_comp (X.toOtherPoint ∘ j₁))
      (W₂.toOtherPoint.symm.surjective.range_comp (X.toOtherPoint ∘ j₂))
  constructor
  · intro h
    have h1 := contMDiff_toOtherPoint_iff.1 h.smooth_left
    have h2 := contMDiff_toOtherPoint_iff.1 h.smooth_right
    have i1 : Injective j₁ := fun a b hab => W₁.toOtherPoint.injective (h.injective_left (by
      rw [hl, hl, hab]))
    have i2 : Injective j₂ := fun a b hab => W₂.toOtherPoint.injective (h.injective_right (by
      rw [hr, hr, hab]))
    refine ⟨h1, h2, i1, i2, (isOrientationPreserving_toOtherPoint_iff h1).1 h.orientation_left,
      (isOrientationPreserving_toOtherPoint_iff h2).1 h.orientation_right, ?_, fun w₁ w₂ => ?_,
      fun x => ?_, fun z => ?_⟩
    · refine X.toOtherPoint.injective.image_injective ?_
      rw [← hcover, h.cover, image_univ_of_surjective X.toOtherPoint.surjective]
    · have hm (y : T.carrier) : j₁ (W₁.outEnd y) = j₂ (W₂.inEnd y) :=
        X.toOtherPoint.injective ((hlo y).symm.trans ((h.middle y).trans (hri y)))
      refine ⟨fun e => ?_, fun ⟨y, h₁, h₂⟩ => h₁ ▸ h₂ ▸ hm y⟩
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := h.meet.subset
        ⟨⟨_, hl w₁⟩, _, (hr w₂).trans (congrArg X.toOtherPoint e.symm)⟩
      obtain rfl := i1 (X.toOtherPoint.injective ((hlo y).symm.trans hy))
      exact ⟨y, rfl, i2 (e.symm.trans (hm y))⟩
    · refine X.toOtherPoint.injective ?_
      rw [← hl, toOtherPoint_inEnd, toOtherPoint_inEnd, h.inFace]
    · refine X.toOtherPoint.injective ?_
      rw [← hr, toOtherPoint_outEnd, toOtherPoint_outEnd, h.outFace]
  · intro h
    refine ⟨contMDiff_toOtherPoint_iff.2 h.contMDiff_left,
      contMDiff_toOtherPoint_iff.2 h.contMDiff_right, ?_, ?_,
      (isOrientationPreserving_toOtherPoint_iff h.contMDiff_left).2 h.preserves_left,
      (isOrientationPreserving_toOtherPoint_iff h.contMDiff_right).2 h.preserves_right, ?_, ?_,
      fun y => ?_, fun x => ?_, fun z => ?_⟩
    · exact X.toOtherPoint.injective.comp (h.injective_left.comp W₁.toOtherPoint.symm.injective)
    · exact X.toOtherPoint.injective.comp (h.injective_right.comp W₂.toOtherPoint.symm.injective)
    · rw [hcover, h.range_union, image_univ_of_surjective X.toOtherPoint.surjective]
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨a, rfl⟩, b, hb⟩
        obtain ⟨a, rfl⟩ := W₁.toOtherPoint.surjective a
        obtain ⟨b, rfl⟩ := W₂.toOtherPoint.surjective b
        rw [hl, hr] at hb
        obtain ⟨y, rfl, -⟩ := (h.eq_iff _ _).1 (X.toOtherPoint.injective hb.symm)
        exact ⟨_, ⟨y, rfl⟩, congrArg _ (toOtherPoint_outEnd W₁ y).symm⟩
      · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        refine ⟨⟨_, rfl⟩, W₂.toOther.inFace y, (hri y).trans (Eq.trans ?_ (hlo y).symm)⟩
        rw [(h.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
    · rw [hlo, hri, (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
    · rw [← toOtherPoint_inEnd, hl, h.left_inEnd, toOtherPoint_inEnd]
    · rw [← toOtherPoint_outEnd, hr, h.right_outEnd, toOtherPoint_outEnd]

/-- **The pieces of a composite.**  Two maps between bordisms of surfaces in the charts of the
proofs satisfy the conditions of the proofs exactly when, read in the official charts, they are the
inclusions of an official composite. -/
theorem otherPieces_iff {i₁ : W₁.toOther.carrier → X.toOther.carrier}
    {i₂ : W₂.toOther.carrier → X.toOther.carrier} :
    OtherPieces W₁ W₂ X i₁ i₂ ↔ Published2.Bordism.IsComposite W₁ W₂ X
      (X.toOtherPoint.symm ∘ i₁ ∘ W₁.toOtherPoint)
      (X.toOtherPoint.symm ∘ i₂ ∘ W₂.toOtherPoint) := by
  rw [← otherPieces_otherLeft_otherRight_iff]
  refine iff_of_eq (congrArg₂ _ (funext fun w => ?_) (funext fun w => ?_))
  · simp [otherLeft]
  · simp [otherRight]

end Published2.Links.Bordism

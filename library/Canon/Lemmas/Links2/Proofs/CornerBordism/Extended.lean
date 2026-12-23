/-
Three-dimensional bordisms with corners and weights, in the proofs and officially.
-/
import Canon.Lemmas.Links2.ExtendedCorner.Defect
import Canon.Lemmas.Links2.Proofs.Bordism.ExtendedSurface
import Canon.Lemmas.Links2.Proofs.CornerBordism.Faces
import Canon.Lemmas.Links2.Proofs.CornerBordism.Iso
import Canon.Lemmas.Links2.Proofs.CornerBordism.MaslovIndex
import Canon.Lemmas.Links2.Proofs.CornerBordism.VerticalGluing
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureCornerBordism
import Canon.Published2.ExtendedCorner.Bordism

/-!
# Extended bordisms with corners

The proofs give to every component of a three-dimensional bordism with corners an integer, the
signature of a 4-manifold which it bounds. It is the negative of the official weight, because the
official bordism with corners has the opposite orientation. The extended surfaces of the proofs are
the official ones that are componentwise.

## Main definition

* `Published2.Links.CornerBordism.extendedEquiv`: the bijection between the bordisms with signatures
  of the proofs and the official extended bordisms with corners.

## Main results

* `Published2.Links.CornerBordism.gluingDefect_extendedEquiv`: the corrections of a gluing agree.
* `Published2.Links.CornerBordism.isVerticalGluing_extendedEquiv`: vertical composites agree.
* `Published2.Links.CornerBordism.extendedEquiv_cylinder`,
  `Published2.Links.CornerBordism.extendedEquiv_idCylinder`: mapping cylinders and identities agree.
-/

open AlgebraicTopology

noncomputable section

namespace Published2.Links.CornerBordism

open Published2.Links.Bordism (extendedSurfaceEquiv interiorCohomologyEquiv)

variable {X Y : Canon.ClosedOrientedManifold 1} {A B C : Canon.SignatureBordism X Y}

/-- **Extended bordisms with corners.** The bordisms with corners of the proofs with a signature for
each component are in bijection with the official extended bordisms with corners between the same
extended surfaces. The bijection keeps the bordism, up to `officialEquiv`, and changes the signs of
the signatures. -/
def extendedEquiv : Canon.SignatureCornerBordism A B ≃
    ExtendedTwoBordism (extendedSurfaceEquiv X Y A).1 (extendedSurfaceEquiv X Y B).1 where
  toFun M := ⟨official M.bordism, fun c => -M.signature c⟩
  invFun W := ⟨ofOfficial W.toTwoBordism, fun c => -W.weight c⟩
  left_inv M := (Canon.SignatureCornerBordism.mk.injEq ..).mpr
    ⟨ofOfficial_official M.bordism, heq_of_eq (funext fun _ => neg_neg _)⟩
  right_inv W := (ExtendedTwoBordism.mk.injEq ..).mpr
    ⟨official_ofOfficial W.toTwoBordism, heq_of_eq (funext fun _ => neg_neg _)⟩

/-- If two subspaces of first cohomology agree, then so do their parts that consist of the classes
supported in a set. -/
theorem map_submoduleOf_supportedClasses (W : Canon.Bordism X Y)
    {L : Submodule ℝ (singularCohomologyB ℝ (Bordism.official W).carrier ℝ 1)}
    {K : Submodule ℝ W.interiorCohomology}
    (h : L.map (otherRealCohomologyEquiv W.carrier).toLinearMap =
      K.map W.interiorCohomology.subtype) (s : Set W.carrier) :
    ((L ⊓ Published2.Bordism.supportedClasses (Bordism.official W) 1 s).submoduleOf
        (Published2.Bordism.interiorCohomology (Bordism.official W) 1)).map
          (interiorCohomologyEquiv W).toLinearMap = K ⊓ W.supportedClasses s := by
  ext u
  obtain ⟨v, rfl⟩ := (interiorCohomologyEquiv W).surjective u
  have key {P : Submodule ℝ (singularCohomologyB ℝ (Bordism.official W).carrier ℝ 1)}
      {Q : Submodule ℝ W.interiorCohomology}
      (h : P.map (otherRealCohomologyEquiv W.carrier).toLinearMap =
        Q.map W.interiorCohomology.subtype) : v.1 ∈ P ↔ interiorCohomologyEquiv W v ∈ Q := by
    constructor
    · intro hv
      obtain ⟨q, hq, h'⟩ := h.le ⟨v.1, hv, rfl⟩
      exact (Subtype.ext h' : q = interiorCohomologyEquiv W v) ▸ hq
    · intro hv
      obtain ⟨x, hx, h'⟩ := h.ge ⟨interiorCohomologyEquiv W v, hv, rfl⟩
      exact ((otherRealCohomologyEquiv W.carrier).injective h' : x = v.1) ▸ hx
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact and_congr (key h) (key (Bordism.map_supportedClasses W s))

/-- **The correction of a gluing.** For a component `c` of a vertical composite, the official defect
over the part of the middle surface in `c` is the negative of the correction of the proofs. -/
theorem gluingDefect_extendedEquiv (M : Canon.SignatureCornerBordism A B)
    (N : Canon.SignatureCornerBordism B C)
    (c : ConnectedComponents (M.bordism.vgluing N.bordism).Space) :
    ExtendedTwoBordism.gluingDefect (extendedEquiv M) (extendedEquiv N)
        {p | ConnectedComponents.mk
          ((M.bordism.vgluing N.bordism).inl (M.bordism.topInclusion p)) = c} =
      -Canon.SignatureCornerBordism.gluingDefect M.bordism N.bordism c := by
  have key := maslovIndexB_eq_neg
    (V := Published2.Bordism.interiorCohomology (Bordism.official B.bordism) 1)
    (U := B.bordism.interiorCohomology)
    (β := Published2.Bordism.interiorCupForm (Bordism.official B.bordism))
    (ω := B.bordism.interiorCupForm) (Canon.Bordism.interiorCupForm_isAlt B.bordism)
    (interiorCohomologyEquiv B.bordism) (Bordism.interiorCupForm_official B.bordism)
  have h := Bordism.map_lagrangian_extendedSurfaceEquiv (X := X) (Y := Y)
  refine (key _ _ _).trans (congrArg Neg.neg ?_)
  exact congr (congrArg₂ (Canon.maslovIndex (V := B.bordism.interiorCohomology)
      B.bordism.interiorCupForm)
    (map_submoduleOf_supportedClasses _
      (map_relationImage (map_interiorRelation M.bordism) (h A)) _)
    (map_submoduleOf_supportedClasses _ (h B) _))
    (map_submoduleOf_supportedClasses _
      (map_relationPreimage (map_interiorRelation N.bordism) (h C)) _)

/-- The components that a continuous map sends into a given component are those of the preimage. -/
theorem image_mk_preimage {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {f : S → T}
    (hf : Continuous f) (c : ConnectedComponents T) :
    ConnectedComponents.mk '' (f ⁻¹' (ConnectedComponents.mk ⁻¹' {c})) =
      {a | hf.connectedComponentsMap a = c} := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    exact ⟨x, h, rfl⟩

/-- **Vertical composites.** The vertical composite of the proofs is an official vertical composite,
by the inclusions of the two pieces. -/
theorem isVerticalGluing_extendedEquiv (M : Canon.SignatureCornerBordism A B)
    (N : Canon.SignatureCornerBordism B C) :
    ExtendedTwoBordism.IsVerticalGluing (extendedEquiv M) (extendedEquiv N)
      (extendedEquiv (M.vcomp N)) (officialInl M.bordism N.bordism)
      (officialInr M.bordism N.bordism) := by
  refine (ExtendedTwoBordism.isVerticalGluing_iff (extendedSurfaceEquiv X Y A).2
    (extendedSurfaceEquiv X Y B).2 (extendedSurfaceEquiv X Y C).2).2
      ⟨isVerticalGluing_official_vcomp _ _, fun c => ?_⟩
  have hs : {p | officialInl M.bordism N.bordism
      (TwoBordism.horizontalInclusion (official M.bordism) (Sum.inr p)) ∈
        ConnectedComponents.mk ⁻¹' {c}} =
      {p | ConnectedComponents.mk
        ((M.bordism.vgluing N.bordism).inl (M.bordism.topInclusion p)) = c} :=
    Set.ext fun p => iff_of_eq (congrArg (fun x => ConnectedComponents.mk
      (officialInl M.bordism N.bordism x) = c)
        (horizontalInclusion_official M.bordism (Sum.inr p)))
  have hd := (congrArg (ExtendedTwoBordism.gluingDefect (extendedEquiv M) (extendedEquiv N))
    hs).trans (gluingDefect_extendedEquiv M N c)
  have h1 := (congrArg (fun s => ∑ᶠ a ∈ s, -M.signature a)
    (image_mk_preimage (M.bordism.vgluing N.bordism).continuous_inl c)).trans
      (finsum_mem_neg_distrib M.signature (Set.toFinite _))
  have h2 := (congrArg (fun s => ∑ᶠ b ∈ s, -N.signature b)
    (image_mk_preimage (M.bordism.vgluing N.bordism).continuous_inr c)).trans
      (finsum_mem_neg_distrib N.signature (Set.toFinite _))
  have h3 (x y z : ℤ) : -(x + y - z) = -x + -y - -z := by ring
  exact (h3 _ _ _).trans (congrArg₂ (· - ·) (congrArg₂ (· + ·) h1 h2) hd).symm

/-- **Mapping cylinders.** The mapping cylinder of the proofs is equivalent to the official one, and
all weights of the two are equal. -/
theorem extendedEquiv_cylinder (φ : Canon.Bordism.Iso A.bordism B.bordism) :
    let W := ExtendedTwoBordism.mappingCylinder (S := (extendedSurfaceEquiv X Y A).1)
      (T := (extendedSurfaceEquiv X Y B).1) (isoEquiv φ)
    (extendedEquiv (.cylinder φ)).toTwoBordism.Equiv W.toTwoBordism ∧
      ∀ c d, (extendedEquiv (.cylinder φ)).weight c = W.weight d :=
  ⟨official_mappingCylinder_equiv φ, fun _ _ => neg_zero⟩

/-- **Identities.** The identity of the proofs is equivalent to the official cylinder, and all
weights of the two are equal. -/
theorem extendedEquiv_idCylinder (A : Canon.SignatureBordism X Y) :
    let W := ExtendedTwoBordism.cylinder (extendedSurfaceEquiv X Y A).1
    (extendedEquiv (.idCylinder A)).toTwoBordism.Equiv W.toTwoBordism ∧
      ∀ c d, (extendedEquiv (.idCylinder A)).weight c = W.weight d :=
  ⟨official_refl_equiv A.bordism, fun _ _ => neg_zero⟩

end Published2.Links.CornerBordism

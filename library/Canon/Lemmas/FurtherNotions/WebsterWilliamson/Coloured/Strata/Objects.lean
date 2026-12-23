import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Convolution.Vanishing
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Maps

/-!
# Complexes with exact graded pieces on the strata

The restriction of a filtered complex to a closed substack vanishes, if the complex of its graded
pieces is exact on an open part of every smaller closed substack.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_closedPart_of_forall`
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack Charts
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A C A' C' : D ⥤ D} {τ : A ⟶ 𝟭 D}
  {η : 𝟭 D ⟶ C} {τ' : A' ⟶ 𝟭 D} {η' : 𝟭 D ⟶ C'} (h : IsLocalisation τ η)
  (h' : IsLocalisation τ' η') {X : D}

include h h'

/-- Let every object that comes from the first functor of the second localisation come from that of
the first one. If a value `A X` comes from both, then it is the value of the smaller functor at
`X`. -/
theorem nonempty_iso_of_isZero_right [A'.CommShift ℤ] [A'.IsTriangulated]
    (hC : ∀ Y, IsZero (C'.obj Y) → IsZero (C.obj Y)) (hX : IsZero (C'.obj (A.obj X))) :
    Nonempty (A.obj X ≅ A'.obj X) := by
  obtain ⟨δ, hδ⟩ := h.1 X
  have h₁ : τ'.app (C.obj X) = 0 := h.hom_eq_zero (hC _ (h'.2.2 _)) (h.2.1 X) _
  have h₂ := h'.isIso_map_left (C.obj X)
  have h₃ : IsZero (A'.obj (C.obj X)) :=
    .of_epi_eq_zero (A'.map (τ'.app (C.obj X))) (by rw [h₁, A'.map_zero])
  have h₄ := h'.isIso_of_isZero_right hX
  have h₅ := (Triangle.isZero₃_iff_isIso₁ _ (A'.map_distinguished _ hδ)).1 h₃
  exact ⟨(@asIso _ _ _ _ _ h₄).symm ≪≫ @asIso _ _ _ _ _ h₅⟩

/-- The same for the second functors. -/
theorem nonempty_iso_of_isZero_left [C'.CommShift ℤ] [C'.IsTriangulated]
    (hA : ∀ Y, IsZero (A'.obj Y) → IsZero (A.obj Y)) (hX : IsZero (A'.obj (C.obj X))) :
    Nonempty (C.obj X ≅ C'.obj X) := by
  obtain ⟨δ, hδ⟩ := h.1 X
  obtain ⟨δ', hδ'⟩ := h'.1 (C.obj X)
  have h₁ : η'.app (A.obj X) = 0 := h.hom_eq_zero (h.2.2 X) (hA _ (h'.2.1 _)) _
  have h₂ := h'.isIso_map_right (A.obj X)
  have h₃ : IsZero (C'.obj (A.obj X)) :=
    .of_mono_eq_zero (C'.map (η'.app (A.obj X))) (by rw [h₁, C'.map_zero])
  have h₄ := (Triangle.isZero₁_iff_isIso₂ _ hδ').1 hX
  have h₅ := (Triangle.isZero₁_iff_isIso₂ _ (C'.map_distinguished _ hδ)).1 h₃
  exact ⟨@asIso _ _ _ _ _ h₄ ≪≫ (@asIso _ _ _ _ _ h₅).symm⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- If the restriction to the complement of an open substack vanishes on a larger open substack,
then it is the restriction to the complement of the latter. -/
theorem nonempty_closedPart_iso {U V : OpenPart S} (h : U.1 ≤ V.1) {b : Bool}
    {K : Plus (Charts.WeilSheaf S F R)} (hK : ∀ n, IsZero ((Charts.restriction F R V).obj
      ((Plus.homologyFunctor _ n).obj ((closedPart F R U b).obj K)))) :
    Nonempty ((closedPart F R U b).obj K ≅ (closedPart F R V b).obj K) := by
  have h₁ {Y : Charts.WeilSheaf S F R} (hY : IsZero ((Charts.restriction F R V).obj Y)) :
      IsZero ((Charts.restriction F R U).obj Y) :=
    isZero_restriction_of_cover (T := {V}) (fun L _ _ x hx ↦ ⟨V, rfl, h _ _ _ hx⟩)
      fun W hW ↦ (show W = V from hW) ▸ hY
  let adj (W : OpenPart S) := extensionByZeroAdjunction F R W
  let adj' (W : OpenPart S) := Charts.restrictionAdjunction F R W
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V b
  cases b
  · have e (W : OpenPart S) := isZero_extension_iff (adj W) (adj' W)
    exact nonempty_iso_of_isZero_left (C := closedPart F R U false) (C' := closedPart F R V false)
      (isLocalisation_extension (adj U) (adj' U))
      (isLocalisation_extension (adj V) (adj' V))
      (fun Y hY ↦ (e U Y).2 fun n ↦ h₁ ((e V Y).1 hY n)) ((e V _).2 hK)
  · exact nonempty_iso_of_isZero_right (A := closedPart F R U true) (A' := closedPart F R V true)
      (isLocalisation_directImage (adj U) (adj' U))
      (isLocalisation_directImage (adj V) (adj' V)) (fun Y hY ↦ (isZero_extension_true_iff Y).2
        fun n ↦ h₁ ((isZero_extension_true_iff Y).1 hY n)) ((isZero_extension_true_iff _).2 hK)

/-- Let a complex on a quotient stack have a filtration. Let the restrictions of its graded pieces
to every nonempty closed substack outside `U` have exact cohomology on an open part of this
substack. Then the restriction of the complex to the complement of `U` vanishes. -/
theorem isZero_closedPart_of_forall (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    {X : Plus (Charts.WeilSheaf S F R)}
    {K : CochainComplex (Plus (Charts.WeilSheaf S F R)) ℤ} (hK : IsGradedComplex X K) {b : Bool}
    {U : OpenPart S} (h : ∀ V : OpenPart S, U.1 ≤ V.1 → V.1 ≠ ⊤ → ∃ W : OpenPart S, ¬ W.1 ≤ V.1 ∧
      ∀ j, (((closedCohomology F R V W b j).mapHomologicalComplex (.up ℤ)).obj K).Acyclic) :
    IsZero ((closedPart F R U b).obj X) := by
  suffices ∀ V : OpenPart S, U.1 ≤ V.1 → (∀ n, IsZero ((Charts.restriction F R V).obj
      ((Plus.homologyFunctor _ n).obj ((closedPart F R U b).obj X)))) →
        IsZero ((closedPart F R U b).obj X) from
    this U le_rfl fun n ↦ by
      let adj := extensionByZeroAdjunction F R U
      let adj' := Charts.restrictionAdjunction F R U
      cases b
      · exact (isZero_extension_iff adj adj' _).1 ((isLocalisation_extension adj adj').2.1 X) n
      · exact (isZero_extension_true_iff _).1 ((isLocalisation_directImage adj adj').2.2 X) n
  intro V hV hX
  induction V using hS.induction with
  | _ V ih =>
  by_cases hT : V.1 = ⊤
  · refine (WebsterWilliamson.isZero_iff_homology _).2 fun n ↦ (IsZero.iff_id_eq_zero _).2 ?_
    ext p x
    exact ((isZero_restriction_iff_subsingleton _).1 (hX n) p.unop
      (show p.unop.point ∈ V.1 _ from hT ▸ trivial)).elim _ _
  obtain ⟨W, hW, hK'⟩ := h V hV hT
  obtain ⟨e⟩ := nonempty_closedPart_iso hV hX
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V b
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R W false
  let adj := extensionByZeroAdjunction F R W
  let adj' := Charts.restrictionAdjunction F R W
  obtain ⟨_, _⟩ := exact_comp_extension adj adj'
  have := adj.leftAdjoint_preservesColimits
  have := preservesFiniteLimits_extension adj adj'
  let P := Charts.restriction F R W ⋙ extensionByZero F R W
  let H := (closedPart F R V b ⋙ extension F R W false) ⋙ Plus.homologyFunctor _ 0
  let α (j : ℤ) : H.shift j ≅ closedCohomology F R V W b j ⋙ extensionByZero F R W :=
    Functor.isoWhiskerLeft (closedPart F R V b) (homologyRightDerivedIso P j)
  have key (n : ℤ) : IsZero ((H.shift n).obj X) := by
    refine isZero_shift_obj H hK (fun j i ↦ ?_) n
    have h₁ : (((closedCohomology F R V W b j ⋙ extensionByZero F R W).mapHomologicalComplex
        (.up ℤ)).obj K).ExactAt i := (hK' j i).map (extensionByZero F R W)
    exact h₁.of_iso ((NatIso.mapHomologicalComplex (α j).symm _).app K)
  obtain ⟨V', hV', hV''⟩ := OpenPart.exists_union {V, W}
  refine ih V' (lt_of_le_not_ge (hV' V (.inl rfl)) fun h ↦ hW ((hV' W (.inr rfl)).trans h))
    (hV.trans (hV' V (.inl rfl))) fun n ↦ isZero_restriction_of_cover (T := {V, W}) hV'' ?_
  rintro _ (rfl | rfl)
  · exact hX n
  · exact ((isZero_extension_iff adj adj' _).1
      ((WebsterWilliamson.isZero_iff_homology _).2 key) n).of_iso
        ((Charts.restriction F R _).mapIso ((Plus.homologyFunctor _ n).mapIso e))

end FurtherNotions.WebsterWilliamson

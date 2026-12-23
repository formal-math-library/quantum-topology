import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LargeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SupportedMaps

/-!
# Maps of complexes and their degrees on closed substacks

A map of complexes on a quotient stack is zero, if on an open part of every closed substack the
restriction of the source lies in smaller degrees than the sections of the target with support in
the closed substack.

## Main definition

* `FurtherNotions.WebsterWilliamson.closedCohomology F R U V b j`: the cohomology of the restriction to
  the complement of `U`, on `V`.

## Main results

* `FurtherNotions.WebsterWilliamson.eq_zero_of_forall_closedPart`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack Charts
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

variable (F R) in
/-- The cohomology sheaf in degree `j` of the restriction to the complement of the open substack
`U`, on the open substack `V`. For `true`, this is the restriction `i^!` with support in the
complement, and for `false` the restriction `i^*`. -/
abbrev closedCohomology (U V : OpenPart S) (b : Bool) (j : ℤ) :=
  closedPart F R U b ⋙ Plus.homologyFunctor _ j ⋙ Charts.restriction F R V

/-- Let `V` be an open substack. On `V` let the restriction of a complex `X` to the complement of
an open substack `U` lie in degrees at most `e`, and let the sections of `Y` with support in this
complement lie in larger degrees. Then all maps from `X` to these sections vanish on `V`. -/
theorem extension_map_eq_zero {U V : OpenPart S} {X Y : Plus (Charts.WeilSheaf S F R)} {e : ℤ}
    (hX : ∀ j > e, IsZero ((closedCohomology F R U V false j).obj X))
    (hY : ∀ j ≤ e, IsZero ((closedCohomology F R U V true j).obj Y))
    (g : X ⟶ (closedPart F R U true).obj Y) : (extension F R V false).map g = 0 := by
  let adj := Charts.extensionByZeroAdjunction F R U
  let adj' := Charts.restrictionAdjunction F R U
  let adjV := Charts.extensionByZeroAdjunction F R V
  let adjV' := Charts.restrictionAdjunction F R V
  obtain ⟨_, _⟩ := exact_comp_extension adjV adjV'
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  let i (K : Plus (Charts.WeilSheaf S F R)) (j : ℤ) :=
    (homologyRightDerivedIso (Charts.restriction F R V ⋙ extensionByZero F R V) j).app K
  have h (j : ℤ) (hj : j ≤ e) : IsZero ((Plus.homologyFunctor _ j).obj
      ((extension F R V false).obj ((closedPart F R U true).obj Y))) :=
    ((extensionByZero F R V).map_isZero (hY j hj)).of_iso (i _ j)
  obtain ⟨τ, η, hU⟩ := exists_isLocalisation_closedPart (F := F) (R := R) U
  refine eq_zero_of_homology_map_of_isZero adj adj' (e := e) ?_ (fun j hj ↦ ?_) ?_
    ((h e le_rfl).eq_of_tgt _ _)
  · refine (isZero_extension_iff adj adj' _).2 fun n ↦ (isZero_restriction_extension (U := U)
      ((isZero_extension_true_iff _).1 (hU.2.2 Y) n) inf_le_right).of_iso
        ((Charts.restriction F R U).mapIso (i _ n))
  · exact (isZero_cokernel_extension adj adj' adjV ((hX j hj).of_iso ((Charts.restriction F R
      V).mapIso ((homologyRightDerivedIso (cokernel adj.counit) j).symm.app X)))).of_iso
        ((cokernel adj.counit).mapIso (i X j))
  · rw [← Plus.isGE_ι_obj_iff, isGE_iff]
    exact fun j hj ↦ h j hj.le

/-- If a complex vanishes on `U`, then so do its sections with support outside `V`. -/
theorem isZero_restriction_closedPart {U V : OpenPart S} {K : Plus (Charts.WeilSheaf S F R)}
    (hK : ∀ n, IsZero ((Charts.restriction F R U).obj ((Plus.homologyFunctor _ n).obj K))) (n : ℤ) :
    IsZero ((Charts.restriction F R U).obj
      ((Plus.homologyFunctor _ n).obj ((closedPart F R V true).obj K))) := by
  obtain ⟨e⟩ := nonempty_closedPart_openRestriction_iso F R U V
  exact isZero_openRestriction_iff.1 (((closedPart F R (U.restrict V) true).map_isZero
    (isZero_openRestriction_iff.2 hK)).of_iso (e.app K)) n

/-- **Maps between complexes in different degrees.** A map is zero, if every nonempty closed
substack has an open part where the restriction of the source lies in smaller degrees than the
sections of the target with support. -/
theorem eq_zero_of_forall_closedPart (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    {X Y : Plus (Charts.WeilSheaf S F R)}
    (h : ∀ U : OpenPart S, U.1 ≠ ⊤ → ∃ (V : OpenPart S) (e : ℤ), ¬ V.1 ≤ U.1 ∧
      (∀ j > e, IsZero ((closedCohomology F R U V false j).obj X)) ∧
      ∀ j ≤ e, IsZero ((closedCohomology F R U V true j).obj Y)) (f : X ⟶ Y) : f = 0 := by
  choose τ η hτ using exists_isLocalisation_closedPart (S := S) (F := F) (R := R)
  obtain ⟨O, -, hO⟩ := OpenPart.exists_union (∅ : Set (OpenPart S))
  have h₀ {U : OpenPart S} {K : Plus (Charts.WeilSheaf S F R)}
      (hK : ∀ n, IsZero ((Charts.restriction F R U).obj ((Plus.homologyFunctor _ n).obj K))) :
      IsZero ((extension F R U false).obj K) :=
    (isZero_extension_iff (Charts.extensionByZeroAdjunction F R U)
      (Charts.restrictionAdjunction F R U) K).2 hK
  have h₁ (U : OpenPart S) (K : Plus (Charts.WeilSheaf S F R)) (n : ℤ) :
      IsZero ((Charts.restriction F R U).obj
        ((Plus.homologyFunctor _ n).obj ((closedPart F R U true).obj K))) :=
    (isZero_extension_true_iff _).1 ((hτ U).2.2 K) n
  refine eq_zero_of_wellFounded hS (G := fun U ↦ extension F R U false) (A := fun U ↦
    closedPart F R U true) (τ := τ) (fun U X Y f hf ↦ ?_) ⟨O, h₀ fun n ↦
      isZero_restriction_of_cover hO fun U hU ↦ hU.elim⟩ (fun U g ↦ ?_) f
  · obtain ⟨-, ⟨e⟩, -⟩ := nonempty_openExtension_comp_iso (Charts.extensionByZeroAdjunction F R U)
      (Charts.restrictionAdjunction F R U)
    exact exists_factor_of_isLocalisation (hτ U) e hf
  · by_cases hT : U.1 = ⊤
    · refine .inl (((WebsterWilliamson.isZero_iff_homology _).2 fun n ↦
        (IsZero.iff_id_eq_zero _).2 ?_).eq_of_tgt _ _)
      ext p x
      exact ((isZero_restriction_iff_subsingleton _).1 (h₁ U Y n) p.unop
        (show p.unop.point ∈ U.1 _ from hT ▸ trivial)).elim _ _
    obtain ⟨V, e, hV, hX, hY⟩ := h U hT
    obtain ⟨W, hW, hW'⟩ := OpenPart.exists_union {U, V}
    refine .inr ⟨V, W, lt_of_le_not_ge (hW U (.inl rfl)) fun h ↦
      hV ((hW V (.inr rfl)).trans h), h₀ fun n ↦ ?_, extension_map_eq_zero hX hY g⟩
    refine isZero_restriction_of_cover (T := {U, V}) hW' ?_
    rintro _ (rfl | rfl)
    · exact isZero_restriction_closedPart (h₁ _ Y) n
    · exact h₁ _ _ n

end FurtherNotions.WebsterWilliamson

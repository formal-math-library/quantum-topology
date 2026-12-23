import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedClassMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocusExtensions

/-!
# Classes on closed substacks of open substacks

Two open substacks `U` and `V` cover a quotient stack. The cohomology of the constant sheaf on the
complement of `V` does not change under the restriction to `U`.

## Main results

* `WebsterWilliamson.QuotientStack.bijective_closedPull_inclusion`: the cohomology.
* `FurtherNotions.WebsterWilliamson.injective_classPull_inclusion`: the classes as maps.
-/

open CategoryTheory DerivedCategory Abelian Limits WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace StatementNotions.EtaleCohomology

/-- If an exact functor is bijective on extensions, then also after an isomorphism. -/
theorem bijective_extPush_of_isIso {A B : Type*} [Category* A] [Abelian A] [HasExt.{w} A]
    [Category* B] [Abelian B] [HasExt.{w} B] (R : Type*) [CommRing R] [Linear R A] [Linear R B]
    {X Z : A} {X' Z' : B} {V : A ⥤ B} [V.Additive] [V.Linear R] [PreservesFiniteLimits V]
    [PreservesFiniteColimits V] (e : V.obj X ≅ X') {r : V.obj Z ⟶ Z'} [IsIso r] {n : ℕ}
    (h : Function.Bijective (V.mapExtAddHom X Z n)) : Function.Bijective (extPush R e r n) :=
  (bijective_extPush_iff R e r).2 ((bijective_comp_mk₀ _ n r).comp h)

end StatementNotions.EtaleCohomology

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {U V : OpenPart S}
  (hUV : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ U.1 L ∨ x ∈ V.1 L)

namespace WebsterWilliamson.QuotientStack

open Charts Chart FurtherNotions.WebsterWilliamson

omit [NeZero (ℓ : k)] in
/-- The quotient of a sheaf on the complement of an open part vanishes on the open part. -/
theorem isZero_inverseImage_inclusion {R : Type} [CommRing R] {X Y : WeilSheaf S F R} {s : X ⟶ Y}
    (hs : IsOpenQuotient (openSubstack_of_hom F V) s) :
    IsZero ((inverseImage V.isSmooth_inclusion R).obj Y) := by
  have := hs.epi
  have := (inverseImage (F := F) V.isSmooth_inclusion R).map_epi s
  refine IsZero.of_epi_eq_zero ((inverseImage V.isSmooth_inclusion R).map s)
    (ObjectProperty.hom_ext _ ?_)
  ext q x
  exact hs.app_eq_zero (q := (chartMap V.isSmooth_inclusion).obj q.unop) q.unop.point.2 x

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

include hUV in
/-- The cohomology of the constant sheaf on the complement of `V` does not change under the
restriction to `U`, if `U` and `V` cover the quotient stack. -/
theorem bijective_closedPull_inclusion (b : ℤ) (n : ℕ) : Function.Bijective
    (closedPull F ℓ U.isSmooth_inclusion (respectsClosed_openPreimage U.inclusion V) b n) := by
  have h₁ := isOpenQuotient_toClosedPart (openSubstack_of_hom F V) (constantSheaf F ℓ ∅ b)
  have h₂ : IsIso (closedMap F ℓ U.isSmooth_inclusion b
      (respectsClosed_openPreimage U.inclusion V)) := by
    obtain ⟨e, he⟩ := (h₁.inverseImage U.isSmooth_inclusion).exists_iso
      (IsOpenQuotient.iso_comp (constantIso F U.isSmooth_inclusion ℓ b).hom
        (isOpenQuotient_toClosedPart (openSubstack_of_hom F (openPreimage U.inclusion V)) _))
    have := h₁.epi
    have := (inverseImage (F := F) U.isSmooth_inclusion ℤ_[ℓ]).map_epi (toClosedTwist F ℓ V b)
    rw [(cancel_epi _).1 ((map_toClosedTwist ..).trans he.symm)]
    infer_instance
  have key (q : Chart S F) (hq : openSubstack F U q ∨ openSubstack F V q) :
      q.point ∈ Set.range (U.inclusion.onPoints (A := q.ring)) ∨
        q.point ∈ Set.range (V.inclusion.onPoints (A := q.ring)) :=
    hq.imp (fun h ↦ ⟨⟨_, h⟩, rfl⟩) fun h ↦ ⟨⟨_, h⟩, rfl⟩
  have h₃ : Function.Bijective ((inverseImage U.isSmooth_inclusion ℤ_[ℓ]).mapExtAddHom
      (regularSheaf S F ℓ) (closedTwist F ℓ V b) n) := by
    refine bijective_mapExtAddHom_of_isZero U.isSmooth_inclusion
      (fun _ _ _ ↦ Function.bijective_id) (fun _ _ _ ↦ Subtype.val_injective) V.isSmooth_inclusion
      (fun _ _ _ ↦ Function.bijective_id) (fun _ _ _ ↦ Subtype.val_injective) (fun q P ↦ ?_)
      (isZero_inverseImage_inclusion h₁) _ n
    obtain h | h := hUV _ (q.residuePoint P)
    · obtain ⟨q', f, hf, hP, h⟩ := U.exists_isEtale h
      exact ⟨q', f, hf, hP, key q' (.inl h)⟩
    · obtain ⟨q', f, hf, hP, h⟩ := V.exists_isEtale h
      exact ⟨q', f, hf, hP, key q' (.inr h)⟩
  exact bijective_extPush_of_isIso ℤ_[ℓ] (regularIso F U.isSmooth_inclusion ℓ) h₃

end WebsterWilliamson.QuotientStack

namespace FurtherNotions.WebsterWilliamson

include hUV in
/-- A class on the complement of an open substack `V` is determined by its restriction to an open
substack `U`, if the two cover the stack. -/
theorem injective_classPull_inclusion (s b : ℤ) :
    Function.Injective fun x : regularShift F ℓ S s ⟶
        (Charts.closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ S b) ↦
      classPull U.isSmooth_inclusion (mapClosed (U := openPreimage U.inclusion V)
          U.isSmooth_inclusion (respectsClosed_openPreimage _ _)
            (twistIso (constantIso F U.isSmooth_inclusion ℓ) b).hom) x := by
  have (S : QuotientStack k) : HasExt.{1} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :=
    HasExt.standard _
  by_cases h : 2 * b < s
  · exact fun x y _ ↦ (eq_zero_of_lt V h x).trans (eq_zero_of_lt V h y).symm
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (not_lt.1 h))
  have hs : s + n = 2 * b := by lia
  refine (Function.Injective.of_comp_iff' _ (closedClass hs V).bijective).1 ?_
  exact (congrArg Function.Injective (funext fun x ↦ closedClass_closedPull hs
    @U.isSmooth_inclusion (respectsClosed_openPreimage U.inclusion V) x)).mp
      ((closedClass hs _).injective.comp (bijective_closedPull_inclusion hUV b n).1)

end FurtherNotions.WebsterWilliamson

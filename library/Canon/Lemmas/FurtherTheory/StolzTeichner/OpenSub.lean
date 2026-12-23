import Canon.Lemmas.FurtherTheory.StolzTeichner.Bump
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIso
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneDomain

/-!
# Morphisms to and from open subsets

## Main definitions

* `FurtherTheory.CSManifold.incl M U`: the inclusion of an open subset.
* `FurtherTheory.CSManifold.Hom.lift f h`: a morphism with values in an open subset, as a morphism
  to this subset.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {L M N T : CSManifold.{u}}

theorem Hom.restrict_pullback (f : Hom T M) {V V' : Opens M.space} (h : V ≤ V') {W : Opens T.space}
    (hW : W ≤ Opens.comap f.toContinuousMap V) (a : M.functions V') :
    T.restrict hW (f.pullback V (M.restrict h a)) =
      T.restrict (hW.trans (OrderHomClass.mono (Opens.comap f.toContinuousMap) h))
        (f.pullback V' a) := by
  rw [f.pullback_restrict, T.restrict_restrict]

/-- The inclusion of an open subset. -/
def incl (M : CSManifold.{u}) (U : Opens M.space) : Hom (M.sub U) M where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  pullback V := M.restrict (image_subset_iff.2 subset_rfl :
    subImage (Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ V) ≤ V)
  pullback_restrict _ _ := (M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _).symm

/-- A morphism with values in an open subset, as a morphism to this subset. -/
def Hom.lift (f : Hom T M) {U : Opens M.space} (h : ∀ t, f t ∈ U) : Hom T (M.sub U) where
  toContinuousMap := ⟨fun t => ⟨f t, h t⟩, f.toContinuousMap.continuous.subtype_mk h⟩
  pullback V := (T.restrict (show Opens.comap ⟨fun t => (⟨f t, h t⟩ : U),
      f.toContinuousMap.continuous.subtype_mk h⟩ V ≤ Opens.comap f.toContinuousMap (subImage V) from
    fun t ht => ⟨⟨f t, h t⟩, ht, rfl⟩)).comp (f.pullback (subImage V))
  pullback_restrict {V V'} hV a := by
    refine (congrArg (T.restrict _) (f.pullback_restrict (subImage_mono hV) a)).trans ?_
    exact (T.restrict_restrict _ _ _).trans (T.restrict_restrict _ _ _).symm

theorem incl_comp_lift (f : Hom T M) {U : Opens M.space} (h : ∀ t, f t ∈ U) :
    (M.incl U).comp (f.lift h) = f := Hom.ext_onGlobal fun a =>
  (T.restrict_restrict _ _ _).trans (f.restrict_pullback _ _ a)

/-- A morphism to an open subset is determined by its composite with the inclusion. -/
theorem incl_comp_injective {U : Opens M.space} {f g : Hom T (M.sub U)}
    (h : (M.incl U).comp f = (M.incl U).comp g) : f = g := Hom.ext_onGlobal fun a => by
  have hm : ∀ (f : Hom T (M.sub U)) t, (M.incl U).comp f t ∈ subImage (⊤ : Opens U) :=
    fun f t => ⟨f t, trivial, rfl⟩
  have e : ∀ f : Hom T (M.sub U), ((M.incl U).comp f).onOpen _ (hm f) a = f.onGlobal a :=
    fun f => f.restrict_pullback (V := Opens.comap (M.incl U).toContinuousMap (subImage ⊤))
      (V' := ⊤) le_top (fun t _ => ⟨f t, trivial, rfl⟩) a
  have key : ∀ (k k' : Hom T M) (hk : ∀ t, k t ∈ subImage (⊤ : Opens U))
      (hk' : ∀ t, k' t ∈ subImage (⊤ : Opens U)), k = k' → k.onOpen _ hk a = k'.onOpen _ hk' a := by
    rintro k _ hk hk' rfl
    rfl
  exact (e f).symm.trans ((key _ _ _ _ h).trans (e g))

end FurtherTheory.CSManifold

end

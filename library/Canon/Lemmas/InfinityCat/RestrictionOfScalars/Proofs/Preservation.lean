import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.InfinityCat.LeftModules
import Canon.InfinityCat.PreservesLimits
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.ConservativeReflection
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# Restriction of scalars preserves limits and colimits

A map `G` into a quasicategory `C` preserves small limits (colimits) as soon as `C` has them and a
conservative map `U` out of `C` preserves them, as does a map equivalent to `G ≫ U`.  The limit
half is the colimit half in the opposites.  For a restriction of scalars these hypotheses are
those on the two forgetful maps (Lurie, *Higher algebra*, Corollary 4.2.3.3).

## Main results

* `InfinityCat.preservesSmallColimits_of_isConservative`
* `InfinityCat.preservesSmallLimits_of_isConservative`
* `InfinityCat.IsRestrictionOfScalars.areNaturallyEquivalent_forget`
* `InfinityCat.IsRestrictionOfScalars.preservesSmallLimits_and_preservesSmallColimits`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K B C M : SSet.{u}}

/-- A cocone is carried to a colimit cocone by `G` when a conservative map `U` after it does so up
to equivalence and the diagram has a colimit that `U` preserves. -/
theorem isColimitCocone_comp_of_isConservative [Quasicategory C] [Quasicategory M]
    {G : B ⟶ C} {U : C ⟶ M} {V : B ⟶ M} (hV : AreNaturallyEquivalent (G ≫ U) V)
    (hU : IsConservative U) {h : K ⊗ Δ[1] ⟶ B} {x : B _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hVh : IsColimitCocone (h ≫ V) (V.app _ x)) {k : K ⊗ Δ[1] ⟶ C} {z : C _⦋0⦌}
    (hk₀ : ι₀ ≫ k = ι₀ ≫ h ≫ G) (hk : IsColimitCocone k z)
    (hkU : IsColimitCocone (k ≫ U) (U.app _ z)) :
    IsColimitCocone (h ≫ G) (G.app _ x) := by
  refine hk.of_comp_of_reflects (fun e => hU e) hkU hk₀.symm ?_ ?_
  · rw [← Category.assoc, hx, const_comp]
  · rw [Category.assoc, ← NatTrans.comp_app_apply]
    exact (isColimitCocone_comp_iff_of_areNaturallyEquivalent hV hx).2 hVh

/-- A map followed by a conservative one preserves small colimits if that one does and the
composite does up to equivalence, the target having small colimits. -/
theorem preservesSmallColimits_of_isConservative [Quasicategory B] [Quasicategory C]
    [Quasicategory M] {G : B ⟶ C} {U : C ⟶ M} {V : B ⟶ M}
    (hV : AreNaturallyEquivalent (G ≫ U) V) (hU : IsConservative U)
    (hVp : PreservesSmallColimits.{w} V) (hUp : PreservesSmallColimits.{w} U)
    (hC : HasSmallColimits.{w} C) : PreservesSmallColimits.{w} G := by
  rw [preservesSmallColimits_iff] at hVp hUp ⊢
  intro K hK h x hh
  obtain ⟨k, z, hk₀, hk⟩ := hasColimitsOfShape_of_isCocomplete hC hK (ι₀ ≫ h ≫ G)
  exact isColimitCocone_comp_of_isConservative hV hU hh.1 (hVp K hK h x hh) hk₀ hk
    (hUp K hK k z hk)

/-- A map carries a cone to a limit cone exactly when its opposite carries the matching cocone to
a colimit cocone. -/
theorem mapsToLimit_iff_mapsToColimit_op {X Y : SSet.{u}} (F : X ⟶ Y) {p : K ⟶ X}
    (c : (coneSpace p) _⦋0⦌) :
    MapsToLimit F c ↔ MapsToColimit (opFunctor.map F)
      ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) := by
  rw [mapsToLimit_iff_isLimitCone_coneSpaceMap, isLimitCone_iff_isColimitCocone_coneOpIso]
  constructor
  · intro h
    obtain ⟨d', ha, hl, hd⟩ := LeftExactCone.exists_cocone_of_eq K.op (opFunctor.map_comp p F)
      ((coneOpIso K (p ≫ F)).hom.app _ (opObjEquiv.symm ((coneSpaceMap F p).app _ c)))
    exact ⟨d', ha.trans (LeftExactCone.coconeApex_coneOpIso_coneSpaceMap F K p c),
      hl.trans (LeftExactCone.coconeLegs_coneOpIso_coneSpaceMap F K p c), hd h⟩
  · rintro ⟨d', ha, hl, hd⟩
    exact isColimitCocone_of_eq K.op (opFunctor.map_comp p F)
      ((LeftExactCone.coconeApex_coneOpIso_coneSpaceMap F K p c).trans ha.symm)
      ((LeftExactCone.coconeLegs_coneOpIso_coneSpaceMap F K p c).trans hl.symm) hd

/-- A map followed by a conservative one preserves small limits if that one does and the
composite does up to equivalence, the target having small limits. -/
theorem preservesSmallLimits_of_isConservative [Quasicategory B] [Quasicategory C]
    [Quasicategory M] {G : B ⟶ C} {U : C ⟶ M} {V : B ⟶ M}
    (hV : AreNaturallyEquivalent (G ≫ U) V) (hU : IsConservative U)
    (hVp : PreservesSmallLimits.{w} V) (hUp : PreservesSmallLimits.{w} U)
    (hC : HasSmallLimits.{w} C) : PreservesSmallLimits.{w} G := by
  intro K hK p c hc
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory M.op := JoyalHorn.quasicategory_op
  obtain ⟨c₁, hc₁⟩ := hC K hK (p ≫ G)
  let d := (coneOpIso K p).hom.app _ (opObjEquiv.symm c)
  let d₁ := (coneOpIso K (p ≫ G)).hom.app _ (opObjEquiv.symm c₁)
  have hVd := (mapsToLimit_iff_mapsToColimit_op V c).1 (hVp K hK p c hc)
  have hUd₁ := (mapsToLimit_iff_mapsToColimit_op U c₁).1 (hUp K hK _ c₁ hc₁)
  have hd₁ : SSet.IsColimitCocone d₁ :=
    (isLimitCone_iff_isColimitCocone_coneOpIso K _ c₁).1 hc₁
  refine (mapsToLimit_iff_mapsToColimit_op G c).2 ((mapsToColimit_iff_isColimitCocone _ d).2 ?_)
  have hV' : AreNaturallyEquivalent (opFunctor.map G ≫ opFunctor.map U) (opFunctor.map V) := by
    rw [← Functor.map_comp]
    exact hV.op.symm_of_quasicategory
  refine isColimitCocone_comp_of_isConservative hV' hU.op (ι₁_coconeCylinder d)
    ((mapsToColimit_iff_isColimitCocone _ d).1 hVd) ?_ (isColimitCocone_of_sset hd₁)
    ((mapsToColimit_iff_isColimitCocone _ d₁).1 hUd₁)
  rw [← Category.assoc, ι₀_coconeCylinder, ι₀_coconeCylinder, ← Functor.map_comp]

section LeftModules

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {a b : (algebraObjects p) _⦋0⦌} {f : Edge a b}
  {G : leftModulesOver p r b ⟶ leftModulesOver p r a}

/-- Restriction of scalars does not change underlying objects, up to equivalence. -/
theorem IsRestrictionOfScalars.areNaturallyEquivalent_forget (hG : IsRestrictionOfScalars f G) :
    AreNaturallyEquivalent (G ≫ leftModulesForget p r a) (leftModulesForget p r b) := by
  obtain ⟨h, -, h₀, h₁, hi⟩ := hG
  refine ⟨h ≫ leftModulesUnderlyingMap p r, ?_, ?_, hi⟩
  · rw [reassoc_of% h₀]; rfl
  · rw [reassoc_of% h₁]; rfl

/-- Restriction of scalars preserves small limits and colimits when the forgetful maps do, the
one of its target is conservative and its target has small limits and colimits. -/
theorem IsRestrictionOfScalars.preservesSmallLimits_and_preservesSmallColimits
    (hG : IsRestrictionOfScalars f G) [Quasicategory (leftModulesOver p r a)]
    [Quasicategory (leftModulesOver p r b)] [Quasicategory (tensoredUnderlying p r : SSet.{u})]
    (hU : IsConservative (leftModulesForget p r a))
    (ha : PreservesSmallLimits.{w} (leftModulesForget p r a))
    (ha' : PreservesSmallColimits.{w} (leftModulesForget p r a))
    (hb : PreservesSmallLimits.{w} (leftModulesForget p r b))
    (hb' : PreservesSmallColimits.{w} (leftModulesForget p r b))
    (hlim : HasSmallLimits.{w} (leftModulesOver p r a))
    (hcolim : HasSmallColimits.{w} (leftModulesOver p r a)) :
    PreservesSmallLimits.{w} G ∧ PreservesSmallColimits.{w} G :=
  ⟨preservesSmallLimits_of_isConservative hG.areNaturallyEquivalent_forget hU hb ha hlim,
    preservesSmallColimits_of_isConservative hG.areNaturallyEquivalent_forget hU hb' ha' hcolim⟩

end LeftModules

end InfinityCat

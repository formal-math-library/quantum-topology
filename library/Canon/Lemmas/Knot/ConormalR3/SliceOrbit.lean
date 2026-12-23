/-
The universal cover of the complement of a subset gives a free orbit for the slices.
-/
import Canon.Lemmas.Knot.ConormalR3.FreeOrbit
import Canon.Lemmas.Knot.ConormalR3.SliceGerms
import Canon.Lemmas.Topology.SectionSheaf.CoverMap

/-!
# The group of the complement acts on the slices

Let a class of objects on a space-time have a slice that is locally constant off a closed subset.
The sections of its objects over the open set of comparison are represented by the lift of the sheaf
of the universal cover of the complement, on which the fundamental group acts.

## Main results

* `TopCat.Sheaf.Microlocal.IsSlice.exists_isFreeOrbit`
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology Opposite MicrolocalSheaf

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} (ZMod 2)) X)]
  {M Y : TopCat.{0}}

/-- The objects with cohomology over an open set in degree zero. -/
def degreeZero (A : ObjectProperty (SheafDerived (ZMod 2) Y)) (W : Opens Y) :
    ObjectProperty (SheafDerived (ZMod 2) Y) := fun F =>
  A F ∧ ∀ i ≠ 0, IsZero ((sectionHomology (ZMod 2) W i).obj F)

/-- An object with a sheaf as a slice has cohomology over the set of comparison in degree zero. -/
theorem IsSlice.degreeZero_of_iso {A : ObjectProperty (SheafDerived (ZMod 2) Y)} {W : Opens Y}
    {f : M ⟶ Y} {C : ObjectProperty (SheafDerived (ZMod 2) M)} {m : M} (h : IsSlice A W f C m)
    {G : SheafDerived (ZMod 2) Y} (hG : A G) {E : TopCat.Sheaf (ModuleCat.{0} (ZMod 2)) M}
    (ι : (derivedPullback (ZMod 2) f).obj G ≅ (DerivedCategory.singleFunctor _ 0).obj E) :
    degreeZero A W G := by
  refine ⟨hG, fun i hi => ?_⟩
  have := (ConcreteCategory.isIso_iff_bijective _).2 (h.bijective_sliceGerm hG i)
  exact ((moduleStalk (ZMod 2) m).map_isZero
    (DerivedCategory.isZero_homologyFunctor_singleFunctor _ hi)).of_iso
      (asIso ((sliceGerm f m W h.mem i).app G) ≪≫ (stalkHomology (ZMod 2) m i).mapIso ι)

variable [HasDerivedCategory.{w'} (ModuleCat.{0} (ZMod 2))] {K : Set M} {Z : Type}
  [TopologicalSpace Z] {p : Z → ↥Kᶜ}

/-- The sheaf of the universal cover of the complement lifts to an object on the space-time which
represents the sections over `W`, the fundamental group of the complement acts on it, and the orbit
of the element that represents is a basis.  The action is given by monodromy on the slices. -/
theorem IsSlice.exists_isFreeOrbit [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    [LocallyConnectedSpace M] (hK : IsClosed K) (hp : IsCoveringMap p)
    (hc : _root_.IsPreconnected Kᶜ) {m : ↥Kᶜ} (z₀ : p ⁻¹' {m})
    {A : ObjectProperty (SheafDerived (ZMod 2) Y)} {W : Opens Y} {f : M ⟶ Y}
    {C : ObjectProperty (SheafDerived (ZMod 2) M)} (h : IsSlice A W f C m.1)
    (hC : IsStratifiedClass K C) :
    ∃ (U : SheafDerived (ZMod 2) Y) (e : (sectionHomology (ZMod 2) W 0).obj U)
      (d : FundamentalGroup ↥Kᶜ m → (U ⟶ U)),
      IsFreeOrbit (sectionHomology (ZMod 2) W 0) (degreeZero A W) e d ∧
      ∀ (F : SheafDerived (ZMod 2) Y) (φ : U ⟶ F),
        ∃ ψ : sectionSheaf (ZMod 2) (coverMap hp) ⟶
          (DerivedCategory.homologyFunctor _ 0).obj ((derivedPullback (ZMod 2) f).obj F),
        ∀ g, (sliceGerm f m.1 W h.mem 0).app F
            ((sectionHomology (ZMod 2) W 0).map (d g ≫ φ) e) =
          (moduleStalk (ZMod 2) m.1).map ψ
            (sectionGerm (isLocalHomeomorph_coverMap hK hp) m.1
              (coverFibre hp (hp.monodromy g z₀))) := by
  have hq := isLocalHomeomorph_coverMap hK hp
  let pt (g : FundamentalGroup ↥Kᶜ m) := sectionGerm (k := ZMod 2) hq m.1
    (coverFibre hp (hp.monodromy g z₀))
  obtain ⟨U, hU, ⟨ι⟩⟩ := h.isEquivalenceOn.exists_obj _ (hC.extend _
    (isLocallyConstantOn_coverMap (k := ZMod 2) hK hp) fun x => isZero_stalk_coverMap hK hp)
  let β {F : SheafDerived (ZMod 2) Y} (φ : U ⟶ F) :=
    toHomology (ι.inv ≫ (derivedPullback (ZMod 2) f).map φ)
  -- the element that represents
  obtain ⟨e, he⟩ := (h.bijective_sliceGerm hU 0).2
    ((moduleStalk (ZMod 2) m.1).map (β (𝟙 U)) (pt 1))
  have key {F : SheafDerived (ZMod 2) Y} (φ : U ⟶ F) :
      (sliceGerm f m.1 W h.mem 0).app F ((sectionHomology (ZMod 2) W 0).map φ e) =
        (moduleStalk (ZMod 2) m.1).map (β φ) (pt 1) := by
    have h1 : β φ = β (𝟙 U) ≫ (DerivedCategory.homologyFunctor _ 0).map
        ((derivedPullback (ZMod 2) f).map φ) := by
      simp [β, ← toHomology_comp]
    refine (ConcreteCategory.congr_hom ((sliceGerm f m.1 W h.mem 0).naturality φ) e).trans ?_
    rw [h1, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, he]
    rfl
  -- the covering transformations
  choose δ hδ using exists_deck_hom (k := ZMod 2) hK hp z₀
  have hd (g : FundamentalGroup ↥Kᶜ m) : ∃ d : U ⟶ U, (derivedPullback (ZMod 2) f).map d =
      ι.hom ≫ (DerivedCategory.singleFunctor _ 0).map (δ g) ≫ ι.inv :=
    (h.isEquivalenceOn.isHomBijective U U hU hU).map_bijective.2 _
  choose d hd using hd
  have act {F : SheafDerived (ZMod 2) Y} (φ : U ⟶ F) (g h : FundamentalGroup ↥Kᶜ m) :
      (moduleStalk (ZMod 2) m.1).map (β (d g ≫ φ)) (pt h) =
        (moduleStalk (ZMod 2) m.1).map (β φ) (pt (h * g)) := by
    have h1 : β (d g ≫ φ) = δ g ≫ β φ := by
      simp [β, hd, toHomology_map_comp]
    rw [h1, Functor.map_comp, ConcreteCategory.comp_apply]
    exact congrArg _ (hδ g h)
  have rep (F : SheafDerived (ZMod 2) Y) (hF : degreeZero A W F) :
      Function.Bijective fun φ : U ⟶ F => (sectionHomology (ZMod 2) W 0).map φ e := by
    have hF' := h.isEquivalenceOn.mapsTo F hF.1
    have hz (i : ℤ) (hi : i ≠ 0) (x : M) (hx : x ∈ Kᶜ) : IsZero
        ((stalkHomology (ZMod 2) x i).obj ((derivedPullback (ZMod 2) f).obj F)) := by
      obtain ⟨e⟩ := (hC.isLocallyConstantOn _ hF' i).nonempty_stalk_iso hc hx m.2
      have := (ConcreteCategory.isIso_iff_bijective _).2 (h.bijective_sliceGerm hF.1 i)
      exact (hF.2 i hi).of_iso (e ≪≫ (asIso ((sliceGerm f m.1 W h.mem i).app F)).symm)
    refine (Function.Bijective.of_comp_iff' (h.bijective_sliceGerm hF.1 0) _).1 ?_
    have h1 := bijective_coverMap_hom (k := ZMod 2) hK hp (hC.isLocallyConstantOn _ hF' 0)
      (hp.monodromy (1 : FundamentalGroup ↥Kᶜ m) z₀)
    have h2 := bijective_toHomology (U := ⟨Kᶜ, hK.isOpen_compl⟩)
      (A := sectionSheaf (ZMod 2) (coverMap hp)) (F := (derivedPullback (ZMod 2) f).obj F)
      (fun x hx => isZero_stalk_coverMap hK hp (not_not.1 hx)) fun x hx i hi => hz i hi x hx
    have h3 := (h.isEquivalenceOn.isHomBijective U F hU hF.1).map_bijective
    have h4 : Function.Bijective fun φ : U ⟶ F => (moduleStalk (ZMod 2) m.1).map (β φ) (pt 1) :=
      h1.comp (h2.comp (ι.homFromEquiv.bijective.comp h3))
    exact (funext key : _ ∘ _ = _) ▸ h4
  have hU₀ : degreeZero A W U := h.degreeZero_of_iso hU ι
  have one (g : FundamentalGroup ↥Kᶜ m) : (sliceGerm f m.1 W h.mem 0).app U
      ((sectionHomology (ZMod 2) W 0).map (d g) e) =
        (moduleStalk (ZMod 2) m.1).map (β (𝟙 U)) (pt g) := by
    have h1 := act (𝟙 U) g 1
    rw [Category.comp_id, one_mul] at h1
    exact (key _).trans h1
  have inj {φ ψ : U ⟶ U}
      (h' : (moduleStalk (ZMod 2) m.1).map (β φ) (pt 1) =
        (moduleStalk (ZMod 2) m.1).map (β ψ) (pt 1)) : φ = ψ :=
    (rep U hU₀).1 ((h.bijective_sliceGerm hU 0).1 ((key φ).trans (h'.trans (key ψ).symm)))
  refine ⟨U, e, d, ⟨hU₀, rep, ?_, ?_, ?_⟩, fun F φ => ⟨β φ, fun g => ?_⟩⟩
  · have h1 : Function.Bijective ((moduleStalk (ZMod 2) m.1).map (β (𝟙 U))).hom := by
      have : IsIso (β (𝟙 U)) := by
        simp only [β, CategoryTheory.Functor.map_id, Category.comp_id, toHomology]
        infer_instance
      exact ConcreteCategory.bijective_of_isIso _
    have h2 := bijective_linearCombination_comp (bijective_sectionGerm (k := ZMod 2) hq m.1)
      ((bijective_coverFibre hp m).comp (hp.monodromy_bijective_of_simplyConnected z₀))
    have h3 (a : FundamentalGroup ↥Kᶜ m →₀ ZMod 2) :
        (sliceGerm f m.1 W h.mem 0).app U (Finsupp.linearCombination (ZMod 2)
          (fun g => (sectionHomology (ZMod 2) W 0).map (d g) e) a) =
        (moduleStalk (ZMod 2) m.1).map (β (𝟙 U)) (Finsupp.linearCombination (ZMod 2) pt a) :=
      ((Finsupp.apply_linearCombination _ ((sliceGerm f m.1 W h.mem 0).app U).hom _ a).trans
        (congrArg (fun v => Finsupp.linearCombination (ZMod 2) v a) (funext one))).trans
        (Finsupp.apply_linearCombination _ ((moduleStalk (ZMod 2) m.1).map (β (𝟙 U))).hom _ a).symm
    refine (Function.Bijective.of_comp_iff' (h.bijective_sliceGerm hU 0) _).1 ?_
    exact (funext h3 : _ ∘ _ = _ ∘ _) ▸ h1.comp h2
  · exact inj (by
      have h1 := act (𝟙 U) 1 1
      rwa [Category.comp_id, one_mul] at h1)
  · intro g g'
    have h1 := act (𝟙 U) (g * g') 1
    have h2 := act (𝟙 U) g' g
    rw [Category.comp_id] at h1 h2
    refine inj (h1.trans ?_)
    rw [act, one_mul, one_mul]
    exact h2.symm
  · refine (key _).trans ((act φ g 1).trans ?_)
    rw [one_mul]

end TopCat.Sheaf.Microlocal

end

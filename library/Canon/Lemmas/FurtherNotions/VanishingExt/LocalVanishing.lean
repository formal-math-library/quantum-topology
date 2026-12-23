/-
Vanishing of morphisms between objects of the derived category of sheaves, near a point.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.FibreProjection
import Canon.Lemmas.FurtherNotions.PerverseDescent.Morphisms
import Canon.Lemmas.FurtherNotions.VanishingExt.HomBelow

/-!
# Vanishing of morphisms near a point

Morphisms of negative degree between two objects of the derived category of sheaves vanish over all
open subsets if near every point they vanish after the inverse image along an open embedding.  Those
between objects with stalks in a closed subset vanish if their restrictions to it do.

## Main definitions

* `FurtherNotions.VanishingExt.Kills f L`: the composites of `f` with the morphisms to `L` are zero.
* `FurtherNotions.VanishingExt.derivedClosedCut R C`: the closed cut.
* `FurtherNotions.VanishingExt.derivedClosedCutMap C`: the map from the identity to the closed cut.

## Main results

* `FurtherNotions.VanishingExt.nonempty_iso_of_closedIncl`: objects with stalks in a closed subset are
  determined by their restriction to it.
* `FurtherNotions.VanishingExt.hasStalksIn_directImagePlus`: the stalks of a direct image.
* `FurtherNotions.VanishingExt.hasNoHomBelow_of_openEmbedding`: vanishing from open embeddings.
-/

universe w w' v₁ v₂ u u₁ u₂

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology TopCat.Sheaf.Microlocal
open FurtherNotions.PerverseDescent

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Maps that kill the morphisms to an object

A map `f : K' ⟶ K` kills the morphisms to `L` if every composite `K' ⟶ K ⟶ L` is zero.  For the
identity of `K` this says that there is no non-zero morphism from `K` to `L`; for a restriction it
says that these morphisms restrict to zero.  The property is transported along isomorphisms, fully
faithful functors and adjunctions. -/

section Category

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- The composites of `f` with the morphisms to `L` are zero. -/
def Kills {K' K : C} (f : K' ⟶ K) (L : C) : Prop :=
  ∀ h : K ⟶ L, f ≫ h = 0

variable {K K' K₁ K₁' L L' : C} {f : K' ⟶ K} {f₁ : K₁' ⟶ K₁}

/-- The identity kills the morphisms to `L` exactly if all these morphisms are zero. -/
theorem kills_id_iff : Kills (𝟙 K) L ↔ ∀ h : K ⟶ L, h = 0 :=
  forall_congr' fun h ↦ by rw [Category.id_comp]

/-- A map that factors through `f` kills what `f` does. -/
theorem Kills.of_eq (h : Kills f L) (a : K₁' ⟶ K') (b : K ⟶ K₁) (e : f₁ = a ≫ f ≫ b) :
    Kills f₁ L := fun g ↦ by
  rw [e, Category.assoc, Category.assoc, h, comp_zero]

/-- Isomorphic maps kill the same. -/
theorem kills_iff_of_square (a : K₁' ≅ K') (b : K₁ ≅ K) (e : f₁ ≫ b.hom = a.hom ≫ f) :
    Kills f₁ L ↔ Kills f L :=
  ⟨fun h ↦ h.of_eq a.inv b.hom (by rw [e, Iso.inv_hom_id_assoc]),
    fun h ↦ h.of_eq a.hom b.inv (by rw [← reassoc_of% e, Iso.hom_inv_id, Category.comp_id])⟩

/-- The morphisms to isomorphic objects are killed by the same maps. -/
theorem kills_congr (e : L ≅ L') : Kills f L ↔ Kills f L' :=
  ⟨fun h g ↦ by rw [← cancel_mono e.inv, Category.assoc, h, zero_comp],
    fun h g ↦ by rw [← cancel_mono e.hom, Category.assoc, h, zero_comp]⟩

/-- A fully faithful functor does not change whether a map kills the morphisms to an object. -/
theorem kills_map_iff (F : C ⥤ D) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms] :
    Kills (F.map f) (F.obj L) ↔ Kills f L := by
  refine ⟨fun h g ↦ F.map_injective ?_, fun h g ↦ ?_⟩
  · rw [F.map_comp, h, F.map_zero]
  · obtain ⟨g, rfl⟩ := F.map_surjective g
    rw [← F.map_comp, h, F.map_zero]

omit [HasZeroMorphisms C] in
/-- Naturally isomorphic functors give maps that kill the same. -/
theorem kills_natIso_iff {F G : C ⥤ D} (e : F ≅ G) (f : K' ⟶ K) (M : D) :
    Kills (F.map f) M ↔ Kills (G.map f) M :=
  kills_iff_of_square (e.app K') (e.app K) (e.hom.naturality f)

/-- A left adjoint applied to `f` kills the morphisms to `M` if `f` kills those to its right adjoint
at `M`. -/
theorem kills_adjunction_iff {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.PreservesZeroMorphisms]
    (f : K' ⟶ K) (M : D) : Kills (F.map f) M ↔ Kills f (G.obj M) := by
  have h0 : adj.homEquiv K' M 0 = 0 := by rw [adj.homEquiv_unit, G.map_zero, comp_zero]
  refine ⟨fun h g ↦ ?_, fun h g ↦ (adj.homEquiv K' M).injective ?_⟩
  · rw [← (adj.homEquiv K M).apply_symm_apply g, ← adj.homEquiv_naturality_left, h, h0]
  · rw [adj.homEquiv_naturality_left, h, h0]

end Category

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- Morphisms out of an object with stalks in an open subset do not see the other stalks of the
target. -/
theorem comp_bijective_plus {U : Opens X} {E K L : DPlus R X}
    (hE : HasStalksInPlus (U : Set X) E) (f : K ⟶ L)
    (hf : ∀ x ∈ U, IsIso ((stalkPlus R x).map f)) :
    Function.Bijective fun φ : E ⟶ K ↦ φ ≫ f := by
  have h := PerverseDescent.comp_bijective hE (DerivedCategory.Plus.ι.map f) hf
  refine ⟨fun φ ψ e ↦ DerivedCategory.Plus.ι.map_injective (h.1 ?_), fun g ↦ ?_⟩
  · simpa using congrArg DerivedCategory.Plus.ι.map e
  · obtain ⟨φ, hφ⟩ := h.2 (DerivedCategory.Plus.ι.map g)
    obtain ⟨φ, rfl⟩ := DerivedCategory.Plus.ι.map_surjective φ
    exact ⟨φ, DerivedCategory.Plus.ι.map_injective (by simpa using hφ)⟩

/-- Maps between objects with stalks in an open subset do not see the stalks of the target outside
it. -/
theorem kills_iff_of_stalk {U : Opens X} {K K' L L' : DPlus R X}
    (hK : HasStalksInPlus (U : Set X) K) (hK' : HasStalksInPlus (U : Set X) K') (f : K' ⟶ K)
    (c : L ⟶ L') (hc : ∀ x ∈ U, IsIso ((stalkPlus R x).map c)) : Kills f L ↔ Kills f L' := by
  refine ⟨fun h g ↦ ?_, fun h g ↦ (comp_bijective_plus hK' c hc).1 ?_⟩
  · obtain ⟨g, rfl⟩ := (comp_bijective_plus hK c hc).2 g
    change f ≫ g ≫ c = 0
    rw [← Category.assoc, h, zero_comp]
  · change (f ≫ g) ≫ c = 0 ≫ c
    rw [Category.assoc, h, zero_comp]

/-- Morphisms out of an object with stalks in an open subspace are those of the restrictions. -/
theorem inverseImagePlus_map_bijective {Z : TopCat.{u}} {j : Z ⟶ X} (hj : IsOpenEmbedding j)
    {K L : DPlus R X} (hK : HasStalksInPlus (Set.range j) K) :
    Function.Bijective ((inverseImagePlus R j).map : (K ⟶ L) → _) := by
  have h := derivedPullback_map_bijective hj (G := DerivedCategory.Plus.ι.obj L) hK
  refine ⟨fun φ ψ e ↦ DerivedCategory.Plus.ι.map_injective (h.1
    (congrArg DerivedCategory.Plus.ι.map e)), fun g ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := h.2 (DerivedCategory.Plus.ι.map g)
  obtain ⟨φ, rfl⟩ := DerivedCategory.Plus.ι.map_surjective φ
  exact ⟨φ, DerivedCategory.Plus.ι.map_injective hφ⟩

/-- A map between objects with stalks in an open subspace kills what its restriction does. -/
theorem kills_inverseImage_iff {Z : TopCat.{u}} {j : Z ⟶ X} (hj : IsOpenEmbedding j)
    {K K' : DPlus R X} (hK : HasStalksInPlus (Set.range j) K)
    (hK' : HasStalksInPlus (Set.range j) K') (f : K' ⟶ K) (L : DPlus R X) :
    Kills ((inverseImagePlus R j).map f) ((inverseImagePlus R j).obj L) ↔ Kills f L := by
  refine ⟨fun h g ↦ (inverseImagePlus_map_bijective hj hK').1 ?_, fun h g ↦ ?_⟩
  · rw [Functor.map_comp, h, Functor.map_zero]
  · obtain ⟨g, rfl⟩ := (inverseImagePlus_map_bijective hj hK).2 g
    rw [← Functor.map_comp, h, Functor.map_zero]

/-! ### Closed cuts

Restriction to a closed subset followed by direct image is an exact functor on sheaves of modules,
so it acts on their derived category. -/

variable (R) in
/-- The closed cut on the derived category. -/
abbrev derivedClosedCut (C : Closeds X) : SheafDerived R X ⥤ SheafDerived R X :=
  (cutClosed R C).mapDerivedCategory

variable (R) in
/-- The map from the identity to the closed cut. -/
def derivedClosedCutMap (C : Closeds X) : 𝟭 (SheafDerived R X) ⟶ derivedClosedCut R C :=
  Functor.mapDerivedId.inv ≫ NatTrans.mapDerived (cutClosedMap R C)

/-- A closed cut has stalks in the closed subset. -/
theorem hasStalksIn_derivedClosedCut (C : Closeds X) (K : SheafDerived R X) :
    HasStalksIn (C : Set X) ((derivedClosedCut R C).obj K) :=
  fun x hx => isZero_mapDerived_obj (moduleStalk R x)
    (fun G => isSupportedIn_cutClosed C G x hx) K

/-- On the closed subset, the map to the closed cut is invertible on stalks. -/
theorem isIso_stalk_derivedClosedCutMap (C : Closeds X) {x : X} (hx : x ∈ C)
    (K : SheafDerived R X) : IsIso ((derivedStalk R x).map ((derivedClosedCutMap R C).app K)) := by
  have := isIso_map_mapDerived (moduleStalk R x) (cutClosedMap R C)
    (fun G => isIso_stalk_cutClosedMap C hx G) K
  rw [derivedClosedCutMap, NatTrans.comp_app, Functor.map_comp]
  infer_instance

/-- An object with stalks in a closed subset is its own closed cut. -/
theorem isIso_derivedClosedCutMap (C : Closeds X) {K : SheafDerived R X}
    (h : HasStalksIn (C : Set X) K) : IsIso ((derivedClosedCutMap R C).app K) :=
  (isIso_iff_derivedStalk _).2 fun x => by
    by_cases hx : x ∈ C
    · exact isIso_stalk_derivedClosedCutMap C hx K
    · exact ⟨0, (h x hx).eq_of_src _ _, (hasStalksIn_derivedClosedCut C K x hx).eq_of_src _ _⟩

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- A closed cut has cohomology where the object has, above. -/
theorem isLE_derivedClosedCut (C : Closeds X) (K : SheafDerived R X) (a : ℤ) [K.IsLE a] :
    ((derivedClosedCut R C).obj K).IsLE a :=
  (DerivedCategory.isLE_iff _ a).2 fun i hi =>
    (Functor.map_isZero (cutClosed R C) (K.isZero_of_isLE a i hi)).of_iso
      (((cutClosed R C).mapDerivedHomologyIso i).app K)

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- A closed cut has cohomology where the object has, below. -/
theorem isGE_derivedClosedCut (C : Closeds X) (K : SheafDerived R X) (a : ℤ) [K.IsGE a] :
    ((derivedClosedCut R C).obj K).IsGE a :=
  (DerivedCategory.isGE_iff _ a).2 fun i hi =>
    (Functor.map_isZero (cutClosed R C) (K.isZero_of_isGE a i hi)).of_iso
      (((cutClosed R C).mapDerivedHomologyIso i).app K)

/-! ### Restrictions to a closed subset

Morphisms between objects whose stalks vanish outside a closed subset are determined by their
restrictions to it.  So vanishing of morphisms passes from closed cuts on the space to the
restrictions to the closed subset. -/

/-- **Morphisms between objects with stalks in a closed subset** come from their restrictions. -/
theorem derivedPullback_map_surjective (C : Closeds X) {K L : SheafDerived R X}
    (hL : HasStalksIn (C : Set X) L) :
    Function.Surjective ((derivedPullback R (closedIncl C)).map : (K ⟶ L) → _) := by
  let i := closedIncl C
  have hi := isClosedEmbedding_closedIncl C
  have := pushforward_preservesFiniteColimits (R := R) hi
  have : PreservesFiniteLimits (TopCat.Sheaf.pushforward (ModuleCat.{u} R) i) :=
    have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R)
      i).rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  have : (TopCat.Sheaf.pushforward (ModuleCat.{u} R) i).Additive :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) i).right_adjoint_additive
  let adj := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) i).mapDerived
  have hc : IsIso adj.counit := adj.isIso_counit_of_iso
    ((Functor.mapDerivedComp _ _).symm ≪≫
      haveI := isIso_inducingCounit (R := R) hi.isInducing
      NatIso.mapDerived (asIso (TopCat.Sheaf.pullbackPushforwardAdjunction
        (ModuleCat.{u} R) i).counit) ≪≫ Functor.mapDerivedId)
  have := adj.fullyFaithfulROfIsIsoCounit.full
  have := adj.fullyFaithfulROfIsIsoCounit.faithful
  have := isIso_derivedClosedCutMap C hL
  have hu : IsIso (adj.unit.app L) := adj.isIso_unit_app_of_iso
    (asIso ((derivedClosedCutMap R C).app L) ≪≫ (Functor.mapDerivedComp
      (TopCat.Sheaf.pullback (ModuleCat.{u} R) i)
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R) i)).app L)
  intro g
  refine ⟨(adj.homEquiv K _ g) ≫ inv (adj.unit.app L), (adj.homEquiv K _).injective ?_⟩
  rw [adj.homEquiv_unit, adj.unit_naturality, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **Vanishing of morphisms passes to a closed subset**: if there are no morphisms of degree `n`
between the closed cuts of `K` and `L` over the open subset `W`, then there are none between the
restrictions of `K` and `L` to the closed subset over the points of `W`. -/
theorem eq_zero_of_derivedClosedCut (C : Closeds X) {K L : SheafDerived R X} {W : Opens X} {n : ℤ}
    (h : ∀ f : (derivedCut R W).obj ((derivedClosedCut R C).obj K) ⟶
      ((derivedClosedCut R C).obj L)⟦n⟧, f = 0)
    (g : (derivedCut R ((Opens.map (closedIncl C)).obj W)).obj
      ((derivedPullback R (closedIncl C)).obj K) ⟶ ((derivedPullback R (closedIncl C)).obj L)⟦n⟧) :
    g = 0 := by
  let i := closedIncl C
  have hi (K : SheafDerived R X) :
      IsIso ((derivedPullback R i).map ((derivedClosedCutMap R C).app K)) :=
    (isIso_derivedPullback_map_iff _).2 fun x ↦ isIso_stalk_derivedClosedCutMap C x.2 K
  have := hi K
  have := hi L
  -- the cut of the restriction is the restriction of the cut
  obtain ⟨e, -⟩ := exists_iso_derivedCut (U := (Opens.map i).obj W)
    ((hasStalksIn_derivedCut W ((derivedClosedCut R C).obj K)).derivedPullback i)
    ((derivedPullback R i).map ((derivedCutMap R W).app _) ≫
      inv ((derivedPullback R i).map ((derivedClosedCutMap R C).app K))) fun x hx ↦ by
        have := (NatIso.isIso_map_iff (derivedPullbackStalkIso i x) _).2
          (isIso_stalk_derivedCutMap W hx ((derivedClosedCut R C).obj K))
        rw [Functor.map_comp]
        exact IsIso.comp_isIso' this inferInstance
  let u : ((derivedPullback R i).obj L)⟦n⟧ ≅
      (derivedPullback R i).obj (((derivedClosedCut R C).obj L)⟦n⟧) :=
    (shiftFunctor _ n).mapIso (asIso ((derivedPullback R i).map
      ((derivedClosedCutMap R C).app L))) ≪≫ (((derivedPullback R i).commShiftIso n).app _).symm
  obtain ⟨f, hf⟩ := derivedPullback_map_surjective C
    ((hasStalksIn_derivedClosedCut C L).shift n) (e.hom ≫ g ≫ u.hom)
  rw [← cancel_epi e.hom, ← cancel_mono u.hom, Category.assoc, ← hf, h f, Functor.map_zero,
    comp_zero, zero_comp]

/-- **Objects with stalks in a closed subset** are isomorphic if their restrictions to it are. -/
theorem nonempty_iso_of_closedIncl (C : Closeds X) {K L : SheafDerived R X}
    (hK : HasStalksIn (C : Set X) K) (hL : HasStalksIn (C : Set X) L)
    (e : (derivedPullback R (closedIncl C)).obj K ≅ (derivedPullback R (closedIncl C)).obj L) :
    Nonempty (K ≅ L) := by
  obtain ⟨f, hf⟩ := derivedPullback_map_surjective C hL e.hom
  have h : IsIso ((derivedPullback R (closedIncl C)).map f) := hf ▸ inferInstance
  have : IsIso f := (isIso_iff_derivedStalk f).2 fun x ↦ by
    by_cases hx : x ∈ C
    · exact (isIso_derivedPullback_map_iff f).1 h ⟨x, hx⟩
    · exact ⟨0, (hK x hx).eq_of_src _ _, (hL x hx).eq_of_src _ _⟩
  exact ⟨asIso f⟩

/-! ### Open embeddings -/

variable {B : TopCat.{u}}

/-- A direct image has stalks in every closed subset that contains the range of the map. -/
theorem hasStalksIn_directImagePlus {F : TopCat.{u}} (ψ : F ⟶ B) (C : Closeds B)
    (h : ∀ a, ψ a ∈ C) (G : DPlus R F) :
    HasStalksInPlus (C : Set B) ((directImagePlus R ψ).obj G) := fun x hx ↦ by
  let A := (directImagePlus R ψ).obj G
  let V : Opens B := ⟨(C : Set B)ᶜ, C.isClosed.isOpen_compl⟩
  have h0 : IsZero ((inverseImagePlus R ψ).obj ((cutOpenPlus R V).obj A)) :=
    (isZero_iff_stalkPlus _).2 fun a ↦
      (hasStalksIn_cutOpenPlus V A).inverseImage ψ a fun ha ↦ ha (h a)
  have h1 : (cutOpenPlusMap R V).app A = 0 :=
    ((directImageAdjunction R ψ).homEquiv _ _).symm.injective (h0.eq_of_src _ _)
  have := isIso_stalk_cutOpenPlusMap V hx A
  rw [h1, Functor.map_zero] at this
  exact (IsZero.iff_id_eq_zero _).2 (by
    rw [← IsIso.inv_hom_id (0 : (stalkPlus R x).obj ((cutOpenPlus R V).obj A) ⟶ _), comp_zero])

/-- A restriction that kills the morphisms between bounded below objects does so in the derived
category. -/
theorem derivedCutMap_comp_eq_zero {K L : SheafDerived R X} {A M : DPlus R X}
    (e : K ≅ DerivedCategory.Plus.ι.obj A) (e' : L ≅ DerivedCategory.Plus.ι.obj M) {W : Opens X}
    {n : ℤ} (h : Kills ((cutOpenPlusMap R W).app A) (M⟦n⟧)) (t : K ⟶ L⟦n⟧) :
    (derivedCutMap R W).app K ≫ t = 0 := by
  let c := (DerivedCategory.Plus.ι.commShiftIso n).app M
  obtain ⟨s, hs⟩ := DerivedCategory.Plus.ι.map_surjective
    (e.inv ≫ t ≫ (shiftFunctor _ n).map e'.hom ≫ c.inv)
  obtain ⟨g, hg⟩ := (comp_bijective ((hasStalksIn_derivedCut W K))
    (DerivedCategory.Plus.ι.map ((cutOpenPlusMap R W).app A))
      fun x hx ↦ isIso_stalk_cutOpenPlusMap W hx A).2 ((derivedCutMap R W).app K ≫ e.hom)
  have h0 : DerivedCategory.Plus.ι.map ((cutOpenPlusMap R W).app A) ≫
      DerivedCategory.Plus.ι.map s = 0 := by
    rw [← Functor.map_comp, h s, Functor.map_zero]
  have h1 : ((derivedCutMap R W).app K ≫ e.hom) ≫ DerivedCategory.Plus.ι.map s = 0 := by
    rw [← hg]
    exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) h0).trans comp_zero)
  rw [← cancel_mono ((shiftFunctor _ n).map e'.hom ≫ c.inv), zero_comp, Category.assoc, ← h1, hs,
    Category.assoc, e.hom_inv_id_assoc]

variable {K L : SheafDerived R X}

/-- **Vanishing near a point from an open embedding** `j`: if the morphisms of degree `n` between
the inverse images of `K` and `L` vanish over `W'`, then those over a larger open subset of the
space vanish over the image of `W'`. -/
theorem derivedCutLE_comp_eq_zero {j : B ⟶ X} (hj : IsOpenEmbedding j) {V W : Opens X}
    (hV : imageOpens hj ≤ V) (hW : W ≤ V) (hWj : W ≤ imageOpens hj) {W' : Opens B}
    (hW' : (Opens.map j).obj W ≤ W') {n : ℤ}
    (h : ∀ t : (derivedPullback R j).obj K ⟶ ((derivedPullback R j).obj L)⟦n⟧,
      (derivedCutMap R W').app _ ≫ t = 0)
    (s : (derivedCut R V).obj K ⟶ L⟦n⟧) : (derivedCutLE hW).app K ≫ s = 0 := by
  let P := derivedPullback R j
  have : IsIso (P.map ((derivedCutMap R V).app K)) :=
    (isIso_derivedPullback_map_iff _).2 fun x ↦ isIso_stalk_derivedCutMap V (hV ⟨x, rfl⟩) K
  obtain ⟨g, hg⟩ := (comp_bijective
    (((hasStalksIn_derivedCut W K).derivedPullback j).mono fun x hx ↦ hW' hx)
    ((derivedCutMap R W').app (P.obj K)) fun x hx ↦ isIso_stalk_derivedCutMap W' hx _).2
      (P.map ((derivedCutMap R W).app K))
  refine eq_of_pullback_eq hj hWj ?_
  let t := inv (P.map ((derivedCutMap R V).app K)) ≫ P.map s ≫ (P.commShiftIso n).hom.app L
  calc P.map ((derivedCutLE hW).app K ≫ s)
      = P.map ((derivedCutMap R W).app K) ≫ t ≫ (P.commShiftIso n).inv.app L := by
        rw [← derivedCutLE_comp hW, Functor.map_comp, Functor.map_comp]
        simp [t]
    _ = P.map 0 := by
        rw [← hg, Functor.map_zero]
        change (g ≫ _) ≫ t ≫ _ = 0
        rw [Category.assoc, reassoc_of% h t, zero_comp, comp_zero]

/-- **Vanishing from open embeddings**: there are no morphisms of negative degree from `K` to `L`
over any open subset if near every point there is an open embedding such that the morphisms of
negative degree between the inverse images vanish near the point. -/
theorem hasNoHomBelow_of_openEmbedding [SecondCountableTopology X] (a b : ℤ) [K.IsLE a] [L.IsGE b]
    (h : ∀ (V : Opens X), ∀ x ∈ V, ∃ (B : TopCat.{u}) (j : B ⟶ X) (hj : IsOpenEmbedding j)
      (W' : Opens B), imageOpens hj ≤ V ∧ x ∈ hj.functor.obj W' ∧ ∀ n : ℤ, n < 0 →
        ∀ t : (derivedPullback R j).obj K ⟶ ((derivedPullback R j).obj L)⟦n⟧,
          (derivedCutMap R W').app _ ≫ t = 0) (W : Opens X) :
    HasNoHomBelow 0 ((derivedCut R W).obj K) L := fun n hn f ↦ by
  refine eq_zero_of_locally a b (fun V n hn s x hx ↦ ?_) hn f
  obtain ⟨B, j, hj, W', hV, hx', h⟩ := h V x hx
  have hW : hj.functor.obj W' ≤ imageOpens hj := fun _ ⟨y, _, e⟩ ↦ ⟨y, e⟩
  exact ⟨_, hW.trans hV, hx', derivedCutLE_comp_eq_zero hj hV _ hW (fun y ⟨z, hz, e⟩ ↦
    hj.injective e ▸ hz) (h n hn) s⟩

end FurtherNotions.VanishingExt

end

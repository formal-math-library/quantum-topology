import Canon.Lemmas.InfinityCat.FinPointedQuasicategory
import Canon.Lemmas.FoundationalLemmas.Joyal.Interval
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

/-!
# Categorical fibrations of quasicategories are isofibrations

For maps between quasicategories the fibrations of the Joyal model structure, the maps with the
right lifting property against the monic weak categorical equivalences, are exactly the
isofibrations (Lurie, *Higher topos theory*, Corollary 2.4.6.5).  Over `N(Fin∗)` nothing is asked
of the source.

The generators of the categorical anodyne extensions lift against isofibrations, so every
quasicategory is fibrant; hence a map is a weak categorical equivalence exactly when restriction
along it is bijective on natural equivalence classes of maps into quasicategories, and a
monomorphism of that kind lifts against isofibrations.

## Main results

* `FoundationalLemmas.Joyal.quasicategory_iff_rlp_categoricalAnodyneExtensions`
* `FoundationalLemmas.Joyal.weakCategoricalEquivalences_iff_restrictionBijective`
* `FoundationalLemmas.Joyal.fibrations_iff_isIsofibration`
* `FoundationalLemmas.Joyal.fibrations_iff_isIsofibration_finPointedNerve`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet HomotopicalAlgebra

namespace FoundationalLemmas.Joyal

open InfinityCat CobordismGeneral.Localisation

variable {A B C K X Y : SSet.{u}} {s : A ⟶ B} {t : B ⟶ C}

/-- An isomorphism has bijective restriction. -/
theorem restrictionBijective_of_isIso (s : A ⟶ B) [IsIso s] : RestrictionBijective s :=
  restrictionBijective_of_llp (MorphismProperty.llp_of_isIso _ s)

/-- Composites of maps with bijective restriction have bijective restriction. -/
theorem RestrictionBijective.comp (hs : RestrictionBijective s) (ht : RestrictionBijective t) :
    RestrictionBijective (s ≫ t) := fun Z _ => by
  refine ⟨fun a => ?_, fun c c' h => (ht Z).2 _ _ ((hs Z).2 _ _ (by simpa using h))⟩
  obtain ⟨b, hb⟩ := (hs Z).1 a
  obtain ⟨c, hc⟩ := (ht Z).1 b
  refine ⟨c, ?_⟩
  rw [Category.assoc]
  exact natEquiv_trans (natEquiv_comp_left s hc) hb

/-- The second factor of a composite with bijective restriction has bijective restriction when
the first one does. -/
theorem RestrictionBijective.of_comp (hs : RestrictionBijective s)
    (hst : RestrictionBijective (s ≫ t)) : RestrictionBijective t := fun Z _ => by
  refine ⟨fun b => ?_, fun c c' h => (hst Z).2 _ _ ?_⟩
  · obtain ⟨c, hc⟩ := (hst Z).1 (s ≫ b)
    exact ⟨c, (hs Z).2 _ _ (by simpa using hc)⟩
  · simpa using natEquiv_comp_left s h

/-- Products with a simplicial set on the left preserve bijective restriction. -/
theorem RestrictionBijective.whiskerLeft (hs : RestrictionBijective s) (K : SSet.{u}) :
    RestrictionBijective (K ◁ s) := fun Z _ => by
  refine ⟨fun a => ?_, fun b b' h => ?_⟩
  · obtain ⟨b, hb⟩ := (hs _).1 (curry a)
    refine ⟨uncurry b, ?_⟩
    have := natEquiv_uncurry hb
    rwa [uncurry_natural_left, uncurry_curry] at this
  · have h' := natEquiv_curry h
    rw [curry_natural_left, curry_natural_left] at h'
    simpa using natEquiv_uncurry ((hs _).2 _ _ h')

/-- Products with a simplicial set on the right preserve bijective restriction. -/
theorem RestrictionBijective.whiskerRight (hs : RestrictionBijective s) (K : SSet.{u}) :
    RestrictionBijective (s ▷ K) := by
  have e : s ▷ K = (β_ A K).hom ≫ K ◁ s ≫ (β_ K B).hom := by simp
  exact e ▸ (restrictionBijective_of_isIso _).comp
    ((hs.whiskerLeft K).comp (restrictionBijective_of_isIso _))

/-- Products with a simplicial set on the left preserve monomorphisms. -/
theorem mono_whiskerLeft [Mono s] (K : SSet.{u}) : Mono (K ◁ s) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  rintro ⟨k, a⟩ ⟨k', a'⟩ h
  exact Prod.ext (congrArg Prod.fst h :)
    (injective_of_mono (s.app n) (congrArg Prod.snd h :))

/-- Products with a simplicial set on the right preserve monomorphisms. -/
theorem mono_whiskerRight [Mono s] (K : SSet.{u}) : Mono (s ▷ K) := by
  have e : s ▷ K = (β_ A K).hom ≫ K ◁ s ≫ (β_ K B).hom := by simp
  have := mono_whiskerLeft (s := s) K
  rw [e]
  infer_instance

/-- The pushout-product of two monomorphisms is a monomorphism. -/
theorem mono_pushoutProduct (k : K ⟶ C) [Mono k] (s : A ⟶ B) [Mono s] :
    Mono (Arrow.mk k □ Arrow.mk s).hom := by
  let e : ∀ {P Q : SSet.{u}} (f : P ⟶ Q) [Mono f],
      Arrow.mk f ≅ Arrow.mk (Subcomplex.range f).ι := fun f _ =>
    Arrow.isoMk (asIso (Subcomplex.toRange f)) (Iso.refl _) (by simp)
  let i := (Subcomplex.unionProd.ιIso (Subcomplex.range k) (Subcomplex.range s)).trans
    ((Arrow.pushoutProduct.mapIso (e k).symm).app _ ≪≫
      (Arrow.pushoutProduct.obj _).mapIso (e s).symm)
  exact ((MorphismProperty.monomorphisms SSet.{u}).arrow_mk_iso_iff i).1
    (inferInstanceAs (Mono _))

/-- The pushout-product of two monomorphisms has bijective restriction when the second one
does. -/
theorem RestrictionBijective.pushoutProduct_right (k : K ⟶ C) [Mono s]
    (hs : RestrictionBijective s) :
    RestrictionBijective (Arrow.mk k □ Arrow.mk s).hom := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) k s
  have := mono_whiskerLeft (s := s) K
  have h₁ : RestrictionBijective (K ◁ s) := hs.whiskerLeft K
  have h₂ : isofibrations.llp (K ◁ s) := fun _ _ _ hq => h₁.hasLiftingProperty hq
  have hl : isofibrations.llp sq.inl := MorphismProperty.of_isPushout sq.isPushout h₂
  exact (restrictionBijective_of_llp hl).of_comp
    (sq.inl_ι.symm ▸ hs.whiskerLeft C : RestrictionBijective (sq.inl ≫ sq.ι))

/-- The pushout-product of two monomorphisms has bijective restriction when the first one
does. -/
theorem RestrictionBijective.pushoutProduct_left {k : K ⟶ C} [Mono k]
    (hk : RestrictionBijective k) (s : A ⟶ B) :
    RestrictionBijective (Arrow.mk k □ Arrow.mk s).hom := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) k s
  have := mono_whiskerRight (s := k) A
  have h₁ : RestrictionBijective (k ▷ A) := hk.whiskerRight A
  have h₂ : isofibrations.llp (k ▷ A) := fun _ _ _ hq => h₁.hasLiftingProperty hq
  have hr : isofibrations.llp sq.inr := MorphismProperty.of_isPushout sq.isPushout.flip h₂
  exact (restrictionBijective_of_llp hr).of_comp
    (sq.inr_ι.symm ▸ hk.whiskerRight B : RestrictionBijective (sq.inr ≫ sq.ι))

/-- Every generator of the categorical anodyne extensions is a monomorphism with bijective
restriction. -/
theorem mono_and_restrictionBijective_generators {s : A ⟶ B}
    (hs : anodyneGenerators (stdSimplex.δ 1 ≫ freeInversionInterval.edge)
      (stdSimplex.δ 0 ≫ freeInversionInterval.edge) innerHornInclusions s) :
    Mono s ∧ RestrictionBijective s := by
  induction hs with
  | of s hs =>
      refine ⟨?_, restrictionBijective_of_llp fun X Y q hq => ?_⟩
      · obtain ⟨i, h₀, hn⟩ := hs
        infer_instance
      · exact hq.2.2.1.mem _ hs
  | end₀ n =>
      have : Mono (stdSimplex.δ 1 ≫ freeInversionInterval.edge.{u}) :=
        ⟨fun f g _ => stdSimplex.isTerminalObj₀.hom_ext f g⟩
      exact ⟨mono_pushoutProduct _ _,
        (restrictionBijective_of_llp llp_isofibrations_end₀).pushoutProduct_left _⟩
  | end₁ n =>
      have : Mono (stdSimplex.δ 0 ≫ freeInversionInterval.edge.{u}) :=
        ⟨fun f g _ => stdSimplex.isTerminalObj₀.hom_ext f g⟩
      exact ⟨mono_pushoutProduct _ _,
        (restrictionBijective_of_llp llp_isofibrations_end₁).pushoutProduct_left _⟩
  | cylinder s _ ih =>
      obtain ⟨hm, hb⟩ := ih
      have := hm
      have := mono_ends.{u}
      exact ⟨mono_pushoutProduct _ _, hb.pushoutProduct_right _⟩

/-- The quasicategories are exactly the fibrant simplicial sets for the categorical anodyne
extensions. -/
theorem quasicategory_iff_rlp_categoricalAnodyneExtensions :
    Quasicategory X ↔ categoricalAnodyneExtensions.rlp (terminal.from X) := by
  rw [categoricalAnodyneExtensions, intervalAnodyneExtensions, MorphismProperty.rlp_llp_rlp]
  constructor
  · intro h A B i hi
    obtain ⟨hm, hb⟩ := mono_and_restrictionBijective_generators hi
    have := hm
    have := InfinityCat.HomInitial.quasicategory_point.{u}
    refine hb.hasLiftingProperty ?_
    have : Quasicategory (⊤_ SSet.{u}) :=
      InfinityCat.quasicategory_of_iso (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀).symm
    exact (SSet.isIsofibration_iff_infinityCat _).1
      ((SSet.isIsofibration_iff_quasicategory_of_isTerminal terminalIsTerminal _).2 h)
  · intro h
    rw [quasicategory_iff_of_isTerminal (terminal.from X) terminalIsTerminal, innerFibration_iff]
    exact fun _ _ i hi => h i (.of i hi)

/-- A map is a weak categorical equivalence exactly when restriction along it is bijective on
natural equivalence classes of maps into quasicategories. -/
theorem weakCategoricalEquivalences_iff_restrictionBijective :
    modelCategoryJoyal.weakCategoricalEquivalences s ↔ RestrictionBijective s := by
  have key : ∀ {A Z : SSet.{u}} [Quasicategory Z] (f g : A ⟶ Z),
      Relation.EqvGen freeInversionInterval.Homotopic f g ↔ NatEquiv f g := by
    intro A Z _ f g
    refine ⟨fun h => ?_, fun h => .rel _ _ (homotopic_iff_natEquiv.2 h)⟩
    induction h with
    | rel _ _ h => exact homotopic_iff_natEquiv.1 h
    | refl _ => exact ⟨Iso.refl _⟩
    | symm _ _ _ ih => exact natEquiv_symm ih
    | trans _ _ _ _ _ ih ih' => exact natEquiv_trans ih ih'
  constructor
  · intro h Z hZ
    obtain ⟨h₁, h₂⟩ := h Z (quasicategory_iff_rlp_categoricalAnodyneExtensions.1 hZ)
    exact ⟨fun a => (h₁ a).imp fun b hb => (key _ _).1 hb,
      fun b b' hb => (key _ _).1 (h₂ b b' ((key _ _).2 hb))⟩
  · intro h Z hZ
    have := quasicategory_iff_rlp_categoricalAnodyneExtensions.2 hZ
    exact ⟨fun a => ((h Z).1 a).imp fun b hb => (key _ _).2 hb,
      fun b b' hb => (key _ _).2 ((h Z).2 b b' ((key _ _).1 hb))⟩

open SSet.modelCategoryJoyal in
/-- **Categorical fibrations between quasicategories are the isofibrations.** -/
theorem fibrations_iff_isIsofibration [Quasicategory X] [Quasicategory Y] (q : X ⟶ Y) :
    fibrations SSet.{u} q ↔ SSet.IsIsofibration q := by
  rw [SSet.isIsofibration_iff_infinityCat]
  constructor
  · intro hq
    have lift {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (hi : isofibrations.llp i) :
        HasLiftingProperty i q :=
      hq i ⟨inferInstanceAs (Mono i),
        weakCategoricalEquivalences_iff_restrictionBijective.2 (restrictionBijective_of_llp hi)⟩
    refine ⟨inferInstance, inferInstance, ⟨fun A B i hi => ?_⟩, fun x y f hf => ?_⟩
    · have : Mono i := by
        obtain ⟨k, h₀, hn⟩ := hi
        infer_instance
      exact lift i fun _ _ _ hp => hp.2.2.1.mem _ hi
    · obtain ⟨I⟩ := hf
      obtain ⟨v, hv⟩ := exists_map_of_isInvertibleEdge (X := Y) (e := f.edge) ⟨I.ofEq rfl⟩
      have : Mono (stdSimplex.δ 1 ≫ freeInversionInterval.edge.{u}) :=
        ⟨fun f g _ => stdSimplex.isTerminalObj₀.hom_ext f g⟩
      have := lift _ llp_isofibrations_end₀
      have sq : CommSq (SSet.yonedaEquiv.symm x) (stdSimplex.δ 1 ≫ freeInversionInterval.edge) q
          v := ⟨by
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.assoc,
          stdSimplex.yonedaEquiv_δ_comp, hv, f.src_eq]⟩
      let e := SSet.yonedaEquiv (freeInversionInterval.edge ≫ sq.lift)
      have hs : X.δ 1 e = x := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, sq.fac_left,
          Equiv.apply_symm_apply]
      obtain ⟨J⟩ := isInvertibleEdge_edge_comp sq.lift
      refine ⟨_, Edge.mk e hs rfl, ⟨J.ofEq rfl⟩, ?_⟩
      rw [← hv]
      change q.app _ e = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.fac_right]
  · rintro hq A B i ⟨hi, hw⟩
    have : Mono i := hi
    exact (weakCategoricalEquivalences_iff_restrictionBijective.1 hw).hasLiftingProperty hq

open SSet.modelCategoryJoyal in
/-- **Over `N(Fin∗)` the categorical fibrations are exactly the isofibrations**, with nothing asked
of the source. -/
theorem fibrations_iff_isIsofibration_finPointedNerve {T : SSet.{u}}
    (q : T ⟶ finPointedNerve.{u}) : fibrations SSet.{u} q ↔ SSet.IsIsofibration q := by
  have : Quasicategory (finPointedNerve.{u}) :=
    quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (innerFibrations.id_mem _)
  constructor
  · intro hq
    have hi : innerFibrations q := fun A B i hi => by
      have : Mono i := by
        obtain ⟨k, h₀, hn⟩ := hi
        infer_instance
      exact hq i ⟨inferInstanceAs (Mono i), weakCategoricalEquivalences_iff_restrictionBijective.2
        (restrictionBijective_of_llp fun _ _ _ hp => hp.2.2.1.mem _ hi)⟩
    have := quasicategory_of_innerFibrations_finPointedNerve q hi
    exact (fibrations_iff_isIsofibration q).1 hq
  · intro hq
    have := quasicategory_of_innerFibrations_finPointedNerve q hq.1
    exact (fibrations_iff_isIsofibration q).2 hq

end FoundationalLemmas.Joyal

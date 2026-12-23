/-
Cones of split augmented simplicial objects are relative colimits.
-/
import Canon.Lemmas.InfinityCat.RelativeColimitTransport
import Canon.Lemmas.InfinityCat.BarResolution.Wedge
import Canon.Lemmas.InfinityCat.SplitAugmented
import Canon.Lemmas.InfinityCat.RelativeColimitComposite

/-!
# Split cones over a base

The cone of an augmented simplicial object on its value at the augmentation is, for one that
splits in a fibre, a colimit in that fibre that every map keeps.  So it is a colimit relative to a
coCartesian fibration, and relative to an inner fibration between two of them (Lurie, *Higher
topos theory*, Lemma 6.1.3.16 with Propositions 4.3.1.5 and 4.3.1.10).

## Main definitions and results

* `InfinityCat.AugBotDelta.cocone`: the cone of the augmentation.
* `InfinityCat.isInitialOver_toDiagrams_of_split`: the case of a coCartesian fibration.
* `InfinityCat.isInitialOver_toDiagrams_of_split_comp`: the case of a map between two.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

namespace AugBotDelta

/-- The augmentation is the only source of a map from it, and maps to everything. -/
def isInitialAugmentation : IsInitial augmentation.{u} :=
  IsInitial.ofUniqueHom
    (fun Y => ⟨BotDelta.isInitialAugmentation.to Y.obj, fun i hi =>
      absurd (Fin.ext (by
        have := i.isLt
        change (i : ℕ) < 1 at this
        simp only [Fin.val_zero]
        omega)) hi⟩)
    (fun _ f => WideSubcategory.hom_ext _ (BotDelta.isInitialAugmentation.hom_ext f.hom _))

/-- The maps to the augmentation. -/
def toAugmentation :
    𝟭 AugBotDelta.{u}ᵒᵖ ⟶ (Functor.const AugBotDelta.{u}ᵒᵖ).obj (op augmentation) where
  app X := (isInitialAugmentation.to X.unop).op
  naturality _ _ _ := Quiver.Hom.unop_inj (isInitialAugmentation.hom_ext _ _)

/-- The cone of a simplicial object on the augmentation. -/
def cocone : NDelta.{u} 1 ⊗ Δ[1] ⟶ nerve AugBotDelta.{u}ᵒᵖ :=
  nerveMap ofDelta.{u}.op ▷ Δ[1] ≫ nerveHomotopy toAugmentation

/-- The cone ends at the augmentation. -/
theorem ι₁_cocone : ι₁ ≫ cocone = SSet.const (nerveEquiv.symm (op augmentation.{u})) := by
  refine (ι₁_comp_assoc _ _).trans ?_
  rw [ι₁_nerveHomotopy, nerveMap_const]
  exact SSet.comp_const _ _

/-- Seen among the maps that keep the least element it is the cone of the splitting. -/
theorem cocone_comp_toBot : cocone ≫ nerveMap toBot.{u}.op =
    nerveMap BotDelta.addBot.{u}.op ▷ Δ[1] ≫ nerveHomotopy BotDelta.toAugmentation := by
  refine (Category.assoc _ _ _).trans ?_
  rw [nerveHomotopy_comp_nerveMap_eq_whiskerRight,
    show (nerveMap BotDelta.addBot.{u}.op : NDelta.{u} 1 ⟶ _) =
      nerveMap ofDelta.{u}.op ≫ nerveMap toBot.{u}.op from rfl, comp_whiskerRight_assoc,
    whiskerRight_nerveMap_comp_nerveHomotopy toBot.{u}.op]
  refine congrArg (nerveMap ofDelta.{u}.op ▷ Δ[1] ≫ nerveHomotopy ·) (NatTrans.ext ?_)
  funext X
  exact Quiver.Hom.unop_inj (BotDelta.isInitialAugmentation.hom_ext _ _)

end AugBotDelta

open relativeCones

variable {E : Type u} [Category.{0} E] {M : SSet.{u}}

/-- **A split cone is a colimit relative to a coCartesian fibration.** -/
theorem isInitialOver_toDiagrams_of_split {q : M ⟶ nerve E} (hq : IsCoCartesianFibration q)
    {s : (nerve E) _⦋0⦌} (D : nerve BotDelta.{u}ᵒᵖ ⟶ M) (hD : D ≫ q = SSet.const s)
    (z : (relativeCones q (NDelta.{u} 1)) _⦋0⦌)
    (hz : coneAt z = AugBotDelta.cocone ≫ nerveMap AugBotDelta.toBot.{u}.op ≫ D)
    (hza : apexAt z = D.app (op ⦋0⦌) (nerveEquiv.symm (op BotDelta.augmentation))) :
    IsInitialOver (toDiagrams q (NDelta.{u} 1)) z := by
  have := hq.1
  refine relativeCones.isInitialOver_toDiagrams hq z fun c hc hpath =>
    isColimitInFibre_of_isCoCartesianPath_of_map hq c hpath fun {s' t} f k x hk hx => ?_
  rw [hc] at hk hx
  obtain rfl : s' = s := by
    rw [← (vertex_mem_fibre_iff q s' x.1).1 x.2, hx, hza]
    exact (congrArg (fun φ : nerve BotDelta.{u}ᵒᵖ ⟶ nerve E => φ.app (op ⦋0⦌)
      (nerveEquiv.symm (op BotDelta.augmentation))) hD).trans (const_app_vertex _ _)
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor f
  refine ⟨F, hF, ?_⟩
  let D' : nerve BotDelta.{u}ᵒᵖ ⟶ (fibre q s' : SSet.{u}) :=
    Subcomplex.lift D (range_le_fibre _ _ _ hD)
  have hk' : k = nerveMap BotDelta.addBot.{u}.op ▷ Δ[1] ≫
      nerveHomotopy BotDelta.toAugmentation ≫ D' := by
    refine (cancel_mono (fibre q s').ι).1 (hk.trans (hz.trans ?_))
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D) AugBotDelta.cocone_comp_toBot)).trans
      (Category.assoc _ _ _)
  obtain rfl : x = D'.app (op ⦋0⦌) (nerveEquiv.symm (op BotDelta.augmentation)) :=
    Subtype.ext (hx.trans hza)
  rw [hk']
  simpa only [Category.assoc] using! isColimitCocone_splitAugmented (D' ≫ F)

/-- **A split cone is a colimit relative to a map between coCartesian fibrations** in whose
target its image is constant. -/
theorem isInitialOver_toDiagrams_of_split_comp {A : SSet.{u}} [Quasicategory A] {r : M ⟶ A}
    [InnerFibration r] {π : A ⟶ nerve E} (hπ : IsCoCartesianFibration π)
    (hq : IsCoCartesianFibration (r ≫ π)) {a : A _⦋0⦌} (D : nerve BotDelta.{u}ᵒᵖ ⟶ M)
    (hD : D ≫ r = SSet.const a) (z : (relativeCones r (NDelta.{u} 1)) _⦋0⦌)
    (hz : coneAt z = AugBotDelta.cocone ≫ nerveMap AugBotDelta.toBot.{u}.op ≫ D)
    (hza : apexAt z = D.app (op ⦋0⦌) (nerveEquiv.symm (op BotDelta.augmentation))) :
    IsInitialOver (toDiagrams r (NDelta.{u} 1)) z := by
  refine relativeCones.isInitialOver_toDiagrams_comp z (π := π) (fun z₂ hc ha => ?_)
    fun z₁ hc ha => ?_
  · exact isInitialOver_toDiagrams_of_split hq (s := π.app _ a) D
      (by rw [reassoc_of% hD, SSet.const_comp]) z₂ (hc.trans hz) (ha.trans hza)
  · refine isInitialOver_toDiagrams_of_split hπ (s := π.app _ a) (D ≫ r)
      (by rw [hD, SSet.const_comp]) z₁ ?_ ?_
    · rw [hc, hz]
      simp only [Category.assoc]
    · exact ha.trans (congrArg (r.app _) hza)

end InfinityCat

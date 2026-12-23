import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Preimage
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.Proofs.ConservativeGeneration
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Free objects of a small jointly conservative family generate under small colimits

Let `q i : Y ⟶ Z i` be a small jointly conservative family of maps that preserve sequential
colimits, out of a cocomplete quasicategory.  If each `q i` has at every object a free object in a
set `S`, then every object of `Y` is in the smallest class that contains `S` and is closed under
equivalence and small colimits: the coproduct of free objects is the free object on a family, so
generation by free objects applies (compare Lurie, *Higher algebra*, Proposition 4.7.3.14).

## Main results

* `InfinityCat.mem_smallColimitClosure_of_jointlyConservative`: the closure is everything.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {Y : SSet.{u}} [Quasicategory Y] {ι : Type w} [Small.{u} ι] {Z : ι → SSet.{u}}
  [∀ i, Quasicategory (Z i)]

/-- **Generation by a jointly conservative family.**  If each map of a small jointly conservative
family out of a cocomplete quasicategory preserves sequential colimits and has at every object a
free object in `S`, then the small colimit closure of `S` is everything. -/
theorem mem_smallColimitClosure_of_jointlyConservative (hY : SSet.IsCocomplete.{w} Y)
    (hZ : ∀ i, HasColimitsOfShape natNerve.{u} (Z i)) (q : ∀ i, Y ⟶ Z i)
    (hq : ∀ i, PreservesColimitsOfShape natNerve.{u} (q i))
    (hcons : ∀ {a b : Y _⦋0⦌} (f : Edge a b),
      (∀ i, IsInvertibleEdge (f.map (q i))) → IsInvertibleEdge f)
    {S : Set (Y _⦋0⦌)}
    (hfree : ∀ i (z : (Z i) _⦋0⦌), ∃ d ∈ S, ∃ e : Edge z ((q i).app _ d), ∀ y : Y _⦋0⦌,
      Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj Y) d ⟶
          HomotopyCategory.mk y =>
        HomotopyCategory.homMk e.toTruncated ≫
          (mapHomotopyCategory ((truncation 2).map (q i))).map g)
    (y : Y _⦋0⦌) : y ∈ Generation.smallColimitClosure.{w} Y S := by
  have hP := Generation.isClosedUnderSmallColimits_smallColimitClosure.{w} (C := Y) (G := S)
  have hΛ : ∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n) := fun n => inferInstance
  refine mem_of_bijective_of_jointlyConservative (G := q) (fun x => ?_)
    (hasColimitsOfShape_of_isCocomplete hY hΛ)
    (hasColimitsOfShape_of_isCocomplete hY small_natNerve) hZ hq
    (fun f hf => (isInvertibleEdge_iff_isIso_class f).1
      (hcons f fun i => (isInvertibleEdge_iff_isIso_class _).2 (hf i)))
    (fun h x hh hv => hP.mem_of_isColimitCocone hΛ hh hv)
    (fun h x hh hv => hP.mem_of_isColimitCocone small_natNerve hh hv)
    (fun f hf ha => Generation.isReplete_smallColimitClosure f
      ((isInvertibleEdge_iff_isIso_class f).2 hf) ha) y
  -- the coproduct of the free objects is the free object on the family
  choose d hd e he using fun i => hfree i (x i)
  obtain ⟨h, c, cc, hh, ⟨L⟩, hpt, hX⟩ := DiscreteDiagram.exists_isColimitCocone_cofan hY
    (J := ι) fun i => HomotopyCategory.mk (V := (truncation 2).obj Y) (d i)
  refine ⟨c, hP.mem_of_isColimitCocone (fun n => small_map (equivShrink ι).symm) hh fun k => ?_,
    ?_⟩
  · have hk := congrArg (fun z => z.as.as) (hX ((equivShrink ι).symm k))
    rw [Equiv.apply_symm_apply] at hk
    have hk' : d ((equivShrink ι).symm k) = (ι₀ ≫ h).app _ k := hk
    exact hk' ▸ Generation.subset_smallColimitClosure (hd _)
  let H := fun i => mapHomotopyCategory ((truncation 2).map (q i))
  let inj := fun i => cc.inj i ≫ eqToHom hpt
  choose e' he' using fun i =>
    TwoCells.exists_homMk_eq (HomotopyCategory.homMk (e i).toTruncated ≫ (H i).map (inj i))
  refine ⟨e', fun y => ⟨fun g₁ g₂ hg => ?_, fun f => ?_⟩⟩
  · refine (cancel_epi (eqToHom hpt)).1 (Cofan.IsColimit.hom_ext L _ _ fun i => ?_)
    refine (Category.assoc _ _ _).symm.trans (((he i y).1 ?_).trans (Category.assoc _ _ _))
    have key : ∀ g : HomotopyCategory.mk (V := (truncation 2).obj Y) c ⟶ HomotopyCategory.mk y,
        HomotopyCategory.homMk (e i).toTruncated ≫ (H i).map (inj i ≫ g) =
        HomotopyCategory.homMk (e' i).toTruncated ≫ (H i).map g := fun g =>
      (congrArg (HomotopyCategory.homMk (e i).toTruncated ≫ ·) ((H i).map_comp _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (H i).map g) (he' i).symm))
    exact (key g₁).trans ((congrFun hg i).trans (key g₂).symm)
  · choose g hg using fun i => (he i y).2 (f i)
    refine ⟨eqToHom hpt.symm ≫ Cofan.IsColimit.desc L g, funext fun i => ?_⟩
    have hinj : inj i ≫ eqToHom hpt.symm ≫ Cofan.IsColimit.desc L g = g i := by
      simp [inj]
    refine Eq.trans ?_ (hg i)
    exact (congrArg (· ≫ _) (he' i)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (((H i).map_comp _ _).symm.trans (congrArg (H i).map hinj))))

end InfinityCat

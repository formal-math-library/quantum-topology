import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.Stable.UniversalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Universal arrows to a functor on a summand

Let `G` be a colimit preserving functor of stable quasicategories, `P` a stable full part of its
source closed under small colimits and `e : c ⟶ G d` a universal arrow.  If an object `a` of `P`
is a retract of `d` through which every morphism from `d` to an object of `P` factors, then `e`
followed by the retraction is a universal arrow to the restriction of `G` to `P`.

## Main results

* `InfinityCat.exists_isUniversalArrow_fullSubcomplex_ι_comp`: the theorem.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}}

/-- **A universal arrow on a summand**: the composite with the retraction onto an object of `P`
through which all maps to `P` factor is universal to the restriction to `P`. -/
theorem exists_isUniversalArrow_fullSubcomplex_ι_comp [Quasicategory C] [Quasicategory D]
    (hD : IsStableCategory D) (hC : IsStableCategory C) {G : D ⟶ C}
    (hG : SSet.PreservesSmallColimits.{w} G) {P : Set (D _⦋0⦌)}
    (hP : IsStableCategory (fullSubcomplex D P : SSet.{u}))
    (hι : SSet.PreservesSmallColimits.{w} (fullSubcomplex D P).ι)
    {c : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e)
    (a : (fullSubcomplex D P : SSet.{u}) _⦋0⦌)
    (r : Retract (hoObj a.1 : hoFunctor.obj D) (hoObj d))
    (hr : ∀ x ∈ P, ∀ g : (hoObj d : hoFunctor.obj D) ⟶ hoObj x, r.r ≫ r.i ≫ g = g) :
    ∃ η : Edge c (((fullSubcomplex D P).ι ≫ G).app _ a),
      IsUniversalArrow ((fullSubcomplex D P).ι ≫ G) η := by
  have := hP.quasicategory
  let i := (fullSubcomplex D P).ι
  let M := mapHomotopyCategory ((truncation 2).map G)
  let a₀ : D _⦋0⦌ := i.app _ a
  let p : HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶ HomotopyCategory.mk a₀ := r.r
  let q : HomotopyCategory.mk (V := (truncation 2).obj D) a₀ ⟶ HomotopyCategory.mk d := r.i
  have hqp : q ≫ p = 𝟙 _ := r.retract
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq p
  obtain ⟨η₀, hη⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk (t.map G).toTruncated)
  let η : Edge c ((i ≫ G).app _ a) := η₀
  have hηp : HomotopyCategory.homMk η.toTruncated =
      HomotopyCategory.homMk e.toTruncated ≫ M.map p :=
    hη.trans (congrArg (_ ≫ ·)
      ((Truncated.mapHomotopyCategory_homMk _ _).symm.trans (congrArg M.map ht)))
  -- composition with the new arrow
  have key : ∀ {x : (fullSubcomplex D P : SSet.{u}) _⦋0⦌} (f : Edge a x),
      HomotopyCategory.homMk η.toTruncated ≫
          HomotopyCategory.homMk (f.map (i ≫ G)).toTruncated =
        HomotopyCategory.homMk e.toTruncated ≫
          M.map (p ≫ HomotopyCategory.homMk (f.map i).toTruncated) := fun f => by
    have hm : M.map (HomotopyCategory.homMk (f.map i).toTruncated) =
        HomotopyCategory.homMk (f.map (i ≫ G)).toTruncated :=
      Truncated.mapHomotopyCategory_homMk ((truncation 2).map G) (f.map i).toTruncated
    exact ((congrArg (· ≫ _) hηp).trans (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·)
      ((congrArg (M.map p ≫ ·) hm.symm).trans
        (M.map_comp p (HomotopyCategory.homMk (f.map i).toTruncated)).symm))
  have hmem : ∀ x : (fullSubcomplex D P : SSet.{u}) _⦋0⦌, i.app _ x ∈ P := fun x =>
    (vertex_mem_fullSubcomplex_iff _).1 x.2
  refine ⟨η, underObjects.isUniversalArrow_of_isStronglyInitial
    (isStronglyInitial_underObjects_of_homMk hP hC (i ≫ G)
      (fun z hz => isZeroVertex_app_of_preservesSmallColimits hG hC.exists_zero
        (isZeroVertex_app_of_preservesSmallColimits hι hD.exists_zero hz))
      (fun w hw => ?_) η (fun x δ => ?_) (fun f hf => ?_) (underObjects.base_ofEdge _) ?_)⟩
  · rw [← Category.assoc]
    exact isPushoutSquare_comp_of_preserves
      ((preservesSmallColimits_iff _).1 hG _ fun _ => inferInstance)
      (isPushoutSquare_comp_of_preserves
        ((preservesSmallColimits_iff _).1 hι _ fun _ => inferInstance) hw)
  · obtain ⟨g, hg : HomotopyCategory.homMk e.toTruncated ≫ M.map g =
      HomotopyCategory.homMk δ.toTruncated⟩ :=
      (he.bijective_homMk (i.app _ x)).surjective (HomotopyCategory.homMk δ.toTruncated)
    obtain ⟨f₀, hf₀⟩ := TwoCells.exists_homMk_eq (q ≫ g)
    let f : Edge a x := Edge.mk ⟨f₀.edge, mem_fullSubcomplex_of_edge f₀ (hmem a) (hmem x)⟩
      (Subtype.ext f₀.src_eq) (Subtype.ext f₀.tgt_eq)
    have hfg : p ≫ HomotopyCategory.homMk (f.map i).toTruncated = g :=
      (congrArg (p ≫ ·) hf₀).trans (hr _ (hmem x) g)
    exact ⟨f, (key f).trans ((congrArg (fun m => _ ≫ M.map m) hfg).trans hg)⟩
  · have h₁ : p ≫ HomotopyCategory.homMk (f.map i).toTruncated = p :=
      (he.bijective_homMk a₀).injective ((key f).symm.trans (hf.trans hηp))
    have h₂ : HomotopyCategory.homMk (f.map i).toTruncated = 𝟙 _ :=
      (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hqp.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (q ≫ ·) h₁).trans hqp)))
    refine (isInvertibleEdge_iff_isIso_class f).1 (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' f.edge) rfl (isInvertibleEdge_fullSubcomplex f.edge
        (isInvertibleEdge_of_edge_eq (f := f.map i) rfl
          ((isInvertibleEdge_iff_isIso_class _).2 ?_))))
    rw [h₂]
    infer_instance
  · rw [SSet.yonedaEquiv_symm_zero]
    refine (congrArg (_ ≫ ·) (underObjects.homotopy_const_ofEdge η _)).trans ?_
    rw [lift_snd_assoc, Category.id_comp]

end InfinityCat

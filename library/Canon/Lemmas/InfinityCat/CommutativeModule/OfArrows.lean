import Canon.Lemmas.InfinityCat.ModuleCategory.LeftTensored

/-!
# Modules whose objects are coCartesian edges

Let `P : E ⟶ S` be a coCartesian fibration and let `g` send a finite set with a marked point to an
edge of `S`.  The coCartesian edges of `P` over these edges form an infinity-category over the
marked sets.  It is a module if the edges end in a part of `S` over which `P` is a symmetric
monoidal infinity-category, and if an object of `P` at the start of an edge is the same as its image
at the end together with its image at the marked point alone.

## Main results

* `InfinityCat.isCommutativeModule_arrowsOver`: the coCartesian edges form a module.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open coCartesianArrowsOver

section Ends

variable {E S V N W : SSet.{u}} {P : E ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S} {q : V ⟶ N}
  {a : V ⟶ E} {ν : N ⟶ S} {κ : W ⟶ N} {z : (coCartesianArrowsOver P g : SSet.{u}) ⟶ V}

/-- If the arrows end in a part of the base, the ends lie in the part of the fibration over it. -/
theorem coCartesianArrowsOver.exists_iso_finishAt (sq : IsPullback a q P ν)
    (hg : g ≫ arrowEnd S 1 = κ ≫ ν) (hz : z ≫ a = finish P g) (hzq : z ≫ q = proj P g ≫ κ)
    (k : W _⦋0⦌) :
    ∃ θ : (fibre q (κ.app _ k) : SSet.{u}) ≅ fibre P ((g ≫ arrowEnd S 1).app _ k),
      fibreMapOver κ z hzq k ≫ θ.hom = finishAt P g k := by
  have h : (g ≫ arrowEnd S 1).app _ k = ν.app _ (κ.app _ k) := congrArg (fun φ => φ.app _ k) hg
  obtain ⟨θ, hθ⟩ := exists_fibre_iso_of_isPullback sq h.symm
  refine ⟨θ, ?_⟩
  rw [← cancel_mono (fibre P _).ι, Category.assoc, hθ]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) (Subcomplex.lift_ι _ _)).trans
    ((Category.assoc _ _ _).trans ?_))
  rw [hz]
  exact (Subcomplex.lift_ι _ _).symm

end Ends

variable {E S V : SSet.{u}} [Quasicategory S] {P : E ⟶ S}
  {g : NMarked.{u} Unit ⟶ (ihom (Δ[1] : SSet.{u})).obj S} {q : V ⟶ NFin.{u}}
  {a : V ⟶ E} {ν : NFin.{u} ⟶ S} {z : (coCartesianArrowsOver P g : SSet.{u}) ⟶ V}

/-- **Modules from coCartesian edges**: the coCartesian edges over edges that forget the marked
point form a module over the symmetric monoidal infinity-category of their ends, if the functors to
the end and to the marked point present the infinity-category at the start as a product. -/
theorem isCommutativeModule_arrowsOver (hP : IsCoCartesianFibration P) (hq : IsSymmetricMonoidal q)
    (sq : IsPullback a q P ν) (hg : g ≫ arrowEnd S 1 = NMarked.collapse ≫ ν)
    (hz : z ≫ a = finish P g) (hzq : z ≫ q = proj P g ≫ NMarked.collapse)
    (hseg : ∀ n : ℕ, ∃ G H,
      IsAssociatedFunctor P (edgeAt g (NMarked.pt n)) G ∧
      IsAssociatedFunctor P ((NMarked.forgetEdge Unit n).map (g ≫ arrowEnd S 0)) H ∧
      IsEquivalence (lift G H)) :
    IsCommutativeModule q (proj P g) z := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have hM := isCoCartesianFibration_proj (g := g) hP
  refine ⟨hq, hzq, ?_, hM, fun e he => ?_, fun n => ?_⟩
  · have sqm : IsPullback (pullback.fst q NMarked.collapse ≫ a) (pullback.snd q NMarked.collapse) P
        (g ≫ arrowEnd S 1) := by
      rw [hg]
      exact (IsPullback.of_hasPullback q NMarked.collapse).flip.paste_vert sq.flip |>.flip
    exact isIsofibration_of_isPullback hP sqm (by rw [pullback.lift_fst_assoc, hz])
      (pullback.lift_snd _ _ _)
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [← NatTrans.comp_app_apply, hz]
    exact isCoCartesianEdge_finish hP ((isCoCartesianEdge_proj_iff hP e).1 he)
  · obtain ⟨G, H, hG, hH, hE⟩ := hseg n
    obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
      (NMarked.forgetEdge Unit n)
    obtain ⟨θ, hθ⟩ := exists_iso_finishAt sq hg hz hzq (NMarked.pt n)
    refine ⟨F, hF, ?_⟩
    have := hM.1
    have := hq.isCoCartesianFibration.1
    refine (LanglandsTheory.isEquivalence_tensorHom (isEquivalence_of_isIso θ.hom)
      (isEquivalence_startFibre (f := g) hP _)).of_comp_right ?_
    rw [lift_map, hθ]
    refine ((isEquivalence_startFibre (f := g) hP _).comp hE).of_areNaturallyEquivalent ?_
    rw [comp_lift]
    exact (areNaturallyEquivalent_start_comp hP _ hG).prod_lift
      (areNaturallyEquivalent_comp_start hP hF hH)

end InfinityCat

import Canon.Lemmas.InfinityCat.CoCartesianSectionsColimit
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverZero

/-!
# Detection of zero coCartesian sections

A coCartesian section with zero values is a zero object, and a fully faithful map to such sections
reflects zero objects.  So a fully faithful restriction of sections detects zero objects by the
values on the part of the base restricted to.

## Main results

* `InfinityCat.isZeroVertex_of_isFullyFaithful`
* `InfinityCat.isZeroVertex_coCartesianSections_of_values`
* `InfinityCat.isZeroVertex_of_restriction_values`
* `InfinityCat.isFibreZero_eval_of_edge`: zero values spread along the edges of the base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- A fully faithful map out of an infinity-category with a zero object reflects zero objects. -/
theorem isZeroVertex_of_isFullyFaithful {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {F : C ⟶ D} (hF : Quasicategory.IsFullyFaithful F) (h₀ : ∃ z, IsZeroVertex C z) {x : C _⦋0⦌}
    (hx : IsZeroVertex D (F.app _ x)) : IsZeroVertex C x := by
  obtain ⟨z, hz⟩ := h₀
  have hz' := isZero_hoObj hz
  have := faithful_mapHomotopyCategory_of_isFullyFaithful hF
  have hsub : ∀ a b : hoObj x ⟶ hoObj x, a = b := fun a b =>
    (Truncated.mapHomotopyCategory ((truncation 2).map F)).map_injective
      ((isZero_hoObj hx).eq_of_src _ _)
  exact isZeroVertex_of_iso
    ⟨hz'.to_ _, hz'.from_ _, hz'.eq_of_src _ _, hsub _ _⟩ hz

variable {K K' X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} (hq : IsCoCartesianFibration q)
  (hfib : ∀ s, ∃ w, IsZeroVertex (fibre q s : SSet.{u}) w)
  (hzero : ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → IsFibreZero q (X.δ 1 e) →
    IsFibreZero q (X.δ 0 e))

include hq hfib hzero

/-- **A coCartesian section with zero values is zero.** -/
theorem isZeroVertex_coCartesianSections_of_values (v : K ⟶ S) {g : K ⊗ Δ[0] ⟶ S}
    (hg : g = fst _ _ ≫ v) {x : (coCartesianSections q g : SSet.{u}) _⦋0⦌}
    (hx : ∀ c : K _⦋0⦌, IsFibreZero q ((coCartesianSectionsEval q g c).app _ x)) :
    IsZeroVertex (coCartesianSections q g : SSet.{u}) x := by
  subst hg
  have := hq.1
  let P : Set (((ihom K).obj X) _⦋0⦌) :=
    {s | ∀ e : K _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv K X).symm s).app _ e)}
  let e := fullSectionsIsoCoCartesianSections q v
  have hval : ∀ (y : (coCartesianSections q (fst K Δ[0] ≫ v) : SSet.{u}) _⦋0⦌) (c : K _⦋0⦌),
      ((fullSectionsValue q v P c).app _ (e.inv.app _ y)).1 =
        (coCartesianSectionsEval q (fst K Δ[0] ≫ v) c).app _ y := fun y c => by
    rw [fullSectionsValue_app_val]
    refine (congrArg (fun φ : K ⟶ X => φ.app (op ⦋0⦌) c)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry
        ((coCartesianSections q (fst K Δ[0] ≫ v)).ι ≫ fst _ _) y)).trans ?_
    exact congrArg ((MonoidalClosed.uncurry
      ((coCartesianSections q (fst K Δ[0] ≫ v)).ι ≫ fst _ _)).app _)
      (Prod.ext (const_app_vertex c y).symm (const_app_vertex y c))
  have hzeros : ∀ c, IsZeroVertex (fibre q (v.app _ c) : SSet.{u})
      ((fullSectionsValue q v P c).app _ (e.inv.app _ x)) := fun c =>
    IsFibreZero.isZeroVertex (by rw [hval]; exact hx c)
  obtain ⟨o, ho, hok⟩ := exists_isZeroVertex_fullSections hq hfib hzero v P fun y _ hy => by
    intro a
    rw [Equiv.symm_apply_apply]
    exact hy a
  have := quasicategory_fullSections_of_quasicategory (q := q) (u := v) (P := P)
  obtain ⟨f⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge (e.inv.app _ x)
  obtain ⟨I⟩ := (isInvertibleEdge_fullSections f fun c => by
    have h₁ : IsZeroVertex (fibre q (v.app _ c) : SSet.{u})
        ((fullSectionsValue q v P c).app _ o) :=
      IsFibreZero.isZeroVertex (by rw [fullSectionsValue_app_val]; exact hok c)
    exact ((isStronglyFinal_iff_isHomTerminal _).2 h₁.2).isInvertibleEdge
      ((isStronglyFinal_iff_isHomTerminal _).2 (hzeros c).2) _).nonempty_invStruct
  have h := isZeroVertex_of_invStruct ho I
  exact (⟨inferInstance, fun g _ => ⟨g ≫ e.hom, by simp⟩⟩ :
    IsFullInclusion e.inv).isZeroVertex_of_app (a := x) h

/-- **A fully faithful restriction detects zero sections by their values.** -/
theorem isZeroVertex_of_restriction_values (v : K ⟶ S) {g : K ⊗ Δ[0] ⟶ S} (hg : g = fst _ _ ≫ v)
    (a : K' ⟶ K) [Quasicategory (coCartesianSections q g : SSet.{u})]
    [Quasicategory (coCartesianSections q (a ▷ Δ[0] ≫ g) : SSet.{u})]
    (hres : Quasicategory.IsFullyFaithful (coCartesianSectionsRestrict q g a))
    (h₀ : ∃ z, IsZeroVertex (coCartesianSections q g : SSet.{u}) z)
    {x : (coCartesianSections q g : SSet.{u}) _⦋0⦌}
    (hx : ∀ c : K' _⦋0⦌, IsFibreZero q ((coCartesianSectionsEval q g (a.app _ c)).app _ x)) :
    IsZeroVertex (coCartesianSections q g : SSet.{u}) x := by
  refine isZeroVertex_of_isFullyFaithful hres h₀
    (isZeroVertex_coCartesianSections_of_values hq hfib hzero (a ≫ v) ?_ fun c => ?_)
  · rw [hg, ← Category.assoc, whiskerRight_fst, Category.assoc]
  · have h := congrArg (fun φ : (coCartesianSections q g : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) x)
      (coCartesianSectionsRestrict_comp_eval q g a c)
    exact Eq.subst (motive := IsFibreZero q) h.symm (hx c)

omit [Quasicategory S] hq hfib in
/-- Zero values of a coCartesian section spread along the edges of its base. -/
theorem isFibreZero_eval_of_edge {g : K ⊗ Δ[0] ⟶ S}
    (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) {c c' : K _⦋0⦌} (e : Edge c c')
    (hc : IsFibreZero q ((coCartesianSectionsEval q g c).app _ x)) :
    IsFibreZero q ((coCartesianSectionsEval q g c').app _ x) := by
  let s : K ⟶ X := (homVertexEquiv K X).symm x.1.1
  have hval : ∀ d : K _⦋0⦌, (coCartesianSectionsEval q g d).app _ x = s.app _ d := fun d => by
    refine Eq.symm ((congrArg (fun φ : K ⟶ X => φ.app (op ⦋0⦌) d)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry
        ((coCartesianSections q g).ι ≫ fst _ _) x)).trans ?_)
    exact congrArg ((MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app _)
      (Prod.ext (const_app_vertex d x).symm (const_app_vertex x d))
  have he := x.2.2 (𝟙 _) e.edge
  rw [op_id, Functor.map_id_apply] at he
  rw [hval, ← (e.map s).tgt_eq]
  refine hzero _ he ?_
  rw [hval, ← (e.map s).src_eq] at hc
  exact hc

end InfinityCat

end

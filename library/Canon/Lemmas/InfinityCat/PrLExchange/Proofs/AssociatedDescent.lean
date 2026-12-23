import Canon.Lemmas.InfinityCat.CatElements.JointEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.MarkedDescent.Points
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport

/-!
# Descent to the end of an edge

If coCartesian sections over an edge descend to both of its ends, the functor associated to the edge
is an equivalence.

## Main results

* `InfinityCat.MarkedPair.isEquivalence_of_descends_ends`
* `InfinityCat.isEquivalence_functor_of_associated`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace MarkedPair

variable {K S X : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

/-- Sections over a point are the objects of the fibre. -/
theorem isIso_valueAt_point (hq : InnerFibration q) (v : Δ[0] ⟶ S) (c : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsIso (valueAt q v c) := by
  have hc : ∀ {L : SSet.{u}} (f : L ⟶ Δ[0]), f = SSet.const c := fun f =>
    stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨g, hg⟩ := exists_hom_sectionsAt (q := q) (g := fst _ Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) (snd Δ[0] _ ≫ (fibre q (v.app _ c)).ι) (by
      rw [Category.assoc, fibre_ι_comp, comp_const, baseAt_fst, hc (fst _ _), const_comp])
    fun e y => by
      rw [show e = (Δ[0] : SSet.{u}).σ 0 c from point_obj_eq _ _]
      exact (σ_naturality_apply (snd Δ[0] _ ≫ (fibre q (v.app _ c)).ι) 0
        ((c, y) : (Δ[0] ⊗ (fibre q (v.app _ c) : SSet.{u}) : SSet.{u}) _⦋0⦌)).symm ▸
          isCoCartesianEdge_σ hq _
  refine ⟨g, sectionsAt_hom_ext ?_, (cancel_mono (fibre q _).ι).1 ?_⟩
  · have e : snd Δ[0] (sectionsOver q v) ≫ lift (SSet.const c) (𝟙 _) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by rw [hc (_ ≫ fst _ _), hc (_ ≫ fst _ _)])
        (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hg, whiskerLeft_snd_assoc, valueAt,
      Subcomplex.lift_ι, reassoc_of% e, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [Category.assoc, comp_valueAt_ι, hg, lift_snd_assoc, Category.id_comp]

/-- If sections descend to a vertex, their value there is an equivalence. -/
theorem Descends.exists_value (hq : InnerFibration q) {v : K ⟶ S} {r : Δ[0] ⟶ K}
    (h : Descends q v r) {s : S _⦋0⦌} (hs : v.app _ (r.app _ (stdSimplex.obj₀Equiv.symm 0)) = s) :
    ∃ a : sectionsOver q v ⟶ (fibre q s : SSet.{u}), IsEquivalence a ∧
      a ≫ (fibre q s).ι =
        lift (SSet.const (r.app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫ familyOver q v := by
  subst hs
  refine ⟨valueAt q v _, ?_, Subcomplex.lift_ι _ _⟩
  have hv : IsEquivalence (valueAt q (r ≫ v) (stdSimplex.obj₀Equiv.symm 0)) := by
    have := isIso_valueAt_point hq (r ≫ v) (stdSimplex.obj₀Equiv.symm 0)
    have := quasicategory_sectionsOver hq (r ≫ v)
    exact isEquivalence_of_isIso _
  exact (congrArg (fun f : sectionsOver q v ⟶ (fibre q (v.app _ (r.app _ _)) : SSet.{u}) =>
    IsEquivalence f) (restriction_valueAt v r (stdSimplex.obj₀Equiv.symm 0))).mp
      (((descends_iff_isEquivalence rfl).1 h).comp hv)

/-- **A functor associated to an edge to whose ends sections descend is an equivalence.** -/
theorem isEquivalence_of_descends_ends (hq : IsCoCartesianFibration q) {s t : S _⦋0⦌}
    (f : Edge s t) {F : (fibre q s : SSet.{u}) ⟶ fibre q t} (hF : IsAssociatedFunctor q f F)
    (h₀ : Descends q (SSet.yonedaEquiv.symm f.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]))
    (h₁ : Descends q (SSet.yonedaEquiv.symm f.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1])) : IsEquivalence F := by
  let v : Δ[1] ⟶ S := SSet.yonedaEquiv.symm f.edge
  have hv : ∀ (i : Fin 2), (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]).app _
      (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm i := fun i => by
    simp
  obtain ⟨a, ha, ha'⟩ := h₀.exists_value hq.1 (s := s)
    ((congrArg (v.app _) (hv 0)).trans ((yonedaEquiv_symm_app_zero _).trans f.src_eq))
  obtain ⟨b, hb, hb'⟩ := h₁.exists_value hq.1 (s := t)
    ((congrArg (v.app _) (hv 1)).trans ((yonedaEquiv_symm_app_one _).trans f.tgt_eq))
  rw [hv] at ha' hb'
  have := hq.1
  have := quasicategory_fibre q t
  refine ha.of_comp_left (hb.of_areNaturallyEquivalent
    (hF.areNaturallyEquivalent_comp_of_transformation hq
      (h := lift (snd _ _) (fst _ _) ≫ familyOver q v) ⟨?_, fun k => ?_⟩ ?_ ?_).symm)
  · rw [Category.assoc, sectionFamily_comp, baseAt_fst, lift_fst_assoc]
  · rw [comp_lift_assoc, lift_snd, lift_fst, SSet.yonedaEquiv_comp]
    have e : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k)) =
        ((SSet.yonedaEquiv (𝟙 Δ[1]), (sectionsOver q v).σ 0 k) :
          (Δ[1] ⊗ sectionsOver q v : SSet.{u}) _⦋1⦌) :=
      Prod.ext rfl (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (sectionsOver q v).map φ.op k)
        (Subsingleton.elim _ _))
    exact e ▸ isCoCartesianEdge_sectionFamily (SSet.yonedaEquiv (𝟙 Δ[1])) k
  · rw [comp_lift_assoc, ι₀_snd, ι₀_fst, ha']
  · rw [comp_lift_assoc, ι₁_snd, ι₁_fst, hb']

end MarkedPair

/-- The functor that a diagram gives an edge is an equivalence if one associated to the edge is. -/
theorem isEquivalence_functor_of_associated {K : SSet.{u}}
    (D : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) {s t : K _⦋0⦌} (a : Edge s t)
    {F : (fibre (catElements.proj D) s : SSet.{u}) ⟶ fibre (catElements.proj D) t}
    (hF : IsAssociatedFunctor (catElements.proj D) a F) (h : IsEquivalence F) :
    IsEquivalence (CatInfty.functor ((Ulift.edgeUp a).map D)).hom := by
  obtain ⟨β, hβ, hc⟩ := exists_fibre_equivalence D
  exact (hβ t).of_comp_right (((hβ s).comp h).of_areNaturallyEquivalent (hc a F hF))

end InfinityCat

end

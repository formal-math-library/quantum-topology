import Canon.Lemmas.InfinityCat.ModuleUnit.UnitSection
import Canon.Lemmas.InfinityCat.RightFibrationSpheres

/-!
# The unit acts as the identity

An action after a unit section is naturally equivalent to the identity over the algebra and the
marked sets.  Both are ends of coCartesian edges merging the added point over one path in the
algebra; their starts agree up to a natural equivalence over it, as both are starts of lifts of
the same pairs along a trivial fibration.

## Main results

* `InfinityCat.IsSelfAction.areNaturallyEquivalentOver_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

namespace IsUnitSquare

variable {l : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ V} (h : IsCommutativeModule q s r)
  (hl : IsUnitSquare q s r l)
include h hl

/-- The module gets a further point along the first side of a unit square. -/
theorem exists_added :
    ∃ H : M ⊗ Δ[1] ⟶ M, H ≫ s = s ▷ Δ[1] ≫ nerveHomotopy MarkedFin.inclPoint ∧
      H ≫ r = lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫ l ∧
      ι₀ ≫ H = 𝟙 M ∧
      ∀ k : M _⦋0⦌, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) := by
  refine h.exists_homotopy_lift (𝟙 M) _ _ ?_ ?_ ?_ fun k => ?_
  · rw [Category.assoc, hl.1, ← comp_whiskerRight_assoc,
      show lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s ▷ Δ[1] =
        s ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), comp_whiskerRight_assoc]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (s ▷ Δ[1] ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ NMarked.collapse) (zero_nerveSquare _ _ _ _ _)))
  · refine ((ι₀_comp_assoc _ _).trans (congrArg (s ≫ ·)
      (ι₀_nerveHomotopy MarkedFin.inclPoint))).trans ?_
    exact (Category.comp_id s).trans (Category.id_comp s).symm
  · rw [ι₀_comp_assoc, hl.2.1, lift_fst_assoc, Category.id_comp]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hl.2.2.2 _

/-- Over a square that adds a point and sends it back, agreeing with forgetting it as pointed
sets, the module with a further point goes back to the module. -/
theorem exists_back {β : MarkedFin.addPoint.{u} ⟶ 𝟭 (MarkedFin.{u} Unit)}
    (hβ : MarkedFin.inclPoint ≫ β = 𝟙 _)
    (hcol : ∀ x, MarkedFin.collapse.map (β.app x) =
      MarkedFin.collapse.map (MarkedFin.forgetAdded.app x))
    {H₀ : M ⊗ Δ[1] ⟶ M} (hH₀s : H₀ ≫ s = s ▷ Δ[1] ≫ nerveHomotopy MarkedFin.inclPoint)
    (hH₀r : H₀ ≫ r = lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫ l)
    (hH₀₀ : ι₀ ≫ H₀ = 𝟙 M)
    (hH₀c : ∀ k : M _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H₀))) :
    ∃ H : M ⊗ Δ[1] ⟶ M, H ≫ s = s ▷ Δ[1] ≫ nerveHomotopy β ∧ H ≫ r = ι₁ ≫ l ∧
      ι₀ ≫ H = ι₁ ≫ H₀ ∧ ι₁ ≫ H = 𝟙 M ∧
      ∀ k : M _⦋0⦌, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hs := h.isCoCartesianFibration.1
  let SQ : (NMarked.{u} Unit ⊗ Δ[1]) ⊗ Δ[1] ⟶ NMarked.{u} Unit :=
    nerveSquare (𝟙 (𝟭 (MarkedFin.{u} Unit))) β MarkedFin.inclPoint
      (𝟙 (𝟭 (MarkedFin.{u} Unit))) ((Category.id_comp _).trans hβ.symm)
  have hSQ : SQ ≫ NMarked.collapse = forgetAddedSquare ≫ NMarked.collapse :=
    nerveSquare_comp_nerveMap _ _ _ _ _ _ _ MarkedFin.collapse hcol
  let A := cylinderEnds M
  have hdeg : ∀ k : M _⦋0⦌, IsCoCartesianEdge s
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ fst M Δ[1])) := fun k => by
    rw [lift_fst]
    exact (component_fst_comp (𝟙 M) k) ▸ isCoCartesianEdge_σ hs _
  obtain ⟨L, hL₁, hL₂, hL₃, hL₄, hL₅⟩ := h.exists_homotopy_lift_of_mono A.ι (fst M Δ[1])
    (s ▷ Δ[1] ▷ Δ[1] ≫ SQ) l (by rw [hl.1, Category.assoc, hSQ])
    (by
      refine (ι₀_comp_assoc _ _).trans ((congrArg (s ▷ Δ[1] ≫ ·) ((ι₀_nerveSquare _ _ _ _ _).trans
        ((nerveHomotopy_id _).trans (Category.comp_id _)))).trans ?_)
      exact whiskerRight_fst _ _)
    hl.2.1 (cylinderEnds.desc ![H₀, fst M Δ[1]])
    (cylinderEnds.hom_ext fun j => by
      rw [cylinderEnds.incl_desc_assoc, ← comp_whiskerRight_assoc, cylinderEnds.incl_ι,
        ← comp_whiskerRight_assoc,
        show lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ s ▷ Δ[1] =
          s ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), comp_whiskerRight_assoc]
      fin_cases j
      · exact hH₀s.trans (congrArg (s ▷ Δ[1] ≫ ·) (zero_nerveSquare _ _ _ _ _).symm)
      · refine Eq.trans ?_ (congrArg (s ▷ Δ[1] ≫ ·) (((one_nerveSquare _ _ _ _ _).trans
          ((nerveHomotopy_id _).trans (Category.comp_id _))).symm))
        exact (whiskerRight_fst _ _).symm)
    (cylinderEnds.hom_ext fun j => by
      rw [cylinderEnds.incl_desc_assoc, ← comp_whiskerRight_assoc, cylinderEnds.incl_ι]
      fin_cases j
      · exact hH₀r
      · exact hl.2.2.1.symm)
    (cylinderEnds.hom_ext₀ fun j => by
      rw [← ι₀_comp_assoc, cylinderEnds.incl_desc, cylinderEnds.incl_ι_assoc, lift_fst]
      fin_cases j
      · exact hH₀₀
      · exact ι₀_fst _)
    (fun k => by
      rw [cylinderEnds.eq_incl k]
      generalize stdSimplex.asOrderHom k.1.2 0 = j
      rw [← const_comp, ← lift_whiskerRight_assoc, cylinderEnds.incl_desc]
      fin_cases j
      · exact hH₀c _
      · exact hdeg _)
    hl.2.2.2
  have hend : ∀ j : Fin 2, lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ ι₁ ≫ L =
      ι₁ ≫ ![H₀, fst M Δ[1]] j := fun j => by
    rw [← cylinderEnds.incl_ι_assoc, ← ι₁_comp_assoc A.ι, hL₃, ← ι₁_comp_assoc,
      cylinderEnds.incl_desc]
  refine ⟨ι₁ ≫ L, ?_, ?_, hend 0, (hend 1).trans (ι₁_fst _), fun k => ?_⟩
  · rw [Category.assoc, hL₁, ι₁_comp_assoc]
    exact congrArg (s ▷ Δ[1] ≫ ·) (ι₁_nerveSquare _ _ _ _ _)
  · rw [Category.assoc, hL₂]
  · rw [SSet.yonedaEquiv_comp]
    refine isCoCartesianEdge_app_end hs L _ ?_ hL₅
    rw [hL₄, ← SSet.yonedaEquiv_comp]
    exact hdeg k

end IsUnitSquare

namespace IsSelfAction

variable {h : IsCommutativeModule q s r} {act : selfDomain q s r ⟶ M} (ha : IsSelfAction h act)
  {i : M ⟶ selfDomain q s r} (hi : IsUnitSection i)
include ha hi

/-- An action after a unit section is naturally equivalent to the identity over the algebra. -/
theorem areNaturallyEquivalentOver_comp :
    AreNaturallyEquivalentOver h.toAlgebraOver (i ≫ act) (𝟙 M) := by
  obtain ⟨hi₁, hi₂, l, hl, hi₃⟩ := hi
  obtain ⟨σ, hσ, ζ, hζs, hζr, hζ₀, hζc, rfl⟩ := ha
  obtain ⟨H₀, hH₀s, hH₀r, hH₀₀, hH₀c⟩ := hl.exists_added h
  obtain ⟨Hf, hfs, hfr, hf₀, hf₁, hfc⟩ := hl.exists_back h MarkedFin.inclPoint_forgetAdded
    (fun _ => rfl) hH₀s hH₀r hH₀₀ hH₀c
  obtain ⟨Hm, hms, hmr, hm₀, hm₁, hmc⟩ := hl.exists_back h MarkedFin.inclPoint_mergeAdded
    (fun x => funext fun (k : Fin (x.card + 1)) => by
      change (MarkedPos.sendLast (.marked ()) k).elem? = (MarkedPos.sendLast .base k).elem?
      induction k using Fin.lastCases <;> simp [MarkedPos.sendLast, MarkedPos.elem?])
    hH₀s hH₀r hH₀₀ hH₀c
  have hib : ∀ (γ : MarkedFin.promote.{u} ⟶ MarkedFin.relabel NMarked.keepSnd),
      i ▷ Δ[1] ≫ selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy γ =
        s ▷ Δ[1] ≫ NMarked.relabel MarkedFin.asSecondIndex ▷ Δ[1] ≫ nerveHomotopy γ := fun γ => by
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    rw [hi₁]
    exact comp_whiskerRight_assoc _ _ _ _
  have hpair : Hf ≫ h.toAlgebraOver = i ▷ Δ[1] ≫ promotedLifts.pairHomotopy q s r := by
    apply pullback.hom_ext
    · simp only [promotedLifts.pairHomotopy, Category.assoc, pullback.lift_fst]
      rw [hfr, ← comp_whiskerRight_assoc, hi₃]
    · simp only [promotedLifts.pairHomotopy, Category.assoc, pullback.lift_snd]
      rw [hfs]
      refine Eq.trans ?_ (hib _).symm
      exact congrArg (s ▷ Δ[1] ≫ ·) NMarked.asSecond_forgetPromoted.symm
  obtain ⟨S, hS, -, hSd⟩ :=
    promotedLifts.exists_lift_of_homotopy h i Hf hpair (hf₁.trans hi₂.symm) hfc
  -- the two lifts of the pairs are naturally equivalent over them
  obtain ⟨Θ, hΘA, hΘd⟩ := exists_lift_of_rlp_mono (promotedLifts.rlp_toDomain h) (cylinderEnds M).ι
    (cylinderEnds.glue ![i ≫ σ, S]) (fst M Δ[1] ≫ i)
    (cylinderEnds.hom_ext₀ fun j => by
      rw [cylinderEnds.incl_glue_assoc, cylinderEnds.incl_ι_assoc, lift_fst_assoc,
        Category.id_comp]
      fin_cases j
      · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hσ).trans (Category.comp_id i))
      · exact hSd)
  have hΘ : ∀ j : Fin 2, lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Θ =
      ![i ≫ σ, S] j := fun j => by
    rw [← cylinderEnds.incl_ι_assoc, hΘA, cylinderEnds.incl_glue]
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration (promotedLifts.toBase s) :=
    (TransformationArrows.isCoCartesianFibration_toBase h.isCoCartesianFibration).1
  have : Quasicategory (promotedLifts s) := quasicategory_of_innerFibration (promotedLifts.toBase s)
  have := h.isIsofibration.2.2.1
  let θ : M ⊗ Δ[1] ⟶ M := Θ ≫ ι₀ ≫ promotedLifts.homotopy s
  have h₀ : AreNaturallyEquivalentOver h.toAlgebraOver (ι₀ ≫ i ▷ Δ[1] ≫ ζ) (ι₀ ≫ Hm) := by
    refine areNaturallyEquivalentOver_of_transformation θ ?_ ?_ ?_ fun k => ?_
    · rw [ι₀_comp_assoc, hζ₀, ← Category.assoc i σ]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ι₀ ≫ promotedLifts.homotopy s) (hΘ 0))
    · rw [hm₀, ← hf₀, ← hS, ι₀_comp_assoc]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ι₀ ≫ promotedLifts.homotopy s) (hΘ 1))
    · have key : θ ≫ h.toAlgebraOver =
          fst M Δ[1] ≫ i ≫ ι₀ ≫ promotedLifts.pairHomotopy q s r := by
        simp only [θ, Category.assoc]
        rw [← promotedLifts.toDomain_pairHomotopy h, ι₀_comp_assoc, reassoc_of% hΘd]
      rw [key, ι₀_comp_assoc, hζ₀]
      refine congrArg (fst M Δ[1] ≫ ·) ?_
      simp only [Category.assoc]
      rw [← promotedLifts.toDomain_pairHomotopy h, ι₀_comp_assoc, reassoc_of% hσ]
    · let e := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ Θ))
      obtain ⟨I⟩ := (isRightFibration_of_trivialFibration _ fun m => promotedLifts.rlp_toDomain h _
        (MorphismProperty.monomorphisms.infer_property _)).invStruct_of_degenerate e (t := i.app _ k)
        (by
          change (promotedLifts.toDomain h).app _ (SSet.yonedaEquiv _) = _
          rw [← SSet.yonedaEquiv_comp, Category.assoc, hΘd, component_fst_comp])
      refine isInvertibleEdge_of_edge_eq ?_ (IsInvertibleEdge.map
        ((isInvertibleEdge_iff_edge e).2 ⟨I.ofEq rfl⟩) (ι₀ ≫ promotedLifts.homotopy s))
      change (ι₀ ≫ promotedLifts.homotopy s).app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp]
      exact congrArg SSet.yonedaEquiv (Category.assoc _ _ _)
  have hends := h.areNaturallyEquivalentOver_ends (H := i ▷ Δ[1] ≫ ζ) (H' := Hm)
    (fun k => by rw [lift_whiskerRight_assoc, const_comp]; exact hζc _) hmc ?_ ?_ h₀
  · rwa [ι₁_comp_assoc, hm₁] at hends
  · rw [Category.assoc, hζs, hms]
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    rw [hi₁]
    exact (comp_whiskerRight_assoc _ _ _ _).trans
      (congrArg (s ▷ Δ[1] ≫ ·) NMarked.asSecond_mergePromoted)
  · rw [Category.assoc, hζr, hmr, ← hi₃, comp_whiskerRight_assoc,
      ← promotedLifts.toSelf_homotopy h, ← comp_whiskerRight_assoc σ,
      ← promotedLifts.toDomain_fstVar h, reassoc_of% hσ]

end IsSelfAction

end InfinityCat

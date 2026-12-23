import Canon.Lemmas.InfinityCat.MappingBaseChange
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Mapping objects along a map of bases, as a pullback

Let `s : S' ⟶ S` have unique lifts from the first vertex.  The mapping object commutes with
pulling back both families along `s`: arrows of `S'` out of a point are the arrows of `S` out of
its image, so if `N'` is the pullback of `N` and `W'` that of `W`, the mapping object over `S'` is
the pullback of the one over `S`.

## Main results

* `InfinityCat.mappingFibration.isIso_triplesLift`: the triples agree.
* `InfinityCat.mappingFibration.isPullback_pushBase`: the pullback.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.mappingFibration

variable {S S' : SSet.{u}} {s : S' ⟶ S} (hs : IsDiscreteLeftFibration s) {N W : Over S}
  {N' W' : Over S'}

/-- When the new family is the pullback of the old one, so are the triples. -/
theorem isIso_triplesLift (g : (Over.pullback s).obj N ⟶ N') [IsIso g] {K : SSet.{u}}
    (σ : K ⟶ S') (τ : K ⟶ S) (h : σ ≫ s = τ) : IsIso (triplesLift hs g σ τ h) := by
  have hg : (inv g).left ≫ g.left = 𝟙 _ :=
    congrArg CommaMorphism.left (IsIso.inv_hom_id g)
  have hg' : g.left ≫ (inv g).left = 𝟙 _ :=
    congrArg CommaMorphism.left (IsIso.hom_inv_id g)
  have hw : (inv g).left ≫ pullback.snd N.hom s = N'.hom := Over.w (inv g)
  let ψ : pullback (pullback.snd σ (arrowSource S') ≫ arrowTarget S') N'.hom ⟶
      pullback (pullback.snd τ (arrowSource S) ≫ arrowTarget S) N.hom :=
    pullback.lift
      (pullback.lift (pullback.fst _ _ ≫ pullback.fst σ (arrowSource S'))
        (pullback.fst _ _ ≫ pullback.snd σ (arrowSource S') ≫ (ihom (Δ[1] : SSet.{u})).map s)
        (by
          rw [← h, Category.assoc, pullback.condition_assoc, Category.assoc, Category.assoc,
            show (ihom (Δ[1] : SSet.{u})).map s ≫ arrowSource S = arrowSource S' ≫ s from
              map_evalAt s _]))
      (pullback.snd _ _ ≫ (inv g).left ≫ pullback.fst N.hom s)
      (by
        simp only [Category.assoc]
        rw [pullback.lift_snd_assoc, pullback.condition, reassoc_of% hw, ← pullback.condition_assoc]
        simp only [Category.assoc]
        rw [show (ihom (Δ[1] : SSet.{u})).map s ≫ arrowTarget S = arrowTarget S' ≫ s from
              map_evalAt s _])
  refine ⟨ψ, ?_, ?_⟩
  · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · simp only [ψ, triplesLift, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.id_comp]
    · simp only [ψ, triplesLift, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, liftedArrow, hs.arrowsLift_map,
        Category.id_comp]
    · simp only [ψ, triplesLift, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.id_comp]
      rw [reassoc_of% hg', pullback.lift_fst]
  · have e : ψ ≫ liftedArrow hs N σ τ h = pullback.fst _ _ ≫ pullback.snd σ (arrowSource S') := by
      refine hs.arrows_hom_ext ?_ ?_
      · rw [Category.assoc, liftedArrow_source]
        simp only [ψ, Category.assoc, pullback.lift_fst_assoc]
        rw [pullback.condition]
      · simp only [ψ, liftedArrow, Category.assoc, hs.arrowsLift_map, pullback.lift_snd,
          pullback.lift_fst_assoc]
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · simp only [ψ, triplesLift, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.id_comp]
    · simp only [triplesLift, Category.assoc, pullback.lift_snd, pullback.lift_fst,
        Category.id_comp]
      exact e
    · simp only [triplesLift, Category.assoc, pullback.lift_snd, Category.id_comp]
      refine Eq.trans ?_ ((congrArg (pullback.snd _ _ ≫ ·) hg).trans (Category.comp_id _))
      simp only [← Category.assoc]
      refine congrArg (· ≫ g.left) (pullback.hom_ext ?_ ?_)
      · simp only [ψ, Category.assoc, pullback.lift_fst, pullback.lift_snd]
      · simp only [Category.assoc, pullback.lift_snd, hw]
        rw [reassoc_of% e, ← pullback.condition]

/-- **The mapping object commutes with change of the base** along a map with unique lifts from
the first vertex. -/
theorem isPullback_pushBase (g : (Over.pullback s).obj N ⟶ N') [IsIso g]
    (w : (Over.map s).obj W' ⟶ W) (hw : IsPullback w.left W'.hom W.hom s) :
    IsPullback (pushBase hs g w).left (mappingFibration N' W').hom (mappingFibration N W).hom
      s := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  refine (Types.isPullback_iff _ _ _ _).2
    ⟨(congrArg (fun f => f.app n) (Over.w (pushBase hs g w))), ?_, ?_⟩
  · intro x y ⟨hxy, hb⟩
    have hb' : Sigma.fst x = Sigma.fst y := SSet.yonedaEquiv.injective hb
    obtain ⟨σ, a⟩ := x
    obtain ⟨σ', b⟩ := y
    obtain rfl : σ = σ' := hb'
    have h := eq_of_heq (Sigma.mk.inj_iff.1 hxy).2
    have h' := congrArg CommaMorphism.left h
    have := isIso_triplesLift hs g σ (σ ≫ s) rfl
    have h'' : a.left ≫ w.left = b.left ≫ w.left :=
      (cancel_epi (triplesLift hs g σ (σ ≫ s) rfl)).1 h'
    exact congrArg (MappingSimplex.mk σ)
      (Over.OverMorphism.ext (hw.hom_ext h'' ((Over.w a).trans (Over.w b).symm)))
  · intro x b hxb
    let σ := SSet.yonedaEquiv.symm b
    obtain ⟨τ, a⟩ := x
    obtain rfl : σ ≫ s = τ := SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg (s.app n) (SSet.yonedaEquiv.apply_symm_apply b)).trans hxb.symm))
    have := isIso_triplesLift hs g σ (σ ≫ s) rfl
    let T := triplesLift hs g σ (σ ≫ s) rfl
    have hc : (inv T ≫ a.left) ≫ W.hom =
        (pullback.snd (pullback.snd σ (arrowSource S') ≫ arrowTarget S') N'.hom ≫ N'.hom) ≫ s := by
      rw [← cancel_epi T, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc T,
        triplesLift_snd]
      exact (Over.w a).trans (liftedArrow_target hs N σ _ rfl).symm
    refine ⟨MappingSimplex.mk σ (Over.homMk (hw.lift _ _ hc) (hw.lift_snd _ _ hc)), ?_,
      SSet.yonedaEquiv.apply_symm_apply b⟩
    refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext ?_)
    change T ≫ hw.lift _ _ hc ≫ w.left = a.left
    rw [hw.lift_fst, IsIso.hom_inv_id_assoc]

end InfinityCat.mappingFibration

end

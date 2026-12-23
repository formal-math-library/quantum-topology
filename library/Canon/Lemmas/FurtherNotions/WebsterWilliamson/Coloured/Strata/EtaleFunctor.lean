import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.SmoothBaseChange

/-!
# Functors between charts that keep étale covers

A functor from the charts of one quotient stack to those of another one is continuous, if it keeps
étale morphisms, their base changes and covers. Sheaves with natural retractions for étale covers
have inverse images with natural retractions.

## Main definitions

* `WebsterWilliamson.QuotientStack.IsEtaleFunctor u`: the functors.

## Main results

* `WebsterWilliamson.QuotientStack.IsEtaleFunctor.isContinuous`
* `WebsterWilliamson.QuotientStack.IsEtaleFunctor.hasRetractions_comp`
-/

open CategoryTheory Limits StatementNotions.EtaleCohomology FurtherNotions.WebsterWilliamson

namespace WebsterWilliamson.QuotientStack

open Chart

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- A functor between the charts of two quotient stacks keeps étale covers, if it keeps étale
morphisms and their base changes, and if each point of the image of a chart belongs to a point of
the chart, such that the images of étale neighbourhoods are neighbourhoods. -/
structure IsEtaleFunctor (u : Chart S F ⥤ Chart T F) : Prop where
  isEtale {p q : Chart S F} {f : p ⟶ q} : IsEtale f → IsEtale (u.map f)
  isBaseChange {p q r s : Chart S F} {h' : s ⟶ p} {f' : s ⟶ q} {g : p ⟶ r} {h : q ⟶ r} :
    IsBaseChange h' f' g h → IsBaseChange (u.map h') (u.map f') (u.map g) (u.map h)
  exists_point (p : Chart S F) (P : PrimeSpectrum (u.obj p).ring) : ∃ P' : PrimeSpectrum p.ring,
    ∀ (q : Chart S F) (f : q ⟶ p), P' ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) →
      P ∈ Set.range (PrimeSpectrum.comap (u.map f).algHom.toRingHom)

namespace IsEtaleFunctor

variable {u : Chart S F ⥤ Chart T F} (hu : IsEtaleFunctor u)

include hu

theorem coverPreserving : CoverPreserving (etaleTopology S F) (etaleTopology T F) u where
  cover_preserve {p R} hR P := by
    obtain ⟨P', hP'⟩ := hu.exists_point p P
    obtain ⟨q, f, hf, hf', hP⟩ := hR P'
    exact ⟨_, _, Sieve.image_mem_functorPushforward _ _ hf, hu.isEtale hf', hP' q f hP⟩

theorem isContinuous : u.IsContinuous (etaleTopology S F) (etaleTopology T F) where
  op_comp_isSheaf_of_types G X R hR := by
    have hG := (isSheaf_iff_isSheaf_of_type _ _).1 G.2
    let E : Presieve X := fun Y g ↦ R g ∧ IsEtale g
    have : E.HasPairwisePullbacks := ⟨fun {Y Z} f hf g hg ↦ by
      obtain ⟨s, h', f', hh', H⟩ := hg.2.exists_isBaseChange f
      exact (H.isPullback hh' hg.2).hasPullback⟩
    have : u.PreservesPairwisePullbacks E := ⟨fun Y Z f g _ hg ↦ by
      obtain ⟨s, h', f', hh', H⟩ := hg.2.exists_isBaseChange f
      exact preservesLimit_of_preserves_limit_cone (H.isPullback hh' hg.2).isLimit
        ((isLimitMapConePullbackConeEquiv _ H.1).symm
          ((hu.isBaseChange H).isPullback (hu.isEtale hh') (hu.isEtale hg.2)).isLimit)⟩
    have hE : Sieve.generate E ∈ etaleTopology S F X := fun P ↦ by
      obtain ⟨q, f, h₁, h₂, h₃⟩ := hR P
      exact ⟨q, f, Sieve.le_generate E q f ⟨h₁, h₂⟩, h₂, h₃⟩
    refine Presieve.isSheafFor_subsieve_aux _ (S := Sieve.generate E)
      ((Sieve.generate_le_iff _ _).2 fun _ _ h ↦ h.1) ?_ fun Y f _ ↦ ?_
    · rw [← Presieve.isSheafFor_iff_generate,
        Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks,
        Presieve.isSheafFor_iff_generate, Sieve.generate_map_eq_functorPushforward]
      exact hG _ (hu.coverPreserving.cover_preserve hE)
    · intro x y₁ y₂ hy₁ hy₂
      apply (hG.isSeparated _ (hu.coverPreserving.cover_preserve
        ((etaleTopology S F).pullback_stable f hE))).ext
      rintro Y _ ⟨Z, g, h, hg, rfl⟩
      simpa using! congrArg _ ((hy₁ g hg).trans (hy₂ g hg).symm)

/-- Presheaves with natural retractions for étale covers have inverse images with natural
retractions. -/
theorem hasRetractions_comp {R : Type} [CommRing R] {I : (Chart T F)ᵒᵖ ⥤ ModuleCat.{0} R}
    (hI : HasRetractions (etaleCovers T F) I) : HasRetractions (etaleCovers S F) (u.op ⋙ I) := by
  rintro p _ ⟨ι, _, q, f, hf, hcov, rfl⟩
  have hf' (i : ι) : IsEtale (u.map (f i)) := hu.isEtale (hf i)
  obtain ⟨r⟩ := hI _ _ ⟨ι, ‹_›, _, _, hf', fun P ↦ by
    obtain ⟨P', hP'⟩ := hu.exists_point p P
    exact (hcov P').imp fun i ↦ hP' _ _, rfl⟩
  have H (i : ι) (E : Over p) := hu.isBaseChange ((hf i).isBaseChange E) |>.isPullback
    (hu.isEtale ((hf i).isEtale_projection E)) (hf' i)
  refine nonempty_retraction_comp (u := u) (T := etaleCoverFunctor hf)
    (T' := etaleCoverFunctor hf') (a := id)
    (fun i E ↦ (H i E).lift _ _ ((hf' i).isPullback ((Over.post u).obj E)).w)
    (fun i E ↦ (H i E).lift_fst _ _ _) (fun i E E' g ↦ (H i E').hom_ext ?_ ?_) r
  · have h₁ := (hf' i).baseChangeMap_projection ((Over.post u).map g)
    have h₂ := (u.map_comp _ _).symm.trans ((congrArg u.map
      ((hf i).baseChangeMap_projection g)).trans (u.map_comp _ _))
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((H i E').lift_fst _ _ _)).trans <|
      h₁.trans <| (congrArg (· ≫ _) ((H i E).lift_fst _ _ _)).symm.trans <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₂).symm.trans (Category.assoc _ _ _).symm
  · have h₁ := (hf' i).baseChangeMap_toSource ((Over.post u).map g)
    have h₂ := (u.map_comp _ _).symm.trans (congrArg u.map ((hf i).baseChangeMap_toSource g))
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((H i E').lift_snd _ _ _)).trans <|
      h₁.trans <| ((H i E).lift_snd _ _ _).symm.trans <| (congrArg (_ ≫ ·) h₂).symm.trans
        (Category.assoc _ _ _).symm

end IsEtaleFunctor

end WebsterWilliamson.QuotientStack

import Canon.FoamCategories.Webster.Cups
import Canon.Lemmas.FurtherTheory.Webster.CapAdjunction
import Canon.Lemmas.FurtherTheory.Webster.EmptyRowBimodule
import Canon.Lemmas.FloerLinks.Webster.Moves.CastBlocks

/-!
# A cap over the empty row is the evaluation

A functor of a cap with no strand outside it is, on the block that it does not send to zero, the
evaluation of Webster's Definition 7.4: the left adjoint of the linear maps out of the module of the
box.

## Main results

* `FurtherTheory.WebsterCups.exists_adjunction_of_isCap`: the adjunction, for any two red strands.
* `FurtherTheory.WebsterCups.exists_isEvaluationFunctor_of_isCap`: the case of dual weights.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FurtherTheory.WebsterCups

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (HasUpperResolutions castBlock evalEqIso)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] {w : List I}

/-- The adjunction of a bimodule that is the module of the box, along a renaming of the blocks. -/
theorem nonempty_castBlock_adjunction {lam mu : I → ℕ}
    (hres : HasUpperResolutions C Q D ![lam, mu] (content C w lam)) {ν : Multiset I}
    {ls : Fin 0 → I → ℕ} (hν : ν = content C w lam) (hls : ls = Fin.elim0)
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ![lam, mu] ν) (grading C Q D ls 0) ℤ}
    {K : ScaledDerivedCategory C Q D ![lam, mu] ν ⥤ ScaledDerivedCategory C Q D ls 0}
    (hK : IsDerivedTensor P K) (u : P.carrier ≃+ pairModule C Q D w lam mu)
    (hu : ∀ a p, u (a • p) = blockEquiv Q ![lam, mu] hν a • u p)
    (hdeg : ∀ n p, p ∈ P.deg n ↔ u p ∈ (pairModule C Q D w lam mu).deg n) :
    Nonempty (castBlock C Q D rfl hν.symm ⋙ K ⋙ castBlock C Q D hls rfl ⊣
      derivedHom C Q D w lam mu 0 0) := by
  subst hν hls
  obtain ⟨a⟩ := nonempty_adjunction_derivedHom hres hK u hu hdeg
  exact ⟨a.ofNatIsoLeft ((Functor.leftUnitor _ ≪≫ Functor.rightUnitor K).symm)⟩

variable [DecidableEq I]

/-- The reflected bimodule of a coevaluation over the empty row is the module of the box. -/
theorem exists_capBimodule_equiv {lam mu : I → ℕ}
    (hν : 0 + capContent C w ![lam, mu] (0 : Fin 1) = content C w lam) :
    ∃ u : (capBimodule C Q D w ![lam, mu] (0 : Fin 1) 0).carrier ≃+ pairModule C Q D w lam mu,
      (∀ a p, u (a • p) = blockEquiv Q ![lam, mu] hν a • u p) ∧
      ∀ n p, p ∈ (capBimodule C Q D w ![lam, mu] (0 : Fin 1) 0).deg n ↔
        u p ∈ (pairModule C Q D w lam mu).deg n := by
  let N := coevaluationBimodule C Q D w ![lam, mu] (0 : Fin 1) 0
  let e : pairModule C Q D w lam mu ≃+ N := pairEquiv Q C D w lam mu
  have he : ∀ n x, x ∈ (pairModule C Q D w lam mu).deg n → e x ∈ N.deg n := fun _ _ =>
    pairEquiv_mem_deg Q C D w lam mu
  refine ⟨{ toFun := fun p => e.symm p.1
            invFun := fun x => ⟨e x, ?_⟩
            left_inv := fun p => Subtype.ext (e.apply_symm_apply p.1)
            right_inv := e.symm_apply_apply
            map_add' := fun p q => map_add e.symm p.1 q.1 }, fun a p => ?_,
    fun n p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · exact (congrArg (· • e x) (map_one (Algebra.TensorProduct.comm k _ _))).trans (one_smul _ _)
  · refine e.symm_apply_eq.2 (Eq.symm ?_)
    exact (congrArg (fun b => e (b • e.symm p.1))
      (emptyRowEquiv_one_tmul Q C w lam mu a).symm).trans
        ((pairEquiv_smul Q C D w lam mu _ _).trans (congrArg _ (e.apply_symm_apply p.1)))
  · have h1 : GradedModule.component N.isInternal n (e (e.symm p.1)) = e (e.symm p.1) :=
      GradedModule.component_of_mem N.isInternal ((e.apply_symm_apply p.1).symm ▸ hp)
    have h2 := component_map (pairModule C Q D w lam mu).isInternal N.isInternal (e : _ →+ N) he n
      (e.symm p.1)
    exact (e.injective (h2.symm.trans h1)) ▸ GradedModule.component_mem _ n _
  · exact Eq.mp (congrArg (· ∈ N.deg n) (e.apply_symm_apply p.1)) (he n _ hp)

/-- A cap over the empty row is left adjoint to the linear maps out of the module of its box. -/
theorem exists_adjunction_of_isCap {lam mu : I → ℕ}
    (hres : HasUpperResolutions C Q D ![lam, mu] (content C w lam))
    {Φ : Cat C Q D ![lam, mu] ⥤ Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q w ![lam, mu] (0 : Fin 1) Φ) :
    ∃ E : ScaledDerivedCategory C Q D ![lam, mu] (content C w lam) ⥤
        ScaledDerivedCategory C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0,
      Nonempty (E ⊣ derivedHom C Q D w lam mu 0 0) ∧
      Nonempty (Φ ⋙ Pi.eval _ (0 : Multiset I) ⋙ castBlock C Q D
            (Subsingleton.elim (![lam, mu] ∘ gapSkip (0 : Fin 1)) Fin.elim0)
            (rfl : (0 : Multiset I) = 0) ≅
        Pi.eval _ (content C w lam) ⋙ E) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h 0
  have hν : 0 + capContent C w ![lam, mu] (0 : Fin 1) = content C w lam := zero_add _
  obtain ⟨u, hu, hdeg⟩ := exists_capBimodule_equiv (Q := Q) (D := D) hν
  refine ⟨_, nonempty_castBlock_adjunction hres hν
      (Subsingleton.elim (![lam, mu] ∘ gapSkip (0 : Fin 1)) Fin.elim0) hK u hu hdeg, ?_⟩
  let e' : Φ ⋙ Pi.eval _ (0 : Multiset I) ≅
      (Pi.eval _ (content C w lam) ⋙ castBlock C Q D rfl hν.symm) ⋙ K :=
    e ≪≫ Functor.isoWhiskerRight (evalEqIso hν.symm).symm K
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e' _ ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _)⟩

/-- **A cap over the empty row is the evaluation.** -/
theorem exists_isEvaluationFunctor_of_isCap [Fintype I] {lam : I → ℕ}
    (hres : HasUpperResolutions C Q D ![dualWeight C w lam, lam]
      (content C w (dualWeight C w lam)))
    {Φ : Cat C Q D ![dualWeight C w lam, lam] ⥤
      Cat C Q D (![dualWeight C w lam, lam] ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q w ![dualWeight C w lam, lam] (0 : Fin 1) Φ) :
    ∃ E, IsEvaluationFunctor C Q D w lam E ∧
      Nonempty (Φ ⋙ Pi.eval _ (0 : Multiset I) ⋙ castBlock C Q D
            (Subsingleton.elim (![dualWeight C w lam, lam] ∘ gapSkip (0 : Fin 1)) Fin.elim0)
            (rfl : (0 : Multiset I) = 0) ≅
        Pi.eval _ (content C w (dualWeight C w lam)) ⋙ E) :=
  exists_adjunction_of_isCap hres h

end FurtherTheory.WebsterCups

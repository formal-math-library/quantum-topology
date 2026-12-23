import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.LeftModuleFamilyEquivalence
import Canon.Lemmas.InfinityCat.TensorPairingExistence.CompositeOver
import Canon.Lemmas.InfinityCat.TensorPairingExistence.LimitSquares
import Canon.Lemmas.FurtherNotions.ModuleFunctors.ArrowStarts

/-!
# Natural coCartesian edges of a module are determined by one of their ends

Natural coCartesian edges of a module with given images in the sets and in `q` have ends that are
determined by their starts.  If they send no point to the marked one, as when a left module is added
to a family of objects, the starts are determined by the ends.  So the left modules `N ⊗ m` are
determined by `N` and `m` up to natural equivalence (Lurie, *Higher algebra*, Remark 4.8.4.7).

## Main results

* `InfinityCat.HasCoCartesianEdges.areNaturallyEquivalentOver_end`
* `InfinityCat.HasCoCartesianEdges.areNaturallyEquivalentOver_start`
* `InfinityCat.IsPairingFamily.areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

namespace HasCoCartesianEdges

variable {F F' G G' : K ⟶ M} {φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
  {e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V}

/-- **Natural coCartesian edges out of equivalent families have equivalent ends.** -/
theorem areNaturallyEquivalentOver_end (h : IsCommutativeModule q s r)
    (hG : HasCoCartesianEdges s r F G φ e) (hG' : HasCoCartesianEdges s r F' G' φ e)
    (hF : AreNaturallyEquivalentOver h.toAlgebraOver F F') :
    AreNaturallyEquivalentOver h.toAlgebraOver G G' := by
  obtain ⟨H, hH, rfl, rfl, hs, hr⟩ := hasCoCartesianEdges_iff.1 hG
  obtain ⟨H', hH', rfl, rfl, hs', hr'⟩ := hasCoCartesianEdges_iff.1 hG'
  exact h.areNaturallyEquivalentOver_ends hH hH' (hs.trans hs'.symm) (hr.trans hr'.symm) hF

/-- Natural coCartesian edges can be started at an equivalent family. -/
theorem of_areNaturallyEquivalentOver (h : IsCommutativeModule q s r)
    (hG : HasCoCartesianEdges s r F G φ e)
    (hF : AreNaturallyEquivalentOver h.toAlgebraOver F' F) :
    HasCoCartesianEdges s r F' G φ e := by
  have := h.isIsofibration.2.2.1
  have hs := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M := quasicategory_of_innerFibration s
  obtain ⟨H, hH, rfl, rfl, hHs, hHr⟩ := hasCoCartesianEdges_iff.1 hG
  obtain ⟨θ, rfl, hθ₁, hθ, hθi⟩ := hF.exists_invertibleTransformation
  have hφs : h.toAlgebraOver ≫ pullback.snd _ _ = s := h.toAlgebraOver_snd
  have hφr : h.toAlgebraOver ≫ pullback.fst _ _ = r := pullback.lift_fst _ _ _
  have hover : (ι₀ ≫ θ) ≫ h.toAlgebraOver = ι₀ ≫ H ≫ h.toAlgebraOver := by
    have := congrArg (ι₁ ≫ ·) hθ
    simp only [ι₁_fst_assoc] at this
    rw [← this, ← Category.assoc, hθ₁, Category.assoc]
  obtain ⟨c, hc₀, hc₁, hcφ, hcc⟩ := exists_composite_over_fibre (φ := h.toAlgebraOver)
    (p := pullback.snd _ _) (hφs.symm ▸ hs) θ H hθ₁ (hθ.trans (congrArg (fst _ _ ≫ ·) hover))
    (fun k => by
      rw [hφs]
      exact isCoCartesianEdge_of_isInvertibleEdge hs
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ θ)))
        ((isInvertibleEdge_iff_edge _).1 (hθi k)))
    fun k => by rw [hφs]; exact hH k
  refine hasCoCartesianEdges_iff.2 ⟨c, fun k => hφs ▸ hcc k, hc₀, hc₁, ?_, ?_⟩
  · rw [← hHs, ← hφs, reassoc_of% hcφ]
  · rw [← hHr, ← hφr, reassoc_of% hcφ]

/-- Natural coCartesian edges can be ended at an equivalent family. -/
theorem of_areNaturallyEquivalentOver_end (h : IsCommutativeModule q s r)
    (hG : HasCoCartesianEdges s r F G φ e)
    (hG' : AreNaturallyEquivalentOver h.toAlgebraOver G G') :
    HasCoCartesianEdges s r F G' φ e := by
  have hs := h.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M := quasicategory_of_innerFibration s
  obtain ⟨H, hH, rfl, rfl, hHs, hHr⟩ := hasCoCartesianEdges_iff.1 hG
  obtain ⟨θ, hθ₀, rfl, hθ, hθi⟩ := hG'.exists_invertibleTransformation
  have hθs : θ ≫ s = fst K Δ[1] ≫ ι₁ ≫ H ≫ s := by
    have := hθ =≫ pullback.snd _ _
    simpa only [Category.assoc, h.toAlgebraOver_snd] using this
  have hθr : θ ≫ r = fst K Δ[1] ≫ ι₁ ≫ H ≫ r := by
    have := hθ =≫ pullback.fst _ _
    simpa only [Category.assoc, pullback.lift_fst] using this
  -- extend the equivalence of the ends to one of the edges
  let A := cylinderEnds K
  have hj : ∀ (j : Fin 2) {T : SSet.{u}}, cylinderEnds.incl K j ▷ T ≫ A.ι ▷ T ≫
      fst (K ⊗ Δ[1]) T = fst K T ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) :=
    fun j T => by
      rw [← comp_whiskerRight_assoc, cylinderEnds.incl_ι, whiskerRight_fst]
  obtain ⟨L, hLs, hLr, hLg, hL₀, hLc⟩ := h.exists_homotopy_lift_of_mono A.ι H
    (fst (K ⊗ Δ[1]) Δ[1] ≫ H ≫ s) (fst (K ⊗ Δ[1]) Δ[1] ≫ H ≫ r)
    (by simp only [Category.assoc, h.comp_eq]) (by rw [ι₀_fst_assoc]) (by rw [ι₀_fst_assoc])
    (cylinderEnds.desc ![fst K Δ[1] ≫ ι₀ ≫ H, θ])
    (cylinderEnds.hom_ext fun j => by
      rw [cylinderEnds.incl_desc_assoc, reassoc_of% hj j]
      fin_cases j
      · exact Category.assoc _ _ _
      · exact hθs)
    (cylinderEnds.hom_ext fun j => by
      rw [cylinderEnds.incl_desc_assoc, reassoc_of% hj j]
      fin_cases j
      · exact Category.assoc _ _ _
      · exact hθr)
    (cylinderEnds.hom_ext₀ fun j => by
      rw [← ι₀_comp_assoc, cylinderEnds.incl_desc, cylinderEnds.incl_ι_assoc]
      fin_cases j
      · exact ι₀_fst_assoc _ _
      · exact hθ₀)
    (fun k => by
      rw [cylinderEnds.eq_incl k]
      generalize stdSimplex.asOrderHom k.1.2 0 = j
      rw [← const_comp, ← lift_whiskerRight_assoc, cylinderEnds.incl_desc]
      fin_cases j
      · exact (congrArg (IsCoCartesianEdge s) (component_fst_comp (ι₀ ≫ H) _)).mpr
          (isCoCartesianEdge_σ hs _)
      · exact isCoCartesianEdge_of_isInvertibleEdge hs
          (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k.1.1) (𝟙 Δ[1]) ≫ θ)))
          ((isInvertibleEdge_iff_edge _).1 (hθi _)))
    (fun k => (congrArg (IsCoCartesianEdge q) (component_fst_comp (H ≫ r) k)).mpr
      (isCoCartesianEdge_σ h.isSymmetricMonoidal.isCoCartesianFibration.1 _))
  have hend : ∀ j : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ ι₁ ≫ L =
      ι₁ ≫ ![fst K Δ[1] ≫ ι₀ ≫ H, θ] j := fun j => by
    rw [← cylinderEnds.incl_ι_assoc, ← ι₁_comp_assoc A.ι, hLg, ← ι₁_comp_assoc,
      cylinderEnds.incl_desc]
  refine hasCoCartesianEdges_iff.2 ⟨ι₁ ≫ L, fun k => ?_, (hend 0).trans (ι₁_fst_assoc _ _),
    hend 1, by rw [Category.assoc, hLs, ι₁_fst_assoc, hHs],
    by rw [Category.assoc, hLr, ι₁_fst_assoc, hHr]⟩
  rw [SSet.yonedaEquiv_comp]
  refine isCoCartesianEdge_app_end hs L _ ?_ hLc
  rw [hL₀, ← SSet.yonedaEquiv_comp]
  exact hH k

/-- **Natural coCartesian edges into equivalent families have equivalent starts**, if they send no
point to the marked one. -/
theorem areNaturallyEquivalentOver_start {W : SSet.{u}} [Quasicategory W]
    (h : IsCommutativeModule q s r) {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    (hg : ∀ (w : W _⦋0⦌) (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n),
      ihomEdge (g.app _ w) = (nerve.edgeMk f).edge → ∀ i, f i ≠ MarkedPos.marked ())
    {τ : K ⟶ W} (hF : HasCoCartesianEdges s r F G (τ ≫ g) e)
    (hF' : HasCoCartesianEdges s r F' G' (τ ≫ g) e)
    (hG : AreNaturallyEquivalentOver h.toAlgebraOver G G') :
    AreNaturallyEquivalentOver h.toAlgebraOver F F' := by
  obtain ⟨σ, hσ, rfl, rfl, hs, hr⟩ := hF
  obtain ⟨σ', hσ', rfl, rfl, hs', hr'⟩ := hF'
  exact FurtherNotions.areNaturallyEquivalentOver_start h hg τ hs hs' (hr.trans hr'.symm) hσ hσ' hG

end HasCoCartesianEdges

section Tensor

variable {N : K ⟶ algebraModules q A} {m : K ⟶ M} {t : K ⟶ NMarked.{u} (Fin 2)}
  {F F' : NDelta.{u} 1 ⊗ K ⟶ M}

/-- **The families `(c, A, …, A, N, m)` are determined up to natural equivalence.** -/
theorem IsLimitFamily.areNaturallyEquivalentOver (h : IsCommutativeModule q s r)
    (hF : IsLimitFamily h N m t F) (hF' : IsLimitFamily h N m t F') :
    AreNaturallyEquivalentOver h.toAlgebraOver F F' := by
  have : Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ ⊗ nerve (MarkedFin.{u} (Fin 2)) : SSet.{u}) :=
    @quasicategory_tensorObj _ _
      (inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ)))
      (inferInstanceAs (Quasicategory (nerve (MarkedFin.{u} (Fin 2)))))
  have := h.isIsofibration.1
  have := h.isIsofibration.2.2.1
  obtain ⟨G, hFG, hG⟩ := (isLimitFamily_iff h).1 hF
  obtain ⟨G', hFG', hG'⟩ := (isLimitFamily_iff h).1 hF'
  exact hFG.areNaturallyEquivalentOver_start h
    (pairingPairs.ne_marked_of_app pairingPairs.forgetPromoted_ne_marked) hFG'
    (hG.areNaturallyEquivalentOver_start h
      (pairingPairs.ne_marked_of_app pairingPairs.forgetStepsRight_ne_marked) hG'
      (AreNaturallyEquivalentOver.refl _ _))

namespace IsPairingFamily

variable {h : IsCommutativeModule q s r} {P P' : K ⟶ leftModuleFamily q s r A}

/-- The coCartesian edges to `N ⊗ m`, out of any choice of the families `(c, A, …, A, N, m)`. -/
theorem hasCoCartesianEdges (hP : IsPairingFamily h N m t P) (hF : IsLimitFamily h N m t F) :
    HasCoCartesianEdges s r F
      ((NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫ fst _ _)
      ((NDelta.{u} 1 ◁ t) ≫
        nervePairArrow (Functor.whiskerLeft (MarkedFin.addSteps 0) MarkedFin.mergePromoted))
      ((NDelta.{u} 1 ◁ N) ≫ algebraModules.markedEdge q A) := by
  obtain ⟨-, F', hF', hP⟩ := hP
  exact hP.of_areNaturallyEquivalentOver h (hF.areNaturallyEquivalentOver h hF')

/-- **The left modules `N ⊗ m` are determined up to natural equivalence.** -/
theorem areNaturallyEquivalentOver (hP : IsPairingFamily h N m t P)
    (hP' : IsPairingFamily h N m t P') :
    AreNaturallyEquivalentOver (leftModuleFamily.toBase q s r A) P P' := by
  have := h.isIsofibration.1
  have := h.isIsofibration.2.2.1
  obtain ⟨⟨hb, ha, he⟩, F, hF, hFP⟩ := id hP
  obtain ⟨hb', ha', he'⟩ := hP'.1
  exact leftModuleFamily.areNaturallyEquivalentOver h (hb.trans hb'.symm) (ha.trans ha'.symm)
    (he.trans he'.symm) (hFP.areNaturallyEquivalentOver_end h (hP'.hasCoCartesianEdges hF)
      (AreNaturallyEquivalentOver.refl _ _))

end IsPairingFamily

end Tensor

end InfinityCat

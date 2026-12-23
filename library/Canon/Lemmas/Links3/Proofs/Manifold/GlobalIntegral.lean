import Canon.Lemmas.Links3.Proofs.Manifold.GlobalForms
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.PartitionParametrization
import Canon.Manifold.Integral

/-!
# The integral of a global family of forms

The proof of the Hodge-Riemann relations integrates a form given in charts by a partition of unity.
This is the official integral over the manifold glued from the charts.

## Main result

* `Published3.Links.GluedAtlas.integral_eq`: the integrals agree.
-/

open HodgeRiemann MeasureTheory Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.GluedAtlas

open CoordinateForms KahlerHodgeStar

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

/-- The real coordinates of `ℂ^d` have Lebesgue measure as their measure. -/
theorem addHaar_coordBasis (d : ℕ) : (coordBasis d).addHaar = volume := by
  rw [Basis.addHaar_eq_iff]
  have h : ((coordBasis d).parallelepiped : Set (Fin d → ℂ)) =
      Set.pi univ fun _ => Complex.measurableEquivPi ⁻¹' Icc 0 1 := by
    rw [Basis.coe_parallelepiped, parallelepiped_basis_eq]
    ext v
    have h1 : ∀ a, (coordBasis d).repr v a = Form.coordFun a v := fun a => by
      rw [← Basis.equivFun_apply, coordBasis, Basis.equivFun_ofEquivFun]
      rfl
    simp only [mem_ofPred_eq, h1, mem_univ_pi, mem_preimage]
    rw [← (toLex : Fin d × Fin 2 ≃ Coord d).forall_congr_right, Prod.forall]
    refine forall_congr' fun j => ?_
    rw [← pi_univ_Icc, mem_univ_pi]
    refine forall_congr' fun p => ?_
    fin_cases p <;> simp [Form.coordFun]
  rw [h, volume_pi_pi]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Complex.volume_preserving_equiv_pi.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

/-- The value of the alternating form of top degree on the real coordinates. -/
theorem alternating_top {k : ℕ} (h : k = finrank ℝ (Fin d → ℂ)) (f : Form d) :
    alternating k f (((coordBasis d).reindex (coordIndex d).symm.toEquiv) ∘ Fin.cast h) =
      Form.top d f := by
  have hk : (Finset.univ : Finset (Coord d)).card = k := by
    rw [h, finrank_eq_card_basis (coordBasis d), Finset.card_univ]
  refine Eq.trans (congrArg _ ?_) (alternating_apply_coordVec f ⟨Finset.univ, hk⟩)
  have h1 : coordIndex d ∘ Fin.cast h = Set.powersetCard.ofFinEmbEquiv.symm ⟨Finset.univ, hk⟩ :=
    Finset.orderEmbOfFin_unique hk (fun _ => Finset.mem_univ _)
      ((coordIndex d).strictMono.comp (Fin.castOrderIso h).strictMono)
  rw [← h1]
  funext i
  simp [coordBasis, Form.coordEquiv]

/-- **The integral.** The integral of a global family of forms is the official integral of its form
of degree `2 d` over the glued manifold, with the orientation `dx₁ ∧ dy₁ ∧ dx₂ ∧ dy₂ ∧ …`. -/
theorem integral_eq {f : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) :
    X.integral f = Manifold.integral 𝓘(ℝ, Fin d → ℂ)
      (orientation X ((coordBasis d).reindex (coordIndex d).symm.toEquiv).orientation)
      (form f (2 * d)) := by
  set b := (coordBasis d).reindex (coordIndex d).symm.toEquiv
  have h : 2 * d = finrank ℝ (Fin d → ℂ) := by
    rw [finrank_eq_card_basis (coordBasis d)]
    simp [Fintype.card_prod, mul_comm d 2]
  have h1 : Manifold.integral 𝓘(ℝ, Fin d → ℂ) (orientation X b.orientation) (form f (2 * d)) =
      Manifold.chartSum 𝓘(ℝ, Fin d → ℂ) (orientation X b.orientation) (form f (2 * d)) h
        (finBasis ℝ _) (finBasis ℝ _).addHaar (fun i =>
          ⇑((Manifold.chartPartition 𝓘(ℝ, Fin d → ℂ) (Space X)).1.toPartitionOfUnity i)) id := by
    rw [Manifold.integral, dif_pos h]
    rfl
  rw [h1, Manifold.chartSum_basis _ _ _ h b, Manifold.chartSum_eq_finsum_chartIntegral]
  refine ((Manifold.finsum_chartIntegral_eq_sum_setIntegral 𝓘(ℝ, Fin d → ℂ) b.addHaar
    (Manifold.hasCompactSupport_formDensity _ _ isClosed_closure.isCompact h b)
    (Manifold.isContinuousDensity_formDensity _ _
      ((isSmoothForm_form hf _).continuousInCharts _) h b) _ id
    (Manifold.chartPartition_isSubordinate _) (f := fun σ => bump σ) (fun σ => continuous_bump)
    sum_bump (g := fun σ => param X σ) (U := fun _ => univ) (fun _ => MeasurableSet.univ)
    (fun σ z _ => contMDiff_param.mdifferentiableAt (by simp))
    (fun σ => isOpenEmbedding_param.injective.injOn) fun σ x hx => ?_).trans ?_).symm
  · obtain ⟨z, hz⟩ := exists_param_of_bump_ne_zero hx
    exact ⟨z, trivial, hz⟩
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Measure.restrict_univ, Basis.addHaar_reindex, addHaar_coordBasis]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    let T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z
    have hT : 0 < LinearMap.det T.toLinearMap :=
      (det_fderiv_trans_pos mem_dom_index).trans_eq
        (congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => LinearMap.det A.toLinearMap)
          mfderiv_param.symm)
    have h2 := Manifold.frameSign_smul_apply_comp 𝓘(ℝ, Fin d → ℂ) (orientation X b.orientation)
      (form f (2 * d)) h b (param X σ z) T
    have h3 : Manifold.frameSign b.orientation (⇑T.toLinearMap ∘ ⇑b) = 1 := by
      rw [Manifold.frameSign_comp_basis _ _ _ hT.ne', Manifold.frameSign_basis_of_eq rfl,
        sign_pos hT]
      simp
    have h4 : form (X := X) f (2 * d) (param X σ z) (fun i => T (b (Fin.cast h i))) =
        Form.top d (f σ z) := by
      rw [← alternating_top h, ← pullback_form hf]
      rfl
    change (bump σ (param X σ z) * |LinearMap.det T.toLinearMap|) • _ = _
    rw [mul_smul]
    refine (congrArg _ (h2.symm.trans (congrArg₂ (· • ·) h3 h4))).trans ?_
    rw [one_smul]
    rfl

end Published3.Links.GluedAtlas

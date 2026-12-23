/-
Contact isotopies that rest near a compact set.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.ContactIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.GrayFixed

/-!
# Contact isotopies that rest near a compact set

If the flow of a contact field moves a compact set inside an open set, then another contact isotopy,
which rests off this open set, brings the compact set back.

## Main results

* `ContactClass.IsContactIsotopy.symm`: the inverse of a contact isotopy.
* `ContactClass.IsContactField.exists_resting`: a moved compact set is brought back.
-/

open Set Filter Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

namespace IsContactIsotopy

variable {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The inverse of a contact isotopy. -/
theorem symm (hΦ : IsContactIsotopy α Φ) : IsContactIsotopy α fun t => (Φ t).symm where
  contMDiff _ := Manifold.contMDiffAt_symm_family hΦ.contMDiff BoundarylessManifold.isInteriorPoint
  zero_apply x := (Φ 0).injective (((Φ 0).apply_symm_apply x).trans (hΦ.zero_apply x).symm)
  exists_pos t x := by
    obtain ⟨r, hr, h⟩ := hΦ.exists_pos t ((Φ t).symm x)
    refine ⟨r⁻¹, inv_pos.2 hr, fun v => (eq_inv_mul_iff_mul_eq₀ hr.ne').2 ?_⟩
    have h1 := mfderiv_comp_apply x ((Φ t).contMDiff.mdifferentiable (by simp) _)
      ((Φ t).symm.contMDiff.mdifferentiable (by simp) x) v
    rw [show Φ t ∘ (Φ t).symm = id from funext (Φ t).apply_symm_apply, mfderiv_id] at h1
    refine (h _).symm.trans ((congrArg (fun u => α (Φ t ((Φ t).symm x)) ![u]) h1.symm).trans ?_)
    exact congrArg (fun y => α y ![(v : EuclideanSpace ℝ (Fin 3))]) ((Φ t).apply_symm_apply x)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Another time. -/
theorem comp (hΦ : IsContactIsotopy α Φ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (h0 : τ 0 = 0) :
    IsContactIsotopy α fun t => Φ (τ t) :=
  ⟨hΦ.contMDiff.comp ((hτ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd), fun x => by
    rw [h0, hΦ.zero_apply], fun t => hΦ.exists_pos (τ t)⟩

end IsContactIsotopy

omit [T2Space M] in
/-- The value of a contact field at a point depends only on the germ of its function there. -/
theorem IsContactField.eq_of_eventuallyEq {h h' m m' : M → ℝ}
    {e e' : (x : M) → TangentSpace (𝓡 3) x} (he : IsContactField α h m e)
    (he' : IsContactField α h' m' e') (hα : IsContactForm o α) {x : M} (hh : h =ᶠ[𝓝 x] h') :
    e x = e' x := by
  refine ContactClass.eq_of_apply_eq (E := Space3) (nondegenerate_of_isContactForm hα x).2
    ((he.apply_eq x).trans (hh.self_of_nhds.trans (he'.apply_eq x).symm)) fun v hv => ?_
  have h1 := he.extDeriv_add x v
  have h2 := he'.extDeriv_add x v
  rw [show α x ![v] = 0 from hv, mul_zero] at h1 h2
  rw [hh.mfderiv_eq] at h1
  exact add_right_cancel (h1.trans h2.symm)

/-- **A moved compact set is brought back.**  Let the flow `Θ` of a contact field keep a compact set
`A` in the open set `O` up to the time `T`.  Then some contact isotopy rests near `A` and ends in
`O` wherever the flow is in `O` at the time `T`. -/
theorem IsContactField.exists_resting [CompactSpace M] (hα : IsContactForm o α) {h m : M → ℝ}
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : IsContactField α h m v) {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΘ : IsContactIsotopy α Θ) (hΘv : ∀ x, IsMIntegralCurve (fun t => Θ t x) v) {T : ℝ}
    (hT : 0 ≤ T) {O : Set M} (hO : IsOpen O) {A : Set M} (hA : IsCompact A)
    (hAO : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ A, Θ t x ∈ O) :
    ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Ψ ∧ (∀ᶠ x in 𝓝ˢ A, ∀ t, Ψ t x = x) ∧
      ∀ x, Θ T x ∈ O → Ψ 1 x ∈ O := by
  have hS : IsCompact ((fun p : ℝ × M => Θ p.1 p.2) '' Icc (0 : ℝ) T ×ˢ A) :=
    (isCompact_Icc.prod hA).image hΘ.contMDiff.continuous
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl hS.isClosed (disjoint_compl_left_iff_subset.2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact hAO _ hp.1 _ hp.2))
  obtain ⟨m', v', hv'⟩ := exists_isContactField hα (χ.contMDiff.mul (hv.contMDiff hα.1))
  obtain ⟨Θ', hΘ', hΘ'0, hΘ'v, -, hΘ'r⟩ := hv'.exists_flow hα.1
  have hi : IsContactIsotopy α Θ' := ⟨hΘ', hΘ'0, hΘ'r⟩
  -- off `O` the new flow rests
  have hoff : ∀ x ∉ O, ∀ t, Θ' t x = x := fun x hx => by
    have h0 : ∀ᶠ y in 𝓝 x, (⇑χ * h) y = 0 :=
      (eventually_nhdsSet_iff_forall.1 hχ0 x hx).mono fun y hy => by simp [hy]
    have h1 : v' x = 0 := by
      refine hv'.eq_of_apply_eq hα ?_ fun u => ?_
      · exact ((α x).map_coord_zero (0 : Fin 1) rfl).trans h0.self_of_nhds.symm
      · rw [CechDeRham.differential_congr h0, CechDeRham.differential_const]
        exact (add_zero _).trans ((Manifold.extDeriv (𝓡 3) α x).map_coord_zero (0 : Fin 2) rfl)
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hv'.contMDiff_field.of_le (by simp)) (hΘ'v x) (isMIntegralCurve_const h1) (hΘ'0 x))
  -- near `A` it is the old flow up to the time `T`
  have hV : IsOpen {x | ∀ᶠ y in 𝓝 x, χ y = 1} := isOpen_setOfPred_eventually_nhds
  obtain ⟨U, U', hU, hU', hTU, hAU, hUV⟩ := generalized_tube_lemma (isCompact_Icc (a := 0) (b := T))
    hA (hV.preimage hΘ.contMDiff.continuous) fun p hp =>
      eventually_nhdsSet_iff_forall.1 hχ1 _ ⟨p, hp, rfl⟩
  obtain ⟨ε, hε, hεU⟩ := isCompact_Icc.exists_thickening_subset_open hU hTU
  have hsame : ∀ x ∈ U', ∀ t ∈ Icc 0 T, Θ t x = Θ' t x := fun x hx t ht => by
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (γ := fun t => Θ t x)
      (γ' := fun t => Θ' t x) (t₀ := 0) (a := -ε) (b := T + ε) ⟨neg_lt_zero.2 hε,
          add_pos_of_nonneg_of_pos hT hε⟩
      (hv'.contMDiff_field.of_le (by simp)) (fun s hs => ?_) ((hΘ'v x).isMIntegralCurveOn _)
      ((hΘ.zero_apply x).trans (hΘ'0 x).symm)
          ⟨neg_lt_iff_pos_add.2 (add_pos_of_nonneg_of_pos ht.1 hε), lt_add_of_le_of_pos ht.2 hε⟩
    have hs' : s ∈ U := hεU (Metric.mem_thickening_iff.2 (by
      rcases le_total s 0 with h | h
      · exact ⟨0, left_mem_Icc.2 hT, abs_lt.2
          ⟨lt_sub_iff_add_lt.2 (add_lt_of_lt_of_nonpos hs.1 (by norm_num)), sub_lt_iff_lt_add.2
          (lt_add_of_pos_of_le hε h)⟩⟩
      rcases le_total s T with h' | h'
      · exact ⟨s, ⟨h, h'⟩, by simpa⟩
      · exact ⟨T, right_mem_Icc.2 hT, abs_lt.2 ⟨by linarith, sub_lt_iff_lt_add'.2 hs.2⟩⟩))
    have h1 : ∀ᶠ y in 𝓝 (Θ s x), χ y = 1 := hUV (show (s, x) ∈ U ×ˢ U' from ⟨hs', hx⟩)
    rw [← hv.eq_of_eventuallyEq hv' hα (h1.mono fun y hy => by simp [hy])]
    exact (hΘv x s).hasMFDerivWithinAt
  -- the old flow and the new one backwards
  have hσ : ContDiff ℝ ∞ fun t => T * Real.smoothTransition t :=
    contDiff_const.mul Real.smoothTransition.contDiff
  have hσ0 : T * Real.smoothTransition 0 = 0 := by rw [Real.smoothTransition.zero, mul_zero]
  refine ⟨_, (hΘ.comp hσ hσ0).trans (hi.comp hσ hσ0).symm, ?_, fun x hx => ?_⟩
  · filter_upwards [hU'.mem_nhdsSet.2 hAU] with x hx t
    refine (congrArg (Θ' _).symm (hsame x hx _ ⟨?_, ?_⟩)).trans ((Θ' _).symm_apply_apply x)
    · exact mul_nonneg hT (Real.smoothTransition.nonneg t)
    · exact mul_le_of_le_one_right hT (Real.smoothTransition.le_one t)
  · by_contra hc
    have h1 := (hoff _ hc _).symm.trans ((Θ' (T * Real.smoothTransition 1)).apply_symm_apply
      (Θ (T * Real.smoothTransition 1) x))
    refine hc ?_
    rw [Real.smoothTransition.one, mul_one] at h1 ⊢
    exact h1.symm ▸ hx

end ContactClass

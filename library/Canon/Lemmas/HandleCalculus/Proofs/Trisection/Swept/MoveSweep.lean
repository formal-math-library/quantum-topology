/-
Sweeps carried along moves of the boundary of the model.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Moving
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Extend
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Basic

/-!
# Sweeps carried along moves of the boundary

A move of the boundary of the model by flows is the end of an isotopy of four-space which keeps
the model, and this diffeomorphism carries a sweep of a side to a sweep of the moved side.

## Main results

* `HandleCalculus.Trisect.HasSweep.of_isFlowMovable`: sweeps follow moves;
* `HandleCalculus.Trisect.HasSweep.image`: sweeps follow isotopies.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open PieceSplitting

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Tubes followed by a diffeomorphism are tubes. -/
theorem isTubes_comp {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {m : ℕ}
    {T : Fin m → ℝ × ℂ → M} (hT : IsTubes T) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') :
    IsTubes fun i p => Φ (T i p) where
  contMDiff i := Φ.contMDiff.comp (hT.contMDiff i)
  periodic i t w := congrArg Φ (hT.periodic i t w)
  mfderiv_bijective i p := by
    rw [show (fun p => Φ (T i p)) = Φ ∘ T i from rfl, mfderiv_comp p
      (Φ.contMDiff.mdifferentiableAt (by simp)) ((hT.contMDiff i).mdifferentiableAt (by simp))]
    exact ((Φ.mfderivToContinuousLinearEquiv (by simp) _).bijective).comp (hT.mfderiv_bijective i p)
  injective i j s t w w' e := hT.injective i j s t w w' (Φ.injective e)

/-- A map which keeps the model changes the derivative of the height at the boundary by a
positive factor. -/
theorem exists_pos_fderiv_height_comp {k : ℕ} {Φ : E4 → E4} {q : E4}
    (hΦ : DifferentiableAt ℝ Φ q) (hd : Surjective (fderiv ℝ Φ q))
    (hneg : ∀ z, Model.height k z < 0 → Model.height k (Φ z) ≤ 0) (h0 : Model.height k q = 0)
    (h0' : Model.height k (Φ q) = 0) :
    ∃ μ > 0, ∀ v, fderiv ℝ (Model.height k) (Φ q) (fderiv ℝ Φ q v) =
      μ * fderiv ℝ (Model.height k) q v := by
  set F := fderiv ℝ (Model.height k) q
  set G := (fderiv ℝ (Model.height k) (Φ q)).comp (fderiv ℝ Φ q)
  have hdiff := (Model.contDiff_height k).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hle : ∀ v, F v < 0 → G v ≤ 0 := fun v hv => by
    have hc : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have hF : HasDerivAt (fun t => Model.height k (q + t • v)) (F v) (0 : ℝ) :=
      (hdiff q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    have hG : HasDerivAt (fun t => Model.height k (Φ (q + t • v))) (G v) (0 : ℝ) :=
      ((hdiff (Φ q)).hasFDerivAt.comp q hΦ.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hG).mono_left
      (nhdsWithin_mono (s := Ioi (0 : ℝ)) 0 fun (t : ℝ) (ht : 0 < t) => ne_of_gt ht)) ?_
    filter_upwards [self_mem_nhdsWithin, ((hasDerivAt_iff_tendsto_slope.1 hF).mono_left
      (nhdsWithin_mono (s := Ioi (0 : ℝ)) 0 fun (t : ℝ) (ht : 0 < t) => ne_of_gt ht)).eventually
        (eventually_lt_nhds hv)] with t (ht : (0 : ℝ) < t) hts
    rw [slope_def_field, zero_smul, add_zero, h0, sub_zero, sub_zero, div_lt_iff₀ ht,
      zero_mul] at hts
    rw [slope_def_field, zero_smul, add_zero, h0', sub_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hneg _ hts) ht.le
  obtain ⟨u, hu⟩ : ∃ u, F u ≠ 0 := by
    by_contra h
    push Not at h
    exact Model.fderiv_height_ne_zero h0 (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ : ∃ w, F w = -1 := ⟨(-1 / F u) • u, by rw [map_smul, smul_eq_mul]; field_simp⟩
  have hker : ∀ v, F v = 0 → G v = 0 := fun v hv => by
    by_contra hne
    have hs := hle (w + ((1 - G w) / G v) • v) (by
      rw [map_add, map_smul, hv, hw, smul_zero, add_zero]; norm_num)
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hs
    linarith
  have hG : ∀ v, G v = -G w * F v := fun v => by
    have := hker (v + F v • w) (by rw [map_add, map_smul, hw, smul_eq_mul]; ring)
    rw [map_add, map_smul, smul_eq_mul] at this
    linarith
  have hne : G w ≠ 0 := fun h => Model.fderiv_height_ne_zero h0'
    (ContinuousLinearMap.ext fun x => by
      obtain ⟨v, rfl⟩ := hd x
      exact (hG v).trans (by simp [h]))
  exact ⟨-G w, neg_pos.2 ((hle w (by rw [hw]; norm_num)).lt_of_ne hne), hG⟩

/-- A diffeomorphism of four-space which keeps the model carries a sweep of a side to one of the
image of the side under its restriction to the boundary. -/
theorem HasSweep.of_extension {k : ℕ} {U : Set (boundary k).carrier} (hU : HasSweep k U)
    {Φ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4} {D : (boundary k).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (boundary k).carrier}
    (himg : Φ '' Trisection.model k = Trisection.model k)
    (hD : ∀ y, Φ (incl y) = incl (D y)) : HasSweep k (D '' U) := by
  obtain ⟨n, h, e, W, K, S, hS, hcl⟩ := hU
  have hd : ∀ q, DifferentiableAt ℝ Φ q := fun q =>
    (Φ.contMDiff.contDiff).differentiable (by simp) q
  have hsurj : ∀ q, Surjective (fderiv ℝ Φ q) := fun q => by
    have := (Φ.mfderivToContinuousLinearEquiv (by simp) q).surjective
    rwa [← mfderiv_eq_fderiv]
  have hfr : Φ '' frontier (Trisection.model k) = frontier (Trisection.model k) := by
    conv_rhs => rw [← himg]
    exact Φ.toHomeomorph.image_frontier _
  have hint : Φ '' interior (Trisection.model k) = interior (Trisection.model k) := by
    conv_rhs => rw [← himg]
    exact Φ.toHomeomorph.image_interior _
  rw [Model.interior_model] at hint
  rw [Model.frontier_model] at hfr
  have hzero : ∀ q, Model.height k (Φ q) = 0 ↔ Model.height k q = 0 := fun q =>
    (Set.ext_iff.1 hfr (Φ q)).symm.trans Φ.injective.mem_set_image
  have hneg : ∀ q, Model.height k (Φ q) < 0 ↔ Model.height k q < 0 := fun q =>
    (Set.ext_iff.1 hint (Φ q)).symm.trans Φ.injective.mem_set_image
  have hrate : ∀ q, Model.height k q = 0 → ∃ μ > 0, ∀ v,
      fderiv ℝ (Model.height k) (Φ q) (fderiv ℝ Φ q v) = μ * fderiv ℝ (Model.height k) q v :=
    fun q hq => exists_pos_fderiv_height_comp (hd q) (hsurj q) (fun z hz => ((hneg z).2 hz).le) hq
      ((hzero q).2 hq)
  set h' : E4 → ℝ := fun z => h (Φ.symm z)
  have hh's : ContDiff ℝ ∞ h' := hS.contDiff.comp Φ.symm.contMDiff.contDiff
  have hchain : ∀ q v, fderiv ℝ h' (Φ q) (fderiv ℝ Φ q v) = fderiv ℝ h q v := fun q v => by
    have := fderiv_comp q (hh's.differentiable (by simp) (Φ q)) (hd q)
    rw [show h' ∘ Φ = h from funext fun z => congrArg h (Φ.symm_apply_apply z)] at this
    rw [this]
    rfl
  have hsymm : ∀ y, Φ.symm (incl y) = incl (D.symm y) := fun y => by
    rw [← Φ.symm_apply_apply (incl (D.symm y)), hD, D.apply_symm_apply]
  have hbd : ∀ q' ∈ frontier (Trisection.model k), ∃ q ∈ frontier (Trisection.model k),
      Φ q = q' ∧ h' q' = h q ∧ Model.height k q = 0 := fun q' hq' => by
    rw [Model.frontier_model] at hq' ⊢
    obtain ⟨q, hq, rfl⟩ := hfr.superset hq'
    exact ⟨q, hq, rfl, congrArg h (Φ.symm_apply_apply q), hq⟩
  have hrise : ∀ q, Model.height k q = 0 → ∀ v, ∀ (P Q : ℝ → Prop),
      (∀ μ r : ℝ, 0 < μ → P r → P (μ * r)) → P (fderiv ℝ (Model.height k) q v) →
      Q (fderiv ℝ h q v) → ∃ w, P (fderiv ℝ (Model.height k) (Φ q) w) ∧ Q (fderiv ℝ h' (Φ q) w) :=
    fun q hq v P Q hP hp hQ => by
      obtain ⟨μ, hμ, hμv⟩ := hrate q hq
      exact ⟨fderiv ℝ Φ q v, by rw [hμv]; exact hP μ _ hμ hp, by rwa [hchain]⟩
  refine ⟨n, h', fun i p => Φ (e i p), W, K, fun i p => D (S i p), ⟨hh's, fun y => ?_, fun y => ?_,
    fun q' hq' h0 => ?_, fun q' hq' hn => ?_, fun q' hq' hp => ?_, fun i => ?_, fun i j hij => ?_,
    fun q' hq' => ?_, isTubes_comp hS.isTubes D, fun i s w => ?_, ?_⟩, fun i => ?_⟩
  · show h (Φ.symm (incl y)) < 0 ↔ _
    rw [hsymm, hS.neg_iff]
    exact (D.toEquiv.image_eq_preimage_symm U ▸ Iff.rfl : D.symm y ∈ U ↔ y ∈ D '' U)
  · show h (Φ.symm (incl y)) = 0 ↔ _
    rw [hsymm, hS.zero_iff, show (D : _ → _) '' U = D.toHomeomorph '' U from rfl,
      ← Homeomorph.image_frontier]
    exact (D.toEquiv.image_eq_preimage_symm (frontier U) ▸ Iff.rfl :
      D.symm y ∈ frontier U ↔ y ∈ D '' frontier U)
  · obtain ⟨q, hq, rfl, heq, hz⟩ := hbd q' hq'
    obtain ⟨v, hv, hv'⟩ := hS.regular q hq (heq ▸ h0)
    exact hrise q hz v (· = 0) (· ≠ 0) (fun μ r _ hr => by simp [show r = 0 from hr]) hv hv'
  · obtain ⟨q, hq, rfl, heq, hz⟩ := hbd q' hq'
    obtain ⟨v, hv, hv'⟩ := hS.rise_in q hq (heq ▸ hn)
    exact hrise q hz v (· < 0) (0 < ·) (fun μ r hμ hr => mul_neg_of_pos_of_neg hμ hr) hv hv'
  · obtain ⟨q, hq, rfl, heq, hz⟩ := hbd q' hq'
    obtain ⟨v, hv, hv'⟩ := hS.rise_out q hq (heq ▸ hp)
    exact hrise q hz v (0 < ·) (0 < ·) (fun μ r hμ hr => mul_pos hμ hr) hv hv'
  · have hB := hS.isSweepBox i
    obtain ⟨a, b, ha, hb, hba, hq⟩ := hB.eq_quadratic
    refine ⟨hB.isOpen, Φ.injective.comp_injOn hB.injOn, fun p hp => ?_,
      ⟨a, b, ha, hb, hba, fun p hp => ?_⟩, hB.isCompact, hB.subset, hB.boxDomain_subset,
      fun p h1 h2 => (hneg _).2 (hB.height_neg p h1 h2), fun p h1 h2 => ?_, fun p hp h0 => ?_⟩
    · exact IsLocalDiffeomorphAt.comp (𝓡 4) E4 (hB.isLocalDiffeomorphAt p hp)
        (Φ.isLocalDiffeomorph _)
    · show h (Φ.symm (Φ (e i p))) = _
      rw [Φ.symm_apply_apply, hq p hp]
    · obtain ⟨τ, hτ, hK, hin, hτ0⟩ := hB.exists_exit p h1 h2
      exact ⟨τ, hτ, hK, fun t ht => (hneg _).2 (hin t ht), (hzero _).2 hτ0⟩
    · have h0' := (hzero _).1 h0
      obtain ⟨d, hd', hder⟩ := hB.crossing p hp h0'
      obtain ⟨μ, hμ, hμv⟩ := hrate _ h0'
      have hflow : HasDerivAt (fun t => boxFlow t p) (deriv (fun t => boxFlow t p) 0) 0 :=
        (show Differentiable ℝ fun t : ℝ => boxFlow t p by
          simp only [boxFlow_apply]; fun_prop).differentiableAt.hasDerivAt
      have hev : DifferentiableAt ℝ (e i) p :=
        (hB.isLocalDiffeomorphAt p hp).contMDiffAt.contDiffAt.differentiableAt (by simp)
      have hγ : HasDerivAt (fun t => e i (boxFlow t p))
          (fderiv ℝ (e i) p (deriv (fun t => boxFlow t p) 0)) 0 :=
        hev.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hflow (by simp [boxFlow_apply])
      have hF := ((Model.contDiff_height k).differentiable (by simp) (e i p)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [boxFlow_apply])
      refine ⟨μ * d, mul_neg_of_pos_of_neg hμ hd', ?_⟩
      have hG := (((Model.contDiff_height k).differentiable (by simp) (Φ (e i p))).hasFDerivAt.comp
        (e i p) (hd (e i p)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [boxFlow_apply])
      refine hG.congr_deriv ?_
      show fderiv ℝ (Model.height k) (Φ (e i p)) (fderiv ℝ Φ (e i p) _) = _
      rw [hμv, hF.unique hder]
  · show Disjoint ((Φ ∘ e i) '' W i) ((Φ ∘ e j) '' W j)
    rw [image_comp, image_comp]
    exact (hS.disjoint hij).image Φ.injective.injOn (subset_univ _) (subset_univ _)
  · obtain ⟨q, hq, rfl⟩ := himg.superset hq'
    refine ⟨fun h0 => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨i, hi⟩ := (hS.critical_iff q hq).1 (ContinuousLinearMap.ext fun v => by
        rw [← hchain, h0]; rfl)
      exact ⟨i, congrArg Φ hi⟩
    · have h0 := (hS.critical_iff q hq).2 ⟨i, Φ.injective hi⟩
      refine ContinuousLinearMap.ext fun x => ?_
      obtain ⟨v, rfl⟩ := hsurj q x
      rw [hchain, h0]
      rfl
  · obtain ⟨t, ht, hK, he⟩ := hS.exists_flow i s w
    exact ⟨t, ht, hK, by rw [← hD, he]⟩
  · obtain ⟨g, hg, hgood⟩ := hS.exists_isGoodSide
    exact ⟨g ∘ D.symm, hg.image fun _ _ _ _ => rfl, hgood.image_tubes (isTubes_comp hS.isTubes D)
      hg (hg.image fun _ _ _ _ => rfl) (by norm_num) fun _ _ _ _ => rfl⟩
  · refine Subset.trans (closure_mono (t := D '' (incl ⁻¹' (e i '' W i))) ?_) ?_
    · rintro y ⟨p, hp, hpe⟩
      refine ⟨D.symm y, ⟨p, hp, ?_⟩, D.apply_symm_apply y⟩
      rw [← hsymm, ← hpe, Φ.symm_apply_apply]
    · rw [show (D : _ → _) '' (incl ⁻¹' (e i '' W i)) = D.toHomeomorph '' _ from rfl,
        ← Homeomorph.image_closure]
      exact image_mono (hcl i)

/-- **Sweeps follow moves of the boundary by flows.** -/
theorem HasSweep.of_isFlowMovable {k : ℕ} {U V : Set (boundary k).carrier} (hU : HasSweep k U)
    (hUV : IsFlowMovable 3 U V) : HasSweep k V := by
  obtain ⟨_, D, ⟨Φ, -, -, -, rfl, -⟩, himg, hD, rfl⟩ :=
    exists_isIsotopicToIdIn_of_isFlowMovable hUV
  exact hU.of_extension himg hD

/-- **Sweeps follow isotopies of the boundary.** -/
theorem HasSweep.image {k : ℕ} {U : Set (boundary k).carrier} (hU : HasSweep k U)
    {D : (boundary k).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (boundary k).carrier}
    (hD : IsCompactlyIsotopicToId (𝓡 3) D) : HasSweep k (D '' U) := by
  obtain ⟨F, hF, hF', hF0, hF1, -⟩ := hD
  obtain ⟨_, ⟨Φ, -, -, -, rfl, -⟩, himg, hΦ⟩ := exists_isIsotopicToIdIn_of_isotopy hF hF' hF0
  exact hU.of_extension himg fun y => (hΦ y).trans (congrArg incl (congrFun hF1 y))

end HandleCalculus.Trisect

end

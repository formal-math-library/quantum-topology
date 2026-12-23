/-
Area bounds of two surfaces that a diffeomorphism identifies with their area forms.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DiffeoMultiplicity
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# Area bounds and the complex structure

The bound of the area of a map into the symmetric products of a surface by the signed counts of
its points depends on the area form of the metric only, not on the complex structure: it holds with
the same constant for a second surface which a diffeomorphism identifies with the first one, area
form included.

## Main results

* `FurtherProofs.FloerNaturality.isLocalLift_of_mk_eq`: differentiable entries lift a map.
* `FurtherProofs.FloerNaturality.hasAreaBound_of_diffeomorph`: the bound is carried over.
-/

open MeasureTheory Set Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Lifts

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- Differentiable maps with distinct values lift the map into the symmetric product that they
represent. -/
theorem isLocalLift_of_mk_eq {u : ℂ → SymmetricProductSpace S d} {W : Set ℂ} {P : ℂ → Fin d → S}
    (hW : IsOpen W) (hP : ∀ z ∈ W, mk (P z) = u z ∧ Injective (P z) ∧
      ∀ k, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => P z k) z) : IsLocalLift u W P := by
  refine ⟨hW, fun z hz => ⟨(hP z hz).1, (hP z hz).2.1, (hP z hz).2.2, fun v => ?_⟩⟩
  have hev : u =ᶠ[𝓝 z] fun y => mk (P y) := by
    filter_upwards [hW.mem_nhds hz] with y hy
    exact (hP y hy).1.symm
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) P z
      (ContinuousLinearMap.pi fun k => derivAt (fun y => P y k) z) :=
    hasMFDerivAt_pi_iff.2 fun k => ((hP z hz).2.2 k).hasMFDerivAt
  have hmk : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin d → ℂ) (mk : (Fin d → S) → SymmetricProductSpace S d) (P z) :=
    (contMDiff_mk_real _).mdifferentiableAt one_ne_zero
  rw [FloerAnalysis.planeDeriv, hev.mfderiv_eq]
  exact (DFunLike.congr_fun (hmk.hasMFDerivAt.comp z hd).mfderiv v).symm

/-- Two lifts of the derivative differ by the order of the entries. -/
theorem exists_perm_of_isVectorLift {u : ℂ → SymmetricProductSpace S d} {z : ℂ}
    {p p' : Fin d → S} {v v' w w' : Fin d → ℂ} (h : IsVectorLift u z p v w)
    (h' : IsVectorLift u z p' v' w') :
    ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ ∧ v' = v ∘ σ ∧ w' = w ∘ σ := by
  obtain ⟨hp, hinj, hv, hw⟩ := h
  obtain ⟨hp', hinj', hv', hw'⟩ := h'
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p p').1 (hp.trans hp'.symm)
  have hb := bijective_mkDeriv hinj'
  exact ⟨σ, rfl, hb.1 (by rw [hv', mkDeriv_comp_perm, hv]),
    hb.1 (by rw [hw', mkDeriv_comp_perm, hw])⟩

end Lifts

section Diffeomorph

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [Nonempty Y]
  [TopologicalSpace Y'] [ChartedSpace ℂ Y'] [RiemannSurface Y'] [Nonempty Y']

omit [Nonempty Y] [Nonempty Y'] in
/-- A diffeomorphism pulls null sets back to null sets. -/
theorem isChartNull_preimage (h : Y ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y') {N : Set Y'} (hN : IsChartNull N) :
    IsChartNull (h ⁻¹' N) := by
  intro c
  refine measure_null_of_locally_null _ ?_
  rintro _ ⟨x, ⟨hxN, hxc⟩, rfl⟩
  set φ := chartAt ℂ c
  set ψ := chartAt ℂ (h x)
  set τ : ℂ → ℂ := fun y => φ (h.symm (ψ.symm y)) with hτ
  set A : Set ℂ := ψ '' (N ∩ ψ.source) ∩ {y | y ∈ ψ.target ∧ h.symm (ψ.symm y) ∈ φ.source} with hA
  have hdiff : DifferentiableOn ℝ τ A := fun y hy => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm y :=
      (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) (h x)).mdifferentiableAt_symm hy.2.1
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm (ψ.symm y) :=
      h.symm.mdifferentiable (by simp) _
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (h.symm (ψ.symm y)) :=
      (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c).mdifferentiableAt hy.2.2
    exact (mdifferentiableAt_iff_differentiableAt.1
      (h3.comp y (h2.comp y h1))).differentiableWithinAt
  have hnull : volume (τ '' A) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
      (measure_mono_null inter_subset_left (hN (h x)))
  refine ⟨φ '' (φ.source ∩ h ⁻¹' ψ.source) ∩ φ '' (h ⁻¹' N ∩ φ.source), ?_,
    measure_mono_null ?_ hnull⟩
  · refine inter_mem (mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds ?_ ?_)) self_mem_nhdsWithin
    · exact φ.isOpen_image_of_subset_source
        (φ.open_source.inter (ψ.open_source.preimage h.continuous)) inter_subset_left
    · exact ⟨x, ⟨hxc, mem_chart_source ℂ (h x)⟩, rfl⟩
  · rintro _ ⟨⟨a, ⟨ha, haψ⟩, rfl⟩, b, ⟨hbN, hb⟩, hab⟩
    obtain rfl := φ.injOn hb ha hab
    have hinv : h.symm (ψ.symm (ψ (h b))) = b := by
      rw [ψ.left_inv haψ, h.symm_apply_apply]
    refine ⟨ψ (h b), ⟨⟨h b, ⟨hbN, haψ⟩, rfl⟩, ψ.map_source haψ, ?_⟩, ?_⟩
    · rwa [hinv]
    · simp only [hτ, hinv]

variable {d : ℕ}

omit [RiemannSurface Y] [Nonempty Y] [RiemannSurface Y'] [Nonempty Y'] in
/-- The tuple of the images contains the image of a point exactly when the tuple contains it. -/
theorem mem_points_map_iff (h : Y ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y') (x : SymmetricProductSpace Y d)
    (w : Y) : h w ∈ points (SymmetricProductSpace.map h x) ↔ w ∈ points x := by
  rw [points_map]
  exact Multiset.mem_map_of_injective h.injective

/-- The entries of a lift are carried by a diffeomorphism to a lift of the image. -/
theorem isLocalLift_map (h : Y ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y') {u : ℂ → SymmetricProductSpace Y d}
    {W : Set ℂ} {P : ℂ → Fin d → Y} (hP : IsLocalLift u W P) :
    IsLocalLift (fun z => SymmetricProductSpace.map h (u z)) W fun z k => h (P z k) :=
  isLocalLift_of_mk_eq hP.1 fun z hz => ⟨by rw [← (hP.2 z hz).1, map_mk]; rfl,
    h.injective.comp (hP.2 z hz).2.1, fun k =>
      (h.mdifferentiable (by simp) _).comp z ((hP.2 z hz).2.2.1 k)⟩

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : Y => TangentSpace 𝓘(ℝ, ℂ) p}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : Y' => TangentSpace 𝓘(ℝ, ℂ) p}

/-- **Area bounds do not depend on the complex structure.** -/
theorem hasAreaBound_of_diffeomorph (hg : IsInvariantI g) (hg' : IsInvariantI g')
    (h : Y ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y')
    (harea : ∀ (x : Y) (v w : ℂ),
      g'.inner (h x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x v))
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x w) = g.inner x (Complex.I * v) w)
    {K : ℝ≥0} (hK : HasAreaBound g K) : HasAreaBound g' K := by
  intro d Ω u hΩ hZ hlift hD H hH hneg N hN hcompact M hcount
  set v : ℂ → SymmetricProductSpace Y d := fun z => SymmetricProductSpace.map h.symm (u z) with hv
  have hvu : ∀ z, SymmetricProductSpace.map h (v z) = u z := fun z => by
    show SymmetricProductSpace.map h (SymmetricProductSpace.map h.symm (u z)) = u z
    rw [SymmetricProductSpace.map_map, show ⇑h ∘ ⇑h.symm = fun p => p from
      funext h.apply_symm_apply, SymmetricProductSpace.map_id']
  have hmem : ∀ z w, h w ∈ points (u z) ↔ w ∈ points (v z) := fun z w => by
    rw [← hvu z, mem_points_map_iff]
  have hnodup : ∀ z, (points (v z)).Nodup ↔ (points (u z)).Nodup := fun z => by
    rw [← hvu z, points_map]
    exact (Multiset.nodup_map_iff_of_injective h.injective).symm
  -- lifts of the two maps
  have hfwd : ∀ {W : Set ℂ} {P : ℂ → Fin d → Y}, IsLocalLift v W P →
      IsLocalLift u W fun z k => h (P z k) := fun hP => by
    have := isLocalLift_map h hP
    rwa [show (fun z => SymmetricProductSpace.map h (v z)) = u from funext hvu] at this
  have hder : ∀ {W : Set ℂ} {P : ℂ → Fin d → Y}, IsLocalLift v W P → ∀ z ∈ W, ∀ k (ξ : ℂ),
      derivAt (fun z => h (P z k)) z ξ =
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (P z k) (derivAt (fun z => P z k) z ξ)) :=
    fun hP z hz k ξ => DFunLike.congr_fun
      (mfderiv_comp z (h.mdifferentiable (by simp) _) ((hP.2 z hz).2.2.1 k)) ξ
  have hjac : ∀ {W : Set ℂ} {P : ℂ → Fin d → Y}, IsLocalLift v W P → ∀ z ∈ W, ∀ k,
      areaJacobian g' (fun z => h (P z k)) z = areaJacobian g (fun z => P z k) z :=
    fun {W P} hP z hz k => by
      have hk := harea (P z k) (derivAt (fun z => P z k) z 1) (derivAt (fun z => P z k) z Complex.I)
      rw [← hder hP z hz k, ← hder hP z hz k] at hk
      exact hk
  have hlift' : ∀ z ∈ Ω, (points (v z)).Nodup → ∃ W P, z ∈ W ∧ IsLocalLift v W P :=
    fun z hz hn => by
      obtain ⟨W, P, hzW, hP⟩ := hlift z hz ((hnodup z).1 hn)
      exact ⟨W, _, hzW, isLocalLift_map h.symm hP⟩
  have hdens : ∀ z ∈ Ω, areaDensity g v z = areaDensity g' u z := fun z hz => by
    by_cases hn : (points (v z)).Nodup
    · obtain ⟨W, P, hzW, hP⟩ := hlift' z hz hn
      rw [areaDensity_eq_sum_areaJacobian hP hzW, areaDensity_eq_sum_areaJacobian (hfwd hP) hzW]
      exact Finset.sum_congr rfl fun k _ => (hjac hP z hzW k).symm
    · rw [areaDensity_eq_zero_of_not_nodup hn,
        areaDensity_eq_zero_of_not_nodup fun h' => hn ((hnodup z).2 h')]
  have hmain := hK d Ω v hΩ (by simpa only [hnodup] using hZ) hlift'
    (fun z hz => (hdens z hz).symm ▸ hD z hz) H hH (fun z hz p a b hl => ?_) (h ⁻¹' N)
    (isChartNull_preimage h hN) (fun w hw => by simpa only [← hmem] using hcompact (h w) hw) M
    fun w hw F ε hF hε => ?_
  · refine le_trans (le_of_eq ?_) hmain
    exact setLIntegral_congr_fun hΩ.measurableSet fun z hz => by rw [hdens z hz]
  · obtain ⟨W, P, hzW, hP⟩ := hlift' z hz (by rw [← hl.1]; exact nodup_points_mk.2 hl.2.1)
    obtain ⟨σ, rfl, rfl, rfl⟩ := exists_perm_of_isVectorLift (hP.isVectorLift hzW) hl
    refine le_trans (le_of_eq ?_) (hneg z hz _ _ _ ((hfwd hP).isVectorLift hzW))
    refine (Equiv.sum_comp σ fun k => ENNReal.ofReal (-areaJacobian g (fun z => P z k) z)).trans ?_
    exact Finset.sum_congr rfl fun k _ => by rw [← hjac hP z hzW k]; rfl
  · refine hcount (h w) hw F ε (fun z => by rw [hmem, hF]) fun z hz => ⟨(hε z hz).1, ?_⟩
    obtain ⟨W, P, k, hzW, hP, hk, hdet⟩ := (hε z hz).2
    refine ⟨W, _, k, hzW, hfwd hP, congrArg h hk, ?_⟩
    rw [← areaJacobian_pos_iff hg']
    rw [← areaJacobian_pos_iff hg, ← hjac hP z hzW k] at hdet
    exact hdet

end Diffeomorph

end FurtherProofs.FloerNaturality

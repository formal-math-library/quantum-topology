/-
Glued deformations are unique up to equivalence.
-/
import Canon.Lemmas.Kleinian.Gluing.Glued
import Canon.Lemmas.Kleinian.Skinning.Restriction
import Canon.Lemmas.Kleinian.Teichmueller.Segment
import Canon.Lemmas.MeasurableRiemannMapping.CoefficientLimit
import Canon.Lemmas.MeasurableRiemannMapping.Gluing
import Canon.Lemmas.MeasurableRiemannMapping.Locality

/-!
# Glued deformations are unique

Deformations glued from equivalent ones are equivalent.  The coefficient of one is changed into
that of the other translate by translate: on a disc the two maps into the partner agree on the
frontier, so replacing one by the other there moves nothing outside the disc.  As the translates
fill the domain up to a null set, the solutions tend to the second deformation.

## Main results

* `Kleinian.Gluing.exists_replace_on_set`: replacing a coefficient on a set.
* `Kleinian.Gluing.Setup.exists_replace_translate`: replacing it on a translate.
* `Kleinian.Gluing.Setup.IsGlued.equiv`: the uniqueness.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning

namespace Kleinian.Gluing

/-- Matrices of one class pull back alike. -/
theorem beltramiPullback_eq_of_coe_eq {g h : SL(2, ℂ)}
    (e : (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = h) (μ : ℂ → ℂ) :
    beltramiPullback g μ = beltramiPullback h μ := by
  rw [← beltramiPullback_out g, e, beltramiPullback_out]

/-- **Replacing a coefficient on a set.**  If two solutions agree on the frontier of a set and at a
point of it, changing the coefficient of the first on the set into that of the second changes the
solution of every coefficient equal to the first there only on the set. -/
theorem exists_replace_on_set {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) {V : Set ℂ} (hV : IsOpen V)
    (hc : IsPreconnected V) (hext : IsPreconnected (closure V)ᶜ) (hint : interior (closure V) = V)
    {G Y Y' : ℂ ≃ₜ ℂ} {ν κ κ' q s s' : ℂ → ℂ}
    (hνm : AEStronglyMeasurable ν volume) (hνb : ∀ᵐ z, ‖ν z‖ ≤ k) (G0 : G 0 = 0) (G1 : G 1 = 1)
    (hG : HasWeakWirtinger G q fun z => ν z * q z)
    (hκm : AEStronglyMeasurable κ volume) (hκb : ∀ᵐ z, ‖κ z‖ ≤ k) (Y0 : Y 0 = 0) (Y1 : Y 1 = 1)
    (hY : HasWeakWirtinger Y s fun z => κ z * s z)
    (hκ'm : AEStronglyMeasurable κ' volume) (hκ'b : ∀ᵐ z, ‖κ' z‖ ≤ k) (Y'0 : Y' 0 = 0)
    (Y'1 : Y' 1 = 1) (hY' : HasWeakWirtinger Y' s' fun z => κ' z * s' z)
    (heq : EqOn Y Y' (frontier V)) {a : ℂ} (ha : a ∈ V) (haY : Y a = Y' a)
    (hν : ∀ᵐ z, z ∈ V → ν z = κ z) [∀ z, Decidable (z ∈ V)] :
    ∃ (H : ℂ ≃ₜ ℂ) (r : ℂ → ℂ), H 0 = 0 ∧ H 1 = 1 ∧
      HasWeakWirtinger H r (fun z => V.piecewise κ' ν z * r z) ∧ ∀ z ∉ V, H z = G z := by
  have hout : (closure (closure V)ᶜ)ᶜ = V := by rw [← interior_eq_compl_closure_compl, hint]
  have hfr : frontier (closure V)ᶜ = frontier V := by
    rw [frontier_compl, frontier, frontier, closure_closure, hint, hV.interior_eq]
  have himg : Y' '' V = Y '' V := by
    have h := image_eq_image_of_eqOn_frontier (f := Y') (g := Y) isClosed_closure.isOpen_compl hext
      (by rwa [hout]) (hfr.symm ▸ heq.symm) (x := a) (by rwa [hout]) haY.symm
    rw [image_compl_eq Y'.bijective, image_compl_eq Y.bijective, compl_inj_iff] at h
    calc Y' '' V = interior (Y' '' closure V) := by rw [← Y'.image_interior, hint]
      _ = interior (Y '' closure V) := by rw [h]
      _ = Y '' V := by rw [← Y.image_interior, hint]
  set D : ℂ ≃ₜ ℂ := Y'.trans Y.symm
  set T : ℂ ≃ₜ ℂ := D.trans G
  have hGq : IsNormalisedQC k G := ⟨G0, G1, ν, q, hνm, hνb, hG⟩
  have hDq := IsNormalisedQC.trans (F := Y') (G := Y.symm) ⟨Y'0, Y'1, κ', s', hκ'm, hκ'b, hY'⟩
    (IsNormalisedQC.symm ⟨Y0, Y1, κ, s, hκm, hκb, hY⟩ h₀ h₁) h₀ h₁ h₀ h₁
  obtain ⟨hk0, hk1⟩ := composedBound_nonneg_lt_one h₀ h₁ h₀ h₁
  obtain ⟨hK0, hK1⟩ := composedBound_nonneg_lt_one hk0 hk1 h₀ h₁
  have hTq := hDq.trans hGq hk0 hk1 h₀ h₁
  set k₂ := ((k + k) / (1 + k * k) + k) / (1 + (k + k) / (1 + k * k) * k)
  set K := max k k₂
  have hK : 0 ≤ K ∧ K < 1 := ⟨h₀.trans (le_max_left _ _), max_lt h₁ hK1⟩
  obtain ⟨α, t, hαm, hαb, ht⟩ := (hTq.mono (le_max_right k k₂)).exists_coefficient
  have hTfr : ∀ z ∈ frontier V, T z = G z := fun z hz => by
    show G (Y.symm (Y' z)) = G z
    rw [← heq hz, Y.symm_apply_apply]
  have hTimg : T '' V = G '' V := by
    rw [show ⇑T = G ∘ Y.symm ∘ Y' from rfl, image_comp, image_comp, himg, ← image_comp Y.symm,
      show ⇑Y.symm ∘ ⇑Y = id from funext Y.symm_apply_apply, image_id]
  obtain ⟨H, hH⟩ := exists_homeomorph_piecewise T G hTfr hTimg
  refine ⟨H, V.piecewise t q, ?_, ?_, ?_, fun z hz => by simp [hH, hz]⟩
  · rw [hH]
    by_cases h : (0 : ℂ) ∈ V
    · exact (piecewise_eq_of_mem _ _ _ h).trans hTq.map_zero
    · exact (piecewise_eq_of_notMem _ _ _ h).trans G0
  · rw [hH]
    by_cases h : (1 : ℂ) ∈ V
    · exact (piecewise_eq_of_mem _ _ _ h).trans hTq.map_one
    · exact (piecewise_eq_of_notMem _ _ _ h).trans G1
  have hαV : ∀ᵐ z, z ∈ V → κ' z = α z := by
    refine coefficient_ae_eq_of_differentiableOn hK.1 hK.2 hκ'm
      (hκ'b.mono fun z hz => hz.trans (le_max_left _ _)) hαm hαb Y'0 Y'1 hY' hTq.map_zero
      hTq.map_one ht hV ?_
    rw [himg]
    refine (differentiableOn_symm_trans h₀ h₁ hκm hκb hνm hνb Y0 Y1 hY G0 G1 hG hV
      (hν.mono fun z hz hzV => (hz hzV).symm)).congr fun w hw => ?_
    show G (Y.symm (Y' (Y'.symm w))) = _
    rw [Y'.apply_symm_apply]
  rw [hH]
  exact ((hTq.mono (le_max_right k k₂)).hasWeakWirtinger_piecewise
    (hGq.mono (le_max_left k k₂)) hK.1 hK.2 hV hTfr ht hG).congr (EventuallyEq.refl _ _)
      (hαV.mono fun z hz => by by_cases h : z ∈ V <;> simp [h, hz])

namespace Setup

variable {I J : Type*} {S : Setup I J}

open Classical in
/-- **One translate.**  If `z` and `z'` are glued from equivalent deformations, changing the
coefficient of `z` on a translate into that of `z'` moves no point outside the domain, whatever the
coefficient is elsewhere. -/
theorem exists_replace_translate (hS : S.IsValid)
    {x x' z z' : ∀ i, Teichmueller.Deformation (S.frame i)}
    (hx : ∀ i, x i ≈ x' i) (hz : S.IsGlued x z) (hz' : S.IsGlued x' z') {j : J}
    {g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ (S.frame (S.piece j)).group)
    {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) {μ μ' p p' : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ w, ‖μ w‖ ≤ k)
    (hp : HasWeakWirtinger (z (S.piece j)).map p fun w => μ w * p w)
    (hμ'm : AEStronglyMeasurable μ' volume) (hμ'b : ∀ᵐ w, ‖μ' w‖ ≤ k)
    (hp' : HasWeakWirtinger (z' (S.piece j)).map p' fun w => μ' w * p' w)
    {ν q : ℂ → ℂ} {G : ℂ ≃ₜ ℂ} (hνm : AEStronglyMeasurable ν volume) (hνb : ∀ᵐ w, ‖ν w‖ ≤ k)
    (G0 : G 0 = 0) (G1 : G 1 = 1) (hG : HasWeakWirtinger G q fun w => ν w * q w)
    (hν : ∀ᵐ w : ℂ, (w : OnePoint ℂ) ∈ S.translate j g → ν w = μ w) :
    ∃ (H : ℂ ≃ₜ ℂ) (r : ℂ → ℂ), H 0 = 0 ∧ H 1 = 1 ∧
      HasWeakWirtinger H r (fun w =>
        ((↑) ⁻¹' S.translate j g : Set ℂ).piecewise μ' ν w * r w) ∧
      ∀ w : ℂ, (w : OnePoint ℂ) ∈ (S.frame (S.piece j)).boundary → H w = G w := by
  obtain ⟨xj, hxj⟩ := exists_transported (hS.carries (S.τ j)) (x (S.piece (S.τ j)))
  obtain ⟨xj', hxj'⟩ := exists_transported (hS.carries (S.τ j)) (x' (S.piece (S.τ j)))
  obtain ⟨zj, hzj⟩ := exists_transported (hS.carries j) (z (S.piece j))
  obtain ⟨zj', hzj'⟩ := exists_transported (hS.carries j) (z' (S.piece j))
  set y := xj.precomp (hS.pulls j)
  set y' := xj'.precomp (hS.pulls j)
  have hy : y ≈ y' := Teichmueller.Deformation.precomp_congr _
    (Transported.equiv (hS.carries (S.τ j)) (hx _) hxj hxj')
  have hyy : ∀ w : ℂ, (w : OnePoint ℂ) ∈ (S.glued j).boundary → y.map w = y'.map w := fun w hw =>
    OnePoint.coe_injective (by simpa only [onePointCongr_coe] using hy hw)
  -- one bound for all the maps
  obtain ⟨d, hd, hdy⟩ := y.exists_bound
  obtain ⟨d', hd', hdy'⟩ := y'.exists_bound
  set K := max k (max (Real.tanh d) (Real.tanh d'))
  have hK : 0 ≤ K ∧ K < 1 :=
    ⟨h₀.trans (le_max_left _ _), max_lt h₁ (max_lt (Real.tanh_lt_one _) (Real.tanh_lt_one _))⟩
  have hle : ∀ {f : ℂ → ℂ}, (∀ᵐ w, ‖f w‖ ≤ k) → ∀ᵐ w, ‖f w‖ ≤ K := fun hf =>
    hf.mono fun w hw => hw.trans (le_max_left _ _)
  obtain ⟨κ, s, hκm, hκb, hs⟩ :=
    (hdy.mono ((le_max_left _ _).trans (le_max_right k _))).exists_coefficient
  obtain ⟨κ', s', hκ'm, hκ'b, hs'⟩ :=
    (hdy'.mono ((le_max_right _ _).trans (le_max_right k _))).exists_coefficient
  obtain ⟨a, haV, hag⟩ := hS.exists_mem j
  set V := S.disc j
  set c := (S.chart j).out
  set m := (S.chart j * g).out
  set W : Set ℂ := (↑) ⁻¹' S.translate j g
  have hW : MeasurableSet W :=
    ((S.isOpen_translate hS j g).preimage OnePoint.continuous_coe).measurableSet
  -- the coefficient of a glued deformation on the translate
  have disc_eq : ∀ {f pf : ℂ → ℂ} {zz : Teichmueller.Deformation (S.frame (S.piece j))}
      {zzj : Teichmueller.Deformation (S.side j)} {Y : ℂ ≃ₜ ℂ} {η t : ℂ → ℂ},
      AEStronglyMeasurable f volume → (∀ᵐ w, ‖f w‖ ≤ k) →
      HasWeakWirtinger zz.map pf (fun w => f w * pf w) → Transported (S.chart j) zz zzj →
      AEStronglyMeasurable η volume → (∀ᵐ w, ‖η w‖ ≤ K) → Y 0 = 0 → Y 1 = 1 →
      HasWeakWirtinger Y t (fun w => η w * t w) →
      DifferentiableOn ℂ (fun w => Y (zzj.map.symm w)) (zzj.map '' V) →
      ∀ᵐ w, w ∈ V → beltramiPullback m⁻¹ f w = η w := by
    intro f pf zz zzj Y η t hfm hfb hpf hzz hηm hηb Y0 Y1 hY hdiff
    obtain ⟨e, he⟩ := hzz
    obtain ⟨r, hr⟩ := exists_hasWeakWirtinger_of_moebius (F' := zzj.map) (c := e) (g := c) hK.1
      hK.2 hfm (hle hfb) zz.map_zero zz.map_one hpf zzj.map_zero zzj.map_one
      fun u => by rw [← sphereMoebius_eq_out]; exact he u
    have hloc := coefficient_ae_eq_of_differentiableOn hK.1 hK.2
      (aestronglyMeasurable_beltramiPullback c⁻¹ hfm)
      ((ae_comp_moebiusMap c⁻¹ (hle hfb)).mono fun w hw => norm_beltramiPullback_le w hK.1 hw)
      hηm hηb zzj.map_zero zzj.map_one hr Y0 Y1 hY (hS.isOpen j) hdiff
    obtain ⟨e', he'⟩ := zz.exists_conjugates g hg
    have hinv : f =ᵐ[volume] beltramiPullback g.out f :=
      Conjugates.coefficient_invariant (b := e') h₀ h₁ hfm hfb zz.map_zero zz.map_one hpf
        (by rwa [show ((g.out : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = g from
          QuotientGroup.out_eq' g])
    filter_upwards [hloc, beltramiPullback_congr_ae m⁻¹ hinv, ae_denom_ne_zero m⁻¹]
      with w hw hw' hden hwV
    rw [hw', beltramiPullback_beltramiPullback hden, ← hw hwV]
    refine congrFun (beltramiPullback_eq_of_coe_eq ?_ f) w
    simp [m, c]
  have hμκ : ∀ᵐ w, w ∈ V → beltramiPullback m⁻¹ μ w = κ w :=
    disc_eq hμm hμb hp hzj hκm hκb y.map_zero y.map_one hs (hz j xj zj hxj hzj)
  have hμκ' : ∀ᵐ w, w ∈ V → beltramiPullback m⁻¹ μ' w = κ' w :=
    disc_eq hμ'm hμ'b hp' hzj' hκ'm hκ'b y'.map_zero y'.map_one hs' (hz' j xj' zj' hxj' hzj')
  have hmem : ∀ w : ℂ, m⁻¹ 1 0 * w + m⁻¹ 1 1 ≠ 0 → (moebiusMap m⁻¹ w ∈ W ↔ w ∈ V) := fun w hw => by
    simp only [W, translate, mem_preimage]
    rw [← moebiusAtInfinity_coe_of_ne hw, sphereMoebius_eq_out,
      show moebiusAtInfinity m (moebiusAtInfinity m⁻¹ (w : OnePoint ℂ)) = w by
        simpa using moebiusAtInfinity_inv_apply m⁻¹ (w : OnePoint ℂ)]
    exact OnePoint.coe_injective.mem_set_image
  -- the solution in the normalisation of the translate
  set νG := beltramiPullback m⁻¹ ν
  have hνGm := aestronglyMeasurable_beltramiPullback m⁻¹ hνm
  have hνGb : ∀ᵐ w, ‖νG w‖ ≤ K :=
    (ae_comp_moebiusMap m⁻¹ (hle hνb)).mono fun w hw => norm_beltramiPullback_le w hK.1 hw
  have hνκ : ∀ᵐ w, w ∈ V → νG w = κ w := by
    filter_upwards [ae_comp_moebiusMap m⁻¹ hν, hμκ, ae_denom_ne_zero m⁻¹] with w hw hw' hden hwV
    rw [← hw' hwV]
    simp only [νG, beltramiPullback, hw ((hmem w hden).2 hwV)]
  obtain ⟨Gj, qj, Gj0, Gj1, hGj⟩ := exists_solution hK.1 hK.2 hνGm hνGb
  obtain ⟨M, hM⟩ := exists_moebius_of_weakSolutions hK.1 hK.2 hνm (hle hνb) m⁻¹ (ae_eq_refl _)
    hνGm G0 G1 hG (ae_of_all _ fun _ => rfl) Gj0 Gj1 hGj (ae_of_all _ fun _ => rfl)
  obtain ⟨Hj, rj, Hj0, Hj1, hHj, hHjG⟩ := exists_replace_on_set hK.1 hK.2 (hS.isOpen j)
    (hS.isPreconnected j) (hS.isPreconnected_exterior j) (hS.interior_closure j) hνGm hνGb Gj0 Gj1
    hGj hκm hκb y.map_zero y.map_one hs hκ'm hκ'b y'.map_zero y'.map_one hs'
    (fun w hw => hyy w (hS.frontier_subset j w hw)) haV (hyy a hag) hνκ
  have hν'm : AEStronglyMeasurable (W.piecewise μ' ν) volume :=
    hμ'm.restrict.piecewise hW hνm.restrict
  have hν'b : ∀ᵐ w, ‖W.piecewise μ' ν w‖ ≤ K := by
    filter_upwards [hle hμ'b, hle hνb] with w h1 h2
    by_cases h : w ∈ W <;> simp [h, h1, h2]
  obtain ⟨H, r, H0, H1, hH⟩ := exists_solution hK.1 hK.2 hν'm hν'b
  have hpb : V.piecewise κ' νG =ᵐ[volume] beltramiPullback m⁻¹ (W.piecewise μ' ν) := by
    filter_upwards [hμκ', ae_denom_ne_zero m⁻¹] with w hw hden
    by_cases hwV : w ∈ V
    · rw [piecewise_eq_of_mem _ _ _ hwV, ← hw hwV]
      simp only [beltramiPullback, piecewise_eq_of_mem _ _ _ ((hmem w hden).2 hwV)]
    · simp only [piecewise_eq_of_notMem _ _ _ hwV, νG, beltramiPullback,
        piecewise_eq_of_notMem _ _ _ (mt (hmem w hden).1 hwV)]
  obtain ⟨M', hM'⟩ := exists_moebius_of_weakSolutions hK.1 hK.2 hν'm hν'b m⁻¹ hpb
    (hκ'm.restrict.piecewise (hS.isOpen j).measurableSet hνGm.restrict) H0 H1 hH
    (ae_of_all _ fun _ => rfl) Hj0 Hj1 hHj (ae_of_all _ fun _ => rfl)
  have hsame : ∀ u ∉ S.translate j g,
      sphereMoebius (M' : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (H.onePointCongr u) =
        sphereMoebius (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (G.onePointCongr u) := by
    intro u hu
    have hu' : moebiusAtInfinity m u ∉ ((↑) '' V : Set (OnePoint ℂ)) := by
      rwa [← sphereMoebius_eq_out]
    have e : Hj.onePointCongr (moebiusAtInfinity m u) =
        Gj.onePointCongr (moebiusAtInfinity m u) := by
      generalize moebiusAtInfinity m u = v at hu' ⊢
      induction v using OnePoint.rec with
      | infty => rfl
      | coe w => rw [onePointCongr_coe, onePointCongr_coe, hHjG w fun h => hu' ⟨w, h, rfl⟩]
    rw [hM, hM', moebiusAtInfinity_inv_apply] at e
    simpa only [sphereMoebius_mk] using e
  have hb : ∀ u ∈ (S.frame (S.piece j)).boundary, u ∉ S.translate j g := fun u hu h =>
    notMem_boundary_of_mem_translate hS hg h hu
  have hMM : (M' : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = M := by
    refine eq_of_three ?_ ?_ ?_
    · simpa [onePointCongr_coe, H0, G0] using hsame _ (hb _ (S.frame (S.piece j)).zero_mem)
    · simpa [onePointCongr_coe, H1, G1] using hsame _ (hb _ (S.frame (S.piece j)).one_mem)
    · exact hsame ∞ (hb _ (S.frame (S.piece j)).infty_mem)
  refine ⟨H, r, H0, H1, hH, fun w hw => OnePoint.coe_injective ?_⟩
  have := hsame w (hb _ hw)
  rw [hMM, onePointCongr_coe, onePointCongr_coe] at this
  exact (sphereMoebius _).injective this

open Classical in
/-- **Glued deformations are unique.**  Deformations glued from equivalent ones are equivalent. -/
theorem IsGlued.equiv [Finite J] (hS : S.IsValid)
    {x x' z z' : ∀ i, Teichmueller.Deformation (S.frame i)}
    (hx : ∀ i, x i ≈ x' i) (hz : S.IsGlued x z) (hz' : S.IsGlued x' z') (i : I) :
    z i ≈ z' i := by
  have := hS.countable i
  obtain ⟨d, hd, hdz⟩ := (z i).exists_bound
  obtain ⟨d', hd', hdz'⟩ := (z' i).exists_bound
  set k := Real.tanh (max d d')
  have h₀ : 0 ≤ k := tanh_nonneg (hd.trans (le_max_left _ _))
  have h₁ : k < 1 := Real.tanh_lt_one _
  obtain ⟨μ, p, hμm, hμb, hp⟩ := (hdz.mono (tanh_mono (le_max_left d d'))).exists_coefficient
  obtain ⟨μ', p', hμ'm, hμ'b, hp'⟩ :=
    (hdz'.mono (tanh_mono (le_max_right d d'))).exists_coefficient
  set T : J × (S.frame i).group → Set ℂ := fun t => (↑) ⁻¹' S.translate t.1 t.2
  let P := {t : J × (S.frame i).group // S.piece t.1 = i}
  set U : Finset P → Set ℂ := fun s => ⋃ t ∈ s, T t.1
  have hUm : ∀ s, MeasurableSet (U s) := fun s => Finset.measurableSet_biUnion _ fun t _ =>
    ((S.isOpen_translate hS _ _).preimage OnePoint.continuous_coe).measurableSet
  have hνm : ∀ s, AEStronglyMeasurable ((U s).piecewise μ' μ) volume := fun s =>
    hμ'm.restrict.piecewise (hUm s) hμm.restrict
  have hνb : ∀ s, ∀ᵐ w, ‖(U s).piecewise μ' μ w‖ ≤ k := fun s => by
    filter_upwards [hμ'b, hμb] with w h1 h2
    by_cases h : w ∈ U s
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact h1
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact h2
  have key : ∀ s, ∃ (H : ℂ ≃ₜ ℂ) (r : ℂ → ℂ), H 0 = 0 ∧ H 1 = 1 ∧
      HasWeakWirtinger H r (fun w => (U s).piecewise μ' μ w * r w) ∧
      ∀ w : ℂ, (w : OnePoint ℂ) ∈ (S.frame i).boundary → H w = (z i).map w := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨(z i).map, p, (z i).map_zero, (z i).map_one, ?_, fun w _ => rfl⟩
      simpa [U] using hp
    | @insert t s hts ih =>
      obtain ⟨H, r, H0, H1, hH, hHb⟩ := ih
      have hUi : U (insert t s) = T t.1 ∪ U s := Finset.set_biUnion_insert _ _ _
      by_cases hold : T t.1 ⊆ U s
      · rw [hUi, union_eq_self_of_subset_left hold]
        exact ⟨H, r, H0, H1, hH, hHb⟩
      obtain ⟨⟨j, g⟩, hj⟩ := t
      dsimp only at hj hold hUi
      subst hj
      have hν : ∀ w : ℂ, w ∈ T (j, g) → w ∉ U s := fun w hw hwU => by
        obtain ⟨t', ht', hwt⟩ := mem_iUnion₂.1 hwU
        refine hold fun v hv => mem_iUnion₂.2 ⟨t', ht', ?_⟩
        exact (translate_eq_of_nonempty_inter hS t'.2.symm g.2 t'.1.2.2 ⟨_, hw, hwt⟩).subset hv
      obtain ⟨H', r', H'0, H'1, hH', hH'b⟩ := exists_replace_translate hS hx hz hz' g.2 h₀ h₁
        hμm hμb hp hμ'm hμ'b hp' (hνm s) (hνb s) H0 H1 hH
        (ae_of_all _ fun w hw => piecewise_eq_of_notMem _ _ _ (hν w hw))
      refine ⟨H', r', H'0, H'1, ?_, fun w hw => (hH'b w hw).trans (hHb w hw)⟩
      convert hH' using 2 with w
      rw [hUi]
      by_cases h1 : w ∈ T (j, g)
      · simp [piecewise, h1, T]
      · simp [piecewise, h1, T]
  choose H r H0 H1 hH hHb using key
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset P))
  have hlim : ∀ᵐ w, Tendsto (fun n => (U (s n)).piecewise μ' μ w) atTop (𝓝 (μ' w)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hS.null i)] with w hw
    obtain ⟨j, hj, g, hg, hwt⟩ := hS.cover i (w : OnePoint ℂ) hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_atTop.1 hs {⟨(j, ⟨g, hg⟩), hj⟩}] with n hn
    exact (piecewise_eq_of_mem _ _ _ (mem_iUnion₂.2
      ⟨⟨(j, ⟨g, hg⟩), hj⟩, hn (Finset.mem_singleton_self _), hwt⟩)).symm
  intro u hu
  induction u using OnePoint.rec with
  | infty => rfl
  | coe w =>
    have h := (tendsto_of_coefficients_ae h₀ h₁ (fun n => hνm (s n)) (fun n => hνb (s n)) hlim
      (fun n => H0 _) (fun n => H1 _) (fun n => hH _) (z' i).map_zero (z' i).map_one hp' w).1
    rw [onePointCongr_coe, onePointCongr_coe]
    exact congrArg _ (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hHb _ w hu).symm) h)

end Setup

end Kleinian.Gluing

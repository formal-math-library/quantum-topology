/-
Parameters with a singular zero, for families of Fredholm equations of finite differentiability.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FloerAnalysis.SS.CriticalValues
import Canon.Lemmas.FloerAnalysis.SS.ParametrisedLinear
import Canon.Lemmas.FloerAnalysis.SS.Straightening

/-!
# Singular parameters of a family of finite differentiability

Let `F` be a map of class `C^k` from an open subset of `X × P` to `Z`, whose derivative at a zero
is onto and whose part along `X` is a Fredholm operator of index less than `k`.  Near this zero
the parameters which carry a singular zero form a closed set without interior.

## Main results

* `FurtherProofs.PropertyP.exists_nhds_singular_parameters`.
-/

open Set Filter Topology Function
open scoped ContDiff
open FloerAnalysis

namespace FurtherProofs.PropertyP

variable {X P Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- In coordinates in which `F` is the first projection, the derivative of the parameter along
the zeros is the projection of the kernel of the derivative of `F` to the parameters. -/
private theorem exists_kernelEquiv {r : WithTop ℕ∞} (hr : r ≠ 0) {F : X × P → Z}
    (Φ : OpenPartialHomeomorph (X × P) (Z × K)) (hΦc : ContDiffOn ℝ r Φ Φ.source)
    (hΦs : ContDiffOn ℝ r Φ.symm Φ.target) (hfst : ∀ z ∈ Φ.source, (Φ z).1 = F z)
    {κ : K} (hκ : ((0 : Z), κ) ∈ Φ.target) :
    ∃ e : K ≃L[ℝ] (fderiv ℝ F (Φ.symm (0, κ))).ker,
      fderiv ℝ (fun κ => (Φ.symm (0, κ)).2) κ =
        ((ContinuousLinearMap.snd ℝ X P).comp (fderiv ℝ F (Φ.symm (0, κ))).ker.subtypeL).comp
          (e : K →L[ℝ] (fderiv ℝ F (Φ.symm (0, κ))).ker) := by
  have hz := Φ.map_target hκ
  set z := Φ.symm (0, κ) with hzdef
  set p : Z × K := ((0 : Z), κ)
  have hS : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm p) p :=
    ((hΦs.contDiffAt (Φ.open_target.mem_nhds hκ)).differentiableAt hr).hasFDerivAt
  have hT : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
    ((hΦc.contDiffAt (Φ.open_source.mem_nhds hz)).differentiableAt hr).hasFDerivAt
  have hΦz : Φ z = p := Φ.right_inv hκ
  set S := fderiv ℝ Φ.symm p
  set T := fderiv ℝ Φ z
  have hTS : ∀ v, T (S v) = v := fun v => by
    have h : T.comp S = ContinuousLinearMap.id ℝ (Z × K) := by
      refine (hT.comp p hS).unique ((hasFDerivAt_id p).congr_of_eventuallyEq ?_)
      filter_upwards [Φ.open_target.mem_nhds hκ] with q hq
      simpa using Φ.right_inv hq
    simpa using congrArg (fun A : Z × K →L[ℝ] Z × K => A v) h
  have hST : ∀ v, S (T v) = v := fun v => by
    have h : S.comp T = ContinuousLinearMap.id ℝ (X × P) := by
      refine ((hΦz.symm ▸ hS : HasFDerivAt Φ.symm S (Φ z)).comp z hT).unique
        ((hasFDerivAt_id z).congr_of_eventuallyEq ?_)
      filter_upwards [Φ.open_source.mem_nhds hz] with q hq
      simpa using Φ.left_inv hq
    simpa using congrArg (fun A : X × P →L[ℝ] X × P => A v) h
  have hFd : ∀ v, fderiv ℝ F z v = (T v).1 := fun v => by
    have h : (ContinuousLinearMap.fst ℝ Z K).comp T = fderiv ℝ F z := by
      refine ((hasFDerivAt_fst.comp z hT).congr_of_eventuallyEq ?_).fderiv.symm
      filter_upwards [Φ.open_source.mem_nhds hz] with q hq
      exact (hfst q hq).symm
    rw [← h]
    rfl
  have hgd : fderiv ℝ (fun κ => (Φ.symm (0, κ)).2) κ =
      ((ContinuousLinearMap.snd ℝ X P).comp S).comp (ContinuousLinearMap.inr ℝ Z K) :=
    ((hasFDerivAt_snd.comp p hS).comp κ (hasFDerivAt_prodMk_right (0 : Z) κ)).fderiv
  have hmem : ∀ δ : K, S.comp (ContinuousLinearMap.inr ℝ Z K) δ ∈ (fderiv ℝ F z).ker :=
    fun δ => by
      change fderiv ℝ F z (S (0, δ)) = 0
      rw [hFd, hTS]
  refine ⟨ContinuousLinearEquiv.equivOfInverse
    ((S.comp (ContinuousLinearMap.inr ℝ Z K)).codRestrict _ hmem)
    (((ContinuousLinearMap.snd ℝ Z K).comp T).comp (fderiv ℝ F z).ker.subtypeL) ?_ ?_, ?_⟩
  · intro δ
    change (T (S (0, δ))).2 = δ
    rw [hTS]
  · intro v
    refine Subtype.ext ?_
    change S (0, (T v.1).2) = v.1
    have h : (T v.1).1 = 0 := (hFd v.1).symm.trans v.2
    rw [← h, Prod.mk.eta, hST]
  · rw [hgd]
    rfl

variable [CompleteSpace X] [CompleteSpace P] [CompleteSpace Z]

/-- **Singular parameters near a zero.**  If `F` is of class `C^k`, its derivative at the zero
`z₀` is onto and its part along `X` is Fredholm of index less than `k`, then `z₀` has a
neighbourhood on which the parameters carrying a singular zero form a closed set without
interior. -/
theorem exists_nhds_singular_parameters {k : ℕ} (hk : 1 ≤ k) {U : Set (X × P)} (hU : IsOpen U)
    {F : X × P → Z} (hF : ContDiffOn ℝ k F U) {z₀ : X × P} (hz₀ : z₀ ∈ U) (hF₀ : F z₀ = 0)
    (hsurj : Surjective (fderiv ℝ F z₀))
    (hD : ((fderiv ℝ F z₀).comp (.inl ℝ X P)).IsFredholm)
    (hidx : ((fderiv ℝ F z₀).comp (.inl ℝ X P)).toLinearMap.index < k) :
    ∃ N ∈ 𝓝 z₀,
      IsClosed (Prod.snd '' (N ∩ {z | F z = 0 ∧
        ¬ Surjective ((fderiv ℝ F z).comp (.inl ℝ X P))})) ∧
      interior (Prod.snd '' (N ∩ {z | F z = 0 ∧
        ¬ Surjective ((fderiv ℝ F z).comp (.inl ℝ X P))})) = ∅ := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  obtain ⟨Φ, hz₀Φ, -, hΦc, hΦs, hfst, hΦz₀, honto⟩ := exists_straightening hk0
    hU hF hz₀ (LinearMap.range_eq_top.2 hsurj)
    (closedComplemented_ker_of_isFredholm_inl _ hsurj hD)
  have : CompleteSpace (fderiv ℝ F z₀).ker :=
    (fderiv ℝ F z₀).isClosed_ker.completeSpace_coe
  set O : Set (fderiv ℝ F z₀).ker := {κ | ((0 : Z), κ) ∈ Φ.target}
  have hO : IsOpen O := Φ.open_target.preimage (by fun_prop)
  set g : (fderiv ℝ F z₀).ker → P := fun κ => (Φ.symm (0, κ)).2 with hgdef
  have hg : ContDiffOn ℝ k g O := (contDiff_snd.comp_contDiffOn hΦs).comp
    (contDiff_prodMk_right (0 : Z)).contDiffOn fun κ hκ => hκ
  have hΦ₀ : Φ z₀ = (0, 0) := by rw [hΦz₀, hF₀]
  have h₀O : (0 : (fderiv ℝ F z₀).ker) ∈ O := by
    show ((0 : Z), (0 : (fderiv ℝ F z₀).ker)) ∈ Φ.target
    rw [← hΦ₀]
    exact Φ.map_source hz₀Φ
  have hback₀ : Φ.symm (0, 0) = z₀ := by rw [← hΦ₀, Φ.left_inv hz₀Φ]
  have hiff : ∀ κ ∈ O, (Surjective (fderiv ℝ g κ) ↔
      Surjective ((fderiv ℝ F (Φ.symm (0, κ))).comp (.inl ℝ X P))) := by
    intro κ hκ
    obtain ⟨e, he⟩ := exists_kernelEquiv hk0 Φ hΦc hΦs hfst hκ
    rw [← surjective_paramProjection_iff _ (honto _ (Φ.map_target hκ)), hgdef, he,
      ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, e.surjective.of_comp_iff]
  -- the projection at `z₀` is Fredholm, of the index of the part along `X`
  obtain ⟨hgT, hgi⟩ : (fderiv ℝ g 0).IsFredholm ∧ (fderiv ℝ g 0).toLinearMap.index < k := by
    obtain ⟨e, he⟩ := exists_kernelEquiv hk0 Φ hΦc hΦs hfst h₀O
    have hD' : ((fderiv ℝ F (Φ.symm (0, 0))).comp (.inl ℝ X P)).IsFredholm := by
      rwa [hback₀]
    have hi : ((fderiv ℝ F (Φ.symm (0, 0))).comp (.inl ℝ X P)).toLinearMap.index < k := by
      rwa [hback₀]
    have hs : Surjective (fderiv ℝ F (Φ.symm (0, 0))) := by rwa [hback₀]
    have h := isFredholm_equiv_comp (isFredholm_paramProjection _ hD') e
      (ContinuousLinearEquiv.refl ℝ P)
    rw [hgdef, he]
    have hc : ((ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P).comp
        (((ContinuousLinearMap.snd ℝ X P).comp
          (fderiv ℝ F (Φ.symm (0, 0))).ker.subtypeL).comp
          (e : (fderiv ℝ F z₀).ker →L[ℝ] (fderiv ℝ F (Φ.symm (0, 0))).ker))) =
        ((ContinuousLinearMap.snd ℝ X P).comp
          (fderiv ℝ F (Φ.symm (0, 0))).ker.subtypeL).comp
          (e : (fderiv ℝ F z₀).ker →L[ℝ] (fderiv ℝ F (Φ.symm (0, 0))).ker) := by
      ext; rfl
    rw [hc, index_paramProjection _ hs] at h
    exact ⟨h.1, h.2 ▸ hi⟩
  obtain ⟨N', hN', hN'O, hcl, hint⟩ := exists_nhds_critical_values hO hk hg h₀O hgT hgi
  refine ⟨Φ.source ∩ Φ ⁻¹' (Prod.snd ⁻¹' N'), Filter.inter_mem (Φ.open_source.mem_nhds hz₀Φ)
    ((Φ.continuousAt hz₀Φ).preimage_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (by rw [hΦ₀]; exact hN'))), ?_⟩
  suffices heq : Prod.snd '' ((Φ.source ∩ Φ ⁻¹' (Prod.snd ⁻¹' N')) ∩
      {z | F z = 0 ∧ ¬ Surjective ((fderiv ℝ F z).comp (.inl ℝ X P))}) =
      g '' (N' ∩ {κ | ¬ Surjective (fderiv ℝ g κ)}) by
    rw [heq]
    exact ⟨hcl, hint⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨⟨hzs, hzN⟩, hz0, hzD⟩, rfl⟩
    have hz : Φ z = (0, (Φ z).2) := Prod.ext ((hfst z hzs).trans hz0) rfl
    have hback : Φ.symm (0, (Φ z).2) = z := by rw [← hz, Φ.left_inv hzs]
    exact ⟨(Φ z).2, ⟨hzN, fun h => hzD (hback ▸ (hiff _ (hN'O hzN)).1 h)⟩,
      congrArg Prod.snd hback⟩
  · rintro _ ⟨κ, ⟨hκN, hκ⟩, rfl⟩
    have hκO : κ ∈ O := hN'O hκN
    refine ⟨Φ.symm (0, κ), ⟨⟨Φ.map_target hκO, ?_⟩, ?_, fun h => hκ ((hiff κ hκO).2 h)⟩, rfl⟩
    · show (Φ (Φ.symm (0, κ))).2 ∈ N'
      rw [Φ.right_inv hκO]
      exact hκN
    · rw [← hfst _ (Φ.map_target hκO), Φ.right_inv hκO]

end FurtherProofs.PropertyP

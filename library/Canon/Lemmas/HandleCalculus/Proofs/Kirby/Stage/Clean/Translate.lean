/-
Tubes moved in general position to the rows.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Regular

/-!
# Tubes in general position to the rows

After a translation in the normal coordinate the cores meet neither the axis nor the arcs over the
rows with real first coordinate, and cross the rows transversally.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.exists_translate`.
-/

noncomputable section

open Set Metric Function Module Real MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)
open HandleCalculus.HollowCut (bump cutFun)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
  {T : Fin d → ℝ × ℂ → Y.carrier}

namespace IsColumnLevel

variable (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include h

/-- A map into the level is smooth in space. -/
theorem contDiff_comp_tube (hT : Cerf.IsTubes T) (i : Fin d) :
    ContDiff ℝ ∞ fun p => j (T i p) := by
  have h1 := h.isLevelCopy.1.comp (hT.contMDiff i)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  exact h1.contDiff

omit h in
/-- Along the first coordinate the cut has the slope of its square. -/
theorem fderiv_cut_join (p : E4) (a : ℂ) :
    fderiv ℝ (columnCut k (pairCentre k)) p (join a 0) = 2 * ⟪firstCoord p, a⟫ := by
  have hd : HasFDerivAt (columnCut k (pairCentre k)) (fderiv ℝ (columnCut k (pairCentre k)) p) p :=
    (HollowCut.contDiff_cutFun.differentiable (by simp) p).hasFDerivAt
  have hp : p + (0 : ℝ) • join a 0 = p := by simp
  have h1 : HasDerivAt (fun t : ℝ => p + t • join a 0) (join a 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (join a 0)).const_add p
  have h2 : HasDerivAt (fun t : ℝ => columnCut k (pairCentre k) (p + t • join a 0))
      (fderiv ℝ (columnCut k (pairCentre k)) p (join a 0)) 0 := by
    rw [← hp] at hd
    have := hd.comp_hasDerivAt (0 : ℝ) h1
    simp only [hp] at this
    exact this
  have h3 : HasDerivAt (fun t : ℝ => firstCoord p + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (firstCoord p)
  have h4 : HasDerivAt (fun t : ℝ => columnCut k (pairCentre k) (p + t • join a 0))
      (2 * ⟪firstCoord p, a⟫) 0 := by
    have e : ∀ t : ℝ, columnCut k (pairCentre k) (p + t • join a 0) =
        ‖firstCoord p + t • a‖ ^ 2 - ((1 / 2) ^ 2 - ‖secondCoord p‖ ^ 2) * (1 - ∑ i,
          bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (‖secondCoord p - pairCentre k i‖ ^ 2)) :=
      fun t => by
        have e1 : firstCoord (p + t • join a 0) = firstCoord p + t • a := by
          apply Complex.ext <;> simp [firstCoord, join]
        have e2 : secondCoord (p + t • join a 0) = secondCoord p := by
          apply Complex.ext <;> simp [secondCoord, join]
        rw [columnCut, cutFun_eq_coords, e1, e2]
    simp only [e]
    simpa using (h3.norm_sq).sub_const (((1 / 2 : ℝ) ^ 2 - ‖secondCoord p‖ ^ 2) * (1 - ∑ i,
      bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (‖secondCoord p - pairCentre k i‖ ^ 2)))
  exact h2.unique h4

/-- Where the cut can absorb every value of a linear map, the composite with a tube is onto. -/
theorem surjective_fderiv_comp (hT : Cerf.IsTubes T) {i : Fin d} {p : ℝ × ℂ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : E4 →L[ℝ] F)
    (hℓ : ∀ y, ∃ v, fderiv ℝ (columnCut k (pairCentre k)) (j (T i p)) v = 0 ∧ ℓ v = y) :
    Surjective (ℓ.comp (fderiv ℝ (fun q => j (T i q)) p)) := by
  set L := fderiv ℝ (fun q => j (T i q)) p
  set C := fderiv ℝ (columnCut k (pairCentre k)) (j (T i p))
  have hN : (columnNode k (pairCentre k)).IsRegular := isRegular_cut h.cutData
  have hL : HasFDerivAt (fun q => j (T i q)) L p :=
    ((h.contDiff_comp_tube hT i).differentiable (by simp) p).hasFDerivAt
  have hinj : Injective L := by
    have h1 := (h.isLevelCopy.isTubeSystem hT).mfderiv_injective i p
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at h1
    exact h1
  have hC : C.comp L = 0 := by
    refine ((HollowCut.contDiff_cutFun.differentiable (by simp) _).hasFDerivAt.comp p hL).unique
      ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => ?_))
    exact (h.isLevelCopy.isTubeSystem hT).mem i q
  have hC0 : C ≠ 0 := fun e => by
    have hne := hN.mfderiv_ne_zero (j (T i p)) ((h.isLevelCopy.isTubeSystem hT).mem i p)
    rw [mfderiv_eq_fderiv] at hne
    exact hne e
  have hker : LinearMap.range L.toLinearMap = LinearMap.ker C.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact DFunLike.congr_fun hC v
    · rw [LinearMap.finrank_range_of_inj hinj]
      obtain ⟨v, hv⟩ : ∃ v, C v ≠ 0 := by
        by_contra! e
        exact hC0 (ContinuousLinearMap.ext e)
      have hsum := LinearMap.finrank_range_add_finrank_ker C.toLinearMap
      have hr : LinearMap.range C.toLinearMap = ⊤ := LinearMap.range_eq_top.2 fun y =>
        ⟨(y / C v) • v, by simp [hv]⟩
      rw [hr, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hsum
      rw [show finrank ℝ (ℝ × ℂ) = 3 by simp [Module.finrank_prod, Complex.finrank_real_complex]]
      exact (show finrank ℝ (LinearMap.ker C.toLinearMap) = 3 from
        Nat.add_left_cancel (n := 1) (hsum.trans (by norm_num))).le
  intro y
  obtain ⟨v, hv, rfl⟩ := hℓ y
  obtain ⟨u, hu⟩ : v ∈ LinearMap.range L.toLinearMap := hker ▸ hv
  exact ⟨u, congrArg ℓ hu⟩

omit h in
/-- The first coordinate as a linear map. -/
theorem exists_firstCLM : ∃ ℓ : E4 →L[ℝ] ℂ, ∀ v, ℓ v = firstCoord v :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun := firstCoord
      map_add' := fun v w => by apply Complex.ext <;> simp [firstCoord]
      map_smul' := fun r v => by apply Complex.ext <;> simp [firstCoord] }, fun _ => rfl⟩

omit h in
/-- The second coordinate as a linear map. -/
theorem exists_secondCLM : ∃ ℓ : E4 →L[ℝ] ℂ, ∀ v, ℓ v = secondCoord v :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun := secondCoord
      map_add' := fun v w => by apply Complex.ext <;> simp [secondCoord]
      map_smul' := fun r v => by apply Complex.ext <;> simp [secondCoord] }, fun _ => rfl⟩

/-- **General position.** -/
theorem exists_translate (hT : Cerf.IsTubes T) (hleft : ∀ i p, T i p ∈ leftRegion j (1 / 32)) :
    ∃ T₁ : Fin d → ℝ × ℂ → Y.carrier, IsLeftIsotopic k (pairCentre k) j T T₁ ∧
      Cerf.IsTubes T₁ ∧ (∀ i p, T₁ i p ∈ leftRegion j (1 / 32)) ∧
      (∀ i s, firstCoord (j (T₁ i (s, 0))) ≠ 0) ∧
      (∀ i s l, (secondCoord (j (T₁ i (s, 0)))).im = rowHeight k l →
        (firstCoord (j (T₁ i (s, 0)))).im ≠ 0 ∧
        deriv (fun t => (secondCoord (j (T₁ i (t, 0)))).im) s ≠ 0) := by
  obtain ⟨P, hP⟩ := exists_firstCLM
  obtain ⟨Q, hQ⟩ := exists_secondCLM
  set F : Fin d → ℝ × ℂ → E4 := fun i p => j (T i p)
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i => h.contDiff_comp_tube hT i
  have hFd : ∀ i p, HasFDerivAt (F i) (fderiv ℝ (F i) p) p := fun i p =>
    ((hF i).differentiable (by simp) p).hasFDerivAt
  -- what the cut absorbs
  have habs : ∀ p : E4, firstCoord p ≠ 0 → ∀ v : E4, ∃ t : ℝ,
      fderiv ℝ (columnCut k (pairCentre k)) p (v + t • join (firstCoord p) 0) = 0 :=
    fun p hp v => by
    refine ⟨-(fderiv ℝ (columnCut k (pairCentre k)) p v) / (2 * ⟪firstCoord p, firstCoord p⟫), ?_⟩
    have hne : (2 : ℝ) * ⟪firstCoord p, firstCoord p⟫ ≠ 0 :=
      mul_ne_zero two_ne_zero (by simpa using hp)
    rw [map_add, map_smul, fderiv_cut_join, smul_eq_mul, div_mul_cancel₀ _ hne]
    ring
  have hA : ∀ᵐ w : ℂ, ∀ i s, firstCoord (F i (s, w)) ≠ 0 := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [ae_notMem_zeros isOpen_univ (P.contDiff.comp (hF i)).contDiffOn] with w hw s h0
    refine hw s (mem_univ _) (by simp [hP, h0]) ?_
    rw [(P.hasFDerivAt.comp _ (hFd i _)).fderiv]
    refine h.surjective_fderiv_comp hT P fun y => ⟨join y 0, ?_, ?_⟩
    · rw [fderiv_cut_join, show firstCoord (j (T i (s, w))) = 0 from h0]
      simp
    · rw [hP, Kirby.Straightening.firstCoord_join]
  have hop : ∀ i, IsOpen {p | firstCoord (F i p) ≠ 0} := fun i =>
    isOpen_ne_fun (Kirby.Straightening.contDiff_firstCoord.continuous.comp (hF i).continuous)
      continuous_const
  have hB : ∀ᵐ w : ℂ, ∀ i (l : Fin k) s, firstCoord (F i (s, w)) ≠ 0 →
      (secondCoord (F i (s, w))).im = rowHeight k l →
      (firstCoord (F i (s, w))).im ≠ 0 ∧
        fderiv ℝ (fun p => (secondCoord (F i p)).im) (s, w) (1, 0) ≠ 0 := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun l => ?_
    set ℓ : E4 →L[ℝ] ℂ := Complex.ofRealCLM.comp (Complex.imCLM.comp Q) +
      (Complex.I • Complex.ofRealCLM).comp (Complex.imCLM.comp P)
    filter_upwards [ae_notMem_zeros (hop i)
        ((ℓ.contDiff.comp (hF i)).sub (contDiff_const (c := (rowHeight k l : ℂ)))).contDiffOn,
      ae_deriv_ne_zero (hop i) ((Complex.imCLM.contDiff.comp (Q.contDiff.comp (hF i))).sub
        (contDiff_const (c := rowHeight k l))).contDiffOn] with w hw hw' s hne hrow
    have hg : HasFDerivAt (fun p => (secondCoord (F i p)).im)
        (Complex.imCLM.comp (Q.comp (fderiv ℝ (F i) (s, w)))) (s, w) :=
      ((Complex.imCLM.hasFDerivAt.comp _ (Q.hasFDerivAt.comp _ (hFd i _)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => by simp [hQ])
    refine ⟨fun him => ?_, ?_⟩
    · refine hw s hne ?_ ?_
      · apply Complex.ext <;> simp [ℓ, hP, hQ, hrow, him]
      · rw [((ℓ.hasFDerivAt.comp _ (hFd i (s, w))).sub_const (rowHeight k l : ℂ)).fderiv]
        refine h.surjective_fderiv_comp hT ℓ fun y => ?_
        obtain ⟨t, ht⟩ := habs _ hne (join ((y.im : ℂ) * Complex.I) ((y.re : ℂ) * Complex.I))
        refine ⟨_, ht, ?_⟩
        apply Complex.ext <;> simp [ℓ, hP, hQ, join, Kirby.firstCoord, secondCoord] at him ⊢
        exact Or.inr him
    · rw [hg.fderiv]
      have e : fderiv ℝ (fun p => (secondCoord (F i p)).im - rowHeight k l) (s, w) =
          Complex.imCLM.comp (Q.comp (fderiv ℝ (F i) (s, w))) := (hg.sub_const _).fderiv
      have e' : (fun p => ((Complex.imCLM ∘ Q ∘ F i) p) - rowHeight k l) =
          fun p => (secondCoord (F i p)).im - rowHeight k l := by
        funext p
        simp [hQ]
      rw [← e, ← e']
      refine hw' s hne (by simp [hQ, hrow]) ?_
      rw [e', e]
      intro h0
      have hsur := h.surjective_fderiv_comp hT (i := i) (p := (s, w)) (Complex.imCLM.comp Q)
        fun y => by
          obtain ⟨t, ht⟩ := habs _ hne (join 0 ((y : ℂ) * Complex.I))
          exact ⟨_, ht, by simp [hQ, join, secondCoord]⟩
      obtain ⟨v, hv⟩ := hsur 1
      rw [show ((Complex.imCLM.comp Q).comp (fderiv ℝ (fun q => j (T i q)) (s, w))) v =
        (Complex.imCLM.comp (Q.comp (fderiv ℝ (F i) (s, w)))) v from rfl, h0] at hv
      simp at hv
  obtain ⟨δ, hδA, hδB⟩ := (hA.and hB).exists
  set H : ℝ → Fin d → ℝ × ℂ → Y.carrier :=
    fun u i p => T i (p.1, p.2 + (smoothTransition u : ℂ) * δ)
  have hΨ : ∀ a : ℂ, ContDiff ℝ ∞ fun p : ℝ × ℂ => ((p.1, p.2 + a) : ℝ × ℂ) := fun a =>
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have hH : ∀ u, Cerf.IsTubes (H u) := fun u =>
    Cerf.isTubes_comp (S := univ) (Ψ := fun _ p => (p.1, p.2 + (smoothTransition u : ℂ) * δ))
      hT.contMDiff hT.periodic (fun i s w _ => hT.mfderiv_bijective i (s, w))
      (fun i l s t w _ w' _ => hT.injective i l s t w w') (fun _ => hΨ _) (fun _ t w => by simp)
      (fun _ p q e => by
        simp only [Prod.mk.injEq, add_left_inj] at e
        exact Prod.ext e.1 e.2)
      (fun _ p => by
        rw [show (fun q : ℝ × ℂ => ((q.1, q.2 + (smoothTransition u : ℂ) * δ) : ℝ × ℂ)) =
          fun q => q + ((0 : ℝ), (smoothTransition u : ℂ) * δ) from
            funext fun q => by simp [Prod.ext_iff],
          fderiv_add_const, fderiv_fun_id]
        exact bijective_id)
      fun _ _ => mem_univ _
  have hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2 := fun i =>
    (hT.contMDiff i).comp ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((contMDiff_snd.comp contMDiff_snd).add
        (((Complex.ofRealCLM.contDiff.comp smoothTransition.contDiff).mul
          (contDiff_const (c := δ))).contMDiff.comp contMDiff_fst)))
  refine ⟨H 1, ?_, hH 1, fun i p => hleft i _, fun i s => ?_, fun i s l hl => ?_⟩
  · have := h.isLeftIsotopic_of_family hs hH fun u i p => hleft i _
    rwa [show H 0 = T by funext i p; simp [H, smoothTransition.zero]] at this
  · simpa [H, F, smoothTransition.one] using hδA i s
  · simp only [H, smoothTransition.one, Complex.ofReal_one, one_mul, zero_add] at hl ⊢
    obtain ⟨h1, h2⟩ := hδB i l s (hδA i s) hl
    refine ⟨h1, ?_⟩
    have hd : DifferentiableAt ℝ (fun p => (secondCoord (F i p)).im) (s, δ) :=
      ((Complex.imCLM.contDiff.comp (Q.contDiff.comp (hF i))).differentiable (by simp) _)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by simp [hQ])
    have hc : HasDerivAt (fun t : ℝ => ((t, δ) : ℝ × ℂ)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s δ)
    rw [show (fun t => (secondCoord (j (T i (t, δ)))).im) =
      (fun p => (secondCoord (F i p)).im) ∘ fun t : ℝ => ((t, δ) : ℝ × ℂ) from rfl,
      (hd.hasFDerivAt.comp_hasDerivAt s hc).deriv]
    exact h2

end IsColumnLevel

end HandleCalculus.Calculus

end

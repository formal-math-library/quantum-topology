/-
Zeros of families of equations over the space of smooth functions.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.SmoothSpace
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.ThinZeroSet

/-!
# Equations with more conditions than unknowns

Let `Fam G` be equations in finitely many unknowns, more equations than unknowns, depending on a
smooth function `G`.  If at one zero the equations are regular in the unknowns and finitely many
directions for `G`, the nearby functions with nearby zeros lie in a closed set with empty
interior.

## Main results

* `GaugeAnalysis.ReebGeneric.exists_thin_piece`.
-/

open Set Filter Topology Function Module
open scoped ContDiff InnerProductSpace

noncomputable section

namespace GaugeAnalysis.ReebGeneric

section Surjective

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] in
/-- Maps close to a surjective linear map are surjective. -/
theorem eventually_surjective {L₀ : V →L[ℝ] W} (h : Surjective L₀) :
    ∀ᶠ L in 𝓝 L₀, Surjective (L : V →L[ℝ] W) := by
  obtain ⟨R, hR⟩ :=
    L₀.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h)
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  set R' := R.toContinuousLinearMap
  have h1 : L₀.comp R' = 1 := ContinuousLinearMap.ext fun w => LinearMap.congr_fun hR w
  have hc : Continuous fun L : V →L[ℝ] W => L.comp R' :=
    ((ContinuousLinearMap.compL ℝ W V W).flip R').continuous
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (Units.isOpen.mem_nhds (h1 ▸ isUnit_one : IsUnit (L₀.comp R')))] with L hL
  obtain ⟨u, hu⟩ : IsUnit (L.comp R') := hL
  intro w
  refine ⟨R' ((u⁻¹ : (W →L[ℝ] W)ˣ).val w), ?_⟩
  show L.comp R' ((u⁻¹ : (W →L[ℝ] W)ˣ).val w) = w
  rw [← hu, ← mul_apply_eq_comp, Units.mul_inv]
  rfl

end Surjective

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A J : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J] {m : ℕ}

/-- Near a regular zero, the functions with a zero lie in a closed set with empty interior. -/
theorem exists_thin_piece (hdim : finrank ℝ A < finrank ℝ J) (Fam : SmoothFun E → A → J)
    (H : Fin m → SmoothFun E) {U : Set A} {G₀ : SmoothFun E} {a₀ : A} (hU : U ∈ 𝓝 a₀)
    (hcont : ∀ a ∈ U, ∀ G, ContinuousAt (uncurry Fam) (G, a))
    (hsm : ∀ G : SmoothFun E, ∀ q : A × (Fin m → ℝ), q.1 ∈ U →
      ContDiffAt ℝ ∞ (fun q => Fam (G.slice H q.2) q.1) q)
    (hjet : ContinuousAt (fun p : SmoothFun E × (A × (Fin m → ℝ)) =>
      fderiv ℝ (fun q => Fam (p.1.slice H q.2) q.1) p.2) (G₀, a₀, 0))
    (hsurj : Surjective
      (fderiv ℝ (fun q : A × (Fin m → ℝ) => Fam (G₀.slice H q.2) q.1) (a₀, 0))) :
    ∃ N : Set (SmoothFun E), IsClosed N ∧ interior N = ∅ ∧
      ∀ᶠ p in 𝓝 (G₀, a₀), Fam p.1 p.2 = 0 → p.1 ∈ N := by
  have := FiniteDimensional.proper ℝ A
  have hev := hjet.eventually (eventually_surjective hsurj)
  obtain ⟨V, hV, Q, hQ, hVQ⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨W, hW, D, hD, hWD⟩ := mem_nhds_prod_iff.1 hQ
  obtain ⟨K, hK, hKsub, hKc⟩ := local_compact_nhds (Filter.inter_mem hW hU)
  obtain ⟨V', hV', hV'c, hV'sub⟩ := exists_mem_nhds_isClosed_subset hV
  refine ⟨V' ∩ {G | ∃ a ∈ K, Fam G a = 0}, ?_, ?_, ?_⟩
  · refine hV'c.inter ?_
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have hc : Continuous fun p : SmoothFun E × K => Fam p.1 p.2 :=
      continuous_iff_continuousAt.2 fun p => ContinuousAt.comp
        (g := uncurry Fam) (f := fun x : SmoothFun E × K => (x.1, (x.2 : A)))
        (hcont p.2 (hKsub p.2.2).2 p.1)
        (continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp continuousAt_snd))
    have e : {G | ∃ a ∈ K, Fam G a = 0} =
        Prod.fst '' {p : SmoothFun E × K | Fam p.1 p.2 = 0} := by
      ext G
      exact ⟨fun ⟨a, ha, h⟩ => ⟨(G, ⟨a, ha⟩), h, rfl⟩, fun ⟨p, hp, hpG⟩ =>
        ⟨p.2, p.2.2, hpG ▸ hp⟩⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hc continuous_const)
  · refine eq_empty_of_forall_notMem fun G hG => ?_
    obtain ⟨hGV', -⟩ := interior_subset hG
    have hc : Continuous fun c : Fin m → ℝ => G.slice H c :=
      (SmoothFun.continuous_add_sum_smul H).comp (continuous_const.prodMk continuous_id)
    have hO : {c : Fin m → ℝ | G.slice H c ∈ interior (V' ∩ {G | ∃ a ∈ K, Fam G a = 0}) ∧
        c ∈ D} ∈ 𝓝 0 :=
      inter_mem (hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds
        (by rwa [SmoothFun.slice_zero]))) hD
    let Z : Set (A × (Fin m → ℝ)) := {q | q.1 ∈ K ∧ q.2 ∈ D ∧ Fam (G.slice H q.2) q.1 = 0}
    have hd : Dense (Prod.snd '' Z)ᶜ :=
      dense_compl_image_snd_zeros hdim (fun q hq => hsm G q (hKsub hq.1).2)
        (fun q hq => hVQ (mk_mem_prod (hV'sub hGV') (hWD (mk_mem_prod (hKsub hq.1).1 hq.2.1))))
        fun q hq => hq.2.2
    obtain ⟨c, hc1, hc2⟩ := hd.inter_nhds_nonempty hO
    obtain ⟨hcI, hcD⟩ := hc2
    obtain ⟨-, a, ha, h0⟩ := interior_subset hcI
    exact hc1 ⟨(a, c), ⟨ha, hcD, h0⟩, rfl⟩
  · rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hV' hK] with p ⟨hp1, hp2⟩ hp
    exact ⟨hp1, p.2, hp2, hp⟩

omit [FiniteDimensional ℝ J] in
/-- A function composed with a family with continuous jets has a continuous derivative. -/
theorem continuousAt_fderiv_comp_family {P X Q : Type} [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → X → F} (hf : HasJets 1 f)
    {j : Q → X} {g : Q × F → J} {p₀ : P} {q₀ : Q} (hj : ContDiffAt ℝ ∞ j q₀)
    (hg : ∀ w, ContDiffAt ℝ ∞ g (q₀, w)) :
    ContinuousAt (fun p : P × Q => fderiv ℝ (fun q => g (q, f p.1 (j q))) p.2) (p₀, q₀) := by
  set mid : P × Q → Q × F := fun p => (p.2, f p.1 (j p.2))
  have hjc : ContinuousAt (fun p : P × Q => (p.1, j p.2)) (p₀, q₀) :=
    continuousAt_fst.prodMk (hj.continuousAt.comp_of_eq continuousAt_snd rfl)
  have hm : ContinuousAt mid (p₀, q₀) :=
    continuousAt_snd.prodMk (hf.continuous.continuousAt.comp hjc)
  have hj1 : ∀ᶠ p in 𝓝 (p₀, q₀), DifferentiableAt ℝ j p.2 := by
    have h := (hj.of_le (m := 1) (by simp)).eventually (by simp)
    exact continuousAt_snd.eventually (h.mono fun q hq => hq.differentiableAt one_ne_zero)
  have hg1 : ∀ᶠ p in 𝓝 (p₀, q₀), DifferentiableAt ℝ g (mid p) := by
    have h := ((hg (f p₀ (j q₀))).of_le (m := 1) (by simp)).eventually (by simp)
    exact hm.eventually (h.mono fun q hq => hq.differentiableAt one_ne_zero)
  have heq : (fun p : P × Q => fderiv ℝ (fun q => g (q, f p.1 (j q))) p.2) =ᶠ[𝓝 (p₀, q₀)]
      fun p => (fderiv ℝ g (mid p)).comp ((ContinuousLinearMap.id ℝ Q).prod
        ((fderiv ℝ (f p.1) (j p.2)).comp (fderiv ℝ j p.2))) := by
    filter_upwards [hj1, hg1] with p h1 h2
    exact (h2.hasFDerivAt.comp p.2 ((hasFDerivAt_id p.2).prodMk
      ((hf.differentiable p.1 _).hasFDerivAt.comp p.2 h1.hasFDerivAt))).fderiv
  refine ContinuousAt.congr ?_ heq.symm
  have hdg : ContinuousAt (fun p => fderiv ℝ g (mid p)) (p₀, q₀) :=
    ((hg _).fderiv_right (m := 0) (by simp)).continuousAt.comp_of_eq hm rfl
  have hdj : ContinuousAt (fun p : P × Q => fderiv ℝ j p.2) (p₀, q₀) :=
    (hj.fderiv_right (m := 0) (by simp)).continuousAt.comp_of_eq continuousAt_snd rfl
  have hdf : ContinuousAt (fun p : P × Q => fderiv ℝ (f p.1) (j p.2)) (p₀, q₀) :=
    hf.fderiv.continuous.continuousAt.comp hjc
  have hprod : Continuous fun L : Q →L[ℝ] F =>
      (ContinuousLinearMap.id ℝ Q).prod L := by
    have e : (fun L : Q →L[ℝ] F => (ContinuousLinearMap.id ℝ Q).prod L) =
        fun L => ContinuousLinearMap.inl ℝ Q F + (ContinuousLinearMap.inr ℝ Q F).comp L :=
      funext fun L => by ext v <;> simp
    rw [e]
    exact continuous_const.add (continuous_const.clm_comp continuous_id)
  exact hdg.clm_comp (hprod.continuousAt.comp (hdf.clm_comp hdj))

end GaugeAnalysis.ReebGeneric

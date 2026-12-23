/-
Framings of operators whose late end has a kernel.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LateKernel
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.PathSpace

/-!
# Late ends with a kernel

## Main results

* `FurtherProofs.Orbifold.IsPathSpace.exists_isFraming_of_late`: framings.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (HasSmoothCore IsBoundedTerm IsOrderZero IsPathOperator)

open FurtherProofs.InstantonKnot (SolvesPath coe_mem_weightedBounded)

open FurtherProofs.InstantonKnot (exists_decay_of_eventually_constant)

open FurtherProofs.InstantonKnot (exists_decaying_primitive exists_finite_complement)

open FurtherProofs.InstantonKnot (exists_isEndGap_of_injective exists_isOrderZero_sum)

open FurtherProofs.InstantonKnot (finiteDimensional_ker isBoundedTerm_of_finiteDimensional)

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

namespace IsPathSpace

open FurtherProofs.InstantonKnot.IsPathSpace (projection_eq_zero)

open FurtherProofs.InstantonKnot (HasSmoothCore IsBoundedTerm IsOrderZero IsPathOperator)

open FurtherProofs.InstantonKnot (SolvesPath coe_mem_weightedBounded)

open FurtherProofs.InstantonKnot (exists_decay_of_eventually_constant)

open FurtherProofs.InstantonKnot (exists_decaying_primitive exists_finite_complement)

open FurtherProofs.InstantonKnot (exists_isEndGap_of_injective exists_isOrderZero_sum)

open FurtherProofs.InstantonKnot (finiteDimensional_ker isBoundedTerm_of_finiteDimensional)

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X} {ι κ : Type*}
  {Φ : U₀ →ₗ[ℝ] ℝ → S} {lo hi : ι → κ → ℝ} {K : ℝ → End ℝ S}
  {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}

/-- Each equation is that of an operator. -/
theorem exists_isPathOperator [Nonempty κ] (h : IsPathSpace hT Φ lo hi) (hc : HasSmoothCore hT)
    (hK : IsOrderZero hT K B) : ∃ D : X → X, IsPathOperator T K Φ D := by
  classical
  choose w hw using h.exists_solvesPath hc hK
  refine ⟨fun x => if hx : x ∈ U₀ then w ⟨x, hx⟩ else 0, fun u v hv => ?_⟩
  exact (dif_pos u.2).trans (congrArg Subtype.val (h.injective ((hw u).unique hv)))

variable {D : X → X} {Bm : Completion S →L[ℝ] Completion S} {γ : ℝ}
  (h : IsPathSpace hT Φ (fun _ j : Ioi (0 : ℝ) => (j : ℝ)) fun i _ => (i : Ioi (0 : ℝ)).1)
  (hm : IsEndGap toCompletion (-(toCompletion ∘ₗ T)) (Bm - γ • ContinuousLinearMap.id ℝ (Completion
      S)) γ)

include h hm

/-- **A late end with a gap around zero** gives kernel and cokernel of finite dimension on the paths
which decay late and grow less than every exponential early. -/
theorem exists_finite_kernel_cokernel_of_isEndGap (hc : HasSmoothCore hT)
    (hK : IsOrderZero hT K B) (hD : IsPathOperator T K Φ D)
    {Bp : Completion S →L[ℝ] Completion S} {μ τ : ℝ}
    (hp : IsEndGap toCompletion (-(toCompletion ∘ₗ T)) Bp μ) (hBp : ∀ t, τ ≤ t → B t = Bp)
    (hBm : ∀ t, t ≤ -τ → B t = Bm) :
    (∀ u ∈ U₀, D u ∈ U₀) ∧
      (∃ N : Submodule ℝ X, FiniteDimensional ℝ N ∧ ∀ u ∈ U₀, D u = 0 → u ∈ N) ∧
      ∃ V : Submodule ℝ X, FiniteDimensional ℝ V ∧ V ≤ U₀ ∧ ∀ f ∈ U₀, ∃ u ∈ U₀, f - D u ∈ V := by
  have hBtp : Tendsto B atTop (𝓝 Bp) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop τ).mono fun t ht => (hBp t ht).symm)
  have hBtm : Tendsto B atBot (𝓝 Bm) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot (-τ)).mono fun t ht => (hBm t ht).symm)
  have hw := contDiff_weightExponent γ 0
  have hφ := fun t => (hw.differentiable (by simp) t).hasDerivAt
  have hφ' := hw.continuous_deriv (by simp)
  have hφp := tendsto_deriv_weightExponent_atTop γ 0
  have hφm := tendsto_deriv_weightExponent_atBot γ 0
  obtain ⟨Gp, hGp⟩ := hp.exists_end 0 (by simpa using hp.pos)
  obtain ⟨Gm, hGm⟩ := hm.exists_end 0 (by simpa using hm.pos)
  rw [zero_smul, add_zero] at hGp hGm
  rw [← sub_zero Bp, ← zero_smul ℝ (ContinuousLinearMap.id ℝ (Completion S))] at hGp
  have hker := finiteDimensional_weightedKernel hφ hφ' hφp hφm B.continuous hBtp hBtm hGp hGm
  have hcok := fun T₀ hT₀ => exists_weightedComplement (T₀ := T₀) hφ hφ' hφp hφm B.continuous hBtp
    hBtm hGp hGm hT₀
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  refine h.exists_finite_kernel_cokernel hc hK hD (P := weightedBounded (weightExponent γ 0))
    (fun i x hx => weightedBounded_weightExponent_mono le_rfl i.2.le (hx ⟨γ, hm.pos⟩))
    ⟨weightedKernel toCompletion (-(toCompletion ∘ₗ T)) B (weightExponent γ 0), hker,
      fun x hx e => ⟨hx, e⟩⟩
    (fun T₀ hT₀ => exists_complement_solutions (hcok T₀ hT₀)) fun i f x hf hx hw => ?_
  obtain ⟨r, hr, hxr⟩ :=
    exists_decay_of_eventually_constant hp hm B hBp hBm hw hx i.2 fun η hη => hf ⟨η, hη⟩
  exact ⟨⟨min r i.1, lt_min hr i.2⟩, fun j => ⟨weightedBounded_weightExponent_mono le_rfl
    (min_le_left r i.1) (hxr _ j.2), j, le_rfl, min_le_right r i.1⟩⟩

/-- **Framings of an operator whose late end may have a kernel**, on the paths which decay late and
grow less than every exponential early. -/
theorem exists_isFraming_of_late
    (hc : HasSmoothCore hT) (hK : IsOrderZero hT K B) (hD : IsPathOperator T K Φ D) {Q : End ℝ S}
    (hQ : IsBoundedTerm hT Q) (hQs : Q.IsSymmetric) (hKQ : ∀ t, 0 ≤ t → K t = Q)
    (hBm : ∀ t, t ≤ -1 → B t = Bm) {Q₀ : Set (X → ℝ)}
    (hQ₀ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U₀ => q u)
    (hsep : ∀ u ∈ U₀, (∀ q ∈ Q₀, q u = 0) → u = 0) :
    ∃ β : Border X X, β.IsFraming D U₀ U₀ Q₀ := by
  -- the projection to the kernel of the late operator
  have hreg := hQ.solvableOperator_sub hc hQs
  have hfin := finiteDimensional_ker hreg
  set N := LinearMap.ker (T - Q) with hN
  set P : End ℝ S := (N.starProjection : S →ₗ[ℝ] S) with hPdef
  have hPN : ∀ u, P u ∈ N := fun u => N.starProjection_apply_mem u
  have hPid : ∀ u ∈ N, P u = u := fun u hu => Submodule.starProjection_eq_self_iff.2 hu
  have hP : IsBoundedTerm hT P := isBoundedTerm_of_finiteDimensional hPN
  have hPs : P.IsSymmetric := N.starProjection_isSymmetric
  have hAP : ∀ u, T (P u) - Q (P u) = 0 := fun u => hPN u
  have hPA : ∀ u, P (T u - Q u) = 0 := fun u => by
    rw [← inner_self_eq_zero (𝕜 := ℝ), hPs, ← LinearMap.sub_apply, hreg.isSymmetric,
      LinearMap.sub_apply, hAP, inner_zero_right]
  have hinj : Function.Injective (T - (Q - P)) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 : T u - Q u + P u = 0 := by
      rw [← hu]
      simp only [LinearMap.sub_apply]
      abel
    have h2 : P u = 0 := by
      have := congrArg P h1
      rwa [map_add, hPA, zero_add, map_zero, hPid _ (hPN u)] at this
    rw [h2, add_zero] at h1
    rw [← hPid u h1, h2]
  obtain ⟨μ, hμ, hp⟩ := exists_isEndGap_of_injective hc (hQ.sub hP) (hQs.sub hPs) hinj
  -- the operator repelled from the kernel
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  have hχ : ∀ j, IsBddSmooth j χ := fun j => (isBddSmooth_of_eventually_const (p := 0) (q := 1)
    Real.smoothTransition.contDiff (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun t ht => Real.smoothTransition.one_of_one_le ht.le) j).comp_sub_const 1
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => Real.smoothTransition.nonneg _
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, IsOrderZero hT (fun t => K t - χ t • P) B₁ := by
    obtain ⟨C, hC⟩ := exists_isOrderZero_sum (κ := Unit) (K := fun _ => -P) (fun _ => hP.neg)
      (c := fun _ => χ) fun _ => hχ
    refine ⟨B + C, ?_⟩
    have := hK.add hC
    simpa [sub_eq_add_neg] using this
  obtain ⟨D', hD'⟩ := h.exists_isPathOperator hc hB₁
  have hB₁p : ∀ t, 2 ≤ t → B₁ t = (hQ.sub hP).extension := fun t ht =>
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      simp [hB₁.apply_coe, IsBoundedTerm.extension_coe, hKQ t (by linarith), χ,
        Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith)])
  have hB₁m : ∀ t, t ≤ -1 → B₁ t = Bm := fun t ht => by
    refine .trans (ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop)
      (by fun_prop) fun u => ?_)) (hBm t ht)
    simp [hB₁.apply_coe, hK.apply_coe, χ,
      Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]
  obtain ⟨hDU', ⟨W, hW, hW'⟩, V, hV, hVU, hV'⟩ := h.exists_finite_kernel_cokernel_of_isEndGap hm hc
    hB₁ hD' hp hB₁p fun t ht => hB₁m t (by linarith)
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  -- the value of the operator
  have hDU : ∀ u ∈ U₀, D u ∈ U₀ := fun u hu => by
    obtain ⟨w, hw⟩ := h.exists_solvesPath hc hK ⟨u, hu⟩
    exact hD ⟨u, hu⟩ w hw ▸ w.2
  have hdec : ∀ u : U₀, Tendsto (fun t => ‖P (Φ u t)‖) atTop (𝓝 0) := fun u => by
    obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
    obtain ⟨-, -, C, hC⟩ :=
      mem_weightedBounded_weightExponent_iff.1 (coe_mem_weightedBounded (hi ⟨1, mem_Ioi.2 one_pos⟩))
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht => (N.norm_starProjection_apply_le _).trans
        ((Completion.norm_coe _).ge.trans (hC t ht))) ?_
    have : Tendsto (fun t : ℝ => Real.exp (-i.1 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 i.2))
    simpa using this.const_mul C
  have hswitch : ∀ (f : ℝ → S) (u : U₀), (∀ t, 1 ≤ t → P (Φ u t) = 0) →
      (SolvesPath T K f (Φ u) ↔ SolvesPath T (fun t => K t - χ t • P) f (Φ u)) := fun f u hu => by
    have e (t : ℝ) : (K t - χ t • P) (Φ u t) = K t (Φ u t) := by
      rcases le_total 1 t with ht | ht
      · simp [hu t ht]
      · simp [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)]
    simp only [SolvesPath, e]
  set L : U₀ →ₗ[ℝ] U₀ :=
    (IsLinearMap.mk' _ (h.isLinearMap hc hK hD)).codRestrict U₀ fun u => hDU u u.2
  set L' : U₀ →ₗ[ℝ] U₀ :=
    (IsLinearMap.mk' _ (h.isLinearMap hc hB₁ hD')).codRestrict U₀ fun u => hDU' u u.2
  have hL : ∀ u w, SolvesPath T K (Φ w) (Φ u) ↔ L u = w := fun u w =>
    (h.solvesPath_iff hc hK hD).trans ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩
  have hL' : ∀ u w, SolvesPath T (fun t => K t - χ t • P) (Φ w) (Φ u) ↔ L' u = w := fun u w =>
    (h.solvesPath_iff hc hB₁ hD').trans ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩
  -- the right hand sides without a part in the kernel at late times
  set U : Submodule ℝ U₀ :=
    { carrier := {f | ∀ t, 1 ≤ t → P (Φ f t) = 0}
      add_mem' := fun hf hg t ht => by simp [hf t ht, hg t ht]
      zero_mem' := fun t _ => by simp
      smul_mem' := fun c f hf t ht => by simp [hf t ht] }
  have hcomp : ∃ V : Submodule ℝ U₀, FiniteDimensional ℝ V ∧ LinearMap.range L ⊔ V = ⊤ := by
    refine exists_finite_complement (R' := LinearMap.range L') (U := U) ?_ ?_ ?_
    · refine ⟨V.comap U₀.subtype, Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hVU).symm,
        eq_top_iff.2 fun f _ => ?_⟩
      obtain ⟨u, hu, hf⟩ := hV' f f.2
      exact Submodule.mem_sup.2 ⟨L' ⟨u, hu⟩, LinearMap.mem_range_self _ _, f - L' ⟨u, hu⟩, hf,
        add_sub_cancel _ _⟩
    · rintro f ⟨hf, u, hu⟩
      have h1 := (hL' u f).2 hu
      exact ⟨u, (hL u f).1 ((hswitch _ _ fun t ht => projection_eq_zero hP (fun u => hPid _ (hPN u))
        hPA hχ0 (fun t ht => hKQ t (by linarith)) h1 hf (hdec u) ht).2 h1)⟩
    · refine eq_top_iff.2 fun f _ => ?_
      obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨f, rfl⟩
      set ι : N →L[ℝ] Completion S := (Completion.toComplL : S →L[ℝ] Completion S) ∘L N.subtypeL
      have hι (u : S) : ι.adjoint u = N.orthogonalProjectionOnto u := ext_inner_right ℝ fun v => by
        rw [ContinuousLinearMap.adjoint_inner_left]
        exact (Completion.inner_coe u v).trans
          (N.inner_orthogonalProjectionOnto_eq_of_mem_right v u).symm
      obtain ⟨q, q', hq0, hq, hq1, hqw⟩ := exists_decaying_primitive (N := N) (a := 1) (b := i) i.2
        (c := fun t => N.orthogonalProjectionOnto (Φ f t)) fun j => by
          simpa [hι, SolvableOperator.embed_zero, Completion.coe_smul] using
            (hi ⟨1, mem_Ioi.2 one_pos⟩ 0 j).map ι.adjoint
      obtain ⟨k, hk⟩ := (h.mem_range_iff fun t => (q t : S)).2 ⟨i, fun j n m => by
        simpa using (hqw j m).map
          (LinearMap.toContinuousLinearMap (hT.embed n ∘ₗ N.subtype))⟩
      have hk' : SolvesPath T K (fun t => (q' t : S)) (Φ k) := fun t => by
        have e : T (q t : S) - K t (q t : S) = 0 := by
          rcases le_total 0 t with ht | ht
          · rw [hKQ t ht]
            exact (q t).2
          · simp [(hq0 t ht).1]
        rw [hk, add_sub_assoc, e, add_zero]
        exact ι.hasFDerivAt.comp_hasDerivAt t (hq t)
      have e := ((hL k (L k)).2 rfl).unique hk'
      refine Submodule.mem_sup.2 ⟨f - L k, fun t ht => ?_, L k, LinearMap.mem_range_self _ _,
        sub_add_cancel _ _⟩
      rw [map_sub, e, Pi.sub_apply, map_sub, hPid _ (q' t).2, hq1 t ht]
      exact sub_self _
  refine FarTopology.InstantonClosed.Cylinder.exists_isFraming (h.isLinearMap hc hK hD) hDU
    ⟨W, hW, fun u hu h0 => ?_⟩ ?_ hQ₀ hsep
  · have h1 := (h.solvesPath_iff hc hK hD (u := ⟨u, hu⟩) (w := 0)).2 h0
    have h2 : ∀ t, 1 ≤ t → P (Φ ⟨u, hu⟩ t) = 0 := fun t ht =>
      projection_eq_zero (a := 0) hP (fun u => hPid _ (hPN u)) hPA (fun _ => le_rfl)
        (fun t ht => hKQ t (by linarith)) (by simpa using h1) (by simp) (hdec _) ht
    exact hW' u hu (hD' ⟨u, hu⟩ 0 ((hswitch _ _ h2).1 h1))
  · obtain ⟨V', hV₁, hV₂⟩ := hcomp
    refine ⟨V'.map U₀.subtype, inferInstance, Submodule.map_subtype_le _ _, fun f hf => ?_⟩
    obtain ⟨-, ⟨u, rfl⟩, v, hv, e⟩ := Submodule.mem_sup.1 (hV₂.ge (mem_univ (⟨f, hf⟩ : U₀)))
    exact ⟨u, u.2, v, hv, eq_sub_of_add_eq' (congrArg Subtype.val e)⟩

end IsPathSpace

end FurtherProofs.Orbifold

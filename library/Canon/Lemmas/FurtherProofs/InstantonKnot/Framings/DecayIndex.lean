/-
The index of operators on decaying paths and spectral flows.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndIndex

/-!
# The index on decaying paths

An operator on the paths which decay at both ends, constant early and late and without kernel at the
ends, has as index the spectral flow between the operators at the ends.

## Main result

* `FurtherProofs.InstantonKnot.IsPathSpace.index_eq_flow`: the theorem.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (CompactResolvent SolvableOperator)
open FarTopology.InstantonClosed (boundedFlow perturbed symmOps)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T P Q : End ℝ S}
  {hT : SolvableOperator T} {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {Φ : U₀ →ₗ[ℝ] ℝ → S} {K : ℝ → End ℝ S} {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {D : X → X}

/-- The index from a basis of the kernel and a basis of a complement of the range. -/
theorem index_restrictMap_eq (hlin : IsLinearMap ℝ fun u : U₀ => D u) (hmaps : ∀ u ∈ U₀, D u ∈ U₀)
    {k m : ℕ} {v : Fin k → X} {z : Fin m → X} (hv : LinearIndependent ℝ v)
    (hk : ∀ j, v j ∈ U₀ ∧ D (v j) = 0) (hs : ∀ u ∈ U₀, D u = 0 → u ∈ Submodule.span ℝ (range v))
    (hz : ∀ j, z j ∈ U₀)
    (hc : ∀ y ∈ U₀, ∃! c : Fin m → ℝ, ∃ u ∈ U₀, D u + ∑ j, c j • z j = y) :
    (restrictMap hlin hmaps).index = (k : ℤ) - m := by
  set f := restrictMap hlin hmaps
  let v' (j : Fin k) : U₀ := ⟨v j, (hk j).1⟩
  have hv' : LinearIndependent ℝ v' := .of_comp U₀.subtype hv
  have h1 : LinearMap.ker f = Submodule.span ℝ (range v') := by
    refine le_antisymm (fun u hu => ?_) (Submodule.span_le.2 (range_subset_iff.2 fun j =>
      Subtype.ext (hk j).2))
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hs u u.2 (congrArg Subtype.val hu))
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, Subtype.ext (by simpa [v'] using hc)⟩
  let q : (Fin m → ℝ) →ₗ[ℝ] U₀ ⧸ LinearMap.range f :=
    (LinearMap.range f).mkQ ∘ₗ Fintype.linearCombination ℝ fun j => (⟨z j, hz j⟩ : U₀)
  have hq (c) (y : U₀) : q c = (LinearMap.range f).mkQ y ↔
      ∃ u ∈ U₀, D u + ∑ j, c j • z j = y := by
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply, eq_comm, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨fun ⟨u, hu⟩ => ⟨u, u.2, ?_⟩, fun ⟨u, hu, h⟩ => ⟨⟨u, hu⟩, Subtype.ext ?_⟩⟩
    · have h2 := congrArg Subtype.val (eq_sub_iff_add_eq.1 hu)
      exact Eq.trans (b := (f u : X) + ∑ j, c j • z j) rfl (by simpa using h2)
    · exact (eq_sub_of_add_eq h).trans (by simp)
  have hb : Function.Bijective q := by
    refine ⟨fun c c' h => ?_, fun y => ?_⟩
    · obtain ⟨y, hy⟩ := (LinearMap.range f).mkQ_surjective (q c)
      exact (hc y y.2).unique ((hq c y).1 hy.symm) ((hq c' y).1 (h.symm.trans hy.symm))
    · obtain ⟨y, rfl⟩ := (LinearMap.range f).mkQ_surjective y
      exact (hc y y.2).exists.imp fun c hc => (hq c y).2 hc
  rw [LinearMap.index_eq_finrank_sub, h1, finrank_span_eq_card hv',
    ← (LinearEquiv.ofBijective q hb).finrank_eq]
  simp

/-- **The index on decaying paths** of an operator which is `d/dt - P` early and `d/dt - Q` late is
the spectral flow from `-P` to `-Q`. -/
theorem IsPathSpace.index_eq_flow
    (h : IsPathSpace hT Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    (hc : HasSmoothCore hT) (hK : IsOrderZero hT K B) (hD : IsPathOperator T K Φ D)
    (hmaps : ∀ u ∈ U₀, D u ∈ U₀) (hP : SolvableOperator P) (hP0 : Function.Injective P)
    (hQ : SolvableOperator Q) (hQ0 : Function.Injective Q) {τ : ℝ} (hm : ∀ t, t ≤ -τ → K t = T - P)
    (hp : ∀ t, τ ≤ t → K t = T - Q) {Y 𝓗 : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j A : Y →L[ℝ] 𝓗} (hA : CompactResolvent j A) {ι : S →ₗᵢ[ℝ] 𝓗} (hι : DenseRange ι) {c : S → Y}
    (hj : ∀ u, j (c u) = ι u) {L L' : 𝓗 →L[ℝ] 𝓗} (hL : L ∈ symmOps 𝓗) (hL' : L' ∈ symmOps 𝓗)
    (hLP : ∀ u, perturbed j A L (c u) = ι (-(P u)))
    (hLQ : ∀ u, perturbed j A L' (c u) = ι (-(Q u))) :
    (restrictMap (h.isLinearMap hc hK hD) hmaps).index = boundedFlow j A L L' := by
  have hB {t : ℝ} {R : End ℝ S} (hR : K t = T - R) (u : S) :
      B t u = ((T u - R u : S) : Completion S) := by
    rw [hK.apply_coe, hR, LinearMap.sub_apply]
  have hconst {t s : ℝ} {R : End ℝ S} (ht : K t = T - R) (hs : K s = T - R) : B t = B s :=
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hB ht, hB hs])
  have hBp (t : ℝ) (ht : τ ≤ t) : B t = B τ := hconst (hp t ht) (hp τ le_rfl)
  have hBm (t : ℝ) (ht : t ≤ -τ) : B t = B (-τ) := hconst (hm t ht) (hm _ le_rfl)
  obtain ⟨μ, hμ, hgp⟩ :=
    exists_isEndGap_of_regular hQ.toRegularOperator hQ0 hT.isSymmetric (hB (hp τ le_rfl))
  obtain ⟨μ', hμ', hgm⟩ :=
    exists_isEndGap_of_regular hP.toRegularOperator hP0 hT.isSymmetric (hB (hm _ le_rfl))
  obtain ⟨Gp, hGp⟩ := hgp.exists_end 0 (by simpa using hμ)
  obtain ⟨Gm, hGm⟩ := hgm.exists_end 0 (by simpa using hμ')
  rw [zero_smul, add_zero] at hGp hGm
  have hlp : Tendsto B atTop (𝓝 (B τ)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop τ).mono fun t ht => (hBp t ht).symm)
  have hlm : Tendsto B atBot (𝓝 (B (-τ))) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot (-τ)).mono fun t ht => (hBm t ht).symm)
  obtain ⟨Cp, hCp⟩ := exists_norm_sub_le_exp B hBp
  obtain ⟨Cm, hCm⟩ := exists_norm_sub_le_exp
    (B.compContinuous ⟨fun t : ℝ => -t, continuous_neg⟩) (C := B (-τ)) (τ := τ)
    fun t ht => hBm (-t) (neg_le_neg ht)
  have hbd (u : U₀) : (fun t => (Φ u t : Completion S)) ∈ weightedBounded (weightExponent 0 0) := by
    obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
    exact weightedBounded_weightExponent_mono (neg_nonpos.2 i.2.le) i.2.le
      (coe_mem_weightedBounded (hi ()))
  let Ψ : U₀ →ₗ[ℝ] ℝ →ᵇ Completion S :=
    { toFun := fun u => .ofNormedAddCommGroup (fun t => (Φ u t : Completion S)) (hbd u).1
        (hbd u).2.choose fun t => by simpa [weightExponent] using (hbd u).2.choose_spec t
      map_add' := fun u v => BoundedContinuousFunction.ext fun t => by simp [Completion.coe_add]
      map_smul' := fun c u => BoundedContinuousFunction.ext fun t => by simp [Completion.coe_smul] }
  rw [← index_eq_boundedFlow hT.isSymmetric hP hP0 hQ hQ0 (hB (hm _ le_rfl)) (hB (hp τ le_rfl)) hlm
    hlp hA hι hj hL hL' hLP hLQ]
  refine (index_eq_index hGp hGm hlp hlm _ (Ψ := Ψ) (fun u v huv => h.injective (funext fun t =>
    Completion.coe_injective S (DFunLike.congr_fun huv t)))
    (fun u => hK.isWeak ((h.solvesPath_iff hc hK hD).2 rfl)) (fun g x hx => ?_)
    (D := range ((↑) : S → Completion S)) Completion.denseRange_coe ?_).2.2
  · obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨g, rfl⟩
    obtain ⟨r, hr, hri, hxr⟩ := exists_decay_of_bounded one_pos (C := max Cp Cm)
      (fun t _ => (hCp t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      (fun t _ => by
        have h1 := hCm (-t)
        simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, neg_neg,
          neg_mul, one_mul] at h1
        rw [one_mul]
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
      hgp hgm hx i.2 (coe_mem_weightedBounded (hi ()))
    obtain ⟨u, hu, hux⟩ := h.exists_apply_eq hc hK hD (i := i) (i' := ⟨r, hr⟩) hi
      (fun _ => ⟨hxr, (), neg_le_neg hri, hri⟩) hx
    exact ⟨u, BoundedContinuousFunction.ext hux, Subtype.ext hu⟩
  · rintro χ hχ hχc _ ⟨s, rfl⟩
    obtain ⟨u, hu⟩ := (h.mem_range_iff _).2 ⟨⟨1, mem_Ioi.2 one_pos⟩, fun _ =>
      smul_mem_weightedPaths (hT := hT) hχ hχc s _ _⟩
    exact ⟨u, fun t => (congrArg _ (congrFun hu t)).trans (Completion.coe_smul _ _)⟩

end FurtherProofs.InstantonKnot

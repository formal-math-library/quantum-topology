/-
The linear equation along a path which converges exponentially: which right hand sides have
solutions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.AdjointKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Rate

/-!
# The linear equation along a path

Let the path `p` converge exponentially to `x` and `y` and let the operators `T - K x` and `T - K y`
have no kernel.  Then `v' = f + T v - K(p t) v` has a decaying solution for each decaying `f` that
is orthogonal to the decaying solutions of the adjoint equation.

## Main results

* `FurtherProofs.MonopoleKnot.IsExponentialPath.exists_adjoint`: a functional which vanishes on
  the right hand sides of the solutions is a solution of the adjoint equation.
* `FurtherProofs.MonopoleKnot.IsExponentialPath.exists_solvesPath`: the solutions.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

universe v

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- **An eigenbasis** of the operator at an end, without kernel. -/
theorem exists_endBasis (hc : InstantonKnot.HasSmoothCore hT) {Q : End ℝ S}
    (hQ : InstantonKnot.IsBoundedTerm hT Q) (hs : Q.IsSymmetric)
    (hinj : Function.Injective (T - Q)) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion S)) (e : ι → S) (lam : ι → ℝ),
      (∀ k, toCompletion (e k) = b k) ∧
        (∀ k, (-(toCompletion ∘ₗ T)) (e k) + hQ.extension (b k) = lam k • b k) ∧
          (∀ k, lam k ≠ 0) ∧ ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k| := by
  have hreg : SolvableOperator (T - Q) := by
    rw [sub_eq_add_neg]
    exact hQ.neg.solvableOperator_add hc fun u v => by
      simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hs u v]
  obtain ⟨ι, b, ev, lam, hb, heig, hfin⟩ := exists_eigenBasis hreg.toRegularOperator
  refine ⟨ι, b, ev, fun k => -lam k, hb, fun k => ?_, fun k h0 => b.orthonormal.ne_zero k ?_,
    fun N => ?_⟩
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, ← hb,
      InstantonKnot.IsBoundedTerm.extension_coe]
    rw [neg_smul, ← Completion.coe_smul, ← heig, LinearMap.sub_apply, Completion.coe_sub]
    abel
  · rw [← hb, show ev k = 0 from hinj (by rw [heig, neg_eq_zero.1 h0, zero_smul, map_zero]),
      Completion.coe_zero]
  · obtain ⟨F, hF⟩ := hfin N
    exact ⟨F, fun k hk => by simpa using hF k hk⟩

/-- A term of order zero run backwards. -/
theorem isOrderZero_comp_neg {K : ℝ → End ℝ S} {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    (hB : InstantonKnot.IsOrderZero hT K B) :
    InstantonKnot.IsOrderZero hT (fun t => K (-t)) (B.compContinuous ⟨_, continuous_neg⟩) := by
  obtain ⟨k, L, hC, hL, hLB⟩ := hB.exists_lifts
  exact ⟨fun t => hB.apply_coe (-t), k, fun n t => L n (-t),
    fun n hn => (hC n hn).imp fun C h t => h (-t),
    fun n hn j => isBddSmooth_comp_neg (hL n hn j), fun n hn t => hLB n hn (-t)⟩

/-- The decaying paths, as bounded paths in the completion. -/
theorem exists_toBounded {δ : ℝ} (hδ : 0 < δ) :
    ∃ ι : InstantonKnot.weightedPaths hT (-δ) δ →ₗ[ℝ] (ℝ →ᵇ Completion S),
      ∀ f t, ι f t = (f.1 t : Completion S) := by
  have h (f : InstantonKnot.weightedPaths hT (-δ) δ) :
      ∃ C : ℝ, ∀ t, ‖(f.1 t : Completion S)‖ ≤ C := by
    obtain ⟨C, hC, h⟩ := exists_norm_embed_le_exp hδ f.2 0
    refine ⟨C, fun t => (h t).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_))⟩
    nlinarith [abs_nonneg t]
  choose C hC using h
  exact ⟨
    { toFun := fun f => .ofNormedAddCommGroup _ (InstantonKnot.coe_mem_weightedBounded f.2).1
        (C f) (hC f)
      map_add' := fun f g => BoundedContinuousFunction.ext fun t => Completion.coe_add _ _
      map_smul' := fun c f => BoundedContinuousFunction.ext fun t => Completion.coe_smul _ _ },
    fun f t => rfl⟩

namespace IsExponentialPath

variable {x y : S} {p : ℝ → S} (h : IsExponentialPath hT x y p) {K : S → End ℝ S}
  (hK : IsSmoothTerm hT K)

include h hK

/-- **A functional on the decaying paths which vanishes on the right hand sides** of the decaying
solutions is the product with a decaying solution of the adjoint equation. -/
theorem exists_adjoint (hc : InstantonKnot.HasSmoothCore hT)
    (hx : Function.Injective (T - K x)) (hy : Function.Injective (T - K y)) {δ : ℝ} (hδ : 0 < δ)
    (φ : InstantonKnot.weightedPaths hT (-δ) δ →ₗ[ℝ] ℝ)
    (h0 : ∀ r > 0, ∀ v ∈ InstantonKnot.weightedPaths hT (-r) r, ∀ f,
      InstantonKnot.SolvesPath T (fun t => K (p t)) f.1 v → φ f = 0) :
    ∃ r > 0, ∃ g ∈ InstantonKnot.weightedPaths hT (-r) r,
      InstantonKnot.SolvesPath T (fun t => K (p (-t))) 0 g ∧ ∀ f, φ f = ∫ t, ⟪f.1 t, g (-t)⟫ := by
  obtain ⟨B, hB, κ, hκ, C, hm, hp⟩ := h.exists_isOrderZero hK
  obtain ⟨ι, b, e, lam, hb, he, hne, hfin⟩ :=
    exists_endBasis hc (hK.isBoundedTerm y) (hK.isSymmetric y) hy
  obtain ⟨ι', b', e', lam', hb', he', hne', hfin'⟩ :=
    exists_endBasis hc (hK.isBoundedTerm x) (hK.isSymmetric x) hx
  have hBs : ∀ t u w, ⟪B t u, w⟫ = ⟪u, B t w⟫ := fun t u w => by
    induction u, w using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u w => rw [hB.apply_coe, hB.apply_coe, Completion.inner_coe, Completion.inner_coe,
        hK.isSymmetric (p t) u w]
  have hTs : ∀ u w : S, ⟪(-(toCompletion ∘ₗ T)) u, toCompletion w⟫ =
      ⟪toCompletion u, (-(toCompletion ∘ₗ T)) w⟫ := fun u w => by
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
      inner_neg_right, Completion.inner_coe, hT.isSymmetric u w]
  have hys := (hK.isBoundedTerm y).inner_extension (hK.isSymmetric y)
  have hxs := (hK.isBoundedTerm x).inner_extension (hK.isSymmetric x)
  obtain ⟨r, hr, key⟩ := exists_adjoint_of_annihilates hTs hBs hys hxs hb he hne hfin hb' he' hne'
    hfin' hκ hp hm
  obtain ⟨μ, hμ, hgap⟩ := exists_gap hne hfin
  obtain ⟨μ', hμ', hgap'⟩ := exists_gap hne' hfin'
  obtain ⟨j, hj⟩ := exists_toBounded (hT := hT) hδ
  -- the right hand sides of bounded solutions
  let R : Submodule ℝ (ℝ →ᵇ Completion S) :=
    { carrier := {f | ∃ v : ℝ →ᵇ Completion S, IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f v}
      zero_mem' := ⟨0, fun ξ t => by simpa using hasDerivAt_const t (0 : ℝ)⟩
      add_mem' := fun ⟨v, hv⟩ ⟨v', hv'⟩ => ⟨v + v', hv.add hv'⟩
      smul_mem' := fun c f ⟨v, hv⟩ => ⟨c • v, hv.smul c⟩ }
  have hφ : φ ∈ (R.mkQ ∘ₗ j).ker.dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator φ).2 fun f hf => ?_
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero R).1 hf
    rw [show (j f : ℝ → Completion S) = fun t => (f.1 t : Completion S) from funext (hj f)] at hv
    obtain ⟨s, hs, hsδ, hvs⟩ := exists_decay_of_bounded hκ
      (fun t ht => by simpa [abs_of_nonneg ht] using hp t ht)
      (fun t ht => by simpa [abs_of_nonpos ht] using hm t ht)
      (show IsEndGap _ _ _ μ by
        simpa using isEndGap_of_eigenbasis hb he hTs hys hfin hμ 0 fun k => by simpa using hgap k)
      (show IsEndGap _ _ _ μ' by
        simpa using isEndGap_of_eigenbasis hb' he' hTs hxs hfin' hμ' 0 fun k => by
          simpa using hgap' k) hv hδ (InstantonKnot.coe_mem_weightedBounded f.2)
    obtain ⟨q, hq, hqs, -⟩ := hB.exists_mem_weightedPaths hc
      (InstantonKnot.weightedPaths_mono (neg_le_neg hsδ) hsδ f.2) hvs hv
    exact h0 s hs q hq f hqs
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, rfl⟩ := hφ
  obtain ⟨g, ⟨Cg, hg⟩, hgw, hψ⟩ := key (ψ ∘ₗ R.mkQ) fun f v hv => by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).2 ⟨v, hv⟩,
      map_zero]
  obtain ⟨q, hq, hqs, hqg⟩ := (isOrderZero_comp_neg hB).exists_mem_weightedPaths hc
    (f := 0) (a := -r) (b := r) (zero_mem _) (x := reverseTime _ g)
    (mem_weightedBounded_weightExponent_iff.2 ⟨(reverseTime _ g).continuous,
      ⟨Cg, fun t ht => by simpa [abs_of_nonpos ht] using hg (-t)⟩,
      ⟨Cg, fun t ht => by simpa [abs_of_nonneg ht] using hg (-t)⟩⟩) (by
        rwa [show (fun t => ((0 : ℝ → S) t : Completion S)) = 0 from
          funext fun _ => Completion.coe_zero])
  refine ⟨r, hr, q, hq, hqs, fun f => (hψ (j f)).trans (integral_congr_ae (.of_forall fun t => ?_))⟩
  have e := hqg (-t)
  rw [reverseTime_apply, neg_neg] at e
  simp [← e, hj, Completion.inner_coe]

/-- **The right hand sides of the equation along the path** are the decaying paths which are
orthogonal to the decaying solutions of the adjoint equation. -/
theorem exists_solvesPath (hc : InstantonKnot.HasSmoothCore hT)
    (hx : Function.Injective (T - K x)) (hy : Function.Injective (T - K y)) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → S} (hf : f ∈ InstantonKnot.weightedPaths hT (-δ) δ)
    (h0 : ∀ r > 0, ∀ g ∈ InstantonKnot.weightedPaths hT (-r) r,
      InstantonKnot.SolvesPath T (fun t => K (p (-t))) 0 g → ∫ t, ⟪f t, g (-t)⟫ = 0) :
    ∃ r > 0, ∃ v ∈ InstantonKnot.weightedPaths hT (-r) r,
      InstantonKnot.SolvesPath T (fun t => K (p t)) f v := by
  have mono {r r' : ℝ} (h : r ≤ r') {v : ℝ → S} (hv : v ∈ InstantonKnot.weightedPaths hT (-r') r') :
      v ∈ InstantonKnot.weightedPaths hT (-r) r :=
    InstantonKnot.weightedPaths_mono (neg_le_neg h) h hv
  let R : Submodule ℝ (InstantonKnot.weightedPaths hT (-δ) δ) :=
    { carrier := {f | ∃ r > 0, ∃ v ∈ InstantonKnot.weightedPaths hT (-r) r,
        InstantonKnot.SolvesPath T (fun t => K (p t)) f.1 v}
      zero_mem' := ⟨1, one_pos, 0, zero_mem _, fun t => by
        simpa [Completion.coe_zero] using hasDerivAt_const t (0 : Completion S)⟩
      add_mem' := fun ⟨r, hr, v, hv, h⟩ ⟨r', hr', v', hv', h'⟩ => ⟨min r r', lt_min hr hr', v + v',
        add_mem (mono (min_le_left r r') hv) (mono (min_le_right r r') hv'), h.add h'⟩
      smul_mem' := fun c _ ⟨r, hr, v, hv, h⟩ =>
        ⟨r, hr, c • v, Submodule.smul_mem _ c hv, h.smul c⟩ }
  by_contra hn
  obtain ⟨φ, hφ, hR⟩ := Submodule.exists_le_ker_of_notMem (p := R) (v := ⟨f, hf⟩) hn
  obtain ⟨r, hr, g, hg, hgs, hφg⟩ := h.exists_adjoint hK hc hx hy hδ φ
    fun r hr v hv f hv' => hR ⟨r, hr, v, hv, hv'⟩
  exact hφ ((hφg _).trans (h0 r hr g hg hgs))

end IsExponentialPath

end FurtherProofs.MonopoleKnot

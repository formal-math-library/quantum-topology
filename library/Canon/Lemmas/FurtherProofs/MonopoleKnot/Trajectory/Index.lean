/-
The number of decaying solutions along a path without obstructions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCompletion
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LateKernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Onto
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Primitive

/-!
# The dimension of the space of solutions along a path

Let the path `p` converge exponentially to `x` and `y`, let the operators `T - K x` and `T - K y`
have no kernel, and let the adjoint equation along the path have no decaying solutions.  Then the
decaying solutions of `v' = T v - K(p t) v` have a finite basis, and their number is the spectral
flow from `T - K y` to `T - K x`.

## Main result

* `FurtherProofs.MonopoleKnot.IsExponentialPath.exists_basis`: the theorem.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

universe v

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

namespace IsExponentialPath

variable {x y : S} {p : ℝ → S} (h : IsExponentialPath hT x y p) {K : S → End ℝ S}
  (hK : IsSmoothTerm hT K)

include h hK

/-- **A basis of the decaying solutions** along a path without obstructions. -/
theorem exists_basis (hc : InstantonKnot.HasSmoothCore hT)
    (hx : Function.Injective (T - K x)) (hy : Function.Injective (T - K y))
    (h0 : ∀ r > 0, ∀ g ∈ InstantonKnot.weightedPaths hT (-r) r,
      InstantonKnot.SolvesPath T (fun t => K (p (-t))) 0 g → g = 0) :
    ∃ (n : ℕ) (b : Fin n → ℝ → S),
      (∃ r > 0, ∀ i, b i ∈ InstantonKnot.weightedPaths hT (-r) r ∧
        InstantonKnot.SolvesPath T (fun t => K (p t)) 0 (b i)) ∧
      (∀ r > 0, ∀ v ∈ InstantonKnot.weightedPaths hT (-r) r,
        InstantonKnot.SolvesPath T (fun t => K (p t)) 0 v →
          ∃! a : Fin n → ℝ, v = ∑ i, a i • b i) ∧
      ∃ D L : Completion S →L[ℝ] Completion S, IsCompactOperator D ∧
        (D : End ℝ (Completion S)).IsSymmetric ∧ Function.Injective D ∧
        (∀ u : S, D ((T - K x) u : Completion S) = (u : Completion S)) ∧
        (∀ u : S, L (u : Completion S) =
          ((T - K y) u : Completion S) - ((T - K x) u : Completion S)) ∧
        (n : ℤ) = -FarTopology.InstantonClosed.boundedFlow D (.id ℝ (Completion S)) 0 L := by
  obtain ⟨B, hB, κ, hκ, C, hm, hp⟩ := h.exists_isOrderZero hK
  have hyb := hK.isBoundedTerm y
  have hxb := hK.isBoundedTerm x
  obtain ⟨μ, hμ, hgp⟩ :=
    InstantonKnot.exists_isEndGap_of_injective hc hyb (hK.isSymmetric y) hy
  obtain ⟨μ', hμ', hgm⟩ :=
    InstantonKnot.exists_isEndGap_of_injective hc hxb (hK.isSymmetric x) hx
  obtain ⟨Gp, hGp⟩ := hgp.exists_end 0 (by simpa using hμ)
  obtain ⟨Gm, hGm⟩ := hgm.exists_end 0 (by simpa using hμ')
  rw [zero_smul, add_zero] at hGp hGm
  have hlim : ∀ {l : Filter ℝ} {Q : Completion S →L[ℝ] Completion S}, l ≤ cocompact ℝ →
      (∀ᶠ t in l, ‖B t - Q‖ ≤ C * Real.exp (-κ * |t|)) → Tendsto B l (𝓝 Q) := fun {l Q} hl hQ => by
    have h1 : Tendsto (fun t : ℝ => -κ * |t|) l atBot :=
      ((tendsto_norm_cocompact_atTop (E := ℝ)).mono_left hl).const_mul_atTop_of_neg
        (neg_lt_zero.2 hκ)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) hQ
      ?_)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  have hlp := hlim atTop_le_cocompact ((eventually_ge_atTop 0).mono hp)
  have hlm := hlim atBot_le_cocompact ((eventually_le_atBot 0).mono hm)
  obtain ⟨hfin, -, -⟩ := isClosed_rightHandSides hGp hGm hlp hlm
  -- every bounded path is a right hand side
  have htop : rightHandSides toCompletion (-(toCompletion ∘ₗ T)) B = ⊤ := by
    have h1 := sup_rightHandSides_eq_top hGp hGm hlp hlm
      (D := range ((↑) : S → Completion S)) Completion.denseRange_coe
      (rightHandSides toCompletion (-(toCompletion ∘ₗ T)) B) ?_
    · rwa [sup_idem] at h1
    rintro χ hχ hχc _ ⟨s, rfl⟩
    obtain ⟨R, -, hR⟩ := hχc.exists_pos_le_norm
    have hf : (fun t => χ t • s) ∈ InstantonKnot.weightedPaths hT (-1) 1 :=
      mem_weightedPaths_of_eq_zero (R := R) (fun n => by
        simp only [map_smul]
        exact hχ.smul contDiff_const) (fun t ht => by rw [hR t ht, zero_smul]) _ _
    obtain ⟨r, hr, v, hv, hvs⟩ := h.exists_solvesPath hK hc hx hy one_pos hf
      fun r hr g hg hgs => by simp [h0 r hr g hg hgs]
    obtain ⟨j, hj⟩ := exists_toBounded (hT := hT) one_pos
    obtain ⟨j', hj'⟩ := exists_toBounded (hT := hT) hr
    refine ⟨j ⟨_, hf⟩, ⟨j' ⟨v, hv⟩, ?_⟩, fun t => (hj _ t).trans (Completion.coe_smul _ _)⟩
    rw [funext (hj ⟨_, hf⟩), funext (hj' ⟨v, hv⟩)]
    exact hB.isWeak hvs
  -- the bounded solutions decay
  have hdec : ∀ v : solutions toCompletion (-(toCompletion ∘ₗ T)) B, ∃ q : ℝ → S,
      (∃ r > 0, q ∈ InstantonKnot.weightedPaths hT (-r) r) ∧
        InstantonKnot.SolvesPath T (fun t => K (p t)) 0 q ∧
          ∀ t, (q t : Completion S) = v.1 t := fun v => by
    have h1 : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B
        (fun t => ((0 : ℝ → S) t : Completion S)) v.1 := v.2
    obtain ⟨r, hr, -, hvr⟩ := exists_decay_of_bounded hκ
      (fun t ht => by simpa [abs_of_nonneg ht] using hp t ht)
      (fun t ht => by simpa [abs_of_nonpos ht] using hm t ht) hgp hgm h1 one_pos
      (InstantonKnot.coe_mem_weightedBounded (zero_mem (InstantonKnot.weightedPaths hT (-1) 1)))
    obtain ⟨q, hq, hqs, hqv⟩ := hB.exists_mem_weightedPaths hc (zero_mem _) hvr h1
    exact ⟨q, ⟨r, hr, hq⟩, hqs, hqv⟩
  choose q hq hqs hqv using hdec
  choose ρ hρ hqρ using hq
  obtain ⟨D, L, hDc, hDs, hDi, hDT, -, hL, hind⟩ :=
    exists_index_eq_neg_segmentFlow (hxb.solvableOperator_sub hc (hK.isSymmetric x)) hx
      (hyb.solvableOperator_sub hc (hK.isSymmetric y)) hy hT.isSymmetric (i := toCompletion)
      (fun _ => rfl) (Bm := hxb.extension) (Bp := hyb.extension)
      (fun u => by rw [hxb.extension_coe, LinearMap.sub_apply, sub_sub_cancel])
      (fun u => by rw [hyb.extension_coe, LinearMap.sub_apply, sub_sub_cancel]) hlm hlp
  set β := finBasis ℝ (solutions toCompletion (-(toCompletion ∘ₗ T)) B)
  obtain ⟨r, hr, hr0⟩ := ((eventually_all.2 fun i => (eventually_lt_nhds
    (hρ (β i))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨_, fun i => q (β i), ⟨r, hr0, fun i => ⟨InstantonKnot.weightedPaths_mono
    (neg_le_neg (hr i).le) (hr i).le (hqρ _), hqs _⟩⟩, fun r hr v hv hvs => ?_, D, L, hDc, hDs, hDi,
    hDT, hL, Eq.trans ?_ hind⟩
  · obtain ⟨j, hj⟩ := exists_toBounded (hT := hT) hr
    have h1 : j ⟨v, hv⟩ ∈ solutions toCompletion (-(toCompletion ∘ₗ T)) B := by
      show IsWeak _ _ _ _ (j ⟨v, hv⟩)
      rw [funext (hj ⟨v, hv⟩)]
      exact hB.isWeak hvs
    have h2 : ∀ a : Fin _ → ℝ, v = ∑ i, a i • q (β i) ↔
        (⟨_, h1⟩ : solutions toCompletion (-(toCompletion ∘ₗ T)) B) = ∑ i, a i • β i := fun a => by
      have h3 : ∀ t, toCompletion ((∑ i, a i • q (β i)) t) = (∑ i, a i • β i).1 t := fun t => by
        simp [Finset.sum_apply, hqv]
      rw [Subtype.ext_iff, BoundedContinuousFunction.ext_iff, funext_iff]
      refine forall_congr' fun t => ?_
      rw [← h3, hj]
      exact (Completion.coe_injective S).eq_iff.symm
    refine ⟨β.equivFun ⟨_, h1⟩, (h2 _).2 (β.sum_equivFun _).symm, fun a ha => ?_⟩
    rw [(h2 a).1 ha, ← β.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  · have : Subsingleton ((ℝ →ᵇ Completion S) ⧸
        rightHandSides toCompletion (-(toCompletion ∘ₗ T)) B) :=
      Submodule.Quotient.subsingleton_iff.2 htop
    rw [index, finrank_zero_of_subsingleton (M := (ℝ →ᵇ Completion S) ⧸ _), Nat.cast_zero, sub_zero]

end IsExponentialPath

end FurtherProofs.MonopoleKnot

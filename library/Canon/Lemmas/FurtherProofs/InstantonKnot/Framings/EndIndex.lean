/-
The index of the operators of an end and spectral flows.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCompletion
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.OrientationFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.FlowIndex
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Completion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Negative
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndAdjoint

/-!
# The index of the operators of an end

Let `D = Q - T` be a symmetric operator, `T` solvable and `Q` of order zero, and let `J` be a
complex structure which commutes with `D` up to a term of order zero.  The operator on paths that is
`d/dt + D` late and `d/dt + (D - J D J) / 2 + J` early has as index, on the paths which decay late
and grow less than every exponential early, the spectral flow from `(D - J D J) / 2` to `D`, both
less a small positive number.

## Main results

* `FurtherProofs.InstantonKnot.IsPathSpace.eventually_index_eq`: the index of a framing is that of
  the equation on bounded paths after a small exponential weight.
* `FurtherProofs.InstantonKnot.IsPathSpace.eventually_sub_eq_boundedFlow`: the spectral flow.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open SpectralFlow (CompactResolvent RegularOperator SolvableOperator)
open FarTopology.InstantonClosed (boundedFlow compactResolvent_perturbed perturbed perturbed_apply
  symmOps)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- **The index on an invariant subspace** which holds what is mapped into it and spans the space
together with the range. -/
theorem index_restrict_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E →ₗ[ℝ] E)
    {U : Submodule ℝ E} (hU : ∀ u, f u ∈ U ↔ u ∈ U) (hs : U ⊔ LinearMap.range f = ⊤) :
    (f.restrict fun u hu => (hU u).2 hu).index = f.index := by
  set g := f.restrict fun u hu => (hU u).2 hu
  have h1 : g.ker.map U.subtype = f.ker := Submodule.ext fun u => by
    refine ⟨?_, fun hu => ⟨⟨u, (hU u).1 ?_⟩, ?_, rfl⟩⟩
    · rintro ⟨v, hv, rfl⟩
      exact congrArg Subtype.val hv
    · rw [LinearMap.mem_ker.1 hu]
      exact U.zero_mem
    · exact Subtype.ext hu
  have h2 : (f.range.mkQ ∘ₗ U.subtype).ker = g.range := Submodule.ext fun u => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun ⟨v, hv⟩ => ⟨⟨v, (hU v).1 (hv ▸ u.2)⟩, Subtype.ext hv⟩, ?_⟩
    rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  have h3 : Function.Surjective (f.range.mkQ ∘ₗ U.subtype) := LinearMap.range_eq_top.1 <| by
    rwa [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_mkQ_eq_top, sup_comm]
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, ← h1,
    Submodule.finrank_map_subtype_eq, ← (LinearMap.quotKerEquivOfSurjective _ h3).finrank_eq, h2]

/-- A path which is constant late converges exponentially. -/
theorem exists_norm_sub_le_exp {G : Type*} [NormedAddCommGroup G] (B : ℝ →ᵇ G) {C : G} {τ : ℝ}
    (hB : ∀ t, τ ≤ t → B t = C) : ∃ K, ∀ t, ‖B t - C‖ ≤ K * Real.exp (-1 * t) := by
  refine ⟨(‖B‖ + ‖C‖) * Real.exp τ, fun t => ?_⟩
  rcases le_total τ t with h | h
  · rw [hB t h, sub_self, norm_zero]
    positivity
  · refine ((norm_sub_le _ _).trans (add_le_add_left (B.norm_coe_le_norm t) _)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- **The gaps of an end** are the intervals without eigenvalues. -/
theorem isEndGap_of_eigenvalues {L T : End ℝ S} (hL : RegularOperator L) (hT : T.IsSymmetric)
    {B : Completion S →L[ℝ] Completion S} (hB : ∀ u : S, B u = ((T u - L u : S) : Completion S))
    {μ m : ℝ} (hμ : 0 < μ) (h : ∀ (ν : ℝ) (u : S), L u = ν • u → u ≠ 0 → μ ≤ |ν + m|) :
    IsEndGap toCompletion (-(toCompletion ∘ₗ T))
      (B - m • ContinuousLinearMap.id ℝ (Completion S)) μ := by
  obtain ⟨ι, b, v, lam, hb, hv, hfin⟩ := exists_eigenBasis hL
  refine isEndGap_of_eigenbasis (b := b) (e := v) (lam := fun k => -lam k) hb (fun k => ?_)
    (fun u w => ?_) (inner_extension hB (hT.sub hL.isSymmetric)) (fun N => ?_) hμ m fun k => ?_
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, ← hb, hB, hv,
      Completion.coe_sub, Completion.coe_smul, neg_smul]
    abel
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
      inner_neg_right, Completion.inner_coe, hT u w]
  · obtain ⟨F, hF⟩ := hfin N
    exact ⟨F, fun k hk => by simpa using hF k hk⟩
  · rw [← neg_add', abs_neg]
    exact h _ (v k) (hv k) fun h0 =>
      b.orthonormal.ne_zero k (by rw [← hb k, h0, Completion.coe_zero])

/-- **The gap around zero** of an end whose operator has no kernel. -/
theorem exists_isEndGap_of_regular {L T : End ℝ S} (hL : RegularOperator L)
    (hL0 : Function.Injective L) (hT : T.IsSymmetric) {B : Completion S →L[ℝ] Completion S}
    (hB : ∀ u : S, B u = ((T u - L u : S) : Completion S)) :
    ∃ μ > 0, IsEndGap toCompletion (-(toCompletion ∘ₗ T)) B μ := by
  obtain ⟨γ, hγ, hgap⟩ := exists_gap_eigenvalues hL
  refine ⟨γ, hγ, ?_⟩
  have h := isEndGap_of_eigenvalues (m := 0) hL hT hB hγ fun ν u hu hu0 => by
    have h1 : ν ≠ 0 := by
      rintro rfl
      exact hu0 (hL0 (by rw [hu, zero_smul, map_zero]))
    obtain ⟨h2, h3⟩ := hgap ν u hu hu0
    rw [add_zero]
    rcases h1.lt_or_gt with h | h
    · rw [abs_of_neg h]
      rcases le_abs.1 h3 with h4 | h4 <;> linarith
    · rw [abs_of_pos h]
      rcases le_abs.1 h2 with h4 | h4 <;> linarith
  simpa using h

/-- **A complex rotation early keeps the index** of an equation whose operator commutes with it. -/
theorem index_rotate {L J : End ℝ S} (hL : RegularOperator L) (hL0 : Function.Injective L)
    (hJJ : ∀ u, J (J u) = -u) (hskew : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hLJ : ∀ u, L (J u) = J (L u))
    {I : Completion S →L[ℝ] Completion S} (hI : ∀ u : S, I u = (J u : Completion S))
    {B B' : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {Bp : Completion S →L[ℝ] Completion S}
    (hG : ∃ G, IsEndOperator toCompletion (-(toCompletion ∘ₗ L)) Bp G)
    (hp : Tendsto B atTop (𝓝 Bp)) (hm : Tendsto B atBot (𝓝 I)) (hp' : Tendsto B' atTop (𝓝 Bp))
    (hm' : Tendsto B' atBot (𝓝 0)) :
    index toCompletion (-(toCompletion ∘ₗ L)) B = index toCompletion (-(toCompletion ∘ₗ L)) B' := by
  obtain ⟨γ, hγ, h0⟩ := exists_isEndGap_of_regular (B := 0) hL hL0 hL.isSymmetric fun u => by
    simpa using Completion.coe_zero.symm
  have hII : ∀ x, I (I x) = -x :=
    congrFun (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hI, hI, hJJ, Completion.coe_neg])
  have hIs : ∀ x y, ⟪I x, y⟫ = -⟪x, I y⟫ := fun x y => by
    refine Completion.induction_on₂ x y ?_ fun u w => ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [hI, hI, Completion.inner_coe, Completion.inner_coe, hskew]
  have hrot (c : ℝ) : ∃ G, IsEndOperator toCompletion (-(toCompletion ∘ₗ L)) (c • I) G := by
    obtain ⟨G, hG⟩ := (h0.rotate (J := J) hII hIs (fun u => (hI u).symm) (fun u => by
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, toCompletion_apply, hLJ, hI])
      (fun x => by simp) c).exists_end 0 (by simpa using hγ)
    exact ⟨G, by simpa using hG⟩
  obtain ⟨G₀, hG₀⟩ := hrot 0
  rw [zero_smul] at hG₀
  refine index_eq_of_segment hG₀ B B' hp hm hp' hm' fun s _ => ⟨by simpa using hG, ?_⟩
  rw [zero_sub, smul_neg, ← sub_eq_add_neg, ← one_smul ℝ I, smul_smul, mul_one, ← sub_smul]
  exact hrot _

variable {T Q J : End ℝ S} {hT : SolvableOperator T}

/-- The identity has order zero. -/
theorem isBoundedTerm_id : IsBoundedTerm hT LinearMap.id :=
  have h (n : ℕ) : hT.IsScaleBounded n n LinearMap.id := ⟨1, fun u => by rw [one_mul]; rfl⟩
  ⟨h 0, 0, fun n _ => h n⟩

/-- The term of the operator of an end has order zero. -/
theorem exists_isOrderZero_switchedTerm (hQ : IsBoundedTerm hT Q) (hJ : IsBoundedTerm hT J)
    (hR : IsBoundedTerm hT (complexPart J (Q - T) - (Q - T))) : ∃ B, IsOrderZero hT
      (fun t => switchedTerm T Q J (Real.smoothTransition (-t))) B := by
  set s : ℝ → ℝ := fun t => Real.smoothTransition (-t)
  have hs : ∀ j, IsBddSmooth j s := isBddSmooth_of_eventually_const (p := 1) (q := 0)
    (Real.smoothTransition.contDiff.comp contDiff_neg)
    (fun t ht => Real.smoothTransition.one_of_one_le (le_neg.1 ht.le))
    fun t ht => Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 (zero_le_one.trans ht.le))
  obtain ⟨B, hB⟩ := exists_isOrderZero_sum (K := ![Q, complexPart J (Q - T) - (Q - T), J])
    (c := ![fun _ => 1, s, s]) (fun k => by fin_cases k; exacts [hQ, hR, hJ]) fun k j => by
      fin_cases k
      exacts [isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl) j,
        hs j, hs j]
  refine ⟨B, (congrArg (IsOrderZero hT · B) (funext fun t => ?_)).mp hB⟩
  simp [Fin.sum_univ_three, switchedTerm, s]

namespace IsPathSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {Φ : U₀ →ₗ[ℝ] ℝ → S} {K : ℝ → End ℝ S}
  {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {D : X → X}
  {Bp Bm : Completion S →L[ℝ] Completion S} {δ τ : ℝ}
  (h : IsPathSpace hT Φ (fun _ j : Ioi (0 : ℝ) => (j : ℝ)) fun i _ => (i : Ioi (0 : ℝ)).1)
  (hc : HasSmoothCore hT) (hK : IsOrderZero hT K B) (hD : IsPathOperator T K Φ D)
  (hp : IsEndGap toCompletion (-(toCompletion ∘ₗ T))
    (Bp - δ • ContinuousLinearMap.id ℝ (Completion S)) δ)
  (hm : IsEndGap toCompletion (-(toCompletion ∘ₗ T))
    (Bm - δ • ContinuousLinearMap.id ℝ (Completion S)) δ)
  (hBp : ∀ t, τ ≤ t → B t = Bp) (hBm : ∀ t, t ≤ -τ → B t = Bm)

include h hc hK hD hp hm hBp hBm

/-- A weak solution with weights in the gaps gains the weights of its right hand side. -/
private theorem exists_of_isWeak {a b γ : ℝ} (ha : |a - δ| < δ) (hb : |b - δ| < δ)
    (hγ : |γ - δ| < δ) {f : U₀} (hf : ∀ j > 0, Φ f ∈ weightedPaths hT j γ)
    {x : ℝ → Completion S} (hx : x ∈ weightedBounded (weightExponent a b))
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (Φ f t : Completion S)) x) :
    ∃ u : U₀, (∀ j > 0, Φ u ∈ weightedPaths hT j γ) ∧ D u = f ∧
      ∀ t, (Φ u t : Completion S) = x t := by
  obtain ⟨Kp, hKp⟩ := exists_norm_sub_le_exp B hBp
  obtain ⟨Km, hKm⟩ := exists_norm_sub_le_exp
    (B.compContinuous ⟨fun t : ℝ => -t, continuous_neg⟩) (C := Bm) (τ := τ)
    fun t ht => hBm (-t) (neg_le_neg ht)
  obtain ⟨hxc, ⟨C, hC⟩, C', hC'⟩ := mem_weightedBounded_weightExponent_iff.1 hx
  have key (j : ℝ) (hj : 0 < j) : ∃ p ∈ weightedPaths hT j γ, SolvesPath T K (Φ f) p ∧
      ∀ t, (p t : Completion S) = x t := by
    have hr : 0 < min j δ := lt_min hj hp.pos
    have hr' : |min j δ - δ| < δ := by
      rw [abs_lt]
      constructor <;> linarith [min_le_right j δ, hp.pos]
    obtain ⟨hfc, ⟨E, hE⟩, E', hE'⟩ := mem_weightedBounded_weightExponent_iff.1
      (coe_mem_weightedBounded (hf _ hr))
    obtain ⟨G, hG⟩ := exists_norm_le_exp_of_gap_atTop hp one_pos B.continuous hw hfc hxc hb hγ
      (fun t _ => hKp t) hC' hE'
    obtain ⟨G', hG'⟩ := exists_norm_le_exp_of_gap_atBot hm one_pos B.continuous hw hfc hxc ha hr'
      (fun t _ => by simpa using hKm (-t)) hC hE
    exact hK.exists_mem_weightedPaths hc (hf j hj) (weightedBounded_weightExponent_mono
      (min_le_left j δ) le_rfl (mem_weightedBounded_weightExponent_iff.2
        ⟨hxc, ⟨G', hG'⟩, G, hG⟩)) hw
  choose! p hp hps hpx using key
  have hpp (j : ℝ) (hj : 0 < j) : p j = p 1 := funext fun t =>
    Completion.coe_injective S ((hpx j hj t).trans (hpx 1 one_pos t).symm)
  have hγ0 : 0 < γ := by linarith [(abs_lt.1 hγ).1]
  obtain ⟨u, hu⟩ := (h.mem_range_iff (p 1)).2 ⟨⟨γ, hγ0⟩, fun j => hpp j j.2 ▸ hp j j.2⟩
  exact ⟨u, fun j hj => hu ▸ hpp j hj ▸ hp j hj, hD u f (hu ▸ hps 1 one_pos), fun t =>
    hu ▸ hpx 1 one_pos t⟩

/-- **The index of a framing** is that of the equation after a small exponential weight. -/
theorem eventually_index_eq {Q₀ : Set (X → ℝ)} {b : Border X X} (hb : b.IsFraming D U₀ U₀ Q₀) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), index toCompletion (-(toCompletion ∘ₗ T))
      (fun t => B t - γ • ContinuousLinearMap.id ℝ (Completion S)) = (b.n : ℤ) - b.m := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  have hδ := hp.pos
  have hmaps : ∀ u ∈ U₀, D u ∈ U₀ := fun u hu => by
    obtain ⟨w, hw⟩ := h.exists_solvesPath hc hK ⟨u, hu⟩
    exact hD ⟨u, hu⟩ w hw ▸ w.2
  set L := restrictMap (h.isLinearMap hc hK hD) hmaps with hLdef
  have hL (u w : U₀) : SolvesPath T K (Φ w) (Φ u) ↔ L u = w :=
    (h.solvesPath_iff hc hK hD).trans ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩
  obtain ⟨-, -, hind⟩ := index_eq_of_isFraming (h.isLinearMap hc hK hD) hmaps hb
  obtain ⟨hψ, -, -, -, hsol⟩ := hb
  choose r hr using fun j => (h.mem_range_iff _).1 ⟨⟨b.ψ j, hψ j⟩, rfl⟩
  filter_upwards [Ioo_mem_nhdsGT hδ, eventually_all.2 fun j => Ioo_mem_nhdsGT (r j).2]
    with γ hγ hγr
  have hγ' : |γ - δ| < δ := by
    rw [abs_lt]
    constructor <;> linarith [hγ.1, hγ.2]
  set U : Submodule ℝ U₀ := (⨅ j : Ioi (0 : ℝ), weightedPaths hT j γ).comap Φ with hUdef
  have hU (u : U₀) : u ∈ U ↔ ∀ j > 0, Φ u ∈ weightedPaths hT j γ := by
    simp [hUdef, Submodule.mem_iInf]
  have hLU (u : U₀) : L u ∈ U ↔ u ∈ U := by
    have hs := (hL u _).2 rfl
    rw [hU, hU]
    refine ⟨fun hf => ?_, fun hu j hj => ?_⟩
    · obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
      have hi' : |min i.1 δ - δ| < δ := by
        rw [abs_lt]
        constructor <;> linarith [min_le_right i.1 δ, lt_min i.2 hδ]
      obtain ⟨v, hv, -, hvu⟩ := exists_of_isWeak h hc hK hD hp hm hBp hBm (a := δ) (by simpa) hi'
        hγ' hf (weightedBounded_weightExponent_mono le_rfl (min_le_left i.1 δ)
          (coe_mem_weightedBounded (hi ⟨δ, hδ⟩))) (hK.isWeak hs)
      rwa [← h.injective (funext fun t => Completion.coe_injective S (hvu t))]
    · obtain ⟨f, hf, hfs⟩ := hK.exists_solvesPath hc (hu j hj)
      rwa [hs.unique hfs]
  have hsup : U ⊔ LinearMap.range L = ⊤ := eq_top_iff.2 fun f _ => by
    obtain ⟨x, ⟨hx, hxe⟩, -⟩ := hsol f f.2 0
    have e : f = ∑ j, x.2 j • (⟨b.ψ j, hψ j⟩ : U₀) + L ⟨x.1, hx⟩ := Subtype.ext <| by
      rw [add_comm]
      refine (congrArg Prod.fst hxe).symm.trans ?_
      simp [Border.extend, hLdef]
    rw [e]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun j _ => U.smul_mem _ ((hU _).2
      fun i hi => ?_)) (LinearMap.mem_range_self L _)
    exact weightedPaths_mono le_rfl (hγr j).2.le (hr j ⟨i, hi⟩)
  rw [← hind, ← index_restrict_eq L hLU hsup]
  -- the paths after the weight
  have hbd (u : U) : ∃ C, ∀ t, ‖Real.exp (γ * t) • (Φ u t : Completion S)‖ ≤ C := by
    obtain ⟨-, ⟨C, hC⟩, C', hC'⟩ := mem_weightedBounded_weightExponent_iff.1
      (coe_mem_weightedBounded ((hU u).1 u.2 γ hγ.1))
    refine ⟨max C C', fun t => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm, ← le_div_iff₀ (Real.exp_pos _),
      div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
    rcases le_total t 0 with ht | ht
    · exact (hC t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C C') (Real.exp_pos _).le)
    · exact (hC' t ht).trans (mul_le_mul_of_nonneg_right (le_max_right C C') (Real.exp_pos _).le)
  choose C hC using hbd
  let Ψ : U →ₗ[ℝ] ℝ →ᵇ Completion S :=
    { toFun := fun u => .ofNormedAddCommGroup (fun t => Real.exp (γ * t) • (Φ u t : Completion S))
        ((by fun_prop : Continuous fun t => Real.exp (γ * t)).smul
          (coe_mem_weightedBounded ((hU u).1 u.2 γ hγ.1)).1) (C u) (hC u)
      map_add' := fun u v => BoundedContinuousFunction.ext fun t => by
        simp [Completion.coe_add]
      map_smul' := fun c u => BoundedContinuousFunction.ext fun t => by
        simp [Completion.coe_smul, smul_comm c] }
  have hΨ (u : U) (t : ℝ) : Ψ u t = Real.exp (γ * t) • (Φ u t : Completion S) := rfl
  have hφ (t : ℝ) : HasDerivAt (fun t => γ * t) γ t := by simpa using (hasDerivAt_id t).const_mul γ
  have hend {B₀ : Completion S →L[ℝ] Completion S} (hB₀ : IsEndGap toCompletion
      (-(toCompletion ∘ₗ T)) (B₀ - δ • ContinuousLinearMap.id ℝ (Completion S)) δ) :
      ∃ G, IsEndOperator toCompletion (-(toCompletion ∘ₗ T))
        (B₀ - γ • ContinuousLinearMap.id ℝ (Completion S)) G := by
    obtain ⟨G, hG⟩ := hB₀.exists_end (δ - γ) (by rwa [abs_sub_comm])
    refine ⟨G, ?_⟩
    rwa [sub_smul, sub_add_sub_cancel] at hG
  obtain ⟨Gp, hGp⟩ := hend hp
  obtain ⟨Gm, hGm⟩ := hend hm
  have hlim {l : Filter ℝ} {B₀ : Completion S →L[ℝ] Completion S} (hl : ∀ᶠ t in l, B t = B₀) :
      Tendsto (B - BoundedContinuousFunction.const ℝ
        (γ • ContinuousLinearMap.id ℝ (Completion S))) l
        (𝓝 (B₀ - γ • ContinuousLinearMap.id ℝ (Completion S))) :=
    tendsto_const_nhds.congr' (hl.mono fun t ht => by simp [ht])
  refine (index_eq_index hGp hGm (hlim ((eventually_ge_atTop τ).mono hBp))
    (hlim ((eventually_le_atBot (-τ)).mono hBm)) (L.restrict fun u hu => (hLU u).2 hu) (Ψ := Ψ)
    (fun u v huv => Subtype.ext (h.injective (funext fun t => Completion.coe_injective S ?_)))
    (fun u => (hK.isWeak ((hL u _).2 rfl)).expSmul hφ) (fun g x hx => ?_)
    (D := range ((↑) : S → Completion S)) Completion.denseRange_coe ?_).2.2.symm
  · exact smul_right_injective _ (Real.exp_pos (γ * t)).ne' (DFunLike.congr_fun huv t)
  · have hexp (t : ℝ) (z : Completion S) : Real.exp (γ * t) • Real.exp (-γ * t) • z = z := by
      rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
    have hb (t : ℝ) : ‖Real.exp (-γ * t) • x t‖ ≤ ‖x‖ * Real.exp (-γ * t) := by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right (x.norm_coe_le_norm t) (Real.exp_pos _).le
    have hx' : (fun t => Real.exp (-γ * t) • x t) ∈ weightedBounded (weightExponent γ γ) :=
      mem_weightedBounded_weightExponent_iff.2 ⟨(by fun_prop : Continuous fun t =>
        Real.exp (-γ * t)).smul x.continuous, ⟨‖x‖, fun t _ => hb t⟩, ‖x‖, fun t _ => hb t⟩
    obtain ⟨u, hu, hug, hux⟩ := exists_of_isWeak h hc hK hD hp hm hBp hBm hγ' hγ' hγ' ((hU g).1 g.2)
      hx' (IsWeak.of_expSmul hφ (by simp only [hexp]; exact hx))
    refine ⟨⟨u, (hU u).2 hu⟩, BoundedContinuousFunction.ext fun t => ?_, Subtype.ext
      (Subtype.ext hug)⟩
    rw [hΨ, hux, hexp]
  · rintro χ hχ hχc _ ⟨s, rfl⟩
    have hs (j : ℝ) : (fun t => (Real.exp (-γ * t) * χ t) • s) ∈ weightedPaths hT j γ :=
      smul_mem_weightedPaths ((contDiff_const.mul contDiff_id).exp.mul hχ) hχc.mul_left s j γ
    obtain ⟨u, hu⟩ := (h.mem_range_iff _).2 ⟨⟨γ, hγ.1⟩, fun j => hs j⟩
    refine ⟨⟨u, (hU u).2 fun j _ => hu ▸ hs j⟩, fun t => ?_⟩
    rw [hΨ, hu, ← Completion.coe_smul, smul_smul, ← mul_assoc, ← Real.exp_add, neg_mul,
      add_neg_cancel, Real.exp_zero, one_mul, Completion.coe_smul]

end IsPathSpace

/-- Small shifts have no kernel. -/
theorem eventually_injective_add (hT : RegularOperator T) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), Function.Injective (T + γ • LinearMap.id : End ℝ S) := by
  obtain ⟨δ, hδ, h⟩ := exists_gap_eigenvalues hT
  filter_upwards [Ioo_mem_nhdsGT hδ] with γ hγ
  refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hu0 => ?_
  have h1 := (h (-γ) u (eq_neg_of_add_eq_zero_left hu |>.trans (neg_smul γ u).symm) hu0).2
  rw [abs_of_pos (by linarith [hγ.2])] at h1
  linarith [hγ.1]

/-- **The index of a framing of the operator of an end** is a spectral flow: from the complex linear
part of `Q - T` to `Q - T`, both less a small number. -/
theorem IsPathSpace.eventually_sub_eq_boundedFlow
    {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X} {Φ : U₀ →ₗ[ℝ] ℝ → S} {D : X → X}
    (h : IsPathSpace hT Φ (fun _ j : Ioi (0 : ℝ) => (j : ℝ)) fun i _ => (i : Ioi (0 : ℝ)).1)
    (hc : HasSmoothCore hT) (hQ : IsBoundedTerm hT Q) (hQs : Q.IsSymmetric)
    (hJ : IsBoundedTerm hT J) (hJJ : ∀ u, J (J u) = -u) (hskew : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hR : IsBoundedTerm hT (T - complexPart J T))
    (hD : IsPathOperator T (fun t => switchedTerm T Q J (Real.smoothTransition (-t))) Φ D)
    {Q₀ : Set (X → ℝ)} {b : Border X X} (hb : b.IsFraming D U₀ U₀ Q₀)
    {Y 𝓗 : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j A : Y →L[ℝ] 𝓗}
    (hA : CompactResolvent j A) {ι : S →ₗᵢ[ℝ] 𝓗} (hι : DenseRange ι) {c : S → Y}
    (hj : ∀ u, j (c u) = ι u) {L L' : 𝓗 →L[ℝ] 𝓗} (hL : L ∈ symmOps 𝓗) (hL' : L' ∈ symmOps 𝓗)
    (hLT : ∀ u, perturbed j A L (c u) = ι (complexPart J (Q - T) u))
    (hLT' : ∀ u, perturbed j A L' (c u) = ι ((Q - T) u)) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), (b.n : ℤ) - b.m = boundedFlow j A
      (L - γ • ContinuousLinearMap.id ℝ 𝓗) (L' - γ • ContinuousLinearMap.id ℝ 𝓗) := by
  have hTs : T.IsSymmetric := hT.isSymmetric
  set P : End ℝ S := complexPart J (T - Q) with hP
  have hQR : IsBoundedTerm hT (Q - complexPart J Q) :=
    hQ.sub ((hQ.sub (hJ.comp (hQ.comp hJ))).smul (1 / 2))
  have hPT : IsBoundedTerm hT (P - T) := by
    refine (congrArg (IsBoundedTerm hT) (LinearMap.ext fun u => ?_)).mp ((hQR.sub hQ).sub hR)
    simp only [hP, LinearMap.sub_apply, complexPart_apply, map_sub]
    module
  have hPs : P.IsSymmetric := isSymmetric_complexPart hskew (hTs.sub hQs)
  have hP1 : SolvableOperator P := by
    have h1 := hPT.solvableOperator_add hc (hPs.sub hTs)
    rwa [add_sub_cancel] at h1
  have hQ1 := hQ.solvableOperator_sub hc hQs
  obtain ⟨B, hB⟩ := exists_isOrderZero_switchedTerm hQ hJ (T := T) (Q := Q) (J := J) (by
    refine (congrArg (IsBoundedTerm hT) (LinearMap.ext fun u => ?_)).mp (hR.sub hQR)
    simp only [LinearMap.sub_apply, complexPart_apply, map_sub]
    module)
  have hend {t : ℝ} {K : End ℝ S} (hK : switchedTerm T Q J (Real.smoothTransition (-t)) = K)
      (hK' : IsBoundedTerm hT K) : B t = hK'.extension :=
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hB.apply_coe, hK, IsBoundedTerm.extension_coe])
  have hBp (t : ℝ) (ht : 1 ≤ t) : B t = hQ.extension := hend (by
    simp [switchedTerm, Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)]) hQ
  have hm' := hPT.neg.add hJ
  have hBm (t : ℝ) (ht : t ≤ -1) : B t = hm'.extension := hend (LinearMap.ext fun u => by
    simp only [switchedTerm, Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith), hP,
      one_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, complexPart_apply,
      map_sub]
    module) hm'
  -- the gaps of the ends
  obtain ⟨γ₁, hγ₁, hle₁⟩ := exists_gap_eigenvalues hQ1.toRegularOperator
  obtain ⟨γ₂, hγ₂, hle₂⟩ := exists_gap_eigenvalues hP1.toRegularOperator
  have hgp := isEndGap_of_eigenvalues (B := hQ.extension) (m := γ₁) hQ1.toRegularOperator hTs
    (fun u => by rw [IsBoundedTerm.extension_coe, LinearMap.sub_apply, sub_sub_cancel]) hγ₁
    fun ν u hu h0 => (hle₁ ν u hu h0).2
  obtain ⟨R, hR'⟩ := hR.isScaleBounded_zero
  obtain ⟨C, hC'⟩ := (hPT.neg.sub hR).isScaleBounded_zero
  obtain ⟨Bc, -, -, hBc, hgm⟩ := exists_isEndGap_rotate_of_bounded (J := J) (D₀ := T)
    (D₁ := complexPart J T) (K := P) hP1.toRegularOperator hTs
    (isSymmetric_complexPart hskew hTs) (R := R) (by simpa using hR') (C := C)
    (fun u => by
      have h1 := hC' u
      simp only [pow_zero, LinearEquiv.coe_one, id_eq] at h1
      rwa [show complexPart J T - P = -(P - T) - (T - complexPart J T) by abel])
    hJJ hskew (fun u => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hskew, hJJ, inner_neg_right, neg_neg])
    (complexPart_comm hJJ) (complexPart_comm hJJ)
  obtain rfl : Bc = hm'.extension :=
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hBc, IsBoundedTerm.extension_coe]
      congr 1
      simp only [LinearMap.add_apply, LinearMap.sub_apply, neg_sub])
  have hgm' := hgm γ₂ γ₂ hγ₂ fun ν u hu h0 => by
    rw [← neg_add', abs_neg]
    exact (hle₂ ν u hu h0).2
  have hδ := lt_min hγ₁ hγ₂
  filter_upwards [h.eventually_index_eq hc hB hD (hgp.shrink hδ (min_le_left γ₁ γ₂))
    (hgm'.shrink hδ (min_le_right γ₁ γ₂)) hBp hBm hb,
    eventually_injective_add hP1.toRegularOperator,
    eventually_injective_add hQ1.toRegularOperator] with γ hγ hγP hγQ
  rw [← hγ]
  -- the complex linear operator as the constant one
  have hγs : (γ • LinearMap.id : End ℝ S).IsSymmetric := fun u v => by
    simp [real_inner_smul_left, real_inner_smul_right]
  have hP2 : SolvableOperator (P + γ • LinearMap.id : End ℝ S) := by
    have h1 := (hPT.add (isBoundedTerm_id.smul γ)).solvableOperator_add hc ((hPs.sub hTs).add hγs)
    rwa [← add_assoc, add_sub_cancel] at h1
  have hQ2 : SolvableOperator (T - Q + γ • LinearMap.id : End ℝ S) := by
    have h1 := ((isBoundedTerm_id.smul γ).sub hQ).solvableOperator_add hc (hγs.sub hQs)
    rwa [add_sub_left_comm, add_comm] at h1
  set C : Completion S →L[ℝ] Completion S :=
    -hPT.extension - γ • ContinuousLinearMap.id ℝ (Completion S) with hCdef
  have hC : ∀ u : S, C u = ((T - (P + γ • LinearMap.id) : End ℝ S) u : Completion S) := fun u => by
    simp only [hCdef, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, IsBoundedTerm.extension_coe, ← Completion.coe_smul,
      ← Completion.coe_neg, ← Completion.coe_sub]
    congr 1
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    abel
  have hA2 : -(toCompletion ∘ₗ T) + C.toLinearMap ∘ₗ toCompletion =
      -(toCompletion ∘ₗ (P + γ • LinearMap.id : End ℝ S)) := LinearMap.ext fun u => by
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
      ContinuousLinearMap.coe_coe, hC, LinearMap.sub_apply, Completion.coe_sub]
    abel
  set Bp : Completion S →L[ℝ] Completion S := hQ.extension + hPT.extension
  have hBp2 : ∀ u : S, Bp u = (((P + γ • LinearMap.id : End ℝ S) u -
      (T - Q + γ • LinearMap.id : End ℝ S) u : S) : Completion S) := fun u => by
    rw [_root_.add_apply, IsBoundedTerm.extension_coe, IsBoundedTerm.extension_coe,
      ← Completion.coe_add]
    congr 1
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    abel
  set B₂ : ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
    B + BoundedContinuousFunction.const ℝ hPT.extension with hB₂
  set B₃ : ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => Real.smoothTransition t • Bp)
      (Real.smoothTransition.continuous.smul continuous_const) ‖Bp‖ fun t => by
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
  have hp3 : Tendsto B₃ atTop (𝓝 Bp) := tendsto_const_nhds.congr' <|
    (eventually_ge_atTop 1).mono fun t ht => by
      simp [B₃, Real.smoothTransition.one_of_one_le ht]
  have hm3 : Tendsto B₃ atBot (𝓝 0) := tendsto_const_nhds.congr' <|
    (eventually_le_atBot 0).mono fun t ht => by
      simp [B₃, Real.smoothTransition.zero_of_nonpos ht]
  obtain ⟨μ, hμ, hgap⟩ := exists_isEndGap_of_regular hQ2.toRegularOperator hγQ hP2.isSymmetric hBp2
  obtain ⟨G, hG⟩ := hgap.exists_end 0 (by simpa using hμ)
  rw [zero_smul, add_zero] at hG
  have e1 : (fun t => B t - γ • ContinuousLinearMap.id ℝ _ - C) = B₂ := funext fun t => by
    simp only [hB₂, hCdef, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    abel
  have hlim {l : Filter ℝ} {B₀ B₁ : Completion S →L[ℝ] Completion S} (hl : ∀ᶠ t in l, B t = B₀)
      (h01 : B₀ + hPT.extension = B₁) : Tendsto B₂ l (𝓝 B₁) := tendsto_const_nhds.congr' <|
    hl.mono fun t ht => by rw [← h01, ← ht]; rfl
  rw [← index_absorb (inner_extension hC (hTs.sub hP2.isSymmetric)), hA2, e1,
    index_rotate (I := hJ.extension) hP2.toRegularOperator hγP hJJ hskew (fun u => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
        hP, complexPart_comm hJJ]) hJ.extension_coe ⟨G, hG⟩
      (hlim ((eventually_ge_atTop 1).mono hBp) rfl) (hlim ((eventually_le_atBot (-1)).mono hBm)
        (ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop)
          fun u => by
            simp only [_root_.add_apply, IsBoundedTerm.extension_coe, ← Completion.coe_add]
            congr 1
            simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply]
            abel))) hp3 hm3]
  have hs {Z : 𝓗 →L[ℝ] 𝓗} (hZ : Z ∈ symmOps 𝓗) : Z - γ • ContinuousLinearMap.id ℝ 𝓗 ∈ symmOps 𝓗 :=
    fun v w => by
      simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        inner_sub_right, hZ v w, real_inner_smul_left, real_inner_smul_right]
  have hpert {Z : 𝓗 →L[ℝ] 𝓗} {K K' : End ℝ S} (hZ : ∀ u, perturbed j A Z (c u) = ι (K u))
      (hK : K' = -K) (u : S) : perturbed j A (Z - γ • ContinuousLinearMap.id ℝ 𝓗) (c u) =
        ι (-((K' + γ • LinearMap.id : End ℝ S) u)) := by
    have h1 := hZ u
    simp only [perturbed_apply, hj] at h1
    simp only [perturbed_apply, hj, hK, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_neg, map_smul, ← h1]
    abel
  exact index_eq_boundedFlow hP2.isSymmetric hP2 hγP hQ2 hγQ (Bm := 0) (fun u => by
    rw [sub_self]
    exact Completion.coe_zero.symm) hBp2 hm3 hp3 hA hι hj (hs hL) (hs hL')
    (hpert hLT (LinearMap.ext fun u => by
      simp only [hP, LinearMap.neg_apply, LinearMap.sub_apply, complexPart_apply, map_sub]
      module)) (hpert hLT' (neg_sub Q T).symm)

end FurtherProofs.InstantonKnot

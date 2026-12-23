/-
Lower bounds for flat connections which are trivial on the bounded parts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TrivialDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.FlatPieces

/-!
# Lower bounds for trivial connections

If the connections which are flat on a bounded part are trivial there as connections of rotations,
then a lower bound for the deformation operator of the connection zero with a weight is one for all
of them, on the forms with support in the part.

## Main results

* `FurtherProofs.PropertyP.hasFlatBound_of_isTrivialisation`: the lower bound.
* `FurtherProofs.PropertyP.exists_eLpNorm_le_of_bijective`: the connection zero.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A property which holds near a sublevel set of a proper function holds on a larger one. -/
theorem exists_lt_of_eventually_nhdsSet {X : Type*} [TopologicalSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) (hc : ∀ r, IsCompact {x | φ x ≤ r}) {r : ℝ} {p : X → Prop}
    (h : ∀ᶠ x in 𝓝ˢ {x | φ x ≤ r}, p x) : ∃ s, r < s ∧ ∀ x, φ x < s → p x := by
  obtain ⟨U, hU, hKU, hp⟩ := eventually_nhdsSet_iff_exists.1 h
  have h1 : IsCompact ({x | φ x ≤ r + 1} \ U) := (hc (r + 1)).diff hU
  rcases ({x | φ x ≤ r + 1} \ U).eq_empty_or_nonempty with h0 | h0
  · refine ⟨r + 1, by linarith, fun x hx => hp x (by_contra fun hxU => ?_)⟩
    exact (h0 ▸ (⟨hx.le, hxU⟩ : x ∈ {x | φ x ≤ r + 1} \ U) : x ∈ (∅ : Set X))
  · obtain ⟨y, hy, hmin⟩ := h1.exists_isMinOn h0 hφ.continuousOn
    refine ⟨φ y, not_le.1 fun h2 => hy.2 (hKU h2), fun x hx => hp x (by_contra fun hxU => ?_)⟩
    exact hx.not_ge (hmin ⟨hx.le.trans hy.1, hxU⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {G : Type*} [CommGroup G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]} [I.Boundaryless]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ} {δ : ℝ}
  {C : ℝ≥0}

omit [T2Space M] [SigmaCompactSpace M] [Fintype G] [I.Boundaryless] in
/-- **The bound for trivial connections**, from that for the connection zero. -/
theorem hasFlatBound_of_isTrivialisation (hτ : IsExhaustion e τ)
    (h0 : ∀ v : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ v → HasCompactSupport v →
      IsCarried (twistForm q) imaginaryForms v → eLpNorm v 2 (frameVolume e) ≤
        C * eLpNorm (fun x => deformationAt he 0 v x + δ • symbolAt e deformationSymbol τ x (v x)) 2
          (frameVolume e))
    (hT : ∀ r B, IsConnection I q B → (∀ x, τ x < r → ∀ i j, curvature he B i j x = 0) →
      ∃ T, IsTrivialisation I e q B {x | τ x < r} T) (r : ℝ) :
    HasFlatBound he q τ δ C {x | τ x ≤ r} := fun B w hB hF hw hwK hwc => by
  obtain ⟨s, hs, hFs⟩ := exists_lt_of_eventually_nhdsSet hτ.contMDiff.continuous hτ.isCompact_le hF
  obtain ⟨T, hT⟩ := hT s B hB hFs
  have hO : IsOpen {x | τ x < s} := isOpen_lt hτ.contMDiff.continuous continuous_const
  have hwO : tsupport w ⊆ {x | τ x < s} := hwK.trans fun x (hx : τ x ≤ r) => hx.trans_lt hs
  have hw0 : ∀ x ∉ {x | τ x < s}, w x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hwO h)
  have hwcs : HasCompactSupport w :=
    (hτ.isCompact_le r).of_isClosed_subset (isClosed_tsupport w) hwK
  set v : M → FormSpace := fun y => mapForm (T y) (w y) with hv
  have hvw : tsupport v ⊆ tsupport w := closure_mono fun y hy hy' => hy (by simp [hv, hy'])
  have h1 := h0 v (hT.contMDiff_mapForm hO hw hwO)
    (hwcs.of_isClosed_subset (isClosed_tsupport v) hvw) (hT.isCarried_mapForm hwc hw0)
  have h2 : ∀ x, ‖v x‖ = ‖w x‖ := fun x => by
    by_cases hx : x ∈ {x | τ x < s}
    · exact hT.norm_mapForm hx _
    · simp [hv, hw0 x hx]
  have h3 : ∀ x, ‖deformationAt he 0 v x + δ • symbolAt e deformationSymbol τ x (v x)‖ =
      ‖deformationAt he B w x + δ • symbolAt e deformationSymbol τ x (w x)‖ := fun x => by
    by_cases hx : x ∈ {x | τ x < s}
    · have h4 : symbolAt e deformationSymbol τ x (v x) =
          mapForm (T x) (symbolAt e deformationSymbol τ x (w x)) := by
        simp only [symbolAt, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, hv,
          deformationSymbol_mapForm, map_sum, map_smul]
      rw [hT.deformationAt_mapForm he hO hx (hw x), h4, ← map_smul, ← map_add, hT.norm_mapForm hx]
    · have h4 : x ∉ tsupport w := fun h => hx (hwO h)
      have h5 : x ∉ tsupport v := fun h => h4 (hvw h)
      simp [deformationAt, image_eq_zero_of_notMem_tsupport h4, image_eq_zero_of_notMem_tsupport h5,
        frameDeriv_eq_zero_of_notMem_tsupport e _ h4, frameDeriv_eq_zero_of_notMem_tsupport e _ h5]
  rwa [eLpNorm_congr_norm_ae (ae_of_all _ h2), eLpNorm_congr_norm_ae (ae_of_all _ h3)] at h1

/-- **The bound for the connection zero**, if the operator with the weight is bijective. -/
theorem exists_eLpNorm_le_of_bijective (ht : IsTwist e q) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    (h : Function.Bijective (deformationOperator ht h0 hm +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he)) :
    ∃ C : ℝ≥0, ∀ v : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ v → HasCompactSupport v →
      IsCarried (twistForm q) imaginaryForms v → eLpNorm v 2 (frameVolume e) ≤
        C * eLpNorm (fun x => deformationAt he 0 v x + δ • symbolAt e deformationSymbol τ x (v x)) 2
          (frameVolume e) := by
  set T := deformationOperator ht h0 hm +
    weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he
  obtain ⟨c, hc, hcT⟩ := exists_pos_le_norm (T := T)
    ⟨.ofBijective T (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2), rfl⟩
  lift c to ℝ≥0 using hc.le
  refine ⟨‖twistedValue (twistForm q) imaginaryForms he‖₊ * c⁻¹, fun v hv hvc hvr => ?_⟩
  obtain ⟨J, hJ⟩ := exists_isSmoothJet (he := he) ht hv hvc hvr
  rw [← eLpNorm_congr_ae hJ.coeFn_twistedValue,
    ← eLpNorm_congr_ae (hJ.coeFn_add_weightTerm ht h0 hm hτ hτG), ← Lp.enorm_def, ← Lp.enorm_def,
    enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
    NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_inv, mul_assoc]
  refine ((twistedValue (twistForm q) imaginaryForms he).le_opNorm J).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (le_inv_mul_iff₀ hc).2 (hcT J)

end FurtherProofs.PropertyP

/-
The covariant derivative bounds twisted functions if it does so far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Poincare
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SobolevGap

/-!
# A gap far out is a gap

On a framed four-manifold whose components all have ends let the covariant derivative of a
connection bound twisted functions far out in `L²`.  Then it bounds them everywhere.

## Main results

* `FurtherProofs.PropertyP.exists_lt_of_isClopen`: all components have points far out.
* `FurtherProofs.PropertyP.IsExhaustion.exists_hasGap_of_isClopen`,
  `FurtherProofs.PropertyP.IsExhaustion.exists_hasGap`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- If the quotient by a finite group is connected, then all components have points where an
invariant function is large. -/
theorem exists_lt_of_isClopen {G M : Type*} [Group G] [Finite G] [MulAction G M]
    [TopologicalSpace M] [ContinuousConstSMul G M]
    [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] {τ : M → ℝ}
    (hτ : ∀ (g : G) x, τ (g • x) = τ x) {c : ℝ} (hc : ∃ x, c < τ x) {U : Set M} (hU : IsClopen U)
    (hne : U.Nonempty) : ∃ x ∈ U, c < τ x := by
  set π : M → MulAction.orbitRel.Quotient G M := Quotient.mk _
  have hπ : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  have h1 : π ⁻¹' (π '' U) = ⋃ g : G, (g • ·) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hyx)
      exact ⟨g, hy⟩
    · rintro ⟨g, hg⟩
      exact ⟨g • x, hg, Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)⟩
  have h2 : IsClopen (π '' U) := hπ.isClopen_preimage.1
    (h1 ▸ isClopen_iUnion_of_finite fun g => hU.preimage (continuous_const_smul g))
  obtain ⟨x, hx⟩ := hc
  obtain ⟨y, hy, hyx⟩ := (h2.eq_univ (hne.image π)).symm ▸ mem_univ (π x)
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hyx)
  exact ⟨_, hy, (hτ g x).symm ▸ hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **A gap far out is a gap**, if all components of the manifold have points far out. -/
theorem IsExhaustion.exists_hasGap_of_isClopen {τ : M → ℝ} (hτ : IsExhaustion e τ)
    (he : IsLocalFrameOn I E ∞ e univ) {t : ℝ}
    (hx : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, t + 1 < τ x) :
    ∃ D : ℝ≥0, ∀ (A : Fin 4 → M → ℍ[ℝ]) (C : ℝ≥0), IsConnection I q A →
      (∀ φ, IsTwistedTest I q φ → eLpNorm φ 2 ((frameVolume e).restrict {x | t < τ x}) ≤
        C * eLpNorm (covForm e A φ) 2 (frameVolume e)) →
      HasGap (I := I) e q A (D * (1 + C)) := by
  obtain ⟨D, hD⟩ := hτ.exists_eLpNorm_le he hx
  refine ⟨D, fun A C hA hC φ hφ => ?_⟩
  obtain ⟨f, hf, hfφ, hfd, hlim⟩ := exists_seq_tendsto_norm hφ.contMDiff
    (abs_inner_frameDeriv_le (e := e) hA φ)
  have h2 : ∀ n, eLpNorm (f n) 2 (frameVolume e) ≤
      (D * (1 + C) : ℝ≥0) * eLpNorm (covForm e A φ) 2 (frameVolume e) := fun n => by
    refine (hD (f n) (hf n) (hφ.hasCompactSupport.mono fun x hx hx0 => hx (abs_nonpos_iff.1
      ((hfφ n x).trans_eq (by rw [hx0, norm_zero]))))).trans ?_
    rw [ENNReal.coe_mul, mul_assoc, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine mul_le_mul' le_rfl (add_le_add (eLpNorm_mono fun x => ?_)
      ((eLpNorm_mono fun x => hfφ n x).trans (hC φ hφ)))
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (hfd n i x).trans ?_
    rw [abs_norm]
    exact PiLp.norm_apply_le (covForm e A φ x) i
  rw [← eLpNorm_norm]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hf n).continuous.aestronglyMeasurable) _
    (ae_of_all _ hlim)).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => hb.exists.elim fun n hn => hn.trans (h2 n)

/-- **A gap far out is a gap** on a manifold which is connected up to its group. -/
theorem IsExhaustion.exists_hasGap [Finite G] [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    {τ : M → ℝ} (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {t : ℝ} (hx : ∃ x, t + 1 < τ x) :
    ∃ D : ℝ≥0, ∀ (A : Fin 4 → M → ℍ[ℝ]) (C : ℝ≥0), IsConnection I q A →
      (∀ φ, IsTwistedTest I q φ → eLpNorm φ 2 ((frameVolume e).restrict {x | t < τ x}) ≤
        C * eLpNorm (covForm e A φ) 2 (frameVolume e)) →
      HasGap (I := I) e q A (D * (1 + C)) := by
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  exact hτ.exists_hasGap_of_isClopen he fun U hU hne => exists_lt_of_isClopen hτG hx hU hne

end FurtherProofs.PropertyP

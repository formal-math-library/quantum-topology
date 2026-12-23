/-
A large multiple of a form that is positive on most vectors makes a sum of forms tame.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution

/-!
# Sums of taming forms

* `SeidelSmith.exists_taming_add_pos`: let the exterior derivative of `θ'` be non-negative on
  complex lines, and that of `θ` positive where it vanishes.  Then that of `θ + C θ'` is positive on
  a compact set, for some `C`.
-/

open Bundle Set Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W} {θ θ' : W → W →L[ℝ] ℝ}

/-- The value on complex lines is homogeneous of degree two. -/
theorem taming_smul {x : X} (A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (a : TangentSpace 𝓘(ℝ, E) x) (c : ℝ) : taming e θ A (c • a) = c ^ 2 * taming e θ A a := by
  simp only [taming, curl, map_smul, smul_apply, smul_eq_mul]
  ring

/-- The value on complex lines of a sum. -/
theorem taming_add_smul (hθ : ContDiff ℝ 1 θ) (hθ' : ContDiff ℝ 1 θ') (C : ℝ) {x : X}
    (A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (a : TangentSpace 𝓘(ℝ, E) x) :
    taming e (fun y => θ y + C • θ' y) A a = taming e θ A a + C * taming e θ' A a := by
  have h : fderiv ℝ (fun y => θ y + C • θ' y) (e x) = fderiv ℝ θ (e x) + C • fderiv ℝ θ' (e x) :=
    ((hθ.differentiable one_ne_zero (e x)).hasFDerivAt.add
      ((hθ'.differentiable one_ne_zero (e x)).hasFDerivAt.const_smul C)).fderiv
  simp only [taming, curl, h, add_apply, smul_apply, smul_eq_mul]
  ring

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- In a trivialisation of the tangent bundle the value on complex lines is continuous. -/
theorem continuousAt_taming (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hθ : ContDiff ℝ 1 θ)
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) (q : Icc (0 : ℝ) 1 × X) (a : E) :
    ContinuousAt (fun b : (Icc (0 : ℝ) 1 × X) × E => taming e θ (J b.1.1 b.1.2)
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q.2).symmL ℝ b.1.2 b.2)) (q, a) := by
  obtain ⟨s₀, x₀⟩ := q
  set t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ with ht
  have hx : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hvec : ContinuousAt (fun b : (Icc (0 : ℝ) 1 × X) × E =>
      (⟨b.1.2, t.symmL ℝ b.1.2 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ((s₀, x₀), a) := by
    have hmem : (x₀, a) ∈ t.target := t.mem_target.2 hx
    have hc : ContinuousAt (fun b : X × E =>
        (⟨b.1, t.symmL ℝ b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (x₀, a) := by
      refine (t.toOpenPartialHomeomorph.continuousAt_symm hmem).congr ?_
      filter_upwards [t.open_target.mem_nhds hmem] with b hb
      refine (Bundle.Trivialization.mk_symm t (t.mem_target.1 hb) b.2).symm.trans ?_
      exact congrArg (Bundle.TotalSpace.mk' E b.1)
        (t.symmL_apply (R := ℝ) (t.mem_target.1 hb) b.2).symm
    exact hc.comp_of_eq (continuous_fst.snd.prodMk continuous_snd).continuousAt rfl
  have hJvec : ContinuousAt (fun b : (Icc (0 : ℝ) 1 × X) × E =>
      (⟨b.1.2, J b.1.1 b.1.2 (t.symmL ℝ b.1.2 b.2)⟩ : TangentBundle 𝓘(ℝ, E) X))
      ((s₀, x₀), a) := by
    have hc := hJ.2.continuousOn (s₀.1, ⟨x₀, t.symmL ℝ x₀ a⟩) ⟨s₀.2, mem_univ _⟩
    exact hc.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(continuous_subtype_val.comp continuous_fst.fst).continuousAt.prodMk hvec,
        Eventually.of_forall fun b => ⟨b.1.1.2, mem_univ _⟩⟩)
  have hθe : ContinuousAt (fun b : (Icc (0 : ℝ) 1 × X) × E => fderiv ℝ θ (e b.1.2))
      ((s₀, x₀), a) :=
    ((hθ.continuous_fderiv one_ne_zero).comp (he.continuous.comp continuous_fst.snd)).continuousAt
  have hder := continuous_derivAt he
  exact ((hθe.clm_apply (hder.continuousAt.comp hvec)).clm_apply
    (hder.continuousAt.comp hJvec)).sub ((hθe.clm_apply
      (hder.continuousAt.comp hJvec)).clm_apply (hder.continuousAt.comp hvec))

/-- **Sums of forms.**  Let the exterior derivative of `θ'` be non-negative on complex lines over a
compact set, and that of `θ` positive on those where it vanishes.  Then that of `θ + C θ'` is
positive, for some `C`. -/
theorem exists_taming_add_pos [FiniteDimensional ℝ E] (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hθ : ContDiff ℝ 1 θ) (hθ' : ContDiff ℝ 1 θ')
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {K : Set X} (hK : IsCompact K)
    (hnonneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x,
      0 ≤ taming e θ' (J s x) a)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x, a ≠ 0 →
      taming e θ' (J s x) a = 0 → 0 < taming e θ (J s x) a) :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x, a ≠ 0 →
      0 < taming e (fun y => θ y + C • θ' y) (J s x) a := by
  have hloc : ∀ q : Icc (0 : ℝ) 1 × X, ∃ C > 0, q.2 ∈ K → ∀ᶠ y in 𝓝 q,
      ∀ a : TangentSpace 𝓘(ℝ, E) y.2, taming e θ (J y.1 y.2) a ≤ 0 →
        -taming e θ (J y.1 y.2) a ≤ C * taming e θ' (J y.1 y.2) a := by
    rintro ⟨s₀, x₀⟩
    by_cases hx₀ : x₀ ∈ K
    swap
    · exact ⟨1, one_pos, fun h => absurd h hx₀⟩
    set t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ with ht
    have hx : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hbase : Prod.snd ⁻¹' t.baseSet ∈ 𝓝 (s₀, x₀) :=
      continuous_snd.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds hx)
    have hc := continuousAt_taming he hθ hJ (s₀, x₀)
    obtain ⟨C, hC0, hC⟩ := exists_eventually_forall_le_mul (x₀ := (s₀, x₀)) (F := E) hbase
      (f := fun b => -taming e θ (J b.1.1 b.1.2) (t.symmL ℝ b.1.2 b.2))
      (h := fun b => taming e θ' (J b.1.1 b.1.2) (t.symmL ℝ b.1.2 b.2))
      (R := {b | taming e θ (J b.1.1 b.1.2) (t.symmL ℝ b.1.2 b.2) ≤ 0})
      (fun a => (hc a).neg) (continuousAt_taming he hθ' hJ (s₀, x₀))
      (fun a ha => by
        filter_upwards [(hc a).eventually (lt_mem_nhds (not_le.1 ha))] with b hb using not_le.2 hb)
      (fun x _ v c h => by
        rw [mem_ofPred, map_smul, taming_smul]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) h)
      (fun x _ v c => by
        dsimp only
        rw [map_smul, taming_smul, mul_neg])
      (fun x _ v c => by
        dsimp only
        rw [map_smul, taming_smul])
      (fun v hv hvR => by
        have hne : t.symmL ℝ x₀ v ≠ 0 := fun h0 => hv (by
          have := t.continuousLinearMapAt_symmL (R := ℝ) hx v
          rw [h0, map_zero] at this
          exact this.symm)
        exact (hnonneg s₀ s₀.2 x₀ hx₀ _).lt_of_ne' fun h0 =>
          (hpos s₀ s₀.2 x₀ hx₀ _ hne h0).not_ge hvR)
    refine ⟨C, hC0, fun _ => ?_⟩
    filter_upwards [hC, hbase] with y hy hyb a ha
    have h := hy (t.continuousLinearMapAt ℝ y.2 a)
    simp only [t.symmL_continuousLinearMapAt hyb] at h
    exact h ha
  choose C hC0 hC using hloc
  obtain ⟨F, hcov⟩ := (isCompact_univ.prod hK).elim_nhds_subcover' _ fun q hq => hC q hq.2
  have hsum : ∀ q ∈ F, C q.1 ≤ ∑ q ∈ F, C q.1 := fun q hq =>
    Finset.single_le_sum (fun p (_ : p ∈ F) => (hC0 p.1).le) hq
  refine ⟨1 + ∑ q ∈ F, C q.1, fun s hs x hx a ha => ?_⟩
  rw [taming_add_smul hθ hθ']
  have h0 := hnonneg s hs x hx a
  have hS : 0 ≤ ∑ q ∈ F, C q.1 := Finset.sum_nonneg fun p _ => (hC0 p.1).le
  rcases lt_or_ge 0 (taming e θ (J s x) a) with h1 | h1
  · positivity
  obtain ⟨q, hq, hqx⟩ := mem_iUnion₂.1 (hcov (a := (⟨s, hs⟩, x)) ⟨mem_univ _, hx⟩)
  have h2 := (hqx a h1).trans (mul_le_mul_of_nonneg_right (hsum q hq) h0)
  have h3 : 0 < taming e θ' (J s x) a := h0.lt_of_ne' fun h => (hpos s hs x hx a ha h).not_ge h1
  dsimp only at h2
  linarith

end SeidelSmith

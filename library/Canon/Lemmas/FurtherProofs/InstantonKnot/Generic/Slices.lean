/-
Generic parameters for an equation with a gauge group, from slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Separable
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularParameters

/-!
# Generic parameters from slices

The solutions of an equation with a gauge group are zeros `(p, x)` of a smooth map `Ψ` of Banach
spaces.  At a solution a linear map `B` fixes the gauge: the solutions nearby are equivalent to
zeros near it at which `B` vanishes as well.  If the equation is regular together with the
parameters at the solutions in `A`, then for generic parameters there are no solutions in `A` at
which it is not regular alone.

## Main results

* `FurtherProofs.InstantonKnot.exists_isGδ_of_slices`: the theorem.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isGδ_of_slices`: the theorem for equations from
  sections of class `L²_2` to sections of class `L²_1`.
-/

open Set Filter Function Manifold MeasureTheory
open scoped ContDiff Topology

namespace FurtherProofs.InstantonKnot

variable {P X Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [SecondCountableTopology P] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- **Generic parameters from slices.** -/
theorem exists_isGδ_of_slices {Ψ : P × X → Z} (hΨ : ContDiff ℝ ∞ Ψ) {A : Set (P × X)} (k : ℕ)
    (h : ∀ s ∈ A, Ψ s = 0 ∧ ∃ B : X →L[ℝ] Z,
      (fderiv ℝ (fun x => Ψ (s.1, x)) s.2 + B).IsFredholm ∧
      (fderiv ℝ (fun x => Ψ (s.1, x)) s.2 + B).toLinearMap.index < k ∧
      Surjective (fun w : P × X => fderiv ℝ (fun p => Ψ (p, s.2)) s.1 w.1 +
        (fderiv ℝ (fun x => Ψ (s.1, x)) s.2 + B) w.2) ∧
      ∃ K δ : ℝ, 0 < δ ∧ ∀ s' ∈ A, ‖s'.2 - s.2‖ ≤ δ → ∃ x, ‖x‖ ≤ K * ‖s'.2 - s.2‖ ∧
        Ψ (s'.1, s.2 + x) = 0 ∧ B x = 0 ∧
          ¬ Surjective (fderiv ℝ (fun x => Ψ (s'.1, x)) (s.2 + x) + B)) :
    ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ s ∈ A, s.1 ∉ G := by
  have hΨ' (s : P × X) : HasFDerivAt Ψ (fderiv ℝ Ψ s) s :=
    (hΨ.differentiable (by simp) s).hasFDerivAt
  have hX (p : P) (x : X) : fderiv ℝ (fun x => Ψ (p, x)) x = fderiv ℝ Ψ (p, x) ∘L .inr ℝ P X :=
    ((hΨ' (p, x)).comp x (hasFDerivAt_prodMk_right p x)).fderiv
  have hP (p : P) (x : X) : fderiv ℝ (fun p => Ψ (p, x)) p = fderiv ℝ Ψ (p, x) ∘L .inl ℝ P X :=
    ((hΨ' (p, x)).comp p (hasFDerivAt_prodMk_left p x)).fderiv
  obtain ⟨G, hG, hGd, hGA⟩ := PropertyP.exists_isGδ_regular_parameters (k := k + 1) (X := X)
    (Z := Z) (Nat.le_add_left 1 k) (π := Prod.fst) (C := A) continuous_fst fun s hs => by
    obtain ⟨h0, B, hfr, hi, hsurj, K, δ, hδ, hnear⟩ := h s hs
    set F : X × P → Z := fun w => Ψ (w.2, s.2 + w.1) + B w.1
    have hF : ContDiff ℝ ∞ F := (hΨ.comp (contDiff_snd.prodMk (contDiff_const.add
      contDiff_fst))).add (B.contDiff.comp contDiff_fst)
    set τ : X × P →L[ℝ] P × X := (ContinuousLinearMap.snd ℝ X P).prod (.fst ℝ X P)
    have hd (x : X) (p : P) : fderiv ℝ F (x, p) =
        (fderiv ℝ Ψ (p, s.2 + x) + B ∘L .snd ℝ P X) ∘L τ := by
      have h1 : HasFDerivAt (fun w : X × P => (w.2, s.2 + w.1)) τ (x, p) :=
        hasFDerivAt_snd.prodMk (hasFDerivAt_fst.const_add s.2)
      exact (((hΨ' _).comp (x, p) h1).add (B.hasFDerivAt.comp (x, p) hasFDerivAt_fst)).fderiv
    have hd' (x : X) (p : P) : fderiv ℝ F (x, p) ∘L .inl ℝ X P =
        fderiv ℝ (fun x => Ψ (p, x)) (s.2 + x) + B := by
      rw [hd, hX]
      ext v
      simp [τ]
    refine ⟨univ, F, isOpen_univ, hF.contDiffOn.of_le (mod_cast le_top), mem_univ _, ?_, ?_, ?_, ?_,
      fun N hN => ?_⟩
    · simpa [F] using h0
    · intro z
      obtain ⟨⟨p, v⟩, rfl⟩ := hsurj z
      have h1 : ((p, v) : P × X) = (p, 0) + (0, v) := by simp
      refine ⟨(v, p), ?_⟩
      rw [hd, hX, hP, add_zero]
      simp only [τ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [h1, map_add, add_assoc]
    · rw [hd', add_zero]
      exact hfr
    · rw [hd', add_zero]
      push_cast
      exact hi.trans (lt_add_one _)
    · have h1 : Tendsto (fun s' : P × X => ‖s'.2 - s.2‖) (𝓝 s) (𝓝 0) := by
        simpa using ((continuous_snd.sub continuous_const).norm.tendsto s :
          Tendsto (fun s' : P × X => ‖s'.2 - s.2‖) _ _)
      obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
      have h2 : Tendsto (fun s' : P × X => K * ‖s'.2 - s.2‖) (𝓝 s) (𝓝 0) := by
        simpa using h1.const_mul K
      filter_upwards [h1.eventually_le_const hδ, h2.eventually_lt_const hr] with s' h3 h4 hA
      obtain ⟨x, hx, h5, h6, h7⟩ := hnear s' hA h3
      exact ⟨x, hrN (mem_ball_zero_iff.2 (hx.trans_lt h4)), by simp [F, h5, h6], by rwa [hd']⟩
  exact ⟨G, hG, hGd, fun s hs hsG => hGA s hsG hs⟩

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

/-- **Generic parameters from slices** for equations on sections of class `L²_2`. -/
theorem exists_isGδ_of_slices {Ψ : P × F.secondJets → F'.jets} (hΨ : ContDiff ℝ ∞ Ψ)
    {A : Set (P × F.secondJets)} (k : ℕ)
    (h : ∀ s ∈ A, Ψ s = 0 ∧ ∃ B : F.secondJets →L[ℝ] F'.jets,
      (fderiv ℝ (fun J => Ψ (s.1, J)) s.2 + B).IsFredholm ∧
      (fderiv ℝ (fun J => Ψ (s.1, J)) s.2 + B).toLinearMap.index < k ∧
      Surjective (fun w : P × F.secondJets => fderiv ℝ (fun p => Ψ (p, s.2)) s.1 w.1 +
        (fderiv ℝ (fun J => Ψ (s.1, J)) s.2 + B) w.2) ∧
      ∃ K δ : ℝ, 0 < δ ∧ ∀ s' ∈ A, ‖s'.2 - s.2‖ ≤ δ → ∃ J, ‖J‖ ≤ K * ‖s'.2 - s.2‖ ∧
        Ψ (s'.1, s.2 + J) = 0 ∧ B J = 0 ∧
          ¬ Surjective (fderiv ℝ (fun J => Ψ (s'.1, J)) (s.2 + J) + B)) :
    ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ s ∈ A, s.1 ∉ G :=
  have := F.secondCountableTopology_secondJets
  InstantonKnot.exists_isGδ_of_slices hΨ k h

end MetricBundle

end FurtherProofs.InstantonKnot

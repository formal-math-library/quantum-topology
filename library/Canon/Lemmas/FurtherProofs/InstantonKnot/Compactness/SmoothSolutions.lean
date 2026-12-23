/-
Solutions which converge in `L⁴` converge with all derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EventualOrders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.NearSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SmoothCompactness

/-!
# Smooth convergence of solutions

Connections solve the perturbed equation of anti-self-duality on larger and larger sets, and they
converge in `L⁴` to a connection whose gauge fixing condition they satisfy.  Then they converge with
all derivatives on compact sets.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelPairing.exists_eLpNorm_orderSize_le`: the derivatives of
  the square of a bounded section.
* `FurtherProofs.InstantonKnot.Perturbation.isSmoothLimit_zero`: the differences tend to zero.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace formBracket)

universe u

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **The derivatives of the square of a section** which is bounded on a compact set. -/
theorem IsParallelPairing.exists_eLpNorm_orderSize_le {n : ℕ} {T : MetricFrame I M n}
    {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V}
    {F' : MetricBundle T W} {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsParallelPairing F F F' β)
    (hE : finrank ℝ E = 4) {K L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (m : ℕ) (Λ : ℝ≥0) : ∃ D : ℝ≥0, ∀ u, F.IsSmooth u →
      (∀ x ∈ K, ‖u x‖ₑ ≤ Λ) → eLpNorm (F.orderSize m u) 2 (T.volume.restrict L) ≤ Λ →
        eLpNorm (F'.orderSize m fun x => β (u x) (u x)) 2 (T.volume.restrict K) ≤ D := by
  obtain ⟨C, hC⟩ := hβ.exists_orderSize_le m
  let J : PropertyP.Majorant T.volume :=
    { toFun := fun f => f
      bound := 1
      mono := fun h => h
      add_le := fun _ _ => le_rfl
      smul := fun _ _ _ => rfl
      measurable := fun h => h
      eLpNorm_le := fun _ _ => by simp }
  obtain ⟨D, hD⟩ := F.exists_eLpNorm_le_of_products hE F J hK hL hKL (fun _ _ h => h) (Γ := 1)
    (fun _ => le_rfl) m (α := {u // F.IsSmooth u}) (A := fun u => u.1) (a := fun u => u.1)
    (fun u => u.2) (fun u => u.2) (b := fun u => F'.orderSize m fun x => β (u.1 x) (u.1 x))
    (fun R => ⟨C * R, fun u x _ S Q hS h1 h2 => (hC _ _ u.2 u.2 x S R Q (by exact_mod_cast hS)
      h1 h2).trans_eq (by push_cast; rfl)⟩) (Λ + 1)
  have h1 : (Λ : ℝ≥0∞) ≤ (Λ + 1 : ℝ≥0) := ENNReal.coe_le_coe.2 le_self_add
  refine ⟨D * (Λ + 1), fun u hu h2 h3 => ?_⟩
  rw [ENNReal.coe_mul]
  exact hD ⟨u, hu⟩ (Λ + 1) (by positivity) (fun x hx => ⟨(h2 x hx).trans h1, (h2 x hx).trans h1⟩)
    (h3.trans h1) (h3.trans h1)

namespace Perturbation

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A h : M → FormSpace} {ι : Type*} {l : Filter ι} {b : ι → M → FormSpace}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The equation in terms of the symbol. -/
private theorem sum_deriv_eq {b : M → FormSpace} {x : M} (hb : F.deformation A b x +
      (1 / 2 : ℝ) • formBracket (b x) (b x) + P.toFun (A + b) x = h x) :
    ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i b x) = h x - (formBracket (A x) (b x) +
      (1 / 2 : ℝ) • formBracket (b x) (b x) + P.toFun (A + b) x) := by
  rw [← hb, QuaternionBundle.deformation_eq]
  abel

/-- The differences tend to zero on compact sets. -/
private theorem eventually_norm_le (hA : F.IsConnection A) (hh : F.values.IsSmooth h)
    (hb : ∀ i, F.IsConnection (b i)) (h4 : Tendsto (fun i => eLpNorm (b i) 4 T.volume) l (𝓝 0))
    (heq : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ x ∈ K, F.deformation A (b i) x +
      (1 / 2 : ℝ) • formBracket (b i x) (b i x) + P.toFun (A + b i) x = h x) {K : Set M}
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in l, ∀ x ∈ K, ‖b i x‖ ≤ δ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K₁, hK₁, hKK⟩ := exists_compact_superset hK
  obtain ⟨α, hα⟩ := hA.1.exists_orderSize_le_of_isCompact hK₁ 0
  obtain ⟨η, hη⟩ := hh.exists_orderSize_le_of_isCompact hK₁ 0
  simp only [MetricBundle.orderSize_zero, enorm_le_coe, ← NNReal.coe_le_coe, coe_nnnorm] at hα hη
  obtain ⟨ε, hε, h1⟩ := F.isParallelSymbol_valueSymbol.exists_norm_le_of_eLpNorm_le
    isDiracSymbol_valueSymbol hK isOpen_interior hKK
    (B := η + P.bound + 32 * α + 16) (by positivity) hδ
  filter_upwards [heq K₁ hK₁, h4.eventually_le_const (ENNReal.coe_pos.2 hε)] with i hi hiε
  refine h1 (b i) (fun y _ => (hb i).1.isSmoothAt y) (fun y hy => ?_)
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hiε)
  have hy' := interior_subset hy
  have h4 : ‖P.toFun (A + b i) y‖ ≤ P.bound := enorm_le_coe.1 (P.enorm_le y (hA.add (hb i)))
  have h6 : ‖formBracket (A y) (b i y)‖ ≤ 32 * α * ‖b i y‖ :=
    (PropertyP.norm_formBracket_le _ _).trans (by
      rw [mul_assoc]
      gcongr
      exact hα y hy')
  have h7 : ‖(1 / 2 : ℝ) • formBracket (b i y) (b i y)‖ ≤ 16 * ‖b i y‖ ^ 2 := by
    rw [norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
    linarith [PropertyP.norm_formBracket_le (b i y) (b i y)]
  rw [sum_deriv_eq (hi y hy')]
  refine (norm_sub_le _ _).trans ((add_le_add (hη y hy') ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h6 h7)) h4))).trans ?_)
  have hr : 0 ≤ ‖b i y‖ := norm_nonneg _
  have hα0 : (0 : ℝ) ≤ α := α.2
  have hη0 : (0 : ℝ) ≤ η := η.2
  have hP0 : (0 : ℝ) ≤ P.bound := P.bound.2
  nlinarith [mul_nonneg hα0 hr, mul_nonneg hα0 (sq_nonneg ‖b i y‖), mul_nonneg hη0 hr,
    mul_nonneg hη0 (sq_nonneg ‖b i y‖), mul_nonneg hP0 hr, mul_nonneg hP0 (sq_nonneg ‖b i y‖)]

omit [SigmaCompactSpace M] in
/-- Bounded functions on a compact set. -/
private theorem exists_eLpNorm_le_of_le {K : Set M} (hK : IsCompact K) (Λ : ℝ≥0) : ∃ C : ℝ≥0,
    ∀ f : M → ℝ≥0∞, (∀ x ∈ K, f x ≤ Λ) → eLpNorm f 2 (T.volume.restrict K) ≤ C := by
  have := isFiniteMeasure_restrict.2 (hK.measure_ne_top (μ := T.volume))
  have h := (memLp_const_enorm (μ := T.volume.restrict K) (p := 2) (c := (Λ : ℝ≥0∞)) (by simp)).2.ne
  exact ⟨_, fun f hf => (eLpNorm_mono_enorm_ae (ae_restrict_of_forall_mem hK.measurableSet
    hf)).trans_eq (ENNReal.coe_toNNReal h).symm⟩

/-- The derivatives of the differences are bounded on compact sets. -/
private theorem exists_eventually_orderSize_le (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (hh : F.values.IsSmooth h) (hb : ∀ i, F.IsConnection (b i))
    (h4 : Tendsto (fun i => eLpNorm (b i) 4 T.volume) l (𝓝 0))
    (heq : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ x ∈ K, F.deformation A (b i) x +
      (1 / 2 : ℝ) • formBracket (b i x) (b i x) + P.toFun (A + b i) x = h x) (m : ℕ) {K : Set M}
    (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K, F.forms.orderSize m (b i) x ≤ C := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have h1 {K : Set M} (hK : IsCompact K) : ∀ᶠ i in l, ∀ x ∈ K, ‖b i x‖ₑ ≤ 1 :=
    (eventually_norm_le hA hh hb h4 heq hK one_pos).mono fun i hi x hx => by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hi x hx)
  refine F.isParallelSymbol_valueSymbol.exists_eventually_orderSize_le isDiracSymbol_valueSymbol
    (fun i => (hb i).1) (fun K hK => ?_) (fun m ih K hK => ?_) m hK
  · obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_le (T := T) hK 1
    exact ⟨C, (h1 hK).mono fun i hi => (eLpNorm_enorm (b i)).symm.trans_le (hC _ hi)⟩
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  obtain ⟨S, hS, hP⟩ := P.exists_eLpNorm_orderSize_le hE hK m
  obtain ⟨α, hα⟩ := hA.1.exists_orderSize_le_of_isCompact hS m
  obtain ⟨α', hα'⟩ := exists_eLpNorm_le_of_le (T := T) hS α
  obtain ⟨η, hη⟩ := hh.exists_orderSize_le_of_isCompact hK m
  obtain ⟨η', hη'⟩ := exists_eLpNorm_le_of_le (T := T) hK η
  obtain ⟨B, hB⟩ := ih (K' ∪ S) (hK'.union hS)
  obtain ⟨D₁, hD₁⟩ := F.forms.exists_orderSize_field_le (F' := F.values)
    (Y := fun x => formBracket (A x))
    (fun u hu => F.isParallelPairing_formBracket.isSmooth hA.1 hu) hK m
  have hβ := F.isParallelPairing_formBracket.const_smul (1 / 2)
  obtain ⟨D₂, hD₂⟩ := hβ.exists_eLpNorm_orderSize_le hE hK hK' hKK m (1 + B)
  obtain ⟨D₃, hD₃⟩ := hP (α' + B)
  refine ⟨η' + (D₁ * B + (D₂ + D₃)), ?_⟩
  filter_upwards [h1 hK, hB, heq K' hK'] with i h1 h2 h3
  have e1 {S' : Set M} (hS' : S' ⊆ K' ∪ S) :
      eLpNorm (F.forms.orderSize m (b i)) 2 (T.volume.restrict S') ≤ B :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hS' le_rfl)).trans h2
  have s0 := (hb i).1
  have s1 := F.isParallelPairing_formBracket.isSmooth hA.1 s0
  have s2 := hβ.isSmooth s0 s0
  have s3 := P.isSmooth (hA.add (hb i))
  set f₁ := fun x => formBracket.toLinearMap₁₂ (A x) (b i x)
  set f₂ := fun x => ((1 / 2 : ℝ) • formBracket.toLinearMap₁₂) (b i x) (b i x)
  -- the bounds of the terms
  have t1 : eLpNorm (F.values.orderSize m f₁) 2 (T.volume.restrict K) ≤ D₁ * B :=
    (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := D₁) (ae_restrict_of_forall_mem
      hK.measurableSet fun x hx => hD₁ (b i) s0 x hx) 2).trans (mul_le_mul' le_rfl
        (e1 ((hKK.trans interior_subset).trans subset_union_left)))
  have t2 : eLpNorm (F.values.orderSize m f₂) 2 (T.volume.restrict K) ≤ D₂ :=
    hD₂ _ s0 (fun x hx => (h1 x hx).trans (by simp)) ((e1 subset_union_left).trans (by simp))
  have t3 : eLpNorm (F.values.orderSize m (P.toFun (A + b i))) 2 (T.volume.restrict K) ≤ D₃ := by
    refine hD₃ _ (hA.add (hb i)) ((eLpNorm_mono_enorm fun x =>
      MetricBundle.orderSize_add_le m hA.1 s0 x).trans
        ((eLpNorm_add_le (MetricBundle.measurable_orderSize m hA.1).aestronglyMeasurable
          (MetricBundle.measurable_orderSize m s0).aestronglyMeasurable one_le_two).trans ?_))
    rw [ENNReal.coe_add]
    exact add_le_add (hα' _ hα) (e1 subset_union_right)
  have s4 := s2.add s3
  have s5 := s1.add s4
  have h4 (x : M) (hx : x ∈ K) : F.values.orderSize m
      (fun x => ∑ k, valueSymbol ℍ[ℝ] k (F.forms.deriv k (b i) x)) x ≤ F.values.orderSize m h x +
        (F.values.orderSize m f₁ x + (F.values.orderSize m f₂ x +
          F.values.orderSize m (P.toFun (A + b i)) x)) := by
    rw [MetricBundle.orderSize_congr_of_eventuallyEq (g := fun x => h x + (-1 : ℝ) •
      (f₁ x + (f₂ x + P.toFun (A + b i) x))) m (eventually_of_mem
        (mem_interior_iff_mem_nhds.1 (hKK hx)) fun y hy => ?_)]
    · refine (MetricBundle.orderSize_add_le m hh (s5.const_smul (-1)) x).trans
        (add_le_add le_rfl ?_)
      rw [MetricBundle.orderSize_const_smul m s5, enorm_neg, enorm_one, one_mul]
      exact (MetricBundle.orderSize_add_le m s1 s4 x).trans
        (add_le_add le_rfl (MetricBundle.orderSize_add_le m s2 s3 x))
    · show _ = h y + (-1 : ℝ) • (f₁ y + (f₂ y + P.toFun (A + b i) y))
      rw [sum_deriv_eq (h3 y hy), neg_one_smul, ← sub_eq_add_neg, ← add_assoc]
      rfl
  have q {f : M → FormSpace} (hf : F.values.IsSmooth f) :=
    (MetricBundle.measurable_orderSize m hf).aestronglyMeasurable (μ := T.volume.restrict K)
  refine (eLpNorm_mono_enorm_ae (ae_restrict_of_forall_mem hK.measurableSet h4)).trans
    ((eLpNorm_add_le (q hh) ((q s1).add ((q s2).add (q s3))) one_le_two).trans ?_)
  push_cast
  exact add_le_add (hη' _ hη) ((eLpNorm_add_le (q s1) ((q s2).add (q s3)) one_le_two).trans
    (add_le_add t1 ((eLpNorm_add_le (q s2) (q s3) one_le_two).trans (add_le_add t2 t3))))

/-- **Solutions which converge in `L⁴`**, in the slice of the limit, converge with all
derivatives. -/
theorem isSmoothLimit_zero (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (hh : F.values.IsSmooth h) (hb : ∀ i, F.IsConnection (b i))
    (h4 : Tendsto (fun i => eLpNorm (b i) 4 T.volume) l (𝓝 0))
    (heq : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ x ∈ K, F.deformation A (b i) x +
      (1 / 2 : ℝ) • formBracket (b i x) (b i x) + P.toFun (A + b i) x = h x) :
    F.forms.IsSmoothLimit l b 0 := fun K hK m ε hε => mem_iff_ultrafilter.2 fun g hg => by
  have h4 := h4.mono_left hg
  have heq (K) (hK : IsCompact K) := (heq K hK).filter_mono hg
  obtain ⟨v, hv, hlim⟩ := MetricBundle.exists_isSmoothLimit (l := g) (fun i => (hb i).1)
    fun m K hK => exists_eventually_orderSize_le hE hA hh hb h4 heq m hK
  obtain rfl : v = 0 := funext fun x => by
    refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (norm_nonneg _))
    obtain ⟨i, h1, h2⟩ := ((eventually_norm_le hA hh hb h4 heq (isCompact_singleton (x := x))
      (half_pos hδ)).and (hlim _ (isCompact_singleton (x := x)) 0 (ENNReal.ofReal (δ / 2))
        (ENNReal.ofReal_pos.2 (half_pos hδ)))).exists
    have h3 := h2 x rfl
    rw [MetricBundle.orderSize_zero, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (half_pos hδ).le,
      Pi.sub_apply] at h3
    linarith [h1 x rfl, norm_le_insert (b i x) (v x)]
  exact hlim K hK m ε hε

end Perturbation

end FurtherProofs.InstantonKnot

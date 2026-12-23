/-
Regular solutions are isolated modulo the group.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Charts

/-!
# Isolated classes of solutions

If the linearised equation for a fixed time is an isomorphism at each solution of the time `a`, then
the classes of these solutions are isolated.  By compactness they are finite in number.

## Main results

* `Invariance.IsZeroChart.eventually_exists_smul_eq`: isolated classes.
* `Invariance.exists_finset_representatives`: finitely many classes.
-/

open Set Filter Topology
open scoped ENNReal

namespace FurtherProofs.PropertyP.Invariance

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G S : Type*} [Group G]
  [MulAction G S] [PseudoEMetricSpace S] {σ : S → S → ℝ≥0∞} {j : E →L[ℝ] H} {D : S → S → ℝ × H}
  {τ : S → ℝ} (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y)

include hτ

/-- **Regular solutions are isolated** modulo the group. -/
theorem IsZeroChart.eventually_exists_smul_eq (hτD : ∀ z y, (D z y).1 = τ y - τ z) {z : S}
    {U : Set (ℝ × E)} {Ψ : ℝ × E → F} {χ : ℝ × E → S} (h : IsZeroChart G σ j D z U Ψ χ)
    (hz : (fderiv ℝ Ψ 0 ∘L .inr ℝ ℝ E).IsInvertible) :
    ∀ᶠ y in 𝓝 z, τ y = τ z → ∃ g : G, g • z = y := by
  have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ 0) 0 :=
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds h.zero_mem)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (Ψ ∘ ContinuousLinearMap.inr ℝ ℝ E) (fderiv ℝ Ψ 0 ∘L .inr ℝ ℝ E) 0 :=
    HasFDerivAt.comp 0 h1 (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
  obtain ⟨T, hT⟩ := hz
  have h3 : ∀ᶠ x in 𝓝 (0 : E), Ψ (0, x) = 0 → x = 0 := by
    have h4 := h2.eventually_ne (c := 0) ⟨_, by
      rw [← hT]
      exact T.antilipschitz⟩
    filter_upwards [eventually_nhdsWithin_iff.1 h4] with x hx h0
    by_contra h5
    exact hx h5 h0
  have h4 : {x : ℝ × E | x ∈ U ∧ (Ψ (0, x.2) = 0 → x.2 = 0)} ∈ 𝓝 0 :=
    inter_mem (h.isOpen.mem_nhds h.zero_mem) (continuous_snd.tendsto (0 : ℝ × E) h3)
  filter_upwards [h.absorbing _ h4] with y ⟨⟨s, x⟩, ⟨hxU, hx⟩, hx0, g, hg⟩ hy
  have h5 := h.fst_eq _ hxU hx0
  rw [hτD, ← hτ g, hg, hy, sub_self] at h5
  obtain rfl : 0 = s := h5
  obtain rfl : x = 0 := hx hx0
  exact ⟨g, by rw [← h.centre]; exact hg⟩

/-- **The classes of regular solutions are finite in number.** -/
theorem exists_finset_representatives (hτc : Continuous τ) {a : ℝ}
    (hcompact : ∀ y : ℕ → S, (∀ n, τ (y n) = a) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hiso : ∀ z, τ z = a → ∀ᶠ y in 𝓝 z, τ y = τ z → ∃ g : G, g • z = y) :
    ∃ R : Finset S, (∀ r ∈ R, τ r = a) ∧ ∀ y, τ y = a → ∃! r, r ∈ R ∧ ∃ g : G, g • y = r := by
  classical
  let s : Setoid {y // τ y = a} :=
    ⟨fun y w => ∃ g : G, g • y.1 = w.1, fun y => ⟨1, one_smul _ _⟩,
      fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
      fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, by rw [mul_smul, hg, hg']⟩⟩
  have hfin : Finite (Quotient s) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let c := Infinite.natEmbedding (Quotient s)
    obtain ⟨z, φ, g, hφ, hz⟩ := hcompact (fun n => (c n).out.1) fun n => (c n).out.2
    have hza : τ z = a := by
      refine tendsto_nhds_unique ((hτc.tendsto z).comp hz) (tendsto_const_nhds.congr fun n => ?_)
      rw [Function.comp_apply, hτ, (c (φ n)).out.2]
    obtain ⟨n, hn⟩ := (hz.eventually (hiso z hza)).exists_forall_of_atTop
    have h1 : ∀ m, n ≤ m → ∃ g' : G, g' • z = (c (φ m)).out.1 := fun m hm => by
      obtain ⟨g', hg'⟩ := hn m hm (by rw [hτ, (c (φ m)).out.2, hza])
      exact ⟨(g m)⁻¹ * g', by rw [mul_smul, hg', inv_smul_smul]⟩
    obtain ⟨g₁, h₁⟩ := h1 n le_rfl
    obtain ⟨g₂, h₂⟩ := h1 (n + 1) n.le_succ
    have h3 : c (φ n) = c (φ (n + 1)) := Quotient.out_equiv_out.1
      ⟨g₂ * g₁⁻¹, by rw [mul_smul, ← h₁, inv_smul_smul, h₂]⟩
    exact (hφ n.lt_succ_self).ne (c.injective h3)
  have := Fintype.ofFinite (Quotient s)
  refine ⟨Finset.univ.image fun c : Quotient s => c.out.1, fun r hr => ?_, fun y hy => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
    exact c.out.2
  · obtain ⟨g, hg⟩ : s ⟨y, hy⟩ (⟦⟨y, hy⟩⟧ : Quotient s).out :=
      s.symm (Quotient.mk_out _)
    refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), g, hg⟩, ?_⟩
    rintro _ ⟨hr, g', hg'⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
    have h1 : (⟦⟨y, hy⟩⟧ : Quotient s) = c := by
      rw [← c.out_eq]
      exact Quotient.sound ⟨g', hg'⟩
    rw [h1]

end FurtherProofs.PropertyP.Invariance

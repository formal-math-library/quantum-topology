/-
Families with slice terms on the necks of a closed four-manifold are tame.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.NeckCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.TameFamily

/-!
# Tame families with slice terms on necks

Let a perturbation on a closed four-manifold be given by slice terms on necks, and let one gap serve
for all connections of small energy.  Then families whose equation is that of multiples of this
perturbation are tame, whatever the lengths of the necks are.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.HasNecks.isTameAt`: the theorem.
* `FurtherProofs.InstantonKnot.Perturbation.HasNecks.setIntegral_energyDensity_le`: the energy of
  solutions on pieces of the necks.
-/

open scoped Manifold ContDiff Topology Real
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- All connections have the same charge. -/
private theorem integral_chargeDensity_eq {A : M → FormSpace} (hA : F.IsConnection A) :
    ∫ x, F.chargeDensity A x ∂T.volume = ∫ x, F.chargeDensity 0 x ∂T.volume := by
  have hi {A : M → FormSpace} (hA : F.IsConnection A) : Integrable (F.chargeDensity A) T.volume :=
    (QuaternionBundle.continuous_chargeDensity hA).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h := (QuaternionBundle.integral_chargeDensity_sub_eq_zero F.isConnection_zero hA
    (.of_compactSpace _)).2
  rwa [integral_sub (hi hA) (hi F.isConnection_zero), sub_eq_zero] at h

omit [T2Space M] in
/-- The charge on a set bounds the energy. -/
private theorem setIntegral_energyDensity_le {P : Perturbation F} {A : M → FormSpace} {s b ε : ℝ}
    (hA : F.IsConnection A) (hs : s ∈ Icc (0 : ℝ) 1) (hε : ∀ x, ‖(s • P).equation A x‖ ≤ ε)
    (hb : ∀ x, ‖P.toFun A x‖ ≤ b) (U : Set M) : ∫ x in U, F.energyDensity A x ∂T.volume ≤
      (b + ε) ^ 2 * T.volume.real U + 2 * ∫ x in U, F.chargeDensity A x ∂T.volume := by
  have hi {f : M → ℝ} (hf : Continuous f) : IntegrableOn f U T.volume :=
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn
  have hc := QuaternionBundle.continuous_chargeDensity hA
  have h1 := setIntegral_mono (hi (QuaternionBundle.continuous_energyDensity hA))
    (hi (f := fun x => (b + ε) ^ 2 + 2 * F.chargeDensity A x) (by fun_prop))
    fun x => Perturbation.energyDensity_le hs (hε x) (hb x)
  rwa [integral_add (hi continuous_const) ((hi hc).const_mul 2), setIntegral_const, smul_eq_mul,
    integral_const_mul, mul_comm] at h1

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η : Type*} [Fintype η] {N : η → Type*}
  [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)] [∀ k, IsManifold J ∞ (N k)]
  [∀ k, T2Space (N k)] [∀ k, CompactSpace (N k)] [∀ k, MeasurableSpace (N k)]
  [∀ k, BorelSpace (N k)] {T' : ∀ k, MetricFrame J (N k) 3} {F' : ∀ k, QuaternionBundle (T' k)}
  {j : ∀ k, OpenPartialHomeomorph (ℝ × N k) M} {a b : η → ℝ} {P : Perturbation F}
  {S : ∀ k, SliceTerm (F' k)}

namespace Perturbation.HasNecks

variable (h : P.HasNecks j a b S) {σ : η → ℝ}
  (hσ : ∀ k X Y, (F' k).IsConnection X → (F' k).IsConnection Y →
    |(S k).function X - (S k).function Y| ≤ σ k) {β δ c : ℝ}
  (hβ : ∀ A, F.IsConnection A → ∀ x ∉ ⋃ k, (j k).target, ‖P.toFun A x‖ ≤ β)
  (hδ : β ^ 2 / 2 * T.volume.real (⋃ k, (j k).target)ᶜ + 2 * ∑ k, σ k < δ)
  (hc : ∀ A, F.IsConnection A → ∀ x, ‖P.toFun A x‖ ≤ c)
include h hσ hβ hδ hc

/-- **The energy of solutions on a piece of a neck.** -/
theorem setIntegral_energyDensity_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {A : M → FormSpace}
    (hA : F.IsConnection A) (hA0 : (s • P).equation A = 0) {k : η} {t t' : ℝ} (ht : a k < t)
    (htt' : t ≤ t') (ht' : t' < b k) :
    ∫ x in j k '' (Ioo t t' ×ˢ univ), F.energyDensity A x ∂T.volume ≤
      c ^ 2 * T.volume.real (j k '' (Ioo t t' ×ˢ univ)) +
        2 * (∫ x, F.chargeDensity 0 x ∂T.volume + δ) := by
  obtain ⟨ε, hε, -, h1⟩ := h.exists_neg_le_charge hσ hβ hδ
  have h2 := h1 k t t' ht htt' ht' s hs A hA fun x => by simpa [hA0] using hε.le
  have h3 := InstantonKnot.setIntegral_energyDensity_le hA hs (ε := 0) (fun x => by simp [hA0])
    (hc A hA) (j k '' (Ioo t t' ×ˢ univ))
  have h4 := integral_add_compl (μ := T.volume) ((j k).isOpen_image_of_subset_source
    (isOpen_Ioo.prod isOpen_univ) (h.source_eq k ▸ prod_mono_left
      (Ioo_subset_Ioo ht.le ht'.le))).measurableSet
    ((QuaternionBundle.continuous_chargeDensity hA).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  rw [integral_chargeDensity_eq hA] at h4
  rw [add_zero] at h3
  linarith

/-- **Families with slice terms on necks are tame**, if one gap serves for all connections of small
energy. -/
theorem isTameAt (hq : ∫ x, F.chargeDensity 0 x ∂T.volume + δ < 2 * π ^ 2) {e : ℝ}
    (he : c ^ 2 * T.volume.real univ + 2 * ∫ x, F.chargeDensity 0 x ∂T.volume < e)
    (hC : ∃ C, ∀ A, F.IsConnection A → ∫ x, F.energyDensity A x ∂T.volume ≤ e → F.HasGap A C)
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Q : Family F Λ} {l : Λ}
    (hQ : ∀ᶠ m in 𝓝 l, ∃ s ∈ Icc (0 : ℝ) 1, ∀ A, F.IsConnection A →
      (Q.problem fun _ _ => ()).equation (m, A) = (s • P).equation A) : Q.IsTameAt l := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨ε, hε, h1, -⟩ := h.exists_neg_le_charge hσ hβ hδ
  have h2 : Tendsto (fun t => (c + t) ^ 2 * T.volume.real univ +
      2 * ∫ x, F.chargeDensity 0 x ∂T.volume) (𝓝[>] 0) (𝓝 (c ^ 2 * T.volume.real univ +
        2 * ∫ x, F.chargeDensity 0 x ∂T.volume)) :=
    ((by fun_prop : Continuous fun t => (c + t) ^ 2 * T.volume.real univ +
      2 * ∫ x, F.chargeDensity 0 x ∂T.volume).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, h3⟩ := (eventually_mem_nhdsWithin.and (h2.eventually_le_const he)).exists
  refine ⟨⟨C, r, hr, hQ.mono fun m ⟨s, hs, hm⟩ A hA hAr => hC A hA (le_trans ?_ h3)⟩, δ, hq, ε, hε,
    _, hQ, fun x => (h1 x).imp fun V hV => ⟨hV.1, fun m ⟨s, hs, hm⟩ A hA hAε =>
      hV.2 s hs A hA fun x => hm A hA ▸ hAε x⟩⟩
  have h4 := InstantonKnot.setIntegral_energyDensity_le hA hs (fun x => hm A hA ▸ hAr x) (hc A hA)
    univ
  rwa [setIntegral_univ, setIntegral_univ, integral_chargeDensity_eq hA] at h4

end Perturbation.HasNecks

end FurtherProofs.InstantonKnot

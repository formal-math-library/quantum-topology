/-
Numbers of solutions which consist of several parts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic

/-!
# Solutions in parts

The regular solutions of one problem may be those of several others together.  Then the number of
solutions is a sum.

## Main definition

* `FurtherProofs.InstantonKnot.Problem.IsCounted P K σ`: the regular solutions in `K` have
  finitely many classes, with signs `σ`.

## Main result

* `FurtherProofs.InstantonKnot.Problem.count_eq_sum_count`: the sum.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

namespace FurtherProofs.InstantonKnot.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] {𝒯 : Theory T V D} [FiniteDimensional ℝ D] {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Finitely many solutions represent the regular solutions in `K`, and equivalent ones have the
same sign `σ`. -/
structure IsCounted (P : Problem 𝒯 Λ Φ) (K : Set (Λ × (M → V))) (σ : Λ × (M → V) → ℤ) : Prop where
  eq_of_isGaugeEquivalent : ∀ z ∈ P.solutions K, ∀ z' ∈ P.solutions K, z.1 = z'.1 →
    𝒯.IsGaugeEquivalent z.2 z'.2 → P.IsRegular z → P.IsRegular z' ∧ σ z = σ z'
  exists_finset : ∃ R : Finset (Λ × (M → V)), (∀ z ∈ R, z ∈ P.solutions K ∧ P.IsRegular z) ∧
    ∀ z ∈ P.solutions K, P.IsRegular z → ∃! r, r ∈ R ∧ r.1 = z.1 ∧ 𝒯.IsGaugeEquivalent r.2 z.2

/-- Finitely many classes of regular solutions can be counted. -/
theorem isCounted_of_finite {P : Problem 𝒯 Λ Φ} {K : Set (Λ × (M → V))} {σ : Λ × (M → V) → ℤ}
    (hσ : ∀ z ∈ P.solutions K, ∀ z' ∈ P.solutions K, z.1 = z'.1 → 𝒯.IsGaugeEquivalent z.2 z'.2 →
      P.IsRegular z → P.IsRegular z' ∧ σ z = σ z')
    (hf : Finite {c : Quotient (P.setoid K) // P.IsRegular c.out.1}) : P.IsCounted K σ := by
  classical
  have := Fintype.ofFinite {c : Quotient (P.setoid K) // P.IsRegular c.out.1}
  refine ⟨hσ, Finset.univ.image fun c : {c : Quotient (P.setoid K) // P.IsRegular c.out.1} =>
    c.1.out.1, fun z hz => ?_, fun z hz hr => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨c.1.out.2, c.2⟩
  · let c : Quotient (P.setoid K) := ⟦⟨z, hz⟩⟧
    obtain ⟨h1, h2⟩ : c.out.1.1 = z.1 ∧ 𝒯.IsGaugeEquivalent c.out.1.2 z.2 :=
      Quotient.mk_out (s := P.setoid K) _
    have h3 := (hσ z hz _ c.out.2 h1.symm (𝒯.equivalence.symm h2) hr).1
    refine ⟨c.out.1, ⟨Finset.mem_image.2 ⟨⟨c, h3⟩, Finset.mem_univ _, rfl⟩, h1, h2⟩, ?_⟩
    rintro _ ⟨hr', h4, h5⟩
    obtain ⟨⟨c', hc'⟩, -, rfl⟩ := Finset.mem_image.1 hr'
    exact congrArg (fun c : Quotient (P.setoid K) => c.out.1)
      (c'.out_eq.symm.trans (Quotient.sound (s := P.setoid K) ⟨h4, h5⟩))

/-- **The regular solutions of one problem are those of several others**, for parameters which are
given by those of the others.  Then the number of solutions is a sum. -/
theorem count_eq_sum_count {ι : Type*} [Fintype ι] {P : ι → Problem 𝒯 Λ Φ} {P' : Problem 𝒯 Λ' Φ'}
    {K : ι → Set (Λ × (M → V))} {K' : Set (Λ' × (M → V))} {σ : ι → Λ × (M → V) → ℤ}
    {σ' : Λ' × (M → V) → ℤ} (e : ι → Λ → Λ') (hσ : ∀ i, (P i).IsCounted (K i) (σ i))
    (h : ∀ i, ∀ z ∈ (P i).solutions (K i), (P i).IsRegular z → (e i z.1, z.2) ∈ P'.solutions K' ∧
      P'.IsRegular (e i z.1, z.2) ∧ σ' (e i z.1, z.2) = σ i z)
    (h' : ∀ z ∈ P'.solutions K', P'.IsRegular z → ∃ i l, e i l = z.1 ∧ (P i).IsRegular (l, z.2) ∧
      ∀ A, (z.1, A) ∈ P'.solutions K' → (l, A) ∈ (P i).solutions (K i))
    (he : ∀ i, ∀ z ∈ (P i).solutions (K i), (P i).IsRegular z → ∀ j, ∀ w ∈ (P j).solutions (K j),
      (P j).IsRegular w → e i z.1 = e j w.1 → i = j ∧ z.1 = w.1) :
    P'.count K' σ' = ∑ i, (P i).count (K i) (σ i) := by
  classical
  choose R hR hR' using fun i => (hσ i).exists_finset
  let φ (p : Σ _ : ι, Λ × (M → V)) : Λ' × (M → V) := (e p.1 p.2.1, p.2.2)
  have hφ : InjOn φ (Finset.univ.sigma R) := by
    rintro ⟨i, z⟩ hz ⟨j, w⟩ hw h1
    have hz := hR i z (Finset.mem_sigma.1 hz).2
    have hw := hR j w (Finset.mem_sigma.1 hw).2
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    obtain ⟨rfl, h4⟩ := he i z hz.1 hz.2 j w hw.1 hw.2 h2
    exact congrArg (Sigma.mk i) (Prod.ext h4 h3)
  rw [P'.count_eq_sum (R := (Finset.univ.sigma R).image φ), Finset.sum_image hφ, Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [(P i).count_eq_sum (hσ i).1 (hR i) (hR' i)]
    exact Finset.sum_congr rfl fun z hz => (h i z (hR i z hz).1 (hR i z hz).2).2.2
  · rintro ⟨_, A⟩ hz ⟨_, B⟩ hw rfl hAB hr
    obtain ⟨i, l, rfl, h1, h2⟩ := h' _ hz hr
    obtain ⟨h3, h4⟩ := (hσ i).1 _ (h2 A hz) _ (h2 B hw) rfl hAB h1
    have h5 := h i _ (h2 B hw) h3
    exact ⟨h5.2.1, (h i _ (h2 A hz) h1).2.2.trans (h4.trans h5.2.2.symm)⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    have hp := hR p.1 p.2 (Finset.mem_sigma.1 hp).2
    exact ⟨(h _ _ hp.1 hp.2).1, (h _ _ hp.1 hp.2).2.1⟩
  · rintro ⟨_, A⟩ hz hr
    obtain ⟨i, l, rfl, hwr, hA⟩ := h' _ hz hr
    have hw := hA A hz
    obtain ⟨r, ⟨hr₁, h1, h2⟩, h3⟩ := hR' i _ hw hwr
    refine ⟨φ ⟨i, r⟩, ⟨Finset.mem_image_of_mem _ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, hr₁⟩),
      congrArg (e i) h1, h2⟩, ?_⟩
    rintro _ ⟨hs, hs1, hs2⟩
    obtain ⟨⟨j, s⟩, hs', rfl⟩ := Finset.mem_image.1 hs
    replace hs' := (Finset.mem_sigma.1 hs').2
    obtain ⟨rfl, h4⟩ := he j s (hR j s hs').1 (hR j s hs').2 i _ hw hwr hs1
    rw [h3 s ⟨hs', h4, hs2⟩]

end FurtherProofs.InstantonKnot.Problem

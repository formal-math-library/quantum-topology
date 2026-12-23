/-
Solutions on two orbifolds which correspond to each other are counted alike.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Parts

/-!
# Corresponding solutions

The solutions of two problems over orbifolds may correspond to each other, in other parameters and
up to gauge transformations.  Then they are counted alike.

## Main result

* `FurtherProofs.Orbifold.Problem.IsCounted.of_equiv`
-/

open Set MeasureTheory

namespace FurtherProofs.Orbifold.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M']
  [MeasurableSpace M'] [BorelSpace M'] {T' : MetricFrame I' M' 4} {V' D' : Type*}
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup D'] [InnerProductSpace ℝ D']
  [FiniteDimensional ℝ D'] {𝒯' : Theory T' V' D'} {Λ Φ Λ' Φ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {P : Problem 𝒯 Λ Φ}
  {P' : Problem 𝒯' Λ' Φ'} {K : Set (Λ × (M → V))} {K' : Set (Λ' × (M' → V'))}
  {σ : Λ × (M → V) → ℤ}

/-- **Solutions which correspond** to those of another problem are counted alike. -/
theorem IsCounted.of_equiv (h : P.IsCounted K σ) (e : Λ' ≃ Λ) (f : (M' → V') ≃ (M → V))
    (hK : ∀ z, (e z.1, f z.2) ∈ P.solutions K ↔ z ∈ P'.solutions K')
    (hr : ∀ z ∈ P'.solutions K', P.IsRegular (e z.1, f z.2) ↔ P'.IsRegular z)
    (hf : ∀ {A B}, 𝒯'.IsField A → 𝒯'.IsField B →
      (𝒯.IsGaugeEquivalent (f A) (f B) ↔ 𝒯'.IsGaugeEquivalent A B)) :
    P'.IsCounted K' (fun z => σ (e z.1, f z.2)) ∧
      P'.count K' (fun z => σ (e z.1, f z.2)) = P.count K σ := by
  obtain ⟨R, hR, hR'⟩ := h.2
  let g : Λ' × (M' → V') ≃ Λ × (M → V) := e.prodCongr f
  have h1 : ∀ z ∈ P'.solutions K', ∀ w ∈ P'.solutions K', z.1 = w.1 →
      𝒯'.IsGaugeEquivalent z.2 w.2 → P'.IsRegular z →
        P'.IsRegular w ∧ σ (e z.1, f z.2) = σ (e w.1, f w.2) := fun z hz w hw h2 h3 h4 =>
    (h.1 _ ((hK z).2 hz) _ ((hK w).2 hw) (congrArg e h2) ((hf hz.1.isField hw.1.isField).2 h3)
      ((hr z hz).2 h4)).imp_left (hr w hw).1
  have h2 : ∀ z ∈ R.map g.symm.toEmbedding, z ∈ P'.solutions K' ∧ P'.IsRegular z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨h3, h4⟩ := hR w hw
    have h5 : (e (g.symm w).1, f (g.symm w).2) = w := g.apply_symm_apply w
    have h6 := (hK (g.symm w)).1 (h5.symm ▸ h3)
    exact ⟨h6, (hr _ h6).1 (h5.symm ▸ h4)⟩
  have h3 : ∀ z ∈ P'.solutions K', P'.IsRegular z →
      ∃! r, r ∈ R.map g.symm.toEmbedding ∧ r.1 = z.1 ∧ 𝒯'.IsGaugeEquivalent r.2 z.2 :=
    fun z hz hzr => by
      obtain ⟨r, ⟨h4, h5, h6⟩, h7⟩ := hR' _ ((hK z).2 hz) ((hr z hz).2 hzr)
      obtain ⟨r, rfl⟩ := g.surjective r
      have h8 : r ∈ R.map g.symm.toEmbedding := Finset.mem_map.2 ⟨_, h4, g.symm_apply_apply r⟩
      refine ⟨r, ⟨h8, e.injective h5, (hf (h2 r h8).1.1.isField hz.1.isField).1 h6⟩,
        fun s ⟨h9, h10, h11⟩ => g.injective (h7 _ ⟨?_, congrArg e h10,
          (hf (h2 s h9).1.1.isField hz.1.isField).2 h11⟩)⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 h9
      exact (g.apply_symm_apply s).symm ▸ hs
  refine ⟨⟨h1, _, h2, h3⟩, ?_⟩
  rw [P'.count_eq_sum h1 h2 h3, P.count_eq_sum h.1 hR hR', Finset.sum_map]
  exact Finset.sum_congr rfl fun w _ => congrArg σ (g.apply_symm_apply w)

end FurtherProofs.Orbifold.Problem

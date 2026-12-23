/-
Sections of line bundles over the fields of the Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Basic

/-!
# Sections over the space of fields

The fields on a four-manifold up to gauge transformations have complex line bundles, one for each
character of the gauge group.  Their sections are functions of the fields which gauge
transformations multiply by the character.  Functions of several sections that do not depend on a
common factor of modulus one are conditions on monopoles.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.IsSection S ψ F`: the function `F` of the fields is a
  section for the character `ψ`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.isCondition_of_isSection`: functions of sections.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

/-- Gauge transformations `g` multiply the function `F` of the fields by `ψ g`.  It depends only on
a compact part of the manifold and is of class `C²` on the variations of class `L²_1`. -/
structure IsSection (S : SpincBundle T) (ψ : (M → ℂ) → ℂ) (F : (M → PairSpace) → ℂ) : Prop where
  apply_gauge {v : M → PairSpace} {g : M → ℂ} : S.theory.IsField v → ContMDiff I 𝓘(ℝ, ℂ) ∞ g →
    (∀ x, ‖g x‖ = 1) → F (gauge T g v) = ψ g * F v
  exists_contDiff {v : M → PairSpace} : S.theory.IsField v → ∃ f : S.pairs.jets → ℂ,
    ContDiff ℝ 2 f ∧ ∀ (J : S.pairs.jets) (w : M → PairSpace), S.pairs.IsJet J.1 w →
      F (v + w) = f J
  exists_isCompact : ∃ K : Set M, IsCompact K ∧ ∀ v, S.theory.IsField v → ∀ ε > 0, ∃ δ > 0,
    ∀ v', S.theory.IsField v' → (∀ x ∈ K, ‖v' x - v x‖ < δ) → ‖F v' - F v‖ < ε

variable {S : SpincBundle T} {ψ : (M → ℂ) → ℂ}

/-- Products of sections. -/
theorem IsSection.mul {ψ' : (M → ℂ) → ℂ} {F G : (M → PairSpace) → ℂ} (hF : S.IsSection ψ F)
    (hG : S.IsSection ψ' G) : S.IsSection (fun g => ψ g * ψ' g) fun v => F v * G v where
  apply_gauge hv hg hg1 := by
    rw [hF.apply_gauge hv hg hg1, hG.apply_gauge hv hg hg1]
    ring
  exists_contDiff hv := by
    obtain ⟨f, hf, hfF⟩ := hF.exists_contDiff hv
    obtain ⟨g, hg, hgG⟩ := hG.exists_contDiff hv
    exact ⟨fun J => f J * g J, hf.mul hg, fun J w hJ => congrArg₂ _ (hfF J w hJ) (hgG J w hJ)⟩
  exists_isCompact := by
    obtain ⟨K, hK, h⟩ := hF.exists_isCompact
    obtain ⟨K', hK', h'⟩ := hG.exists_isCompact
    refine ⟨K ∪ K', hK.union hK', fun v hv ε hε => ?_⟩
    obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1
      (continuous_mul.continuousAt (x := (F v, G v))) ε hε
    obtain ⟨δ, hδ, h⟩ := h v hv η hη
    obtain ⟨δ', hδ', h'⟩ := h' v hv η hη
    refine ⟨min δ δ', lt_min hδ hδ', fun v' hv' hx => ?_⟩
    rw [← dist_eq_norm]
    refine h1 (x := (F v', G v')) (max_lt ?_ ?_)
    · exact (dist_eq_norm _ _).trans_lt (h v' hv' fun x hx' =>
        (hx x (.inl hx')).trans_le (min_le_left _ _))
    · exact (dist_eq_norm _ _).trans_lt (h' v' hv' fun x hx' =>
        (hx x (.inr hx')).trans_le (min_le_right _ _))

/-- Only the values of the character at gauge transformations matter. -/
theorem IsSection.congr {ψ' : (M → ℂ) → ℂ} {F : (M → PairSpace) → ℂ} (hF : S.IsSection ψ F)
    (h : ∀ g, ContMDiff I 𝓘(ℝ, ℂ) ∞ g → (∀ x, ‖g x‖ = 1) → ψ g = ψ' g) : S.IsSection ψ' F where
  apply_gauge hv hg hg1 := h _ hg hg1 ▸ hF.apply_gauge hv hg hg1
  exists_contDiff := hF.exists_contDiff
  exists_isCompact := hF.exists_isCompact

/-- **Functions of sections** which do not depend on a common factor of modulus one. -/
theorem isCondition_of_isSection {Λ Φ ι : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Fintype ι]
    (hψ : ∀ g, ContMDiff I 𝓘(ℝ, ℂ) ∞ g → (∀ x, ‖g x‖ = 1) → ‖ψ g‖ = 1)
    {F : ι → (M → PairSpace) → ℂ} (hF : ∀ i, S.IsSection ψ (F i)) {φ : Λ × (ι → ℂ) → Φ}
    (hφ : ContDiff ℝ ∞ φ) (h : ∀ c : ℂ, ‖c‖ = 1 → ∀ l w, φ (l, c • w) = φ (l, w)) :
    S.theory.IsCondition fun l v => φ (l, fun i => F i v) where
  eq_of_isGaugeEquivalent l hA := by
    rintro ⟨g, hg, hg1, rfl⟩
    refine (h (ψ g) (hψ g hg hg1) l _).symm.trans (congrArg (fun w => φ (l, w)) ?_)
    exact funext fun i => ((hF i).apply_gauge hA hg hg1).symm
  exists_contDiff hA := by
    choose f hf hfF using fun i => (hF i).exists_contDiff hA
    exact ⟨fun y => φ (y.1, fun i => f i y.2), (hφ.of_le ENat.LEInfty.out).comp
      (contDiff_fst.prodMk (contDiff_pi.2 fun i => (hf i).comp contDiff_snd)), fun l J w hJ =>
        congrArg (fun w => φ (l, w)) (funext fun i => hfF i J w hJ)⟩
  exists_isCompact := by
    choose K hK h using fun i => (hF i).exists_isCompact
    refine ⟨⋃ i, K i, isCompact_iUnion hK, fun l A hA ε hε => ?_⟩
    obtain ⟨η, hη, hφ'⟩ := Metric.continuousAt_iff.1
      (hφ.continuous.continuousAt (x := (l, fun i => F i A))) ε hε
    choose δ hδ h using fun i => h i A hA η hη
    obtain ⟨d, hd, hdδ⟩ : ∃ d > 0, ∀ i, d ≤ δ i := by
      cases isEmpty_or_nonempty ι
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun i _ => hδ i,
          fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    refine ⟨min d η, lt_min hd hη, fun l' A' hA' hl hx => ?_⟩
    rw [← dist_eq_norm]
    refine hφ' (max_lt ?_ ((dist_pi_lt_iff hη).2 fun i => ?_))
    · exact (dist_eq_norm l' l).trans_lt (hl.trans_le (min_le_right _ _))
    · exact (dist_eq_norm (F i A') (F i A)).trans_lt (h i A' hA' fun x hx' =>
        (hx x (mem_iUnion_of_mem i hx')).trans_le ((min_le_left _ _).trans (hdδ i)))

end FurtherProofs.MonopoleKnot.SpincBundle

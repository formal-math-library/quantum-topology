/-
Spin-c structures on a union and pairs of monopoles on its parts.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.UnionParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.TwistedPairs

/-!
# Matched pairs on twisted unions

Two parts of a four-manifold are joined on necks.  If one part is twisted by gauge transformations
of the slices, the spin-c structure on the union changes.  A pair of monopoles on the parts which is
matched after one twist is matched after another one if and only if the structures on the unions are
isomorphic.

## Main result

* `FurtherProofs.MonopoleKnot.HasNecks.isMatchedBy_iff`: **a matched pair determines the union**.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {L R M : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) R]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ R]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4} {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {K : Type*} {Z : K → FramedSlice} {ε ε' : K → ℝ} {e : ∀ k, (Z k).EndOf T₁ (ε k)}
  {e' : ∀ k, (Z k).EndOf T₂ (ε' k)} {j : OpenPartialHomeomorph L M} {j' : OpenPartialHomeomorph R M}
  {r : ℝ} {N : ∀ k, (Z k).Datum} {κ κ' : Type*} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum}
  {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}

/-- **A matched pair determines the union.** -/
theorem HasNecks.isMatchedBy_iff [Finite K] [T2Space L] [T2Space R] (h : HasNecks e e' T j j' r)
    {S₁ : SpincStructure T₁} {S₂ S₂' S₂'' : SpincStructure T₂}
    {W₁ : S₁.bundle.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₁) (Sum.elim ε ε₁)}
    {W₂ : S₂.bundle.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₂) (Sum.elim ε' ε₂)}
    {W₂' : S₂'.bundle.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₂) (Sum.elim ε' ε₂)}
    {W₂'' : S₂''.bundle.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₂) (Sum.elim ε' ε₂)}
    (hW₁ : ∀ k p, 0 < ε k * p.1 → W₁.map (.inl k) p = (e k).map (p.1 + ε k, p.2))
    (hW₂ : ∀ k p, 0 < ε' k * p.1 → W₂.map (.inl k) p = (e' k).map (p.1 + ε' k, p.2))
    (hW₂' : ∀ k p, 0 < Sum.elim ε' ε₂ k * p.1 → W₂'.map k p = W₂.map k p)
    (hW₂'' : ∀ k p, 0 < Sum.elim ε' ε₂ k * p.1 → W₂''.map k p = W₂.map k p)
    {f f' : R → ℂ} (hf : S₂.bundle.IsIso S₂'.bundle (.refl R) f)
    (hf' : S₂.bundle.IsIso S₂''.bundle (.refl R) f')
    {v v' : ∀ k, (Sum.elim (fun k => (N k).toSliceDatum) N₂ k).Slice → ℂ}
    (hv : ∀ k t y, 1 ≤ Sum.elim ε' ε₂ k * t → f (W₂.map k (t, y)) = v k y)
    (hv' : ∀ k t y, 1 ≤ Sum.elim ε' ε₂ k * t → f' (W₂.map k (t, y)) = v' k y)
    (hvg : ∀ k, v (.inl k) ∈ gaugeGroup (Z k).Slice)
    (hvg' : ∀ k, v' (.inl k) ∈ gaugeGroup (Z k).Slice)
    {S S' : SpincStructure T} (hS : S.bundle.IsUnionOf S₁.bundle S₂'.bundle j j')
    (hS' : S'.bundle.IsUnionOf S₁.bundle S₂''.bundle j j')
    {c : ∀ k, (N₁ k).CriticalClass} {c' : ∀ k, (N₂ k).CriticalClass} {a : L → PairSpace}
    {b : R → PairSpace} (hab : IsMatchedBy W₁ W₂ (fun k => v (.inl k)) c c' a b) :
    IsMatchedBy W₁ W₂ (fun k => v' (.inl k)) c c' a b ↔
      ∃ g, S.bundle.IsIso S'.bundle (.refl M) g := by
  have hε (k : K) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, h.sign_mul_self, one_mul]
  have hε' (k : K) (t : ℝ) : ε' k * (ε' k * t) = t := by
    rw [← mul_assoc, show ε' k * ε' k = 1 from W₂.sign_mul_self (.inl k), one_mul]
  constructor
  · intro hab'
    obtain ⟨g, g', ⟨hg, hg1⟩, ⟨hg', hg1'⟩, t₀, ht₀⟩ := hab.exists_gauge hab' hvg hvg'
    have he {S₀ : SpincStructure T₂}
        {W : S₀.bundle.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₂) (Sum.elim ε' ε₂)}
        (hW : ∀ k p, 0 < Sum.elim ε' ε₂ k * p.1 → W.map k p = W₂.map k p) (k : K) :
        S₀.bundle.IsExactAt (N k) (e' k) :=
      SpincBundle.isExactAt_of_map_eq (W.isIdentification_plus (.inl k))
        (W.isIdentification_minus (.inl k)) (W.sign_mul_self (.inl k)) fun p hp =>
          ⟨(W.mem_source_map (.inl k) p).2 hp, (hW (.inl k) p hp).trans (hW₂ k p hp)⟩
    have hw : S₂''.bundle.IsIso S₂'.bundle (.refl R) fun x => g' x * ((f' x)⁻¹ * f x) :=
      ((hf'.symm.trans hf).mul (fun x _ => hg' x) fun x _ => hg1' x).mono
        (fun x _ => ⟨trivial, trivial⟩) fun _ _ => rfl
    obtain ⟨q, hq⟩ := h.exists_isIso_refl_of_isUnionOf (he hW₂'') (he hW₂') hS' hS hg hg1 hw
      fun k => by
      have h0 : 0 < max t₀ 1 := one_pos.trans_le (le_max_right t₀ 1)
      have h1 (y : (Z k).Slice) := hW₁ k (ε k * max t₀ 1, y) (h0.trans_eq (hε k _).symm)
      have h2 (y : (Z k).Slice) := hW₂ k (ε' k * max t₀ 1, y) (h0.trans_eq (hε' k _).symm)
      refine ⟨max t₀ 1 + 1, by linarith, fun y => ?_⟩
      rw [mul_add_one, mul_add_one, ← h1, ← h2]
      have h3 := ht₀ k (max t₀ 1) y (le_max_left _ _)
      have h4 := hv (.inl k) (ε' k * max t₀ 1) y ((le_max_right t₀ 1).trans_eq (hε' k _).symm)
      have h5 := hv' (.inl k) (ε' k * max t₀ 1) y ((le_max_right t₀ 1).trans_eq (hε' k _).symm)
      have h6 : v' (.inl k) y ≠ 0 := norm_ne_zero_iff.1 (((hvg' k).2 y).trans_ne one_ne_zero)
      rw [h4, h5, mul_left_comm, ← h3, inv_mul_cancel_left₀ h6]
    exact ⟨_, hq.symm⟩
  · rintro ⟨g, hg⟩
    obtain ⟨u, w, q, q₁, q₂, hu, hw, h1, h2, h3, h4⟩ := h.exists_isIso_parts hW₁
      (fun k p hp => (hW₂' (.inl k) p hp).trans (hW₂ k p hp))
      (fun k p hp => (hW₂'' k p hp).trans (hW₂' k p hp).symm)
      (MetricFrame.isIdentification_refl_iff.2 ((MetricFrame.isIdentification_refl_iff.1
        S₂'.isIdentification).trans (MetricFrame.isIdentification_refl_iff.1
          S₂''.isIdentification).symm)) hS hS' hg
    have h5 : S₂.bundle.IsIso S₂''.bundle (.refl R) fun x => f x * w x :=
      (hf.trans hw).mono (fun x _ => ⟨trivial, trivial⟩) fun _ _ => rfl
    refine hab.twist hvg hvg' (g := fun x => 1 / u x) (g' := fun x => f' x / (f x * w x))
      (p := Sum.rec (fun k y => 1 / q k y) fun k y => 1 / q₁ k y)
      (p' := Sum.rec (fun k y => v' (.inl k) y / (v (.inl k) y * q k y))
        fun k y => v' (.inr k) y / (v (.inr k) y * q₂ k y))
      (fun x => (SpincBundle.IsIso.of_isIdentification
        (MetricBundle.isIdentification_refl _)).contMDiffAt_div hu (mem_univ x)) (fun x => ?_) ?_
      (fun x => hf'.contMDiffAt_div h5 (mem_univ x)) (fun x => ?_) ?_ fun k y => ?_
    · rw [norm_div, norm_one, hu.norm_eq_one x (mem_univ x), div_one]
    · rintro (k | k) t y ht
      exacts [congrArg (1 / ·) (h1 k t y ht), congrArg (1 / ·) (h3 k t y ht)]
    · rw [norm_div, hf'.norm_eq_one x (mem_univ x), h5.norm_eq_one x (mem_univ x), div_one]
    · rintro (k | k) t y ht
      · have h6 := h2 k t y ht
        rw [hW₂' (.inl k) (t, y) (one_pos.trans_le ht)] at h6
        exact congrArg₂ (· / ·) (hv' _ t y ht) (congrArg₂ (· * ·) (hv _ t y ht) h6)
      · have h6 := h4 k t y ht
        rw [hW₂' (.inr k) (t, y) (one_pos.trans_le ht)] at h6
        exact congrArg₂ (· / ·) (hv' _ t y ht) (congrArg₂ (· * ·) (hv _ t y ht) h6)
    · have h6 : v (.inl k) y ≠ 0 := norm_ne_zero_iff.1 (((hvg k).2 y).trans_ne one_ne_zero)
      show 1 / q k y * v' (.inl k) y = v (.inl k) y * (v' (.inl k) y / (v (.inl k) y * q k y))
      rw [mul_div_assoc', mul_div_mul_left _ _ h6, one_div_mul_eq_div]

end FurtherProofs.MonopoleKnot

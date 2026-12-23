/-
Two diagrams with the same curves replaced by aligned ones with the same classes.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Mirror
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Blend
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Basic
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.CommonBottom
import Canon.Lemmas.Sutured.GeneratorSpinc.SameHeight

/-!
# Aligning diagrams with the same curves

Two balanced diagrams with the same surface and circles get heights that agree near `R₋` and
near `R₊`, by the common bottom of the two fields and of the reversed ones, and then the field
of the second is made that of the first near the annuli.  Neither step moves a trajectory through
a crossing, so the classes of the generators stay.

## Main results

* `FarFloer.Sutured.exists_aligned`: the aligned diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open _root_.Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Two diagrams have heights that agree near both ends and keep their zero levels. -/
theorem exists_common_heights (D D' : BalancedDiagram γ) :
    ∃ (F F' : M → ℝ) (c : ℝ), IsGradientLike γ D.field F D.lowerZero D.upperZero ∧
      IsGradientLike γ D'.field F' D'.lowerZero D'.upperZero ∧
      range D.inclusion = {q | q ∈ (𝓡∂ 3).interior M ∧ F q = 0} ∧
      range D'.inclusion = {q | q ∈ (𝓡∂ 3).interior M ∧ F' q = 0} ∧
      -1 < c ∧ c < 0 ∧
      ((∀ i, c < F (D.lowerZero i)) ∧ ∀ i, c < F' (D'.lowerZero i)) ∧
      ((∀ j, F (D.upperZero j) < -c) ∧ ∀ j, F' (D'.upperZero j) < -c) ∧
      (∀ q, F q ≤ c ∨ F' q ≤ c → F' q = F q) ∧
      ∀ q, -c ≤ F q ∨ -c ≤ F' q → F' q = F q := by
  obtain ⟨g, g', c₁, hg, hg', hc₁, hc₁0, hga, hga', hgg, hgs, hge, hgs', hge'⟩ :=
    D.isGradientLike.exists_common_bottom D'.isGradientLike D.tori_eq_empty
  have hγ := γ.isReversal_reversed
  obtain ⟨k, k', c₂, hk, hk', hc₂, hc₂0, hka, hka', hkk, hks, hke, hks', hke'⟩ :=
    (hg.reversal hγ).exists_common_bottom (hg'.reversal hγ) (hγ.tori_eq.trans D.tori_eq_empty)
  have hF : IsGradientLike γ D.field (fun q => -k q) D.lowerZero D.upperZero := by
    simpa only [neg_neg] using hk.reversal hγ.symm
  have hF' : IsGradientLike γ D'.field (fun q => -k' q) D'.lowerZero D'.upperZero := by
    simpa only [neg_neg] using hk'.reversal hγ.symm
  -- where the new heights are not positive they are the middle ones
  have hlow : ∀ {g k : M → ℝ}, (∀ q, k q < 0 ↔ -g q < 0) → (∀ q, 0 ≤ -g q → k q = -g q) →
      ∀ q, -k q ≤ 0 → g q ≤ 0 ∧ -k q = g q := by
    intro g k hs he q hq
    have h1 : g q ≤ 0 := by
      by_contra h
      linarith [(hs q).2 (by linarith)]
    exact ⟨h1, by rw [he q (by linarith), neg_neg]⟩
  have hzero : ∀ {f g k : M → ℝ}, (∀ q, g q < 0 ↔ f q < 0) → (∀ q, 0 ≤ f q → g q = f q) →
      (∀ q, k q < 0 ↔ -g q < 0) → (∀ q, 0 ≤ -g q → k q = -g q) →
      ∀ q, -k q = 0 ↔ f q = 0 := by
    intro f g k hs he hs' he' q
    constructor <;> intro h
    · obtain ⟨-, h2⟩ := hlow hs' he' q h.le
      have h3 : 0 ≤ f q := not_lt.1 fun h3 => by linarith [(hs q).2 h3]
      linarith [he q h3]
    · have h2 := he q h.ge
      rw [he' q (by linarith), neg_neg, h2, h]
  refine ⟨fun q => -k q, fun q => -k' q, min c₁ c₂, hF, hF', ?_, ?_, lt_min hc₁ hc₂,
    (min_le_left _ _).trans_lt hc₁0, ⟨fun i => ?_, fun i => ?_⟩, ⟨fun j => ?_, fun j => ?_⟩,
    fun q hq => ?_, fun q hq => ?_⟩
  · rw [D.range_inclusion]
    exact Set.ext fun q => and_congr_right fun _ => (hzero hgs hge hks hke q).symm
  · rw [D'.range_inclusion]
    exact Set.ext fun q => and_congr_right fun _ => (hzero hgs' hge' hks' hke' q).symm
  · show min c₁ c₂ < -k _
    rw [(hlow hks hke _ (hF.2.2.2.2.1 i).2.le).2]
    exact (min_le_left _ _).trans_lt (hga i)
  · show min c₁ c₂ < -k' _
    rw [(hlow hks' hke' _ (hF'.2.2.2.2.1 i).2.le).2]
    exact (min_le_left _ _).trans_lt (hga' i)
  · exact neg_lt_neg ((min_le_right _ _).trans_lt (hka j))
  · exact neg_lt_neg ((min_le_right _ _).trans_lt (hka' j))
  · have hm : min c₁ c₂ ≤ c₁ := min_le_left _ _
    rcases hq with hq | hq
    · obtain ⟨h1, h2⟩ := hlow hks hke q (by linarith)
      have h3 := hgg q (Or.inl (by linarith))
      show -k' q = -k q
      rw [h2, hke' q (by linarith), neg_neg, h3]
    · obtain ⟨h1, h2⟩ := hlow hks' hke' q (by linarith)
      have h3 := hgg q (Or.inr (by linarith))
      show -k' q = -k q
      rw [h2, hke q (by linarith), neg_neg, h3]
  · have hm : min c₁ c₂ ≤ c₂ := min_le_right _ _
    exact congrArg Neg.neg (hkk q (hq.imp (fun h => by linarith) fun h => by linarith))

/-- **Alignment.**  Two diagrams with the same curves give the classes of two aligned ones. -/
theorem exists_aligned {D D' : BalancedDiagram γ} (h : D.SameCurves D') :
    ∃ (E E' : BalancedDiagram γ) (c : ℝ), E.IsAligned E' c ∧
      (∀ P s, D.HasClassAt P s ↔ E.HasClassAt P s) ∧
      ∀ P s, D'.HasClassAt P s ↔ E'.HasClassAt P s := by
  obtain ⟨F, F', c, hF, hF', hr, hr', hc1, hc, hlo, hup, hbot, htop⟩ := exists_common_heights D D'
  have hband : ∀ q, c ≤ F q → F q ≤ -c → c ≤ F' q ∧ F' q ≤ -c := fun q h1 h2 => by
    constructor <;> by_contra h3
    · linarith [hbot q (Or.inr (le_of_not_ge h3))]
    · linarith [htop q (Or.inr (le_of_not_ge h3))]
  obtain ⟨u, hu, hW, hu0, hlow, hupp, htraj⟩ :=
    hF.exists_blend hF' D.tori_eq_empty hc1 hc hlo.2 hup.2 hband
  let E : BalancedDiagram γ := { D with height := F, isGradientLike := hF, range_inclusion := hr }
  let E₁ : BalancedDiagram γ :=
    { D' with height := F', isGradientLike := hF', range_inclusion := hr' }
  have hpos : ∀ z, IsPositiveFrame o (D'.inclusion z)
      ![u (D'.inclusion z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D'.inclusion z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D'.inclusion z Complex.I] := by
    intro z
    obtain ⟨hzi, hz0⟩ := hr'.subset (mem_range_self z)
    have hker : ∀ x : ℂ, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F' (D'.inclusion z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D'.inclusion z x)) = 0 := fun x => by
      have h1 := mfderiv_comp z ((hF'.2.1 _).mdifferentiableAt (by simp))
        ((D'.contMDiff z).mdifferentiableAt (by simp))
      rw [show F' ∘ D'.inclusion = fun _ => (0 : ℝ) from
        funext fun y => (hr'.subset (mem_range_self y)).2, mfderiv_const] at h1
      exact (congrArg (fun L => L x) h1).symm
    have hne : ∀ {v : ∀ q : M, TangentSpace (𝓡∂ 3) q},
        IsGradientLike γ v F' D'.lowerZero D'.upperZero → v (D'.inclusion z) ≠ 0 := by
      intro v hv h0
      rcases (hv.2.2.2.1 _).1 h0 with ⟨i, hi⟩ | ⟨j, hj⟩
      · have := (hv.2.2.2.2.1 i).2; rw [hi, hz0] at this; exact this.false
      · have := (hv.2.2.2.2.2.1 j).2; rw [hj, hz0] at this; exact this.false
    exact (D'.positive z).replace_first (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F' (D'.inclusion z))
      (hker 1) (hker Complex.I) (hF'.mfderiv_pos (hne hF') (by rw [hz0]; norm_num))
      (hu.mfderiv_pos (hne hu) (by rw [hz0]; norm_num))
  let E' : BalancedDiagram γ :=
    { E₁ with
      field := u
      isGradientLike := hu
      positive := hpos
      range_lower := fun i => by
        refine (D'.range_lower i).trans ?_
        rw [hr']
        exact Set.ext fun q =>
          and_assoc.trans ((Set.ext_iff.1 (hlow i).symm q).trans and_assoc.symm)
      range_upper := fun j => by
        refine (D'.range_upper j).trans ?_
        rw [hr']
        exact Set.ext fun q => (and_assoc.trans mem_ascendingTrace_neg.symm).trans
          ((Set.ext_iff.1 (hupp j).symm q).trans (mem_ascendingTrace_neg.trans and_assoc.symm)) }
  obtain ⟨W, hWo, hWK, hWu⟩ := hW
  -- a class of the second diagram is one of the changed diagram
  have hfwd : ∀ (x : D'.Generator) (s : γ.Spinc),
      D'.IsGeneratorSpinc x s → E'.IsGeneratorSpinc x s := by
    intro x s hs
    have hs₁ : E₁.IsGeneratorSpinc x s := hs
    obtain ⟨p, B, r, hp, hB, hd, hr, -⟩ := id hs₁
    obtain ⟨σ, τ, hσ, hτ, -⟩ := E₁.exists_perm_mem_circles hp
    refine E₁.isGeneratorSpinc_of_same_height (E := E') rfl rfl hu0 hp hB hd hr hp
      (c' := r) (fun k => ⟨?_, (hr k).2.1, (hr k).2.2⟩) hs₁
    obtain ⟨r', hr'', hr0, hbot', htop', -, -, hmono⟩ := E₁.exists_trajectory (hσ k) (hτ k)
    obtain rfl := E₁.trajectory_unique (hr k).1 hr'' ((hr k).2.1.trans hr0.symm)
    have hgc := hF'.2.1.continuous
    refine htraj (r k) (hr k).1 fun t => ⟨?_, ?_⟩
    · exact (hlo.2 _).le.trans (hmono.monotone.le_of_tendsto ((hgc.tendsto _).comp hbot') t)
    · exact (hmono.monotone.ge_of_tendsto ((hgc.tendsto _).comp htop') t).trans (hup.2 _).le
  refine ⟨E, E', c, ⟨⟨h.range_inclusion, h.lower, h.upper⟩, hc1, hc, hlo, hup, hbot, htop,
    ⟨W, hWo, hWK, hWu⟩⟩, fun P s => Iff.rfl, fun P s => ?_⟩
  constructor
  · rintro ⟨x, p, hp, hP, hs⟩
    exact ⟨x, p, hp, hP, hfwd x s hs⟩
  · rintro ⟨x, p, hp, hP, hs⟩
    obtain ⟨s₀, hs₀, -⟩ := D'.existsUnique_isGeneratorSpinc x
    obtain rfl := (E'.existsUnique_isGeneratorSpinc x).unique (hfwd x s₀ hs₀) hs
    exact ⟨x, p, hp, hP, hs₀⟩

end FarFloer.Sutured

end

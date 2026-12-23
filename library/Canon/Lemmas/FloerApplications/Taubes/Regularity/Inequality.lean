/-
The equation of the curves near a holomorphic curve with a transverse frame.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndBounds
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Functions
import Canon.Lemmas.FloerApplications.Taubes.Regularity.LocalInequality
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The inequality for nearby curves

Let two curves near a holomorphic curve with a transverse frame be nearly holomorphic, for two
structures near that of the curve.  Then the difference of the two motions nearly satisfies the
linearised equation, uniformly on the punctured surface.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.exists_isBoundedFrameAt`: bounds in finitely many charts.
* `FarFloer.Taubes.IsTransverseFrame.exists_family`: the inequality.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {k : ℕ} {τ : Fin k → v.Domain → ℝ × Space}
  {E : TangentBundle (𝓡 3) M → M}

/-- In finitely many charts the bounds hold at the points of the set `s`. -/
private def HasFrameBounds (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : EndomorphismField (𝓡 3) M) (v : Parametrisation M) (e : v.Domain → ℝ × Space)
    (X : v.Domain → ℂ) (τ : Fin k → v.Domain → ℝ × Space) (s : Set v.Domain) : Prop :=
  ∃ δ > 0, ∃ (C : ℝ) (S : Set (M × Set Space)), S.Finite ∧
    (∀ i ∈ S, IsCompact i.2 ∧ i.2 ⊆ (extChartAt (𝓡 3) i.1).target) ∧ ∀ z ∈ s, z ∈ immersedPart v →
      ∃ i ∈ S, IsBoundedFrameAt α J i.1 i.2 v e X τ C (heightWeight v δ z) z

/-- **Bounds for a curve with a transverse frame** in finitely many charts. -/
theorem IsTransverseFrame.exists_isBoundedFrameAt [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hv : IsTransverseFrame α J.1 v σ l e X T A) (hτ : IsCriticalFamily α J.1 v e X τ) :
    ∃ δ > 0, ∃ (C : ℝ) (S : Set (M × Set Space)), S.Finite ∧
      (∀ i ∈ S, IsCompact i.2 ∧ i.2 ⊆ (extChartAt (𝓡 3) i.1).target) ∧ ∀ z ∈ immersedPart v,
        ∃ i ∈ S, IsBoundedFrameAt α J.1 i.1 i.2 v e X τ C (heightWeight v δ z) z := by
  have := hv.isCurve.1
  suffices h : HasFrameBounds α J.1 v e X τ univ by
    obtain ⟨δ, hδ, C, S, hS, hSK, h⟩ := h
    exact ⟨δ, hδ, C, S, hS, hSK, fun z hz => h z (mem_univ z) hz⟩
  refine isCompact_univ.induction_on ?_ ?_ ?_ fun z₀ _ => ?_
  · exact ⟨1, one_pos, 0, ∅, finite_empty, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro s t hst ⟨δ, hδ, C, S, hS, hSK, h⟩
    exact ⟨δ, hδ, C, S, hS, hSK, fun z hz => h z (hst hz)⟩
  · rintro s t ⟨δ, hδ, C, S, hS, hSK, h⟩ ⟨δ', hδ', C', S', hS', hSK', h'⟩
    have hm {i : M × Set Space} {D d : ℝ} {z : v.Domain} (hD : D ≤ max C C') (hd : min δ δ' ≤ d)
        (h : IsBoundedFrameAt α J.1 i.1 i.2 v e X τ D (heightWeight v d z) z) :
        IsBoundedFrameAt α J.1 i.1 i.2 v e X τ (max C C') (heightWeight v (min δ δ') z) z := by
      refine h.mono hD (mul_le_mul hD (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (((norm_nonneg _).trans h.isBoundedAt.norm_le).trans hD))
      have := mul_le_mul_of_nonneg_right hd (abs_nonneg (v.map z).1)
      linarith
    refine ⟨min δ δ', lt_min hδ hδ', max C C', S ∪ S', hS.union hS', ?_, ?_⟩
    · rintro i (hi | hi)
      exacts [hSK i hi, hSK' i hi]
    · rintro z (hz | hz) hzi
      · obtain ⟨i, hi, h⟩ := h z hz hzi
        exact ⟨i, .inl hi, hm (le_max_left _ _) (min_le_left _ _) h⟩
      · obtain ⟨i, hi, h⟩ := h' z hz hzi
        exact ⟨i, .inr hi, hm (le_max_right _ _) (min_le_right _ _) h⟩
  · rw [nhdsWithin_univ]
    by_cases hz₀ : z₀ ∈ v.interior
    · obtain ⟨K, C, hK, hKt, h⟩ := hv.exists_eventually_isBoundedFrameAt hα J.2 hτ hz₀ 1
      exact ⟨_, h, 1, one_pos, C, {((v.map z₀).2, K)}, finite_singleton _,
        fun _ h => h ▸ ⟨hK, hKt⟩, fun z hz hzi => ⟨_, rfl, hz hzi⟩⟩
    · obtain ⟨δ, hδ, C, S, hS, hSK, h⟩ := hv.exists_isBoundedFrameAt_end hα hn J.2
        hτ.tsupport_subset (not_not.1 hz₀)
      exact ⟨_, eventually_nhdsWithin_iff.1 h, δ, hδ, C, S, hS, hSK,
        fun z hz hzi => hz fun h => hz₀ (h ▸ hzi.1)⟩

/-- **The inequality for two curves near a given one**, and structures near those of a family. -/
theorem IsTransverseFrame.exists_family [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hv : IsTransverseFrame α J.1 v σ l e X T A) (hτ : IsCriticalFamily α J.1 v e X τ) {q : ℕ}
    {B : Fin q → EndomorphismField (𝓡 3) M} (hB : ∀ i, IsStructureField α (B i)) :
    ∃ δ₁ > 0, ∀ δ₀ ∈ Icc 0 δ₁, ∃ C : ℝ, ∀ ε > 0, ∃ δ > 0,
      ∃ U : Set {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}, IsOpen U ∧ J ∈ U ∧
        ∀ J₁ ∈ U, ∃ (r : ℝ) (γ : EuclideanSpace ℝ (Fin q) →
          {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}), 0 < r ∧ γ 0 = J₁ ∧
          ContinuousOn γ (ball 0 r) ∧ ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, ∀ η > 0,
            ∀ᶠ J' in 𝓝 (γ x), ∀ᶠ J'' in 𝓝 (γ y), ∀ (h' h'' : v.Domain → ℂ)
              (κ' κ'' : EuclideanSpace ℝ (Fin k)) (b : ℝ),
              IsSmallFunction α J.1 v (δ • heightWeight v δ₀) h' → ‖κ'‖ ≤ δ →
              IsSmallFunction α J.1 v (δ • heightWeight v δ₀) h'' → ‖κ''‖ ≤ δ →
              IsNearlyHolomorphic α J'.1 (moved E v (motion α J.1 v e τ h' κ')) X
                (b • heightWeight v δ₀) →
              IsNearlyHolomorphic α J''.1 (moved E v (motion α J.1 v e τ h'' κ'')) X
                (b • heightWeight v δ₀) →
              ∀ z ∈ immersedPart v, ‖surfaceOperator v X T (h'' - h') z +
                ∑ i, (κ'' - κ') i • sectionVariation α J.1 v e X (τ i) z +
                ∑ i, (y - x) i • structureVariation α J.1 v e X (B i) z‖ ≤
                  ε * jetSize X (h'' - h') z +
                    (ε * (‖κ'' - κ'‖ + ‖y - x‖) + η + C * b) * heightWeight v δ₀ z := by
  obtain ⟨δ₁, hδ₁, C, S, hS, hSK, hf⟩ := hv.exists_isBoundedFrameAt hα hn hτ
  have := hS.to_subtype
  refine ⟨δ₁, hδ₁, fun δ₀ hδ₀ => ?_⟩
  choose K' C' hK' hK't hC' h using fun i : S => hv.exists_forall_norm_variation_le hα hE
    hτ.isSmoothAlong hB (hSK i.1 i.2).1 (hSK i.1 i.2).2 (max C 0)
  obtain ⟨C₁, hC₁⟩ := (finite_range C').bddAbove
  set C₂ := max C₁ 1
  have hC₂ : 1 ≤ C₂ := le_max_right _ _
  have hC'₂ (i : S) : C' i ≤ C₂ := (hC₁ (mem_range_self i)).trans (le_max_left _ _)
  refine ⟨C₂, fun ε hε => ?_⟩
  choose δ hδ U hU h using fun i => h i (ε / 2) (half_pos hε)
  have hε' : 0 < ε / (2 * C₂) := by positivity
  choose r hr hc using fun i : S =>
    exists_forall_norm_chartEndomorphism_sub_le hB J (hK' i) (hK't i) hε'
  obtain ⟨δ', hδ', hδ'δ⟩ : ∃ δ' > 0, ∀ i, δ' ≤ δ i := by
    obtain ⟨δ', h1, h2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_all.2 fun i => nhdsWithin_le_nhds (Iio_mem_nhds (hδ i)))).exists
    exact ⟨δ', h1, fun i => (h2 i).le⟩
  have hU' : {J₁ | ∀ i : S, J₁ ∈ U i ∧ ∀ y ∈ K' i, ‖chartEndomorphism J₁.1 i.1.1 y -
      chartEndomorphism J.1 i.1.1 y‖ ≤ r i / 2} ∈ 𝓝 J :=
    eventually_all.2 fun i => Eventually.and (hU i) ((eventually_norm_chartEndomorphism_sub_le J
      (hK' i) (hK't i) (half_pos (hr i))).mono fun J₁ h y hy => (h y hy).1)
  refine ⟨δ', hδ', _, isOpen_interior, mem_interior_iff_mem_nhds.2 hU', fun J₁ hJ₁ => ?_⟩
  obtain ⟨Γ, hΓ, hΓe⟩ := exists_conjugated hB
  have hγ : Continuous fun x => Γ (x, J₁) := hΓ.comp (by fun_prop)
  have hγ0 : Γ (0, J₁) = J₁ := by
    refine Subtype.ext (funext fun z => (hΓe 0 J₁ z).trans ?_)
    have h0 : ∑ i, (0 : EuclideanSpace ℝ (Fin q)) i • (show Space →L[ℝ] Space from B i z) = 0 :=
      Finset.sum_eq_zero fun i _ => zero_smul ℝ (show Space →L[ℝ] Space from B i z)
    rw [h0, neg_zero, NormedSpace.exp_zero]
    rfl
  obtain ⟨r', hr', hr'γ⟩ := Metric.mem_nhds_iff.1 (((hγ.continuousAt (x := 0)).eventually_mem
    (isOpen_interior.mem_nhds (hγ0 ▸ hJ₁))).and (eventually_all.2 fun i =>
      ball_mem_nhds 0 (hr i)))
  refine ⟨r', fun x => Γ (x, J₁), hr', hγ0, hγ.continuousOn, fun x hx y hy η hη => ?_⟩
  have hη' : 0 < η / (2 * C₂) := by positivity
  have hn {x : EuclideanSpace ℝ (Fin q)} (hx : x ∈ ball 0 r') : ∀ᶠ J' in 𝓝 (Γ (x, J₁)),
      ∀ i : S, J' ∈ U i ∧ ∀ y ∈ K' i, ‖chartEndomorphism J'.1 i.1.1 y -
        chartEndomorphism (Γ (x, J₁)).1 i.1.1 y‖ ≤ η / (2 * C₂) := by
    filter_upwards [isOpen_interior.mem_nhds (hr'γ hx).1, eventually_all.2 fun i =>
      eventually_norm_chartEndomorphism_sub_le (Γ (x, J₁)) (hK' i) (hK't i) hη'] with J' h1 h2 i
    exact ⟨(interior_subset h1 i).1, fun y hy => (h2 i y hy).1⟩
  filter_upwards [hn hx] with J' hJ'
  filter_upwards [hn hy] with J'' hJ'' h' h'' κ' κ'' b hh' hκ' hh'' hκ'' hw' hw'' z hz
  obtain ⟨i, hi, hf⟩ := hf z hz
  obtain ⟨i, rfl⟩ : ∃ i' : S, i'.1 = i := ⟨⟨i, hi⟩, rfl⟩
  -- the weights
  have hg : 0 < heightWeight v δ₀ z := Real.exp_pos _
  have hg1 : heightWeight v δ₀ z ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hδ₀.1 (abs_nonneg (v.map z).1)
    linarith)
  have hgg : heightWeight v δ₁ z ≤ heightWeight v δ₀ z := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right hδ₀.2 (abs_nonneg (v.map z).1)
    linarith)
  have hf' := hf.mono (C' := max C 0) (g' := heightWeight v δ₀ z) (le_max_left _ _)
    ((mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hgg (le_max_right _ _)))
  have hs {h : v.Domain → ℂ} (hh : IsSmallFunction α J.1 v (δ' • heightWeight v δ₀) h) :
      IsSmallFunction α J.1 v (δ i • heightWeight v δ₀) h :=
    hh.mono fun z _ => mul_le_mul_of_nonneg_right (hδ'δ i) (Real.exp_pos _).le
  have hθ (w : Space) (hw : w ∈ K' i) : ‖chartEndomorphism J''.1 i.1.1 w -
      chartEndomorphism J'.1 i.1.1 w - ∑ j, (y - x) j • chartCommutator J.1 (B j) i.1.1 w‖ ≤
        ε / (2 * C₂) * ‖y - x‖ + η / C₂ := by
    have h1 := hc i J₁.1 (Γ (x, J₁)).1 (Γ (y, J₁)).1 x ((hr'γ hx).2 i) y ((hr'γ hy).2 i)
      (fun z => hΓe x J₁ z) (fun z => hΓe y J₁ z) w hw
      (((interior_subset hJ₁ i).2 w hw).trans_lt (half_lt_self (hr i)))
    have h2 := (hJ' i).2 w hw
    rw [norm_sub_rev] at h2
    have h3 := norm_add₃_le (a := chartEndomorphism J''.1 i.1.1 w -
      chartEndomorphism (Γ (y, J₁)).1 i.1.1 w) (b := chartEndomorphism (Γ (x, J₁)).1 i.1.1 w -
        chartEndomorphism J'.1 i.1.1 w) (c := chartEndomorphism (Γ (y, J₁)).1 i.1.1 w -
          chartEndomorphism (Γ (x, J₁)).1 i.1.1 w - ∑ j, (y - x) j •
            chartCommutator J.1 (B j) i.1.1 w)
    rw [show η / C₂ = η / (2 * C₂) + η / (2 * C₂) by field_simp; norm_num]
    refine le_trans (le_of_eq (congrArg norm (by abel))) (h3.trans ?_)
    have h4 := add_le_add (add_le_add ((hJ'' i).2 w hw) h2) h1
    refine h4.trans_eq (add_comm _ _)
  obtain ⟨hb, h1⟩ := h i J' (hJ' i).1 J'' (hJ'' i).1 (y - x) (ε / (2 * C₂) * ‖y - x‖ + η / C₂)
    (by positivity) hθ (heightWeight v δ₀) h' h'' κ' κ'' b (hs hh') (hκ'.trans (hδ'δ i))
      (hs hh'') (hκ''.trans (hδ'δ i)) hw' hw'' z hz hg hg1 hf'
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC'₂ i)
    (show 0 ≤ ε / (2 * C₂) * ‖y - x‖ + η / C₂ + b by positivity)) hg.le
  have h3 : C₂ * (ε / (2 * C₂) * ‖y - x‖ + η / C₂ + b) = ε / 2 * ‖y - x‖ + η + C₂ * b := by
    field_simp
  rw [h3] at h2
  have h4 : 0 ≤ jetSize X (h'' - h') z := by unfold jetSize; positivity
  have h5 : 0 ≤ ε * ‖κ'' - κ'‖ * heightWeight v δ₀ z := by positivity
  have h6 := mul_nonneg hε.le h4
  linarith

end FarFloer.Taubes

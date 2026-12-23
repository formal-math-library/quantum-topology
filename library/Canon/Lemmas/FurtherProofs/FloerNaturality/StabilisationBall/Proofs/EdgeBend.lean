/-
A stabilisation whose ball is flat, in a chart onto space.
-/
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.PlacedSummand
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.BendIsotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.FlatChart

/-!
# Stabilisations with a flat ball

Let the surfaces of a diagram and of a stabilisation of it be horizontal outside the unit ball of
a chart which meets the old surface in the disc at which the sum is formed.  Then in a chart onto
space inside the given one the side under the diagram is a half space, and the side under the
stabilisation is a half space outside a ball whose surface has a cap of genus one.

## Main results

* `FurtherProofs.StabilisationBall.exists_isFreeSplitting_sides`: the function of a diagram.
* `FurtherProofs.StabilisationBall.exists_isGenusChart_of_flatBall`.
-/

noncomputable section

open Set Metric Filter Function Topology FloerAnalysis HeegaardFloer WaldhausenSphere
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold}

/-- The handlebodies of a diagram are the sides of a free splitting. -/
theorem exists_isFreeSplitting_sides (D : AnalyticDiagram X.orientation) :
    ∃ k : X.carrier → ℝ, IsFreeSplitting k ∧ (∀ x, x ∈ D.lowerBody ↔ k x ≤ 0) ∧
      (∀ x, x ∈ D.upperBody ↔ 0 ≤ k x) ∧ (∀ x, x ∈ interior D.lowerBody ↔ k x < 0) ∧
      ∀ x, x ∈ range D.inclusion ↔ k x = 0 := by
  have hD := D.isDiagram.complexStructure
  have hs := Grid.isSmoothHeegaardSplitting_of_isEmbedding hD.isHeegaardSplitting hD.contMDiff
    hD.isEmbedding hD.injective_mfderiv hD.range_eq
  obtain ⟨k, hk, -, h₁, h₂⟩ := exists_isFreeSplitting (M := X.toClosed) hs
  have hl : ∀ x, x ∈ D.lowerBody ↔ -k x ≤ 0 := fun x => by
    rw [← h₁, mem_ofPred_eq, Left.neg_nonpos_iff]
  have hu : ∀ x, x ∈ D.upperBody ↔ 0 ≤ -k x := fun x => by
    rw [← h₂, mem_ofPred_eq, Left.nonneg_neg_iff]
  refine ⟨fun x => -k x, hk.neg, hl, hu, fun x => ?_, fun x => ?_⟩
  · rw [MOV.interior_fst_eq hD.isHeegaardSplitting, mem_compl_iff, hu, not_le]
  · rw [hD.range_eq, mem_inter_iff, hl, hu, ← le_antisymm_iff]

variable {D D' : AnalyticDiagram X.orientation}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
  {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
  {c : OpenPartialHomeomorph X.carrier Space} {k k' : X.carrier → ℝ}

/-- **The chart of a stabilisation with a flat ball.**  A chart onto space which contains the ball
shows the new side as a torus with a hole. -/
theorem exists_isGenusChart_of_flatBall (hp : K.IsPlacedBy ε D' J' h)
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier) (hb : closedBall 0 1 ⊆ c.target)
    (hk : IsHorizontalOutside c k) (hk' : IsHorizontalOutside c k')
    (hz : ∀ x, x ∈ range D.inclusion ↔ k x = 0) (hz' : ∀ x, x ∈ range D'.inclusion ↔ k' x = 0)
    (hdim : (fun z => D.inclusion (K.chart.symm z)) '' closedBall 0 1 =
      {x | x ∈ c.source ∧ ‖c x‖ ≤ 1 ∧ k x = 0})
    (hdn : ∀ z ∈ closedBall (0 : ℂ) 1, ‖c (D.inclusion (K.chart.symm z))‖ = 1 ↔ ‖z‖ = 1)
    (hsame : ∀ x, ¬(x ∈ c.source ∧ ‖c x‖ ≤ 1) → (k' x < 0 ↔ k x < 0) ∧ (k' x = 0 ↔ k x = 0)) :
    ∃ (ψ : OpenPartialHomeomorph X.carrier Space) (κ : Space → ℝ), IsGenusChart ψ κ k k' ∧
      ψ.source ⊆ c.source ∧ ∀ x ∈ c.source, ‖c x‖ ≤ 1 → x ∈ ψ.source := by
  have hT := Surface.IsOfType.compactSpace K.isOfType
  have hD := D.isDiagram.complexStructure
  have hε1 : ε.1 < 1 := by linarith [ε.2.2]
  obtain ⟨e, he, hei, heim, hcirc⟩ := exists_newPart hp
  set A := (K.torusChart.symm '' ball 0 ε.1)ᶜ
  have hdisc : ∀ x, D.inclusion x ∈ (fun z => D.inclusion (K.chart.symm z)) '' closedBall 0 1 ↔
      x ∈ K.chart.symm '' closedBall 0 1 := fun x => by
    rw [← image_image (g := D.inclusion), hD.isEmbedding.injective.mem_set_image]
  -- the zeros of the new function in the ball
  have heim' : e '' A = {x | x ∈ c.source ∧ ‖c x‖ ≤ 1 ∧ k' x = 0} := by
    rw [heim]
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      have h1 := (hz' x).1 hx
      by_contra hn
      have h2 : ¬(x ∈ c.source ∧ ‖c x‖ ≤ 1) := fun h2 => hn ⟨h2.1, h2.2, h1⟩
      obtain ⟨y, rfl⟩ := (hz x).2 ((hsame x h2).2.1 h1)
      refine hx' ⟨y, fun hy => h2 ?_, rfl⟩
      have h3 := (hdisc y).2 hy
      rw [hdim] at h3
      exact ⟨h3.1, h3.2.1⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(hz' x).2 h3, ?_⟩
      rintro ⟨y, hy, rfl⟩
      refine hy ((hdisc y).1 ?_)
      rw [hdim]
      exact ⟨h1, h2, (hz _).1 (mem_range_self y)⟩
  have hen : ∀ t ∉ K.torusChart.symm '' ball 0 ε.1,
      ‖c (e t)‖ = 1 ↔ t ∈ K.torusChart.symm '' closedBall 0 ε.1 := by
    intro t ht
    have hunit : ∀ ζ : ℂ, ‖ζ‖ = ε → ‖(ε.1 : ℂ) / ζ‖ = 1 := fun ζ hζ => by
      rw [norm_div, hζ, Complex.norm_real, Real.norm_of_nonneg ε.2.1.le, div_self ε.2.1.ne']
    constructor
    · intro h1
      have h2 : e t ∈ {x | x ∈ c.source ∧ ‖c x‖ ≤ 1 ∧ k' x = 0} := heim' ▸ mem_image_of_mem e ht
      have h3 : k (e t) = 0 := by
        rw [hk.eq_zero_iff _ h2.1 h1.ge, ← hk'.eq_zero_iff _ h2.1 h1.ge]
        exact h2.2.2
      obtain ⟨z, hz1, hze⟩ : e t ∈ (fun z => D.inclusion (K.chart.symm z)) '' closedBall 0 1 := by
        rw [hdim]
        exact ⟨h2.1, h2.2.1, h3⟩
      simp only at hze
      have hzn : ‖z‖ = 1 := (hdn z hz1).1 (by rw [hze, h1])
      have hz0 : z ≠ 0 := norm_pos_iff.1 (hzn ▸ one_pos)
      have hε0 : (ε.1 : ℂ) ≠ 0 := by exact_mod_cast ε.2.1.ne'
      have hζ : ‖(ε.1 : ℂ) / z‖ = ε := by
        rw [norm_div, hzn, Complex.norm_real, Real.norm_of_nonneg ε.2.1.le, div_one]
      have hζb : (ε.1 : ℂ) / z ∈ closedBall (0 : ℂ) ε.1 := mem_closedBall_zero_iff.2 hζ.le
      have h4 := hcirc _ hζ
      rw [div_div_cancel₀ hε0, hze] at h4
      have h5 : K.torusChart.symm (ε.1 / z) ∈ A := by
        rintro ⟨u, hu, huz⟩
        have hsub := (closedBall_subset_closedBall hε1.le).trans K.closedBall_subset_torusChart
        rw [K.torusChart.symm.injOn (hsub (ball_subset_closedBall hu)) (hsub hζb) huz,
          mem_ball_zero_iff, hζ] at hu
        exact lt_irrefl _ hu
      exact ⟨_, hζb, hei h5 ht h4⟩
    · rintro ⟨ζ, hζ, rfl⟩
      have hζ' : ‖ζ‖ = ε := (mem_closedBall_zero_iff.1 hζ).antisymm
        (not_lt.1 fun hlt => ht ⟨ζ, mem_ball_zero_iff.2 hlt, rfl⟩)
      rw [hcirc ζ hζ']
      exact (hdn _ (mem_closedBall_zero_iff.2 (hunit ζ hζ').le)).2 (hunit ζ hζ')
  obtain ⟨ψ, κ, R, hψ, ht, hsub, hin, hκ, hs, ⟨F⟩⟩ := exists_flatChart hc hb hk hk'
    (d := fun z => D.inclusion (K.chart.symm z))
    (hD.contMDiff.continuous.comp_continuousOn (K.chart.continuousOn_symm.mono K.closedBall_subset))
    (fun z hz1 z' hz2 heq => K.chart.symm.injOn (K.closedBall_subset hz1) (K.closedBall_subset hz2)
      (hD.isEmbedding.injective heq)) hdim hdn K.closedBall_subset_torusChart ε.2.1 hε1 he hei heim'
      hen
  have hneg : ∀ {a b : ℝ}, (0 < a ↔ 0 < b) → (a = 0 ↔ b = 0) → (a < 0 ↔ b < 0) :=
      fun {a b} h1 h2 => by
    rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm, h2, eq_comm (a := b)]
  exact ⟨ψ, κ, ⟨hψ, ht, ⟨R, hκ⟩, Surface.IsOfType.of_homeomorph K.isOfType F,
    fun x hx => hneg (hs x hx).1.1 (hs x hx).1.2,
    fun x hx => ⟨hneg (hs x hx).2.1 (hs x hx).2.2, (hs x hx).2.1⟩,
    fun x hx => (hsame x fun h1 => hx (hin x h1.1 h1.2)).1⟩, hsub, hin⟩

end FurtherProofs.StabilisationBall

end

/-
Consecutive regular discs of index one between two straight subsets can be glued.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.PairGluable
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.RegularDisc

/-!
# Gluing two discs

Two consecutive holomorphic discs between common points of two straight subsets are small sections
of two chart families that agree near the common point.  When both are regular of index one they
can be glued: near the broken disc the discs of the juxtaposed class form one half line of orbits.

## Main results

* `SeidelSmith.IsStraightPair.exists_joinedChart`: the chart families.
* `SeidelSmith.IsStraightPair.isGluable`: gluing.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.GLUA
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y z : X} {u v : C(closedBall (0 : ℂ) 1, X)}

namespace IsStraightPair

variable (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
include hT hJ

/-- A disc between common points is smooth up to the boundary and has exponential ends. -/
theorem smooth_of_isDiscBetween (hu : IsDiscBetween Tα Tβ J x y u) :
    IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y :=
  hT.smooth_disc hJ hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk

/-- **Joined chart families.**  Two consecutive discs are sections of two joined chart families, of
at most a quarter of the radius. -/
theorem exists_joinedChart [T2Space X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hu : IsDiscBetween Tα Tβ J x y u) (hv : IsDiscBetween Tα Tβ J y z v) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R,
      GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      (∃ ξ : StripSections d p, IsSectionOf Φ₁ ρ ξ u ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
      ∃ ξ : StripSections d p, IsSectionOf Φ₂ ρ ξ v ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4 := by
  obtain ⟨husm, huends⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨hvsm, hvends⟩ := hT.smooth_of_isDiscBetween hJ hv
  obtain ⟨e, he, hye, hy0, heflat⟩ := hT.exists_chart y hu.right_mem
  obtain ⟨T, hTs, hTinj, hT₀, hT₁⟩ := exists_rotation d
  obtain ⟨huy, hux⟩ := stripForm_limits hu.isWhitneyDisk
  obtain ⟨hvz, hvy⟩ := stripForm_limits hv.isWhitneyDisk
  obtain ⟨F₁, O₁, S₁, hF₁, heq₁⟩ := hT.exists_discCoordinates hu.left_mem
    (TR.contMDiffOn_stripForm_of_smooth husm) (StripDisc.stripForm_mem_of_zero hu.isWhitneyDisk)
    (StripDisc.stripForm_mem_of_one hu.isWhitneyDisk) huy hux he ⟨hye, hy0⟩ heflat hTs hTinj hT₀ hT₁
  have hr : ∀ q ∈ strip, (q.1, -q.2) ∈ strip := fun q hq => ⟨hq.1, mem_univ _⟩
  obtain ⟨F₂, O₂, S₂, hF₂, heq₂⟩ := hT.exists_discCoordinates hv.right_mem
    (g := fun q => stripForm v (q.1, -q.2))
    ((TR.contMDiffOn_stripForm_of_smooth hvsm).comp
      (contDiff_fst.prodMk contDiff_snd.neg).contMDiff.contMDiffOn hr)
    (fun t => StripDisc.stripForm_mem_of_zero hv.isWhitneyDisk (-t))
    (fun t => StripDisc.stripForm_mem_of_one hv.isWhitneyDisk (-t))
    (fun U hU => (hvy U hU).imp fun M h q hq hM => h _ (hr q hq) (neg_le_neg hM))
    (fun U hU => (hvz U hU).imp fun M h q hq hM => h _ (hr q hq) (le_neg.1 hM))
    he ⟨hye, hy0⟩ heflat hTs hTinj hT₀ hT₁
  replace hF₂ := hF₂.reflect
  simp only [neg_neg] at hF₂
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hF₁.exists_sectionChart (p := p) hu.isWhitneyDisk husm huends
    hu.left_mem hu.right_mem hT.flattened_snd hT.flattened_fst
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hF₂.exists_sectionChart (p := p) hv.isWhitneyDisk hvsm hvends
    hv.left_mem hv.right_mem hT.flattened_snd hT.flattened_fst
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ (min ρ₁ ρ₂) ⟨lt_min hρ₁ hρ₂, min_le_left _ _⟩
  obtain ⟨R₂, hR₂, h₂⟩ := h₂ (min ρ₁ ρ₂) ⟨lt_min hρ₁ hρ₂, min_le_right _ _⟩
  set R := max R₁ R₂ + 1
  have hRlt : R₁ < R ∧ R₂ < R :=
    ⟨(le_max_left _ _).trans_lt (lt_add_one _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := h₁ R hRlt.1
  obtain ⟨δ₂, hδ₂, h₂⟩ := h₂ R hRlt.2
  obtain ⟨Φ₁, Ψ₁, W₁, hW₁, hΨ₁, hξ₁⟩ := h₁ (min δ₁ δ₂) ⟨lt_min hδ₁ hδ₂, min_le_left _ _⟩
  obtain ⟨Φ₂, Ψ₂, W₂, hW₂, hΨ₂, hξ₂⟩ := h₂ (min δ₁ δ₂) ⟨lt_min hδ₁ hδ₂, min_le_right _ _⟩
  refine ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, _, _, W₁, W₂, min ρ₁ ρ₂, R,
    ⟨hW₁, hW₂, agreeBeyond_of_eq (e := e) hW₁ hW₂ (fun s _ => hTinj s) (fun q hq hqR => ?_)
      fun q hq hqR => ?_⟩, hξ₁, hξ₂⟩
  · obtain ⟨hO, hval⟩ := hΨ₁ q hq (hqR.le.trans (le_abs_self _))
    have hsrc := ((heq₁ q.1 (by linarith) q.2).1).1 hO
    exact ⟨hsrc, hval.trans ((heq₁ q.1 (by linarith) q.2).2 hsrc)⟩
  · obtain ⟨hO, hval⟩ := hΨ₂ q hq (le_trans (by linarith) (neg_le_abs _))
    have hlt : S₂ < ((q.1.1, -q.1.2) : ℝ × ℝ).2 := show S₂ < -q.1.2 by linarith
    have hsrc := ((heq₂ _ hlt q.2).1).1 hO
    exact ⟨hsrc, hval.trans ((heq₂ _ hlt q.2).2 hsrc)⟩

/-- **Gluing two regular discs.**  Two consecutive non-constant discs that are regular of index one
are gluable in the class of their juxtaposition, seen through any embedding. -/
theorem isGluable {W : Type*} [MetricSpace W] {e : X → W} (he : Topology.IsEmbedding e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween Tα Tβ J x y u) (hv : IsDiscBetween Tα Tβ J y z v)
    (hru : IsRegularOfIndex p Tα Tβ J x y u 1) (hrv : IsRegularOfIndex p Tα Tβ J y z v 1)
    (hnu : ∃ a b, u a ≠ u b) (hnv : ∃ a b, v a ≠ v b) {φ : WhitneyClass Tα Tβ x z}
    (hφ : φ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩)) :
    GLUB.IsGluable 𝓘(ℝ, Fin d → ℂ) J φ e u v := by
  have : T2Space X := he.t2Space
  obtain ⟨husm, huends⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨hvsm, hvends⟩ := hT.smooth_of_isDiscBetween hJ hv
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, h, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    hT.exists_joinedChart hJ p hu hv
  have hρ := h.fst.radius_pos
  have hnear : ∀ {a b : X} {u : C(closedBall (0 : ℂ) 1, X)} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
      {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
      {ξ : StripSections d p}, IsDiscChart Tα Tβ a b Φ Ψ V W ρ R → IsSectionOf Φ ρ ξ u →
      (∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) →
      ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ ρ / 2 / 2 := by
    intro a b u Φ Ψ V W ξ hD hξ hb q hq
    obtain ⟨hW, hinv⟩ := hD.left_inv (q, CR.rep ξ q) (hD.subset_source
      ⟨hq, mem_ball_zero_iff.2 ((hb q).trans_lt (by linarith))⟩)
    rw [hξ.2 q hq]
    exact ⟨hW, by rw [hinv]; linarith [hb q]⟩
  have hn₁ := hnear h.fst hξ₁ hb₁
  have hn₂ := hnear h.snd hξ₂ hb₂
  obtain ⟨K, hW⟩ := exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  let : MetricSpace X := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  refine isGluable_comp_isometry hisom (isGluable_of_joinedChart hp hp' h (half_pos hρ)
    (half_lt_self hρ) hJ.1 hu.left_mem hu.right_mem hv.right_mem (u₁ := ⟨u, hu.isWhitneyDisk⟩)
    (u₂ := ⟨v, hv.isWhitneyDisk⟩) hu.isHolomorphicDisk hv.isHolomorphicDisk husm hvsm
    huends hvends hnu hnv hφ (fun w hw => ?_) hn₁ hn₂ (hW := hW)
    (hT.surjective_and_finrank_ker_deriv hJ hp hp' hru h.fst hW (half_lt_self hρ) hn₁)
    (hT.surjective_and_finrank_ker_deriv hJ hp hp' hrv h.snd hW (half_lt_self hρ) hn₂))
  obtain ⟨-, hWw, -, hholw⟩ := hw
  exact hT.smooth_disc hJ hu.left_mem hv.right_mem hWw hholw

end IsStraightPair

end SeidelSmith

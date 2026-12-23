/-
Gluing a rigid disc and a disc with a condition on its centre.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Gluable
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CentreGlue
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.StraightenedCharts

/-!
# Gluing a rigid disc and a disc with a condition

Two consecutive discs between common points of two straight subsets are given, the one rigid, the
other regular of index two with a condition on its centre that is cut out transversally.  They lie
in joined chart families in which the function of the condition is affine at the centre, so they
can be glued: near the broken disc the discs with the condition of the juxtaposed class form one
half line, seen through any embedding.

## Main results

* `SeidelSmith.PointCondition.exists_gluing_disc_member`: the rigid disc first.
* `SeidelSmith.PointCondition.exists_gluing_member_disc`: the disc with the condition first.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith.PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y z : X} {u v : C(closedBall (0 : ℂ) 1, X)} {h : PointCondition d X} {c : ℂ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where the condition is cut out transversally the derivative of the function is onto. -/
theorem IsRegularAt.surjective_form (hreg : h.IsRegularAt p Tα Tβ J x y u)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) :
    Function.Surjective (h.form (stripForm u centre)) := fun b => by
  obtain ⟨w, hw⟩ := hreg _ _ _ _ _ _ hD ξ hξ (0, b)
  exact ⟨_, congrArg Prod.snd hw⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A disc whose section has at most a quarter of the radius lies well inside the chart family. -/
private theorem norm_le_of_isSectionOf {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) (hb : ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) :
    (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ ρ / 2 / 2 := by
  obtain ⟨hW, hΨ⟩ := hξ.eq_inverse hD hq
  exact ⟨hW, by rw [hΨ]; linarith [hb q]⟩

variable (h) {E : Type*} [MetricSpace E] {e : X → E} (he : Topology.IsEmbedding e)
  (hp : 2 < p) (hp' : p ≠ ⊤)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hu : IsDiscBetween Tα Tβ J x y u) (hv : IsDiscBetween Tα Tβ J y z v)
  {χ : WhitneyClass Tα Tβ x z}
  (hχ : χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
include he hp hp' hT hJ hχ

/-- **A rigid disc and a disc with the condition** after it can be glued. -/
theorem exists_gluing_disc_member (hne : ∃ a b, u a ≠ u b)
    (hru : IsRegularOfIndex p Tα Tβ J x y u 1) (hrv : IsRegularOfIndex p Tα Tβ J y z v 2)
    (hc : stripForm v centre ∈ h.fibre c) (hreg : h.IsRegularAt p Tα Tβ J y z v) :
    ∃ C : h.members J c χ → ℝ → ℝ, Continuous (fun q : h.members J c χ × ℝ => C q.1 q.2) ∧
      (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (w : h.members J c χ) t,
        GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε t 0
            (GLUB.stripCurve e w.1) →
          ∃ t', |t' - t| ≤ η ∧ C w t' = 0 ∧ ∀ t'', |t'' - t| ≤ δ → C w t'' = 0 → t'' = t') ∧
      (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ w : h.members J c χ,
        GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε (-T) 0
          (GLUB.stripCurve e w.1) ∧ C w (-T) = 0) ∧
      ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ w w' : h.members J c χ,
        GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε (-T) 0
          (GLUB.stripCurve e w.1) → C w (-T) = 0 →
        GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε (-T) 0
          (GLUB.stripCurve e w'.1) → C w' (-T) = 0 → w = w' := by
  have : T2Space X := he.t2Space
  obtain ⟨husm, huends⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h₀, -, _, hξ₀, -⟩ := hT.exists_joinedChart hJ p hu hv
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, L, hj, hL, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    exists_joinedChart_snd h p hT hJ hu hv hc (hreg.surjective_form h₀.snd hξ₀)
  have hρ := hj.fst.radius_pos
  have hn₁ := fun q hq => norm_le_of_isSectionOf hj.fst hξ₁ hb₁ (q := q) hq
  have hn₂ := fun q hq => norm_le_of_isSectionOf hj.snd hξ₂ hb₂ (q := q) hq
  obtain ⟨K, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  let : MetricSpace X := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨P₁, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, X))) hp hp' hj.fst (half_pos hρ) (half_lt_self hρ)
    hJ.1 hu.isWhitneyDisk hu.isHolomorphicDisk husm huends hne hn₁
    (hT.surjective_and_finrank_ker_deriv hJ hp hp' hru hj.fst hW (half_lt_self hρ) hn₁)
  obtain ⟨P₂, hc₂, hsol₂, hsmall₂, hfun⟩ := hreg.exists_piece hp hp' hT hJ hrv hv hW hj.snd hL
    (half_pos hρ) (half_lt_self hρ) hn₂
  obtain ⟨C, hC, ⟨δ, hδ, hCu⟩, hex, ε₀, hε₀, T₀, huniq⟩ := exists_centre_disc_member hp hp' hJ.1 hj
    (half_lt_self hρ) hu.left_mem hu.right_mem hv.right_mem (u₁ := ⟨u, hu.isWhitneyDisk⟩)
    (u₂ := ⟨v, hv.isWhitneyDisk⟩) hP hn₁ hc₂ hn₂ hsol₂ hL hfun hc
    (GLUB.isJoined_of_isJoinedChart hj (half_lt_self hρ) hP.isClamped hc₂ hP.small hsmall₂) hχ
    fun w ⟨_, hw, _, hhol⟩ => hT.smooth_disc hJ hu.left_mem hv.right_mem hw hhol
  have hiff : ∀ (ε a b : ℝ) (w : C(closedBall (0 : ℂ) 1, X)),
      GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε a b (GLUB.stripCurve e w) ↔
        GLUB.IsSplicedAt (GLUB.stripCurve id u) (GLUB.stripCurve id v) ε a b
          (GLUB.stripCurve id w) := fun _ _ _ _ => GLUA.isSplicedAt_comp_isometry hisom
  refine ⟨C, hC, ⟨δ, hδ, fun η hη => ?_⟩, fun ε hε => ?_, ε₀, hε₀, T₀, ?_⟩
  · obtain ⟨ε, hε, hw⟩ := hCu η hη
    exact ⟨ε, hε, fun w t ht => hw w t ((hiff _ _ _ _).1 ht)⟩
  · obtain ⟨T₁, hT₁⟩ := hex ε hε
    exact ⟨T₁, fun T hT => (hT₁ T hT).imp fun w hw => ⟨(hiff _ _ _ _).2 hw.1, hw.2⟩⟩
  · exact fun T hT w w' h₁ h₁' h₂ h₂' =>
      huniq T hT w w' ((hiff _ _ _ _).1 h₁) h₁' ((hiff _ _ _ _).1 h₂) h₂'

/-- **A disc with the condition and a rigid disc** after it can be glued. -/
theorem exists_gluing_member_disc (hne : ∃ a b, v a ≠ v b)
    (hru : IsRegularOfIndex p Tα Tβ J x y u 2) (hrv : IsRegularOfIndex p Tα Tβ J y z v 1)
    (hc : stripForm u centre ∈ h.fibre c) (hreg : h.IsRegularAt p Tα Tβ J x y u) :
    ∃ C : h.members J c χ → ℝ → ℝ, Continuous (fun q : h.members J c χ × ℝ => C q.1 q.2) ∧
      (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (w : h.members J c χ) t,
        GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε 0 t
            (GLUB.stripCurve e w.1) →
          ∃ t', |t' - t| ≤ η ∧ C w t' = 0 ∧ ∀ t'', |t'' - t| ≤ δ → C w t'' = 0 → t'' = t') ∧
      (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ w : h.members J c χ,
        GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε 0 T
          (GLUB.stripCurve e w.1) ∧ C w T = 0) ∧
      ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ w w' : h.members J c χ,
        GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε 0 T
          (GLUB.stripCurve e w.1) → C w T = 0 →
        GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε 0 T
          (GLUB.stripCurve e w'.1) → C w' T = 0 → w = w' := by
  have : T2Space X := he.t2Space
  obtain ⟨hvsm, hvends⟩ := hT.smooth_of_isDiscBetween hJ hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h₀, ⟨_, hξ₀, -⟩, -⟩ := hT.exists_joinedChart hJ p hu hv
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, L, hj, hL, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    exists_joinedChart_fst h p hT hJ hu hv hc (hreg.surjective_form h₀.fst hξ₀)
  have hρ := hj.fst.radius_pos
  have hn₁ := fun q hq => norm_le_of_isSectionOf hj.fst hξ₁ hb₁ (q := q) hq
  have hn₂ := fun q hq => norm_le_of_isSectionOf hj.snd hξ₂ hb₂ (q := q) hq
  obtain ⟨K, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  let : MetricSpace X := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨P₂, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, X))) hp hp' hj.snd (half_pos hρ) (half_lt_self hρ)
    hJ.1 hv.isWhitneyDisk hv.isHolomorphicDisk hvsm hvends hne hn₂
    (hT.surjective_and_finrank_ker_deriv hJ hp hp' hrv hj.snd hW (half_lt_self hρ) hn₂)
  obtain ⟨P₁, hc₁, hsol₁, hsmall₁, hfun⟩ := hreg.exists_piece hp hp' hT hJ hru hu hW hj.fst hL
    (half_pos hρ) (half_lt_self hρ) hn₁
  obtain ⟨C, hC, ⟨δ, hδ, hCu⟩, hex, ε₀, hε₀, T₀, huniq⟩ := exists_centre_member_disc hp hp' hJ.1 hj
    (half_lt_self hρ) hu.left_mem hu.right_mem hv.right_mem (u₁ := ⟨u, hu.isWhitneyDisk⟩)
    (u₂ := ⟨v, hv.isWhitneyDisk⟩) hc₁ hn₁ hsol₁ hL hfun hc hP hn₂
    (GLUB.isJoined_of_isJoinedChart hj (half_lt_self hρ) hc₁ hP.isClamped hsmall₁ hP.small) hχ
    fun w ⟨_, hw, _, hhol⟩ => hT.smooth_disc hJ hu.left_mem hv.right_mem hw hhol
  have hiff : ∀ (ε a b : ℝ) (w : C(closedBall (0 : ℂ) 1, X)),
      GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε a b (GLUB.stripCurve e w) ↔
        GLUB.IsSplicedAt (GLUB.stripCurve id u) (GLUB.stripCurve id v) ε a b
          (GLUB.stripCurve id w) := fun _ _ _ _ => GLUA.isSplicedAt_comp_isometry hisom
  refine ⟨C, hC, ⟨δ, hδ, fun η hη => ?_⟩, fun ε hε => ?_, ε₀, hε₀, T₀, ?_⟩
  · obtain ⟨ε, hε, hw⟩ := hCu η hη
    exact ⟨ε, hε, fun w t ht => hw w t ((hiff _ _ _ _).1 ht)⟩
  · obtain ⟨T₁, hT₁⟩ := hex ε hε
    exact ⟨T₁, fun T hT => (hT₁ T hT).imp fun w hw => ⟨(hiff _ _ _ _).2 hw.1, hw.2⟩⟩
  · exact fun T hT w w' h₁ h₁' h₂ h₂' =>
      huniq T hT w w' ((hiff _ _ _ _).1 h₁) h₁' ((hiff _ _ _ _).1 h₂) h₂'

end SeidelSmith.PointCondition

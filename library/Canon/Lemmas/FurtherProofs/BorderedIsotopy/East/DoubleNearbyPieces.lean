/-
Facts used to read late twisted curves near two merging sheets as glued surfaces.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Ramification.Basic
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.SheetMatching

/-!
# Pieces of late twisted curves near two merging sheets

Away from a merging pair late twisted curves have sheets at the fixed heights.

## Main results

* `BorderedFloer.Isotopy.IsEmbeddedApproximationOn.exists_matched_sheets_shift`: the other levels.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

/-- The two ends of a simple curve have as many points as the genus. -/
theorem IsSimpleCurve.ncard_ends {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    Pm.ncard = H.genus ∧ Pp.ncard = H.genus :=
  ⟨h.ncard_bot,
    by rw [← h.asymptotic.2.1.ncard_image, h.asymptotic.2.2, CurveProjection.ncard_generator]⟩

namespace IsEmbeddedApproximationOn

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The matched sheets at a level** where late fibres are full about heights tending to it. -/
theorem exists_matched_sheets_shift
    (hA : IsEmbeddedApproximationOn H.const O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (D : DeformationData v ι κ) {t R ρ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hRρ : R < ρ)
    (hO : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, toDisc (eastPoint t ζ) ∈ O)
    {S : Fin H.genus → ℂ → X} (hS : ∀ i, IsSheet Pm Pp v t R (S i))
    (hSi : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S i ζ)
    (hSall : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pm ∪ Pp →
      v q = eastPoint t ζ → ∃ i, S i ζ = q)
    (hSE : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ i, S i ζ ∈ E → ζ = 0)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hfull : ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ ρ → 0 ≤ ζ.im →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (t + δ n) ζ}.ncard = H.genus) :
    ∃ Sn : ∀ n, Fin H.genus → ℂ → Xn n,
      (∀ᶠ n in atTop, (∀ i, IsSheet (Pmn n) (Ppn n) (vn n) t R (Sn n i)) ∧
        (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => Sn n i ζ) ∧
        ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pmn n ∪ Ppn n →
          vn n q = eastPoint t ζ → ∃ i, Sn n i ζ = q) ∧
      ∀ i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
        Tendsto (fun a : ℕ × ℂ => un a.1 (Sn a.1 i a.2))
          (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S i ζ))) := by
  refine hA.toIsApproximationOn.exists_matched_sheets D hR hR1 hO hS hSi hSall hSE
    (fun ζ _ i hE q hf hu => (eq_of_completion_eq hA.embedded hu.symm hf.symm hE).symm) ?_
  filter_upwards [hfull, Metric.tendsto_nhds.1 hδ (ρ - R) (sub_pos.2 hRρ)] with n hn hsm ζ hζ
  have he : eastPoint t ζ = eastPoint (t + δ n) (ζ - δ n) := by
    simp only [eastPoint]
    push_cast
    ring
  rw [he]
  refine hn _ ((norm_sub_le _ _).trans ?_) (show (0 : ℝ) ≤ (ζ - (δ n : ℂ)).im by simpa using hζ.2)
  rw [Complex.norm_real]
  linarith [mem_ball_zero_iff.1 hζ.1, show ‖δ n‖ < ρ - R by simpa using hsm]

end IsEmbeddedApproximationOn

end BorderedFloer.Isotopy


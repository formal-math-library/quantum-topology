/-
Generic regularity of the discs in a closed class.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Generic

/-!
# Generic regularity in a closed class of discs

For a generic path of a stock the discs in a closed class are regular, when finitely many directions
complete the range of the linearised equation at each non-constant disc of this class.  Nothing is
asked of the other discs.

## Main results

* `SymplecticKhovanov.exists_isGδ_dense_of_isClosed`: generic regularity in a closed class.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.TR (IsRegularDisc IsNullSingularAt)
open scoped Manifold ContDiff Topology ENNReal

namespace SymplecticKhovanov

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Y : Type*}
  {vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Generic regularity in a closed class of discs.** -/
theorem exists_isGδ_dense_of_isClosed [BaireSpace 𝒥] [FirstCountableTopology 𝒥]
    (S : IsPathStock Tα Tβ 𝒥 vel) (hT : IsStraightPair (d := d) Tα Tβ)
    (hfred : ∀ J ∈ 𝒥, HasFredholmDiscs p Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) {N : ℕ}
    {e : X → EuclideanSpace ℝ (Fin N)} (T : IsStripTarget (E := Fin d → ℂ) Tβ Tα e)
    {𝒬 : Set C(closedBall (0 : ℂ) 1, X)} (h𝒬 : IsClosed 𝒬)
    (hspan : ∀ J ∈ 𝒥, ∀ x y, ∀ u ∈ 𝒬, IsDiscBetween Tα Tβ J x y u → (∃ z z', u z ≠ u z') →
      HasSpanningDirections p Tα Tβ vel J x y u) :
    ∃ G : Set 𝒥, IsGδ G ∧ Dense G ∧ ∀ J ∈ G, ∀ x y, ∀ u ∈ 𝒬, IsDiscBetween Tα Tβ J.1 x y u →
      (∃ z z', u z ≠ u z') → IsRegularDisc p J.1 Tα Tβ x y u := by
  have hemb := T.isClosedEmbedding.isEmbedding
  have : T2Space X := hemb.t2Space
  have : RegularSpace X := hemb.isInducing.regularSpace
  have : SecondCountableTopology X := hemb.secondCountableTopology
  have hfin : (Tα ∩ Tβ).Finite := inter_comm Tβ Tα ▸ T.finite_inter
  have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  let pieces : ℕ → 𝒥 → Set C(closedBall (0 : ℂ) 1, X) := fun k J =>
    pieceSet Tα Tβ e (k + 1) J.1 ∩ 𝒬
  let Reg : 𝒥 → C(closedBall (0 : ℂ) 1, X) → Prop := fun J => IsRegularBetween p Tα Tβ J.1
  have hcpt : ∀ k, TR.IsSeqCompactFamily (pieces k) := fun k J J₀ hJ u hu => by
    obtain ⟨φ, u₀, hφ, hu₀, hlim⟩ := hT.isSeqCompactFamily_pieceSet T S.isTamedPath (hk k) J J₀ hJ u
      fun n => (hu n).1
    exact ⟨φ, u₀, hφ, ⟨hu₀, h𝒬.mem_of_tendsto hlim (.of_forall fun n => (hu _).2)⟩, hlim⟩
  have hreg : ∀ k, TR.IsRegularityOpen (pieces k) Reg := by
    rintro k J J₀ hJ u u₀ hu - hlim ⟨x, y, h₀, hreg⟩
    have hd : ∀ᶠ n in atTop, IsDiscBetween Tα Tβ (J n).1 x y (u n) := by
      filter_upwards [hlim.eventually (eventually_ends_eq (d := d) hfin h₀.isWhitneyDisk)] with n hn
      obtain ⟨x', y', hd⟩ := exists_isDiscBetween_of_mem_pieceSet (hu n).1
      obtain ⟨rfl, rfl⟩ := hn _ x' y' hd
      exact hd
    filter_upwards [hd, hT.eventually_isRegularDisc (S.isTamedPath _ J₀.2) (hfred _ J₀.2) hp hp'
      (fun n => S.isTamedPath _ (J n).2) ((continuous_subtype_val.tendsto J₀).comp hJ) hd h₀ hlim
      hreg] with n h₁ h₂
    exact ⟨x, y, h₁, h₂⟩
  have hpert : ∀ (k : ℕ) (J : 𝒥), ∀ u ∈ pieces k J, ∃ Ys : Finset Y, ∃ N ∈ 𝓝 u,
      ∀ {m : ℕ} (Y' : Fin m → Y), ↑Ys ⊆ range Y' → ∀ v ∈ pieces k J ∩ N,
        IsNullSingularAt (pieces k) Reg (S.family J Y') v := by
    intro k J u hu
    obtain ⟨x, y, hd⟩ := exists_isDiscBetween_of_mem_pieceSet hu.1
    obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ₀, hξ₀, m₀, Y₀, hm, hdir⟩ :=
      hspan _ J.2 x y u hu.2 hd (exists_ne_of_mem_pieceSet (hk k) hu.1)
    obtain ⟨Ys, hev⟩ := S.exists_finset_surjective hT hfred hp hp' h J hd hξ₀ hm hdir
    refine ⟨Ys, _, hev.and (eventually_ends_eq (d := d) hfin hd.isWhitneyDisk),
      fun {m} Y' hY v hv => ?_⟩
    obtain ⟨hvp, hsurj, hends⟩ := hv
    obtain ⟨x', y', hdv⟩ := exists_isDiscBetween_of_mem_pieceSet hvp.1
    obtain ⟨rfl, rfl⟩ := hends _ x' y' hdv
    obtain ⟨ξ, hξ, hs⟩ := hsurj hdv
    obtain ⟨N, hN, δ, hδ, h0⟩ :=
      S.isNullSingularAt hT hfred hfin hp hp' h J hdv hξ Y' (hs Y' hY) e (k + 1)
    refine ⟨N, hN, δ, hδ, MeasureTheory.measure_mono_null ?_ h0⟩
    rintro c ⟨hc, w, hw, hwr⟩
    exact ⟨hc, w, ⟨hw.1.1, hw.2⟩, hwr⟩
  obtain ⟨G, hGδ, hGd, hG⟩ := TR.exists_isGδ_dense_regular
    (fun J {_} y => S.family J y)
    (fun J {_} y => (S.exists_isFamilyThrough J y).choose_spec.apply_zero)
    (fun J {_} y => (S.exists_isFamilyThrough J y).choose_spec.continuousAt) hcpt hreg hpert
  refine ⟨G, hGδ, hGd, fun J hJ x y u hu𝒬 hu hne => ?_⟩
  have hJt := S.isTamedPath _ J.2
  obtain ⟨hsm, hends⟩ :=
    hT.smooth_disc hJt hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨k, hk⟩ := exists_mem_pieceSet T.contMDiff hemb.injective hu.left_mem hu.right_mem hJt.1
    hu.isWhitneyDisk hu.isHolomorphicDisk hsm hends hne
  obtain ⟨x', y', hu', hr⟩ := hG J hJ k u ⟨hk, hu𝒬⟩
  obtain ⟨rfl, rfl⟩ := hu.ends_eq hu'
  exact hr

end SymplecticKhovanov

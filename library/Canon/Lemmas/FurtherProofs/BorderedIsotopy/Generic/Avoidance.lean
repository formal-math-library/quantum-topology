/-
A piece of small index holds no solution of a generic structure.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.Pieces
import Canon.Lemmas.BorderedFloer.Strips.Generic.RegularPiece
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Directions

/-!
# Avoidance in small index

Near a Fredholm point of negative index no derivative is onto.  So if the solutions near one of
them are values of small zeros of a piece about such a point, a smaller piece has no solution
near it over a structure for which all of the piece is regular.  The same holds in index zero if no
finite set covers the solutions near one of them, as a regular compact piece is then finite.

## Main results

* `BorderedFloer.Isotopy.eventually_not_surjective`: no derivative is onto.
* `BorderedFloer.Isotopy.exists_piece_avoiding`: the smaller piece in negative index.
* `BorderedFloer.Isotopy.exists_piece_avoiding_of_infinite`: the smaller piece in index zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis Function BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy

/-- **Negative index.**  Near a Fredholm point at which the index plus the number of parameters is
negative no derivative is onto. -/
theorem eventually_not_surjective {Θ Q W L : Type*} [TopologicalSpace Θ] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {D : Θ → Q × W →L[ℝ] L} {θ₀ : Θ} (hD : ContinuousAt D θ₀)
    (hF : ((D θ₀).comp (ContinuousLinearMap.inr ℝ Q W)).IsFredholm)
    (hi : ((D θ₀).comp (ContinuousLinearMap.inr ℝ Q W)).toLinearMap.index +
      Module.finrank ℝ Q < 0) :
    ∀ᶠ θ in 𝓝 θ₀, ¬ Surjective (D θ) := by
  filter_upwards [eventually_finrank_ker_of_surjective hD hF] with θ hθ hs
  have := (hθ hs).2
  omega

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- **The piece that avoids the solutions.**  Let the solutions near `w`, for structures near `J₀`,
be covered by the zeros near `w₀` of a piece, near which no derivative is onto.  A smaller piece
has, where all of it is regular, no solution near `w`. -/
theorem exists_piece_avoiding {M W L : Type} [TopologicalSpace M] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [SecondCountableTopology W] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [RegularSpace (H.structuresSplitOver V)] (Sol : H.structuresSplitOver V → Set M)
    (J₀ : H.structuresSplitOver V) {w : M} {F : H.structuresSplitOver V → W → L}
    {D : H.structuresSplitOver V → W → W →L[ℝ] L} {w₀ : W}
    {N : Set (H.structuresSplitOver V)} (hN : N ∈ 𝓝 J₀) {δ : ℝ} (hδ : 0 < δ)
    (hpiece : ∀ piece : H.structuresSplitOver V → Set W,
      (piece = fun K => {η | K ∈ N ∧ η ∈ closedBall w₀ δ ∧ F K η = 0}) →
      TR.IsSeqCompactFamily piece ∧
        TR.IsRegularityOpen piece (fun K η => Surjective (D K η)) ∧
        ∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 η,
          ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
            TR.IsNullSingularAt piece (fun K η => Surjective (D K η)) (directionFamily K Y) η')
    (hneg : ∀ᶠ a : H.structuresSplitOver V × W in 𝓝 (J₀, w₀), ¬ Surjective (D a.1 a.2))
    (hcover : ∀ r > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V × M in 𝓝 (J₀, w),
      q.2 ∈ Sol q.1 → ∃ η ∈ closedBall w₀ r, F q.1 η = 0) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V × M in 𝓝 (J₀, w),
        (∀ η ∈ piece q.1, Reg q.1 η) → q.2 ∉ Sol q.1 := by
  obtain ⟨N₁, hN₁, U₁, hU₁, hprod⟩ := mem_nhds_prod_iff.1 hneg
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem hU₁ (closedBall_mem_nhds w₀ hδ))
  obtain ⟨N₂, hN₂, hN₂c, hN₂sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hN hN₁)
  obtain ⟨hc1, hc2, hc3⟩ := hpiece _ rfl
  obtain ⟨h1, h2, h3⟩ := restrict_piece (fun K {_} Y => directionFamily K Y) hc1 hc2 hc3
    (hN₂c.prod Metric.isClosed_closedBall)
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, _, _, h1, h2, h3, ?_⟩
  filter_upwards [hcover r hr, (continuous_fst.tendsto (J₀, w)).eventually hN₂]
    with q hq hqN hreg hmem
  obtain ⟨η, hη, h0⟩ := hq hmem
  exact hprod (mk_mem_prod (hN₂sub hqN).2 (hrU hη).1)
    (hreg η ⟨⟨(hN₂sub hqN).1, (hrU hη).2, h0⟩, hqN, hη⟩)

/-- **The piece that avoids infinitely many solutions.**  Let the solutions near `w`, for structures
near `J₀`, be values of the zeros near `w₀` of a piece, near which a derivative that is onto is
bijective, and let no finite set cover the solutions of a structure near one of them.  A smaller
piece has, where all of it is regular, no solution near `w`. -/
theorem exists_piece_avoiding_of_infinite {M W L : Type} [TopologicalSpace M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [SecondCountableTopology W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    [RegularSpace (H.structuresSplitOver V)] (Sol : H.structuresSplitOver V → Set M)
    (hinf : ∀ K, ∀ w ∈ Sol K, ∀ S : Set M, S.Finite → ¬ ∀ᶠ w' in 𝓝 w, w' ∈ Sol K → w' ∈ S)
    (J₀ : H.structuresSplitOver V) {w : M} {F : H.structuresSplitOver V → W → L}
    {D : H.structuresSplitOver V → W → W →L[ℝ] L} {w₀ : W} {U : Set W} (hU : IsOpen U)
    (hF : ∀ K, ContDiffOn ℝ 1 (F K) U) (hd : ∀ K, ∀ η ∈ U, HasFDerivAt (F K) (D K η) η)
    {N : Set (H.structuresSplitOver V)} (hN : N ∈ 𝓝 J₀) {δ : ℝ} (hδ : 0 < δ)
    (hδU : closedBall w₀ δ ⊆ U)
    (hpiece : ∀ piece : H.structuresSplitOver V → Set W,
      (piece = fun K => {η | K ∈ N ∧ η ∈ closedBall w₀ δ ∧ F K η = 0}) →
      (∀ K, IsCompact (piece K)) ∧ TR.IsSeqCompactFamily piece ∧
        TR.IsRegularityOpen piece (fun K η => Surjective (D K η)) ∧
        ∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 η,
          ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
            TR.IsNullSingularAt piece (fun K η => Surjective (D K η)) (directionFamily K Y) η')
    (hbij : ∀ᶠ a : H.structuresSplitOver V × W in 𝓝 (J₀, w₀),
      Surjective (D a.1 a.2) → Bijective (D a.1 a.2)) (Φ : W → M)
    (hcover : ∀ r > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V × M in 𝓝 (J₀, w),
      q.2 ∈ Sol q.1 → ∃ η ∈ closedBall w₀ r, F q.1 η = 0 ∧ Φ η = q.2) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V × M in 𝓝 (J₀, w),
        (∀ η ∈ piece q.1, Reg q.1 η) → q.2 ∉ Sol q.1 := by
  obtain ⟨N₁, hN₁, U₁, hU₁, hprod⟩ := mem_nhds_prod_iff.1 hbij
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem hU₁ (closedBall_mem_nhds w₀ hδ))
  obtain ⟨N₂, hN₂, hN₂c, hN₂sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hN hN₁)
  obtain ⟨hc, hc1, hc2, hc3⟩ := hpiece _ rfl
  obtain ⟨h1, h2, h3⟩ := restrict_piece (fun K {_} Y => directionFamily K Y) hc1 hc2 hc3
    (hN₂c.prod Metric.isClosed_closedBall)
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, _, _, h1, h2, h3, ?_⟩
  filter_upwards [(hcover r hr).eventually_nhds, (continuous_fst.tendsto (J₀, w)).eventually hN₂]
    with ⟨K, w'⟩ hq hK hreg hmem
  have hK' := hN₂sub hK
  refine hinf K w' hmem (Φ '' ({η | K ∈ N ∧ η ∈ closedBall w₀ δ ∧ F K η = 0} ∩ closedBall w₀ r))
    ((finite_of_bijective_fderiv hU (hF K) ((hc K).inter_right isClosed_closedBall)
      (fun η h => hδU h.1.2.1) (fun η h => h.1.2.2) fun η h => ?_).image Φ) ?_
  · rw [(hd K η (hδU h.1.2.1)).fderiv]
    exact hprod (mk_mem_prod hK'.2 (hrU h.2).1) (hreg η ⟨h.1, hK, h.2⟩)
  · filter_upwards [((continuous_const.prodMk continuous_id).tendsto w').eventually hq] with z hz hzS
    obtain ⟨η, hη, h0, rfl⟩ := hz hzS
    exact ⟨η, ⟨⟨hK'.1, (hrU hη).2, h0⟩, hη⟩, rfl⟩

end BorderedFloer.Isotopy

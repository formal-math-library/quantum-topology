/-
Nonlinear maps on a manifold with a long neck and on its halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Halves

/-!
# Nonlinear maps on long necks and on their halves

On a manifold with a long neck let a nonlinear map be given which on the left half is, up to `ε`, a
fixed map.  As the neck grows, its derivatives on the left half tend to the derivative of the fixed
map.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsHalfMap`: the map on the left half.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.eventually_isHalf`: the derivatives on the left half.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold Metric

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {s : L → ℝ} {s' : R → ℝ} {ε : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F' : MetricBundle T' V}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ']

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M n} {F : MetricBundle T V} {r : ℝ}
  (X : LongNeck T' s T'' s' T r) (hF' : F'.IsIdentification F X.left)

/-- On the left half the map `S` is the map `S'` near `δ`, up to `ε`. -/
structure IsHalfMap (π : Λ →L[ℝ] Λ') (ϖ : Φ →L[ℝ] Φ') (S : Λ × F.jets → Lp W 2 T.volume × Φ)
    (S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ') (δ : F'.jets) (ε : ℝ) : Prop where
  norm_sub_le (y z : Λ × F.jets) : ‖X.restrict W ϖ (S y - S z) -
    X.trim W Φ' (S' ((0, δ) + X.toHalf hF' π y) - S' ((0, δ) + X.toHalf hF' π z))‖ ≤ ε * ‖y - z‖
  norm_zero_le : ‖X.restrict W ϖ (S 0) - X.trim W Φ' (S' (0, δ))‖ ≤ ε

variable {X hF'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} {S : Λ × F.jets → Lp W 2 T.volume × Φ}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {δ : F'.jets}
  {D : Λ × F.jets →L[ℝ] Lp W 2 T.volume × Φ} {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'}

theorem norm_toHalf_le (hr : 8 * neckSlope ≤ r) (hπ : ∀ l, ‖π l‖ ≤ ‖l‖) (y : Λ × F.jets) :
    ‖X.toHalf hF' π y‖ ≤ 2 * ‖y‖ := by
  have h1 := X.norm_leftJets_le hF' hr y.2
  have h2 := norm_fst_le y
  have h3 := norm_snd_le y
  exact norm_prod_le_iff.2 ⟨((hπ y.1).trans h2).trans (by linarith [norm_nonneg y]),
    h1.trans (by linarith)⟩

/-- On a small ball the map on the left half is close to the derivative of `S'`. -/
theorem IsHalfMap.norm_restrict_sub_le (h : X.IsHalfMap hF' π ϖ S S' δ ε)
    (hr : 8 * neckSlope ≤ r) (hπ : ∀ l, ‖π l‖ ≤ ‖l‖) {ρ : ℝ} (hδ : ‖δ‖ ≤ ρ / 2)
    (hS' : ∀ p ∈ closedBall 0 ρ, ∀ q ∈ closedBall 0 ρ, ‖S' p - S' q - D' (p - q)‖ ≤ ε * ‖p - q‖)
    (hε : 0 ≤ ε) {y z : Λ × F.jets} (hy : ‖y‖ ≤ ρ / 4) (hz : ‖z‖ ≤ ρ / 4) :
    ‖X.restrict W ϖ (S y - S z) - X.trim W Φ' (D' (X.toHalf hF' π (y - z)))‖ ≤
      3 * ε * ‖y - z‖ := by
  have h0 : ‖((0 : Λ'), δ)‖ ≤ ρ / 2 :=
    norm_prod_le_iff.2 ⟨norm_zero.trans_le ((norm_nonneg δ).trans hδ), hδ⟩
  have h1 {y : Λ × F.jets} (hy : ‖y‖ ≤ ρ / 4) :
      ((0 : Λ'), δ) + X.toHalf hF' π y ∈ closedBall 0 ρ := by
    rw [mem_closedBall_zero_iff]
    linarith [norm_add_le ((0 : Λ'), δ) (X.toHalf hF' π y),
      norm_toHalf_le (hF' := hF') hr hπ y]
  have h2 := hS' _ (h1 hy) _ (h1 hz)
  rw [add_sub_add_left_eq_sub, ← map_sub] at h2
  have h3 := (X.norm_trim_le _).trans (h2.trans (mul_le_mul_of_nonneg_left
    (norm_toHalf_le (hF' := hF') hr hπ (y - z)) hε))
  rw [map_sub] at h3
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (h.norm_sub_le y z) h3).trans_eq (by ring))

/-- **Further linear conditions** on the left half. -/
theorem IsHalfMap.prodMk {Ψ Ψ' : Type*} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
    [NormedAddCommGroup Ψ'] [NormedSpace ℝ Ψ'] (h : X.IsHalfMap hF' π ϖ S S' δ ε)
    {K : Λ × F.jets →L[ℝ] Ψ} {K' : Λ' × F'.jets →L[ℝ] Ψ'} {ϖ' : Ψ →L[ℝ] Ψ'}
    (hK : ∀ y, ϖ' (K y) = K' (X.toHalf hF' π y)) (hδ : ‖K' (0, δ)‖ ≤ ε) :
    X.IsHalfMap hF' π (ϖ.prodMap ϖ') (fun y => ((S y).1, (S y).2, K y))
      (fun y => ((S' y).1, (S' y).2, K' y)) δ ε where
  norm_sub_le y z := by
    have h1 := norm_prod_le_iff.1 (h.norm_sub_le y z)
    refine norm_prod_le_iff.2 ⟨h1.1, norm_prod_le_iff.2 ⟨h1.2, ?_⟩⟩
    have h2 : ϖ' (K y - K z) - (K' ((0, δ) + X.toHalf hF' π y) -
        K' ((0, δ) + X.toHalf hF' π z)) = 0 := by
      rw [map_sub, hK, hK, map_add, map_add]
      abel
    exact (congrArg norm h2).trans_le (norm_zero.trans_le ((norm_nonneg _).trans h1.1))
  norm_zero_le := by
    have h1 := norm_prod_le_iff.1 h.norm_zero_le
    refine norm_prod_le_iff.2 ⟨h1.1, norm_prod_le_iff.2 ⟨h1.2, ?_⟩⟩
    have h2 : ϖ' (K 0) - K' (0, δ) = -K' (0, δ) := by rw [map_zero, map_zero, zero_sub]
    exact (congrArg norm h2).trans_le ((norm_neg _).trans_le hδ)

end One

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
  {S : ∀ i, Λ × (F i).jets → Lp W 2 (T i).volume × Φ}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {δ : ι → F'.jets}
  {D : ∀ i, Λ × (F i).jets →L[ℝ] Lp W 2 (T i).volume × Φ}
  {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'}

/-- On small balls the maps on the left halves are close to the derivative of `S'`. -/
theorem exists_norm_restrict_sub_le
    (h : ∀ ε > 0, ∀ᶠ i in l, (X i).IsHalfMap (hF' i) π ϖ (S i) S' (δ i) ε)
    (hδ : Tendsto δ l (𝓝 0)) (hr : Tendsto r l atTop) (hπ : ∀ l, ‖π l‖ ≤ ‖l‖)
    (hS' : HasStrictFDerivAt S' D' 0) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ i in l, ∀ y z : Λ × (F i).jets, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
      ‖(X i).restrict W ϖ (S i y - S i z) -
        (X i).trim W Φ' (D' ((X i).toHalf (hF' i) π (y - z)))‖ ≤ ε * ‖y - z‖ := by
  obtain ⟨U, hU, h1⟩ := hS'.approximates_deriv_on_nhds
    (c := .mk (ε / 3) (by positivity)) (.inr (by exact (by positivity : (0 : ℝ) < ε / 3)))
  obtain ⟨ρ, hρ, h2⟩ := nhds_basis_closedBall.mem_iff.1 hU
  refine ⟨ρ / 4, by positivity, ?_⟩
  filter_upwards [h (ε / 3) (by positivity), hr.eventually_ge_atTop (8 * neckSlope),
    (tendsto_norm_zero.comp hδ).eventually_le_const (half_pos hρ)] with i hi hri hδi y z hy hz
  refine (hi.norm_restrict_sub_le hri hπ hδi (fun p hp q hq => h1 p (h2 hp) q (h2 hq))
    (by positivity) hy hz).trans_eq (by ring)

/-- **The derivatives on the left halves**, at points which tend to zero, tend to the derivative of
`S'`. -/
theorem eventually_isHalf
    (h : ∀ ε > 0, ∀ᶠ i in l, (X i).IsHalfMap (hF' i) π ϖ (S i) S' (δ i) ε)
    (hδ : Tendsto δ l (𝓝 0)) (hr : Tendsto r l atTop) (hπ : ∀ l, ‖π l‖ ≤ ‖l‖)
    (hS' : HasStrictFDerivAt S' D' 0) {z : ∀ i, Λ × (F i).jets}
    (hz : Tendsto (fun i => ‖z i‖) l (𝓝 0)) (hS : ∀ᶠ i in l, HasFDerivAt (S i) (D i) (z i))
    (hε : 0 < ε) : ∀ᶠ i in l, (X i).IsHalf (hF' i) π ϖ (D i) D' ε := by
  obtain ⟨ρ, hρ, h1⟩ := exists_norm_restrict_sub_le h hδ hr hπ hS' hε
  filter_upwards [h1, hS, hz.eventually_lt_const hρ] with i h2 h3 h5 y
  let B : Λ × (F i).jets →L[ℝ] Lp W 2 T'.volume × Φ' :=
    (X i).trim W Φ' ∘L D' ∘L (X i).toHalf (hF' i) π
  have h4 : HasFDerivAt (fun x => (X i).restrict W ϖ (S i x) - B x)
      ((X i).restrict W ϖ ∘L D i - B) (z i) :=
    (((X i).restrict W ϖ).hasFDerivAt.comp _ h3).sub B.hasFDerivAt
  refine ContinuousLinearMap.le_of_opNorm_le _ (h4.le_of_lip' hε.le ?_) y
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const h5] with x hx
  refine (congrArg norm ?_).trans_le (h2 x (z i) hx.le h5.le)
  rw [map_sub, sub_sub_sub_comm]
  exact congrArg _ (map_sub B x (z i)).symm

end FurtherProofs.InstantonKnot.LongNeck

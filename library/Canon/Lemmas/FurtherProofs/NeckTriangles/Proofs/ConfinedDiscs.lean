/-
The low discs of long necks are confined.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.TwistedDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.OldThin
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.BigonChains
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.BigonMarks
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.SmallHeights

/-!
# The low discs of long necks are confined

On thin circles of the torus the low discs of all long necks of a triple lie in the image of the
product with the torus: at the times at which they are split this is a property of that map, and in
the squares about the crossings two points are inside the unit circle, the others are near a
crossing tuple, and the sum is near the cross and off the marked points.

## Main results

* `FurtherProofs.NeckTriangles.TripleSetup.hasConfinedDiscs`: the discs are confined.
* `FurtherProofs.NeckTriangles.exists_hasConfinedDiscs_thin`: on the thin triple.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

namespace NeckBigon

variable {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t r : ℝ} {i j : Fin 3} {x y : D.Generator i j}
  {X : NeckBigon S B C O ρ t x y}

/-- The bounds hold with larger constants. -/
theorem IsBounded.mono {k M : ℕ} {δ δ' : ℝ} (h : X.IsBounded k M δ) (hδ : δ ≤ δ') :
    X.IsBounded k M δ' := by
  obtain ⟨h1, h2, ⟨L, h3, h4, h5⟩, Z, hZ⟩ := h
  exact ⟨h1, h2, ⟨L, h3, h4, fun h0 => (h5 h0).trans (ENNReal.ofReal_le_ofReal hδ)⟩, Z,
    fun z hz hfar => hZ z hz fun a => hδ.trans_lt (hfar a)⟩

/-- A disc is in the image of the product with the torus when its strip form is. -/
theorem forall_mem_target (hT : T.IsThin)
    (h : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm X.u z ∈ X.Θ.target)
    (ζ : closedBall (0 : ℂ) 1) : X.u ζ ∈ X.Θ.target := by
  have hC := X.isNeckTriple.toIsNeckCoordinate
  have hend : ∀ x' : X.model.Generator i j, x'.1 ∈ X.Θ.target := fun x' =>
    X.isNeckTriple.mem_target_one _ (S.outerPart_mem_torus hC x'.2.1).1
      (crossNbhd_mono (by norm_num) (hT.iUnion_subset
        (mem_iUnion.2 ⟨i, (S.isEdgeTuple x'.2.1).torusSum_mem hC⟩)))
  rcases eq_or_exists_stripForm_eq X.mem.2.1 ζ with h' | h' | ⟨z, hz, h'⟩
  exacts [h' ▸ hend X.x', h' ▸ hend X.y', h' ▸ h z hz]

/-- **Discs that do not meet the centre of the neck** are in the image. -/
theorem IsBounded.mem_target_of_eq_zero {M : ℕ} {δ : ℝ} (hX : X.IsBounded 0 M δ) (hT : T.IsThin)
    (ζ : closedBall (0 : ℂ) 1) : X.u ζ ∈ X.Θ.target := by
  obtain ⟨Z, hZ⟩ := hX.exists_squares
  refine forall_mem_target hT (fun z hz => ?_) ζ
  rcases (hX.isNeckStrip hT hZ).isConfinedStrip_of_count_eq_zero rfl
    (S.notMem_source_of_mem_torus x.2.1) (S.notMem_source_of_mem_torus y.2.1) ∅ z hz with
    h | ⟨Q, hQ, hzQ⟩
  · exact X.isNeckTriple.mem_target_one _ h.1 (crossNbhd_mono (by norm_num) h.2.1)
  · obtain ⟨-, _, ha, -⟩ := countP_of_mem_square hQ hzQ
    exact ha.elim

/-- **Confined discs** with a sum of little area are in the image. -/
theorem IsBounded.mem_target_of_isConfinedStrip {k M : ℕ} {δ η : ℝ} (hX : X.IsBounded k M δ)
    (hT : T.IsThin) (h : IsConfinedStrip S.coord O t r X.c X.β (stripForm X.u)) (hη : 0 < η)
    (hgap : ∀ w w' : ℂ, AngleTorus.proj w ∈ ⋃ i, range (T.circle i) →
      AngleTorus.proj w' ∈ markDiscs T.mark (2 * T.radius) → η ≤ dist w w')
    (h0 : T.discIndex i j (X.corner 0) (X.corner 1) ≤ 0)
    (hδ : ENNReal.ofReal δ < volume (ball (0 : ℂ) (η / 2 / 4))) (ζ : closedBall (0 : ℂ) 1) :
    X.u ζ ∈ X.Θ.target := by
  refine forall_mem_target hT (fun z hz => ?_) ζ
  have hcr := crossNbhd_mono (show (7 / 8 : ℝ) ≤ 1 by norm_num) (hX.sum_mem_crossNbhd h hz)
  rcases h z hz with h' | ⟨Q, hQ, hzQ⟩
  · exact X.isNeckTriple.mem_target_one _ h'.1 hcr
  · obtain ⟨h1, h2⟩ := countP_of_mem_square hQ hzQ
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1 h2
    exact X.isNeckTriple.mem_target_two _ h1 h2
      ⟨hcr, hX.sum_notMem_markDiscs h hη hgap h0 hδ hz⟩

end NeckBigon

/-- **Between two generators** the discs that meet the centre of the neck `k` times are in the image
when their bounds are good enough. -/
theorem TripleSetup.exists_forall_disc_mem_target (S : TripleSetup Δ J K V T) (hk1 : D.k = 1)
    (hT : T.IsThin) (B : ℝ) (C : ℝ≥0) {O : Set (SymmetricProductSpace D.Surface D.d)}
    (hO : IsOpen O) (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O) {i j : Fin 3} {x y : D.Generator i j}
    (hx : x ∈ V i j) (hy : y ∈ V i j) (k M : ℕ) :
    ∃ δ > 0, ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ X : NeckBigon S B C O p.1 p.2 x y,
      X.IsBounded k M δ → ∀ ζ, X.u ζ ∈ X.Θ.target := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, Eventually.of_forall fun p X hX => hX.mem_target_of_eq_zero hT⟩
  by_contra! hbad
  obtain ⟨η, hη, hgap⟩ := T.exists_le_dist
  have hseq : ∀ n : ℕ, ∃ (p : ℝ × ℝ) (X : NeckBigon S B C O p.1 p.2 x y),
      p.2 < 1 / ((n : ℝ) + 1) ∧ X.IsBounded k M (1 / ((n : ℝ) + 1)) ∧
        ∃ ζ, X.u ζ ∉ X.Θ.target := fun n => by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨p, ⟨X, hX, hζ⟩, hp⟩ := ((hbad _ hn).and_eventually (tendsto_snd.eventually
      ((eventually_lt_nhds hn).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨p, X, hp, hX, hζ⟩
  choose p X hp hX ζ hζ using hseq
  have hδ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨r, -, -, hfreq⟩ := exists_frequently_isConfinedStrip_bigon hk1 hT hO hξ hx hy hk
    (squeeze_zero (fun n => (X n).isNeckTriple.pos.le) (fun n => (hp n).le) hδ)
    (fun n => by positivity) hδ X hX
  have hvol : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) < volume (ball (0 : ℂ) (η / 2 / 4)) := by
    have h := ENNReal.tendsto_ofReal hδ
    rw [ENNReal.ofReal_zero] at h
    exact h.eventually_lt_const (measure_ball_pos _ _ (by positivity))
  obtain ⟨n, ⟨h0, h⟩, hn⟩ := (hfreq.and_eventually hvol).exists
  exact hζ n ((hX n).mem_target_of_isConfinedStrip hT h hη hgap h0 hn _)

/-- **The low discs of long necks are confined**, when the circles are near the cross and the discs
of the torus are small. -/
theorem TripleSetup.hasConfinedDiscs (S : TripleSetup Δ J K V T) (hk1 : D.k = 1) {N : ℕ}
    (hN : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N) {b' : ℕ → ℕ}
    (hb' : T.HasOldDiscs b') (hT : T.IsThin) {b : ℝ} (hb : 0 < b) (hTb : T.HasSmallBigons b)
    (hb4 : 2 * b ≤ (1 - Real.cos (1 / 4)) / 2) : S.HasConfinedDiscs := by
  intro B C O hO hξ
  have key : ∀ i j, i < j → ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ x ∈ V i j, ∀ y ∈ V i j,
      ∀ X : NeckBigon S B C O p.1 p.2 x y, ∀ ζ, X.u ζ ∈ X.Θ.target := fun i j hij => by
    have : Finite (D.Generator i j) := (D.pair i j hij.ne).finite_generator
    choose δ hδ hev using fun (x y : V i j) (k : Fin (N + 1)) =>
      S.exists_forall_disc_mem_target hk1 hT B C hO hξ x.2 y.2 k (N + b' N)
    obtain ⟨δ₀, hle, hδ₀⟩ := ((eventually_all.2 fun x => eventually_all.2 fun y =>
      eventually_all.2 fun k => (eventually_le_nhds (hδ x y k)).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y =>
      eventually_all.2 fun k => hev x y k,
      eventually_isBounded_bigon S hk1 hN hb' hT hb hTb hb4 B C O hδ₀] with p h1 h2 x hx y hy X
    obtain ⟨k, hk, hX⟩ := h2 i j x hx y hy X
    exact h1 ⟨x, hx⟩ ⟨y, hy⟩ ⟨k, Nat.lt_succ_of_le hk⟩ X (hX.mono (hle _ _ _))
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_imp_distrib_left.2 (key i j)] with p hp χ c hc hdis β Δ' J' K' Θ hM i j hij e e' n hn
      hn' u ⟨hne, x', ⟨x, hx, hx'⟩, y', ⟨y, hy, hy'⟩, φ', μ, hμ, hμn, hu⟩
  exact hp i j hij x hx y hy ⟨hij, χ, c, hc, hdis, β, Δ', J', K', Θ, hM, ![e, e'], x', y', hx', hy',
    φ', μ, hμ, hμn.trans hn, hμn.trans hn', u, hu⟩

/-- **On thin triples of small height** the low discs of long necks are confined. -/
theorem exists_hasConfinedDiscs_thin : ∃ h₀ > 0, ∀ {D : MultiDiagram 3} {Δ : MultiAnalyticData D}
    {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {h R : ℝ}
    {q : Fin 3 → ℂ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
    (S : TripleSetup Δ J K V (thinCircles h0 h1 hq)), h ≤ h₀ → D.k = 1 → ∀ N : ℕ,
    (∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N) →
      S.HasConfinedDiscs := by
  obtain ⟨h₁, hh₁, hthin⟩ := exists_isThin_thinCircles
  obtain ⟨C, hC, hsmall⟩ := exists_hasSmallBigons_thin
  have hcos : 0 < 1 - Real.cos (1 / 4) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three] :
      (1 / 4 : ℝ) ≤ Real.pi) (by norm_num)
    rw [Real.cos_zero] at this
    linarith
  refine ⟨min h₁ ((1 - Real.cos (1 / 4)) / (4 * C)), by positivity,
    fun {_ _ _ _ _ h _ _} h0 h1 hq S hh hk N hN => S.hasConfinedDiscs hk hN
      (hasOldDiscs_thinCircles h0 h1 hq) (hthin h0 h1 hq (hh.trans (min_le_left _ _)))
      (b := C * h) (by positivity) (hsmall h0 h1 hq) ?_⟩
  have := hh.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at this
  linarith

end FurtherProofs.NeckTriangles

end

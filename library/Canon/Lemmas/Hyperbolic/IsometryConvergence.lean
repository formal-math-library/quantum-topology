/-
Convergence of sequences of isometries of hyperbolic 3-space: compactness, uniform convergence on
balls, and sequences of groups of isometries.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceAux
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Sequences

/-!
# Convergence of isometries of hyperbolic 3-space

A sequence of isometries of `H³` converges to an isometry when its values at every point converge.

* `Hyperbolic.tendsto_moebius_apply`: Möbius transformations of matrices whose entries converge do
  converge.
* `Hyperbolic.exists_strictMono_tendsto_of_dist_le`: a sequence of isometries that move one point
  by a bounded distance has a convergent subsequence.
* `Hyperbolic.exists_forall_dist_le_of_tendsto`: a convergent sequence of isometries converges
  uniformly on every closed ball.
* `Hyperbolic.exists_forall_mem_exists_near_of_tendsto`,
  `Hyperbolic.exists_forall_mem_exists_near_of_subseq`: if every element of a group `Λ` is a limit
  of elements of groups `Γ n`, and `Λ` contains the limits of the sequences taken from
  subsequences of the `Γ n`, then for large `n` the elements of `Λ` and of `Γ n` that move a given
  point by a bounded distance are uniformly close to each other on a given ball.
-/

namespace Hyperbolic

open Filter Topology UpperHalfSpace Metric

/-- Convergence of matrices gives convergence of isometries: if the entries of the matrices `A n`
of `SL(2, ℂ)` converge to the entries of `A₀`, then the Möbius transformations of the `A n`
converge to the Möbius transformation of `A₀` at every point of `H³`. -/
theorem tendsto_moebius_apply {ι : Type*} {l : Filter ι}
    {A : ι → Matrix.SpecialLinearGroup (Fin 2) ℂ} {A₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h : ∀ i j, Tendsto (fun n => A n i j) l (𝓝 (A₀ i j))) (p : UpperHalfSpace) :
    Tendsto (fun n => moebius (A n) p) l (𝓝 (moebius A₀ p)) := by
  rw [isOpenEmbedding_coords.toIsEmbedding.isInducing.tendsto_nhds_iff]
  have hden : Tendsto (fun n => Complex.normSq (A n 1 0 * p.z + A n 1 1) +
      Complex.normSq (A n 1 0) * p.t ^ 2) l
      (𝓝 (Complex.normSq (A₀ 1 0 * p.z + A₀ 1 1) + Complex.normSq (A₀ 1 0) * p.t ^ 2)) :=
    ((Complex.continuous_normSq.tendsto _).comp (((h 1 0).mul_const _).add (h 1 1))).add
      (((Complex.continuous_normSq.tendsto _).comp (h 1 0)).mul_const _)
  have hpos : Complex.normSq (A₀ 1 0 * p.z + A₀ 1 1) + Complex.normSq (A₀ 1 0) * p.t ^ 2 ≠ 0 :=
    (HalfSpaceAux.den_pos (HalfSpaceAux.det_entries A₀) p.z p.t_pos).ne'
  refine Tendsto.prodMk_nhds ?_ (tendsto_const_nhds.div hden hpos)
  refine Tendsto.div ?_ ((Complex.continuous_ofReal.tendsto _).comp hden)
    (by exact_mod_cast hpos)
  exact ((((h 0 0).mul_const _).add (h 0 1)).mul
    ((Complex.continuous_conj.tendsto _).comp (((h 1 0).mul_const _).add (h 1 1)))).add
    (((h 0 0).mul ((Complex.continuous_conj.tendsto _).comp (h 1 0))).mul_const _)

/-- The reflection `(z, t) ↦ (conj z, t)` fixes the base point `(0, 1)`. -/
theorem reflection_basePoint : reflection basePoint = basePoint :=
  UpperHalfSpace.ext (by simp [reflection, basePoint]) rfl

/-- A sequence of matrices of `SL(2, ℂ)` whose Möbius transformations move the base point by a
bounded distance has a subsequence whose entries converge. -/
theorem exists_strictMono_tendsto_entries {A : ℕ → Matrix.SpecialLinearGroup (Fin 2) ℂ} {C : ℝ}
    (h : ∀ n, dist basePoint (A n • basePoint) ≤ C) :
    ∃ (φ : ℕ → ℕ) (A₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ), StrictMono φ ∧
      ∀ i j, Tendsto (fun n => A (φ n) i j) atTop (𝓝 (A₀ i j)) := by
  have hmem : ∀ n, (A n : Matrix (Fin 2) (Fin 2) ℂ) ∈
      (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ)) ''
        {g : Matrix.SpecialLinearGroup (Fin 2) ℂ |
          Complex.normSq (g 0 0) + Complex.normSq (g 0 1) + Complex.normSq (g 1 0) +
            Complex.normSq (g 1 1) ≤ 2 * Real.cosh C} := by
    intro n
    refine ⟨A n, ?_, rfl⟩
    have h0 : (0 : ℝ) ≤ dist basePoint (A n • basePoint) := dist_nonneg
    have habs : |dist basePoint (A n • basePoint)| ≤ |C| := by
      rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans (h n))]
      exact h n
    have hcosh := Real.cosh_le_cosh.mpr habs
    have hsum := normSq_entries_eq (A n)
    change Complex.normSq (A n 0 0) + Complex.normSq (A n 0 1) + Complex.normSq (A n 1 0) +
      Complex.normSq (A n 1 1) ≤ 2 * Real.cosh C
    linarith
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  obtain ⟨M₀, ⟨A₀, -, rfl⟩, φ, hφ, hlim⟩ :=
    ((isCompact_setOf_normSq_entries_le (2 * Real.cosh C)).image
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous).tendsto_subseq hmem
  refine ⟨φ, A₀, hφ, fun i j => ?_⟩
  have hc : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j :=
    continuous_id.matrix_elem i j
  exact (hc.tendsto _).comp hlim

/-- Compactness of the isometries that move a point by a bounded distance: a sequence of
isometries `δ n` of `H³` for which the distance from `p` to `δ n p` is bounded has a subsequence
that converges, at every point of `H³`, to an isometry. -/
theorem exists_strictMono_tendsto_of_dist_le {δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {p : UpperHalfSpace} {C : ℝ} (h : ∀ n, dist p (δ n p) ≤ C) :
    ∃ (φ : ℕ → ℕ) (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace), StrictMono φ ∧
      ∀ q, Tendsto (fun n => δ (φ n) q) atTop (𝓝 (γ q)) := by
  have hb : ∀ n, dist basePoint (δ n basePoint) ≤ 2 * dist basePoint p + C := by
    intro n
    calc dist basePoint (δ n basePoint)
        ≤ dist basePoint p + dist p (δ n p) + dist (δ n p) (δ n basePoint) :=
          dist_triangle4 _ _ _ _
      _ = dist basePoint p + dist p (δ n p) + dist basePoint p := by
          rw [(δ n).dist_eq, dist_comm p basePoint]
      _ ≤ 2 * dist basePoint p + C := by linarith [h n]
  have hcases : ∀ n, δ n ∈ Set.range (fun A => moebius A) ∪
      Set.range (fun A => moebius A * reflection) := by
    intro n
    obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection (δ n)
    · exact Or.inl ⟨A, hA.symm⟩
    · exact Or.inr ⟨A, hA.symm⟩
  obtain ⟨ψ, hψ | hψ⟩ := Nat.exists_subseq_of_forall_mem_union δ hcases
  · choose A hA using hψ
    have hA' : ∀ n, dist basePoint (A n • basePoint) ≤ 2 * dist basePoint p + C := by
      intro n
      have := hb (ψ n)
      rwa [← hA n] at this
    obtain ⟨φ, A₀, hφ, hlim⟩ := exists_strictMono_tendsto_entries hA'
    refine ⟨fun n => ψ (φ n), moebius A₀, ψ.strictMono.comp hφ, fun q => ?_⟩
    have := tendsto_moebius_apply hlim q
    refine this.congr fun n => ?_
    rw [← hA (φ n)]
  · choose A hA using hψ
    have hA' : ∀ n, dist basePoint (A n • basePoint) ≤ 2 * dist basePoint p + C := by
      intro n
      have := hb (ψ n)
      rw [← hA n] at this
      change dist basePoint (moebius (A n) (reflection basePoint)) ≤ _ at this
      rwa [reflection_basePoint] at this
    obtain ⟨φ, A₀, hφ, hlim⟩ := exists_strictMono_tendsto_entries hA'
    refine ⟨fun n => ψ (φ n), moebius A₀ * reflection, ψ.strictMono.comp hφ, fun q => ?_⟩
    have := tendsto_moebius_apply hlim (reflection q)
    refine this.congr fun n => ?_
    rw [← hA (φ n)]
    rfl

/-- A convergent sequence of isometries converges uniformly on closed balls: if the isometries
`δ n` of a proper metric space converge at every point to the isometry `γ`, then for every
`ε > 0` and all large `n` the points `δ n q` and `γ q` are within `ε` of each other for all `q`
in a given closed ball. -/
theorem exists_forall_dist_le_of_tendsto {α : Type*} [PseudoMetricSpace α] [ProperSpace α]
    {δ : ℕ → α ≃ᵢ α} {γ : α ≃ᵢ α} (h : ∀ q, Tendsto (fun n => δ n q) atTop (𝓝 (γ q)))
    (p : α) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ q ∈ closedBall p R, dist (δ n q) (γ q) ≤ ε := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall p R)
    (show (0 : ℝ) < ε / 3 by positivity)
  have hev : ∀ᶠ n in atTop, ∀ c ∈ t, dist (δ n c) (γ c) < ε / 3 :=
    (eventually_all_finite ht).2 fun c _ => Metric.tendsto_nhds.1 (h c) _ (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn q hq => ?_⟩
  obtain ⟨c, hc, hqc⟩ := Set.mem_iUnion₂.1 (hcov hq)
  rw [mem_ball] at hqc
  calc dist (δ n q) (γ q) ≤ dist (δ n q) (δ n c) + dist (δ n c) (γ c) + dist (γ c) (γ q) :=
        dist_triangle4 _ _ _ _
    _ = dist q c + dist (δ n c) (γ c) + dist q c := by
        rw [(δ n).dist_eq, γ.dist_eq, dist_comm c q]
    _ ≤ ε := by linarith [hN n hn c hc]

/-- Elements of the limit are approached uniformly: let every element of the group `Λ` be the
limit of a sequence of isometries `δ i ∈ Γ i`, and let every closed ball meet only finitely many
of its translates under `Λ`. Then for all large `n`, every element of `Λ` that moves `p` by at
most `C` is within `ε` of an element of `Γ n` at all points of the closed ball of radius `R`
about `p`. -/
theorem exists_forall_mem_exists_near_of_tendsto
    {Γ : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {Λ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : ∀ γ ∈ Λ, ∃ δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ i, δ i ∈ Γ i) ∧
      ∀ p, Tendsto (fun i => δ i p) atTop (𝓝 (γ p)))
    (hΛ : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Λ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (p : UpperHalfSpace) (R C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ γ ∈ Λ, dist p (γ p) ≤ C →
      ∃ δ ∈ Γ n, ∀ q ∈ closedBall p R, dist (δ q) (γ q) ≤ ε := by
  have hfin : {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ Λ ∧ dist p (γ p) ≤ C}.Finite := by
    refine (hΛ p (max C 0)).subset fun γ hγ => ⟨hγ.1, γ p, ⟨p, ?_, rfl⟩, ?_⟩
    · exact mem_closedBall_self (le_max_right _ _)
    · rw [mem_closedBall, dist_comm]
      exact hγ.2.trans (le_max_left _ _)
  have hex : ∀ γ ∈ {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ Λ ∧ dist p (γ p) ≤ C},
      ∃ N, ∀ n, N ≤ n → ∃ δ ∈ Γ n, ∀ q ∈ closedBall p R, dist (δ q) (γ q) ≤ ε := by
    intro γ hγ
    obtain ⟨δ, hδ, hlim⟩ := h γ hγ.1
    obtain ⟨N, hN⟩ := exists_forall_dist_le_of_tendsto hlim p R hε
    exact ⟨N, fun n hn => ⟨δ n, hδ n, hN n hn⟩⟩
  choose! N hN using hex
  obtain ⟨M, hM⟩ := (hfin.image N).bddAbove
  exact ⟨M, fun n hn γ hγ hγC =>
    hN γ ⟨hγ, hγC⟩ n ((hM (Set.mem_image_of_mem N ⟨hγ, hγC⟩)).trans hn)⟩

/-- Elements of the groups are close to the limit: let the group `Λ` contain every isometry that
is the limit of a sequence of isometries `δ n ∈ Γ (j n)` taken from a subsequence of the groups
`Γ n`. Then for all large `n`, every element of `Γ n` that moves `p` by at most `C` is within `ε`
of an element of `Λ` at all points of the closed ball of radius `R` about `p`. -/
theorem exists_forall_mem_exists_near_of_subseq
    {Γ : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {Λ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : ∀ (j : ℕ → ℕ) (δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace)
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace), StrictMono j → (∀ n, δ n ∈ Γ (j n)) →
      (∀ p, Tendsto (fun n => δ n p) atTop (𝓝 (γ p))) → γ ∈ Λ)
    (p : UpperHalfSpace) (R C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ δ ∈ Γ n, dist p (δ p) ≤ C →
      ∃ γ ∈ Λ, ∀ q ∈ closedBall p R, dist (δ q) (γ q) ≤ ε := by
  by_contra hcon
  have hfreq : ∃ᶠ n in atTop, ∃ δ ∈ Γ n, dist p (δ p) ≤ C ∧
      ∀ γ ∈ Λ, ∃ q ∈ closedBall p R, ε < dist (δ q) (γ q) := by
    rw [frequently_atTop]
    intro N
    by_contra hN
    refine hcon ⟨N, fun n hn δ hδ hδC => ?_⟩
    by_contra hγ
    refine hN ⟨n, hn, δ, hδ, hδC, fun γ hγΛ => ?_⟩
    by_contra hq
    exact hγ ⟨γ, hγΛ, fun q hqR => not_lt.1 fun hlt => hq ⟨q, hqR, hlt⟩⟩
  obtain ⟨j, hj, hjP⟩ := extraction_of_frequently_atTop hfreq
  choose δ hδ hδC hfar using hjP
  obtain ⟨φ, γ, hφ, hlim⟩ := exists_strictMono_tendsto_of_dist_le hδC
  have hγ : γ ∈ Λ := h (fun n => j (φ n)) (fun n => δ (φ n)) γ (hj.comp hφ) (fun n => hδ (φ n)) hlim
  obtain ⟨N, hN⟩ := exists_forall_dist_le_of_tendsto hlim p R hε
  obtain ⟨q, hq, hlt⟩ := hfar (φ N) γ hγ
  exact absurd (hN N le_rfl q hq) (not_le.2 hlt)

end Hyperbolic

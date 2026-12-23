/-
The bounds of the pieces of the spectral flow, from a Lieb–Robinson bound of the dynamics.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.Comparison
import Canon.Lemmas.FurtherTheorems.SpectralFlow.PairSums

/-!
# The decay of the pieces of the spectral flow

Let the terms of the derivative of a path of interactions decay exponentially with the distance, and
take for each piece of the generator of the spectral flow the largest norm over the volumes and the
path.  For a weight `W` that decays like `exp (-η u (γ |t|))` for every `η < η₀`, where
`u r = r / log (e + r) ^ 2`, and every Lieb–Robinson bound of the dynamics of velocity `v / κ`,
uniform in the volumes and in the path, these bounds have pair sums at distance `d` of the order of
`exp (-μ u (γ κ d / (8 v)))` for every `μ < η₀`.

* `FurtherTheorems.SpectralFlow.HasVelocity`: the Lieb–Robinson bound of the dynamics.
* `FurtherTheorems.SpectralFlow.exists_pieceBound`: the bounds of the pieces.
-/

open MeasureTheory Finset LatticeDynamics Real

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V) {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A}

/-- The dynamics of the terms `h`, at every parameter and in every finite volume, spreads an element
of a set beyond the distance `n` by at most a multiple of `exp (v |t| - κ n)`. -/
def HasVelocity (P : Finset V → StarSubalgebra ℂ A) (h : Finset V → ℝ → A) (q v κ : ℝ) : Prop :=
  ∀ Λ Y, Y ⊆ Λ → ∀ r, ∀ a ∈ P Y, ∀ n, ∀ u ∈ unitary A, u ∈ P (Λ \ thicken G Y n) → ∀ t,
    ‖heisenberg (∑ X ∈ Λ.powerset, h X r) t a * u - u * heisenberg (∑ X ∈ Λ.powerset, h X r) t a‖ ≤
      q * (Y.card * ‖a‖) * exp (v * |t| - κ * n)

/-- A piece of the averaged evolution of an element is bounded by it. -/
theorem norm_termPiece_le_two_mul (hP : IsLocalNet P) {W : ℝ → ℝ} (hW : Integrable W) {H : A}
    (hH : IsSelfAdjoint H) (Λ Y : Finset V) (a : A) (n : ℕ) :
    ‖termPiece G hP W Λ H Y a n‖ ≤ 2 * ((∫ t, |W t|) * ‖a‖) := by
  have h := norm_smearedEvolution_le hW hH a
  rw [termPiece, two_mul]
  cases n with
  | zero =>
    exact (hP.norm_localPiece_zero_le.trans h).trans
      (le_add_of_nonneg_right ((norm_nonneg _).trans h))
  | succ n =>
    exact (norm_sub_le _ _).trans
      (add_le_add ((hP.norm_expect_le _ _).trans h) ((hP.norm_expect_le _ _).trans h))

variable {W : ℝ → ℝ} {b c : Finset V → ℝ} {h a : Finset V → ℝ → A} {M ρ γ η₀ : ℝ}

/-- **The bounds of the pieces** of the spectral flow, and their stretched exponential pair sums for
every Lieb–Robinson bound of the dynamics. -/
theorem exists_pieceBound (hP : IsLocalNet P) (hh : IsTermFamily P id b h)
    (ha : IsTermFamily P id c a) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hpair : HasPairSums id (fun Y => max 1 (Y.card : ℝ) * c Y)
      (fun x y => exp (-(ρ * G.dist x y))) M) (hW : Integrable W) (hγ : 0 < γ)
    (hdec : ∀ η < η₀, ∃ K₀, ∀ t, |W t| ≤ K₀ * exp (-(η * logDampedExponent (γ * |t|)))) :
    ∃ β : Finset V × ℕ → ℝ, (∀ p, 0 ≤ β p) ∧
      (∀ Λ Y, Y ⊆ Λ → ∀ n r,
        ‖termPiece G hP W Λ (∑ X ∈ Λ.powerset, h X r) Y (a Y r) n‖ ≤ β (Y, n)) ∧
      ∀ q v κ, 0 ≤ q → 0 < v → 0 < κ → HasVelocity G P h q v κ → ∀ μ, 0 ≤ μ → μ < η₀ →
        ∃ K', 0 ≤ K' ∧ HasPairSums (fun p : Finset V × ℕ => thicken G p.1 p.2) β
          (fun x y => exp (-(μ * logDampedExponent (γ * κ / (8 * v) * G.dist x y)))) K' := by
  have hw : ∀ Y : Finset V, 0 ≤ max 1 (Y.card : ℝ) * c Y := fun Y =>
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) ((norm_nonneg _).trans (ha.norm_le Y 0))
  set N : ∀ p : Finset V × ℕ, {Λ : Finset V // p.1 ⊆ Λ} × ℝ → ℝ := fun p i =>
    ‖termPiece G hP W i.1.1 (∑ X ∈ i.1.1.powerset, h X i.2) p.1 (a p.1 i.2) p.2‖
  have hN : ∀ p, BddAbove (Set.range (N p)) := fun p =>
    ⟨2 * ((∫ t, |W t|) * c p.1), Set.forall_mem_range.2 fun i =>
      (norm_termPiece_le_two_mul G hP hW (hh.isSelfAdjoint_sum _ _) _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha.norm_le _ _)
          (integral_nonneg fun _ => abs_nonneg _)) zero_le_two)⟩
  refine ⟨fun p => ⨆ i, N p i, fun p => Real.iSup_nonneg fun i => norm_nonneg _,
    fun Λ Y hY n r => le_ciSup (hN (Y, n)) (⟨Λ, hY⟩, r),
    fun q v κ hq hv hκ hLR μ hμ hμη => ?_⟩
  obtain ⟨η, hμη', hη⟩ := exists_between hμη
  obtain ⟨K₀, hK₀⟩ := hdec η hη
  obtain ⟨C, hC, hsum⟩ := exists_sum_pieceDecay_le G hW hγ hμ hμη' hK₀
    (show 0 < κ / (2 * v) by positivity) hκ hρ hq
  refine ⟨M * C, by positivity, fun x y T hT => (sum_le_sum fun p _ => Real.iSup_le (fun i => ?_)
    (mul_nonneg (hw p.1) (pieceDecay_nonneg W (κ / (2 * v)) κ hq p.2))).trans
      ((hsum _ hw M hM hpair x y T hT).trans_eq ?_)⟩
  · exact (norm_termPiece_le G hW (hh.isSelfAdjoint_sum _ i.2) hq hv hκ.le
      (hLR i.1.1 p.1 i.1.2 i.2 _ (ha.mem p.1 i.2)) p.2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha.norm_le p.1 i.2) (zero_le_one.trans (le_max_left _ _)))
        (pieceDecay_nonneg W _ _ hq p.2))
  · rw [mul_assoc, show γ * (κ / (2 * v)) / 4 = γ * κ / (8 * v) by ring]

end FurtherTheorems.SpectralFlow

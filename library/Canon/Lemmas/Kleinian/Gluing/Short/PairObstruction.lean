/-
What limit transformations cannot do beside a pair that does not commute.
-/
import Canon.Lemmas.Kleinian.Gluing.Short.Limit

/-!
# Obstructions from a pair that does not commute

In converging frames two elements do not commute and move the typical point boundedly.  So no
sequence of other elements eventually commutes with both, no sequence comes close to `±1`, and the
limits of the two do not fix one point.

## Main results

* `Kleinian.Gluing.ShortLimit.false_of_commute`, `Kleinian.Gluing.ShortLimit.false_of_near`,
  `Kleinian.Gluing.ShortLimit.exists_move`: the three obstructions.
-/

open Complex Metric Set Filter Topology Matrix Kleinian.Deformation
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

namespace ShortLimit

variable {C : ℝ → ℝ} {η : ℕ → ℝ} {L : ℝ} {Γ G : ℕ → Subgroup SL(2, ℂ)}
  [∀ n, MulAction (G n) ℍ] {k f φ μ : ℕ → ℂ → ℂ} {K F Φ : ℂ → ℂ} {a b : ∀ n, G n}
  {l : Ultrafilter ℕ}

/-- The pair does not commute as matrices either. -/
theorem not_commute_pair (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) (n : ℕ) :
    ¬Commute (a n : SL(2, ℂ)) (b n : SL(2, ℂ)) := fun hc =>
  (h.pair n).2.2 ((commute_map_iff (f := (G n).subtype) (G n).subtype_injective).1 hc)

/-- No sequence of elements other than one eventually commutes with both of the pair. -/
theorem false_of_commute (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) {x : ℕ → SL(2, ℂ)}
    (hx : ∀ n, x n ∈ Γ n)
    (hev : ∀ᶠ n in (l : Filter ℕ),
      x n ≠ 1 ∧ Commute (x n) (a n : SL(2, ℂ)) ∧ Commute (x n) (b n : SL(2, ℂ))) :
    False := by
  obtain ⟨n, hn1, hna, hnb⟩ := hev.exists
  exact h.not_commute_pair n (Hyperbolic.commute_of_commute_of_ne hn1
    (fun e => hn1 (h.torsionFree n _ (hx n) 2 two_pos (by simp [e]))) hna hnb)

/-- A limit of elements other than one is not one. -/
theorem ne_one_of_tendsto (h : ShortLimit C η L Γ G k f φ μ K F Φ a b)
    (hl : (l : Filter ℕ) ≤ atTop) {x : ℕ → SL(2, ℂ)} (hx : ∀ n, x n ∈ Γ n)
    (hx1 : ∀ᶠ n in (l : Filter ℕ), x n ≠ 1) {M : SL(2, ℂ)} (hM : Tendsto x l (𝓝 M)) : M ≠ 1 := by
  intro hM1
  have := h.discrete
  obtain ⟨A, hA, -⟩ := h.exists_limit hl (.of_forall fun n => (h.pair n).1)
  obtain ⟨B, hB, -⟩ := h.exists_limit hl (.of_forall fun n => (h.pair n).2.1)
  have hcoord : ∀ {y : ℕ → SL(2, ℂ)} {Y : SL(2, ℂ)}, Tendsto y l (𝓝 Y) →
      Tendsto (fun n => inCoordinate ((fun _ => 0) n) ((fun _ => 1) n) (y n)) l (𝓝 Y) :=
    fun {y Y} hy => hy.congr fun n => (inCoordinate_zero_one (y n)).symm
  have key : ∀ {y : ℕ → SL(2, ℂ)} {Y : SL(2, ℂ)}, Tendsto y l (𝓝 Y) → (∀ n, y n ∈ Γ n) →
      ∀ᶠ n in (l : Filter ℕ), Commute (x n) (y n) := fun {y Y} hy hyΓ =>
    eventually_commute_of_scalar h.torsionFree hx hyΓ (hcoord hM) (hcoord hy) (a := 1)
      (by simp [hM1])
  exact h.false_of_commute hx (hx1.and
    ((key hA fun n => h.le n (a n).2).and (key hB fun n => h.le n (b n).2)))

/-- Limits of elements other than one do not come arbitrarily close to `±1`. -/
theorem false_of_near (h : ShortLimit C η L Γ G k f φ μ K F Φ a b)
    (hl : (l : Filter ℕ) ≤ atTop) {x : ℕ → ℕ → SL(2, ℂ)} (hx : ∀ j n, x j n ∈ Γ n)
    (hx1 : ∀ j, ∀ᶠ n in (l : Filter ℕ), x j n ≠ 1) {M : ℕ → SL(2, ℂ)}
    (hM : ∀ j, Tendsto (x j) l (𝓝 (M j))) {e : ℂ} (he : e = 1 ∨ e = -1)
    (hlim : ∀ p q, Tendsto (fun j => M j p q) atTop
      (𝓝 (e * (1 : Matrix (Fin 2) (Fin 2) ℂ) p q))) : False := by
  obtain ⟨B, hB⟩ := h.exists_entries_le L
  set K₀ := |B| + 1 with hK₀
  set ν := 1 / (64 * K₀ ^ 2) with hν
  have hK₀1 : 1 ≤ K₀ := by linarith [abs_nonneg B]
  have hν0 : 0 < ν := by positivity
  have hν1 : ν ≤ 1 / 64 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [one_le_pow₀ hK₀1 (n := 2)])
  have hKν : K₀ ^ 2 * ν = 1 / 64 := by rw [hν]; field_simp
  have hent : ∀ j p q, Tendsto (fun n => x j n p q) l (𝓝 (M j p q)) := fun j p q =>
    ((show Continuous fun g : SL(2, ℂ) => g p q from
      continuous_induced_dom.matrix_elem p q).tendsto _).comp (hM j)
  have hj : ∀ᶠ j in atTop, ∀ p q,
      M j p q ∈ ball (e * (1 : Matrix (Fin 2) (Fin 2) ℂ) p q) (ν / 2) :=
    eventually_all.2 fun p => eventually_all.2 fun q =>
      (hlim p q).eventually (ball_mem_nhds _ (half_pos hν0))
  obtain ⟨j, hj⟩ := hj.exists
  have hn : ∀ᶠ n in (l : Filter ℕ), ∀ p q, x j n p q ∈ ball (M j p q) (ν / 2) :=
    eventually_all.2 fun p => eventually_all.2 fun q =>
      (hent j p q).eventually (ball_mem_nhds _ (half_pos hν0))
  refine h.false_of_commute (hx j) (l := l) ?_
  filter_upwards [hn, hx1 j, hB.filter_mono hl] with n hn hn1 hnB
  have := h.discrete n
  have hnear : ∀ p q, ‖x j n p q - e * (1 : Matrix (Fin 2) (Fin 2) ℂ) p q‖ ≤ ν := fun p q => by
    have h1 := hn p q
    have h2 := hj p q
    rw [mem_ball, dist_eq_norm] at h1 h2
    linarith [norm_sub_le_norm_sub_add_norm_sub (x j n p q) (M j p q)
      (e * (1 : Matrix (Fin 2) (Fin 2) ℂ) p q)]
  have key : ∀ g : G n, dist UpperHalfPlane.I (g • UpperHalfPlane.I) ≤ L →
      Commute (x j n) (g : SL(2, ℂ)) := fun g hg =>
    Hyperbolic.commute_of_jorgensen_lt (fun g hg k hk h1 => .inl (h.torsionFree n g hg k hk h1)) (hx j n) (h.le n g.2)
      (jorgensen_lt_of_near (by linarith) (fun p q => (hnB g hg p q).trans
        (by linarith [le_abs_self B] : B ≤ K₀)) ⟨e, he, hnear⟩
        (by nlinarith [mul_le_mul_of_nonneg_left hν1 (by positivity : (0 : ℝ) ≤ K₀ ^ 2 * ν)]))
  exact ⟨hn1, key _ (h.pair n).1, key _ (h.pair n).2.1⟩

/-- One of the limits of the pair moves a given point. -/
theorem exists_move (h : ShortLimit C η L Γ G k f φ μ K F Φ a b)
    (hl : (l : Filter ℕ) ≤ atTop) (c : ℂ) :
    ∃ (g : ∀ n, G n) (Y : SL(2, ℂ)),
      (∀ n, dist UpperHalfPlane.I (g n • UpperHalfPlane.I) ≤ L) ∧
      Tendsto (fun n => (g n : SL(2, ℂ))) l (𝓝 Y) ∧
      Y 0 0 * c + Y 0 1 ≠ c * (Y 1 0 * c + Y 1 1) := by
  obtain ⟨A, hA, -⟩ := h.exists_limit hl (.of_forall fun n => (h.pair n).1)
  obtain ⟨B, hB, -⟩ := h.exists_limit hl (.of_forall fun n => (h.pair n).2.1)
  by_contra hno
  push Not at hno
  have := h.discrete
  have heig : ∀ Y : SL(2, ℂ), Y 0 0 * c + Y 0 1 = c * (Y 1 0 * c + Y 1 1) →
      Y.val *ᵥ ![c, 1] = (Y 1 0 * c + Y 1 1) • ![c, 1] := fun Y hY => by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, vecHead, vecTail]
    linear_combination hY
  have hcoord : ∀ {y : ℕ → SL(2, ℂ)} {Y : SL(2, ℂ)}, Tendsto y l (𝓝 Y) →
      Tendsto (fun n => inCoordinate ((fun _ => 0) n) ((fun _ => 1) n) (y n)) l (𝓝 Y) :=
    fun {y Y} hy => hy.congr fun n => (inCoordinate_zero_one (y n)).symm
  obtain ⟨n, hn⟩ := (eventually_commute_of_eigenvector h.torsionFree (fun n => h.le n (a n).2)
    (fun n => h.le n (b n).2) (hcoord hA) (hcoord hB)
    (show ![c, (1 : ℂ)] ≠ 0 from fun e => by simpa using congr_fun e 1)
    (heig A (hno a A (fun n => (h.pair n).1) hA))
    (heig B (hno b B (fun n => (h.pair n).2.1) hB))).exists
  exact h.not_commute_pair n hn

end ShortLimit

end Kleinian.Gluing

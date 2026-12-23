/-
Every short loop passes a star that is not closed under intersections and sums.
-/
import Canon.Lemmas.Geometry.CATZero.Continuation
import Canon.Lemmas.Geometry.OrthoschemeCone.LinearStar
import Canon.Lemmas.Geometry.OrthoschemeCone.LoopHeight
import Canon.Lemmas.Geometry.OrthoschemeCone.LowRankLoops

/-!
# Short loops turn

Let the interval embed into the subspaces with its grading. If along a short loop all stars were
closed under intersections and sums, its lines would be local geodesics of the cone of subspaces,
along which the pairing with a point is concave. So the pairing of the points at `u` and `u + t`
would be `cos t` for `|t| < π`, against the period of less than `2 π`.

## Main results

* `Geometry.OrthoschemeCone.exists_not_closed_of_isShortLoop`: some star is not closed.
-/

open Set Function Module Real

namespace Geometry.OrthoschemeCone

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype (Submodule K V)] {N : ℕ} (hV : finrank K V = N)
include hV

omit [Fintype (Submodule K V)] in
/-- Through any subspace and any chain there is an apartment, as the concavity of heights
wants it. -/
theorem exists_height_apartment (W : Submodule K V) (C : Set (Submodule K V))
    (hC : IsChain (· ≤ ·) C) :
    ∃ (β : Finset (Fin N) → Submodule K V) (A : Finset (Fin N)),
      IsApartment subspaceRank ⊥ ⊤ β ∧ C ⊆ range β ∧
        (∀ B, (subspaceRank (W ⊓ β B) : ℝ) = (A ∩ B).card) ∧
        ∀ B₁ B₂, B₁ ⊆ B₂ → β (B₁ ∪ (A ∩ B₂)) = β B₁ ⊔ (W ⊓ β B₂) := by
  obtain ⟨β, hβ, hsub, hinter, hunion⟩ :=
    exists_subspace_apartment hV (Set.subsingleton_singleton (a := W)).isChain hC
  obtain ⟨A, hA⟩ := hsub (.inl rfl)
  exact ⟨β, A, hβ, subset_union_right.trans hsub,
    fun B => by rw [← hA, ← hinter, hβ.rank], fun B₁ B₂ _ => by rw [hunion, hinter, hA]⟩

/-- On the coordinates of sum zero the pairing with a point is concave along local geodesics. -/
theorem concaveOn_pairing (x : OrthoschemeCone N subspaceRank (⊥ : Submodule K V) ⊤)
    {γ : ℝ → OrthoschemeCone N subspaceRank (⊥ : Submodule K V) ⊤} {v : ℝ}
    (hγ : Metric.IsLocalGeodesicOn γ v univ) (h0 : ∀ s, ∑ i, vec (γ s) i = 0) :
    ConcaveOn ℝ univ fun s => pairing x (γ s) := by
  classical
  have hN := subspaceRank_le (K := K) hV
  have hterm : ∀ z, ConcaveOn ℝ univ fun s =>
      x.weight z * height (fun W => (subspaceRank (z ⊓ W) : ℝ)) (γ s) := fun z => by
    rcases eq_or_ne z ⊤ with rfl | hz
    · simp only [top_inf_eq, height_rank_eq_sum_vec hN (finrank_bot K V), h0, mul_zero]
      exact concaveOn_const _ convex_univ
    · exact (concaveOn_height (k := fun z₁ z₂ => z₁ ⊔ (z ⊓ z₂)) strictMono_subspaceRank hN
        (fun C hC _ => exists_height_apartment hV z C hC) convex_univ hγ).smul (x.nonneg z hz)
  refine Finset.induction_on (motive := fun T => ConcaveOn ℝ univ fun s =>
    ∑ z ∈ T, x.weight z * height (fun W => (subspaceRank (z ⊓ W) : ℝ)) (γ s))
    (Finset.univ : Finset (Submodule K V)) ?_ fun z T hz ih => ?_
  · simpa using concaveOn_const (0 : ℝ) convex_univ
  · simp only [Finset.sum_insert hz]
    exact (hterm z).add ih

omit [FiniteDimensional K V] hV in
/-- The pairing is linear in the weights of each point. -/
theorem pairing_mul {p p' q q' : OrthoschemeCone N subspaceRank (⊥ : Submodule K V) ⊤} {c d : ℝ}
    (hp : ∀ z, p'.weight z = c * p.weight z) (hq : ∀ z, q'.weight z = d * q.weight z) :
    pairing p' q' = c * d * pairing p q := by
  simp only [pairing, height, hp, hq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b : P}
  {φ : P → Submodule K V}

/-- **A short loop passes a star that is not closed.** For an embedding into the subspaces with
the dimension as grading, some time has two elements, comparable to all elements of weight there,
whose intersection or sum is no image. -/
theorem exists_not_closed_of_isShortLoop (hV : finrank K V = N) (hφ : IsLinearGrading r a b φ)
    {hr : StrictMono r} {hN : ∀ z, r z ≤ N} {θ : ℝ} {ζ : ℝ → Slice N r a b}
    (hζ : (sliceRadial hr hN).IsShortLoop θ ζ) (hG : Metric.HasGeodesics (Slice N r a b)) :
    ∃ t u v, (∀ f ∈ support (ζ t).1.weight, (u ≤ f ∨ f ≤ u) ∧ (v ≤ f ∨ f ≤ v)) ∧
      ¬ ∃ z z', φ z = φ u ⊓ φ v ∧ φ z' = φ u ⊔ φ v := by
  classical
  have := Fintype.ofFinite (Submodule K V)
  by_contra! hall
  have hclosed : ∀ t u v, (∀ f ∈ support (ζ t).1.weight, (u ≤ f ∨ f ≤ u) ∧ (v ≤ f ∨ f ≤ v)) →
      ∃ z z', φ z = φ u ⊓ φ v ∧ φ z' = φ u ⊔ φ v := fun t u v h => by simpa using hall t u v h
  set R := sliceRadial (a := a) (b := b) hr hN
  set L : ℝ → ℝ → Slice N r a b := fun m s =>
    R.scale √(1 + (0 + 1 * s) ^ 2) (ζ (m + arctan (0 + 1 * s)))
  have hw : ∀ m s W, (hφ.push (L m s).1).weight W =
      √(1 + s ^ 2) * (hφ.push (ζ (m + arctan s)).1).weight W := fun m s W => by
    simp only [IsLinearGrading.push, L, R, sliceRadial, scaleWeight, zero_add, one_mul,
      max_eq_left (sqrt_nonneg _)]
    by_cases hW : ∃ z, φ z = W
    · obtain ⟨z, rfl⟩ := hW
      simp [hφ.injective.extend_apply]
    · simp [extend_apply' _ _ _ hW]
  have hnorm : ∀ t, ‖vec (hφ.push (ζ t).1)‖ = 1 := fun t => by
    rw [hφ.vec_push]
    exact norm_vec_shortLoop hζ t
  have hvec : ∀ m s, ‖vec (hφ.push (L m s).1)‖ = √(1 + s ^ 2) := fun m s => by
    rw [hφ.vec_push]
    simp only [L, R, sliceRadial, vec_scaleWeight, zero_add, one_mul, norm_smul,
      norm_vec_shortLoop hζ, mul_one, max_eq_left (sqrt_nonneg _),
      Real.norm_of_nonneg (sqrt_nonneg _)]
  have hgeo : ∀ m, Metric.IsLocalGeodesicOn (fun s => hφ.push (L m s).1) 1 univ := fun m t _ => by
    obtain ⟨δ, hδ, hd⟩ := (hζ.isLocalGeodesicOn_line hG m 0 1 univ) t trivial
    obtain ⟨η, hη, hj⟩ := exists_forall_joined hr hN (L m t).1
    have hnear : ∀ u ∈ Metric.ball t (min δ η), Joined (L m t).1 (L m u).1 := fun u hu => hj _ (by
      have e := hd t ⟨trivial, Metric.mem_ball_self hδ⟩ u
        ⟨trivial, (Metric.ball_subset_ball (min_le_left _ _)) hu⟩
      rw [abs_one, one_mul] at e
      rw [← Subtype.dist_eq]
      refine e.trans_lt ?_
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (Metric.mem_ball.1 hu).trans_le (min_le_right _ _))
    refine ⟨min δ η, lt_min hδ hη, fun u hu w hw => ?_⟩
    rw [hφ.dist_push_push hV (hnear u hu.2) (hnear w hw.2) fun z z' h =>
      hclosed (m + arctan (0 + 1 * t)) z z' fun f hf => h f (by
        simpa [L, R, sliceRadial, scaleWeight, (sqrt_pos.2
          (show (0 : ℝ) < 1 + t ^ 2 by positivity)).ne'] using hf), ← Subtype.dist_eq]
    simpa [L] using hd u ⟨trivial, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩ w
      ⟨trivial, Metric.ball_subset_ball (min_le_left _ _) hw.2⟩
  have hline : ∀ m s₀ s, pairing (hφ.push (L m s₀).1) (hφ.push (L m s).1) = 1 + s₀ * s :=
    fun m s₀ s => by
    set x := hφ.push (L m s₀).1
    set F := fun s => pairing x (hφ.push (L m s).1)
    have hconc : ConcaveOn ℝ univ F := concaveOn_pairing hV x (hgeo m) fun u => by
      rw [hφ.vec_push]
      exact (L m u).2
    have hsq : ∀ u, dist x (hφ.push (L m u).1) ^ 2 = 2 + s₀ ^ 2 + u ^ 2 - 2 * F u := fun u => by
      rw [sq_dist_eq_pairing hV, hvec, hvec, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      ring
    have hlow : ∀ u, 1 + s₀ * u ≤ F u := fun u => by
      have := ((hgeo m).mono (subset_univ (Icc (min s₀ u) (max s₀ u)))).dist_le
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      rw [one_mul] at this
      nlinarith [hsq u, pow_le_pow_left₀ dist_nonneg this 2, sq_abs (s₀ - u)]
    obtain ⟨δ, hδ, hd⟩ := hgeo m s₀ trivial
    have heq : ∀ u ∈ Metric.ball s₀ δ, F u = 1 + s₀ * u := fun u hu => by
      have := hd s₀ ⟨trivial, Metric.mem_ball_self hδ⟩ u ⟨trivial, hu⟩
      rw [one_mul] at this
      nlinarith [hsq u, sq_abs (s₀ - u), congrArg (· ^ 2) this]
    refine le_antisymm ?_ (hlow s)
    rcases eq_or_ne s s₀ with rfl | hs
    · exact (heq _ (Metric.mem_ball_self hδ)).le
    -- a point `q` beyond `s₀` away from `s` has `s₀` between them
    have hpos : 0 < |s - s₀| := abs_pos.2 (sub_ne_zero.2 hs)
    set e := δ / (2 * |s - s₀|)
    have he : 0 < e := by positivity
    have hq : s₀ - e * (s - s₀) ∈ Metric.ball s₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos he]
      simp only [e]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h := hconc.2 (mem_univ s) (mem_univ (s₀ - e * (s - s₀)))
      (show (0 : ℝ) ≤ e / (1 + e) by positivity) (show (0 : ℝ) ≤ 1 / (1 + e) by positivity)
      (by field_simp; ring)
    simp only [smul_eq_mul] at h
    rw [show e / (1 + e) * s + 1 / (1 + e) * (s₀ - e * (s - s₀)) = s₀ by field_simp; ring,
      heq _ hq, heq _ (Metric.mem_ball_self hδ)] at h
    field_simp at h
    nlinarith
  have hcos : ∀ u t, |t| < π → pairing (hφ.push (ζ u).1) (hφ.push (ζ (u + t)).1) = cos t :=
    fun u t ht => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
    have hs : tan (t / 2) = sin (t / 2) / cos (t / 2) := tan_eq_sin_div_cos _
    have hc : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    set T := tan (t / 2)
    have hmul := hline (u + t / 2) (-T) T
    rw [pairing_mul (hw (u + t / 2) (-T)) (hw (u + t / 2) T), arctan_neg,
      arctan_tan (by linarith) (by linarith), add_neg_cancel_right, add_assoc, add_halves,
      neg_sq, mul_self_sqrt (by positivity)] at hmul
    have e : cos t = (1 - T ^ 2) / (1 + T ^ 2) := by
      rw [hs, show t = 2 * (t / 2) by ring, cos_two_mul, mul_div_cancel_left₀ _ two_ne_zero]
      have := sin_sq_add_cos_sq (t / 2)
      field_simp
      linear_combination (cos (t / 2) ^ 2 * 2) * this
    rw [e, eq_div_iff (by positivity)]
    linear_combination hmul
  have hpos := hζ.pos
  have hlt := hζ.lt_pi
  set ε := min θ (π - θ) / 2 with hε
  have hε0 : 0 < ε := half_pos (lt_min hpos (by linarith))
  have hεθ : ε < θ := by linarith [min_le_left θ (π - θ)]
  have hεπ : θ + ε < π := by linarith [min_le_right θ (π - θ)]
  have h₁ := hcos 0 (θ + ε) (by rw [abs_lt]; constructor <;> linarith)
  have h₂ := hcos 0 (-(θ - ε)) (by rw [abs_lt]; constructor <;> linarith)
  rw [show ζ (0 + (θ + ε)) = ζ (0 + -(θ - ε)) by
    rw [← hζ.periodic (0 + -(θ - ε))]; congr 1; ring, h₂, cos_neg] at h₁
  have := injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h₁
  linarith

end Geometry.OrthoschemeCone

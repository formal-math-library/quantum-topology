import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkInverse
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Links
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ProductLinks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Points

/-!
# Small arcs over moving points

When the points of the line move around a small arc, or the arc turns, the submanifolds with the arc
are joined over the motion of all points.

## Main results

* `SeidelSmith.IsArc.eventually_joinedAlong`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Filter Topology Metric
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff

noncomputable section

namespace SeidelSmith

section Links

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ} {p : Path x y}
  {K K' : Set (Slice m)} {a a' b b' : Slice m → ℝ}

/-- The gradings at the two ends of a link may be changed by an integer. -/
theorem LinkedAlong.add_int (h : LinkedAlong p K a K' a') (k : ℤ) (hb : ∀ y ∈ K, b y = a y + k)
    (hb' : ∀ y ∈ K', b' y = a' y + k) : LinkedAlong p K b K' b' := by
  obtain ⟨c, q, Φ, f, θ, hc, hq, H, hΦ, hf, h0, rfl, h1⟩ := h
  refine ⟨c, q, Φ, f, fun y r => θ y r + k, hc, hq, H, hΦ, ⟨hf.toIsPotentialPath,
    hf.continuousOn.add continuousOn_const, fun y hy r hr => ?_⟩, fun y hy => ?_, rfl,
    fun y hy => ?_⟩
  · have h2 : Circle.exp (2 * Real.pi * (θ y r + k)) = Circle.exp (2 * Real.pi * θ y r) :=
      Circle.exp_eq_exp.2 ⟨k, by ring⟩
    rw [h2]
    exact hf.hasSquaredPhase y hy r hr
  · exact (congrArg (· + (k : ℝ)) (h0 y hy)).trans (hb y hy).symm
  · rw [hb' _ (mem_image_of_mem _ hy), h1 y hy]

end Links

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {t : ℂ} {A : Set (Slice n)} {a : Slice n → ℝ} {α : ℝ}
  {b : Slice (n + 1) → ℝ}

/-- The gradings do not depend on the order of the pair. -/
theorem IsSumGrading.neg (h : IsSumGrading c (-t) A a α b) : IsSumGrading c t A a α b := by
  refine ⟨productSphere_neg c t A ▸ h.1, fun Q hQ N hN ht hN' => ?_⟩
  have h1 := h.2 Q hQ (-N) hN.neg (by rw [Matrix.trace_neg, ht, neg_zero])
    (by rw [neg_mul_neg, hN'])
  rwa [smul_neg, neg_smul, neg_neg] at h1

/-- There is a constant for the gradings of the sphere bundles. -/
theorem exists_exp_eq_productPhase (n : ℕ) :
    ∃ α ∈ Ico (0 : ℝ) 1, Circle.exp (2 * Real.pi * α) = productPhase n := by
  let t := Complex.arg (productPhase n) / (2 * Real.pi)
  refine ⟨Int.fract t, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have h1 : productPhase n = Circle.exp (2 * Real.pi * t) := by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  rw [h1, Circle.exp_eq_exp]
  exact ⟨-⌊t⌋, by rw [Int.fract]; push_cast; ring⟩

/-- **The constant between the gradings** is determined up to integers. -/
theorem IsSumGrading.exp_eq (hn : 1 ≤ n) (hc : Injective c) {η : ℝ} (hη : η ≠ 0)
    (h1 : ∀ k, c k ^ 2 ≠ (η : ℂ) ^ 2) (hA : A ⊆ fibre n c) (hA' : A.Nonempty)
    (ha : IsGrading (fibreVolume n) A a) (h : IsSumGrading c η A a α b) :
    Circle.exp (2 * Real.pi * α) = productPhase n := by
  obtain ⟨Q, hQ⟩ := hA'
  obtain ⟨v, hv⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  have hN := pauli_mul_self hv
  have h2 := h.1.2 _ ⟨Q, hQ, pauli v, conjTranspose_pauli v, trace_pauli v, hN, rfl⟩
  obtain ⟨B, -⟩ := id h2
  have h3 := phase_unique h2 (hasSquaredPhase_productSphere hn hc (ρ := η) (w := 1) (by simp)
    (Complex.ofReal_ne_zero.2 hη) h1 hA hQ (conjTranspose_pauli v) (trace_pauli v) hN (ha.2 Q hQ)
    rfl ((Module.finrank_eq_card_basis B).trans (Fintype.card_fin _)))
  rw [h.2 Q hQ _ (conjTranspose_pauli v) (trace_pauli v) hN, one_pow, mul_one, mul_add,
    Circle.exp_add, mul_comm] at h3
  exact mul_right_cancel h3

/-- The carriers are exact for the flat potential. -/
theorem GradedSubmanifold.exists_primitive (A : GradedSubmanifold n) :
    ∃ k : Slice n → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ A.carrier, ∀ v ∈ tangent A.carrier y,
      liouvilleForm y v = fderiv ℝ k y v := by
  obtain ⟨k, hk, h⟩ := A.isExactPath.exact
  refine ⟨k 0, hk.comp (contDiff_prodMk_right 0), fun y hy v hv => ?_⟩
  have h1 := h 0 (left_mem_Icc.2 zero_le_one) y hy v hv
  rwa [fderiv_id, ContinuousLinearMap.id_apply] at h1

theorem GradedSubmanifold.nonempty (A : GradedSubmanifold n) : A.carrier.Nonempty := by
  obtain ⟨f, -, -, -, h, -⟩ := A.isSpherePower
  have h1 : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  exact ⟨_, h.mapsTo (x := fun _ => h1.some) fun _ _ => h1.some_mem⟩

theorem GradedSubmanifold.subset_fibre (A : GradedSubmanifold n) :
    A.carrier ⊆ fibre n fun k => (symmetricPoints n k : ℂ) :=
  fun _ hy => A.isExactPath.mapsTo 0 (left_mem_Icc.2 zero_le_one) hy

theorem centred_sub_const (hn : 1 ≤ n) (μ : Fin (2 * n) → ℂ) (w : ℂ) :
    centred (fun k => μ k - w) = centred μ := by
  funext k
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [centred, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The fibres do not change when all points are moved by one vector. -/
theorem fibre_sub_const (hn : 1 ≤ n) (μ : Fin (2 * n) → ℂ) (w : ℂ) :
    fibre n (fun k => μ k - w) = fibre n μ := by
  rw [← fibre_centred hn, ← fibre_centred hn μ, centred_sub_const hn]

/-- The points as seen from a gap are distinct and far from zero. -/
theorem injective_sub_gap (n i : ℕ) :
    Injective fun k => ((symmetricPoints n k - gap n i : ℝ) : ℂ) := fun k l h =>
  (strictMono_symmetricPoints n).injective (by simpa using h)

theorem sq_ne_sq_sub_gap {i : ℕ} {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (k : Fin (2 * n)) :
    ((symmetricPoints n k - gap n i : ℝ) : ℂ) ^ 2 ≠ (η : ℂ) ^ 2 := fun h => by
  have h1 : (symmetricPoints n k - gap n i) ^ 2 = η ^ 2 := by exact_mod_cast h
  obtain ⟨h2, h3⟩ := hη
  rcases lt_or_ge k.val i with h4 | h4
  · nlinarith [symmetricPoints_sub_gap_le k h4]
  · nlinarith [le_symmetricPoints_sub_gap k h4]

theorem sub_gap_ne_zero (i : ℕ) (k : Fin (2 * n)) : symmetricPoints n k - gap n i ≠ 0 := by
  rcases lt_or_ge k.val i with h | h
  · linarith [symmetricPoints_sub_gap_le k h]
  · linarith [le_symmetricPoints_sub_gap k h]

theorem fibre_sub_gap (hn : 1 ≤ n) (i : ℕ) :
    fibre n (fun k => ((symmetricPoints n k - gap n i : ℝ) : ℂ)) =
      fibre n fun k => (symmetricPoints n k : ℂ) := by
  refine Eq.trans ?_ (fibre_sub_const hn _ (gap n i : ℂ))
  congr 1
  funext k
  push_cast
  rfl

/-- **Small arcs move along** with the other points and may turn. -/
theorem IsArc.eventually_joinedAlong (hn : 1 ≤ n) {i j : ℕ} {A B : GradedSubmanifold n}
    {L M : GradedSubmanifold (n + 1)} (h : IsArc i A L) (h' : IsArc j B M)
    {c : ℝ → Fin (2 * n) → ℂ} (hc : ContDiff ℝ ∞ c)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (c s) ∧ ∀ k, c s k ≠ 0)
    (h0 : c 0 = fun k => ((symmetricPoints n k - gap n i : ℝ) : ℂ)) {e : Equiv.Perm (Fin (2 * n))}
    (h1 : c 1 = (fun k => ((symmetricPoints n k - gap n j : ℝ) : ℂ)) ∘ e) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) {m : ℤ} (hφ1 : φ 1 = m)
    (H : AreJoined (fibreVolume n) (fun s => fibre n (c s)) A.carrier A.grading B.carrier
      B.grading) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x y u v : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ}
      {p : Path x u} {w : Path x y} {q : Path y v},
      HasTrace (fun s k => ((1 - s) * arcPoints n i η k + s * symmetricPoints (n + 1) k : ℝ)) p →
      HasTrace (fun s => movingPair c (fun _ => 1) φ (s, η)) w →
      HasTrace (fun s k => ((1 - s) * arcPoints n j η k + s * symmetricPoints (n + 1) k : ℝ)) q →
      JoinedAlong ((p.symm.trans w).trans q) L.carrier L.grading M.carrier (M.shift m).grading := by
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  filter_upwards [h, h', eventually_linkedAlong_pairVector (ρ := fun _ => 1) hn hc hi contDiff_const
    (fun _ _ => one_ne_zero) hφ H, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with η hL hM hw hη x y u v p w q hp hw' hq
  obtain ⟨α, hα, b, hb, hL⟩ := hL hp
  obtain ⟨α', hα', b', hb', hM⟩ := hM hq
  have e0 : pairVector (fun _ => 1) φ 0 = 1 := by simp [pairVector, hφ0]
  rw [e0, mul_one, h0] at hw
  obtain ⟨b'', hw, hb''⟩ := hw hw' hb
  -- the pair at the end
  have e1 : pairVector (fun _ => 1) φ 1 = 1 ∨ pairVector (fun _ => 1) φ 1 = -1 := by
    have h2 : pairVector (fun _ => 1) φ 1 ^ 2 = 1 := by
      have h3 : Circle.exp (2 * Real.pi * m) = 1 := Circle.exp_two_pi_mul_int m
      have h4 : Circle.exp (Real.pi * m) ^ 2 = 1 := by
        rw [← h3, sq, ← Circle.exp_add]
        congr 1
        ring
      simp only [pairVector, hφ1, Complex.ofReal_one, one_mul]
      exact_mod_cast congrArg (fun z : Circle => (z : ℂ)) h4
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (h2.trans (one_pow 2).symm)
  have h2 : IsSumGrading (fun k => ((symmetricPoints n k - gap n j : ℝ) : ℂ)) η B.carrier B.grading
      (α + m) b'' ∧ productSphere (c 1) (η * pairVector (fun _ => 1) φ 1) B.carrier =
        productSphere (fun k => ((symmetricPoints n k - gap n j : ℝ) : ℂ)) η B.carrier := by
    have h3 : ∑ k, c 1 k = ∑ k, ((symmetricPoints n k - gap n j : ℝ) : ℂ) := by
      rw [h1]
      exact Equiv.sum_comp e fun k => ((symmetricPoints n k - gap n j : ℝ) : ℂ)
    rw [hφ1, hφ0, sub_zero] at hb''
    rw [productSphere_congr h3]
    rcases e1 with e1 | e1 <;> rw [e1] at hb'' ⊢
    · rw [mul_one] at hb'' ⊢
      exact ⟨hb''.congr h3, rfl⟩
    · rw [mul_neg_one] at hb'' ⊢
      exact ⟨(hb''.congr h3).neg, productSphere_neg _ _ _⟩
  rw [h2.2] at hw
  -- the constants
  obtain rfl : α' = α := by
    have h3 := (hb'.exp_eq hn (injective_sub_gap n j) hη.1.ne' (sq_ne_sq_sub_gap hη)
      (fibre_sub_gap hn j ▸ B.subset_fibre) B.nonempty B.isGrading).trans
        (hb.exp_eq hn (injective_sub_gap n i) hη.1.ne' (sq_ne_sq_sub_gap hη)
          (fibre_sub_gap hn i ▸ A.subset_fibre) A.nonempty A.isGrading).symm
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h3
    have hk : α' = α + k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have h4 : (k : ℝ) < 1 := by linarith [hα.1, hα'.2]
    have h5 : (-1 : ℝ) < k := by linarith [hα.2, hα'.1]
    have h6 : k < 1 := by exact_mod_cast h4
    have h7 : -1 < k := by exact_mod_cast h5
    rw [hk, show k = 0 by omega, Int.cast_zero, add_zero]
  have hM' := hM.add_int m (b := b'') (b' := (M.shift m).grading) (fun y hy => ?_) fun y _ => rfl
  · exact ((hL.symm.trans hw).trans hM').joinedAlong (by omega) L.exists_primitive
      M.exists_primitive
  · obtain ⟨Q, hQ, N, hN, ht, hN', rfl⟩ := hy
    rw [h2.1.2 Q hQ N hN ht hN', hb'.2 Q hQ N hN ht hN', add_assoc]

end SeidelSmith

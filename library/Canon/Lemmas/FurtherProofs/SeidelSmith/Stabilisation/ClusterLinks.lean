import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.PairMotions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CollisionLinks
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Links
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.RoundLinks

/-!
# Links of spheres for three close points

## Main results

* `SeidelSmith.eventually_linkedAlong_left`, `SeidelSmith.eventually_linkedAlong_right`: a third
  point joins a small pair from the left and from the right.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Polynomial
open FurtherProofs.SeidelSmith Set SymplecticKhovanov Topology
open scoped ContDiff

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {ε δ : ℝ} {c : ℝ → Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {κ : ℝ → ℂ}

/-- In the end the poles are the points where the two bundles of spheres meet. -/
theorem IsCollision.collisionPoint_pole (h : IsCollision ε δ c k₀ κ) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 4) {i : Fin n} (hi : k₀.val = i.val) (hc : c 1 = withPoint i 0) {Q : Slice n}
    (hQ : Q ∈ fibre n (c 1)) : collisionPoint ε δ η c k₀ κ 1
      (Q, poleVector (-ε) (movingProjection c k₀ κ (1, Q))) = clusterCore i η Q := by
  have hn : 1 ≤ n := by omega
  obtain ⟨h1, h2⟩ := h.movingProjection_spec hn (right_mem_Icc.2 zero_le_one) hQ
  have h3 := splitPauli_poleVector h1 h2 (-ε)
  have h4 := norm_poleVector h1 h2 (by rcases h.sign with rfl | rfl <;> simp : -ε = 1 ∨ -ε = -1)
  rw [h.movingProjection_one hi hc] at h1 h2 h3 h4 ⊢
  rw [h.collisionPoint_one hn hη hη' hi hc (z := (Q, poleVector (-ε) (coreProjection i Q)))
    ⟨hQ, mem_sphere_zero_iff_norm.2 h4⟩, clusterCore, clusterMatrix]
  dsimp only
  rw [splitEntry_pole h1 h2 h3, blockMatrix_pole (mul_self_of_trace_eq_one h1 h2) h3]
  simp

/-- **A third point joins a small pair.** -/
theorem IsCollision.eventually_linkedAlong_cluster (h : IsCollision ε δ c k₀ κ) {i : Fin n}
    (hi : k₀.val = i.val) (hc : c 1 = withPoint i 0) {c' : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ}
    (hc' : ContDiff ℝ ∞ c') (hcc : ∀ x, ∏ k, (X - C (c' x k)) =
      collisionPolynomial ε δ x.2 x.1 * ∏ k ∈ Finset.univ.erase k₀, (X - C (c x.1 k)))
    (hc0 : ∀ η, c' (0, η) = insertPair (c 0) (-η : ℂ) η) {A A' : Set (Slice n)}
    {a a' : Slice n → ℝ} (hA : AreJoined (fibreVolume n) (fun s => fibre n (c s)) A a A' a') :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
      HasTrace (fun s => c' (s, η)) p → ∀ {b : Slice (n + 1) → ℝ} {α : ℝ},
      IsSumGrading (c 0) η A a α b → ∃ b', LinkedAlong p (productSphere (c 0) η A) b
        (clusterSphere i ε η A') b' ∧ ∀ Q ∈ A', |b' (clusterCore i η Q) - (a' Q + α)| < 1 / 4 := by
  have hn : 1 ≤ n := by omega
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨f, θ, hf, hf0, hf1, hf2⟩ := hA
  have hA : AreJoined (fibreVolume n) (fun s => fibre n (c s)) A a A' a' :=
    ⟨f, θ, hf, hf0, hf1, hf2⟩
  have hk : ∀ k, c 0 k ≠ 0 := fun k => by
    by_cases hk : k = k₀
    · rw [hk, h.apply_eq, Ne, Complex.ofReal_eq_zero, neg_eq_zero, sub_zero, mul_one]
      exact mul_ne_zero (by rcases h.sign with h2 | h2 <;> simp [h2])
        (by linarith [h.mem_Icc.1] : 0 < δ).ne'
    · exact h.ne_zero 0 h0 k hk
  filter_upwards [eventually_linkedAlong_splitSphere hn (h.injective 0 h0) hk k₀
    hf.toIsExactPath.start hA.isGrading_left (show (0 : ℝ) < 1 / 16 by norm_num),
    h.eventually_linkedAlong hn hc' hcc hA (show (0 : ℝ) < 1 / 16 by norm_num) (by norm_num),
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η H₁ H₂ hη x y p hp b α hb
  obtain ⟨b₁, hL₁, hb₁⟩ := H₁ (x := x)
    (by simpa only [hc0, p.source, Icc.coe_zero] using hp 0) hb
  have hA0 : A ⊆ fibre n (c 0) := fun Q hQ => by
    have h2 := hf.mapsTo 0 h0 hQ
    rwa [hf.zero Q hQ] at h2
  rw [← h.image_zero hn hη.1 hη.2 hA0] at hL₁
  have hε : -ε = 1 ∨ -ε = -1 := by rcases h.sign with rfl | rfl <;> simp
  have hb₁' : ∀ Q ∈ A, |b₁ (collisionPoint ε δ η c k₀ κ 0
      (Q, poleVector (-ε) (movingProjection c k₀ κ (0, Q)))) - (a Q + α)| ≤ 1 / 16 := fun Q hQ => by
    obtain ⟨h2, h3⟩ := h.movingProjection_spec hn h0 (hA0 hQ)
    have h4 := mem_sphere_zero_iff_norm.2 (norm_poleVector h2 h3 hε)
    rw [h.collisionPoint_zero hn hη.1 hη.2
      (z := (Q, poleVector (-ε) (movingProjection c k₀ κ (0, Q)))) ⟨hA0 hQ, h4⟩]
    exact hb₁ Q hQ _ h4
  obtain ⟨b₂, hL₂, hb₂⟩ := H₂ hp hL₁.isGrading
  have hA1 : A' ⊆ fibre n (c 1) := hf1 ▸ (hf.mapsTo 1 h1).image_subset
  rw [h.image_one hn hη.1 hη.2 hi hc hA1] at hL₂
  obtain ⟨d, q, Φ, e, Θ, hd, hq, hqp, hL⟩ := hL₁.trans hL₂
  refine ⟨b₂, ⟨d, q, Φ, e, Θ, hd, hq, hqp.trans (Path.Homotopic.refl_trans p), hL⟩, fun Q hQ => ?_⟩
  rw [← h.collisionPoint_pole hη.1 hη.2 hi hc (hA1 hQ)]
  exact (hb₂ (-ε) hε hb₁' Q hQ).trans_lt (by norm_num)

variable {i : Fin n}

/-- The polynomial of three close points and the other ones. -/
theorem prod_insertPair_withPoint (i : Fin n) (w w' p q : ℂ) :
    ∏ k, (X - C (insertPair (withPoint i w) p q k)) = (X - C w) * (X - C q) * (X - C p) *
      ∏ k ∈ Finset.univ.erase (⟨i.val, by omega⟩ : Fin (2 * n)), (X - C (withPoint i w' k)) := by
  refine (prod_insertPair (fun z : ℂ => (X - C z : ℂ[X])) _ p q).trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨i.val, by omega⟩ : Fin (2 * n))),
    withPoint_of_eq rfl, Finset.prod_congr rfl fun k hk => by
      have h1 : k.val ≠ i.val := fun h1 => Finset.ne_of_mem_erase hk (Fin.ext h1)
      rw [withPoint_of_ne h1, ← withPoint_of_ne (w := w') h1]]
  ring

/-- One of the symmetric points moves to zero. -/
theorem exists_isCollision (hi : i.val + 1 = n) (hε : ε = 1 ∨ ε = -1)
    (hδ : δ ∈ Icc (1 / 2 : ℝ) 1) (h1 : -(ε * δ) < 1) : ∃ κ, IsCollision ε δ
      (fun s => withPoint i ((-(ε * (δ * (1 - s))) : ℝ) : ℂ)) ⟨i.val, by omega⟩ κ := by
  have h2 : ContDiff ℝ ∞ fun s : ℝ => withPoint i ((-(ε * (δ * (1 - s))) : ℝ) : ℂ) :=
    contDiff_withPoint (Complex.ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => -(ε * (δ * (1 - s)))))
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1, Injective (withPoint i ((-(ε * (δ * (1 - s))) : ℝ) : ℂ)) :=
    fun s hs => injective_withPoint hi (by
      rw [Complex.ofReal_re]
      have h4 := mul_nonneg (by linarith [hδ.1] : 0 ≤ δ) hs.1
      have h5 := mul_nonneg (by linarith [hδ.1] : 0 ≤ δ) (sub_nonneg.2 hs.2)
      rcases hε with rfl | rfl <;> constructor <;> nlinarith [hδ.2])
  obtain ⟨κ, hκ, hκ'⟩ := exists_contDiff_rootWeight h2 h3 ⟨i.val, by omega⟩
  refine ⟨κ, hε, hδ, h2, h3, fun s _ k hk => ?_, fun s => withPoint_of_eq rfl, hκ, hκ'⟩
  rw [withPoint_of_ne fun h => hk (Fin.ext h), Ne, Complex.ofReal_eq_zero]
  intro h
  have h4 := one_le_sq_symmetricPoints k
  rw [h] at h4
  norm_num at h4

/-- **Collision with the pair from the left.** -/
theorem eventually_linkedAlong_left (i : Fin n) (hi : i.val + 1 = n) {A A' : Set (Slice n)}
    {a a' : Slice n → ℝ} (h : AreJoined (fibreVolume n)
      (fun s => fibre n (withPoint i ((s - 1 : ℝ) : ℂ))) A a A' a') :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
      HasTrace (fun s => insertPair (withPoint i (-(1 - s) - s * η : ℝ))
        ((-(1 - s) * η : ℝ) : ℂ) η) p → ∀ {b : Slice (n + 1) → ℝ} {α : ℝ},
      IsSumGrading (withPoint i ((-1 : ℝ) : ℂ)) η A a α b →
        ∃ b', LinkedAlong p (productSphere (withPoint i ((-1 : ℝ) : ℂ)) η A) b
          (clusterSphere i 1 η A') b' ∧
            ∀ Q ∈ A', |b' (clusterCore i η Q) - (a' Q + α)| < 1 / 4 := by
  obtain ⟨κ, hκ⟩ := exists_isCollision hi (Or.inl rfl) (δ := 1) ⟨by norm_num, le_rfl⟩ (by norm_num)
  have h1 : (fun s : ℝ => withPoint i ((-(1 * (1 * (1 - s))) : ℝ) : ℂ)) =
      fun s => withPoint i ((s - 1 : ℝ) : ℂ) := by
    funext s
    congr 2
    ring
  rw [h1] at hκ
  have h2 := hκ.eventually_linkedAlong_cluster rfl (by simp)
    (c' := fun x => insertPair (withPoint i (-(1 - x.1) - x.1 * x.2 : ℝ))
        ((-(1 - x.1) * x.2 : ℝ) : ℂ) x.2)
    (contDiff_insertPair (contDiff_withPoint (Complex.ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => -(1 - x.1) - x.1 * x.2)))
      (Complex.ofRealCLM.contDiff.comp
        (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => -(1 - x.1) * x.2))
      (Complex.ofRealCLM.contDiff.comp contDiff_snd))
    (fun x => (prod_insertPair_withPoint i _ _ _ _).trans (congrArg (· * _) ?_)) (fun η => ?_) h
  · simpa using h2
  · rw [collisionPolynomial]
    push_cast
    simp only [C_sub, C_add, C_mul, C_neg, C_1]
    ring
  · simp

/-- **Collision with the pair from the right.** -/
theorem eventually_linkedAlong_right (i : Fin n) (hi : i.val + 1 = n) {A A' : Set (Slice n)}
    {a a' : Slice n → ℝ} (h : AreJoined (fibreVolume n)
      (fun s => fibre n (withPoint i (((1 - s) / 2 : ℝ) : ℂ))) A a A' a') :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
      HasTrace (fun s => insertPair (withPoint i ((1 - s) / 2 + s * η : ℝ))
        (-η : ℂ) (((1 - s) * η : ℝ) : ℂ)) p → ∀ {b : Slice (n + 1) → ℝ} {α : ℝ},
      IsSumGrading (withPoint i ((1 / 2 : ℝ) : ℂ)) η A a α b →
        ∃ b', LinkedAlong p (productSphere (withPoint i ((1 / 2 : ℝ) : ℂ)) η A) b
          (clusterSphere i (-1) η A') b' ∧
            ∀ Q ∈ A', |b' (clusterCore i η Q) - (a' Q + α)| < 1 / 4 := by
  obtain ⟨κ, hκ⟩ := exists_isCollision hi (Or.inr rfl) (δ := 1 / 2) ⟨le_rfl, by norm_num⟩
    (by norm_num)
  have h1 : (fun s : ℝ => withPoint i ((-(-1 * (1 / 2 * (1 - s))) : ℝ) : ℂ)) =
      fun s => withPoint i (((1 - s) / 2 : ℝ) : ℂ) := by
    funext s
    congr 2
    ring
  rw [h1] at hκ
  have h2 := hκ.eventually_linkedAlong_cluster rfl (by simp)
    (c' := fun x => insertPair (withPoint i ((1 - x.1) / 2 + x.1 * x.2 : ℝ)) (-x.2 : ℂ)
      (((1 - x.1) * x.2 : ℝ) : ℂ))
    (contDiff_insertPair (contDiff_withPoint (Complex.ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.1) / 2 + x.1 * x.2)))
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).neg (Complex.ofRealCLM.contDiff.comp
        (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.1) * x.2)))
    (fun x => (prod_insertPair_withPoint i _ _ _ _).trans (congrArg (· * _) ?_)) (fun η => ?_) h
  · simpa using h2
  · rw [collisionPolynomial]
    push_cast
    simp only [div_eq_mul_inv, one_mul, C_sub, C_add, C_mul, C_neg, C_1]
    ring
  · simp

end SeidelSmith

import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Collision
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.BlockPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreCharts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.SphereStage

/-!
# Spheres over a segment while a third point joins the pair

## Main definitions

* `SeidelSmith.IsCollision`: a point of the configuration moves to zero.
* `SeidelSmith.collisionSphere`: the matrices of the spheres.
* `SeidelSmith.collisionPoint`: the points of the bundles of spheres.

## Main results

* `SeidelSmith.signedChart_collisionSphere_mem_fibre`
* `SeidelSmith.IsCollision.eventually_exists_path`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Polynomial
open FurtherProofs.SeidelSmith Set SymplecticKhovanov Topology
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

/-- A change of sign of the blocks on the kernel of `P`. -/
theorem mul_blockMatrix {P N : Matrix (Fin 2) (Fin 2) ℂ} {a e β γ : ℝ} (hP : P * P = P) (ε : ℝ) :
    (P + ε • (1 - P)) * blockMatrix P N a e β γ = blockMatrix P N (ε * a) e β (ε * γ) := by
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  rw [blockMatrix, blockMatrix]
  generalize 1 - P = R at h1 h2 h3 ⊢
  have h1' : ∀ x, P * (R * x) = 0 := fun x => by rw [← mul_assoc, h1, zero_mul]
  have h2' : ∀ x, R * (P * x) = 0 := fun x => by rw [← mul_assoc, h2, zero_mul]
  have h3' : ∀ x, R * (R * x) = R * x := fun x => by rw [← mul_assoc, h3]
  have h4' : ∀ x, P * (P * x) = P * x := fun x => by rw [← mul_assoc, hP]
  simp only [mul_add, add_mul, mul_assoc, Matrix.mul_smul, Matrix.smul_mul, h1, h1', h2, h2', h3,
    h3', hP, h4', smul_zero, add_zero, zero_add]
  module

/-- The matrices of spheres over a compact set are bounded by their entries. -/
theorem exists_norm_blockMatrix_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : IsCompact K) {P : X → Matrix (Fin 2) (Fin 2) ℂ} {v : X → EuclideanSpace ℝ (Fin 3)}
    (hP : ContDiff ℝ ∞ P) (hv : ContDiff ℝ ∞ v) :
    ∃ M : ℝ, ∀ x ∈ K, ∀ {a e β γ r : ℝ}, |a| ≤ r → |e| ≤ r → |β| ≤ r → |γ| ≤ r →
      ‖blockMatrix (P x) (splitPauli (P x) (v x)) a e β γ‖ ≤ r * M := by
  have h1 := contDiff_splitPauli.comp (hP.prodMk hv)
  have h2 : ContDiff ℝ ∞ fun x => 1 - P x := contDiff_const.sub hP
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((((h2.continuous.norm.add
    hP.continuous.norm).add ((hP.mul h1).mul h2).continuous.norm).add
      ((h2.mul h1).mul hP).continuous.norm).continuousOn)
  refine ⟨M, fun x hx a e β γ r ha he hβ hγ => ?_⟩
  have h3 : ∀ {a : ℝ} (m : Matrix (Fin 2) (Fin 2) ℂ), |a| ≤ r → ‖a • m‖ ≤ r * ‖m‖ := fun m ha =>
    (norm_smul_le _ m).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg m))
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h3 _ ha) (h3 _ he))) (h3 _ hβ))) (h3 _ hγ))).trans ?_
  rw [← mul_add, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x hx)) ((abs_nonneg a).trans ha)

/-- The matrices of the spheres over the segment between the two points of the pair. -/
def collisionSphere {V : Type} (ε δ η : ℝ) (P : ℝ × V → Matrix (Fin 2) (Fin 2) ℂ) :
    ℝ × (V × EuclideanSpace ℝ (Fin 3)) → Matrix (Fin 2) (Fin 2) ℂ :=
  entrySphere (collisionWeight δ) (collisionEntry ε η) (collisionCorner ε δ η)
    (collisionBlock ε δ η) P

/-- The three moving points. -/
def collisionPolynomial (ε δ η s : ℝ) : ℂ[X] :=
  (X + C ((ε * (δ * (1 - s) + s * η) : ℝ) : ℂ)) * (X - C ((ε * η : ℝ) : ℂ)) *
    (X + C ((ε * ((1 - s) * η) : ℝ) : ℂ))

variable {ε δ η : ℝ}

theorem collisionPolynomial_eq (hε : ε = 1 ∨ ε = -1) (hδ : 1 / 2 ≤ δ) (hη : 0 < η)
    (hη' : η ≤ 1 / 4) {x : ℝ × ℝ} (hx : x.1 ∈ Icc (0 : ℝ) 1) (hx' : |x.2| ≤ 1) :
    (X - C ((-(ε * (δ * (1 - x.1))) : ℝ) : ℂ)) *
        (X ^ 2 - C (((ε * collisionEntry ε η x : ℝ) : ℂ) ^ 2)) +
      C ((collisionCorner ε δ η x : ℝ) : ℂ) * X +
      C (((ε * collisionEntry ε η x * collisionCorner ε δ η x + collisionBlock ε δ η x *
        (ε * (collisionWeight δ (x.1, collisionEntry ε η x) * collisionBlock ε δ η x)) *
          (x.2 ^ 2 - 1) : ℝ) : ℂ)) = collisionPolynomial ε δ η x.1 := by
  have h1 := collisionWeight_mul_sq hε hδ hη hη' hx hx'
  have h2 : ε * collisionEntry ε η x * collisionCorner ε δ η x + collisionBlock ε δ η x *
      (ε * (collisionWeight δ (x.1, collisionEntry ε η x) * collisionBlock ε δ η x)) *
        (x.2 ^ 2 - 1) = ε * (δ * (1 - x.1) * collisionEntry ε η x ^ 2 -
          (δ * (1 - x.1) + x.1 * η) * ((1 - x.1) * η ^ 2)) := by
    have h3 : ε * ((x.2 ^ 2 - 1) * (((2 - x.1) * η / 2) ^ 2 * collisionGap ε δ η x)) =
        ε * (δ * (1 - x.1) * collisionEntry ε η x ^ 2 - (δ * (1 - x.1) + x.1 * η) *
          ((1 - x.1) * η ^ 2)) - ε * collisionEntry ε η x * collisionCorner ε δ η x := by
      simp only [collisionGap, collisionCorner, collisionEntry]
      rcases hε with rfl | rfl <;> ring
    linear_combination ε * (x.2 ^ 2 - 1) * h1 + h3
  rw [h2, collisionPolynomial, collisionCorner]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_one, C_mul, C_sub, C_add, C_neg, C_pow, C_1]
  rcases hε with rfl | rfl
  · rw [Complex.ofReal_one, C_1]
    ring
  · rw [Complex.ofReal_neg, Complex.ofReal_one, C_neg, C_1]
    ring

variable {n : ℕ}

/-- **The points of the spheres lie in the fibres.** -/
theorem signedChart_collisionSphere_mem_fibre (hn : 1 ≤ n) (hε : ε = 1 ∨ ε = -1) (hδ : 1 / 2 ≤ δ)
    (hη : 0 < η) (hη' : η ≤ 1 / 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {c : Fin (2 * n) → ℂ}
    (hc : Injective c) {k₀ : Fin (2 * n)} (hk : c k₀ = ((-(ε * (δ * (1 - s))) : ℝ) : ℂ))
    {Q : Slice n} (hQ : Q ∈ fibre n c) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    {P : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P (s, Q) = rootProjection (place c) (c k₀) (rootWeight c k₀) Q)
    {c' : Fin (2 * (n + 1)) → ℂ} (hc' : ∏ k, (X - C (c' k)) =
      collisionPolynomial ε δ η s * ∏ k ∈ Finset.univ.erase k₀, (X - C (c k))) :
    signedChart ε (place c) (c k₀) (rootWeight c k₀) (Q, collisionSphere ε δ η P (s, (Q, v))) ∈
      fibre (n + 1) c' := by
  obtain ⟨h1, h2⟩ := rootProjection_spec hn hc hQ k₀
  rw [signedChart, collisionSphere, entrySphere]
  dsimp only
  rw [hP, mul_blockMatrix (mul_self_of_trace_eq_one h1 h2)]
  refine (cubicChart_mem_fibre hn hc hQ
    (P := rootProjection (place c) (c k₀) (rootWeight c k₀) Q) rfl ?_).2
  generalize rootProjection (place c) (c k₀) (rootWeight c k₀) Q = P' at h1 h2 ⊢
  obtain ⟨h3, h4, -⟩ := splitPauli_spec P' hv
  obtain ⟨h5, h6⟩ := splitEntry_spec h1 h2 hv
  rw [hc', (trace_mul_blockMatrix h1 h2).1, (trace_mul_blockMatrix h1 h2).2,
    det_blockMatrix h1 h2 h3 h4, h5, ← collisionPolynomial_eq hε hδ hη hη'
      (x := (s, splitEntry P' v)) hs h6, hk]
  push_cast
  rfl

/-- The point of index `k₀` of the configurations `c s` moves from `-ε δ` to zero, and `κ s` is the
inverse derivative of their polynomial there. -/
structure IsCollision (ε δ : ℝ) (c : ℝ → Fin (2 * n) → ℂ) (k₀ : Fin (2 * n)) (κ : ℝ → ℂ) :
    Prop where
  sign : ε = 1 ∨ ε = -1
  mem_Icc : δ ∈ Icc (1 / 2 : ℝ) 1
  contDiff : ContDiff ℝ ∞ c
  injective : ∀ s ∈ Icc (0 : ℝ) 1, Injective (c s)
  ne_zero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k ≠ k₀, c s k ≠ 0
  apply_eq : ∀ s, c s k₀ = ((-(ε * (δ * (1 - s))) : ℝ) : ℂ)
  contDiff_weight : ContDiff ℝ ∞ κ
  weight_eq : ∀ s ∈ Icc (0 : ℝ) 1, κ s = rootWeight (c s) k₀

/-- The projection to the kernel at the moving point. -/
def movingProjection (c : ℝ → Fin (2 * n) → ℂ) (k₀ : Fin (2 * n)) (κ : ℝ → ℂ) (x : ℝ × Slice n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  rootProjection (place (c x.1)) (c x.1 k₀) (κ x.1) x.2

/-- The points of the bundles of spheres. -/
def collisionPoint (ε δ η : ℝ) (c : ℝ → Fin (2 * n) → ℂ) (k₀ : Fin (2 * n)) (κ : ℝ → ℂ) (s : ℝ)
    (z : Slice n × EuclideanSpace ℝ (Fin 3)) : Slice (n + 1) :=
  signedChart ε (place (c s)) (c s k₀) (κ s)
    (z.1, collisionSphere ε δ η (movingProjection c k₀ κ) (s, z))

variable {c : ℝ → Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {κ : ℝ → ℂ} (h : IsCollision ε δ c k₀ κ)
include h

theorem IsCollision.movingProjection_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (Q : Slice n) :
    movingProjection c k₀ κ (s, Q) =
      rootProjection (place (c s)) (c s k₀) (rootWeight (c s) k₀) Q :=
  congrArg (fun w => rootProjection (place (c s)) (c s k₀) w Q) (h.weight_eq s hs)

theorem IsCollision.movingProjection_spec (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {Q : Slice n} (hQ : Q ∈ fibre n (c s)) : (movingProjection c k₀ κ (s, Q)).trace = 1 ∧
      (movingProjection c k₀ κ (s, Q)).det = 0 := by
  rw [h.movingProjection_eq hs]
  exact rootProjection_spec hn (h.injective s hs) hQ k₀

/-- **Spheres over a segment while a third point joins the pair.** -/
theorem IsCollision.eventually_exists_path (hn : 1 ≤ n) {c' : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ}
    (hc' : Continuous c') (hcc : ∀ x, ∏ k, (X - C (c' x k)) =
      collisionPolynomial ε δ x.2 x.1 * ∏ k ∈ Finset.univ.erase k₀, (X - C (c x.1 k)))
    {A : Set (Slice n)} {f : ℝ → Slice n → Slice n}
    (hf : IsExactPath (2 * n) (fun s => fibre n (c s)) A f) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ (Φ : ℝ → Slice (n + 1) → ℝ) (e : ℝ → Slice (n + 1) → Slice (n + 1)),
      IsPotentialFamily (fibreEquation (n + 1)) (fun s => c' (s, η)) (Icc 0 1) 1 Φ ∧
      IsPotentialPath (2 * (n + 1)) (fun s => fibre (n + 1) (c' (s, η))) Φ
        (collisionPoint ε δ η c k₀ κ 0 '' A ×ˢ sphere 0 1) e ∧
      ∀ s, ∀ z ∈ A ×ˢ sphere 0 1, e s (collisionPoint ε δ η c k₀ κ 0 z) =
        collisionPoint ε δ η c k₀ κ s (f s z.1, z.2) := by
  have hP := contDiff_of_parameters (P := ℝ) (E := Slice n) contDiff_rootProjection
    ((contDiff_place h.contDiff).prodMk ((contDiff_pi.1 h.contDiff k₀).prodMk h.contDiff_weight))
  have hδ0 : 0 < δ := by linarith [h.mem_Icc.1]
  have hε0 : ε ≠ 0 := by rcases h.sign with rfl | rfl <;> norm_num
  have hg := isMetricFamily_entryMetric (contDiff_collisionWeight hδ0) (collisionWeight_pos hδ0) hP
  have hΨ := isCoreChart_signedChart hn h.contDiff (fun s hs => ⟨h.injective s hs, h.ne_zero s hs⟩)
    h.contDiff_weight h.weight_eq h.sign
  refine hΨ.exists_isPotentialPath hn h.contDiff hc' (fun s _ => ?_) hf hg
    (m := fun η => collisionSphere ε δ η (movingProjection c k₀ κ)) (fun r hr => ?_) ?_
  · rw [hcc, collisionPolynomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), h.apply_eq]
    simp only [mul_zero, add_zero, Complex.ofReal_zero, C_0, sub_zero, Complex.ofReal_neg, C_neg]
    ring
  · have h1 := hf.contDiff.comp (contDiff_fst.prodMk
      ((contDiff_fst (F := EuclideanSpace ℝ (Fin 3))).comp (contDiff_snd (E := ℝ))))
    obtain ⟨M, hM⟩ := exists_norm_blockMatrix_le ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (hf.isCompact.prod (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
      (hP.comp (contDiff_fst.prodMk h1)) (contDiff_snd.comp contDiff_snd)
    have h2 : Tendsto (fun η : ℝ => 4 * η * M) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [h2.eventually_lt_const hr, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
      with η h3 hη s hs z hz
    obtain ⟨h5, h6⟩ := h.movingProjection_spec hn hs (hf.mapsTo s hs hz.1)
    obtain ⟨-, h7⟩ := splitEntry_spec h5 h6 (mem_sphere_zero_iff_norm.1 hz.2)
    obtain ⟨h8, h9, h10⟩ := abs_collision_le h.sign h.mem_Icc.1 hη.1 hη.2
      (x := (s, splitEntry (movingProjection c k₀ κ (s, f s z.1)) z.2)) hs h7 h.mem_Icc.2
    exact (hM (s, z) ⟨hs, hz⟩ ((abs_collisionEntry_le h.sign hη.1
      (x := (s, splitEntry (movingProjection c k₀ κ (s, f s z.1)) z.2)) hs h7).trans
        (by linarith [hη.1])) h8 h9 h10).trans_lt h3
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η hη
    refine ⟨isSpherePath_entrySphere (contDiff_collisionWeight hδ0) (collisionWeight_pos hδ0) hP
      (contDiff_collisionEntry ε η) (contDiff_collisionCorner ε δ η)
      (contDiff_collisionBlock hδ0 hη.1) (fun s hs Q hQ => h.movingProjection_spec hn hs hQ)
      (fun s hs => ?_) fun s hs α hα => ?_, fun s hs z hz => ?_⟩
    · have h1 : ε * ((2 - s) * η / 2) ≠ 0 :=
        mul_ne_zero hε0 (half_pos (mul_pos (by linarith [hs.2]) hη.1)).ne'
      refine ⟨fun a => -(a + s * η / 2) / (ε * ((2 - s) * η / 2)), by fun_prop, fun α => ?_⟩
      rw [collisionEntry, div_eq_iff h1]
      ring
    · exact collisionBlock_ne_zero hδ0 hη.1 hε0 (hs.2.trans_lt one_lt_two)
    · rw [h.weight_eq s hs]
      exact signedChart_collisionSphere_mem_fibre hn h.sign h.mem_Icc.1 hη.1 hη.2 hs
        (h.injective s hs) (h.apply_eq s) hz.1 (mem_sphere_zero_iff_norm.1 hz.2)
        (h.movingProjection_eq hs _) (hcc (s, η))

end SeidelSmith

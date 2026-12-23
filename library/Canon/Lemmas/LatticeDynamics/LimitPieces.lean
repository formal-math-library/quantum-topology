/-
The limits of the pieces of the generators of finite volumes as one interaction.
-/
import Canon.Lemmas.LatticeDynamics.DecayingInteraction
import Canon.Lemmas.LatticeDynamics.FlowLimit
import Canon.Lemmas.LatticeDynamics.VolumeLimit
import Canon.Lemmas.Quantum.Lattice.FlowConvergence

/-!
# The interaction of the spectral flow

The pieces of a fixed centre and radius of the generators of an exhausting sequence of finite
volumes converge uniformly in the parameter.  When a ball determines its centre and radius, the
limits are the terms of a path of interactions on balls, dominated by every inverse power of the
distance, whose finite-volume flows have the same limit as the flows of the generators.
Homomorphisms that commute with the averages over sites and fix the terms fix all pieces.

* `LatticeDynamics.exists_limitPiece`: the limit of the pieces of one centre and radius.
* `LatticeDynamics.isSummableWeight_inv_one_add_dist_pow`: inverse powers of the distance are
  summable weights.
* `LatticeDynamics.isDominatedPath_extend_ball`: small terms on balls form dominated paths.
* `LatticeDynamics.tendsto_conj_sub_conj`: the comparison of the flows.
-/

open MeasureTheory Real Finset Filter
open scoped Topology

namespace LatticeDynamics

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V)

omit [DecidableEq V] in
/-- Inverse powers of the distance above the dimension form summable weights. -/
theorem isSummableWeight_inv_one_add_dist_pow {p : ℕ} (hp : G.dim + 2 ≤ p) :
    IsSummableWeight fun x y => ((1 + G.dist x y : ℝ) ^ p)⁻¹ where
  nonneg x y := by positivity
  convolution := ⟨convConst G.growth p, convConst_pos G.growth_nonneg p, fun x y W => by
    simpa [decayWeight, one_div] using sum_decayWeight_mul_le G le_rfl hp x y W⟩
  summable x := summable_of_sum_le (fun z => by positivity)
    fun s => sum_inv_one_add_dist_pow_le G hp x s

variable {κ : Type*} [DecidableEq κ] (E : VolumeSequence G κ) {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A} (hP : IsLocalNet P) {M : ℝ} {W : ℝ → ℝ}
  {h a : κ → ℝ → A}

/-- The piece of centre and radius `q` of the generator of the `j`th volume at a parameter. -/
noncomputable def volumePiece (W : ℝ → ℝ) (h a : κ → ℝ → A) (j : ℕ) (q : V × ℕ) (r : ℝ) : A :=
  generatorPiece G hP W (E.volume j) (fun i : E.terms j => E.anchor i.1)
    (volumeHamiltonian G E (fun i => h i r) j) (fun i : E.terms j => a i.1 r) q.1 q.2

omit [DecidableEq κ] in
/-- A piece centred outside its volume or of a radius beyond a covering one is zero. -/
theorem volumePiece_eq_zero {j : ℕ} {q : V × ℕ} {N : ℕ} (hN : ∀ x ∈ E.volume j, E.volume j ⊆ G.ball x N)
    (hq : q ∉ E.volume j ×ˢ range (N + 2)) (r : ℝ) : volumePiece G E hP W h a j q r = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have hx : q.1 ∈ E.volume j :=
    (Finset.mem_filter.1 hi).2 ▸ (E.mem_terms j i).1 i.2 (E.anchor_mem i)
  obtain ⟨m, hm⟩ : ∃ m, q.2 = N + 1 + (m + 1) := ⟨q.2 - (N + 2), by
    have : ¬ q.2 < N + 2 := fun h => hq (mem_product.2 ⟨hx, mem_range.2 h⟩)
    omega⟩
  have hk : ∀ k, N ≤ k → E.volume j \ G.ball q.1 k = ∅ := fun k hk =>
    Finset.sdiff_eq_empty_iff_subset.2 ((hN _ hx).trans (G.ball_mono _ hk))
  rw [hm, ← add_assoc, IsLocalNet.localPiece, hk _ (by omega), hk _ (by omega), sub_self]

omit [DecidableEq κ] in
/-- The piece lies in the algebra of its ball. -/
theorem volumePiece_mem (hW : Integrable W) (hmem : ∀ i r, h i r ∈ P (E.supp i))
    (hsa : ∀ i r, IsSelfAdjoint (h i r)) (hamem : ∀ i r, a i r ∈ P (E.supp i)) (j : ℕ) (q : V × ℕ)
    (r : ℝ) : volumePiece G E hP W h a j q r ∈ P (G.ball q.1 q.2) :=
  hP.mono inter_subset_right (generatorPiece_mem G hW
    (by simp [isSelfAdjoint_iff, star_sum, (hsa _ r).star_eq])
    (sum_mem fun (i : E.terms j) _ => hP.mono ((E.mem_terms j i).1 i.2) (hmem i r))
    (fun i : E.terms j => hP.mono ((E.mem_terms j i).1 i.2) (hamem i r)) _ _)

/-- **The limit of the pieces of one centre and radius.** -/
theorem exists_limitPiece (hM : 0 ≤ M) (hW : Integrable W) (hmem : ∀ i r, h i r ∈ P (E.supp i))
    (hsa : ∀ i r, IsSelfAdjoint (h i r)) (hnorm : ∀ i r, ‖h i r‖ ≤ M)
    (hamem : ∀ i r, a i r ∈ P (E.supp i)) (hasa : ∀ i r, IsSelfAdjoint (a i r))
    (hanorm : ∀ i r, ‖a i r‖ ≤ M) (hhc : ∀ i, Continuous (h i)) (hac : ∀ i, Continuous (a i))
    (q : V × ℕ) {B : ℝ} (hB : ∀ j r, ‖volumePiece G E hP W h a j q r‖ ≤ B) :
    ∃ L : ℝ → A, Continuous L ∧
      (∀ r, L r ∈ P (G.ball q.1 q.2) ∧ IsSelfAdjoint (L r) ∧ ‖L r‖ ≤ B) ∧
      TendstoUniformly (fun j => volumePiece G E hP W h a j q) L atTop := by
  have hHsa : ∀ j r, IsSelfAdjoint (volumeHamiltonian G E (fun i => h i r) j) := fun j r => by
    simp [volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hsa _ r).star_eq]
  have hcauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → m ≤ n → ∀ r,
      ‖volumePiece G E hP W h a n q r - volumePiece G E hP W h a m q r‖ ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_norm_generatorPiece_sub_le G E hP hM hW q.1 q.2 hε
    exact ⟨N, fun m n hm hmn r => hN m n hm hmn (fun i => h i r) (fun i => a i r)
      (fun i => hmem i r) (fun i => hsa i r) (fun i => hnorm i r) (fun i => hamem i r)
      (fun i => hanorm i r)⟩
  have hlim : ∀ r, ∃ l, Tendsto (fun j => volumePiece G E hP W h a j q r) atTop (𝓝 l) := fun r =>
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
      exact ⟨N, fun n hn => by
        rw [dist_eq_norm]
        exact (hN N n le_rfl hn r).trans_lt (half_lt_self hε)⟩)
  choose L hL using hlim
  have huni : TendstoUniformly (fun j => volumePiece G E hP W h a j q) L atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with m hm r
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (le_of_tendsto (((hL r).sub_const _).norm) ?_) (half_lt_self hε)
    filter_upwards [eventually_ge_atTop m] with n hn using hN m n hm hn r
  refine ⟨L, huni.continuous (Frequently.of_forall fun j => ?_), fun r =>
    ⟨(hP.isClosed _).mem_of_tendsto (hL r) (.of_forall fun j => ?_), ?_,
      le_of_tendsto (hL r).norm (.of_forall fun j => hB j r)⟩, huni⟩
  · unfold volumePiece generatorPiece
    refine continuous_finsetSum _ fun i _ => ?_
    have hs := continuous_smearedEvolution hW
      (continuous_finsetSum _ fun i' _ => hhc i'.1) (fun r => hHsa j r) (hac i.1)
    rcases q.2 with _ | n
    · exact (hP.expect _).continuous.comp hs
    · exact ((hP.expect _).continuous.comp hs).sub ((hP.expect _).continuous.comp hs)
  · exact volumePiece_mem G E hP hW hmem hsa hamem j q r
  · have hstar : ∀ j, star (volumePiece G E hP W h a j q r) = volumePiece G E hP W h a j q r :=
      fun j => (isSelfAdjoint_generatorPiece G (hP := hP) (Λ := E.volume j) (hHsa j r)
        (a := fun i : E.terms j => a i.1 r) (fun i => hasa i.1 r) q.1 q.2).star_eq
    exact tendsto_nhds_unique (hL r).star ((hL r).congr fun j => (hstar j).symm)

/-- The pieces are bounded by a stretched exponential of the radius, in all volumes. -/
theorem exists_norm_volumePiece_le (hM : 0 ≤ M) {K η : ℝ} (hη : 0 < η) (hW : Integrable W)
    (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent |t|)))
    (hmem : ∀ i r, h i r ∈ P (E.supp i)) (hsa : ∀ i r, IsSelfAdjoint (h i r))
    (hnorm : ∀ i r, ‖h i r‖ ≤ M) (hamem : ∀ i r, a i r ∈ P (E.supp i))
    (hanorm : ∀ i r, ‖a i r‖ ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j q r,
      ‖volumePiece G E hP W h a j q r‖ ≤ C * exp (-(c * logDampedExponent q.2)) := by
  obtain ⟨v, Cp, hv, hCp, hpiece⟩ := exists_norm_generatorPiece_le G E.range E.mult hM hW
  obtain ⟨c, C, hc, hC, hdecay⟩ := exists_pieceBound_le_exp hη hv hW hdec
  exact ⟨c, Cp * C, hc, mul_pos hCp hC, fun j q r =>
    (hpiece hP (fun i : E.terms j => E.supp i) (fun i : E.terms j => E.anchor i.1)
      (fun i : E.terms j => h i.1 r) (fun i : E.terms j => a i.1 r) (E.volume j)
      (fun i => E.supp_subset i) (E.card_anchor_le j) (fun i => hmem i r) (fun i => hsa i r)
      (fun i => hnorm i r) (fun i => hamem i r) (fun i => hanorm i r) q.1 q.2).trans
      ((mul_le_mul_of_nonneg_left (hdecay _) hCp.le).trans_eq (mul_assoc _ _ _).symm)⟩

omit [DecidableEq κ] in
/-- A homomorphism that commutes with the averages over sites and fixes the terms fixes the
pieces. -/
theorem apply_volumePiece (hW : Integrable W) (hmem : ∀ i r, h i r ∈ P (E.supp i))
    (hsa : ∀ i r, IsSelfAdjoint (h i r)) (hamem : ∀ i r, a i r ∈ P (E.supp i))
    (φ : A →⋆ₐ[ℂ] A) (hφ : ∀ T S : Finset V, ∀ x ∈ P S, φ (hP.expect T x) = hP.expect T (φ x))
    (hφh : ∀ i r, φ (h i r) = h i r) (hφa : ∀ i r, φ (a i r) = a i r) (j : ℕ) (q : V × ℕ) (r : ℝ) :
    φ (volumePiece G E hP W h a j q r) = volumePiece G E hP W h a j q r := by
  set H := volumeHamiltonian G E (fun i => h i r) j
  have hHsa : IsSelfAdjoint H := by
    simp [H, volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hsa _ r).star_eq]
  have hφH : φ H = H := by simp [H, volumeHamiltonian, hφh]
  simp only [volumePiece, generatorPiece, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hy : smearedEvolution W H (a i.1 r) ∈ P (E.volume j) :=
    smearedEvolution_mem (hP.isClosed _) hW hHsa
      (sum_mem fun (i : E.terms j) _ => hP.mono ((E.mem_terms j i).1 i.2) (hmem i r))
      (hP.mono ((E.mem_terms j i).1 i.2) (hamem i r))
  have hfix : ∀ T, φ (hP.expect T (smearedEvolution W H (a i.1 r))) =
      hP.expect T (smearedEvolution W H (a i.1 r)) := fun T => by
    rw [hφ T _ _ hy, map_smearedEvolution φ hW hHsa, hφH, hφa]
  rcases q.2 with _ | n
  · exact hfix _
  · simp only [IsLocalNet.localPiece, map_sub]
    exact congrArg₂ (· - ·) (hfix _) (hfix _)

section Extend

variable (hinj : Function.Injective fun q : V × ℕ => G.ball q.1 q.2)
include hinj

omit [DecidableEq V] in
/-- The terms `L q` put on the balls of centre and radius `q`, summed over finitely many sets. -/
theorem sum_extend_ball (L : V × ℕ → A) (S : Finset (Finset V)) :
    ∑ X ∈ S, Function.extend (fun q : V × ℕ => G.ball q.1 q.2) L 0 X =
      ∑ q ∈ S.preimage (fun q : V × ℕ => G.ball q.1 q.2) hinj.injOn, L q := by
  rw [← sum_preimage (fun q : V × ℕ => G.ball q.1 q.2) S hinj.injOn _ fun X _ hX =>
    Function.extend_apply' L (0 : Finset V → A) X fun ⟨q, hq⟩ => hX ⟨q, hq⟩]
  exact sum_congr rfl fun q _ => hinj.extend_apply L 0 q

/-- Stretched-exponentially small terms on balls form paths dominated by every inverse power of
the distance. -/
theorem isDominatedPath_extend_ball {L : V × ℕ → ℝ → A} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hmem : ∀ q r, L q r ∈ P (G.ball q.1 q.2)) (hsa : ∀ q r, IsSelfAdjoint (L q r))
    (hcont : ∀ q, Continuous (L q))
    (hle : ∀ q r, ‖L q r‖ ≤ C * exp (-(c * logDampedExponent q.2))) (p : ℕ) :
    IsDominatedPath P (fun x y => ((1 + G.dist x y : ℝ) ^ p)⁻¹)
      (Function.extend (fun q : V × ℕ => G.ball q.1 q.2)
        (fun q => C * exp (-(c * logDampedExponent q.2))) 0)
      (fun X r => Function.extend (fun q : V × ℕ => G.ball q.1 q.2) (fun q => L q r) 0 X) := by
  set ball : V × ℕ → Finset V := fun q => G.ball q.1 q.2
  set B : V × ℕ → ℝ := fun q => C * exp (-(c * logDampedExponent q.2))
  refine ⟨fun X r => ?_, fun X r => ?_, fun X => ?_, fun X r => ?_, ?_⟩
  iterate 4
    by_cases hX : ∃ q, ball q = X
    · obtain ⟨q, rfl⟩ := hX
      simp only [hinj.extend_apply]
      first
        | exact hmem q r
        | exact hsa q r
        | exact hcont q
        | exact hle q r
    · simp only [Function.extend_apply' _ _ X hX, Pi.zero_apply, norm_zero]
      first
        | exact zero_mem _
        | exact IsSelfAdjoint.zero A
        | exact continuous_const
        | exact le_rfl
  obtain ⟨c', Kp, hc', hKp, hpair⟩ := exists_sum_ball_pair_le G hc hC
  obtain ⟨Ap, hAp, hp⟩ := exists_one_add_pow_mul_exp_neg_le p hc'
  refine ⟨Kp * Ap, by positivity, fun x y S hS => ?_⟩
  rw [← sum_preimage ball S hinj.injOn _ fun X _ hX =>
    Function.extend_apply' B (0 : Finset V → ℝ) X fun ⟨q, hq⟩ => hX ⟨q, hq⟩]
  simp only [hinj.extend_apply]
  set T := S.preimage ball hinj.injOn
  set Λ : Finset V := insert x (insert y (T.image Prod.fst))
  set N : ℕ := T.sup Prod.snd
  have hT : ∑ q ∈ T, B q ≤ Kp * flowWeight G c' x y := by
    refine le_trans ?_ (hpair Λ N x y)
    rw [← sum_image (f := B) (g := fun i : Λ × Fin (N + 1) => ((i.1 : V), (i.2 : ℕ)))
      fun i _ j _ hij => Prod.ext (Subtype.ext (Prod.ext_iff.1 hij).1)
        (Fin.ext (Prod.ext_iff.1 hij).2)]
    refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => by positivity
    obtain ⟨hx, hy⟩ := hS _ (Finset.mem_preimage.1 hq)
    refine Finset.mem_image.2 ⟨(⟨q.1, by simp [Λ, mem_image_of_mem Prod.fst hq]⟩,
      ⟨q.2, Nat.lt_succ_of_le (le_sup (f := Prod.snd) hq)⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨⟨by simp [Λ], hx⟩, ⟨by simp [Λ], hy⟩⟩
  refine hT.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hKp.le
  rw [flowWeight]
  refine (div_le_self (exp_pos _).le (one_le_pow₀ (by simp))).trans ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hp _ (Nat.cast_nonneg _)

/-- **The flows of the volumes and of the limits of the pieces are close on local elements.**
Here `L` are the limits; they enter the interaction with the sign of the generator. -/
theorem tendsto_conj_sub_conj [Nonempty V] (hM : 0 ≤ M) {K η : ℝ} (hη : 0 < η) (hW : Integrable W)
    (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent |t|)))
    (hmem : ∀ i r, h i r ∈ P (E.supp i)) (hsa : ∀ i r, IsSelfAdjoint (h i r))
    (hnorm : ∀ i r, ‖h i r‖ ≤ M) (hamem : ∀ i r, a i r ∈ P (E.supp i))
    (hasa : ∀ i r, IsSelfAdjoint (a i r)) (hanorm : ∀ i r, ‖a i r‖ ≤ M)
    (hhc : ∀ i, Continuous (h i)) (hac : ∀ i, Continuous (a i))
    {L : V × ℕ → ℝ → A} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hf : ∀ j q r, ‖volumePiece G E hP W h a j q r‖ ≤ C₁ * exp (-(c₁ * logDampedExponent q.2)))
    (hLmem : ∀ q r, L q r ∈ P (G.ball q.1 q.2)) (hLsa : ∀ q r, IsSelfAdjoint (L q r))
    (hLc : ∀ q, Continuous (L q))
    (hLle : ∀ q r, ‖L q r‖ ≤ C₁ * exp (-(c₁ * logDampedExponent q.2)))
    (hL : ∀ q, TendstoUniformly (fun j => volumePiece G E hP W h a j q) (L q) atTop)
    {U : ℕ → ℝ → ℝ → A} (hU1 : ∀ j s, U j s s = 1) (hUu : ∀ j s t, U j s t ∈ unitary A)
    (hU : ∀ j s t, HasDerivAt (U j s) (generatorField (fun r => smearedEvolution W
      (volumeHamiltonian G E (fun i => h i r) j) (volumeHamiltonian G E (fun i => a i r) j))
      t (U j s t)) t)
    (hUm : ∀ j r s t, U j r t * U j s r = U j s t) {U' : Finset V → ℝ → ℝ → A}
    (hU' : ∀ S, IsVolumePropagator
      (fun X r => Function.extend (fun q : V × ℕ => G.ball q.1 q.2) (fun q => -L q r) 0 X) S (U' S))
    (X : Finset V) {e : A} (he : e ∈ P X) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun j => star (U' (E.volume j) s t) * e * U' (E.volume j) s t -
      star (U j s t) * e * U j s t) atTop (𝓝 0) := by
  classical
  set ball : V × ℕ → Finset V := fun q => G.ball q.1 q.2
  have hHsa : ∀ j r, IsSelfAdjoint (volumeHamiltonian G E (fun i => h i r) j) := fun j r => by
    simp [volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hsa _ r).star_eq]
  obtain ⟨cl, C, hcl, hC, hlr⟩ := exists_norm_commutator_flow_le G E.range E.mult hM hη hW hdec
  obtain ⟨x₀⟩ := ‹Nonempty V›
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 2 / (‖e‖ + 1)
  have hδ : 0 < δ := by positivity
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hLle (x₀, 0) 0)) (exp_pos _)
  obtain ⟨R₀, hR₀⟩ := G.exists_subset_ball X x₀
  obtain ⟨c', K', hc', hK', hmin⟩ := exists_min_le_pieceWeight G hc₁ hcl x₀ R₀
  set K'' : ℝ := 2 * C₁ * (C + 2) * K' + 1
  have hK'' : 0 < K'' := by positivity
  set g : V × ℕ → ℝ := fun q =>
    K'' * (exp (-(c' * logDampedExponent (G.dist x₀ q.1))) * ((1 + q.2 : ℝ) ^ 2)⁻¹)
  obtain ⟨s₀, L₀, hs₀⟩ :=
    exists_sum_pieceWeight_le G hc' x₀ (show 0 < δ / 2 / K'' by positivity)
  set s₁ := s₀ ×ˢ range L₀
  have hweight : ∀ q : V × ℕ, 2 * (C₁ * exp (-(c₁ * logDampedExponent q.2))) * ((C + 2) *
      min 1 (∑ z ∈ X, ∑ y ∈ ball q, exp (-(cl * logDampedExponent (G.dist z y))))) ≤ g q := by
    intro q
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (hmin q.1 q.2 X (ball q) hR₀ subset_rfl)
      (show 0 ≤ 2 * C₁ * (C + 2) by positivity)).trans ?_)
    · ring
    · rw [mul_assoc K', ← mul_assoc (2 * C₁ * (C + 2))]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → ∀ q ∈ s₁, ball q ⊆ E.volume n ∧
      ∀ r, dist (L q r) (volumePiece G E hP W h a n q r) < δ / 4 / (s₁.card + 1) := by
    refine eventually_atTop.1 ((eventually_all_finset s₁).2 fun q _ => ?_)
    exact (eventually_atTop.2 (E.exists_subset_volume (ball q))).and
      (Metric.tendstoUniformly_iff.1 (hL q) _ (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  set D : ℝ → A := fun r => smearedEvolution W (volumeHamiltonian G E (fun i => h i r) n)
    (volumeHamiltonian G E (fun i => a i r) n)
  have hDsa : ∀ r, IsSelfAdjoint (D r) := fun r => isSelfAdjoint_smearedEvolution W (hHsa n r)
    (by simp [volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hasa _ r).star_eq])
  have hdom := isDominatedPath_extend_ball (P := P) (L := fun q r => -L q r) G hinj hc₁ hC₁
    (fun q r => neg_mem (hLmem q r)) (fun q r => (hLsa q r).neg) (fun q => (hLc q).neg)
    (fun q r => (norm_neg _).trans_le (hLle q r)) 0
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ x ∈ E.volume n, E.volume n ⊆ G.ball x N₁ :=
    ⟨(E.volume n).sup fun x => (E.volume n).sup (G.dist x), fun x hx z hz =>
      (G.mem_ball _ _ _).2 ((le_sup (f := G.dist x) hz).trans
        (le_sup (f := fun x => (E.volume n).sup (G.dist x)) hx))⟩
  set J := (E.volume n).powerset.preimage ball hinj.injOn
  set I := (E.volume n ×ˢ range (N₁ + 2)) ∪ J
  have hdiff : ∀ r, -∑ Y ∈ (E.volume n).powerset, Function.extend ball (fun q => -L q r) 0 Y -
      D r = ∑ q ∈ I, ((if q ∈ J then L q r else 0) - volumePiece G E hP W h a n q r) := fun r => by
    have h1 := sum_generatorPiece G (hP := hP) (Λ := E.volume n) hW (hHsa n r)
      (a := fun i : E.terms n => a i.1 r) (fun i => (E.mem_terms n i).1 i.2 (E.anchor_mem i))
      (N := N₁ + 1) (fun x hx => (hN₁ x hx).trans (G.ball_mono _ N₁.le_succ))
    rw [sum_extend_ball G hinj, sum_sub_distrib, ← sum_filter,
      show I.filter (· ∈ J) = J by ext q; simp +contextual [I], sum_neg_distrib, neg_neg]
    refine congrArg (_ - ·) (h1.symm.trans ?_)
    rw [← sum_product']
    exact sum_subset Finset.subset_union_left fun q _ hq =>
      volumePiece_eq_zero G E hP hN₁ hq r
  have hconj := norm_conj_sub_le
    (D := fun r => -∑ Y ∈ (E.volume n).powerset, Function.extend ball (fun q => -L q r) 0 Y)
    (D' := D) (hdom.continuous_generator _) (continuous_smearedEvolution hW
      (continuous_finsetSum _ fun i _ => hhc i.1) (hHsa n) (continuous_finsetSum _ fun i _ => hac i.1))
    (hdom.isSelfAdjoint_generator _) hDsa
    (hU' (E.volume n)).self (hU' (E.volume n)).mem_unitary (hU' (E.volume n)).hasDerivAt
    (hU1 n) (hUu n) (hU n) (hUm n) e s t (fun _ => δ * ‖e‖) continuous_const fun r hr => ?_
  · refine hconj.trans_lt ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ δ * ‖e‖ by positivity)]
    refine (mul_le_of_le_one_left (by positivity)
      ((abs_sub_le_of_le_of_le ht.1 ht.2 hs.1 hs.2).trans_eq (sub_zero 1))).trans_lt ?_
    simp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg e]
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc hs ht hr
  set e' := star (U n r t) * e * U n r t
  have he'norm : ‖e'‖ ≤ ‖e‖ := norm_star_mul_mul_le (hUu n r t) e
  have hLR : ∀ q : V × ℕ, ∀ Y ∈ P (ball q), ‖Y * e' - e' * Y‖ ≤ ‖e‖ * (‖Y‖ * ((C + 2) *
      min 1 (∑ z ∈ X, ∑ y ∈ ball q, exp (-(cl * logDampedExponent (G.dist z y)))))) := by
    intro q Y hY
    rw [norm_sub_rev]
    have hS : 0 ≤ ∑ z ∈ X, ∑ y ∈ ball q, exp (-(cl * logDampedExponent (G.dist z y))) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
    rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ C + 2),
      mul_min_of_nonneg _ _ (norm_nonneg Y), mul_min_of_nonneg _ _ (norm_nonneg e), le_min_iff]
    constructor
    · refine (norm_commutator_le _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right he'norm (norm_nonneg Y),
        mul_nonneg (mul_nonneg (norm_nonneg e) (norm_nonneg Y)) hC.le]
    · refine (hlr hP (fun i : E.terms n => E.supp i) (fun i : E.terms n => E.anchor i.1)
        (fun i : E.terms n => h i.1) (fun i : E.terms n => a i.1) (E.volume n)
        (fun i => E.supp_subset i) (fun i => (E.mem_terms n i).1 i.2)
        (fun i => (E.mem_terms n i).1 i.2 (E.anchor_mem i)) (E.card_anchor_le n)
        (fun i r => hmem i r) (fun i r => hsa i r) (fun i r => hnorm i r)
        (fun i r => hamem i r) (fun i r => hasa i r) (fun i r => hanorm i r)
        (fun i => hhc i) (fun i => hac i) (U n r) r (hU1 n r) (hUu n r) (hU n r)
        X (ball q) e he Y hY t
        (abs_sub_le_of_le_of_le ht.1 ht.2 hrI.1 hrI.2 |>.trans_eq (sub_zero 1))).trans ?_
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg e) (norm_nonneg Y)) hS]
  rw [hdiff r, sum_mul, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le_of_le I (n := fun q => ‖e‖ *
    if q ∈ s₁ then δ / 2 / (s₁.card + 1) else g q) fun q _ => ?_).trans ?_
  · by_cases hq : q ∈ s₁
    · obtain ⟨hsub, h1⟩ := hN n hn q hq
      rw [if_pos hq, if_pos (Finset.mem_preimage.2 (mem_powerset.2 hsub))]
      refine (norm_commutator_le _ _).trans ?_
      have h2 : ‖L q r - volumePiece G E hP W h a n q r‖ ≤ δ / 4 / (s₁.card + 1) := by
        rw [← dist_eq_norm]; exact (h1 r).le
      calc 2 * ‖L q r - volumePiece G E hP W h a n q r‖ * ‖e'‖
          ≤ 2 * (δ / 4 / (s₁.card + 1)) * ‖e‖ := by gcongr
        _ = _ := by ring
    · rw [if_neg hq]
      set y := if q ∈ J then L q r else 0
      have hy : y ∈ P (ball q) ∧ ‖y‖ ≤ C₁ * exp (-(c₁ * logDampedExponent q.2)) := by
        simp only [y]
        split_ifs
        · exact ⟨hLmem q r, hLle q r⟩
        · exact ⟨zero_mem _, norm_zero.trans_le (by positivity)⟩
      refine (hLR q _ (sub_mem hy.1 (volumePiece_mem G E hP hW hmem hsa hamem n q r))).trans
        (mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans ((add_le_add hy.2 (hf n q r)).trans_eq (two_mul _).symm))
          ?_) (hweight q)) (norm_nonneg e))
      exact mul_nonneg (by linarith) (le_min zero_le_one (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => (exp_pos _).le))
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg e)
  rw [sum_ite, sum_const, nsmul_eq_mul]
  have h1 : ((I.filter (· ∈ s₁)).card : ℝ) * (δ / 2 / (s₁.card + 1)) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm (δ / 2)]
    exact mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (Nat.cast_le.2
      (card_le_card fun q hq => (Finset.mem_filter.1 hq).2)) zero_le_one) (by positivity)
  have h2 : ∑ q ∈ I.filter (· ∉ s₁), g q ≤ δ / 2 := by
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hs₀ _ fun q hq => (Finset.mem_filter.1 hq).2) hK''.le).trans_eq
      (by field_simp)
  linarith

end Extend

end LatticeDynamics

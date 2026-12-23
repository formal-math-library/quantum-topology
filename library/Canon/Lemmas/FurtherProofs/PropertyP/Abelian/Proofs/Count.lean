/-
Numbers with many insertions in the slices of a neck with blocks of three conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.NeckConditions
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.FlatLimit

/-!
# Blocks in a long neck

On a closed three-manifold let three conditions on the connections be given which are not satisfied
together near a flat connection.  In a long neck over the three-manifold a block of the three
conditions then costs four units of the charge, but it adds only three.  So the numbers with many
insertions in the slices of the neck vanish.

## Main results

* `FurtherProofs.PropertyP.CountsSolutions.eq_zero_of_blocks`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open InstantonFloer (cylinderFrame)
open InstantonFloer.Closed (OrientedFrame chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The times of the conditions: the blocks of three are at the distance `L`. -/
def blockTime (L : ℝ) (p : ℕ) : ℝ := L * (p / 3 : ℕ) + (p % 3 : ℕ)

theorem blockTime_add {L : ℝ} (i : ℕ) {j : ℕ} (hj : j < 3) :
    blockTime L (3 * i + j) = L * i + j := by
  have h1 : (3 * i + j) / 3 = i := by omega
  have h2 : (3 * i + j) % 3 = j := by omega
  rw [blockTime, h1, h2]

theorem blockTime_add_one_le {L : ℝ} (hL : 3 ≤ L) (p : ℕ) :
    blockTime L p + 1 ≤ blockTime L (p + 1) := by
  have h1 : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h2 := Nat.div_add_mod p 3
  rcases Nat.lt_or_ge (p % 3) 2 with h3 | h3
  · have h4 : p + 1 = 3 * (p / 3) + (p % 3 + 1) := by omega
    rw [h4, blockTime_add _ (by omega), blockTime]
    push_cast
    linarith
  · have h4 : p + 1 = 3 * (p / 3 + 1) + 0 := by omega
    have h5 : p % 3 = 2 := by omega
    rw [h4, blockTime_add _ (by norm_num), blockTime, h5]
    push_cast
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}

/-- Disjoint parts with much energy of an anti-self-dual connection. -/
theorem IsSolution.card_mul_le {B : Fin 4 → M → ℍ[ℝ]} (hB : IsSolution he (0 : Perturbation e q) B)
    {ι : Type*} {F : Finset ι} {A : ι → Set M} (hA : ∀ i ∈ F, MeasurableSet (A i))
    (hd : (F : Set ι).Pairwise fun i j => Disjoint (A i) (A j)) {r : ℝ}
    (hr : ∀ i ∈ F, r ≤ ∫ x in A i, chargeDensity he B x ∂frameVolume e) :
    F.card * r ≤ 2 * Real.pi ^ 2 * charge he B := by
  have h1 : 0 ≤ chargeDensity he B := fun x => by
    have h2 := energyDensity_eq he B x
    have h3 : ∀ i, selfDualCurvature he B i x = 0 := fun i =>
      (add_zero _).symm.trans (hB.selfDualCurvature_add i x)
    simp only [h3, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add] at h2
    have h4 := energyDensity_nonneg he B x
    show 0 ≤ chargeDensity he B x
    linarith
  rw [charge, mul_inv_cancel_left₀ (by positivity), ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum F _ r hr).trans ?_
  rw [← integral_biUnion_finset F hA hd fun i _ => hB.integrable_chargeDensity.integrableOn]
  exact setIntegral_le_integral hB.integrable_chargeDensity (ae_of_all _ h1)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {n : Counting} {c : TwistedSpace → ℝ} {x₀ : N} {X : TwistedSpace} {Ψ : ℝ × N → X}
  {S : Slab X.toPiece} {l₀ : List (Place X.toPiece)}

/-- **Numbers with many insertions in the slices of a neck vanish**, if three conditions in the
slices are not satisfied together near a flat connection. -/
theorem CountsSolutions.eq_zero_of_blocks (hn : CountsSolutions n c) (hi : IsInvariant n)
    (ht' : IsTwist f.toFun pairTwist) (hfree : ∀ (g : Fin 2 → ℤˣ) (y : N), g • y = y → g = 1)
    (hG : ∀ x y : N, ∃ g : Fin 2 → ℤˣ, g • x ∈ connectedComponent y)
    (hlev : ∀ B, IsConnection (𝓡 3) pairTwist B → (∀ i k y, curvature f.isFrame B i k y = 0) →
      ∃ k : ℤ, chernSimons f B = 4 * k)
    {W : Fin 3 → WeightedPaths f.toFun (Fin 2 → ℤˣ) x₀ ℂ} {ε : ℝ} (hε : 0 < ε) {E₀ : N → ℂ}
    {V₀ : Fin 3 → N → ℂ}
    (hW : ∀ β, IsConnection (𝓡 3) pairTwist β → (∀ i k y, curvature f.isFrame β i k y = 0) →
      ∀ A : Fin 3 → Fin 3 → N → ℍ[ℝ], (∀ j, IsConnection (𝓡 3) pairTwist (A j) ∧
        ∃ u ∈ gaugeGroup (𝓡 3) pairTwist, ∀ i y,
          ‖gaugeTransform f.toFun u (A j) i y - β i y‖ ≤ ε) →
      ∀ (z : Fin 3 → ℂ) (x : Fin 3 → N), (∀ j, z j ^ 4 = V₀ j (x j) ∧ 1 / 2 ≤ ‖E₀ (x j) - 1‖) →
        ∃ j, (W j).sum pairTwist (A j) (z j) (x j) ≠ 0)
    (hX : X.IsConnected) (hΨ : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo 0 1) Ψ)
    (hpos : ∀ p : ℝ × N, p.1 ∈ Ioo (0 : ℝ) 1 → 0 < (Matrix.of fun i k =>
      X.isLocalFrameOn.coeff k (Ψ p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Ψ p (cylinderFrame f.toFun i p))).det)
    (hΨS : ∀ p : ℝ × N, p.1 ∈ Ioo (0 : ℝ) 1 → Ψ p ∈ S.region)
    (hSΨ : ∀ x ∈ S.region, x ∈ Ψ '' ({S.time x} ×ˢ univ)) (E : S.angles) (V : Fin 3 → S.angles)
    (hE : ∀ p : ℝ × N, p.1 ∈ Ioo (0 : ℝ) 1 → E.1 (Ψ p) = E₀ p.2)
    (hV : ∀ r, ∀ p : ℝ × N, p.1 ∈ Ioo (0 : ℝ) 1 → (V r).1 (Ψ p) = V₀ r p.2)
    (hl₀ : IsSeparated l₀) (hl₀S : ∀ p ∈ l₀, Disjoint p.zeros S.region) :
    ∃ m₀ : ℕ, ∀ k ≥ m₀, n X (S.places 0 (List.replicate k E) ++ l₀) = 0 := by
  classical
  have hpi : 0 < Real.pi ^ 2 := by positivity
  obtain ⟨D, hD0, hD⟩ := exists_flat_near_neck ht' hG hlev (E := 7 * Real.pi ^ 2) (by linarith) hε 2
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * (c X + l₀.length + 2))
  refine ⟨3 * m₀, fun k hk => ?_⟩
  by_contra h0
  set L := 2 * D + 6 with hL
  set m := k / 3 with hm
  set b := L * k + D + 4 with hb
  have hL0 : 0 ≤ L := by linarith
  have hLk : ∀ {a : ℕ}, a ≤ k → L * a ≤ L * k := fun ha =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hL0
  have hLa : ∀ a : ℕ, 0 ≤ L * a := fun a => by positivity
  have hLs : ∀ {i i' : ℕ}, i < i' → L * i + L ≤ L * i' := fun {i i'} hii => by
    have h1 : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hii
    linarith [mul_le_mul_of_nonneg_left h1 hL0]
  obtain ⟨Y, τ, R, j, B, Z, hτ, hj, hB, hZ, hZG, hBZ, hcon⟩ := hn.exists_neckConditions hi f.isFrame
    ht' hX hΨ hpos hΨS hSΨ E V hE hV hl₀ hl₀S (blockTime_add_one_le (L := L) (by linarith))
    (fun p => Fin.ofNat 3 p) h0 (b := b) (by linarith [hLa k]) (fun p hp => by
      have h1 : ((p % 3 : ℕ) : ℝ) ≤ 2 := by
        exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt p (by norm_num : 0 < 3))
      rw [blockTime, abs_of_nonneg (by positivity)]
      linarith [hLk ((Nat.div_le_self p 3).trans hp.le)]) W
  have hO : ∀ i < m, ∀ r : Fin 3, 3 * i + r < k ∧ blockTime L (3 * i + r) = L * i + r ∧
      (r : ℝ) ≤ 2 := fun i hi r =>
    ⟨by omega, blockTime_add i r.2, by exact_mod_cast Nat.le_of_lt_succ r.2⟩
  -- the blocks which contain one of the points
  let F : Finset ℕ := (Finset.range m).filter fun i => ∀ r : Fin 3,
    ∀ s ∈ Ioo (blockTime L (3 * i + r) - 1 / 2) (blockTime L (3 * i + r) + 1 / 2),
      ∀ y, j (s, y) ∉ Z
  let F' : Finset ℕ := (Finset.range m).filter fun i => ¬ ∀ r : Fin 3,
    ∀ s ∈ Ioo (blockTime L (3 * i + r) - 1 / 2) (blockTime L (3 * i + r) + 1 / 2),
      ∀ y, j (s, y) ∉ Z
  have hFF : F.card + F'.card = m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hF' : F'.card * 4 ≤ Z.ncard := by
    have h1 : ∀ i, ∃ u : ℝ, i ∈ F' → u ∈ Ioo (L * i - 1 / 2) (L * i + 5 / 2) ∧
        ∃ y, j (u, y) ∈ Z := fun i => by
      by_cases hiF : i ∈ F'
      · obtain ⟨him, h2⟩ := Finset.mem_filter.1 hiF
        push Not at h2
        obtain ⟨r, u, hu, y, hy⟩ := h2
        obtain ⟨-, h3, h4⟩ := hO i (Finset.mem_range.1 him) r
        rw [h3] at hu
        exact ⟨u, fun _ => ⟨⟨by linarith [hu.1, r.1.cast_nonneg (α := ℝ)], by linarith [hu.2]⟩,
          y, hy⟩⟩
      · exact ⟨0, fun h => absurd h hiF⟩
    choose u hu using h1
    refine hj.card_mul_le_ncard hfree hZ hZG (F := F') (t := u) (fun i hi i' hi' hii => ?_)
      fun i hi => ⟨?_, (hu i hi).2⟩
    · have h2 := (hu i hi).1
      have h3 := (hu i' hi').1
      rw [hii] at h2
      rcases lt_trichotomy i i' with h4 | h4 | h4
      · linarith [hLs h4, h2.2, h3.1]
      · exact h4
      · linarith [hLs h4, h3.2, h2.1]
    · have h2 := (hu i hi).1
      have h3 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      constructor <;> linarith [hLk (show i ≤ k by omega), hLa i, hLa k, h2.1, h2.2]
  -- the energy of the other blocks
  have hF : F.card * (7 * Real.pi ^ 2) ≤ 2 * Real.pi ^ 2 * charge Y.isLocalFrameOn B := by
    refine hB.card_mul_le (A := fun i : ℕ => τ ⁻¹' Ioc (L * i + 1 - D) (L * i + 1 + D))
      (fun i _ => hτ measurableSet_Ioc) (fun i _ i' _ hii => ?_) fun i hi => ?_
    · refine Disjoint.preimage τ (disjoint_left.2 fun x hx hx' => ?_)
      rcases lt_or_gt_of_ne hii with h4 | h4
      · linarith [hLs h4, hx.2, hx'.1]
      · linarith [hLs h4, hx'.2, hx.1]
    · obtain ⟨him, hiF⟩ := Finset.mem_filter.1 hi
      have him' := Finset.mem_range.1 him
      have hik := hLk (show i ≤ k by omega)
      by_contra h1
      obtain ⟨β, hβ, hβ0, hnear⟩ := hD Y _ τ R j B (L * i + 1) hj isOpen_Ioo hτ
        (Icc_subset_Ioo (by linarith [hLa i, hLa k]) (by linarith)) hB.isConnection
        (fun l x _ => (add_zero _).symm.trans (hB.selfDualCurvature_add l x)) (not_le.1 h1).le
      choose s hs z y hz hy h0 using fun r : Fin 3 => hcon (3 * i + r) (hO i him' r).1 (hiF r)
      have hr : ∀ r : Fin 3, Fin.ofNat 3 (3 * i + r) = r := fun r => Fin.ext (by
        show (3 * i + r) % 3 = r
        omega)
      have hs' : ∀ r, s r ∈ Icc (L * i + 1 - 2) (L * i + 1 + 2) := fun r => by
        obtain ⟨-, h3, h4⟩ := hO i him' r
        have h5 := hs r
        rw [h3] at h5
        constructor <;> linarith [h5.1, h5.2, (r : ℕ).cast_nonneg (α := ℝ)]
      have hsb : ∀ r, s r ∈ Ioo (-b) b := fun r => by
        constructor <;> linarith [(hs' r).1, (hs' r).2, hLa i, hLa k]
      obtain ⟨r, hr'⟩ := hW β hβ hβ0 (fun r l y => productForm R j B l.succ (s r, y))
        (fun r => ⟨(hj.isConnectionPath Y.isLocalFrameOn Y.isTwist ht' hB.isConnection
          (φ := fun _ => s r) contDiff_const fun _ => hsb r).isConnection 0, hnear _ (hs' r)⟩) z y
        fun r => ⟨by rw [hz r, hr], hy r⟩
      have h2 := h0 r
      rw [hr] at h2
      exact hr' h2
  -- the count
  have h1 : (F'.card : ℝ) * 4 ≤ Z.ncard := by exact_mod_cast hF'
  have h2 : (F.card : ℝ) + F'.card = m := by exact_mod_cast hFF
  have h3 : (k : ℝ) ≤ 3 * m + 2 := by exact_mod_cast (show k ≤ 3 * m + 2 by omega)
  have h4 : (m₀ : ℝ) ≤ m := by exact_mod_cast (show m₀ ≤ m by omega)
  have h5 : (F.card : ℝ) * 7 ≤ 2 * charge Y.isLocalFrameOn B := by nlinarith
  linarith

end FurtherProofs.PropertyP

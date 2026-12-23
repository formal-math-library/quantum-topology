/-
The index of the operators on functions on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Crossing
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndFunctions
import Canon.Lemmas.FloerApplications.Taubes.Surface.EvenLoops
import Canon.Lemmas.FloerApplications.Taubes.Surface.IndexZero
import Canon.Lemmas.FloerApplications.Taubes.Surface.OddLoops
import Canon.Lemmas.FloerApplications.Taubes.Surface.StandardLoops

/-!
# The index on a punctured surface

The index of an operator of Cauchy–Riemann type on functions on a punctured surface is the sum of
the Conley–Zehnder indices of its limits, with the signs of the ends, minus the turns of the vector
field.

## Main result

* `FarFloer.Taubes.hasSurfaceIndex_sum`
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T T' : v.Domain → ℂ →L[ℝ] ℂ} {n : ℤ}

/-- Only the limits at the punctures matter. -/
theorem IsSurfacePotential.congr {A A' : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (h : IsSurfacePotential v σ l T A) (hA : ∀ p ∈ v.punctures, A' p = A p) :
    IsSurfacePotential v σ l T A' :=
  ⟨h.contMDiffOn, fun p hp => hA p hp ▸ h.isSymmetricLoop p hp,
    fun p hp => by simpa only [hA p hp] using h.tendsto p hp⟩

variable (v σ l X) in
/-- If the limit at `p` changes from the loop `B` to the loop `B'`, the index grows by `d`. -/
private def IsJump (p : v.Domain) (B B' : ℝ → ℂ →L[ℝ] ℂ) (d : ℤ) : Prop :=
  ∀ (A A' : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (T T' : v.Domain → ℂ →L[ℝ] ℂ) (n : ℤ),
    IsSurfacePotential v σ l T A → IsSurfacePotential v σ l T' A' → A p = B → A' p = B' →
      (∀ q ∈ v.punctures, q ≠ p → A' q = A q ∧ IsNondegeneratePotential (A q)) →
        (HasSurfaceIndex v σ X T n ↔ HasSurfaceIndex v σ X T' (n + d))

section Jump

variable {p : v.Domain} {B B' B'' : ℝ → ℂ →L[ℝ] ℂ} {d d' : ℤ}

private theorem IsJump.symm (h : IsJump v σ l X p B B' d) : IsJump v σ l X p B' B (-d) :=
  fun A A' T T' n hT hT' hA hA' hq => by
    have h1 := h A' A T' T (n - d) hT' hT hA' hA fun q hq' hqp =>
      ⟨(hq q hq' hqp).1.symm, (hq q hq' hqp).1 ▸ (hq q hq' hqp).2⟩
    rw [sub_add_cancel] at h1
    exact h1.symm

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]

private theorem IsJump.trans (h : IsJump v σ l X p B B' d) (h' : IsJump v σ l X p B' B'' d')
    (hB' : IsSymmetricLoop B') : IsJump v σ l X p B B'' (d + d') :=
  fun A A' T T' n hT hT' hA hA' hq => by
    classical
    have h0 (q : v.Domain) (hq' : q ∈ v.punctures) :
        IsSymmetricLoop (Function.update A p B' q) := by
      rcases eq_or_ne q p with rfl | hqp
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hqp]
        exact hT.isSymmetricLoop q hq'
    obtain ⟨T₁, hT₁, -⟩ := exists_isSurfacePotential σ l h0
    have h1 := h A _ T T₁ n hT hT₁ hA (Function.update_self p B' A) fun q hq' hqp =>
      ⟨Function.update_of_ne hqp _ _, (hq q hq' hqp).2⟩
    have h2 := h' _ A' T₁ T' (n + d) hT₁ hT' (Function.update_self p B' A) hA' fun q hq' hqp => by
      rw [Function.update_of_ne hqp]
      exact hq q hq' hqp
    rw [h1, h2, add_assoc]

variable [CompactSpace v.Domain] (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures)
include hX hp

private theorem hasSurfaceIndex_of_path {P : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hP : Continuous fun q : ℝ × ℝ => P q.1 q.2)
    (hP' : ∀ r ∈ Icc (0 : ℝ) 1, IsSymmetricLoop (P r) ∧ IsNondegeneratePotential (P r))
    {A A' : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hT : IsSurfacePotential v σ l T A)
    (hT' : IsSurfacePotential v σ l T' A') (hA : A p = P 0) (hA' : A' p = P 1)
    (hq : ∀ q ∈ v.punctures, q ≠ p → A' q = A q ∧ IsNondegeneratePotential (A q))
    (h : HasSurfaceIndex v σ X T n) : HasSurfaceIndex v σ X T' n := by
  classical
  have h1 (q : v.Domain) (hqp : q ≠ p) (r : ℝ) : Function.update A p (P r) q = A q :=
    Function.update_of_ne hqp _ _
  refine h.deform hX (A := fun r => Function.update A p (P r)) (hT.congr fun q _ => ?_)
    (hT'.congr fun q hq' => ?_) (fun q hq' => ?_) fun q hq' r hr => ?_ <;>
  rcases eq_or_ne q p with rfl | hqp
  · rw [Function.update_self, hA]
  · rw [h1 q hqp]
  · rw [Function.update_self, hA']
  · rw [h1 q hqp, (hq q hq' hqp).1]
  · simpa only [Function.update_self] using hP
  · simp only [h1 q hqp]
    exact (hT.isSymmetricLoop q hq').contDiff.continuous.comp continuous_snd
  · simpa only [Function.update_self] using hP' r hr
  · simpa only [h1 q hqp] using ⟨hT.isSymmetricLoop q hq', (hq q hq' hqp).2⟩

private theorem isJump_zero {P : ℝ → ℝ → ℂ →L[ℝ] ℂ} (hP : Continuous fun q : ℝ × ℝ => P q.1 q.2)
    (hP' : ∀ r ∈ Icc (0 : ℝ) 1, IsSymmetricLoop (P r) ∧ IsNondegeneratePotential (P r)) :
    IsJump v σ l X p (P 0) (P 1) 0 := fun A A' T T' n hT hT' hA hA' hq => by
  rw [add_zero]
  refine ⟨hasSurfaceIndex_of_path hX hp hP hP' hT hT' hA hA' hq,
    hasSurfaceIndex_of_path hX hp (P := fun r => P (1 - r)) (hP.comp
      (f := fun q : ℝ × ℝ => (1 - q.1, q.2)) (by fun_prop)) (fun r hr => hP' _
        ⟨by linarith [hr.2], by linarith [hr.1]⟩) hT' hT (by rw [hA', sub_zero])
        (by rw [hA, sub_self]) fun q hq' hqp => ?_⟩
  rw [(hq q hq' hqp).1]
  exact ⟨rfl, (hq q hq' hqp).2⟩

/-- Loops with the same odd index. -/
private theorem isJump_odd {k : ℤ} (h : HasLoopIndex B (2 * k + 1))
    (h' : HasLoopIndex B' (2 * k + 1)) : IsJump v σ l X p B B' 0 := by
  obtain ⟨P, rfl, rfl, hP, h1⟩ := h.exists_deformation h'
  exact isJump_zero hX hp hP fun r hr => ⟨(h1 r hr).1, (h1 r hr).2.1⟩

/-- A loop with an even index and a neighbour. -/
private theorem exists_isJump_even {k : ℤ} (h : HasLoopIndex B (2 * k)) (e : ℤˣ) :
    ∃ B', HasLoopIndex B' (2 * k + e) ∧ IsJump v σ l X p B B' (σ p * e) := by
  obtain ⟨c, hc, h1, ⟨hB, h2⟩, d, hd, h3⟩ := h.exists_crossing e
  let L (x t : ℝ) : ℂ →L[ℝ] ℂ := B t + x • ContinuousLinearMap.id ℝ ℂ
  have hL (x y : ℝ) : (fun t => L x t + y • ContinuousLinearMap.id ℝ ℂ) = L (x + y) :=
    funext fun t => (add_assoc _ _ _).trans (congrArg (B t + ·) (add_smul _ _ _).symm)
  have he : ((e : ℤ) : ℝ) * (e : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  set ε := min c (d - c) with hε
  have hε0 : 0 < ε := lt_min hc (sub_pos.2 hd)
  have hεc : ε ≤ c := min_le_left _ _
  have hεd : ε ≤ d - c := min_le_right _ _
  -- up to the crossing
  have h4 : IsJump v σ l X p B (L ((e : ℤ) * (c - ε))) 0 := by
    have h5 := isJump_zero hX hp (P := fun r => L ((e : ℤ) * (r * (c - ε))))
      ((h.1.contDiff.continuous.comp continuous_snd).add (by fun_prop)) fun r hr =>
        have h6 := h1 (r * (c - ε)) ⟨by nlinarith [hr.1], by nlinarith [hr.1, hr.2]⟩
        ⟨h6.1, h6.2.1⟩
    have h6 : L 0 = B := funext fun t => (congrArg (B t + ·) (zero_smul ℝ _)).trans (add_zero _)
    simpa only [zero_mul, mul_zero, one_mul, h6] using h5
  -- the crossing
  have h5 : IsJump v σ l X p (L ((e : ℤ) * (c - ε))) (L ((e : ℤ) * (c + ε))) (σ p * e) := by
    have h6 : IsJump v σ l X p (L ((e : ℤ) * c + -ε)) (L ((e : ℤ) * c + ε)) (σ p) :=
      fun A A' T T' n hT hT' hA hA' hq => HasSurfaceIndex.cross hX hp hB h2 hε0 (fun x hx hx' => by
        have h7 : (e : ℤ) * c + x = (e : ℤ) * (c + (e : ℤ) * x) := by linear_combination -x * he
        have h8 : |(e : ℤ) * x| ≤ ε := by
          rwa [abs_mul, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 e.isUnit, Int.cast_one, one_mul]
        have h9 : (e : ℤ) * x ≠ 0 := mul_ne_zero (fun h => by simp [h] at he) hx
        rw [hL, h7]
        rcases h9.lt_or_gt with h9 | h9
        · exact (h1 _ ⟨by linarith [(abs_le.1 h8).1], by linarith⟩).2.1
        · exact (h3 _ ⟨by linarith, by linarith [(abs_le.1 h8).2]⟩).2.1)
          hT hT' (hA.trans (hL _ _).symm) (hA'.trans (hL _ _).symm) hq
    rcases Int.units_eq_one_or e with rfl | rfl
    · simpa [sub_eq_add_neg] using h6
    · simpa [sub_eq_add_neg, add_comm] using h6.symm
  refine ⟨L ((e : ℤ) * (c + ε)), h3 _ ⟨by linarith, by linarith⟩, ?_⟩
  simpa using h4.trans h5 (h1 _ ⟨by linarith, by linarith⟩).1

/-- Loops with the same index. -/
private theorem isJump_of_eq {a : ℤ} (h : HasLoopIndex B a) (h' : HasLoopIndex B' a) :
    IsJump v σ l X p B B' 0 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · obtain ⟨C, hC, h1⟩ := exists_isJump_even (σ := σ) hX hp h 1
    obtain ⟨C', hC', h2⟩ := exists_isJump_even (σ := σ) hX hp h' 1
    simpa using (h1.trans (isJump_odd hX hp hC hC') hC.1).trans h2.symm hC'.1
  · exact isJump_odd hX hp h h'

/-- Loops with neighbouring indices. -/
private theorem isJump_of_add_one {a : ℤ} (h : HasLoopIndex B a) (h' : HasLoopIndex B' (a + 1)) :
    IsJump v σ l X p B B' (σ p) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · obtain ⟨C, hC, h1⟩ := exists_isJump_even (σ := σ) hX hp h 1
    simpa using h1.trans (isJump_odd hX hp hC h') hC.1
  · have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [h1] at h'
    obtain ⟨C, hC, h2⟩ := exists_isJump_even (σ := σ) hX hp h' (-1)
    have h3 : 2 * (k + 1) + ((-1 : ℤˣ) : ℤ) = 2 * k + 1 := by
      push_cast
      ring
    rw [h3] at hC
    simpa using (isJump_odd hX hp h hC).trans h2.symm hC.1

/-- **The limit at one puncture.** -/
private theorem isJump {a a' : ℤ} (h : HasLoopIndex B a) (h' : HasLoopIndex B' a') :
    IsJump v σ l X p B B' (σ p * (a' - a)) := by
  have key (m : ℕ) : ∀ {B B' : ℝ → ℂ →L[ℝ] ℂ} {a a' : ℤ}, HasLoopIndex B a → HasLoopIndex B' a' →
      a' = a + m → IsJump v σ l X p B B' (σ p * (a' - a)) := by
    induction m with
    | zero =>
      rintro B B' a a' h h' rfl
      simp only [Nat.cast_zero, add_zero] at h'
      simpa using isJump_of_eq hX hp h h'
    | succ m ih =>
      rintro B B' a a' h h' rfl
      have h1 := hasLoopIndex_conj (a + m) (lt_add_one _)
      have h2 := (ih h h1 rfl).trans (isJump_of_add_one hX hp h1 (by
        simpa only [Nat.cast_succ, add_assoc] using h')) h1.1
      convert h2 using 1
      push_cast
      ring
  rcases le_total a a' with h1 | h1
  · exact key (a' - a).toNat h h' (by lia)
  · convert (key (a - a').toNat h' h (by lia)).symm using 1
    ring

end Jump

/-- **The index on a punctured surface.** -/
theorem hasSurfaceIndex_sum [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hT : IsSurfacePotential v σ l T A) {k : v.Domain → ℤ}
    (hk : ∀ p ∈ v.punctures, HasLoopIndex (A p) (k p)) :
    HasSurfaceIndex v σ X T (∑ p ∈ v.punctures, (σ p : ℤ) * (k p - l p)) := by
  classical
  obtain ⟨r₀, hr₀⟩ := exists_forall_hasSurfaceIndex_zero hX
  set r := max r₀ (∑ p ∈ v.punctures, Real.pi * |l p| + 1)
  have hr (p : v.Domain) (hp : p ∈ v.punctures) : Real.pi * |l p| < r :=
    ((Finset.single_le_sum (f := fun p => Real.pi * (|l p| : ℤ)) (fun _ _ => by positivity)
      hp).trans_lt (lt_add_one _)).trans_le (le_max_right _ _)
  let A₀ (p : v.Domain) (t : ℝ) : ℂ →L[ℝ] ℂ :=
    (r * exp (2 * Real.pi * l p * t * I)) • (conjCLE : ℂ →L[ℝ] ℂ)
  have hA₀ (p : v.Domain) (hp : p ∈ v.punctures) : HasLoopIndex (A₀ p) (l p) :=
    hasLoopIndex_conj (l p) (hr p hp)
  have hT₀ : IsSurfacePotential v σ l (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) A₀ := by
    refine ⟨contMDiffOn_const, fun p hp => (hA₀ p hp).1, fun p hp => ?_⟩
    refine tendsto_const_nhds.congr fun z => (sub_eq_zero.2 ?_).symm
    ext1 w
    simp only [A₀, endTurn, smul_apply, smul_eq_mul, real_smul]
    ring
  let A' (s : Finset v.Domain) (q : v.Domain) : ℝ → ℂ →L[ℝ] ℂ := if q ∈ s then A q else A₀ q
  have hA' (s : Finset v.Domain) (q : v.Domain) (hq : q ∈ v.punctures) :
      IsSymmetricLoop (A' s q) ∧ IsNondegeneratePotential (A' s q) := by
    dsimp only [A']
    split_ifs
    exacts [⟨(hk q hq).1, (hk q hq).2.1⟩, ⟨(hA₀ q hq).1, (hA₀ q hq).2.1⟩]
  suffices h : ∀ T, IsSurfacePotential v σ l T (A' v.punctures) →
      HasSurfaceIndex v σ X T (∑ p ∈ v.punctures, (σ p : ℤ) * (k p - l p)) from
    h T (hT.congr fun p hp => if_pos hp)
  refine Finset.induction_on' v.punctures (motive := fun s => ∀ T,
    IsSurfacePotential v σ l T (A' s) →
      HasSurfaceIndex v σ X T (∑ p ∈ s, (σ p : ℤ) * (k p - l p))) ?_ ?_
  · exact fun T hT => (hr₀ r (le_max_left _ _)).deform hX (A := fun _ => A₀) hT₀
      (hT.congr fun p _ => (if_neg (Finset.notMem_empty p)).symm)
      (fun p hp => (hA₀ p hp).1.contDiff.continuous.comp continuous_snd)
      fun p hp _ _ => ⟨(hA₀ p hp).1, (hA₀ p hp).2.1⟩
  · intro p s hp hs hps ih T hT
    obtain ⟨T', hT', -⟩ := exists_isSurfacePotential σ l fun q hq => (hA' s q hq).1
    have h1 := (isJump hX hp (hA₀ p hp) (hk p hp) (A' s) (A' (insert p s)) T' T _ hT' hT
      (if_neg hps) (if_pos (Finset.mem_insert_self p s)) fun q hq hqp =>
        ⟨by simp [A', hqp], (hA' s q hq).2⟩).1 (ih T' hT')
    rwa [Finset.sum_insert hps, add_comm]

end FarFloer.Taubes

/-
Lemmas only: the curve of sampled signs passes the middle of each window.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveSampling.Window

/-!
# The curve passes the middle of a window

Near the middle of a window some edge of the edge of the corner has squares above each other along
the third axis, and the sampled sign changes between two of them as the function changes at a rate
along it.

## Main results

* `FloerLinks.Lattice.CurveWindow.exists_interfaceChain_ne_zero`
-/

noncomputable section

open Set Metric Grid Grid.Cubical
open FloerLinks.Detection (edgeCube edgeSquare sidePlane)
open scoped InnerProductSpace

namespace FloerLinks.Lattice

/-- Different signs one step apart between different ends. -/
theorem exists_ne_succ (f : ℤ → Bool) (a : ℤ) (k : ℕ) (h : f a ≠ f (a + k)) :
    ∃ j, a ≤ j ∧ j < a + k ∧ f j ≠ f (j + 1) := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    by_cases e : f a = f (a + k)
    · refine ⟨a + k, by omega, by omega, ?_⟩
      rw [← e, add_assoc]
      exact_mod_cast h
    · obtain ⟨j, h₁, h₂, h₃⟩ := ih e
      exact ⟨j, h₁, by omega, h₃⟩

namespace CurveWindow

variable {N M : ℕ} {P : Finset Vertex} {g : Space → ℝ} {z : Space} {ρ m : ℝ}
  (w : CurveWindow N P g z ρ m)

include w in
/-- **Near the middle of a window the curve passes.** -/
theorem exists_interfaceChain_ne_zero (hN : 0 < N) (hM : 0 < M) (hg : Differentiable ℝ g)
    (hgz : g z = 0) {G : ℝ} (hG : ∀ x, dist x z ≤ ρ → ‖fderiv ℝ g x‖ ≤ G) {K : ℕ}
    (hK : 6 * G < m * K) (hn : ((2 * K + 10 : ℕ) : ℝ) / (N * M : ℕ) ≤ ρ) :
    ∃ a b, interfaceChain (fineCubes M P) (sampledSign (N * M) g) a b ≠ 0 ∧
      dist (vertexPoint (N * M) a) z ≤ ((K + 5 : ℕ) : ℝ) / (N * M : ℕ) := by
  set n : ℕ := N * M with hnn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.mul_pos hN hM)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set Z : Plane → ℝ := fun q => z (axisIndex q) * n
  have hZ : ∀ q, pointCoord q (latticeCoords N z) = Z q / M := fun q => by
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    simp only [Z, n, pointCoord_latticeCoords, Nat.cast_mul]
    field_simp
  -- an axis of the edge and the coordinate of a start
  obtain ⟨p, q, hpq, hZq, X, hX, hpat⟩ : ∃ p q,
      ((p = w.axisA ∧ q = w.axisB ∧ w.shape ≠ .straight) ∨ (p = w.axisB ∧ q = w.axisA)) ∧
      Z q = ((M : ℤ) * normalCoord q w.corner : ℤ) ∧ ∃ X : ℤ, |(X : ℝ) - Z p| ≤ 1 ∧
        let inside := decide ((M : ℤ) * normalCoord p w.corner ≤ X)
        if p = w.axisA then
          w.shape.contains (inside == w.sideA) true ≠ w.shape.contains (inside == w.sideA) false
        else w.shape.contains true (inside == w.sideB) ≠
          w.shape.contains false (inside == w.sideB) := by
    have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have hedge := w.onEdge
    simp only [hZ] at hedge
    have hzero : ∀ (q : Plane) (s : Bool),
        sideSgn s * (Z q / M - normalCoord q w.corner) = 0 →
        Z q = ((M : ℤ) * normalCoord q w.corner : ℤ) := fun q s h => by
      have : Z q / M = normalCoord q w.corner :=
        sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by cases s <;> simp [sideSgn]))
      rw [div_eq_iff hM'.ne'] at this
      push_cast
      linarith
    have hhalf : ∀ (p : Plane) (s : Bool), 0 ≤ sideSgn s * (Z p / M - normalCoord p w.corner) →
        ∃ X : ℤ, |(X : ℝ) - Z p| ≤ 1 ∧ decide ((M : ℤ) * normalCoord p w.corner ≤ X) = s :=
      fun p s h => by
      cases s
      · have hle : Z p ≤ M * (normalCoord p w.corner : ℝ) := by
          simp [sideSgn] at h
          rw [div_le_iff₀ hM'] at h
          linarith
        refine ⟨⌈Z p⌉ - 1, ?_, decide_eq_false ?_⟩
        · have := Int.le_ceil (Z p)
          have := Int.ceil_lt_add_one (Z p)
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · have : ⌈Z p⌉ ≤ (M : ℤ) * normalCoord p w.corner := Int.ceil_le.2 (by push_cast; linarith)
          omega
      · have hle : (M : ℝ) * normalCoord p w.corner ≤ Z p := by
          simp [sideSgn] at h
          rw [le_div_iff₀ hM'] at h
          linarith
        refine ⟨⌊Z p⌋, ?_, decide_eq_true (Int.le_floor.2 (by push_cast; linarith))⟩
        have := Int.floor_le (Z p)
        have := Int.lt_floor_add_one (Z p)
        rw [abs_le]
        constructor <;> linarith
    have hflip : ∀ (s : Bool) (x : ℝ), sideSgn s * x ≤ 0 → 0 ≤ sideSgn (!s) * x := fun s x h => by
      cases s <;> simp [sideSgn] at h ⊢ <;> linarith
    revert hedge
    cases hs : w.shape <;> simp only [CornerShape.OnEdge] <;> intro hedge
    · refine ⟨w.axisB, w.axisA, .inr ⟨rfl, rfl⟩, hzero _ _ hedge, ⌊Z w.axisB⌋, ?_, ?_⟩
      · have := Int.floor_le (Z w.axisB)
        have := Int.lt_floor_add_one (Z w.axisB)
        rw [abs_le]
        constructor <;> linarith
      · rw [if_neg w.ne_ab.symm]
        simp [CornerShape.contains]
    · rcases hedge with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · obtain ⟨X, hX, hin⟩ := hhalf _ _ h₁
        refine ⟨w.axisB, w.axisA, .inr ⟨rfl, rfl⟩, hzero _ _ h₀, X, hX, ?_⟩
        rw [if_neg w.ne_ab.symm, hin]
        simp [CornerShape.contains]
      · obtain ⟨X, hX, hin⟩ := hhalf _ _ h₁
        refine ⟨w.axisA, w.axisB, .inl ⟨rfl, rfl, by simp⟩, hzero _ _ h₀, X, hX, ?_⟩
        rw [if_pos rfl, hin]
        simp [CornerShape.contains]
    · rcases hedge with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · obtain ⟨X, hX, hin⟩ := hhalf _ _ (hflip _ _ h₁)
        refine ⟨w.axisB, w.axisA, .inr ⟨rfl, rfl⟩, hzero _ _ h₀, X, hX, ?_⟩
        rw [if_neg w.ne_ab.symm, hin]
        cases w.sideB <;> simp [CornerShape.contains]
      · obtain ⟨X, hX, hin⟩ := hhalf _ _ (hflip _ _ h₁)
        refine ⟨w.axisA, w.axisB, .inl ⟨rfl, rfl, by simp⟩, hzero _ _ h₀, X, hX, ?_⟩
        rw [if_pos rfl, hin]
        cases w.sideA <;> simp [CornerShape.contains]
  have hpq' : (p = w.axisA ∧ q = w.axisB) ∨ (p = w.axisB ∧ q = w.axisA) :=
    hpq.imp_left fun h => ⟨h.1, h.2.1⟩
  obtain ⟨hpne, hpr, hqr⟩ : p ≠ q ∧ p ≠ w.axisR ∧ q ≠ w.axisR := by
    rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨w.ne_ab, w.ne_ar, w.ne_br⟩, ⟨w.ne_ab.symm, w.ne_br, w.ne_ar⟩]
  obtain ⟨k, hk, hkr⟩ := exists_eq_sidePlane hpne hpr hqr
  -- the edges above each other
  let f : ℤ → Plane → ℤ := fun i s =>
    if s = p then X else if s = q then (M : ℤ) * normalCoord q w.corner else ⌊Z w.axisR⌋ + i
  let a : ℤ → Vertex := fun i => ⟨f i .yz, f i .xz, f i .xy⟩
  have ha : ∀ i s, normalCoord s (a i) = f i s := fun i s => by cases s <;> rfl
  have hcoord : ∀ i s, |vertexPoint n (a i) (axisIndex s) - z (axisIndex s)| ≤
      (1 + if s = w.axisR then |(i : ℝ)| else 0) / n := fun i s => by
    rw [vertexPoint_apply_axisIndex, show z (axisIndex s) = Z s / n by simp [Z, hn0.ne'],
      ← sub_div, abs_div, abs_of_pos hn0, ha]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    rcases eq_or_eq_or_eq_of_ne hpne hpr hqr s with rfl | rfl | rfl
    · simpa [f, hpr] using hX
    · simp only [f, if_neg hpne.symm, if_true, if_neg hqr, hZq]
      simp
    · simp only [f, if_neg hpr.symm, if_neg hqr.symm, if_true, Int.cast_add]
      have := Int.floor_le (Z w.axisR)
      have := Int.lt_floor_add_one (Z w.axisR)
      have := le_abs_self (i : ℝ)
      have := neg_abs_le (i : ℝ)
      rw [abs_le]
      constructor <;> linarith
  have hdist : ∀ i, dist (vertexPoint n (a i)) z ≤ (3 + |(i : ℝ)|) / n := fun i => by
    rw [dist_eq_norm]
    refine (norm_le_axes hpne hpr hqr _).trans ?_
    simp only [PiLp.sub_apply]
    have h₁ := hcoord i p
    have h₂ := hcoord i q
    have h₃ := hcoord i w.axisR
    rw [if_neg hpr] at h₁
    rw [if_neg hqr] at h₂
    rw [if_pos rfl] at h₃
    rw [add_zero] at h₁ h₂
    have : (3 + |(i : ℝ)|) / n = 1 / n + 1 / n + (1 + |(i : ℝ)|) / n := by ring
    linarith
  set eR : Space := EuclideanSpace.single (axisIndex w.axisR) (1 : ℝ)
  let y : ℤ → Space := fun i => vertexPoint n (a i) +
    (1 / (2 * n) : ℝ) • (EuclideanSpace.single (axisIndex p) (1 : ℝ) + sideSgn false • eR)
  have hy : ∀ i, y i = y 0 + ((i : ℝ) / n) • eR := fun i => by
    have e : vertexPoint n (a i) = vertexPoint n (a 0) + ((i : ℝ) / n) • eR := by
      ext j
      obtain ⟨s, rfl⟩ : ∃ s, axisIndex s = j := by
        fin_cases j
        exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
      simp only [PiLp.add_apply, PiLp.smul_apply, vertexPoint_apply_axisIndex, eR,
        PiLp.single_apply, smul_eq_mul, ha]
      rcases eq_or_eq_or_eq_of_ne hpne hpr hqr s with rfl | rfl | rfl
      · simp [f, axisIndex_ne hpr]
      · simp [f, hpne.symm, axisIndex_ne hqr]
      · simp [f, hpr.symm, hqr.symm]
        ring
    simp only [y, e]
    abel
  have hy' : ∀ i, y (i + 1) = vertexPoint n (a i) +
      (1 / (2 * n) : ℝ) • (EuclideanSpace.single (axisIndex p) (1 : ℝ) + sideSgn true • eR) :=
    fun i => by
    have := hy i
    rw [hy (i + 1), Int.cast_add, Int.cast_one, add_div, add_smul, ← add_assoc, ← this]
    simp only [y, sideSgn, if_true, Bool.false_eq_true, if_false]
    module
  have hy0 : dist (y 0) z ≤ 4 / n := by
    have h₁ := hdist 0
    rw [Int.cast_zero, abs_zero, add_zero] at h₁
    have h₂ : dist (y 0) (vertexPoint n (a 0)) ≤ 1 / n := dist_centre_le n (a 0) p w.axisR false
    have : (4 : ℝ) / n = 3 / n + 1 / n := by ring
    linarith [dist_triangle (y 0) (vertexPoint n (a 0)) z]
  push_cast at hn
  have hK4 : (4 : ℝ) / n + (K : ℝ) / n ≤ ρ := by
    refine le_trans (le_of_eq (add_div _ _ _).symm) (le_trans ?_ hn)
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) K]) hn0.le
  have hρ4 : (4 : ℝ) / n ≤ ρ := by linarith [show (0 : ℝ) ≤ (K : ℝ) / n by positivity]
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans
    (hG z (by rw [dist_self]; linarith [dist_nonneg (x := y 0) (y := z)]))
  have hg0 : |g (y 0)| ≤ G * (4 / n) := by
    have := (convex_closedBall z ρ).norm_image_sub_le_of_norm_fderiv_le (fun x _ => hg x)
      (fun x hx => hG x hx) (mem_closedBall_self (by linarith [dist_nonneg (x := y 0) (y := z)]))
      (mem_closedBall.2 (hy0.trans hρ4))
    rw [hgz, sub_zero, ← dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hy0 hG₀)
  obtain ⟨hup, -, -⟩ := mul_abs_le_abs_sub hg
    (show |sideSgn w.rising| = 1 by cases w.rising <;> simp [sideSgn])
    (show ‖eR‖ = 1 by simp [eR]) (show dist (y 0) z + |(K : ℝ) / n| ≤ ρ by
      rw [abs_of_nonneg (by positivity)]; linarith) w.slope
  obtain ⟨-, hdn, -⟩ := mul_abs_le_abs_sub hg
    (show |sideSgn w.rising| = 1 by cases w.rising <;> simp [sideSgn])
    (show ‖eR‖ = 1 by simp [eR]) (show dist (y 0) z + |-((K : ℝ) / n)| ≤ ρ by
      rw [abs_neg, abs_of_nonneg (by positivity)]; linarith) w.slope
  have hk₁ := hup (by positivity)
  have hk₂ := hdn (by linarith [show (0 : ℝ) ≤ (K : ℝ) / n by positivity])
  have hgap : G * (4 / n) < m * ((K : ℝ) / n) := by
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right hn0]
    linarith
  have hends : decide (0 < g (y (-K))) ≠ decide (0 < g (y (-K + (2 * K : ℕ)))) := by
    rw [hy (-(K : ℤ)), hy (-(K : ℤ) + (2 * K : ℕ))]
    push_cast
    rw [show -(K : ℝ) + 2 * K = K by ring, neg_div]
    obtain ⟨l₁, l₂⟩ := abs_le.1 hg0
    revert hk₁ hk₂
    cases w.rising <;> simp only [sideSgn, if_true, Bool.false_eq_true, if_false] <;>
      intro hk₁ hk₂
    · rw [decide_eq_true (by linarith), decide_eq_false (by linarith)]
      simp
    · rw [decide_eq_false (by linarith), decide_eq_true (by linarith)]
      simp
  obtain ⟨i, hi₁, hi₂, hne⟩ := exists_ne_succ (fun i => decide (0 < g (y i))) _ _ hends
  have hiK : |(i : ℝ)| ≤ K := by
    have h₁ : (-(K : ℤ) : ℝ) ≤ i := by exact_mod_cast hi₁
    have h₂ : (i : ℝ) ≤ (K : ℤ) := by exact_mod_cast (show i ≤ (K : ℤ) by omega)
    push_cast at h₁ h₂
    exact abs_le.2 ⟨h₁, h₂⟩
  have hdi : dist (vertexPoint n (a i)) z ≤ ((K + 5 : ℕ) : ℝ) / n := by
    refine (hdist i).trans (div_le_div_of_nonneg_right ?_ hn0.le)
    push_cast
    linarith
  refine ⟨a i, p.normal.translate (a i), ?_, hdi⟩
  rcases w.outside_at_edge hN hM hk hkr hpq' (hdi.trans (by
      refine le_trans (div_le_div_of_nonneg_right ?_ hn0.le) hn
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) K])) with hc | ⟨-, -, hc⟩
  · exfalso
    have hmem : ∀ i' j', edgeCube p (a i) i' j' ∉ fineCubes M P ↔ _ := fun i' j' =>
      w.notMem_fineCubes_iff hN hM (vertexVector_mem_edgeCube p (a i) i' j')
        (by
          rw [← vertexPoint_eq_latticeSpace]
          refine hdi.trans (le_trans (div_le_div_of_nonneg_right ?_ hn0.le) hn)
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) K])
    have hcp : ∀ x, normalCoord p (edgeCube p (a i) x x) = X := fun x => by
      rw [normalCoord_edgeCube, ha]
      cases p <;> cases x <;> simp [f, sidePlane]
    have hcq : ∀ x, normalCoord q (edgeCube p (a i) x x) =
        (M : ℤ) * normalCoord q w.corner - if x = true then 1 else 0 := fun x => by
      have hfq : f i q = (M : ℤ) * normalCoord q w.corner := by simp [f, hpne.symm]
      rw [normalCoord_edgeCube, ha, hfq, hk]
      cases p <;> cases k <;> cases x <;> simp [sidePlane]
    have := not_congr (hc false false true true)
    rw [hmem, hmem] at this
    have h0 := hcp false
    have h1 := hcp true
    have h2 := hcq false
    have h3 := hcq true
    rcases hpq with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩
    · rw [h0, h1, h2, h3] at this
      simp only [if_true] at hpat
      revert this hpat
      generalize (decide ((M : ℤ) * normalCoord w.axisA w.corner ≤ X) == w.sideA) = α
      cases α <;> cases w.shape <;> cases w.sideB <;> simp [CornerShape.contains]
    · rw [h0, h1, h2, h3] at this
      simp only [if_neg w.ne_ab.symm] at hpat
      revert this hpat
      generalize (decide ((M : ℤ) * normalCoord w.axisB w.corner ≤ X) == w.sideB) = β
      cases β <;> cases w.shape <;> cases w.sideA <;> simp [CornerShape.contains]
  rw [interfaceChain_edge hc]
  simp only [sampledSign, latticeSpace_squareCentre, ← hkr, Bool.not_false, Bool.not_true,
    decide_eq_true_eq]
  have hne' : decide (0 < g (y i)) ≠ decide (0 < g (y (i + 1))) := hne
  rw [hy' i, ne_eq, decide_eq_decide] at hne'
  simp only [y] at hne'
  change (_ - _) * _ ≠ (0 : ℤ)
  refine mul_ne_zero ?_ (mul_ne_zero (by cases k <;> simp) (by split_ifs <;> simp))
  split_ifs <;> simp <;> tauto

end CurveWindow

end FloerLinks.Lattice

end

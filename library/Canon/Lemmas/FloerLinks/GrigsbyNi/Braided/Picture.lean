/-
The diagram of a closed braid seen from a puncture between its strands.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braided.Nodes
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braided.Squash
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.RayCode

/-!
# A closed braid seen from a puncture between its strands

Let `K` be the image of a closed braid of a word on `m` strands under the map about the vertical
line through `(m - n + 1/2, 0)`, so that the slots `< n` go round the line and the others beside
it.  The projection of `K` has the meetings and crossings of the word as its nodes on the ray of
angle `0`, and the code of the word as its strand code.

## Main result

* `FloerLinks.GrigsbyNi.Braided.exists_presents_wordCode`.
-/

open Grid.BraidGrid Relation Set Function Reidemeister Diagram Knot KhovanovB
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerLinks.GrigsbyNi.Braided

open Seam Braid Braid.ClosedBraid FloerLinks.GrigsbyNi FloerLinks.GrigsbyNi.Braiding

variable {m n l : ℕ} {w : List (Fin (m - 1) × Bool)} {hn : n ≤ m} {f : Fin l → Fin m}
  {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}

variable (m n) in
/-- The place of the line on the ray of angle `0`. -/
def puncture : ℝ := (m : ℝ) - n + 1 / 2

/-- The puncture lies right of the axis. -/
theorem puncture_pos (hn : n ≤ m) : 0 < puncture m n := by
  have : (n : ℝ) ≤ m := by exact_mod_cast hn
  rw [puncture]
  linarith

/-- The coordinates of the shadow of a point of a closed braid. -/
theorem vertProj_apply_eq (hC : IsClosedBraidFrom w f C) (i : Fin l) (t : ℝ) :
    vertProj (C i t) = !₂[(strandPos w (f i) (speed w f i * t)).1 * Real.cos (speed w f i * t),
      (strandPos w (f i) (speed w f i * t)).1 * Real.sin (speed w f i * t)] := by
  ext j
  rw [hC.2 i t]
  fin_cases j <;> simp [vertProj, cyl, speed]

/-- The shadow of a point at a full turn. -/
theorem Lies.shadow (hC : IsClosedBraidFrom w f C) {i : Fin l} {t : ℝ} {κ : Fin m}
    (h : Lies w f i t 0 κ) : vertProj (C i t) = !₂[(m : ℝ) - κ, 0] := by
  have hl := h.lap (by simp)
  obtain ⟨z, hz, -⟩ := h
  rw [vertProj_apply_eq hC, strandPos_eq_pagePos, hl.1, hl.2, mul_zero, strand_zero, hz, add_zero]
  have hcos : Real.cos (z * (2 * π)) = 1 := Real.cos_int_mul_two_pi z
  have hsin : Real.sin (z * (2 * π)) = 0 := Real.sin_eq_zero_iff.2 ⟨2 * z, by push_cast; ring⟩
  simp [pagePos, hcos, hsin]

/-- The points of a closed braid over the positive half axis are at full turns. -/
theorem exists_lies_of_shadow (hC : IsClosedBraidFrom w f C) {i : Fin l} {t : ℝ}
    (h1 : vertProj (C i t) 1 = 0) (h0 : 0 < vertProj (C i t) 0) :
    ∃ κ, Lies w f i t 0 κ ∧ vertProj (C i t) = !₂[(m : ℝ) - κ, 0] := by
  rw [vertProj_apply_eq hC] at h1 h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h0
  set θ := speed w f i * t with hθ
  set r := (strandPos w (f i) θ).1
  have hr : 0 < r := lt_of_lt_of_le one_pos (one_le_strandPos_fst w (f i) θ)
  have hs : Real.sin θ = 0 := (mul_eq_zero.1 h1).resolve_left hr.ne'
  have hc : 0 < Real.cos θ := pos_of_mul_pos_right h0 hr.le
  have hc1 : Real.cos θ = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff θ).1 hc1
  have hl : Lies w f i t 0 ((strandPerm w ^ z) (f i)) :=
    ⟨z, by rw [← hθ, ← hz]; ring, rfl⟩
  exact ⟨_, hl, hl.shadow hC⟩

/-- No point of a closed braid is over the puncture. -/
theorem shadow_ne_puncture (hC : IsClosedBraidFrom w f C) (hn : n ≤ m) (i : Fin l) (t : ℝ) :
    vertProj (C i t) ≠ !₂[puncture m n, 0] := by
  intro h
  obtain ⟨κ, -, hκ⟩ := exists_lies_of_shadow hC (i := i) (t := t) (by rw [h]; simp)
    (by rw [h]; simpa using puncture_pos hn)
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) (h.symm.trans hκ)
  simp only [puncture, Matrix.cons_val_zero] at h0
  have h2 : (2 * (n : ℤ) : ℤ) = 2 * (κ : ℕ) + 1 := by
    have : (2 * (n : ℝ) : ℝ) = 2 * ((κ : ℕ) : ℝ) + 1 := by linarith
    exact_mod_cast this
  omega

/-- The shadow of the image of a point. -/
theorem vertProj_image {a : ℝ} (hK : ∀ i t, K i t = pushMap a 0 (C i t)) (i : Fin l) (t : ℝ) :
    vertProj (K i t) = pushPlane a (vertProj (C i t)) := by
  rw [hK, vertProj_pushMap]

/-- The shadow of the velocity of the image of a point. -/
theorem vertProj_deriv_image (hC : IsClosedBraidFrom w f C) (hn : n ≤ m)
    (hK : ∀ i t, K i t = pushMap (puncture m n) 0 (C i t)) (i : Fin l) (t : ℝ) :
    vertProj (deriv (K i) t) =
      pushVelocity (puncture m n) (vertProj (C i t)) (vertProj (deriv (C i) t)) := by
  rw [← deriv_vertProj_comp ((K.contDiff i).differentiable (by simp) t)]
  have hγ : HasDerivAt (fun s => vertProj (C i s)) (vertProj (deriv (C i) t)) t :=
    vertProjL.hasFDerivAt.comp_hasDerivAt t
      ((C.contDiff i).differentiable (by simp) t).hasDerivAt
  rw [show (fun s => vertProj (K i s)) = fun s => pushPlane (puncture m n) (vertProj (C i s)) from
    funext fun s => vertProj_image hK i s]
  exact (hasDerivAt_pushPlane hγ (shadow_ne_puncture hC hn i t)).deriv

/-- Equal shadows of images come from equal shadows. -/
theorem vertProj_image_eq_iff (hC : IsClosedBraidFrom w f C) (hn : n ≤ m)
    (hK : ∀ i t, K i t = pushMap (puncture m n) 0 (C i t)) {i j : Fin l} {s t : ℝ} :
    vertProj (K i s) = vertProj (K j t) ↔ vertProj (C i s) = vertProj (C j t) := by
  rw [vertProj_image hK, vertProj_image hK]
  exact ⟨pushPlane_injective (shadow_ne_puncture hC hn i s) (shadow_ne_puncture hC hn j t),
    congrArg _⟩

/-- The heights of images are ordered as the heights. -/
theorem image_height_lt {a : ℝ} (hK : ∀ i t, K i t = pushMap a 0 (C i t)) {i j : Fin l} {s t : ℝ} :
    K i s 2 < K j t 2 ↔ C i s 2 < C j t 2 := by
  rw [hK, hK, pushMap_zero_apply_two, pushMap_zero_apply_two, add_lt_add_iff_left,
    div_lt_div_iff_of_pos_right Real.pi_pos, Real.arctan_strictMono.lt_iff_lt]

/-- Velocities over one point keep the sign of their determinant. -/
theorem planeDet_image (hC : IsClosedBraidFrom w f C) (hn : n ≤ m)
    (hK : ∀ i t, K i t = pushMap (puncture m n) 0 (C i t)) {i j : Fin l} {s t : ℝ}
    (h : vertProj (C i s) = vertProj (C j t)) :
    ∃ J > 0, planeDet (vertProj (deriv (K i) s)) (vertProj (deriv (K j) t)) =
      J * planeDet (vertProj (deriv (C i) s)) (vertProj (deriv (C j) t)) := by
  obtain ⟨J, hJ, hdet⟩ := exists_planeDet_pushVelocity (shadow_ne_puncture hC hn i s)
  refine ⟨J, hJ, ?_⟩
  rw [vertProj_deriv_image hC hn hK, vertProj_deriv_image hC hn hK, ← h, hdet]

/-- **The image has a projection in general position.** -/
theorem exists_projection (hC : IsClosedBraidFrom w f C) (hn : n ≤ m)
    (hK : ∀ i t, K i t = pushMap (puncture m n) 0 (C i t)) :
    ∃ P : PlaneDiagram l, P.IsProjectionOf K ∧ (∀ i t, P i t = vertProj (K i t)) ∧
      ∀ i s, P.IsOver i s ↔ ∃ j t, vertProj (K i s) = vertProj (K j t) ∧
        ¬ SameParam i j s t ∧ K j t 2 < K i s 2 := by
  have himm : ∀ i t, vertProj (deriv (K i) t) ≠ 0 := by
    intro i t h0
    obtain ⟨J, hJ, hdet⟩ := exists_planeDet_pushVelocity (shadow_ne_puncture hC hn i t)
    rw [vertProj_deriv_image hC hn hK] at h0
    set U := vertProj (deriv (C i) t)
    have e := hdet U !₂[-U 1, U 0]
    rw [h0] at e
    simp only [planeDet, PiLp.zero_apply, zero_mul, sub_self, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e
    have e' := (mul_eq_zero.1 e.symm).resolve_left hJ.ne'
    refine hC.vertProj_deriv_ne_zero i t ?_
    ext j
    fin_cases j
    · show U 0 = 0
      nlinarith [sq_nonneg (U 0), sq_nonneg (U 1)]
    · show U 1 = 0
      nlinarith [sq_nonneg (U 0), sq_nonneg (U 1)]
  have htrans : ∀ i j s t, vertProj (K i s) = vertProj (K j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (K i) s), vertProj (deriv (K j) t)] := by
    intro i j s t h hne
    have h' := (vertProj_image_eq_iff hC hn hK).1 h
    obtain ⟨J, hJ, hdet⟩ := planeDet_image hC hn hK h'
    apply linearIndependent_of_planeDet_ne_zero
    rw [hdet]
    refine mul_ne_zero hJ.ne' ?_
    obtain ⟨ha, c, hc, hsl⟩ := (hC.vertProj_eq_and_not_sameParam_iff i j s t).1 ⟨h', hne⟩
    rcases hsl with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact (hC.planeDet_deriv_neg ha c hc hi hj).ne
    · obtain ⟨z, hz⟩ := ha
      have hneg := hC.planeDet_deriv_neg ⟨-z, by push_cast; linarith⟩ c
        (by rw [hC.lapDepth_eq_of_angle ⟨z, hz⟩, hc]) hj hi
      intro h0
      simp only [planeDet] at h0 hneg
      linarith
  have htriple : ∀ i j k s t u, vertProj (K i s) = vertProj (K j t) →
      vertProj (K j t) = vertProj (K k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := fun i j k s t u h h' =>
    hC.no_triple i j k s t u ((vertProj_image_eq_iff hC hn hK).1 h)
      ((vertProj_image_eq_iff hC hn hK).1 h')
  exact ⟨PlaneDiagram.ofLink K himm htrans htriple,
    PlaneDiagram.isProjectionOf_ofLink K himm htrans htriple, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- The depth of a passage is half way through its letter. -/
theorem lap_passage {p : Node n w.length → Fin l × ℝ} (hp : IsNodeParam w hn f p)
    (c : Fin w.length) (b : Bool) :
    lapDepth w (speed w f (p (Sum.inr (c, b))).1 * (p (Sum.inr (c, b))).2) = c + 1 / 2 ∧
      strandPerm (w.take c) (lapStrand w (f (p (Sum.inr (c, b))).1)
        (speed w f (p (Sum.inr (c, b))).1 * (p (Sum.inr (c, b))).2)) = entry w c b := by
  obtain ⟨h1, h2⟩ := (hp (Sum.inr (c, b))).lap (nodeFraction_mem _)
  rw [h1, h2]
  have hL : (w.length : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt c.isLt))
  refine ⟨?_, by simp [nodeStrand]⟩
  rw [nodeFraction, mul_div_cancel₀ _ hL]

/-- The two passages of a letter lie over each other, the one from the upper position above for a
positive letter. -/
theorem passages_over (hC : IsClosedBraidFrom w f C) {p : Node n w.length → Fin l × ℝ}
    (hp : IsNodeParam w hn f p) (c : Fin w.length) :
    vertProj (C (p (Sum.inr (c, true))).1 (p (Sum.inr (c, true))).2) =
        vertProj (C (p (Sum.inr (c, false))).1 (p (Sum.inr (c, false))).2) ∧
      ¬ SameParam (p (Sum.inr (c, true))).1 (p (Sum.inr (c, false))).1
        (p (Sum.inr (c, true))).2 (p (Sum.inr (c, false))).2 ∧
      C (p (Sum.inr (c, false))).1 (p (Sum.inr (c, false))).2 2 <
        C (p (Sum.inr (c, true))).1 (p (Sum.inr (c, true))).2 2 ∧
      (0 < planeDet (vertProj (deriv (C (p (Sum.inr (c, false))).1) (p (Sum.inr (c, false))).2))
        (vertProj (deriv (C (p (Sum.inr (c, true))).1) (p (Sum.inr (c, true))).2)) ↔
          sgn w c = false) := by
  set i := (p (Sum.inr (c, true))).1
  set s := (p (Sum.inr (c, true))).2
  set j := (p (Sum.inr (c, false))).1
  set t := (p (Sum.inr (c, false))).2
  obtain ⟨hd1, hs1⟩ := lap_passage hp c true
  obtain ⟨hd2, hs2⟩ := lap_passage hp c false
  have hang : ∃ z : ℤ, speed w f i * s - speed w f j * t = z * (2 * π) := by
    obtain ⟨z, hz, -⟩ := hp (Sum.inr (c, true))
    obtain ⟨z', hz', -⟩ := hp (Sum.inr (c, false))
    refine ⟨z - z', ?_⟩
    rw [hz, hz']
    simp only [nodeFraction]
    push_cast
    ring
  have hang' : ∃ z : ℤ, speed w f j * t - speed w f i * s = z * (2 * π) := by
    obtain ⟨z, hz⟩ := hang
    exact ⟨-z, by push_cast; linarith⟩
  have hz : ∀ k u, C k u 2 = -(strand w (lapStrand w (f k) (speed w f k * u))
      (lapDepth w (speed w f k * u))).im := hC.apply_two
  have hlo : (lo w c : ℕ) = (w.get c).1.val := rfl
  have hhi : (hi w c : ℕ) = (w.get c).1.val + 1 := rfl
  rw [hz, hz, hd1, hd2]
  cases hsg : sgn w c
  · -- the overpassage of a negative letter comes from the lower position
    have hg : (w.get c).2 = false := hsg
    have e1 : (strandPerm (w.take c) (lapStrand w (f i) (speed w f i * s))).val =
        (w.get c).1.val := by
      rw [hs1, show entry w c true = lo w c by simp [entry, side, hsg]]
      exact hlo
    have e2 : (strandPerm (w.take c) (lapStrand w (f j) (speed w f j * t))).val =
        (w.get c).1.val + 1 := by
      rw [hs2, show entry w c false = hi w c by simp [entry, side, hsg]]
      exact hhi
    obtain ⟨h1, h2⟩ := (hC.vertProj_eq_and_not_sameParam_iff i j s t).2
      ⟨hang, c, hd1, Or.inl ⟨e1, e2⟩⟩
    have hneg := hC.planeDet_deriv_neg hang c hd1 e1 e2
    refine ⟨h1, h2, ?_, iff_of_true ?_ rfl⟩
    · rw [strand_mid_left_im w _ c e1, strand_mid_right_im w _ c e2, hg]
      norm_num
    · simp only [planeDet] at hneg ⊢
      linarith
  · have hg : (w.get c).2 = true := hsg
    have e1 : (strandPerm (w.take c) (lapStrand w (f i) (speed w f i * s))).val =
        (w.get c).1.val + 1 := by
      rw [hs1, show entry w c true = hi w c by simp [entry, side, hsg]]
      exact hhi
    have e2 : (strandPerm (w.take c) (lapStrand w (f j) (speed w f j * t))).val =
        (w.get c).1.val := by
      rw [hs2, show entry w c false = lo w c by simp [entry, side, hsg]]
      exact hlo
    obtain ⟨h1, h2⟩ := (hC.vertProj_eq_and_not_sameParam_iff i j s t).2
      ⟨hang, c, hd1, Or.inr ⟨e1, e2⟩⟩
    have hneg := hC.planeDet_deriv_neg hang' c hd2 e2 e1
    refine ⟨h1, h2, ?_, iff_of_false hneg.le.not_gt (by simp)⟩
    rw [strand_mid_right_im w _ c e1, strand_mid_left_im w _ c e2, hg]
    norm_num

/-- When every component passes a position below `n`, every other position takes part in a
letter. -/
theorem isTouched_of_components (hC : IsClosedBraidFrom w f C)
    (hmeet : ∀ i, ∃ k : Fin m, (k : ℕ) < n ∧ (strandPerm w).SameCycle (f i) k) :
    IsTouched w n := by
  intro k hk
  by_contra hno
  push Not at hno
  have hfix : strandPerm w k = k := by
    have h := strandPerm_take_eq_of_not_mem w k (j := 0) (Nat.zero_le w.length) le_rfl
      fun c _ _ => by
        simp only [List.take_zero, strandPerm_nil, Equiv.Perm.one_apply]
        exact ⟨fun e => (hno c).1 (Fin.ext e), fun e => (hno c).2 (Fin.ext e)⟩
    simpa [strandPerm_nil] using h
  obtain ⟨c, hc, -⟩ := hC.1 k
  obtain ⟨k', hk', hc'⟩ := hmeet c
  obtain ⟨z, hz⟩ := hc.symm.trans hc'
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hz
  rw [← hz] at hk'
  omega

/-- **The ray data and the code of the image are those of the word.** -/
theorem exists_rayData_isCode (hC : IsClosedBraidFrom w f C)
    (hmeet : ∀ i, ∃ k : Fin m, (k : ℕ) < n ∧ (strandPerm w).SameCycle (f i) k)
    (hK : ∀ i t, K i t = pushMap (puncture m n) 0 (C i t)) {S : StrandCode n w.length}
    (hS : IsWordCode w hn S) :
    ∃ (P : PlaneDiagram l) (x : Fin n → Fin l × ℝ) (pt : Fin w.length → Bool → Fin l × ℝ),
      P.IsProjectionOf K ∧ IsRayData P 0 x pt ∧ IsCode P x pt S := by
  obtain ⟨P, hP, hPK, hover⟩ := exists_projection hC hn hK
  obtain ⟨p, hp⟩ := exists_nodeParam (hn := hn) hC
  set x : Fin n → Fin l × ℝ := fun j => p (Sum.inl j)
  set pt : Fin w.length → Bool → Fin l × ℝ := fun c b => p (Sum.inr (c, b))
  have hpos : Seam.pos x pt = p := funext fun q => by rcases q with j | ⟨c, b⟩ <;> rfl
  set a := puncture m n with hadef
  have hpush : ∀ i t, P i t = pushPlane a (vertProj (C i t)) := fun i t => by
    rw [hPK, vertProj_image hK]
  have hshadow : ∀ i t i' t', P i t = P i' t' → vertProj (C i t) = vertProj (C i' t') :=
    fun i t i' t' h => pushPlane_injective (shadow_ne_puncture hC hn i t)
      (shadow_ne_puncture hC hn i' t') (by rw [← hpush, ← hpush, h])
  have hsame : ∀ i t i' t', vertProj (C i t) = vertProj (C i' t') → P i t = P i' t' :=
    fun i t i' t' h => by rw [hpush, hpush, h]
  have hmeetPt : ∀ j, vertProj (C (x j).1 (x j).2) = !₂[a + ((j : ℕ) + 1 / 2), 0] := by
    intro j
    rw [(hp (Sum.inl j)).shadow hC]
    simp only [nodeStrand, meetPosition, hadef, puncture]
    have e : ((n - 1 - (j : ℕ) : ℕ) : ℝ) = (n : ℝ) - 1 - (j : ℕ) := by
      have h : ((n - 1 - (j : ℕ)) + 1 + (j : ℕ) : ℕ) = n := by omega
      have h' := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast at h'
      linarith
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, e]
      ring
    · simp
  have hj0 : ∀ j : Fin n, (0 : ℝ) < (j : ℕ) + 1 / 2 := fun j => by positivity
  have hdist : ∀ j, lineDist a (vertProj (C (x j).1 (x j).2)) = (j : ℕ) + 1 / 2 := fun j => by
    rw [hmeetPt, lineDist]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_sub_cancel_left, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (hj0 j).le]
  have hray : ∀ j, P (x j).1 (x j).2 = AnnularPD.rayPoint 0 (pushRadius ((j : ℕ) + 1 / 2)) := by
    intro j
    rw [hpush, pushPlane, pushFactor, hdist, hmeetPt]
    ext i
    fin_cases i
    · simp only [AnnularPD.rayPoint, Fin.zero_eta, Matrix.cons_val_zero, Real.cos_zero, mul_one,
        add_sub_cancel_left, mul_div_cancel₀ _ (hj0 j).ne']
    · simp [AnnularPD.rayPoint]
  have hdepth : ∀ i t, P i t ∈ P.crossings → ∃ c : Fin w.length,
      lapDepth w (speed w f i * t) = c + 1 / 2 := by
    rintro i t ⟨i₁, i₂, s₁, s₂, h1, h2, hne⟩
    obtain ⟨ha, c, hc, -⟩ := (hC.vertProj_eq_and_not_sameParam_iff i₁ i₂ s₁ s₂).1
      ⟨hshadow _ _ _ _ (h1.trans h2.symm), hne⟩
    obtain ⟨hang, -⟩ := (hC.vertProj_eq_iff i₁ i s₁ t).1 (hshadow _ _ _ _ h1)
    exact ⟨c, (hC.lapDepth_eq_of_angle hang).trans hc⟩
  have hrd : IsRayData P 0 x pt := by
    refine ⟨fun i t => ?_, fun j j' h => ?_, fun j => ?_, fun i t hit => ?_, fun j => ?_,
      fun j hc => ?_, fun c => ?_, fun c => (passages_over hC hp c).2.1, fun c => ?_,
      ⟨fun c _ => ?_, fun c _ c' _ h => ?_, fun q hq => ?_⟩, fun i => ?_⟩
    · rw [hpush]
      exact pushPlane_ne_zero (shadow_ne_puncture hC hn i t)
    · simp only
      rw [hpush, hpush, norm_pushPlane (shadow_ne_puncture hC hn _ _),
        norm_pushPlane (shadow_ne_puncture hC hn _ _), hdist, hdist]
      exact pushRadius_strictMonoOn (mem_Ici.2 (hj0 j).le) (mem_Ici.2 (hj0 j').le)
        (by simpa using h)
    · exact ⟨_, pushRadius_pos (hj0 j).le, hray j⟩
    · -- a point of the ray is a meeting
      obtain ⟨r, hr, he⟩ := hit
      have hk := pushFactor_pos (shadow_ne_puncture hC hn i t)
      rw [hpush] at he
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) he
      simp only [pushPlane, AnnularPD.rayPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at e0 e1
      have h1 : vertProj (C i t) 1 = 0 := (mul_eq_zero.1 e1).resolve_right hk.ne'
      have h0 : a < vertProj (C i t) 0 := by
        by_contra hle
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 hle)) hk.le]
      obtain ⟨κ, hκ, hκ'⟩ := exists_lies_of_shadow hC h1 ((puncture_pos hn).trans h0)
      rw [hκ'] at h0
      simp only [hadef, puncture, Matrix.cons_val_zero] at h0
      have hκn : (κ : ℕ) < n := by
        have : ((κ : ℕ) : ℝ) < n := by linarith
        exact_mod_cast this
      obtain ⟨j, rfl⟩ := exists_meetPosition_eq (hn := hn) hκn
      exact ⟨j, hκ.sameParam hC (hp (Sum.inl j)) (by simp)⟩
    · -- the meetings are transversal
      have hd : deriv (P (x j).1) (x j).2 = vertProj (deriv (K (x j).1) (x j).2) := by
        rw [show P (x j).1 = fun s => vertProj (K (x j).1 s) from funext fun s => hPK _ s,
          deriv_vertProj_comp ((K.contDiff _).differentiable (by simp) _)]
      rw [hd, vertProj_deriv_image hC hn hK, hpush, planeDet_pushVelocity_pushPlane]
      refine mul_ne_zero (pow_ne_zero _ (pushFactor_pos (shadow_ne_puncture hC hn _ _)).ne') ?_
      have hv := IsClosedBraid.angular_velocity_pos ⟨f, hC⟩ (x j).1 (x j).2
      have hm' := hmeetPt j
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hm'
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hm'
      simp only [vertProj, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      simp only [vertProj, Matrix.cons_val_zero, Matrix.cons_val_one, e0, e1]
      rw [e1, e0] at hv
      intro h0
      have hpos : (0 : ℝ) < a + ((j : ℕ) + 1 / 2) := add_pos (puncture_pos hn) (hj0 j)
      have h1 : deriv (C (x j).1) (x j).2 1 = 0 := by
        have := hj0 j
        nlinarith [h0]
      rw [h1] at hv
      linarith
    · obtain ⟨c, hc⟩ := hdepth _ _ hc
      rw [((hp (Sum.inl j)).lap (nodeFraction_mem _)).2] at hc
      simp only [nodeFraction, mul_zero] at hc
      linarith [show (0 : ℝ) ≤ (c : ℕ) from Nat.cast_nonneg _]
    · exact hsame _ _ _ _ (passages_over hC hp c).1
    · obtain ⟨h1, h2, h3, -⟩ := passages_over hC hp c
      exact (hover _ _).2 ⟨_, _, (vertProj_image_eq_iff hC hn hK).2 h1, h2,
        (image_height_lt hK).2 h3⟩
    · obtain ⟨h1, h2, -⟩ := passages_over hC hp c
      exact ⟨_, _, _, _, rfl, (hsame _ _ _ _ h1).symm, h2⟩
    · -- the crossings of different letters are different
      obtain ⟨hd1, -⟩ := lap_passage hp c true
      obtain ⟨hd2, -⟩ := lap_passage hp c' true
      obtain ⟨hang, -⟩ := (hC.vertProj_eq_iff _ _ _ _).1 (hshadow _ _ _ _ h)
      have e := (hC.lapDepth_eq_of_angle hang).symm
      simp only [pt, speed] at hd1 hd2 e
      rw [hd1, hd2] at e
      exact Fin.ext (by exact_mod_cast add_right_cancel e)
    · -- every crossing is one of the letters
      obtain ⟨i₁, i₂, s₁, s₂, h1, h2, hne⟩ := hq
      obtain ⟨ha, c, hc, hsl⟩ := (hC.vertProj_eq_and_not_sameParam_iff i₁ i₂ s₁ s₂).1
        ⟨hshadow _ _ _ _ (h1.trans h2.symm), hne⟩
      have hside : strandPerm (w.take c) (lapStrand w (f i₁) (speed w f i₁ * s₁)) = lo w c ∨
          strandPerm (w.take c) (lapStrand w (f i₁) (speed w f i₁ * s₁)) = hi w c := by
        rcases hsl with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      obtain ⟨b, hb⟩ := exists_entry_eq hside
      have hlies : Lies w f i₁ s₁ (nodeFraction (Sum.inr (c, b) : Node n w.length))
          (nodeStrand w hn (Sum.inr (c, b))) := by
        refine ⟨⌊speed w f i₁ * s₁ / (2 * π)⌋, ?_, ?_⟩
        · have hL : (w.length : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt c.isLt))
          have hc' : (w.length : ℝ) * Int.fract (speed w f i₁ * s₁ / (2 * π)) = c + 1 / 2 := hc
          rw [nodeFraction, ← hc', mul_div_cancel_left₀ _ hL, Int.floor_add_fract]
          field_simp
        · rw [nodeStrand, hb, Equiv.symm_apply_apply]
          rfl
      have hsp := P.apply_eq_of_sameParam (samePoint_iff.1 (hp.samePoint hC hlies))
      refine ⟨c, mem_univ c, ?_⟩
      show P (pt c true).1 (pt c true).2 = q
      rw [← h1, hsp]
      cases b
      · exact hsame _ _ _ _ (passages_over hC hp c).1
      · rfl
    · obtain ⟨k, hk, hcyc⟩ := hmeet i
      obtain ⟨j, rfl⟩ := exists_meetPosition_eq (hn := hn) hk
      obtain ⟨z, -, hz⟩ := hp (Sum.inl j)
      exact ⟨j, (hC.1 (meetPosition hn j)).unique ⟨z, hz⟩ hcyc⟩
  refine ⟨P, x, pt, hP, hrd, fun q => ?_, fun c => ?_⟩
  · rw [hpos]
    exact isNextPassage_succ hC hp hS q
  · have hd : ∀ i t, deriv (P i) t = vertProj (deriv (K i) t) := fun i t => by
      rw [show P i = fun s => vertProj (K i s) from funext fun s => hPK i s,
        deriv_vertProj_comp ((K.contDiff i).differentiable (by simp) t)]
    obtain ⟨h1, -, -, hdet⟩ := passages_over hC hp c
    obtain ⟨J, hJ, hJdet⟩ := planeDet_image hC hn hK h1.symm
    rw [hS.oriented, hd, hd, hJdet, Bool.eq_iff_iff, decide_eq_true_iff, mul_pos_iff_of_pos_left hJ,
      hdet, Bool.not_eq_eq_eq_not, Bool.not_true]

/-- **A closed braid seen from the puncture has an annular code with the top degree of the code of
its word.** -/
theorem exists_presents_wordCode (hn : n ≤ m) (hC : IsClosedBraidFrom w f C)
    (hmeet : ∀ i, ∃ k : Fin m, (k : ℕ) < n ∧ (strandPerm w).SameCycle (f i) k)
    (hK : ∀ i t, K i t = pushMap ((m : ℝ) - n + 1 / 2) 0 (C i t)) :
    ∃ S : StrandCode n w.length, IsWordCode w hn S ∧ S.IsBounded ∧
      ∃ (A : AnnularPD) (o : A.toPD.Orientation),
        (∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l, L.AnnularIsotopic K →
          A.IsDiagramOf o L) ∧
        ∀ (R : Type) [Field R], Module.finrank R (skhWeightPiece R A n) = S.topDim R := by
  obtain ⟨S, hS⟩ := exists_isWordCode (hn := hn) (isTouched_of_components hC hmeet)
  obtain ⟨P, x, pt, hP, hrd, hcode⟩ := exists_rayData_isCode hC hmeet hK hS
  obtain ⟨hbd, A, o, hA, hdim⟩ := IsCode.exists_presents hrd hcode
  exact ⟨S, hS, hbd, A, o, fun L hL => ⟨K, P, hL, hP, hA⟩, hdim⟩

end FloerLinks.GrigsbyNi.Braided

/-
Closed polygons given by periodic sequences of vertices, and straight motions to smooth knots.
-/
import Canon.Lemmas.Knot.PolygonFamily

/-!
# Straight motions from polygons to smooth knots

A closed polygon is given by a periodic sequence of vertices.  Subdividing all its edges at their
midpoints keeps its path.  If the straight segment from the path of a polygon to a smooth
knot consists of injective loops, and near every parameter one direction serves both, then the
knot is in the class of the polygon.

## Main results

* `Knot.polygonRun_of_periodic`, `Knot.injOn_polygonPath_of_periodic`: periodic sequences.
* `Knot.polygonLoop_subdivide`: midpoints do not change the path.
* `Knot.exists_monoRate_polygonLoop_pair`: a direction along two successive edges.
* `Knot.nearIso_polygonLoop_of_segment`: a straight motion to a smooth knot keeps the class.
-/

open scoped Manifold ContDiff RealInnerProductSpace

open Set Diagram

namespace Knot


variable {m : ℕ}

/-- A periodic sequence only depends on the residue. -/
theorem periodic_apply_emod {α : Type*} {W : ℤ → α}
    (hW : Function.Periodic W ((m : ℤ) + 1)) (i : ℤ) : W (i % ((m : ℤ) + 1)) = W i := by
  rw [Int.emod_def, mul_comm]
  exact hW.sub_int_mul_eq _

/-- The next index of a closed polygon, as an integer. -/
theorem periodic_apply_add_one {α : Type*} {W : ℤ → α}
    (hW : Function.Periodic W ((m : ℤ) + 1)) (r : Fin (m + 1)) :
    W (((r + 1 : Fin (m + 1)) : ℕ) : ℤ) = W (((r : ℕ) : ℤ) + 1) := by
  have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 % (m + 1) := Fin.val_one' (m + 1)
  rw [Fin.val_add, h1, Nat.add_mod_mod]
  push_cast
  exact periodic_apply_emod hW _

/-- The path of a polygon given by a periodic sequence. -/
theorem polygonRun_of_periodic {W : ℤ → (EuclideanSpace ℝ (Fin 3))}
    (hW : Function.Periodic W ((m : ℤ) + 1)) (t : ℝ) :
    polygonRun (fun r : Fin (m + 1) => W ((r : ℕ) : ℤ)) t =
      AffineMap.lineMap (W ⌊t⌋) (W (⌊t⌋ + 1)) (Int.fract t) := by
  rw [polygonRun_eq]
  simp only [periodic_apply_add_one hW, polygonEdgeAt_coe, periodic_apply_emod hW]
  congr 1
  rw [← periodic_apply_emod hW (⌊t⌋ % ((m : ℤ) + 1) + 1), Int.emod_add_emod,
    periodic_apply_emod hW]

/-- On one edge the path of a polygon given by a periodic sequence is affine, both ends
included. -/
theorem polygonRun_of_periodic_of_mem {W : ℤ → (EuclideanSpace ℝ (Fin 3))}
    (hW : Function.Periodic W ((m : ℤ) + 1))
    (i : ℤ) {t : ℝ} (ht : t ∈ Icc (i : ℝ) (i + 1)) :
    polygonRun (fun r : Fin (m + 1) => W ((r : ℕ) : ℤ)) t =
      AffineMap.lineMap (W i) (W (i + 1)) (t - i) := by
  obtain ⟨h0, h1⟩ := ht
  rcases h1.lt_or_eq with h1 | rfl
  · have : ⌊t⌋ = i := Int.floor_eq_iff.2 ⟨h0, h1⟩
    rw [polygonRun_of_periodic hW, this, Int.fract, this]
  · have : ⌊(i : ℝ) + 1⌋ = i + 1 := by rw [Int.floor_add_one, Int.floor_intCast]
    rw [polygonRun_of_periodic hW, this, Int.fract, this]
    simp [AffineMap.lineMap_apply_module]

/-- A polygon given by a periodic sequence is simple once different edges, taken in one period,
do not meet. -/
theorem injOn_polygonPath_of_periodic {W : ℤ → (EuclideanSpace ℝ (Fin 3))}
    (hW : Function.Periodic W ((m : ℤ) + 1))
    (h : ∀ i j : ℤ, 0 ≤ i → i ≤ (m : ℤ) → 0 ≤ j → j ≤ (m : ℤ) → ∀ s ∈ Ico (0 : ℝ) 1,
      ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap (W i) (W (i + 1)) s =
        AffineMap.lineMap (W j) (W (j + 1)) t → i = j ∧ s = t) :
    InjOn (polygonPath fun r : Fin (m + 1) => W ((r : ℕ) : ℤ)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨r, s⟩ ⟨-, hs⟩ ⟨r', t⟩ ⟨-, ht⟩ e
  simp only [polygonPath, periodic_apply_add_one hW] at e
  obtain ⟨hr, rfl⟩ := h _ _ (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
    s hs t ht e
  exact Prod.ext (Fin.ext (by exact_mod_cast hr)) rfl

/-- **Midpoints do not change the path** of a closed polygon. -/
theorem polygonLoop_subdivide {m' : ℕ} (hm : m' + 1 = 2 * (m + 1))
    {W W' : ℤ → (EuclideanSpace ℝ (Fin 3))}
    (hW : Function.Periodic W ((m : ℤ) + 1)) (hW' : Function.Periodic W' ((m' : ℤ) + 1))
    (he : ∀ r, W' (2 * r) = W r)
    (ho : ∀ r, W' (2 * r + 1) = (1 / 2 : ℝ) • (W r + W (r + 1))) :
    polygonLoop (fun r : Fin (m' + 1) => W' ((r : ℕ) : ℤ)) =
      polygonLoop fun r : Fin (m + 1) => W ((r : ℕ) : ℤ) := by
  funext θ
  have hm' : (m' : ℝ) + 1 = 2 * ((m : ℝ) + 1) := by exact_mod_cast hm
  set t := θ * ((m : ℝ) + 1) / (2 * Real.pi) with ht
  have e : θ * ((m' : ℝ) + 1) / (2 * Real.pi) = 2 * t := by rw [ht, hm']; ring
  unfold polygonLoop
  rw [e, polygonRun_of_periodic hW', polygonRun_of_periodic hW]
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  have hfl := Int.floor_add_fract t
  simp only [AffineMap.lineMap_apply_module]
  rcases lt_or_ge (Int.fract t) (1 / 2) with hc | hc
  · have hf : ⌊2 * t⌋ = 2 * ⌊t⌋ := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hr : Int.fract (2 * t) = 2 * Int.fract t := by
      simp only [Int.fract, hf]
      push_cast
      ring
    rw [hf, hr, he, ho]
    module
  · have hf : ⌊2 * t⌋ = 2 * ⌊t⌋ + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hr : Int.fract (2 * t) = 2 * Int.fract t - 1 := by
      simp only [Int.fract, hf]
      push_cast
      ring
    rw [hf, hr, ho, show 2 * ⌊t⌋ + 1 + 1 = 2 * (⌊t⌋ + 1) by ring, he]
    module

/-- A direction along two successive edges is a direction of the path. -/
theorem exists_monoRate_polygonLoop_pair {W : ℤ → (EuclideanSpace ℝ (Fin 3))}
    (hW : Function.Periodic W ((m : ℤ) + 1)) (j : ℤ) {w : EuclideanSpace ℝ (Fin 3)}
    (h₁ : 0 < ⟪W (j + 1) - W j, w⟫) (h₂ : 0 < ⟪W (j + 2) - W (j + 1), w⟫) :
    ∃ μ > 0, MonoRate (polygonLoop fun r : Fin (m + 1) => W ((r : ℕ) : ℤ)) w μ
      (polygonAngle m j) (polygonAngle m (j + 2)) := by
  set v := fun r : Fin (m + 1) => W ((r : ℕ) : ℤ) with hv
  set c := ((m : ℝ) + 1) / (2 * Real.pi) with hc
  have hc0 : 0 < c := div_pos (by positivity) Real.two_pi_pos
  set μ := min ⟪W (j + 1) - W j, w⟫ ⟪W (j + 2) - W (j + 1), w⟫ with hμ
  refine ⟨μ * c, mul_pos (lt_min h₁ h₂) hc0, ?_⟩
  -- along one edge
  have edge : ∀ (i : ℤ) (x y : ℝ), (i : ℝ) ≤ x → x ≤ y → y ≤ i + 1 →
      μ ≤ ⟪W (i + 1) - W i, w⟫ → μ * (y - x) ≤ ⟪polygonRun v y - polygonRun v x, w⟫ := by
    intro i x y hx hxy hy hi
    rw [hv, polygonRun_of_periodic_of_mem hW i ⟨hx, hxy.trans hy⟩,
      polygonRun_of_periodic_of_mem hW i ⟨hx.trans hxy, hy⟩, AffineMap.lineMap_apply_module',
      AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub, ← sub_smul, sub_sub_sub_cancel_right,
      real_inner_smul_left, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (sub_nonneg.2 hxy)
  intro a b ha hab hb
  have hmono : ∀ {x y : ℝ}, polygonAngle m x ≤ polygonAngle m y ↔ x ≤ y :=
    (polygonAngle_strictMono m).le_iff_le
  set f := fun θ : ℝ => θ * ((m : ℝ) + 1) / (2 * Real.pi) with hf
  have hfa : polygonLoop v a = polygonRun v (f a) := rfl
  have hfb : polygonLoop v b = polygonRun v (f b) := rfl
  have e : ∀ θ, polygonAngle m (f θ) = θ := polygonAngle_mul_div m
  have ha' : (j : ℝ) ≤ f a := hmono.1 (by rw [e]; exact ha)
  have hb' : f b ≤ (j : ℝ) + 2 := hmono.1 (by rw [e]; exact hb)
  have hab' : f a ≤ f b := hmono.1 (by rw [e, e]; exact hab)
  rw [hfa, hfb]
  calc μ * c * (b - a) = μ * (f b - f a) := by rw [hf, hc]; ring
    _ ≤ _ := ?_
  rcases le_total (f b) ((j : ℝ) + 1) with h | h
  · exact edge j _ _ ha' hab' h (min_le_left _ _)
  have e2 : j + 2 = j + 1 + 1 := by ring
  have hμ₂ : μ ≤ ⟪W (j + 1 + 1) - W (j + 1), w⟫ := by
    rw [← e2]
    exact min_le_right _ _
  rcases le_total ((j : ℝ) + 1) (f a) with h' | h'
  · exact edge (j + 1) _ _ (by push_cast; exact h') hab' (by push_cast; linarith) hμ₂
  · have p₁ := edge j (f a) ((j : ℝ) + 1) ha' h' le_rfl (min_le_left _ _)
    have p₂ := edge (j + 1) ((j : ℝ) + 1) (f b) (by push_cast; linarith) h
      (by push_cast; linarith) hμ₂
    rw [inner_sub_left] at p₁ p₂ ⊢
    linarith

/-- **A straight motion to a smooth knot keeps the class.**  The segment from the path of a polygon
to a smooth knot consists of injective loops, and near every parameter one direction
serves both. -/
theorem nearIso_polygonLoop_of_segment {v : Fin (m + 1) → (EuclideanSpace ℝ (Fin 3))}
    {K : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1}
    (hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ s t,
      (1 - a) • polygonLoop v s + a • K 0 s = (1 - a) • polygonLoop v t + a • K 0 t →
        ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdir : ∀ x, ∃ w : EuclideanSpace ℝ (Fin 3), ∃ μ > 0, ∃ r > 0, MonoRate (polygonLoop v) w μ
        (x - r) (x + r) ∧
      0 < ⟪deriv (K 0) x, w⟫) :
    NearIso (fun _ : Fin 1 => polygonLoop v) K := by
  have hd : ∀ (M : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 1),
      Differentiable ℝ (M i) := fun M i =>
    (M.contDiff i).differentiable (by simp)
  have hcd : Continuous (deriv (K 0)) := (K.contDiff 0).continuous_deriv (by simp)
  have hpd : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun x => by
    rw [← deriv_comp_add_const (K 0) (2 * Real.pi) x]
    exact congrArg (deriv · x) (funext fun y => K.periodic 0 y)
  choose w μ hμ r hr hmono hK using hdir
  obtain ⟨δ', hδ', hleb⟩ := lebesgue_number_lemma_of_metric
    (s := Icc (0 : ℝ) (2 * Real.pi))
    (c := fun x => Metric.ball x (r x) ∩ {y | 0 < ⟪deriv (K 0) y, w x⟫}) isCompact_Icc
    (fun x => Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (hcd.inner continuous_const)))
    (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hr x), hK x⟩)
  set δ := δ' / 2 with hδdef
  have hδ : 0 < δ := half_pos hδ'
  have hwin : ∀ lo, ∃ w' : EuclideanSpace ℝ (Fin 3), ∃ μ' > 0, MonoRate (polygonLoop v) w' μ' lo
      (lo + δ) ∧
      ∀ τ ∈ Icc lo (lo + δ), 0 < ⟪deriv (K 0) τ, w'⟫ := by
    intro lo
    set z := toIcoDiv Real.two_pi_pos 0 lo with hz
    have hlo : lo - z * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 lo
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at this
      exact Ico_subset_Icc_self this
    obtain ⟨x, hx⟩ := hleb _ hlo
    have hsub : ∀ y ∈ Icc lo (lo + δ), |y - z * (2 * Real.pi) - x| < r x ∧
        0 < ⟪deriv (K 0) y, w x⟫ := by
      intro y hy
      have hb : y - z * (2 * Real.pi) ∈ Metric.ball (lo - z * (2 * Real.pi)) δ' := by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_sub_cancel_right, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      obtain ⟨h1, h2⟩ := hx hb
      rw [Metric.mem_ball, Real.dist_eq] at h1
      refine ⟨h1, ?_⟩
      rwa [mem_ofPred_eq, hpd.sub_int_mul_eq z] at h2
    refine ⟨w x, μ x, hμ x, fun a b ha hab hb => ?_, fun τ hτ => (hsub τ hτ).2⟩
    have ha' := abs_lt.1 (hsub a ⟨ha, hab.trans hb⟩).1
    have hb' := abs_lt.1 (hsub b ⟨ha.trans hab, hb⟩).1
    have h := hmono x (a - z * (2 * Real.pi)) (b - z * (2 * Real.pi))
      (by linarith) (by linarith) (by linarith)
    rw [(polygonLoop_periodic v).sub_int_mul_eq z, (polygonLoop_periodic v).sub_int_mul_eq z,
      sub_sub_sub_cancel_right] at h
    exact h
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Icc (0 : ℝ) 1)
    (fun a (_ : Fin 1) s => (1 - (a : ℝ)) • polygonLoop v s + (a : ℝ) • K 0 s)
    (fun _ => by
      have h1 := continuous_polygonLoop v
      have h2 := (K.contDiff 0).continuous
      fun_prop)
    (fun a _ s => by
      show (1 - (a : ℝ)) • polygonLoop v (s + 2 * Real.pi) + (a : ℝ) • K 0 (s + 2 * Real.pi) = _
      rw [polygonLoop_periodic v s, K.periodic 0 s])
    (fun a i j s t h => ⟨Subsingleton.elim i j, hinj a a.2 s t h⟩)
    (show (0 : ℝ) < δ / 4 by positivity)
  refine ⟨δ / 4, by positivity, c / 3, by positivity, fun M hM => ?_⟩
  have hdir' : ∀ s t, s ≤ t → t ≤ s + δ / 4 → ∃ w', ∀ τ ∈ Icc s t,
      0 < ⟪deriv (M 0) τ, w'⟫ ∧ 0 < ⟪deriv (K 0) τ, w'⟫ := by
    intro s t hst ht
    obtain ⟨w', μ', hμ', h1, h2⟩ := hwin (s - δ / 4)
    refine ⟨w', fun τ hτ => ⟨hM.2 0 τ w' μ' hμ' (h1.mono ?_ ?_), h2 τ ⟨?_, ?_⟩⟩⟩ <;>
      linarith [hτ.1, hτ.2]
  have hsum : ∀ a ∈ Icc (0 : ℝ) 1, ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < (1 - a) * x + a * y := by
    intro a ha x y hx hy
    nlinarith [mul_nonneg (sub_nonneg.2 ha.2) hx.le, mul_nonneg ha.1 hy.le, ha.1, ha.2]
  refine Link.isotopic_of_segment M K (fun a ha i t h0 => ?_) (fun a ha i j s t h => ?_)
  · obtain rfl := Subsingleton.elim i 0
    obtain ⟨w', hw⟩ := hdir' t t le_rfl (by linarith)
    obtain ⟨h1, h2⟩ := hw t ⟨le_rfl, le_rfl⟩
    have h3 := hsum a ha h1 h2
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, h0,
      inner_zero_left] at h3
    exact lt_irrefl _ h3
  · refine eq_of_farSep_of_close (hfar ⟨a, ha⟩)
      (g := fun i t => (1 - a) • M i t + a • K i t)
      (fun i t => ?_) (fun i t => ?_) (fun i s t hst ht => ?_) i j s t h
    · show (1 - a) • M i (t + 2 * Real.pi) + a • K i (t + 2 * Real.pi) = _
      rw [M.periodic i t, K.periodic i t]
    · obtain rfl := Subsingleton.elim i 0
      have e : (1 - a) • M 0 t + a • K 0 t - ((1 - a) • polygonLoop v t + a • K 0 t) =
          (1 - a) • (M 0 t - polygonLoop v t) := by module
      rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ha.2)]
      have := hM.1 0 t
      nlinarith [norm_nonneg (M 0 t - polygonLoop v t), ha.1, ha.2]
    · obtain rfl := Subsingleton.elim i 0
      obtain ⟨w', hw⟩ := hdir' s t hst.le ht
      refine ne_of_inner_deriv_pos (w := w') (g := fun t => (1 - a) • M 0 t + a • K 0 t)
        (((hd M 0).const_smul (1 - a)).add ((hd K 0).const_smul a)) hst
        (fun τ hτ => ?_)
      have hD : HasDerivAt (fun t => (1 - a) • M 0 t + a • K 0 t)
          ((1 - a) • deriv (M 0) τ + a • deriv (K 0) τ) τ :=
        ((hd M 0 τ).hasDerivAt.const_smul (1 - a)).add ((hd K 0 τ).hasDerivAt.const_smul a)
      rw [hD.deriv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact hsum a ha (hw τ hτ).1 (hw τ hτ).2

end Knot

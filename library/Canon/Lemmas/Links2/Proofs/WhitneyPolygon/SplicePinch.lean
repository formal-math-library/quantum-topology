/-
Every way to splice Whitney polygons along a pinched disk is the official one.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Pinch
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.DiskWedge
import Canon.Lemmas.Links2.WhitneyPolygon.Reparametrize
import Canon.Lemmas.Links2.WhitneyPolygon.SmallPolygons
import Canon.Published2.WhitneyPolygon.Splice

/-!
# Polygons spliced along a pinched disk

The proofs splice maps of the disk along pinches of many shapes (`FloerAnalysis.Pinch`), and the
official splice of Whitney polygons uses one of them. When a pinch makes polygons out of polygons,
both give the same classes. The reason is that there is a universal case, in which the two polygons
are the two disks of a wedge, and that there the polygons with given sides have only one class.

## Main definition

* `Published2.Links.PolygonSplice.SplicesPolygons`: the pinch makes polygons out of polygons.

## Main result

* `Published2.Links.PolygonSplice.mk_splice`: the class of a polygon that is spliced along such a
  pinch is the official splice, the vertices being moved.
-/

open Complex Metric Set Published2 Published2.WhitneyPolygon HeegaardFloer.ModelDisk

open scoped Real

noncomputable section

namespace Published2.Links.PolygonSplice

/-!
### Maps of the disk with given sides
-/

/-- Every angle of one turn is on one of the sides. -/
theorem exists_side {m : ℕ} (P : PolygonVertices m) {t : ℝ}
    (ht : t ∈ Icc (P.angle (Fin.last (m + 1))) (P.angle 0)) :
    ∃ j : Fin (m + 1), t ∈ Icc (P.angle j.succ) (P.angle j.castSucc) := by
  by_contra! h
  have (k : Fin (m + 2)) : t ≤ P.angle k := by
    induction k using Fin.induction with
    | zero => exact ht.2
    | succ j ih => exact le_of_not_ge fun h' => h j ⟨h', ih⟩
  exact h (Fin.last m) ⟨ht.1, this _⟩

/-- Let the map `o` of the disk be injective on every side of the polygon `S`, and let the map `w`
carry every vertex and every side of the polygon `R` into the image under `o` of that of `S` with
the same index. Then on the circle `w` is `o` after a continuous function `g` of the angles. -/
theorem exists_angles {Y : Type*} [TopologicalSpace Y] [T2Space Y] {m : ℕ}
    {R S : PolygonVertices m} {o w : C(closedBall (0 : ℂ) 1, Y)}
    (ho : ∀ j : Fin (m + 1),
      InjOn (fun t => o (circlePt t)) (Icc (S.angle j.succ) (S.angle j.castSucc)))
    (hv : ∀ k, w (circlePt (R.angle k)) = o (circlePt (S.angle k)))
    (hs : ∀ j : Fin (m + 1), ∀ t ∈ Icc (R.angle j.succ) (R.angle j.castSucc),
      ∃ s ∈ Icc (S.angle j.succ) (S.angle j.castSucc), o (circlePt s) = w (circlePt t)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ k, g (R.angle k) = S.angle k) ∧
      ∀ j : Fin (m + 1), ∀ t ∈ Icc (R.angle j.succ) (R.angle j.castSucc),
        g t ∈ Icc (S.angle j.succ) (S.angle j.castSucc) ∧ w (circlePt t) = o (circlePt (g t)) := by
  choose! r hr e using hs
  have hR (j : Fin (m + 1)) := angle_succ_lt R j
  have hS (j : Fin (m + 1)) := angle_succ_lt S j
  -- the values at the vertices
  have h1 (j : Fin (m + 1)) : r j (R.angle j.succ) = S.angle j.succ :=
    ho j (hr j _ ⟨le_rfl, (hR j).le⟩) ⟨le_rfl, (hS j).le⟩
      ((e j _ ⟨le_rfl, (hR j).le⟩).trans (hv _))
  have h2 (j : Fin (m + 1)) : r j (R.angle j.castSucc) = S.angle j.castSucc :=
    ho j (hr j _ ⟨(hR j).le, le_rfl⟩) ⟨(hS j).le, le_rfl⟩
      ((e j _ ⟨(hR j).le, le_rfl⟩).trans (hv _))
  -- continuity on each side
  have hc (j : Fin (m + 1)) : ContinuousOn (r j) (Icc (R.angle j.succ) (R.angle j.castSucc)) := by
    have hcont : Continuous fun t : Icc (S.angle j.succ) (S.angle j.castSucc) => o (circlePt t) :=
      o.continuous.comp (continuous_circlePt.comp continuous_subtype_val)
    have hemb := (hcont.isClosedEmbedding (ho j).injective).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun t : Icc (R.angle j.succ) (R.angle j.castSucc) =>
        (⟨r j t, hr j t t.2⟩ : Icc (S.angle j.succ) (S.angle j.castSucc)) := by
      rw [hemb.continuous_iff]
      refine (w.continuous.comp (continuous_circlePt.comp continuous_subtype_val)).congr fun t => ?_
      exact (e j t t.2).symm
    exact continuous_subtype_val.comp this
  -- one function for all sides
  choose! J hJ using fun t ht => exists_side R (t := t) ht
  have hle (k : Fin (m + 2)) : R.angle (Fin.last _) ≤ R.angle k :=
    R.strictAnti_angle.antitone (Fin.le_last k)
  have hge (k : Fin (m + 2)) : R.angle k ≤ R.angle 0 := R.strictAnti_angle.antitone (Fin.zero_le k)
  have hg (j : Fin (m + 1)) (t : ℝ) (ht : t ∈ Icc (R.angle j.succ) (R.angle j.castSucc)) :
      r (J t) t = r j t := by
    have key (a b : Fin (m + 1)) (hab : a < b) (ha : t ∈ Icc (R.angle a.succ) (R.angle a.castSucc))
        (hb : t ∈ Icc (R.angle b.succ) (R.angle b.castSucc)) : r a t = r b t := by
      have e1 : R.angle b.castSucc ≤ R.angle a.succ :=
        R.strictAnti_angle.antitone (Fin.succ_le_castSucc_iff.2 hab)
      have e2 : a.succ = b.castSucc := R.strictAnti_angle.injective
        (le_antisymm (ha.1.trans hb.2) e1)
      have e3 : t = R.angle a.succ := le_antisymm (hb.2.trans e1) ha.1
      rw [e3, h1, e2, h2]
    have hJt := hJ t ⟨(hle _).trans ht.1, ht.2.trans (hge _)⟩
    rcases lt_trichotomy (J t) j with h | h | h
    · exact key _ _ h hJt ht
    · rw [h]
    · exact (key _ _ h ht hJt).symm
  have hc' := (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc)
    fun j => (hc j).congr (hg j)
  have hp (j : Fin (m + 1)) {t : ℝ} (ht : t ∈ Icc (R.angle j.succ) (R.angle j.castSucc)) :
      r (J (projIcc _ _ (hle 0) t)) (projIcc _ _ (hle 0) t) = r j t := by
    rw [projIcc_of_mem (hle 0) ⟨(hle _).trans ht.1, ht.2.trans (hge _)⟩]
    exact hg j t ht
  refine ⟨fun t => r (J (projIcc _ _ (hle 0) t)) (projIcc _ _ (hle 0) t),
    hc'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => mem_iUnion.2 (exists_side R (projIcc _ _ (hle 0) t).2),
    fun k => ?_, fun j t ht => ?_⟩
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · exact (hp j ⟨(hR j).le, le_rfl⟩).trans (h2 j)
    · exact (hp (Fin.last m) ⟨le_rfl, (hR _).le⟩).trans (h1 _)
  · simp only [hp j ht]
    exact ⟨hr j t ht, (e j t ht).symm⟩

/-!
### The universal spliced polygon
-/

variable {m n : ℕ} (P : PolygonVertices m) (i : Fin m) (Q : PolygonVertices (n + 1))

/-- The disks of the two polygons that are spliced, glued at their common vertex: that of index `0`
of `Q` and that of index `i + 1` of `P`. -/
abbrev PolygonWedge : Type := Wedge (circlePt (Q.angle 0)) (circlePt (P.angle i.succ.castSucc))

/-- The universal spliced polygon: the lower half of the disk covers the disk of `Q`, the upper half
that of `P`, and the real diameter goes to the common vertex. -/
def wedgeMap : C(closedBall (0 : ℂ) 1, PolygonWedge P i Q) where
  toFun p := ⟨(if (p : ℂ).im ≤ 0 then pinch (Q.angle 0) p else circlePt (Q.angle 0),
    if (p : ℂ).im ≤ 0 then circlePt (P.angle i.succ.castSucc)
    else pinch (P.angle i.succ.castSucc) p), by
      split_ifs
      exacts [Or.inr rfl, Or.inl rfl]⟩
  continuous_toFun := by
    have h (a : ℝ) (p : closedBall (0 : ℂ) 1) (hp : (p : ℂ).im = 0) : pinch a p = circlePt a :=
      Subtype.ext (coe_pinch_of_im_eq_zero a hp)
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Continuous.if_le (pinch _).continuous continuous_const (by fun_prop) continuous_const
        (h _)
    · exact Continuous.if_le continuous_const (pinch _).continuous (by fun_prop) continuous_const
        fun p hp => (h _ p hp).symm

/-- On the circle the map `pinch a` is the square, turned by `a`. -/
theorem coe_pinch_of_norm_eq_one (a : ℝ) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    (pinch a z : ℂ) = circlePt a * (z : ℂ) ^ 2 := by
  change exp (a * I) * (1 + 2 * I * (z : ℂ).im * z) = exp (a * I) * (z : ℂ) ^ 2
  have h1 : (z : ℂ) * (starRingEnd ℂ) z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; simp
  have h2 : (z : ℂ) - (starRingEnd ℂ) z = 2 * (z : ℂ).im * I := by rw [sub_conj]; push_cast; ring
  linear_combination exp (a * I) * (-h1 - z * h2)

variable {P i Q}

/-- The universal spliced polygon identifies only the points `1` and `-1` of the circle. -/
theorem eq_or_of_wedgeMap_eq {p q : closedBall (0 : ℂ) 1} (hp : ‖(p : ℂ)‖ = 1) (hq : ‖(q : ℂ)‖ = 1)
    (h : wedgeMap P i Q p = wedgeMap P i Q q) : p = q ∨ (p : ℂ).im = 0 ∧ (q : ℂ).im = 0 := by
  have h0 (a : ℝ) : (circlePt a : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have h1 {a : ℝ} {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) (e : pinch a z = circlePt a) :
      (z : ℂ).im = 0 := by
    have e := congrArg Subtype.val e
    rw [coe_pinch_of_norm_eq_one a hz, mul_eq_left₀ (h0 a), sq_eq_one_iff] at e
    rcases e with e | e <;> simp [e]
  have h2 {a : ℝ} (e : pinch a p = pinch a q) : p = q ∨ (p : ℂ) = -q := by
    have e := congrArg Subtype.val e
    rw [coe_pinch_of_norm_eq_one a hp, coe_pinch_of_norm_eq_one a hq] at e
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ (h0 a) e)).imp_left Subtype.ext
  have h3 : (p : ℂ) = -q → (p : ℂ).im = -(q : ℂ).im := fun e => by rw [e, neg_im]
  have e1 := congrArg (fun x => x.1.1) h
  have e2 := congrArg (fun x => x.1.2) h
  simp only [wedgeMap, ContinuousMap.coe_mk] at e1 e2
  split_ifs at e1 e2 with hp' hq' hq'
  · exact (h2 e1).imp_right fun e => by constructor <;> linarith [h3 e]
  · exact absurd (h1 hq e2.symm).le hq'
  · exact absurd (h1 hp e2).le hp'
  · exact (h2 e2).imp_right fun e => by constructor <;> linarith [h3 e]

/-- The universal spliced polygon is injective on every side. -/
theorem injOn_wedgeMap (j : Fin (m + n + 1)) :
    InjOn (fun t => wedgeMap P i Q (circlePt t)) (Icc ((spliceVertices P i Q).angle j.succ)
      ((spliceVertices P i Q).angle j.castSucc)) := by
  -- on every open interval of one turn around a multiple of `π` it is injective
  have key {a s t : ℝ} (ha : Real.sin a = 0) (hs : s ∈ Ioo (a - π) (a + π))
      (ht : t ∈ Ioo (a - π) (a + π))
      (h : wedgeMap P i Q (circlePt s) = wedgeMap P i Q (circlePt t)) : s = t := by
    have h0 {r : ℝ} (hr : r ∈ Ioo (a - π) (a + π)) (e : (circlePt r : ℂ).im = 0) : r = a := by
      rw [im_circlePt] at e
      refine sub_eq_zero.1 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hr.1])
        (by linarith [hr.2])).1 ?_)
      rw [Real.sin_sub, e, ha, zero_mul, mul_zero, sub_zero]
    rcases eq_or_of_wedgeMap_eq (norm_circlePt s) (norm_circlePt t) h with h | ⟨h, h'⟩
    · have e1 := re_circlePt s
      have e2 := im_circlePt s
      rw [h, re_circlePt] at e1
      rw [h, im_circlePt] at e2
      refine sub_eq_zero.1 ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hs.1, ht.2])
        (by linarith [hs.2, ht.1])).1 ?_)
      rw [Real.cos_sub, ← e1, ← e2, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    · rw [h0 hs h, h0 ht h']
  -- the first vertex of the second polygon lies on the lower half of the circle
  have hP (a b : Fin (m + 2)) (h : (a : ℕ) < b) := P.strictAnti_angle (Fin.lt_def.2 h)
  have hQ (a b : Fin (n + 1 + 2)) (h : (a : ℕ) < b) := Q.strictAnti_angle (Fin.lt_def.2 h)
  have hS (a b : Fin (m + n + 2)) (h : (a : ℕ) ≤ b) :=
    (spliceVertices P i Q).strictAnti_angle.antitone (Fin.le_def.2 h)
  have h1 := angle_middle (P := P) (i := i) (Q := Q) ⟨i + 1, by omega⟩ (Nat.lt_succ_self _)
    (by simp)
  have h2 : (spliceVertices P i Q).angle 0 = (P.angle 0 - P.angle i.succ.castSucc) / 2 :=
    angle_first 0 (Nat.zero_le _)
  have h3 := (spliceVertices P i Q).angle_last
  have h4 := P.angle_last
  have h5 := Q.angle_last
  have h0 := hP 0 i.succ.castSucc (by simp)
  have h6 := hP i.succ.castSucc (Fin.last _) (by simp)
  have h7 := hQ ⟨i + 1 - i, by omega⟩ (Fin.last _) (by simp)
  have h8 := hQ 0 ⟨i + 1 - i, by omega⟩ (by simp)
  intro s hs t ht h
  rcases le_or_gt (j : ℕ) i with hj | hj
  · have h9 := hS j.succ ⟨i + 1, by omega⟩ (by simpa using hj)
    have h10 := hS 0 j.castSucc (Nat.zero_le _)
    exact key (a := 0) Real.sin_zero ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ h
  · have h9 := hS ⟨i + 1, by omega⟩ j.castSucc (by simpa using hj)
    have h10 := hS j.succ (Fin.last _) (Fin.le_last _)
    exact key (a := -π) (by simp) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ h

/-- On the lower half of the circle the universal spliced polygon is the first disk. -/
theorem wedgeMap_lower {r t : ℝ} (hr : r ∈ Icc (-π) 0) (e : 2 * r + Q.angle 0 = t) :
    wedgeMap P i Q (circlePt r) = inl _ _ (circlePt t) := by
  have h : (circlePt r : ℂ).im ≤ 0 := by
    rw [im_circlePt]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hr.2 hr.1
  exact Subtype.ext (Prod.ext ((if_pos h).trans (Subtype.ext (e ▸ coe_pinch_of_eq_exp _ rfl)))
    (if_pos h))

/-- On the upper half of the circle the universal spliced polygon is the second disk. -/
theorem wedgeMap_upper {r t : ℝ} (hr : 0 ≤ Real.sin r) (e : 2 * r + P.angle i.succ.castSucc = t) :
    wedgeMap P i Q (circlePt r) = inr _ _ (circlePt t) := by
  have h1 := (coe_pinch_of_eq_exp (P.angle i.succ.castSucc) (z := circlePt r) rfl)
  rw [e] at h1
  rcases hr.eq_or_lt with h | h
  · have h2 := coe_pinch_of_im_eq_zero (P.angle i.succ.castSucc) (z := circlePt r)
      ((im_circlePt r).trans h.symm)
    have h3 := coe_pinch_of_im_eq_zero (Q.angle 0) (z := circlePt r) ((im_circlePt r).trans h.symm)
    have h : (circlePt r : ℂ).im ≤ 0 := by rw [im_circlePt, ← h]
    exact Subtype.ext (Prod.ext ((if_pos h).trans (Subtype.ext h3))
      ((if_pos h).trans (Subtype.ext (h2.symm.trans h1))))
  · have h : ¬ (circlePt r : ℂ).im ≤ 0 := by rwa [im_circlePt, not_le]
    exact Subtype.ext (Prod.ext (if_neg h) ((if_neg h).trans (Subtype.ext h1)))

/-- The vertices of the spliced polygon that come from the second polygon are on the lower half of
the circle, the others on the upper half. -/
theorem angle_bounds (k : Fin (m + n + 2)) :
    ((k : ℕ) ≤ i → 0 ≤ (spliceVertices P i Q).angle k) ∧
      (i < (k : ℕ) → (spliceVertices P i Q).angle k ≤ 0) ∧
      ((k : ℕ) ≤ i + n + 1 → -π ≤ (spliceVertices P i Q).angle k) ∧
      (i + n + 1 < (k : ℕ) → (spliceVertices P i Q).angle k ≤ -π) := by
  have hP (a b : Fin (m + 2)) (h : (a : ℕ) ≤ b) := P.strictAnti_angle.antitone (Fin.le_def.2 h)
  have hQ (a : Fin (n + 1 + 2)) := Q.strictAnti_angle.antitone (Fin.zero_le a)
  have hQ' (a : Fin (n + 1 + 2)) := Q.strictAnti_angle.antitone (Fin.le_last a)
  have hπ := Real.pi_pos
  have hQl := Q.angle_last
  rcases le_or_gt (k : ℕ) i with h | h
  · have h1 := hP ⟨k, by omega⟩ i.succ.castSucc (by simp; omega)
    rw [angle_first k h]
    exact ⟨fun _ => by linarith, fun _ => by omega, fun _ => by linarith, fun _ => by omega⟩
  rcases le_or_gt (k : ℕ) (i + n + 1) with h' | h'
  · rw [angle_middle k h h']
    exact ⟨fun _ => by omega, fun _ => by linarith [hQ ⟨k - i, by omega⟩],
      fun _ => by linarith [hQ' ⟨k - i, by omega⟩], fun _ => by omega⟩
  · have h1 := hP i.succ.castSucc ⟨k - n, by omega⟩ (by simp; omega)
    rw [angle_end k h']
    exact ⟨fun _ => by omega, fun _ => by linarith, fun _ => by omega, fun _ => by linarith⟩

variable {T : Fin (m + 1) → Set (PolygonWedge P i Q)} {x : Fin m → PolygonWedge P i Q}
  {y : PolygonWedge P i Q} {S : Fin (n + 2) → Set (PolygonWedge P i Q)}
  {w : Fin (n + 1) → PolygonWedge P i Q} {U : Fin (m + n + 1) → Set (PolygonWedge P i Q)}
  {z : Fin (m + n) → PolygonWedge P i Q}

/-- When the universal spliced polygon is a Whitney polygon, so is the second disk of the wedge. -/
theorem isWhitneyPolygon_inr (h : IsSplice i T x S w U z)
    (hW : IsWhitneyPolygon (spliceVertices P i Q) U z y (wedgeMap P i Q))
    (hx : x i = inr _ _ (circlePt (P.angle i.succ.castSucc))) :
    IsWhitneyPolygon P T x y (inr _ _) := by
  have hP (a b : Fin (m + 2)) (h : (a : ℕ) ≤ b) := P.strictAnti_angle.antitone (Fin.le_def.2 h)
  have hPl := P.angle_last
  -- the angles before and after the common point
  have up {t : ℝ} (h1 : P.angle i.succ.castSucc ≤ t) (h2 : t ≤ P.angle 0) :
      wedgeMap P i Q (circlePt ((t - P.angle i.succ.castSucc) / 2)) = inr _ _ (circlePt t) :=
    wedgeMap_upper (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [hP i.succ.castSucc (Fin.last _) (Fin.le_last _)])) (by ring)
  have up' {t : ℝ} (h1 : P.angle (Fin.last _) ≤ t) (h2 : t ≤ P.angle i.succ.castSucc) :
      wedgeMap P i Q (circlePt ((t - P.angle i.succ.castSucc) / 2 - π)) = inr _ _ (circlePt t) := by
    refine (wedgeMap_upper (t := t - 2 * π) ?_ (by ring)).trans
      (congrArg _ (circlePt_sub_two_pi t))
    rw [Real.sin_sub_pi, ← Real.sin_neg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [hP 0 i.succ.castSucc (Nat.zero_le _)])
  rw [isWhitneyPolygon_iff] at hW ⊢
  obtain ⟨hy, hz, hU⟩ := hW
  refine ⟨?_, fun j => ?_, fun j t ht => ?_⟩
  · rw [← up (hP _ _ (Nat.zero_le _)) le_rfl, ← hy, angle_first 0 (Nat.zero_le _)]
    rfl
  · rcases lt_trichotomy j i with hj | rfl | hj
    · rw [h.point_outer j hj.ne, ← hz, angle_first _ (by simp [hj.le]; exact hj),
        ← up (hP _ _ (by simpa using hj.le)) (hP _ _ (Nat.zero_le _))]
      congr 6
      exact Fin.ext (by simp [hj.le])
    · exact hx.symm
    · rw [h.point_outer j hj.ne', ← hz, angle_end _ (by simp [hj.not_ge]; exact hj),
        ← up' (hP _ _ (Fin.le_last _)) (hP _ _ (by simpa using hj.le))]
      congr 7
      exact Fin.ext (by simp [hj.not_ge]; omega)
  · rcases le_or_gt (j : ℕ) i with hj | hj
    · have h1 : P.angle i.succ.castSucc ≤ t := (hP _ _ (by simpa using hj)).trans ht.1
      rw [← up h1 (ht.2.trans (hP _ _ (Nat.zero_le _))),
        show T j = U ⟨j, by omega⟩ from (h.side_outer j).trans (congrArg U (Fin.ext (if_pos hj)))]
      refine hU _ _ ⟨?_, ?_⟩
      · rcases lt_or_ge (j : ℕ) i with h2 | h2
        · rw [angle_first _ (by simpa using h2)]
          exact div_le_div_of_nonneg_right (sub_le_sub_right ht.1 _) zero_le_two
        · exact ((angle_bounds _).2.1 (by simpa using h2)).trans (by linarith)
      · rw [angle_first _ (by simpa using hj)]
        exact div_le_div_of_nonneg_right (sub_le_sub_right ht.2 _) zero_le_two
    · have h1 : t ≤ P.angle i.succ.castSucc := ht.2.trans (hP _ _ (by simpa using hj))
      rw [← up' ((hP _ _ (Fin.le_last _)).trans ht.1) h1,
        show T j = U ⟨j + n, by omega⟩ from
          (h.side_outer j).trans (congrArg U (Fin.ext (if_neg hj.not_ge)))]
      refine hU _ _ ⟨?_, ?_⟩
      · rw [angle_end _ (by simp; omega),
          show (⟨_, _⟩ : Fin (m + 2)) = j.succ from Fin.ext (by simp; omega)]
        linarith [ht.1]
      · rcases lt_or_ge (i + 1 : ℕ) j with h2 | h2
        · rw [angle_end _ (by simp; omega),
            show (⟨_, _⟩ : Fin (m + 2)) = j.castSucc from Fin.ext (by simp)]
          linarith [ht.2]
        · exact le_trans (by linarith) ((angle_bounds _).2.2.1 (by simp; omega))

/-- When the universal spliced polygon is a Whitney polygon, so is the first disk of the wedge. -/
theorem isWhitneyPolygon_inl (h : IsSplice i T x S w U z)
    (hW : IsWhitneyPolygon (spliceVertices P i Q) U z y (wedgeMap P i Q))
    (hx : x i = inl _ _ (circlePt (Q.angle 0))) : IsWhitneyPolygon Q S w (x i) (inl _ _) := by
  have hQ (a b : Fin (n + 1 + 2)) (h : (a : ℕ) ≤ b) := Q.strictAnti_angle.antitone (Fin.le_def.2 h)
  have hQl := Q.angle_last
  have low {t : ℝ} (h1 : Q.angle (Fin.last _) ≤ t) (h2 : t ≤ Q.angle 0) :
      wedgeMap P i Q (circlePt ((t - Q.angle 0) / 2)) = inl _ _ (circlePt t) :=
    wedgeMap_lower ⟨by linarith, by linarith⟩ (by ring)
  rw [isWhitneyPolygon_iff] at hW ⊢
  obtain ⟨-, hz, hU⟩ := hW
  refine ⟨hx.symm, fun j => ?_, fun j t ht => ?_⟩
  · rw [h.point_inner j, ← hz, angle_middle _ (by simp) (by simp; omega),
      ← low (hQ _ _ (Fin.le_last _)) (hQ _ _ (Nat.zero_le _))]
    congr 6
    exact Fin.ext (by simp; omega)
  · rw [h.side_inner j, ← low ((hQ _ _ (Fin.le_last _)).trans ht.1)
      (ht.2.trans (hQ _ _ (Nat.zero_le _)))]
    refine hU _ _ ⟨?_, ?_⟩
    · rcases le_or_gt (j : ℕ) n with h2 | h2
      · rw [angle_middle _ (by simp) (by simp; omega),
          show (⟨_, _⟩ : Fin (n + 1 + 2)) = j.succ from Fin.ext (by simp; omega)]
        linarith [ht.1]
      · exact ((angle_bounds _).2.2.2 (by simp; omega)).trans
          (by linarith [hQ _ _ (Fin.le_last j.succ), ht.1])
    · rcases eq_or_ne j 0 with rfl | h2
      · exact le_trans (by linarith [hQ 0 (Fin.castSucc 0) le_rfl, ht.2])
          ((angle_bounds _).1 (by simp))
      · have h2 := Fin.pos_iff_ne_zero.2 h2
        rw [angle_middle _ (by simpa using h2) (by simp; omega),
          show (⟨_, _⟩ : Fin (n + 1 + 2)) = j.castSucc from Fin.ext (by simp)]
        linarith [ht.2]

/-!
### Pinches that splice polygons
-/

variable {X : Type*} [TopologicalSpace X]

/-- The pinch `N` *splices polygons*: when the first map is a Whitney polygon for the vertices `Q`
that ends in a vertex of the second one, which is a Whitney polygon for the vertices `P`, then the
spliced map is a Whitney polygon for the vertices `R`. -/
def SplicesPolygons (N : FloerAnalysis.Pinch) (P : PolygonVertices m) (i : Fin m)
    (Q : PolygonVertices (n + 1)) (R : PolygonVertices (m + n)) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (T : Fin (m + 1) → Set Y) (x : Fin m → Y) (y : Y)
    (S : Fin (n + 2) → Set Y) (w : Fin (n + 1) → Y) (U : Fin (m + n + 1) → Set Y)
    (z : Fin (m + n) → Y), IsSplice i T x S w U z → ∀ (u v : C(closedBall (0 : ℂ) 1, Y))
    (h : v N.node₁ = u N.node₂), IsWhitneyPolygon P T x y u → IsWhitneyPolygon Q S w (x i) v →
      IsWhitneyPolygon R U z y (N.splice v u h)

/-- In the universal case a spliced polygon is, on the circle, the official one after a map of the
disk that respects the sides. -/
theorem exists_respectsSides {N : FloerAnalysis.Pinch} {R : PolygonVertices (m + n)}
    (hN : SplicesPolygons N P i Q R)
    (hn : inl (circlePt (Q.angle 0)) (circlePt (P.angle i.succ.castSucc)) N.node₁ =
      inr _ _ N.node₂) :
    ∃ f g, RespectsSides R (spliceVertices P i Q) f g ∧
      ∀ p : closedBall (0 : ℂ) 1, ‖(p : ℂ)‖ = 1 →
        N.splice (inl _ _) (inr _ _) hn p = wedgeMap P i Q (f p) := by
  set V := spliceVertices P i Q
  set W := N.splice (inl (circlePt (Q.angle 0)) (circlePt (P.angle i.succ.castSucc))) (inr _ _) hn
  -- the sides and the points of the universal spliced polygon
  let U (j : Fin (m + n + 1)) : Set (PolygonWedge P i Q) :=
    (fun t => wedgeMap P i Q (circlePt t)) '' Icc (V.angle j.succ) (V.angle j.castSucc)
  let z (k : Fin (m + n)) : PolygonWedge P i Q :=
    wedgeMap P i Q (circlePt (V.angle k.succ.castSucc))
  let T (j : Fin (m + 1)) := U ⟨if j ≤ i.castSucc then j else j + n, by split_ifs <;> omega⟩
  let x (j : Fin m) : PolygonWedge P i Q :=
    if j = i then inr _ _ (circlePt (P.angle i.succ.castSucc))
    else z ⟨if j ≤ i then j else j + n, by split_ifs <;> omega⟩
  have h : IsSplice i T x (fun j => U ⟨i + j, by omega⟩) (fun j => z ⟨i + j, by omega⟩) U z :=
    ⟨fun _ => rfl, fun _ => rfl, fun j hj => if_neg hj, fun _ => rfl⟩
  have hx : x i = inr _ _ (circlePt (P.angle i.succ.castSucc)) := if_pos rfl
  have hV : IsWhitneyPolygon V U z (wedgeMap P i Q (circlePt (V.angle 0))) (wedgeMap P i Q) :=
    isWhitneyPolygon_iff.2 ⟨rfl, fun _ => rfl, fun j t ht => ⟨t, ht, rfl⟩⟩
  have hW := isWhitneyPolygon_iff.1 (hN _ _ _ _ _ _ _ _ h _ _ hn (isWhitneyPolygon_inr h hV hx)
    (isWhitneyPolygon_inl h hV hx))
  have hv (k : Fin (m + n + 2)) :
      W (circlePt (R.angle k)) = wedgeMap P i Q (circlePt (V.angle k)) := by
    rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · exact hW.1
      · exact hW.2.1 k
    · rw [R.angle_last, V.angle_last, circlePt_sub_two_pi, circlePt_sub_two_pi]
      exact hW.1
  obtain ⟨g, hg, hgv, hgs⟩ := exists_angles injOn_wedgeMap hv hW.2.2
  have e0 (K : PolygonVertices (m + n)) : K.angle (Fin.last _) + 2 * π = K.angle 0 := by
    rw [K.angle_last, sub_add_cancel]
  have hper : g (R.angle (Fin.last _) + 2 * π) = g (R.angle (Fin.last _)) + 2 * π := by
    rw [e0, hgv, hgv, e0]
  have hf : RespectsSides R V (diskMap g _ hg hper 1) g :=
    ⟨hg, fun t ht z hz => by rw [diskMap_exp hg hper 1 ht hz, one_mul, add_sub_cancel], hgv,
      fun j t ht => (hgs j t ht).1⟩
  refine ⟨_, g, hf, fun p hp => ?_⟩
  obtain ⟨t, ht, hpt⟩ := exists_eq_norm_mul_exp (R.angle (Fin.last _)) (p : ℂ)
  rw [hp, ofReal_one, one_mul] at hpt
  obtain ⟨j, hj⟩ := exists_side R (e0 R ▸ ht)
  rw [show p = circlePt t from Subtype.ext hpt]
  exact (hgs j t hj).2.trans (congrArg _ (Subtype.ext (hf.map_exp t ht _ rfl).symm))

/-- Whether a map of the disk is a Whitney polygon depends only on its values on the circle. -/
theorem isWhitneyPolygon_congr {k : ℕ} {K : PolygonVertices k} {U : Fin (k + 1) → Set X}
    {z : Fin k → X} {y : X} {u v : C(closedBall (0 : ℂ) 1, X)}
    (h : ∀ p : closedBall (0 : ℂ) 1, ‖(p : ℂ)‖ = 1 → u p = v p)
    (hu : IsWhitneyPolygon K U z y u) : IsWhitneyPolygon K U z y v := by
  rw [isWhitneyPolygon_iff] at hu ⊢
  simpa only [← h _ (norm_circlePt _)] using hu

/-- Let `N` be a pinch that splices polygons at the vertex of index `i + 1` of `P`. Then the class
of the map that is spliced along `N` out of two Whitney polygons is the official splice of their
classes, with the vertices moved to `R`. -/
theorem mk_splice {N : FloerAnalysis.Pinch} {R : PolygonVertices (m + n)}
    (hN : SplicesPolygons N P i Q R) (h₁ : N.node₁ = circlePt (Q.angle 0))
    (h₂ : N.node₂ = circlePt (P.angle i.succ.castSucc))
    {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X} {S : Fin (n + 2) → Set X}
    {w : Fin (n + 1) → X} {U : Fin (m + n + 1) → Set X} {z : Fin (m + n) → X}
    (h : IsSplice i T x S w U z)
    {u v : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyPolygon P T x y u)
    (hv : IsWhitneyPolygon Q S w (x i) v) (hn : v N.node₁ = u N.node₂)
    (hw : IsWhitneyPolygon R U z y (N.splice v u hn)) :
    (Quot.mk _ ⟨N.splice v u hn, hw⟩ : PolygonClass R U z y) =
      pull R (spliceVertices P i Q) U z y (splice h (Quot.mk _ ⟨u, hu⟩) (Quot.mk _ ⟨v, hv⟩)) := by
  have hn' : v (circlePt (Q.angle 0)) = u (circlePt (P.angle i.succ.castSucc)) := by
    rw [← h₁, ← h₂, hn]
  have hn₀ : inl (circlePt (Q.angle 0)) (circlePt (P.angle i.succ.castSucc)) N.node₁ =
      inr _ _ N.node₂ := by
    rw [h₁, h₂]
    rfl
  obtain ⟨f, g, hf, e⟩ := exists_respectsSides hN hn₀
  obtain ⟨H, hH⟩ := exists_homotopy (N.splice (inl _ _) (inr _ _) hn₀) ((wedgeMap P i Q).comp f)
  -- the wedge maps to the space
  have e1 (p) : glue v u hn' (N.splice (inl _ _) (inr _ _) hn₀ p) = N.splice v u hn p := by
    by_cases hp : p ∈ N.lower
    · rw [FloerAnalysis.Pinch.splice_of_mem_lower hp, FloerAnalysis.Pinch.splice_of_mem_lower hp,
        glue_inl]
    · have hp := N.mem_upper_of_notMem hp
      rw [FloerAnalysis.Pinch.splice_of_mem_upper hp, FloerAnalysis.Pinch.splice_of_mem_upper hp,
        glue_inr]
  have e2 (p) : glue v u hn' (wedgeMap P i Q p) = spliceMap ⟨u, hu⟩ ⟨v, hv⟩ p := by
    by_cases hp : (p : ℂ).im ≤ 0
    · rw [show wedgeMap P i Q p = inl _ _ (pinch _ p) from
        Subtype.ext (Prod.ext (if_pos hp) (if_pos hp)), glue_inl]
      exact (if_pos hp).symm
    · rw [show wedgeMap P i Q p = inr _ _ (pinch _ p) from
        Subtype.ext (Prod.ext (if_neg hp) (if_neg hp)), glue_inr]
      exact (if_neg hp).symm
  refine (Quot.sound ⟨{
    toFun := fun p => glue v u hn' (H p)
    continuous_toFun := (glue v u hn').continuous.comp H.continuous
    map_zero_left := fun p => (congrArg _ (H.apply_zero p)).trans (e1 p)
    map_one_left := fun p => (congrArg _ (H.apply_one p)).trans (e2 (f p))
    prop' := fun s => isWhitneyPolygon_congr (fun p hp => ?_) hw }⟩).trans
    (mk_comp_eq_pull hf (isWhitneyPolygon_spliceMap h ⟨u, hu⟩ ⟨v, hv⟩))
  exact (e1 p).symm.trans (congrArg _ (hH s p (e p hp)).symm)

end Published2.Links.PolygonSplice

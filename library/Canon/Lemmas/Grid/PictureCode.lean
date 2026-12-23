/-
The diagram code of the picture of a grid diagram of a knot.
-/
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.SlotMarking
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.RoundedPair
import Canon.Lemmas.Knot.CurveFamily

/-!
# The code of the picture of a grid diagram

The picture of a grid diagram of a knot, with rounded corners, is the regular projection of a
knot isotopic to the standard knot of the diagram.  Hence a code is a diagram of this knot as soon
as finite tables relate it to the crossings of the picture: the passages through the crossings,
listed along the knot, and the position of every dart in this list.

## Main definitions and results

* `Grid.Diagram.IsPictureCrossing`: two segments of the picture cross.
* `Grid.Diagram.IsPictureList`: a list of the passages through the crossings along the knot.
* `Grid.Diagram.IsPictureList.isDiagramOf`: a code fitting such a list is a diagram of the
  standard knot.
-/

open Real Set Grid.RoundStair

open scoped ContDiff Manifold Real

namespace Grid.Diagram

variable {n : ℕ} (G : Diagram n) (i : Fin n)

/-- The column reached after `q` steps from column `i`. -/
def colAt (q : ℕ) : Fin n := (G.next ^ q) i

/-- The vertical segment at the step `q` crosses the horizontal segment at the step `p`. -/
def IsPictureCrossing (q p : ℕ) : Prop :=
  (G.colAt i p < G.colAt i q ∧ G.colAt i q < G.colAt i (p + 1) ∨
    G.colAt i (p + 1) < G.colAt i q ∧ G.colAt i q < G.colAt i p) ∧
  (G.X (G.colAt i q) < G.O (G.colAt i p) ∧ G.O (G.colAt i p) < G.O (G.colAt i q) ∨
    G.O (G.colAt i q) < G.O (G.colAt i p) ∧ G.O (G.colAt i p) < G.X (G.colAt i q))

instance (q p : ℕ) : Decidable (G.IsPictureCrossing i q p) := by
  unfold IsPictureCrossing; infer_instance

/-- The number of the part of a passage: over a crossing (`true`) on a vertical segment, under it
on a horizontal one. -/
def passPart (e : Bool × Fin n × Fin n) : ℕ := cond e.1 (2 * e.2.1.val) (2 * e.2.2.val + 1)

/-- The step of the vertical segment at `q`. -/
def vStep (q : ℕ) : ℤ := (G.O (G.colAt i q)).val - (G.X (G.colAt i q)).val

/-- The step of the horizontal segment at `p`. -/
def hStep (p : ℕ) : ℤ := (G.colAt i (p + 1)).val - (G.colAt i p).val

/-- How far the passage `e'` is after `e`, when both are on one segment, in the direction of the
segment. -/
def passGap (e e' : Bool × Fin n × Fin n) : ℤ :=
  cond e.1 (G.vStep i e.2.1 * ((G.O (G.colAt i e'.2.2)).val - (G.O (G.colAt i e.2.2)).val))
    (G.hStep i e.2.2 * ((G.colAt i e'.2.1).val - (G.colAt i e.2.1).val))

/-- The passages through the crossings of the picture, listed along the knot from column `i`;
`partner` is the other passage through the same crossing. -/
structure IsPictureList {m : ℕ} (pass : Fin m → Bool × Fin n × Fin n)
    (partner : Fin m → Fin m) : Prop where
  isCrossing : ∀ k, G.IsPictureCrossing i (pass k).2.1 (pass k).2.2
  exists_pass : ∀ q p : Fin n, G.IsPictureCrossing i q p → ∀ v, ∃ k, pass k = (v, q, p)
  partner_partner : ∀ k, partner (partner k) = k
  pass_partner : ∀ k, pass (partner k) = (!(pass k).1, (pass k).2)
  ordered : ∀ k k', k < k' → passPart (pass k) < passPart (pass k') ∨
    passPart (pass k) = passPart (pass k') ∧ 0 < G.passGap i (pass k) (pass k')

/-- Whether the crossing of a passage is positive. -/
def passSign (e : Bool × Fin n × Fin n) : Bool := decide (G.vStep i e.2.1 * G.hStep i e.2.2 < 0)

/-- The first coordinates of the corners met from column `i`. -/
noncomputable def cornerX (q : ℤ) : ℝ := ((G.next ^ q) i : ℕ)

/-- The second coordinates of the corners met from column `i`. -/
noncomputable def cornerY (q : ℤ) : ℝ := (G.X ((G.next ^ q) i) : ℕ)

/-- The standard curve with corners rounded by `c`. -/
noncomputable def roundedCurve (c s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2 + stair (G.cornerX i) (shift c (s / (π / n))),
    1 / 2 + stair (G.cornerY i) (shift c (s / (π / n) + 1)),
    sin (π * (s / (π / n)))]

variable {G i}

theorem cornerX_natCast (q : ℕ) : G.cornerX i q = (G.colAt i q).val := by
  simp [cornerX, colAt]

theorem cornerX_natCast_add_one (q : ℕ) : G.cornerX i ((q : ℤ) + 1) = (G.colAt i (q + 1)).val := by
  rw [show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) by push_cast; rfl, cornerX_natCast]

theorem cornerY_natCast (q : ℕ) : G.cornerY i q = (G.X (G.colAt i q)).val := by
  simp [cornerY, colAt]

theorem cornerY_natCast_add_one (q : ℕ) :
    G.cornerY i ((q : ℤ) + 1) = (G.O (G.colAt i q)).val := by
  simp [cornerY, next_zpow_add_one, X_next, colAt]

theorem vStep_cast (q : ℕ) :
    ((G.vStep i q : ℤ) : ℝ) = G.cornerY i ((q : ℤ) + 1) - G.cornerY i q := by
  rw [cornerY_natCast_add_one, cornerY_natCast, vStep]
  push_cast
  rfl

theorem hStep_cast (p : ℕ) :
    ((G.hStep i p : ℤ) : ℝ) = G.cornerX i ((p : ℤ) + 1) - G.cornerX i p := by
  rw [cornerX_natCast_add_one, cornerX_natCast, hStep]
  push_cast
  rfl

theorem crosses_iff (q p : ℕ) :
    Crosses (G.cornerX i) (G.cornerY i) q p ↔ G.IsPictureCrossing i q p := by
  simp only [Crosses, Strictly, cornerX_natCast, cornerX_natCast_add_one, cornerY_natCast,
    cornerY_natCast_add_one, Nat.cast_lt, Fin.val_fin_lt, IsPictureCrossing]

variable (hper : Function.minimalPeriod G.next i = n)
include hper

theorem isCorners : IsCorners n n (G.cornerX i) (G.cornerY i) := by
  have hn : ∀ q : ℤ, (G.next ^ (q + n)) i = (G.next ^ q) i := fun q => by
    have h := zpow_add_minimalPeriod G i q
    rwa [hper] at h
  have hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ |((u.val : ℕ) : ℝ) - (v.val : ℕ)| ∧
      |((u.val : ℕ) : ℝ) - (v.val : ℕ)| ≤ n := by
    intro u v huv
    have hu : ((u.val : ℕ) : ℝ) < n := Nat.cast_lt.2 u.isLt
    have hv : ((v.val : ℕ) : ℝ) < n := Nat.cast_lt.2 v.isLt
    refine ⟨?_, abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) u.val],
      by linarith [Nat.cast_nonneg (α := ℝ) v.val]⟩⟩
    rcases lt_or_gt_of_ne huv with h | h
    · have h' : (u.val : ℝ) + 1 ≤ v.val := by exact_mod_cast h
      exact le_abs.2 (Or.inr (by linarith))
    · have h' : (v.val : ℝ) + 1 ≤ u.val := by exact_mod_cast h
      exact le_abs.2 (Or.inl (by linarith))
  have hsep : ∀ q q', ((G.next ^ q) i : Fin n) = (G.next ^ q') i → (n : ℤ) ∣ q - q' :=
    fun q q' h => by
      have := (zpow_apply_eq_iff G.next i q q').1 h
      rwa [hper] at this
  refine ⟨fun q => by simp [cornerX, hn], fun q => by simp [cornerY, hn],
    fun q => hdist _ _ (zpow_add_one_ne G q i),
    fun q => hdist _ _ (G.X.injective.ne (zpow_add_one_ne G q i)), fun q q' h => hsep q q' ?_,
    fun q q' h => hsep q q' (G.X.injective ?_)⟩
  · by_contra hne
    exact absurd h (not_lt.2 (hdist _ _ hne).1)
  · by_contra hne
    exact absurd h (not_lt.2 (hdist _ _ hne).1)

omit hper in
/-- The rounded curves form a smooth family, of period `2π`. -/
theorem contDiff_roundedCurve :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => G.roundedCurve i p.1 p.2 := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 / (π / n) := contDiff_snd.div_const _
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact contDiff_const.add ((contDiff_stair _).comp
      (contDiff_shift.comp (contDiff_fst.prodMk ht)))
  · exact contDiff_const.add ((contDiff_stair _).comp
      (contDiff_shift.comp (contDiff_fst.prodMk (ht.add contDiff_const))))
  · exact contDiff_sin.comp (contDiff_const.mul ht)

theorem periodic_roundedCurve (c : ℝ) :
    Function.Periodic (G.roundedCurve i c) (2 * π) := by
  intro s
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (hper ▸ minimalPeriod_pos G.next i)
  have h := (isCorners hper).stair_shift_eq c (s / (π / n)) 1
  have e : (s + 2 * π) / (π / n) = s / (π / n) + 2 * (((n : ℤ) * 1 : ℤ) : ℝ) := by
    push_cast
    field_simp
  simp only [roundedCurve]
  rw [e, h.1, h.2, mul_add π,
    show π * (2 * (((n : ℤ) * 1 : ℤ) : ℝ)) = (((n : ℤ) * 1 : ℤ) : ℝ) * (2 * π) by ring,
    sin_add_int_mul_two_pi]

/-- The planar velocity of a rounded curve vanishes nowhere. -/
theorem exists_planar_velocity {c : ℝ} (hc : IsSmall n c) (hc' : 0 < c) (s : ℝ) :
    deriv (fun t => G.roundedCurve i c t 0) s ≠ 0 ∨
      deriv (fun t => G.roundedCurve i c t 1) s ≠ 0 := by
  have h := isCorners hper
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (hper ▸ minimalPeriod_pos G.next i)
  have hsc : (π / n)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero pi_pos.ne' hn.ne')
  obtain ⟨q, hq | hq⟩ := RoundStair.exists_part (s / (π / n))
  · obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving (a := G.cornerY i) (q := q) hc hc'
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_snd q).1)))
      (τ := s / (π / n) + 1) ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have h1 : HasDerivAt (fun t => G.roundedCurve i c t 1) (D * (π / n)⁻¹) s := by
      have h2 := (hD.comp s (((hasDerivAt_id s).div_const (π / n)).add_const 1)).const_add (1 / 2)
      simpa [roundedCurve, Function.comp_def, div_eq_mul_inv] using h2
    refine Or.inr ?_
    rw [h1.deriv]
    exact mul_ne_zero (fun e => by simp [e] at hD') hsc
  · obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving (a := G.cornerX i) (q := q) hc hc'
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_fst q).1))) hq
    have h1 : HasDerivAt (fun t => G.roundedCurve i c t 0) (D * (π / n)⁻¹) s := by
      have h2 := (hD.comp s ((hasDerivAt_id s).div_const (π / n))).const_add (1 / 2)
      simpa [roundedCurve, Function.comp_def, div_eq_mul_inv] using h2
    refine Or.inl ?_
    rw [h1.deriv]
    exact mul_ne_zero (fun e => by simp [e] at hD') hsc

omit hper

theorem roundedCurve_apply_zero (c s : ℝ) :
    G.roundedCurve i c s 0 = 1 / 2 + stair (G.cornerX i) (shift c (s / (π / n))) := rfl

theorem roundedCurve_apply_one (c s : ℝ) :
    G.roundedCurve i c s 1 = 1 / 2 + stair (G.cornerY i) (shift c (s / (π / n) + 1)) := rfl

theorem roundedCurve_apply_two (c s : ℝ) :
    G.roundedCurve i c s 2 = sin (π * (s / (π / n))) := rfl

include hper

/-- Without rounding the curve is the standard one. -/
theorem roundedCurve_zero (s : ℝ) : G.roundedCurve i 0 s = G.gridCurve i s := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hper ▸ (minimalPeriod_pos G.next i).ne')
  simp only [roundedCurve, gridCurve, shift_zero, hper]
  rw [show π * (s / (π / n)) = n * s by field_simp]
  rfl

omit hper

/-- The height is positive on vertical parts and negative on horizontal ones. -/
theorem sin_pos_of_part {q p : ℤ} {τ σ : ℝ} (hτ : τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1))
    (hσ : σ ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2)) : sin (π * σ) < 0 ∧ 0 < sin (π * τ) := by
  constructor
  · rw [← sin_sub_int_mul_two_pi _ (p + 1)]
    apply sin_neg_of_neg_of_neg_pi_lt <;> push_cast <;> nlinarith [pi_pos, hσ.1, hσ.2]
  · rw [← sin_sub_int_mul_two_pi _ q]
    apply sin_pos_of_pos_of_lt_pi <;> nlinarith [pi_pos, hτ.1, hτ.2]

include hper

/-- For a small rounding the rounded curve is a knot isotopic to the standard one. -/
theorem exists_roundedLink (hstart : Function.Injective (G.comp ∘ ![i])) :
    ∃ (c : ℝ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      0 < c ∧ IsSmall n c ∧ (∀ t, L 0 t = G.roundedCurve i c t) ∧
      (G.gridLink ![i] hstart).IsotopicB L := by
  have hC := isCorners hper
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (hper ▸ minimalPeriod_pos G.next i)
  obtain ⟨c₀, hc₀, hsmall⟩ := exists_isSmall (n : ℝ)
  have hcd : ∀ c, ContDiff ℝ ∞ (G.roundedCurve i c) := fun c =>
    ContDiff.comp (g := fun p : ℝ × ℝ => G.roundedCurve i p.1 p.2) (f := fun t : ℝ => (c, t))
      contDiff_roundedCurve (contDiff_const.prodMk contDiff_id)
  have hne : ∀ c, 0 ≤ c → c ≤ c₀ → ∀ t, deriv (G.roundedCurve i c) t ≠ 0 := by
    intro c hc hc' t
    rcases hc.eq_or_lt with rfl | hpos
    · rw [show G.roundedCurve i 0 = G.gridCurve i from funext (roundedCurve_zero hper)]
      exact deriv_gridCurve_ne_zero G i t
    · intro h0
      have hd : DifferentiableAt ℝ (G.roundedCurve i c) t :=
        ((hcd c).differentiable (by simp)) t
      rcases exists_planar_velocity hper (hsmall c hc hc') hpos t with h1 | h1 <;>
      · apply h1
        rw [← deriv_euclidean_apply hd, h0]
        rfl
  have hinj : ∀ c, 0 ≤ c → c ≤ c₀ → ∀ s t, G.roundedCurve i c s = G.roundedCurve i c t →
      ∃ k : ℤ, s - t = k * (2 * π) := by
    intro c hc hc' s t hst
    have hx : G.roundedCurve i c s 0 = G.roundedCurve i c t 0 := by rw [hst]
    have hy : G.roundedCurve i c s 1 = G.roundedCurve i c t 1 := by rw [hst]
    have hz : G.roundedCurve i c s 2 = G.roundedCurve i c t 2 := by rw [hst]
    rw [roundedCurve_apply_zero, roundedCurve_apply_zero, add_right_inj] at hx
    rw [roundedCurve_apply_one, roundedCurve_apply_one, add_right_inj] at hy
    rw [roundedCurve_apply_two, roundedCurve_apply_two] at hz
    rcases same_or_crossing hC (hsmall c hc hc') (Or.inr hz) hx hy with
      ⟨j, hj⟩ | ⟨q, p, τ, σ, hcase, -, hτ, hσ, -, -⟩
    · refine ⟨j, ?_⟩
      push_cast at hj
      field_simp at hj
      nlinarith
    · obtain ⟨h1, h2⟩ := sin_pos_of_part hτ hσ
      rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hz <;> linarith
  obtain ⟨L, hL⟩ : ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ j t, L j t = G.roundedCurve i c₀ t :=
    ⟨Knot.Link.ofContDiff (fun _ => G.roundedCurve i c₀) (fun _ => hcd c₀)
      (fun _ => periodic_roundedCurve hper c₀) (fun _ => hne c₀ hc₀.le le_rfl)
      (fun j k s t h => ⟨Subsingleton.elim j k, hinj c₀ hc₀.le le_rfl s t h⟩),
      fun _ _ => Knot.Link.ofContDiff_apply ..⟩
  refine ⟨c₀, L, hc₀, hsmall c₀ hc₀.le le_rfl, hL 0, ?_⟩
  let Γ : ℝ → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun u _ => G.roundedCurve i (u * c₀)
  have hΓ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 j p.2 := fun _ =>
    ContDiff.comp (g := fun p : ℝ × ℝ => G.roundedCurve i p.1 p.2)
      (f := fun p : ℝ × ℝ => (p.1 * c₀, p.2))
      contDiff_roundedCurve ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
  refine Knot.Link.isotopic_of_curveFamily (G.gridLink ![i] hstart) L Γ hΓ
    (fun u _ _ => periodic_roundedCurve hper _)
    (fun u hu _ => hne _ (mul_nonneg hu.1 hc₀.le) (mul_le_of_le_one_left hc₀.le hu.2))
    (fun u hu j k s t h => ⟨Subsingleton.elim j k,
      hinj _ (mul_nonneg hu.1 hc₀.le) (mul_le_of_le_one_left hc₀.le hu.2) s t h⟩)
    (fun j t => ?_) (fun j t => ?_)
  · rw [gridLink_apply, Subsingleton.elim j 0]
    show G.roundedCurve i (0 * c₀) t = G.gridCurve i t
    rw [zero_mul, roundedCurve_zero hper]
  · rw [hL j t]
    show G.roundedCurve i (1 * c₀) t = _
    rw [one_mul]

/-- **The code of the picture.**  A code whose darts fit a list of the passages through the
crossings of the picture is a diagram of the standard knot of the grid diagram: the vertical
segment passes over, and every arc leads to the next passage. -/
theorem IsPictureList.isDiagramOf {m : ℕ} {pass : Fin m → Bool × Fin n × Fin n}
    {partner : Fin m → Fin m} (hl : G.IsPictureList i pass partner)
    (hstart : Function.Injective (G.comp ∘ ![i]))
    {P : _root_.Diagram.PD} {o : P.Orientation} {slot : P.Dart → Fin m}
    (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, slot (c, 1) = partner (slot (c, 0)))
    (hover : ∀ c, P.oddOver c = (pass (slot (c, 1))).1)
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) =
      ((pass (slot (c, 0))).1 == G.passSign i (pass (slot (c, 0)))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ k, ∃ c, slot (c, 0) = k ∨ slot (c, 1) = k)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = m ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    P.IsDiagramOf o (G.gridLink ![i] hstart) := by
  have hC := isCorners hper
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (hper ▸ minimalPeriod_pos G.next i)
  obtain ⟨c, L, hc0, hc, hL, hiso⟩ := exists_roundedLink hper hstart
  refine _root_.Diagram.PD.IsDiagramOf.of_isotopic ?_ hiso.symm
  have hex : ∀ q p : Fin n, ∃ τ σ : ℝ, G.IsPictureCrossing i q p →
      τ ∈ Ioo (2 * ((q.val : ℤ) : ℝ)) (2 * ((q.val : ℤ) : ℝ) + 1) ∧
      σ ∈ Ioo (2 * ((p.val : ℤ) : ℝ) + 1) (2 * ((p.val : ℤ) : ℝ) + 2) ∧
      stair (G.cornerX i) (shift c τ) = G.cornerX i q.val ∧
      stair (G.cornerX i) (shift c σ) = G.cornerX i q.val ∧
      stair (G.cornerY i) (shift c (τ + 1)) = G.cornerY i ((p.val : ℤ) + 1) ∧
      stair (G.cornerY i) (shift c (σ + 1)) = G.cornerY i ((p.val : ℤ) + 1) ∧
      HasDerivAt (fun t => stair (G.cornerX i) (shift c t)) 0 τ ∧
      HasDerivAt (fun t => stair (G.cornerY i) (shift c (t + 1))) 0 σ ∧
      (∃ D, HasDerivAt (fun t => stair (G.cornerY i) (shift c (t + 1))) D τ ∧
        0 < (G.vStep i q : ℝ) * D) ∧
      ∃ D, HasDerivAt (fun t => stair (G.cornerX i) (shift c t)) D σ ∧
        0 < (G.hStep i p : ℝ) * D := by
    intro q p
    by_cases hx : G.IsPictureCrossing i q p
    · obtain ⟨τ, σ, h⟩ := exists_double_point hC hc hc0 ((crosses_iff q.val p.val).2 hx)
      exact ⟨τ, σ, fun _ => by simpa only [vStep_cast, hStep_cast] using h⟩
    · exact ⟨0, 0, fun h => absurd h hx⟩
  choose tv th ht using hex
  obtain ⟨time, htime⟩ : ∃ time : Bool × Fin n × Fin n → ℝ,
      time = fun e => cond e.1 (tv e.2.1 e.2.2) (th e.2.1 e.2.2) := ⟨_, rfl⟩
  have hmem : ∀ e : Bool × Fin n × Fin n, G.IsPictureCrossing i e.2.1 e.2.2 →
      time e ∈ Ioo ((passPart e : ℕ) : ℝ) ((passPart e : ℕ) + 1) := by
    rintro ⟨v, q, p⟩ he
    obtain ⟨h1, h2, -⟩ := ht q p he
    push_cast at h1 h2
    cases v
    · simp only [htime, passPart, cond_false]
      push_cast
      exact ⟨h2.1, by linarith [h2.2]⟩
    · simp only [htime, passPart, cond_true]
      push_cast
      exact h1
  have hsmono : StrictMono fun k => time (pass k) * (π / n) := by
    intro k k' hk
    refine mul_lt_mul_of_pos_right ?_ (div_pos pi_pos hn)
    have m1 := hmem _ (hl.isCrossing k)
    have m2 := hmem _ (hl.isCrossing k')
    rcases hl.ordered k k' hk with hlt | ⟨heq, hgap⟩
    · have : ((passPart (pass k) : ℕ) : ℝ) + 1 ≤ passPart (pass k') := by exact_mod_cast hlt
      linarith [m1.2, m2.1]
    · have t1 := hl.isCrossing k
      have t2 := hl.isCrossing k'
      rcases hk1 : pass k with ⟨v, q, p⟩
      rcases hk2 : pass k' with ⟨v', q', p'⟩
      rw [hk1] at t1 hgap
      rw [hk2] at t2 hgap
      rw [hk1, hk2] at heq
      cases v <;> cases v' <;> simp only [passPart, cond_true, cond_false] at heq
      · obtain rfl : p = p' := Fin.ext (by omega)
        obtain ⟨-, a2, -, a4, -⟩ := ht q p t1
        obtain ⟨-, b2, -, b4, -⟩ := ht q' p t2
        simp only [htime, cond_false]
        refine lt_of_step (a := G.cornerX i) hc ⟨a2.1.le, a2.2.le⟩ ⟨b2.1.le, b2.2.le⟩ ?_
        rw [a4, b4, ← hStep_cast, cornerX_natCast, cornerX_natCast]
        simp only [passGap, cond_false] at hgap
        exact_mod_cast hgap
      · omega
      · omega
      · obtain rfl : q = q' := Fin.ext (by omega)
        obtain ⟨a1, -, -, -, a5, -⟩ := ht q p t1
        obtain ⟨b1, -, -, -, b5, -⟩ := ht q p' t2
        simp only [htime, cond_true]
        suffices tv q p + 1 < tv q p' + 1 by linarith
        refine lt_of_step (a := G.cornerY i) (q := (q.val : ℤ)) hc
          ⟨by linarith [a1.1], by linarith [a1.2]⟩ ⟨by linarith [b1.1], by linarith [b1.2]⟩ ?_
        rw [a5, b5, ← vStep_cast, cornerY_natCast_add_one, cornerY_natCast_add_one]
        simp only [passGap, cond_true] at hgap
        exact_mod_cast hgap
  have hbound : ∀ k, 0 < time (pass k) ∧ time (pass k) < 2 * n := by
    intro k
    have h := hmem _ (hl.isCrossing k)
    have hp : passPart (pass k) + 1 ≤ 2 * n := by
      obtain ⟨v, q, p⟩ := pass k
      have := q.isLt
      have := p.isLt
      cases v <;> simp only [passPart, cond_true, cond_false] <;> omega
    have hp' : ((passPart (pass k) : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hp
    exact ⟨(Nat.cast_nonneg _).trans_lt h.1, by linarith [h.2]⟩
  have hτσ : ∀ k, (pass k).1 = true → time (pass k) = tv (pass k).2.1 (pass k).2.2 ∧
      time (pass (partner k)) = th (pass k).2.1 (pass k).2.2 := by
    intro k hk
    simp [htime, hl.pass_partner, hk]
  have hdiff : ∀ j, Differentiable ℝ fun t => G.roundedCurve i c t j := fun j =>
    differentiable_euclidean.1
      ((ContDiff.comp (g := fun p : ℝ × ℝ => G.roundedCurve i p.1 p.2) (f := fun t : ℝ => (c, t))
        contDiff_roundedCurve (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) j
  have hdiv : ∀ u : ℝ, u * (π / n) / (π / n) = u := fun u => by field_simp
  refine _root_.Diagram.PD.isDiagramOf_of_slots L
    (x := fun t => G.roundedCurve i c t 0) (y := fun t => G.roundedCurve i c t 1)
    (z := fun t => G.roundedCurve i c t 2) (p := fun k => time (pass k) * (π / n))
    (τ := partner) (ov := fun k => (pass k).1) (sgn := fun k => G.passSign i (pass k))
    (fun t => ?_) (fun t => ((hdiff 0) t).hasDerivAt) (fun t => ((hdiff 1) t).hasDerivAt)
    (exists_planar_velocity hper hc hc0) hsmono (fun k k' => ?_) hl.partner_partner ?_
    (fun k => by simp [hl.pass_partner]) (fun k => by simp [hl.pass_partner, passSign])
    (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
    hopp hpartner hover hsign hinj hsurj hedge hloops hcr
  · rw [hL]
    ext j
    fin_cases j <;> rfl
  · obtain ⟨h1, -⟩ := hbound k'
    obtain ⟨-, h2⟩ := hbound k
    have hpn : 0 < π / n := div_pos pi_pos hn
    have : 2 * (n : ℝ) * (π / n) = 2 * π := by field_simp
    nlinarith
  · intro s t hx hy hst
    simp only [roundedCurve_apply_zero, roundedCurve_apply_one, add_right_inj] at hx hy
    rcases same_or_crossing hC hc (Or.inl hc0) hx hy with
      ⟨j, hj⟩ | ⟨q, p, τ, σ, hcase, hX, hτ, hσ, ex, ey⟩
    · refine absurd ?_ hst
      have e : s = t + (j : ℝ) * (2 * π) := by
        push_cast at hj
        field_simp at hj
        nlinarith
      exact ⟨by rw [e, sin_add_int_mul_two_pi], by rw [e, cos_add_int_mul_two_pi]⟩
    obtain ⟨q₀, jq, rfl⟩ : ∃ (q₀ : Fin n) (j : ℤ), q = (q₀.val : ℤ) + n * j := by
      have hn' : (0 : ℤ) < n := by exact_mod_cast hn
      have h1 := Int.emod_nonneg q hn'.ne'
      have h2 := Int.emod_lt_of_pos q hn'
      exact ⟨⟨(q % n).toNat, by omega⟩, q / n, by
        simp [Int.toNat_of_nonneg h1, Int.emod_add_mul_ediv]⟩
    obtain ⟨p₀, jp, rfl⟩ : ∃ (p₀ : Fin n) (j : ℤ), p = (p₀.val : ℤ) + n * j := by
      have hn' : (0 : ℤ) < n := by exact_mod_cast hn
      have h1 := Int.emod_nonneg p hn'.ne'
      have h2 := Int.emod_lt_of_pos p hn'
      exact ⟨⟨(p % n).toNat, by omega⟩, p / n, by
        simp [Int.toNat_of_nonneg h1, Int.emod_add_mul_ediv]⟩
    have ax := fun u v => add_mul_eq hC.periodic_fst u v
    have ay := fun u v => add_mul_eq hC.periodic_snd u v
    simp only [Crosses, add_right_comm (_ : ℤ) ((n : ℤ) * _) 1, ax, ay] at hX ex ey
    have hX' := (crosses_iff q₀.val p₀.val).1 hX
    obtain ⟨m1, m2, -, eσ, eτ, -⟩ := ht q₀ p₀ hX'
    have eq1 : τ = tv q₀ p₀ + 2 * ((n * jq : ℤ) : ℝ) := by
      have := injOn_moving hc (a := G.cornerY i) (q := (q₀.val : ℤ))
        (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (hC.step_snd _).1)))
        (x₁ := τ + 2 * ((n * -jq : ℤ) : ℝ) + 1)
        ⟨by push_cast at hτ ⊢; linarith [hτ.1], by push_cast at hτ ⊢; linarith [hτ.2]⟩
        (x₂ := tv q₀ p₀ + 1) ⟨by linarith [m1.1], by linarith [m1.2]⟩
        (((hC.stair_shift_eq c τ (-jq)).2.trans ey).trans eτ.symm)
      push_cast at this ⊢
      linarith
    have eq2 : σ = th q₀ p₀ + 2 * ((n * jp : ℤ) : ℝ) := by
      have := injOn_moving hc (a := G.cornerX i) (q := (p₀.val : ℤ))
        (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (hC.step_fst _).1)))
        (x₁ := σ + 2 * ((n * -jp : ℤ) : ℝ))
        ⟨by push_cast at hσ ⊢; linarith [hσ.1], by push_cast at hσ ⊢; linarith [hσ.2]⟩
        (x₂ := th q₀ p₀) ⟨m2.1.le, m2.2.le⟩
        (((hC.stair_shift_eq c σ (-jp)).1.trans ex).trans eσ.symm)
      push_cast at this ⊢
      linarith
    have conv : ∀ (u w : ℝ) (j : ℤ), u / (π / n) = w + 2 * ((n * j : ℤ) : ℝ) →
        sin u = sin (w * (π / n)) ∧ cos u = cos (w * (π / n)) := by
      intro u w j hu
      have e : u = w * (π / n) + (j : ℝ) * (2 * π) := by
        push_cast at hu
        field_simp at hu ⊢
        nlinarith
      exact ⟨by rw [e, sin_add_int_mul_two_pi], by rw [e, cos_add_int_mul_two_pi]⟩
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain ⟨k, hk⟩ := hl.exists_pass q₀ p₀ hX' true
      obtain ⟨g1, g2⟩ := hτσ k (by rw [hk])
      rw [hk] at g1 g2
      refine ⟨k, ?_, ?_⟩
      · rw [hk] at *; rw [g1]; exact conv s _ jq (e1.trans eq1)
      · rw [g2]; exact conv t _ jp (e2.trans eq2)
    · obtain ⟨k, hk⟩ := hl.exists_pass q₀ p₀ hX' false
      refine ⟨k, ?_, ?_⟩
      · simp only [hk, htime, cond_false]
        exact conv s _ jp (e2.trans eq2)
      · simp only [hl.pass_partner, hk, htime, Bool.not_false, cond_true]
        exact conv t _ jq (e1.trans eq1)
  · obtain ⟨g1, g2⟩ := hτσ k hk
    obtain ⟨-, -, x1, x2, y1, y2, -⟩ := ht _ _ (hl.isCrossing k)
    simp only [roundedCurve_apply_zero, roundedCurve_apply_one, g1, g2, hdiv, x1, x2, y1, y2,
      and_self]
  · obtain ⟨g1, g2⟩ := hτσ k hk
    obtain ⟨m1, m2, -⟩ := ht _ _ (hl.isCrossing k)
    obtain ⟨h1, h2⟩ := sin_pos_of_part m1 m2
    simp only [roundedCurve_apply_two, g1, g2, hdiv]
    linarith
  · obtain ⟨g1, g2⟩ := hτσ k hk
    obtain ⟨-, -, -, -, -, -, dxτ, dyσ, ⟨D, hD, hD'⟩, D', hE, hE'⟩ := ht _ _ (hl.isCrossing k)
    have sc : ∀ (f : ℝ → ℝ) (f' u : ℝ), HasDerivAt f f' u →
        deriv (fun t => 1 / 2 + f (t / (π / n))) (u * (π / n)) = f' * (π / n)⁻¹ := by
      intro f f' u hf
      rw [← hdiv u] at hf
      have h2 := (hf.comp (u * (π / n)) ((hasDerivAt_id _).div_const (π / n))).const_add (1 / 2)
      rw [← one_div (π / (n : ℝ))]
      exact h2.deriv
    have dx1 : deriv (fun t => G.roundedCurve i c t 0) (time (pass k) * (π / n)) = 0 := by
      rw [g1]; exact (sc _ 0 _ dxτ).trans (zero_mul _)
    have dy1 : deriv (fun t => G.roundedCurve i c t 1) (time (pass k) * (π / n)) =
        D * (π / n)⁻¹ := by
      rw [g1]; exact sc (fun v => stair (G.cornerY i) (shift c (v + 1))) D _ hD
    have dx2 : deriv (fun t => G.roundedCurve i c t 0) (time (pass (partner k)) * (π / n)) =
        D' * (π / n)⁻¹ := by
      rw [g2]; exact sc _ D' _ hE
    simp only [dx1, dy1, dx2, zero_mul, zero_sub, neg_pos, neg_neg_iff_pos, passSign,
      decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    have key : D * (π / n)⁻¹ * (D' * (π / n)⁻¹) = (D * D') * ((π / n)⁻¹ * (π / n)⁻¹) := by ring
    have hs2 : 0 < (π / n : ℝ)⁻¹ * (π / n)⁻¹ :=
      mul_self_pos.2 (inv_ne_zero (div_pos pi_pos hn).ne')
    have hmul := mul_pos hD' hE'
    rw [key]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : ((G.vStep i (pass k).2.1 : ℤ) : ℝ) * (G.hStep i (pass k).2.2) < 0 := by
        exact_mod_cast h
      refine mul_neg_of_neg_of_pos ?_ hs2
      nlinarith
    · have h' : 0 ≤ ((G.vStep i (pass k).2.1 : ℤ) : ℝ) * (G.hStep i (pass k).2.2) := by
        exact_mod_cast h
      refine mul_pos ?_ hs2
      nlinarith

end Grid.Diagram

/-
Lemmas only: lattice models shrink to every smaller overlap.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CoordShift
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model

/-!
# Shrinking the overlap

About each lattice plane a coordinate is scaled by `b ≤ 1` within a quarter of the overlap and
left alone from three eighths of the mesh.  This carries the roundings of overlap `κ` to those of
overlap `b κ` and keeps vertices, octants and signs, so models and product regions shrink.

## Main definitions

* `FloerLinks.Lattice.IsShrinkFamily`

## Main results

* `FloerLinks.Lattice.exists_shrinkFamily`
* `FloerLinks.Lattice.IsModel.exists_shrink`
* `FloerLinks.Lattice.IsProductAt.shrink`
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ κ' b : ℝ}

/-- Zero within a quarter of the overlap and one from three eighths. -/
private def outerShare (κ s : ℝ) : ℝ :=
  Real.smoothTransition ((s ^ 2 - (κ / 4) ^ 2) / ((3 / 8) ^ 2 - (κ / 4) ^ 2))

/-- The displacement that scales by `b` near one plane. -/
private def dent (b κ s : ℝ) : ℝ := (1 - b) * s * (outerShare κ s - 1)

/-- The sum of the displacements at the planes up to `R`. -/
private def dents (b κ : ℝ) (R : ℕ) (u : ℝ) : ℝ :=
  ∑ v ∈ Finset.Icc (-(R : ℤ)) R, dent b κ (u - v)

private theorem dents_eq_mul (R : ℕ) (u : ℝ) : dents b κ R u = (1 - b) * dents 0 κ R u := by
  simp only [dents, dent, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

private theorem share_denom_pos (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    (0 : ℝ) < (3 / 8) ^ 2 - (κ / 4) ^ 2 := by
  nlinarith

private theorem contDiff_dent : ContDiff ℝ ∞ (dent b κ) :=
  (contDiff_const.mul contDiff_id).mul ((Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _)).sub contDiff_const)

private theorem dent_eq_zero (hκ : 0 < κ) (hκ1 : κ ≤ 1) {s : ℝ} (hs : 3 / 8 ≤ |s|) :
    dent b κ s = 0 := by
  rw [dent, outerShare, Real.smoothTransition.one_of_one_le, sub_self, mul_zero]
  rw [le_div_iff₀ (share_denom_pos hκ hκ1), one_mul]
  nlinarith [sq_abs s]

private theorem dent_of_abs_le (hκ : 0 < κ) (hκ1 : κ ≤ 1) {s : ℝ} (hs : |s| ≤ κ / 4) :
    dent b κ s = b * s - s := by
  rw [dent, outerShare, Real.smoothTransition.zero_of_nonpos]
  · ring
  refine div_nonpos_of_nonpos_of_nonneg ?_ (share_denom_pos hκ hκ1).le
  nlinarith [sq_abs s, abs_nonneg s]

private theorem neg_one_lt_deriv_dent (hb : 0 < b) (hb1 : b ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (s : ℝ) : -1 < deriv (dent b κ) s := by
  set D := (3 / 8 : ℝ) ^ 2 - (κ / 4) ^ 2 with hD
  set a := (s ^ 2 - (κ / 4) ^ 2) / D
  have hst : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have ha : HasDerivAt (fun t : ℝ => (t ^ 2 - (κ / 4) ^ 2) / D) (2 * s / D) s := by
    simpa using ((hasDerivAt_pow 2 s).sub_const ((κ / 4) ^ 2)).div_const D
  have hd := ((hasDerivAt_id s).const_mul (1 - b)).mul
    ((HasDerivAt.comp s (hst a).hasDerivAt ha).sub_const 1)
  have hd' : HasDerivAt (dent b κ) _ s := hd
  rw [hd'.deriv]
  have h₁ : 0 ≤ deriv Real.smoothTransition a := Real.smoothTransition.monotone.deriv_nonneg
  have h₂ : 0 ≤ (1 - b) * (deriv Real.smoothTransition a * (2 * s / D) * s) := by
    have : deriv Real.smoothTransition a * (2 * s / D) * s =
        deriv Real.smoothTransition a * (2 * s ^ 2 / D) := by ring
    rw [this]
    exact mul_nonneg (by linarith) (mul_nonneg h₁
      (div_nonneg (by positivity) (share_denom_pos hκ hκ1).le))
  have h₃ := Real.smoothTransition.nonneg a
  simp only [id_eq, Function.comp_apply]
  nlinarith

/-- A share of the displacement scales by a factor between `b` and one. -/
private theorem exists_dent_eq_mul (hb1 : b ≤ 1) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (s : ℝ) : ∃ m, b ≤ m ∧ m ≤ 1 ∧ s + c * dent b κ s = m * s := by
  have h₁ := Real.smoothTransition.nonneg ((s ^ 2 - (κ / 4) ^ 2) / ((3 / 8) ^ 2 - (κ / 4) ^ 2))
  have h₂ := Real.smoothTransition.le_one ((s ^ 2 - (κ / 4) ^ 2) / ((3 / 8) ^ 2 - (κ / 4) ^ 2))
  have h₃ : 0 ≤ c * (1 - outerShare κ s) := mul_nonneg hc.1 (by rw [outerShare]; linarith)
  have h₄ : c * (1 - outerShare κ s) ≤ 1 :=
    mul_le_one₀ hc.2 (by rw [outerShare]; linarith) (by rw [outerShare]; linarith)
  refine ⟨1 - (1 - b) * (c * (1 - outerShare κ s)), by nlinarith, by nlinarith, ?_⟩
  rw [dent]
  ring

/-- Near one plane only its displacement is left. -/
private theorem dents_eq (hκ : 0 < κ) (hκ1 : κ ≤ 1) (R : ℕ) {u : ℝ} {v : ℤ}
    (h : |u - v| < 5 / 8) :
    dents b κ R u = if v ∈ Finset.Icc (-(R : ℤ)) R then dent b κ (u - v) else 0 := by
  rw [dents, ← Finset.sum_ite_eq' _ v fun w => dent b κ (u - w)]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · rfl
  refine dent_eq_zero hκ hκ1 ?_
  have h1 : (1 : ℝ) ≤ |((w - v : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hw)
  rw [Int.cast_sub] at h1
  calc (3 / 8 : ℝ) ≤ |(w : ℝ) - v| - |u - v| := by linarith
    _ ≤ |(w : ℝ) - v - (u - v)| := abs_sub_abs_le_abs_sub _ _
    _ = |u - w| := by rw [← abs_neg]; ring_nf

/-- The slope of the sum stays above `-1`. -/
private theorem neg_one_lt_deriv_dents (hb : 0 < b) (hb1 : b ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (R : ℕ) (u : ℝ) : -1 < deriv (dents b κ R) u := by
  set v := round u with hv
  have hev : dents b κ R =ᶠ[𝓝 u] fun t =>
      if v ∈ Finset.Icc (-(R : ℤ)) R then dent b κ (t - v) else 0 := by
    filter_upwards [(continuous_id.sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (show |u - v| < 5 / 8 by linarith [abs_sub_round u])] with t ht
    exact dents_eq hκ hκ1 R ht
  rw [hev.deriv_eq]
  split_ifs
  · rw [deriv_comp_sub_const]
    exact neg_one_lt_deriv_dent hb hb1 hκ hκ1 _
  · simp

private theorem contDiff_dents (R : ℕ) : ContDiff ℝ ∞ (dents b κ R) :=
  ContDiff.sum fun _ _ => contDiff_dent.comp (contDiff_id.sub contDiff_const)

private theorem hasCompactSupport_dents (hκ : 0 < κ) (hκ1 : κ ≤ 1) (R : ℕ) :
    HasCompactSupport (dents b κ R) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(R + 1 : ℝ)) (b := R + 1)) fun u hu => ?_
  refine Finset.sum_eq_zero fun v hv => dent_eq_zero hκ hκ1 ?_
  rw [Finset.mem_Icc] at hv
  have h1 : (-R : ℝ) ≤ v := by exact_mod_cast hv.1
  have h2 : (v : ℝ) ≤ R := by exact_mod_cast hv.2
  rcases not_and_or.1 hu with h | h
  · linarith [neg_le_abs (u - v), not_le.1 h]
  · linarith [le_abs_self (u - v), not_le.1 h]

/-- The step has the same value before and after the scaling. -/
private theorem step_scaled (hb : 0 < b) (hb1 : b ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (s : ℝ) :
    step ((s + dent b κ s) / (b * κ)) = step (s / κ) ∧
      (|(s + dent b κ s) / (b * κ)| < 1 / 4 ↔ |s / κ| < 1 / 4) := by
  rcases le_or_gt |s| (κ / 4) with h | h
  · have he : (s + dent b κ s) / (b * κ) = s / κ := by
      rw [dent_of_abs_le hκ hκ1 h, add_sub_cancel, mul_div_mul_left _ _ hb.ne']
    rw [he]
    exact ⟨rfl, Iff.rfl⟩
  obtain ⟨m, hm, -, he⟩ := exists_dent_eq_mul (κ := κ) hb1 (c := 1) ⟨zero_le_one, le_rfl⟩ s
  rw [one_mul] at he
  rw [he, abs_div, abs_div, abs_mul, abs_of_pos (mul_pos hb hκ), abs_of_pos (hb.trans_le hm),
    abs_of_pos hκ, div_lt_iff₀ (mul_pos hb hκ), div_lt_iff₀ hκ]
  have h' : b * κ / 4 < m * |s| := by nlinarith [abs_nonneg s]
  refine ⟨?_, ⟨fun h0 => absurd h0 (by linarith), fun h0 => absurd h0 (by linarith)⟩⟩
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs] at h h'
    rw [step_of_ge ((le_div_iff₀ (mul_pos hb hκ)).2 (by linarith)),
      step_of_ge ((le_div_iff₀ hκ).2 (by linarith))]
  · rw [abs_of_nonpos hs] at h h'
    rw [step_of_le ((div_le_iff₀ (mul_pos hb hκ)).2 (by linarith)),
      step_of_le ((div_le_iff₀ hκ).2 (by linarith))]

/-- Scaling towards a lattice plane keeps the nearest plane and the side. -/
private theorem floor_scaled {u m : ℝ} {v : ℤ} (hv : ⌊u + 1 / 2⌋ = v) (hm : 0 < m) (hm1 : m ≤ 1) :
    ⌊(v : ℝ) + m * (u - v) + 1 / 2⌋ = v ∧ ((v : ℝ) ≤ v + m * (u - v) ↔ (v : ℝ) ≤ u) := by
  obtain ⟨h₁, h₂⟩ := Int.floor_eq_iff.1 hv
  refine ⟨Int.floor_eq_iff.2 ⟨?_, ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- A face at a vertex lies within a step of it. -/
private theorem abs_normalCoord_octantFace_sub (v : Vertex) (o : Octant) (p q : Plane) :
    |normalCoord q (octantFace v o p).base - normalCoord q v| ≤ 1 := by
  cases p <;> cases q <;> simp only [octantFace, normalCoord] <;> (try split_ifs) <;> simp

/-- With no sheet at a vertex every octant is in one sector. -/
private theorem sectorValue_of_not_isExposed {sheets : Set Square} {v : Vertex}
    (h : ∀ o p, ¬IsExposed sheets v o p) (κ : ℝ) (o : Octant) (y : Space) :
    sectorValue N κ sheets v o y = 1 := by
  have hall : ∀ o' : Octant, SameSector sheets v o o' := fun o' => by
    obtain ⟨a, b', c⟩ := o
    obtain ⟨a', b'', c'⟩ := o'
    have s1 := SameSector.flip (h (a, b', c) .yz)
    have s2 := fun x => SameSector.flip (h (x, b', c) .xz)
    have s3 := fun x z => SameSector.flip (h (x, z, c) .xy)
    have t1 : SameSector sheets v (a, b', c) (a', b', c) := by
      cases a <;> cases a' <;> first | exact .refl | exact s1
    have t2 : SameSector sheets v (a', b', c) (a', b'', c) := by
      cases b' <;> cases b'' <;> first | exact .refl | exact s2 a'
    have t3 : SameSector sheets v (a', b'', c) (a', b'', c') := by
      cases c <;> cases c' <;> first | exact .refl | exact s3 a' b''
    exact (t1.trans t2).trans t3
  rw [sectorValue, sectorFun, show sector sheets v o = Finset.univ from
    Finset.eq_univ_of_forall fun o' => mem_sector.2 (hall o'), sum_octantWeight]

/-- A number whose contraction towards the nearest integer keeps three eighths from all integers
keeps so itself. -/
private theorem le_abs_sub_of_scaled {u m : ℝ} {v : ℤ} (h : |u - v| ≤ 1 / 2) (hm : 0 < m)
    (hm1 : m ≤ 1) (hy : ∀ n : ℤ, (3 : ℝ) / 8 ≤ |v + m * (u - v) - n|) (n : ℤ) :
    (3 : ℝ) / 8 ≤ |u - n| := by
  rcases eq_or_ne n v with rfl | hnv
  · have h₂ := hy n
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hm] at h₂
    nlinarith [abs_nonneg (u - n)]
  · have h₂ : (1 : ℝ) ≤ |(n : ℝ) - v| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hnv)
    linarith [abs_sub_le (n : ℝ) u v, abs_sub_comm (n : ℝ) u]

/-- A family of shrinks of space: for each share `b` in `(0, 1]` the map at `b` is a diffeomorphism
carrying the roundings of overlap `κ` to those of overlap `b κ`, with vertices, octants, signs and
directions, fixed far out and on coordinates away from the planes of the lattice. -/
def IsShrinkFamily (N : ℕ) (κ : ℝ) (L : Layout) (T : ℝ → Space → Space) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × Space => T p.1 p.2) ∧
    (∃ K, IsCompact K ∧ ∀ b y, y ∉ K → T b y = y) ∧ (∀ y, T 1 y = y) ∧
    (∀ (b : ℝ) (y : Space) (i : Fin 3), (∀ n : ℤ, (3 : ℝ) / 8 ≤ |y i * N - n|) → T b y i = y i) ∧
    ∀ b ∈ Ioc (0 : ℝ) 1, ∃ (Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (H : Space → Space),
      (∀ y, Φ (Canon.toSphereThree y) = Canon.toSphereThree (T b y)) ∧ ContDiff ℝ ∞ H ∧
      (∀ y, H (T b y) = y) ∧ (∀ y, T b (H y) = y) ∧
      (∀ y, vertexNear N (T b y) = vertexNear N y ∧ octantOf N (T b y) = octantOf N y) ∧
      (∀ y o, ∀ᶠ z in 𝓝 y, sectorValue N (b * κ) L.sheets (vertexNear N y) o (T b z) =
        sectorValue N κ L.sheets (vertexNear N y) o z) ∧
      (∀ c y, T b y ∈ roundedPart N (b * κ) L.sheets c ↔ y ∈ roundedPart N κ L.sheets c) ∧
      (∀ c, Φ '' roundedSide N κ L.sheets c = roundedSide N (b * κ) L.sheets c) ∧
      (∀ y β, IsPureAt N (b * κ) L (T b y) β ↔ IsPureAt N κ L y β) ∧
      (∀ (y : Space) (i : Fin 3), (∀ n : ℤ, (3 : ℝ) / 8 ≤ |T b y i * N - n|) →
        ∀ n : ℤ, (3 : ℝ) / 8 ≤ |y i * N - n|) ∧
      ∀ y (S : Space → ℝ) (w : Space), ¬IsPureAt N κ L y true →
        (∀ p, ¬IsInOverlap N κ y p → w (axisIndex p) = 0) →
        fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0 →
        0 < fderiv ℝ (S ∘ T b) y w →
        ∃ w' : Space, (∀ p, ¬IsInOverlap N (b * κ) (T b y) p → w' (axisIndex p) = 0) ∧
          fderiv ℝ (sectorValue N (b * κ) L.sheets (vertexNear N (T b y)) (octantOf N (T b y)))
            (T b y) w' = 0 ∧ 0 < fderiv ℝ S (T b y) w' ∧
            balanceSlope N (b * κ) L (T b y) w' = balanceSlope N κ L y w

/-- **The shrinking family**: a family of maps of space, smooth in the factor `b` and the point,
fixed near infinity and the identity at `b = 1`, whose member at `b` is a diffeomorphism of the
three-sphere that carries the roundings of overlap `κ` to those of overlap `b κ`, keeping vertices,
octants, the values of the sectors, the signs near each point, the directions in the overlap and the
balance of the faces along them, and moving coordinates only within three eighths of the lattice
planes. -/
theorem exists_shrinkFamily (L : Layout) (hN : 0 < N) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ T : ℝ → Space → Space, IsShrinkFamily N κ L T := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set R₀ : ℕ := (L.squares ×ˢ planes).sup fun sp => (normalCoord sp.2 sp.1.base).natAbs with hR₀
  set R := R₀ + 1 with hR
  set h₁ : ℝ → ℝ := fun t => dents 0 κ R (t * N) / N with hh₁
  have hsm₁ : ContDiff ℝ ∞ h₁ :=
    ((contDiff_dents R).comp (contDiff_id.mul contDiff_const)).div_const _
  have hsupp₁ : HasCompactSupport h₁ := by
    obtain ⟨r, hr⟩ :=
      (hasCompactSupport_dents (b := (0 : ℝ)) hκ hκ1 R).isBounded.subset_closedBall 0
    refine HasCompactSupport.intro (isCompact_Icc (a := -(r / N)) (b := r / N)) fun t ht => ?_
    simp only [hh₁, div_eq_zero_iff]
    refine .inl (by_contra fun hne => ht ?_)
    have := hr (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
    rw [Set.mem_Icc, ← neg_div, div_le_iff₀ hN', le_div_iff₀ hN']
    exact this
  obtain ⟨C, hC⟩ := hsm₁.continuous.bounded_above_of_compact_support hsupp₁
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set R' : ℝ := (R + 1 : ℝ) / N + C
  refine ⟨fun b => shiftMap ((1 - b) • h₁) R',
    (contDiff_shiftMap_smul hsm₁ R').comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
    (exists_isCompact_shiftMap_fixed hsupp₁ R').imp fun K hK => ⟨hK.1, fun b => hK.2 (1 - b)⟩,
    fun y => by simp only [sub_self, zero_smul]; exact shiftMap_zero R' y,
    fun b y i hy => ?_, fun b ⟨hb, hb1⟩ => ?_⟩
  · have h0 : h₁ (y i) = 0 := by
      simp only [hh₁, dents, div_eq_zero_iff]
      exact .inl (Finset.sum_eq_zero fun v _ => dent_eq_zero hκ hκ1 (hy v))
    exact shiftMap_apply_of_eq_zero (by simp [h0])
  set h : ℝ → ℝ := fun t => dents b κ R (t * N) / N with hh
  have hhe : (1 - b) • h₁ = h := funext fun t => by
    simp [hh, hh₁, dents_eq_mul (b := b), mul_div_assoc]
  have hsm : ContDiff ℝ ∞ h :=
    ((contDiff_dents R).comp (contDiff_id.mul contDiff_const)).div_const _
  have hsupp : HasCompactSupport h := hhe ▸ hsupp₁.smul_left
  have hslope : ∀ t, -1 < deriv h t := fun t => by
    have hd : HasDerivAt h (deriv (dents b κ R) (t * N) * N / N) t := by
      simpa [hh, Function.comp_def] using (HasDerivAt.comp t
        ((contDiff_dents R).differentiable (by simp) (t * N)).hasDerivAt
        ((hasDerivAt_id t).mul_const (N : ℝ))).div_const (N : ℝ)
    rw [hd.deriv, mul_div_assoc, div_self hN'.ne', mul_one]
    exact neg_one_lt_deriv_dents hb hb1 hκ hκ1 R _
  have hbound : ∀ t, |h t| ≤ C := fun t => by
    rw [← hhe]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [abs_of_nonneg (by linarith)]
    have := hC t
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (h₁ t)]
  obtain ⟨Φ, H, hG, hH, hHG, hGH, hΦ, hpart, hexact⟩ :=
    FloerLinks.exists_coordShift hsm hsupp hslope (B := (R + 1 : ℝ) / N) (R := R')
      (by positivity) hbound le_rfl
  simp only [hhe]
  set G := shiftMap h R'
  -- vertices and octants are kept
  have hcoord : ∀ y p, ∃ m, 0 < m ∧ m ≤ 1 ∧ G y (axisIndex p) * N =
      normalCoord p (vertexNear N y) + m * (y (axisIndex p) * N - normalCoord p (vertexNear N y)) :=
    fun y p => by
    set u := y (axisIndex p) * N with hu
    set v := normalCoord p (vertexNear N y) with hv
    obtain ⟨c, hc, he⟩ := hpart y (axisIndex p)
    have hnear : |u - v| < 5 / 8 := by
      have h1 := abs_sub_nearestVertex (latticeCoords N y) p
      rw [pointCoord_latticeCoords] at h1
      exact h1.trans_lt (by norm_num)
    obtain ⟨c', hc', hd⟩ : ∃ c' ∈ Icc (0 : ℝ) 1, c * dents b κ R u = c' * dent b κ (u - v) := by
      rw [dents_eq hκ hκ1 R hnear]
      split_ifs
      exacts [⟨c, hc, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩]
    obtain ⟨m, hm, hm1, hms⟩ := exists_dent_eq_mul (κ := κ) hb1 hc' (u - v)
    refine ⟨m, hb.trans_le hm, hm1, ?_⟩
    rw [he, add_mul, ← hms, ← hd, hh]
    simp only [← hu]
    field_simp
    ring
  have hvert : ∀ y, vertexNear N (G y) = vertexNear N y := fun y => by
    have key : ∀ p, normalCoord p (vertexNear N (G y)) = normalCoord p (vertexNear N y) :=
        fun p => by
      obtain ⟨m, hm, hm1, he⟩ := hcoord y p
      rw [normalCoord_vertexNear, he]
      exact (floor_scaled (normalCoord_vertexNear p y).symm hm hm1).1
    exact Vertex.ext (key .yz) (key .xz) (key .xy)
  have hoct : ∀ y, octantOf N (G y) = octantOf N y := fun y => by
    have key : ∀ p,
        ((normalCoord p (vertexNear N (G y)) : ℝ) ≤ pointCoord p (latticeCoords N (G y)) ↔
        (normalCoord p (vertexNear N y) : ℝ) ≤ pointCoord p (latticeCoords N y)) := fun p => by
      obtain ⟨m, hm, hm1, he⟩ := hcoord y p
      rw [hvert, pointCoord_latticeCoords, pointCoord_latticeCoords, he]
      exact (floor_scaled (normalCoord_vertexNear p y).symm hm hm1).2
    simp only [octantOf, key]
  -- next to a sheet the shift is exact
  have hcore : ∀ y o' p', IsExposed L.sheets (vertexNear N y) o' p' → ∀ᶠ z in 𝓝 y, ∀ i, ∃ p,
      axisIndex p = i ∧ G z i = z i + h (z i) ∧
      G z i * N - normalCoord p (vertexNear N y) = (z i * N - normalCoord p (vertexNear N y)) +
        dent b κ (z i * N - normalCoord p (vertexNear N y)) := fun y o' p' he => by
    set v := vertexNear N y
    have hvR : ∀ q, |normalCoord q v| ≤ (R : ℤ) := fun q => by
      have h1 : (normalCoord q (octantFace v o' p').base).natAbs ≤ R₀ := Finset.le_sup
        (f := fun sp : Square × Plane => (normalCoord sp.2 sp.1.base).natAbs)
        (b := (octantFace v o' p', q)) (Finset.mem_product.2 ⟨he, mem_planes q⟩)
      have h2 := abs_sub_abs_le_abs_sub (normalCoord q v) (normalCoord q (octantFace v o' p').base)
      rw [abs_sub_comm] at h2
      have h3 := abs_normalCoord_octantFace_sub v o' p' q
      have h4 : |normalCoord q (octantFace v o' p').base| ≤ (R₀ : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      rw [hR]
      push_cast
      linarith
    have hev : ∀ q, ∀ᶠ z in 𝓝 y, |z (axisIndex q) * (N : ℝ) - normalCoord q v| < 5 / 8 :=
        fun q => by
      refine (((EuclideanSpace.proj (axisIndex q)).continuous.mul continuous_const).sub
        continuous_const).abs.continuousAt.eventually_lt continuousAt_const ?_
      have h1 := abs_sub_nearestVertex (latticeCoords N y) q
      rw [pointCoord_latticeCoords] at h1
      exact h1.trans_lt (by norm_num)
    filter_upwards [hev .xy, hev .xz, hev .yz] with z h₁ h₂ h₃
    have hz : ∀ q, |z (axisIndex q) * (N : ℝ) - normalCoord q v| < 5 / 8 := fun q => by
      cases q
      exacts [h₁, h₂, h₃]
    have hall : ∀ i, ∃ p, axisIndex p = i := fun i => by
      fin_cases i
      exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
    have hbox : ∀ i, |z i| < (R + 1 : ℝ) / N := fun i => by
      obtain ⟨q, rfl⟩ := hall i
      rw [lt_div_iff₀ hN', ← abs_of_pos hN', ← abs_mul]
      have h4 : |(normalCoord q v : ℝ)| ≤ R := by exact_mod_cast hvR q
      linarith [abs_sub_abs_le_abs_sub (z (axisIndex q) * (N : ℝ)) (normalCoord q v : ℝ), hz q]
    intro i
    obtain ⟨p, rfl⟩ := hall i
    refine ⟨p, rfl, hexact z hbox _, ?_⟩
    have hmem : normalCoord p v ∈ Finset.Icc (-(R : ℤ)) R := Finset.mem_Icc.2 (abs_le.1 (hvR p))
    rw [hexact z hbox, add_mul, hh]
    simp only
    rw [dents_eq hκ hκ1 R (hz p), if_pos hmem, div_mul_cancel₀ _ hN'.ne']
    ring
  have hscaled : ∀ y o' p', IsExposed L.sheets (vertexNear N y) o' p' → ∀ᶠ z in 𝓝 y, ∀ q : Plane,
      (∀ up, sideWeight up (pointCoord q (magnified N (b * κ) (vertexNear N y) (G z)) -
          normalCoord q (vertexNear N y)) =
        sideWeight up (pointCoord q (magnified N κ (vertexNear N y) z) -
          normalCoord q (vertexNear N y))) ∧
      (|pointCoord q (magnified N (b * κ) (vertexNear N y) (G z)) -
          normalCoord q (vertexNear N y)| < 1 / 4 ↔
        |pointCoord q (magnified N κ (vertexNear N y) z) -
          normalCoord q (vertexNear N y)| < 1 / 4) := fun y o' p' he => by
    filter_upwards [hcore y o' p' he] with z hz q
    obtain ⟨p, hp, -, hzp⟩ := hz (axisIndex q)
    obtain rfl := axisIndex_injective hp
    rw [magnified_sub, magnified_sub, hzp]
    obtain ⟨h₁, h₂⟩ := step_scaled hb hb1 hκ hκ1
      (z (axisIndex p) * N - normalCoord p (vertexNear N y))
    exact ⟨fun up => by simp only [sideWeight, h₁], h₂⟩
  have hval : ∀ y o, ∀ᶠ z in 𝓝 y, sectorValue N (b * κ) L.sheets (vertexNear N y) o (G z) =
      sectorValue N κ L.sheets (vertexNear N y) o z := fun y o => by
    by_cases he : ∃ o' p', IsExposed L.sheets (vertexNear N y) o' p'
    · obtain ⟨o', p', he⟩ := he
      filter_upwards [hscaled y o' p' he] with z hz
      simp only [sectorValue, sectorFun, octantWeight]
      exact Finset.sum_congr rfl fun o'' _ => Finset.prod_congr rfl fun q _ => (hz q).1 _
    · push Not at he
      exact .of_forall fun z => by
        rw [sectorValue_of_not_isExposed he, sectorValue_of_not_isExposed he]
  have hpure : ∀ y β, IsPureAt N (b * κ) L (G y) β ↔ IsPureAt N κ L y β := fun y β => by
    simp only [IsPureAt, hvert, hoct]
    refine forall_congr' fun o => forall_congr' fun p => imp_congr_right fun _ =>
      forall_congr' fun he => ?_
    have hz := (hscaled y o p he).self_of_nhds
    have hw : ∀ o'' : Octant, octantWeight (vertexNear N y) o''
          (magnified N (b * κ) (vertexNear N y) (G y)) =
        octantWeight (vertexNear N y) o'' (magnified N κ (vertexNear N y) y) := fun o'' =>
      Finset.prod_congr rfl fun q _ => (hz q).1 _
    rw [hw, hw]
  have hsurj : Function.Surjective G := fun y => ⟨H y, hGH y⟩
  have hpart' : ∀ c y, G y ∈ roundedPart N (b * κ) L.sheets c ↔ y ∈ roundedPart N κ L.sheets c :=
    fun c y => by
      simp only [roundedPart, mem_ofPred_eq, cubeOf, hvert, hoct,
        (hval y (octantOf N y)).self_of_nhds]
  have hback : ∀ (y : Space) (i : Fin 3), (∀ n : ℤ, (3 : ℝ) / 8 ≤ |G y i * N - n|) →
      ∀ n : ℤ, (3 : ℝ) / 8 ≤ |y i * N - n| := fun y i hy => by
    obtain ⟨p, rfl⟩ : ∃ p, axisIndex p = i := by
      fin_cases i
      exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
    obtain ⟨m, hm, hm1, he⟩ := hcoord y p
    refine le_abs_sub_of_scaled ?_ hm hm1 (fun n => (hy n).trans_eq (by rw [he]))
    simpa [vertexNear, pointCoord_latticeCoords] using abs_sub_nearestVertex (latticeCoords N y) p
  refine ⟨Φ, H, hΦ, hH, hHG, hGH, fun y => ⟨hvert y, hoct y⟩, hval, hpart', fun c => ?_, hpure,
    hback, fun y S w hnp hw hsv hS => ?_⟩
  · show Φ.toHomeomorph '' closure (Canon.toSphereThree '' _) = closure (Canon.toSphereThree '' _)
    rw [Φ.toHomeomorph.image_closure, image_image]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨G y, (hpart' c y).2 hy, (hΦ y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y, rfl⟩ := hsurj y
      exact ⟨y, (hpart' c y).1 hy, hΦ y⟩
  obtain ⟨o', p', he⟩ : ∃ o' p', IsExposed L.sheets (vertexNear N y) o' p' := by
    by_contra! hno
    exact hnp fun o p _ he => absurd he (hno o p)
  refine ⟨fderiv ℝ G y w, fun p hp => ?_, ?_, ?_, ?_⟩
  · have hpi : w (axisIndex p) = 0 := hw p fun hin => hp (by
      simp only [IsInOverlap, hvert]
      exact ((hscaled y o' p' he).self_of_nhds p).2.2 hin)
    set i := axisIndex p
    have hGd : HasFDerivAt (fun z => G z i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ G y)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
        (hG.differentiable (by simp) y).hasFDerivAt
    have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := y)
    have hev : (fun z => G z i) =ᶠ[𝓝 y] fun z => z i + h (z i) := by
      filter_upwards [hcore y o' p' he] with z hz
      obtain ⟨_, _, hzi, _⟩ := hz i
      exact hzi
    have h2 := (hi.add (HasDerivAt.comp_hasFDerivAt y
      ((hsm.differentiable (by simp) (y i)).hasDerivAt) hi)).congr_of_eventuallyEq hev
    simpa [hpi] using DFunLike.congr_fun (hGd.unique h2) w
  · rw [hvert, hoct, ← hsv, ← ContinuousLinearMap.comp_apply, ← fderiv_comp y ?_
      (hG.differentiable (by simp) y)]
    · exact congrArg (fun T : Space →L[ℝ] ℝ => T w)
        (Filter.EventuallyEq.fderiv_eq (hval y (octantOf N y)))
    · exact ((contDiff_sectorFun.comp (by unfold magnified; fun_prop)).differentiable
        (by simp)).differentiableAt
  · have hd : DifferentiableAt ℝ (S ∘ G) y := by
      by_contra hd
      simp [fderiv_zero_of_not_differentiableAt hd] at hS
    have hS' : S = (S ∘ G) ∘ H := funext fun z => by simp [hGH]
    have hdS : DifferentiableAt ℝ S (G y) := by
      rw [hS']
      exact DifferentiableAt.comp (G y) (by rw [hHG]; exact hd) (hH.differentiable (by simp) _)
    rwa [← ContinuousLinearMap.comp_apply, ← fderiv_comp y hdS (hG.differentiable (by simp) y)]
  · have hcomp : ∀ F : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ F →
        ((fun z => F (magnified N (b * κ) (vertexNear N y) (G z))) =ᶠ[𝓝 y]
          fun z => F (magnified N κ (vertexNear N y) z)) →
        F (magnified N (b * κ) (vertexNear N y) (G y)) = F (magnified N κ (vertexNear N y) y) ∧
          fderiv ℝ (fun z => F (magnified N (b * κ) (vertexNear N y) z)) (G y)
              (fderiv ℝ G y w) =
            fderiv ℝ (fun z => F (magnified N κ (vertexNear N y) z)) y w := fun F hF he => by
      refine ⟨he.self_of_nhds, ?_⟩
      rw [← he.fderiv_eq, ← ContinuousLinearMap.comp_apply,
        ← fderiv_comp y ?_ (hG.differentiable (by simp) y)]
      · rfl
      · exact ((hF.comp (by unfold magnified; fun_prop)).differentiable (by simp)).differentiableAt
    have hface : ∀ᶠ z in 𝓝 y, ∀ a r, faceWeight (vertexNear N y) a r
          (magnified N (b * κ) (vertexNear N y) (G z)) =
        faceWeight (vertexNear N y) a r (magnified N κ (vertexNear N y) z) :=
      (hscaled y o' p' he).mono fun z hz a r => by
        simp only [faceWeight, octantWeight]
        rw [(hz r).1, Finset.prod_congr rfl fun q _ => (hz q).1 (a.side q)]
    obtain ⟨hE, hE'⟩ := hcomp (faceShare L.sheets (vertexNear N y) (octantOf N y))
      contDiff_faceShare
      (hface.mono fun z hz => Finset.sum_congr rfl fun f _ => hz f.1 f.2)
    obtain ⟨hT, hT'⟩ := hcomp (signShare L.sheets L.neg (vertexNear N y) (octantOf N y))
      contDiff_signShare
      (hface.mono fun z hz => Finset.sum_congr rfl fun f _ => by rw [hz f.1 f.2])
    simp only [balanceSlope, hvert, hoct, hE, hE', hT, hT']

/-- A diffeomorphism of the three-sphere carries the roundings of overlap `κ` to those of overlap
`κ'`, keeping the signs near each point and the directions in the overlap. -/
private theorem exists_shrinkMap (L : Layout) (hN : 0 < N) (hκ' : 0 < κ') (hle : κ' ≤ κ)
    (hκ1 : κ ≤ 1) : ∃ (Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (G : Space → Space),
      (∀ y, Φ (Canon.toSphereThree y) = Canon.toSphereThree (G y)) ∧ Function.Surjective G ∧
      (∀ c, Φ '' roundedSide N κ L.sheets c = roundedSide N κ' L.sheets c) ∧
      (∀ y b, IsPureAt N κ' L (G y) b ↔ IsPureAt N κ L y b) ∧
      ∀ y (S : Space → ℝ) (w : Space), ¬IsPureAt N κ L y true →
        (∀ p, ¬IsInOverlap N κ y p → w (axisIndex p) = 0) →
        fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0 →
        0 < fderiv ℝ (S ∘ G) y w →
        ∃ w' : Space, (∀ p, ¬IsInOverlap N κ' (G y) p → w' (axisIndex p) = 0) ∧
          fderiv ℝ (sectorValue N κ' L.sheets (vertexNear N (G y)) (octantOf N (G y))) (G y) w' = 0
            ∧
            0 < fderiv ℝ S (G y) w' ∧
            balanceSlope N κ' L (G y) w' = balanceSlope N κ L y w := by
  have hκ : 0 < κ := hκ'.trans_le hle
  obtain ⟨T, -, -, -, -, hT⟩ := exists_shrinkFamily L hN hκ hκ1
  obtain ⟨b, hb, hb1, rfl⟩ : ∃ b, 0 < b ∧ b ≤ 1 ∧ κ' = b * κ :=
    ⟨κ' / κ, div_pos hκ' hκ, (div_le_one hκ).2 hle, (div_mul_cancel₀ _ hκ.ne').symm⟩
  obtain ⟨Φ, H, hΦ, -, -, hGH, -, -, -, hside, hpure, -, htr⟩ := hT b ⟨hb, hb1⟩
  exact ⟨Φ, T b, hΦ, fun y => ⟨H y, hGH y⟩, hside, hpure, htr⟩

/-- A diffeomorphism that carries the roundings of one overlap to those of a smaller one and keeps
the signs and the directions carries a model to a model. -/
theorem IsModel.trans_shrinkMap {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
    {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (h : IsModel N κ L c₀ P e) (hκ' : 0 < κ')
    (hle : κ' ≤ κ) {Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {G : Space → Space}
    (hΦ : ∀ y, Φ (Canon.toSphereThree y) = Canon.toSphereThree (G y))
    (hsurj : Function.Surjective G)
    (hside : ∀ c, Φ '' roundedSide N κ L.sheets c = roundedSide N κ' L.sheets c)
    (hpure : ∀ y b, IsPureAt N κ' L (G y) b ↔ IsPureAt N κ L y b)
    (htr : ∀ y (S : Space → ℝ) (w : Space), ¬IsPureAt N κ L y true →
        (∀ p, ¬IsInOverlap N κ y p → w (axisIndex p) = 0) →
        fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0 →
        0 < fderiv ℝ (S ∘ G) y w →
        ∃ w' : Space, (∀ p, ¬IsInOverlap N κ' (G y) p → w' (axisIndex p) = 0) ∧
          fderiv ℝ (sectorValue N κ' L.sheets (vertexNear N (G y)) (octantOf N (G y))) (G y) w' = 0
            ∧
            0 < fderiv ℝ S (G y) w' ∧
            balanceSlope N κ' L (G y) w' = balanceSlope N κ L y w) :
    IsModel N κ' L c₀ P (e.trans Φ) := by
  have hG : ∀ x y, Canon.toSphereThree y = (e.trans Φ) x →
      ∃ y₀, G y₀ = y ∧ Canon.toSphereThree y₀ = e x := fun x y hy => by
    obtain ⟨y₀, rfl⟩ := hsurj y
    exact ⟨y₀, rfl, Φ.injective ((hΦ y₀).trans hy)⟩
  refine ⟨hκ', hle.trans h.le_one, ?_, ?_, fun x hx y hy hp => ?_,
    fun x hx y hy hp => ?_,
    fun x hx y hy hp hp' => ?_⟩
  · rw [show ⇑(e.trans Φ) = Φ ∘ e from rfl, image_comp, h.side, hside]
  · rw [show ⇑(e.trans Φ) = Φ ∘ e from rfl, image_comp, h.edge, ← hside]
    exact Φ.toHomeomorph.image_frontier _
  · obtain ⟨y₀, rfl, hy₀⟩ := hG x y hy
    exact h.sign_neg x hx y₀ hy₀ ((hpure y₀ true).1 hp)
  · obtain ⟨y₀, rfl, hy₀⟩ := hG x y hy
    exact h.sign_pos x hx y₀ hy₀ ((hpure y₀ false).1 hp)
  · obtain ⟨y₀, rfl, hy₀⟩ := hG x y hy
    rw [hpure] at hp hp'
    obtain ⟨w, hw, hsv, hS, hbal⟩ := h.transverse x hx y₀ hy₀ hp hp'
    obtain ⟨w', h₁, h₂, h₃, h₄⟩ := htr y₀
      (fun z => P.sign ((e.trans Φ).symm (Canon.toSphereThree z))) w hp hw hsv (by
        refine hS.trans_eq ?_
        congr 2
        funext z
        simp only [Function.comp_apply, ← hΦ]
        show _ = P.sign (e.symm (Φ.symm (Φ (Canon.toSphereThree z))))
        rw [Φ.symm_apply_apply])
    exact ⟨w', h₁, h₂, h₃, h₄.symm ▸ hbal⟩

/-- A model shrinks to every smaller overlap. -/
theorem IsModel.exists_shrink {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
    {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (h : IsModel N κ L c₀ P e) (hN : 0 < N)
    (hκ' : 0 < κ') (hle : κ' ≤ κ) : ∃ e', IsModel N κ' L c₀ P e' := by
  obtain ⟨Φ, G, hΦ, hsurj, hside, hpure, htr⟩ := exists_shrinkMap L hN hκ' hle h.le_one
  exact ⟨_, h.trans_shrinkMap hκ' hle hΦ hsurj hside hpure htr⟩

/-- A product at one overlap is one at every smaller overlap. -/
theorem IsProductAt.shrink {L : Layout} {c : Vertex} (h : IsProductAt N κ L c) (hN : 0 < N)
    (hκ' : 0 < κ') (hle : κ' ≤ κ) (hκ1 : κ ≤ 1) : IsProductAt N κ' L c := by
  obtain ⟨Φ, G, hΦ, hsurj, hside, hpure, -⟩ := exists_shrinkMap L hN hκ' hle hκ1
  have hfr : Φ '' frontier (roundedSide N κ L.sheets c) = frontier (roundedSide N κ' L.sheets c) :=
    (Φ.toHomeomorph.image_frontier _).trans (congrArg frontier (hside c))
  intro β
  obtain ⟨A, hA, hAc, hAn, hAm, hloop⟩ := h β
  refine ⟨Φ '' A, hfr ▸ image_mono hA, hAc.image Φ.continuous, fun y hy => ?_, fun y hy hp => ?_,
    fun a ha p hp => ?_⟩
  · obtain ⟨y, rfl⟩ := hsurj y
    rw [← hΦ] at hy
    exact fun hp => hAn y (Φ.injective.mem_set_image.1 hy) ((hpure y _).1 hp)
  · obtain ⟨y, rfl⟩ := hsurj y
    rw [← hfr, ← hΦ] at hy
    rw [← hΦ]
    exact mem_image_of_mem _ (hAm y (Φ.injective.mem_set_image.1 hy) ((hpure y _).1 hp))
  obtain ⟨a, ha, rfl⟩ := ha
  set p₀ : Path a a := (p.map Φ.symm.continuous).cast (Φ.symm_apply_apply a).symm
    (Φ.symm_apply_apply a).symm with hp₀
  have hr : range p₀ ⊆ roundedSide N κ L.sheets c := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨x, hx, hxt⟩ := (hside c).symm ▸ hp (mem_range_self t)
    simpa [hp₀, ← hxt] using hx
  obtain ⟨q, hq, F, hF⟩ := hloop a ha p₀ hr
  refine ⟨q.map Φ.continuous, fun _ ⟨t, ht⟩ => ?_,
    (F.map ⟨Φ, Φ.continuous⟩).cast ?_ rfl, ?_⟩
  · exact ht ▸ mem_image_of_mem Φ (hq (mem_range_self t))
  · ext t
    simp [hp₀]
  · rintro _ ⟨t, rfl⟩
    rw [← hside c]
    exact mem_image_of_mem Φ (hF (mem_range_self t))

end FloerLinks.Lattice

end

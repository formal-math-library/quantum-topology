/-
Lemmas only: a level of the share of a sector is a plane.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The levels of a share are planes

The share of a sector depends on a point through the steps of its magnified coordinates, and not
at all on an axis without direction.  So a level strictly between zero and one that is not empty
meets every line along the direction in one point: it is a plane, on which it has a continuous
section over the plane of two coordinates.

## Main results

* `FloerLinks.Lattice.sectorFun_congr_step`
* `FloerLinks.Lattice.exists_level_section`
-/

noncomputable section

open Set Filter Topology Grid.Cubical

namespace FloerLinks.Lattice

variable {N : ℕ} {κ c : ℝ} {sheets : Set Square} {v : Vertex} {o : Octant} {p p' : ℝ × ℝ × ℝ}

/-- Magnified coordinates along an axis. -/
theorem pointCoord_magnified_eq (q : Plane) (y : Space) :
    pointCoord q (magnified N κ v y) =
      normalCoord q v + (y (axisIndex q) * N - normalCoord q v) / κ := by
  cases q <;> rfl

/-- Octant weights depend on the steps of the coordinates alone. -/
theorem octantWeight_congr_step
    (h : ∀ q, step (pointCoord q p - normalCoord q v) = step (pointCoord q p' - normalCoord q v))
    (a : Octant) : octantWeight v a p = octantWeight v a p' :=
  Finset.prod_congr rfl fun q _ => by simp only [sideWeight, h q]

/-- Sector functions depend on the steps of the coordinates alone. -/
theorem sectorFun_congr_step
    (h : ∀ q, step (pointCoord q p - normalCoord q v) = step (pointCoord q p' - normalCoord q v)) :
    sectorFun sheets v o p = sectorFun sheets v o p' :=
  Finset.sum_congr rfl fun a _ => octantWeight_congr_step h a

/-- A sector function depends on the axes with a direction alone. -/
theorem sectorFun_congr_step_of_ne_zero {d : Plane → ℤ} (hd : IsDirection sheets v o d)
    (h : ∀ q, d q ≠ 0 →
      step (pointCoord q p - normalCoord q v) = step (pointCoord q p' - normalCoord q v)) :
    sectorFun sheets v o p = sectorFun sheets v o p' := by
  set e : ℝ × ℝ × ℝ := ofCoord fun q => if d q = 0 then pointCoord q p' - pointCoord q p else 0
  have he : ∀ q, pointCoord q e * d q = 0 := fun q => by
    simp only [e, pointCoord_ofCoord]
    split_ifs with h <;> simp [h]
  have h₁ := sectorFun_le_sectorFun_add hd p (fun q => (he q).le) zero_le_one
  have h₂ := sectorFun_le_sectorFun_add hd (p + e) (e := -e) (fun q => by
    rw [show pointCoord q (-e) = -pointCoord q e by cases q <;> rfl, neg_mul, he q, neg_zero])
    zero_le_one
  simp only [zero_smul, add_zero, one_smul, add_neg_cancel_right] at h₁ h₂
  refine (le_antisymm h₁ h₂).trans (sectorFun_congr_step fun q => ?_)
  have hq : pointCoord q (p + e) = if d q = 0 then pointCoord q p' else pointCoord q p := by
    rw [← one_smul ℝ e, pointCoord_add_smul, one_mul]
    simp only [e, pointCoord_ofCoord]
    split_ifs <;> ring
  rw [hq]
  split_ifs with h0
  exacts [rfl, h q h0]

/-- Magnified coordinates along a line. -/
theorem magnified_add_smul (y w : Space) (t : ℝ) :
    magnified N κ v (y + t • w) = magnified N κ v y + t • (κ⁻¹ • latticeCoords N w) :=
  ext_pointCoord fun q => by
    rw [pointCoord_add_smul, pointCoord_magnified_eq, pointCoord_magnified_eq,
      show pointCoord q (κ⁻¹ • latticeCoords N w) = κ⁻¹ * pointCoord q (latticeCoords N w) by
        cases q <;> rfl, pointCoord_latticeCoords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Space is a plane times the line of a vector with a coordinate that is not zero. -/
theorem exists_plane_coordinates {w : Space} {i : Fin 3} (hw : w i ≠ 0) :
    ∃ (proj : Space →L[ℝ] ℝ × ℝ) (base : ℝ × ℝ → Space), Continuous base ∧
      (∀ p (t : ℝ), proj (base p + t • w) = p) ∧ ∀ y, ∃ t : ℝ, y = base (proj y) + t • w := by
  let coord : Fin 3 → Space →L[ℝ] ℝ := fun j =>
    EuclideanSpace.proj j - (w j / w i) • EuclideanSpace.proj i
  refine ⟨(coord (i + 1)).prod (coord (i + 2)), fun p => p.1 • EuclideanSpace.single (i + 1) 1 +
    p.2 • EuclideanSpace.single (i + 2) 1, by fun_prop, fun p t => ?_, fun y => ⟨y i / w i, ?_⟩⟩
  · fin_cases i <;> refine Prod.ext ?_ ?_ <;>
      simp [coord] at hw ⊢ <;> field_simp <;> ring
  · ext j
    fin_cases i <;> fin_cases j <;> simp [coord] at hw ⊢ <;> field_simp <;> ring

/-- **The levels of a share are planes.**  A level strictly between zero and one that is not
empty has a continuous section over a plane which reaches all its points. -/
theorem exists_level_section (hN : 0 < N) (hκ : 0 < κ) (hac : IsAcuteAt sheets v) {y₀ : Space}
    (hy₀ : sectorValue N κ sheets v o y₀ = c) (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ (proj : Space →L[ℝ] ℝ × ℝ) (sect : ℝ × ℝ → Space), Continuous sect ∧
      (∀ p, sectorValue N κ sheets v o (sect p) = c ∧ proj (sect p) = p) ∧
      ∀ y, sectorValue N κ sheets v o y = c → sect (proj y) = y := by
  obtain ⟨d, hd⟩ := hac.exists_direction o
  set G := sectorValue N κ sheets v o with hG
  set w : Space := !₂[(d .xz : ℝ), (d .yz : ℝ), (d .xy : ℝ)] with hw
  have hwq : ∀ q, w (axisIndex q) = d q := fun q => by cases q <;> simp [w, axisIndex]
  have hsq : ∀ q, d q ≠ 0 → 0 < w (axisIndex q) * d q := fun q hq => by
    rw [hwq]
    exact mul_self_pos.2 (Int.cast_ne_zero.2 hq)
  obtain ⟨q₀, hq₀⟩ : ∃ q, d q ≠ 0 := by
    by_contra! h
    have := fderiv_sectorValue_neg hN hκ hd (y := y₀) (hc.1.trans_eq hy₀.symm)
      (hy₀.trans_lt hc.2) (w := 0) fun q hq => absurd (h q) hq
    simp at this
  obtain ⟨proj, base, hbase, hproj, hsplit⟩ :=
    exists_plane_coordinates (w := w) (i := axisIndex q₀)
      (by rw [hwq]; exact Int.cast_ne_zero.2 hq₀)
  have hder : ∀ y t, HasDerivAt (fun t : ℝ => G (y + t • w)) (fderiv ℝ G (y + t • w) w) t :=
    fun y t => by
      have hl : HasDerivAt (fun t : ℝ => y + t • w) w t := by
        simpa using ((hasDerivAt_id' t).smul_const w).const_add y
      exact ((contDiff_sectorValue.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hl
  have hanti : ∀ y, Antitone fun t : ℝ => G (y + t • w) := fun y s t hst => by
    have h := sectorFun_le_sectorFun_add hd (magnified N κ v y)
      (e := -(κ⁻¹ • latticeCoords N w)) (fun q => ?_) (neg_le_neg hst)
    · simpa [G, sectorValue, magnified_add_smul] using h
    · rw [show pointCoord q (-(κ⁻¹ • latticeCoords N w)) =
        -(κ⁻¹ * pointCoord q (latticeCoords N w)) by cases q <;> rfl, pointCoord_latticeCoords, hwq]
      have : 0 ≤ κ⁻¹ * N * ((d q : ℝ) * d q) :=
        mul_nonneg (mul_nonneg (inv_nonneg.2 hκ.le) (Nat.cast_nonneg N)) (mul_self_nonneg _)
      linarith
  -- a line meets the level once
  have hflat : ∀ (y : Space) (a b : ℝ), a < b → G (y + a • w) = c → G (y + b • w) = c → False := by
    intro y a b hab ha hb
    obtain ⟨m, ham, hmb⟩ := exists_between hab
    have hconst : (fun t : ℝ => G (y + t • w)) =ᶠ[𝓝 m] fun _ => c := by
      filter_upwards [Ioo_mem_nhds ham hmb] with t ht
      exact le_antisymm ((hanti y ht.1.le).trans ha.le) (hb.ge.trans (hanti y ht.2.le))
    have h0 := (hder y m).unique ((hasDerivAt_const m c).congr_of_eventuallyEq hconst)
    have hm : G (y + m • w) = c := hconst.self_of_nhds
    exact (fderiv_sectorValue_neg hN hκ hd (y := y + m • w) (hc.1.trans_eq hm.symm)
      (hm.trans_lt hc.2) hsq).ne h0
  have hlt : ∀ (y : Space) (a b : ℝ), a < b → G (y + a • w) = c → G (y + b • w) < c :=
    fun y a b hab ha =>
    lt_of_le_of_ne ((hanti y hab.le).trans ha.le) (hflat y a b hab ha)
  have hgt : ∀ (y : Space) (a b : ℝ), b < a → G (y + a • w) = c → c < G (y + b • w) :=
    fun y a b hab ha =>
    lt_of_le_of_ne (ha.ge.trans (hanti y hab.le)) fun h => hflat y b a hab h.symm ha
  -- far along the direction the share is that of the given point
  have hlin : ∀ (y : Space) q t, pointCoord q (magnified N κ v (y + t • w)) - normalCoord q v =
      (pointCoord q (latticeCoords N y) - normalCoord q v) / κ + (d q : ℝ) * N / κ * t := by
    intro y q t
    rw [pointCoord_magnified_eq, pointCoord_latticeCoords]
    simp [hwq]
    ring
  have hline : ∀ y : Space, ∀ᶠ t : ℝ in atTop, G (y + t • w) = G (y₀ + t • w) ∧
      G (y + -t • w) = G (y₀ + -t • w) := by
    intro y
    have hstep : ∀ q, d q ≠ 0 → ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, (s = t ∨ s = -t) →
        step (pointCoord q (magnified N κ v (y + s • w)) - normalCoord q v) =
          step (pointCoord q (magnified N κ v (y₀ + s • w)) - normalCoord q v) := by
      intro q hq
      have hD : (0 : ℝ) < |(d q : ℝ) * N / κ| := abs_pos.2 (div_ne_zero
        (mul_ne_zero (Int.cast_ne_zero.2 hq) (Nat.cast_ne_zero.2 hN.ne')) hκ.ne')
      filter_upwards [(tendsto_id.const_mul_atTop hD).eventually_ge_atTop
        (1 / 4 + |(pointCoord q (latticeCoords N y) - normalCoord q v) / κ| +
          |(pointCoord q (latticeCoords N y₀) - normalCoord q v) / κ|), eventually_ge_atTop 0]
        with t ht ht0 s hs
      rw [hlin, hlin]
      set A := (pointCoord q (latticeCoords N y) - normalCoord q v) / κ
      set B := (pointCoord q (latticeCoords N y₀) - normalCoord q v) / κ
      set D := (d q : ℝ) * N / κ
      have hs' : |D * s| = |D| * t := by
        rcases hs with rfl | rfl <;> simp [abs_mul, abs_of_nonneg ht0]
      rw [id] at ht
      obtain ⟨hA₁, hA₂⟩ := abs_le.1 (le_refl |A|)
      obtain ⟨hB₁, hB₂⟩ := abs_le.1 (le_refl |B|)
      rcases le_total 0 (D * s) with h | h
      · rw [abs_of_nonneg h] at hs'
        rw [step_of_ge (by linarith [abs_nonneg B]), step_of_ge (by linarith [abs_nonneg A])]
      · rw [abs_of_nonpos h] at hs'
        rw [step_of_le (by linarith [abs_nonneg B]), step_of_le (by linarith [abs_nonneg A])]
    have hall : ∀ᶠ t : ℝ in atTop, ∀ q, d q ≠ 0 → ∀ s : ℝ, (s = t ∨ s = -t) →
        step (pointCoord q (magnified N κ v (y + s • w)) - normalCoord q v) =
          step (pointCoord q (magnified N κ v (y₀ + s • w)) - normalCoord q v) := by
      have h : ∀ q ∈ planes, ∀ᶠ t : ℝ in atTop, d q ≠ 0 → ∀ s : ℝ,
          (s = t ∨ s = -t) → _ := fun q _ =>
        (eq_or_ne (d q) 0).elim (fun h0 => Eventually.of_forall fun _ h => absurd h0 h)
          fun h => (hstep q h).mono fun _ ht _ => ht
      exact ((planes.eventually_all).2 h).mono fun t ht q => ht q (mem_planes q)
    filter_upwards [hall] with t ht
    exact ⟨sectorFun_congr_step_of_ne_zero hd fun q hq => ht q hq t (.inl rfl),
      sectorFun_congr_step_of_ne_zero hd fun q hq => ht q hq (-t) (.inr rfl)⟩
  have hex : ∀ p, ∃ t : ℝ, G (base p + t • w) = c := by
    intro p
    obtain ⟨T, ⟨h₁, h₂⟩, hT⟩ := ((hline (base p)).and (eventually_gt_atTop 0)).exists
    have hy₀' : G (y₀ + (0 : ℝ) • w) = c := by simpa using hy₀
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (show -T ≤ T by linarith)
      (fun t _ => (hder (base p) t).continuousAt.continuousWithinAt) (show c ∈ Icc _ _ from
        ⟨h₁ ▸ (hlt y₀ 0 T hT hy₀').le, h₂ ▸ (hgt y₀ 0 (-T) (neg_lt_zero.2 hT) hy₀').le⟩)
    exact ⟨t, ht⟩
  choose time htime using hex
  have hcont : Continuous time := continuous_iff_continuousAt.2 fun p => by
    have hGc : ∀ a : ℝ, Continuous fun p => G (base p + a • w) := fun a =>
      contDiff_sectorValue.continuous.comp (hbase.add continuous_const)
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [((hGc a).tendsto p).eventually
        (lt_mem_nhds (hgt _ _ _ ha (htime p)))] with q hq
      exact lt_of_not_ge fun h => hq.not_ge ((hanti _ h).trans_eq (htime q))
    · filter_upwards [((hGc a).tendsto p).eventually
        (gt_mem_nhds (hlt _ _ _ ha (htime p)))] with q hq
      exact lt_of_not_ge fun h => hq.not_ge ((htime q).ge.trans (hanti _ h))
  refine ⟨proj, fun p => base p + time p • w, hbase.add (hcont.smul continuous_const),
    fun p => ⟨htime p, hproj p _⟩, fun y hy => ?_⟩
  obtain ⟨s, hs⟩ := hsplit y
  have hsG : G (base (proj y) + s • w) = c := by rw [← hs]; exact hy
  have : time (proj y) = s := by
    rcases lt_trichotomy (time (proj y)) s with h | h | h
    exacts [(hflat _ _ _ h (htime _) hsG).elim, h, (hflat _ _ _ h hsG (htime _)).elim]
  simp only [this, ← hs]

end FloerLinks.Lattice

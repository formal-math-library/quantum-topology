/-
Lemmas only: a potential rises from subsquare to subsquare over a face, the rank falling nowhere.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRank
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FaceBounds
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FaceSpread
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Climbing in a face

Let `h` be the imaginary part of the extension to a cube of a face, times minus the sign of the
face seen from the cube.  Let some function rise in a direction pointing into the face from each
of its points outside an open set where `h` is above `-1/2`, with `h` rising that way where it is at
most a half.  With a small weight and `h` cut off above it makes a potential, and in fine samplings
every subsquare of positive rank away from the open set has a neighbour of higher potential and no
lower rank (`FloerLinks.Lattice.IsCubeExtension.exists_climb`).  At the border of the face one
uses the nearest point of the border, so that the neighbour is in the face.
-/

noncomputable section

open Set Filter Topology Metric Grid.Cubical
open FloerLinks.Sampling (point tilt)
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {L : Layout} {c₀ : Vertex} {g : Space → ℂ} {G : ℝ × ℝ × ℝ → ℂ} {s : Square}
  {up : Bool}

/-- A direction in the plane of a square that leads out of it nowhere from a point. -/
def PointsInto (s : Square) (y u : ℝ × ℝ × ℝ) : Prop :=
  pointCoord s.plane u = 0 ∧ ∀ q, q ≠ s.plane →
    (pointCoord q y = normalCoord q s.base → 0 ≤ pointCoord q u) ∧
      (pointCoord q y = normalCoord q s.base + 1 → pointCoord q u ≤ 0)

/-- A point of a square is one whose coordinates are between those of the square. -/
theorem mem_carrier_of_pointCoord {y : ℝ × ℝ × ℝ} (h : ∀ q, if q = s.plane
    then pointCoord q y = normalCoord q s.base
    else (normalCoord q s.base : ℝ) ≤ pointCoord q y ∧
      pointCoord q y ≤ normalCoord q s.base + 1) : y ∈ s.carrier := by
  refine mem_carrier_iff.2 ⟨fun q => ?_, fun q => ?_⟩ <;> have h := h q
  all_goals
    obtain ⟨b, P⟩ := s
    cases P <;> cases q <;>
      simp [Square.cubeOn, normalCoord, Plane.normal] at h ⊢ <;>
      first | exact h | (rw [h]; norm_num)

/-- **Steps in every direction into the face.**  The nearest point of the border stands for the
centre of the cube of a subsquare, and for a linear map that rises in a direction into the face
from it some step to a neighbour rises at a third of the rate. -/
theorem exists_near_steps {M : ℕ} {f : Square} (hM : 1 < M) (hf : IsSubsquare M s f) (up : Bool) :
    ∃ y ∈ s.carrier, ‖point (M : ℝ)⁻¹ (f.cubeOn up) - y‖ ≤ (M : ℝ)⁻¹ ∧
      ∀ (D : ℝ × ℝ × ℝ →L[ℝ] ℝ) (u : ℝ × ℝ × ℝ) (c : ℝ), 0 < c → ‖u‖ ≤ 1 → PointsInto s y u →
        c ≤ D u → ∃ b, IsNextSubsquare M s b f ∧
          ‖point (M : ℝ)⁻¹ (b.cubeOn up) - point (M : ℝ)⁻¹ (f.cubeOn up)‖ ≤ (M : ℝ)⁻¹ ∧
          c / 3 * (M : ℝ)⁻¹ ≤
            D (point (M : ℝ)⁻¹ (b.cubeOn up) - point (M : ℝ)⁻¹ (f.cubeOn up)) := by
  have hM₀ : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM₀
  set p := point (M : ℝ)⁻¹ (f.cubeOn up)
  -- the nearest point of the border
  let π : Plane → ℝ := fun q =>
    if q = s.plane ∨ normalCoord q f.base = M * normalCoord q s.base then normalCoord q s.base
    else if normalCoord q f.base = M * normalCoord q s.base + M - 1 then normalCoord q s.base + 1
    else pointCoord q p
  set y : ℝ × ℝ × ℝ := ofCoord π
  have hyq : ∀ q, pointCoord q y = π q := fun q => pointCoord_ofCoord π q
  have hpc : ∀ q, pointCoord q p = if q = s.plane
      then ((((M : ℤ) * normalCoord q s.base - if up then 0 else 1 : ℤ) : ℝ) + 1 / 2) / M
      else ((normalCoord q f.base : ℝ) + 1 / 2) / M := pointCoord_centre_subsquare hf up
  have hyp : ∀ q, |pointCoord q p - π q| ≤ (M : ℝ)⁻¹ ∧
      (if q = s.plane then π q = normalCoord q s.base
        else (normalCoord q s.base : ℝ) ≤ π q ∧ π q ≤ normalCoord q s.base + 1) := fun q => by
    rw [hpc]
    by_cases hq : q = s.plane
    · rw [if_pos hq, if_pos hq]
      simp only [π, if_pos (Or.inl hq : q = s.plane ∨ _), and_true]
      rw [abs_le]
      cases up <;> push_cast <;> constructor <;>
        field_simp <;> norm_num <;> nlinarith
    · obtain ⟨k₁, k₂⟩ := hf.coord_mem hM₀ hq
      have k₁' : (M : ℝ) * normalCoord q s.base ≤ normalCoord q f.base := by exact_mod_cast k₁
      have k₂' : (normalCoord q f.base : ℝ) + 1 ≤ M * normalCoord q s.base + M := by
        exact_mod_cast k₂
      rw [if_neg hq, if_neg hq]
      simp only [π, hq, false_or]
      split_ifs with h₁ h₂
      · have h₁' : (normalCoord q f.base : ℝ) = M * normalCoord q s.base := by exact_mod_cast h₁
        refine ⟨?_, le_rfl, by linarith⟩
        rw [h₁', abs_le]
        constructor <;> field_simp <;> nlinarith
      · have h₂' : (normalCoord q f.base : ℝ) = M * normalCoord q s.base + M - 1 := by
          exact_mod_cast h₂
        refine ⟨?_, by linarith, le_rfl⟩
        rw [h₂', abs_le]
        constructor <;> field_simp <;> nlinarith
      · rw [hpc, if_neg hq, sub_self, abs_zero]
        refine ⟨by positivity, ?_, ?_⟩
        · rw [le_div_iff₀ hM']; linarith
        · rw [div_le_iff₀ hM']; linarith
  refine ⟨y, mem_carrier_of_pointCoord fun q => by rw [hyq]; exact (hyp q).2,
    norm_sub_le_iff_inBox.2 fun q => by rw [hyq]; exact (hyp q).1,
    fun D u c hc hu ⟨hu₀, hinto⟩ hrate => ?_⟩
  -- an axis in the face with a rate
  obtain ⟨r, hr, hrrate⟩ : ∃ r, r ≠ s.plane ∧ c / 3 ≤ pointCoord r u * D (axisUnit r) := by
    have hu' : u = pointCoord .yz u • axisUnit .yz + pointCoord .xz u • axisUnit .xz +
        pointCoord .xy u • axisUnit .xy := by
      obtain ⟨a, b, d⟩ := u
      simp [pointCoord, axisUnit, directionVec]
    have hsum : D u = pointCoord .yz u * D (axisUnit .yz) + pointCoord .xz u * D (axisUnit .xz) +
        pointCoord .xy u * D (axisUnit .xy) := by
      conv_lhs => rw [hu']
      simp only [map_add, map_smul, smul_eq_mul]
    by_contra hno
    push Not at hno
    have key : ∀ r, pointCoord r u * D (axisUnit r) < c / 3 := fun r => by
      by_cases hr : r = s.plane
      · rw [hr, hu₀, zero_mul]; positivity
      · exact hno r hr
    linarith [key .yz, key .xz, key .xy]
  obtain ⟨σ, hσ, hσin, hσrate⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ((σ = 1 → normalCoord r f.base + 1 < M * normalCoord r s.base + M) ∧
        (σ = -1 → (M : ℤ) * normalCoord r s.base < normalCoord r f.base)) ∧
      c / 3 ≤ (σ : ℝ) * D (axisUnit r) := by
    have hur : |pointCoord r u| ≤ 1 := by
      have := norm_sub_le_iff_inBox.1 (show ‖u - 0‖ ≤ 1 by simpa using hu) r
      cases r <;> simpa [pointCoord] using this
    obtain ⟨hb, hb'⟩ := hinto r hr
    obtain ⟨k₁, k₂⟩ := hf.coord_mem hM₀ hr
    rw [abs_le] at hur
    rcases lt_trichotomy (pointCoord r u) 0 with hneg | h0 | hpos
    · refine ⟨-1, .inr rfl, ⟨by norm_num, fun _ => ?_⟩, ?_⟩
      · by_contra hle
        refine absurd (hb ?_) (not_le.2 hneg)
        rw [hyq]
        simp only [π, hr, false_or, if_pos (le_antisymm (not_lt.1 hle) k₁)]
      · push_cast
        nlinarith
    · rw [h0, zero_mul] at hrrate
      linarith
    · refine ⟨1, .inl rfl, ⟨fun _ => ?_, by norm_num⟩, ?_⟩
      · by_contra hle
        refine absurd (hb' ?_) (not_le.2 hpos)
        rw [hyq]
        have hlast : normalCoord r f.base = M * normalCoord r s.base + M - 1 := by omega
        have hnfirst : ¬normalCoord r f.base = M * normalCoord r s.base := by omega
        simp only [π, hr, false_or, if_neg hnfirst, if_pos hlast]
      · push_cast
        nlinarith
  -- the neighbour
  obtain ⟨b, hb, hbn⟩ := exists_subsquare_of_coords (s := s) hM₀
    (fun q => if q = r then normalCoord q f.base + σ else normalCoord q f.base) fun q hq => by
      obtain ⟨k₁, k₂⟩ := hf.coord_mem hM₀ hq
      split_ifs with e
      · subst e
        rcases hσ with rfl | rfl
        · exact ⟨by omega, hσin.1 rfl⟩
        · have := hσin.2 rfl
          exact ⟨by omega, by omega⟩
      · exact ⟨k₁, k₂⟩
  have hnext : IsNextSubsquare M s b f := by
    refine isNextSubsquare_of_coords hM₀ hb hf hr ?_ fun q hq hq' => ?_
    · rw [hbn r hr, if_pos rfl]
      omega
    · rw [hbn q hq', if_neg hq]
  set x := point (M : ℝ)⁻¹ (b.cubeOn up)
  have hx : x = p + ((σ : ℝ) / M) • axisUnit r := by
    refine (eq_add_smul_axisUnit (x := p) (r := r) fun q hq => ?_).trans ?_
    · rw [pointCoord_centre_subsquare hb, hpc]
      by_cases hq' : q = s.plane
      · simp only [if_pos hq']
      · rw [if_neg hq', if_neg hq', hbn q hq', if_neg hq]
    · congr 2
      rw [pointCoord_centre_subsquare hb, hpc, if_neg hr, if_neg hr, hbn r hr, if_pos rfl]
      push_cast
      ring
  refine ⟨b, hnext, norm_sub_rev x p ▸ hnext.norm_centre_sub_le up, ?_⟩
  change c / 3 * (M : ℝ)⁻¹ ≤ D (x - p)
  rw [hx, add_sub_cancel_left, map_smul, smul_eq_mul, div_eq_mul_inv (σ : ℝ), mul_right_comm]
  exact mul_le_mul_of_nonneg_right hσrate (inv_nonneg.2 hM'.le)

/-- Steps near a square change a smooth function by its differential there, uniformly. -/
theorem exists_forall_abs_sub_sub_le (s : Square) {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ y ∈ s.carrier, ∀ p x, ‖p - y‖ ≤ η → ‖x - p‖ ≤ η →
      |φ x - φ p - fderiv ℝ φ y (x - p)| ≤ ε * ‖x - p‖ := by
  obtain ⟨η₁, hη₁, hD⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_carrier s).cthickening (r := 1) |>.uniformContinuousOn_of_continuous
      (hφ.continuous_fderiv (by simp)).continuousOn) ε hε
  refine ⟨min η₁ 1 / 3, div_pos (lt_min hη₁ one_pos) three_pos, fun y hy p x hp hx => ?_⟩
  have hyK : y ∈ cthickening 1 s.carrier := self_subset_cthickening _ hy
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fderiv ℝ φ)
    (s := closedBall p (min η₁ 1 / 3))
    (fun z _ => ((hφ.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => ?_) (convex_closedBall _ _) (mem_closedBall_self ?_)
    (by rwa [mem_closedBall, dist_eq_norm])
  · have hzy : dist z y ≤ 2 * (min η₁ 1 / 3) := by
      refine (dist_triangle z p y).trans ?_
      rw [dist_eq_norm p y]
      linarith [mem_closedBall.1 hz]
    have h₁ := min_le_left η₁ 1
    have h₂ := min_le_right η₁ 1
    have hpos := lt_min hη₁ one_pos
    have := hD z (mem_cthickening_of_dist_le z y 1 _ hy (by linarith)) y hyK (by linarith)
    rw [dist_eq_norm] at this
    exact this.le
  · positivity

/-- On a compact part of a square a function rises at a uniform rate into the square, if it rises
at each point. -/
theorem exists_rate {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {Y : Set (ℝ × ℝ × ℝ)}
    (hY : IsCompact Y) (h : ∀ y ∈ Y, ∃ u, PointsInto s y u ∧ 0 < fderiv ℝ φ y u) :
    ∃ c > 0, ∀ y ∈ Y, ∃ u, ‖u‖ ≤ 1 ∧ PointsInto s y u ∧ c ≤ fderiv ℝ φ y u := by
  refine hY.induction_on
    (p := fun T => ∃ c > 0, ∀ y ∈ T, ∃ u, ‖u‖ ≤ 1 ∧ PointsInto s y u ∧ c ≤ fderiv ℝ φ y u)
    ⟨1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
    (fun T T' hT ⟨c, hc, h'⟩ => ⟨c, hc, fun y hy => h' y (hT hy)⟩)
    (fun T T' ⟨c, hc, h₁⟩ ⟨c', hc', h₂⟩ => ⟨min c c', lt_min hc hc', fun y hy => ?_⟩)
    fun y₀ hy₀ => ?_
  · rcases hy with hy | hy
    · obtain ⟨u, hu, hin, hr⟩ := h₁ y hy
      exact ⟨u, hu, hin, (min_le_left _ _).trans hr⟩
    · obtain ⟨u, hu, hin, hr⟩ := h₂ y hy
      exact ⟨u, hu, hin, (min_le_right _ _).trans hr⟩
  obtain ⟨u₀, ⟨hplane, hin⟩, hpos⟩ := h y₀ hy₀
  have hne : u₀ ≠ 0 := fun e => by simp [e] at hpos
  set u := ‖u₀‖⁻¹ • u₀ with hu
  have hn : 0 < ‖u₀‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
  have hupos : 0 < fderiv ℝ φ y₀ u := by rw [hu, map_smul, smul_eq_mul]; positivity
  have hcoord : ∀ q, pointCoord q u = ‖u₀‖⁻¹ * pointCoord q u₀ := fun q => by cases q <;> rfl
  -- near it no new border is met, and the rate halves at most
  have h₁ : ∀ q, ∀ b : ℝ, ∀ᶠ y in 𝓝 y₀, pointCoord q y = b → pointCoord q y₀ = b := fun q b => by
    by_cases e : pointCoord q y₀ = b
    · exact Eventually.of_forall fun _ _ => e
    · filter_upwards [(contDiff_pointCoord q).continuous.continuousAt.eventually_ne e] with y hy hyb
        using absurd hyb hy
  have h₂ : ∀ᶠ y in 𝓝 y₀, fderiv ℝ φ y₀ u / 2 < fderiv ℝ φ y u :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.eventually
      (lt_mem_nhds (half_lt_self hupos))
  have h₁' : ∀ᶠ y in 𝓝 y₀, ∀ q, (pointCoord q y = (normalCoord q s.base : ℝ) →
      pointCoord q y₀ = normalCoord q s.base) ∧
        (pointCoord q y = (normalCoord q s.base : ℝ) + 1 →
          pointCoord q y₀ = normalCoord q s.base + 1) := by
    filter_upwards [(h₁ .yz (normalCoord .yz s.base)).and (h₁ .yz (normalCoord .yz s.base + 1)),
      (h₁ .xz (normalCoord .xz s.base)).and (h₁ .xz (normalCoord .xz s.base + 1)),
      (h₁ .xy (normalCoord .xy s.base)).and (h₁ .xy (normalCoord .xy s.base + 1))]
      with y a b d q
    cases q
    exacts [d, b, a]
  have hall := h₁'.and h₂
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hall, fderiv ℝ φ y₀ u / 2, half_pos hupos,
    fun y ⟨hb, hy⟩ => ⟨u, ?_, ⟨?_, fun q hq => ⟨fun e => ?_, fun e => ?_⟩⟩, hy.le⟩⟩
  · rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · rw [hcoord, hplane, mul_zero]
  · rw [hcoord]
    exact mul_nonneg hn.le ((hin q hq).1 ((hb q).1 e))
  · rw [hcoord]
    exact mul_nonpos_of_nonneg_of_nonpos hn.le ((hin q hq).2 ((hb q).2 e))

/-- Near a square on which a continuous map has positive real part where it is real, it has
where it is nearly real. -/
theorem exists_re_pos_near (s : Square) {G : ℝ × ℝ × ℝ → ℂ} (hG : Continuous G)
    (hre : ∀ y ∈ s.carrier, (G y).im = 0 → 0 < (G y).re) :
    ∃ δ > 0, δ ≤ 1 / 4 ∧ ∃ η > 0,
      ∀ x, ∀ y ∈ s.carrier, ‖x - y‖ ≤ η → |(G x).im| ≤ δ → 0 < (G x).re := by
  have hopen : ∀ d : ℝ, IsOpen {x | 0 < (G x).re ∨ d < |(G x).im|} := fun d =>
    (isOpen_lt continuous_const (Complex.continuous_re.comp hG)).union
      (isOpen_lt continuous_const (Complex.continuous_im.comp hG).abs)
  obtain ⟨d, hd⟩ := (isCompact_carrier s).elim_finite_subcover
    (fun n : ℕ => {x | 0 < (G x).re ∨ ((n : ℝ) + 4)⁻¹ < |(G x).im|}) (fun n => hopen _)
    fun y hy => by
      rcases eq_or_ne (G y).im 0 with h0 | h0
      · exact mem_iUnion.2 ⟨0, Or.inl (hre y hy h0)⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt (|(G y).im|⁻¹)
        exact mem_iUnion.2 ⟨n, Or.inr ((inv_lt_comm₀ (abs_pos.2 h0) (by positivity)).1
          (by linarith))⟩
  have hsub : s.carrier ⊆ {x | 0 < (G x).re ∨ ((d.sup id : ℕ) + 4 : ℝ)⁻¹ < |(G x).im|} :=
    fun y hy => by
      obtain ⟨m, hm, h'⟩ := mem_iUnion₂.1 (hd hy)
      refine h'.imp_right fun h' => lt_of_le_of_lt ?_ h'
      gcongr
      exact_mod_cast Finset.le_sup (f := id) hm
  obtain ⟨η, hη, hcth⟩ := (isCompact_carrier s).exists_cthickening_subset_open (hopen _) hsub
  refine ⟨((d.sup id : ℕ) + 4 : ℝ)⁻¹, by positivity, ?_, η, hη, fun x y hy hxy hv =>
    (hcth (mem_cthickening_of_dist_le x y η _ hy (by rwa [dist_eq_norm]))).resolve_right
      (not_lt.2 hv)⟩
  rw [one_div]
  gcongr
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (d.sup id : ℕ))]

/-- Where the value against the sign of a face is positive the copy shows that sign. -/
theorem sheetAbove_eq_of_pos {M : ℕ} {l : ℝ × (Fin 3 → ℝ)} {c : Vertex}
    (h : 0 < -L.sideFactor s up * sheetValue N M g l c) :
    sheetAbove N M g l c = (L.neg s == up) := by
  rw [sheetAbove]
  simp only [Layout.sideFactor] at h
  by_cases hn : L.neg s = up
  · rw [if_pos hn] at h
    simp only [hn, beq_self_eq_true, decide_eq_true_eq]
    linarith
  · rw [if_neg hn] at h
    simp only [beq_false_of_ne hn, decide_eq_false_iff_not, not_lt]
    linarith

/-- Where the copy shows the sign of a face the value against that sign is not negative. -/
theorem nonneg_of_sheetAbove_eq {M : ℕ} {l : ℝ × (Fin 3 → ℝ)} {c : Vertex}
    (h : sheetAbove N M g l c = (L.neg s == up)) :
    0 ≤ -L.sideFactor s up * sheetValue N M g l c := by
  rw [sheetAbove] at h
  simp only [Layout.sideFactor]
  by_cases hn : L.neg s = up
  · simp only [hn, beq_self_eq_true, decide_eq_true_eq] at h
    simp only [if_pos hn]
    linarith
  · simp only [beq_false_of_ne hn, decide_eq_false_iff_not, not_lt] at h
    simp only [if_neg hn]
    linarith

/-- The identity up to a quarter, levelled off to a constant from three eighths on. -/
def levelOff (t : ℝ) : ℝ := t + Real.smoothTransition (8 * t - 2) * (1 / 2 - t)

/-- Up to a quarter the levelled identity is the identity. -/
theorem levelOff_of_le {t : ℝ} (h : t ≤ 1 / 4) : levelOff t = t := by
  rw [levelOff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- From three eighths on it is constant. -/
theorem levelOff_of_ge {t : ℝ} (h : 3 / 8 ≤ t) : levelOff t = 1 / 2 := by
  rw [levelOff, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The levelled identity is smooth. -/
theorem contDiff_levelOff : ContDiff ℝ ∞ levelOff :=
  contDiff_id.add (((Real.smoothTransition.contDiff).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_const.sub contDiff_id))

/-- The levelled identity is monotone. -/
theorem monotone_levelOff : Monotone levelOff := fun a b hab => by
  rcases le_total (3 / 8 : ℝ) a with ha | ha
  · rw [levelOff_of_ge ha, levelOff_of_ge (ha.trans hab)]
  have h₁ := Real.smoothTransition.le_one (8 * a - 2)
  rcases le_total b (1 / 2 : ℝ) with hb | hb
  · have h₂ : Real.smoothTransition (8 * a - 2) ≤ Real.smoothTransition (8 * b - 2) :=
      Real.smoothTransition.monotone (by linarith)
    have := Real.smoothTransition.le_one (8 * b - 2)
    unfold levelOff
    nlinarith
  · rw [levelOff_of_ge (t := b) (by linarith)]
    unfold levelOff
    nlinarith

/-- **The climb in a face.**  If from the points of a face off `O` a function rises into the face,
with minus the sign of the face times the imaginary part rising too where it is small, then some
potential rises in fine samplings from every subsquare of positive rank to a neighbour of no lower
rank, unless it is near `O`. -/
theorem IsCubeExtension.exists_climb (hG : IsCubeExtension N g (s.cubeOn up) G)
    (hs : L.IsFaceOf c₀ s up) (hother : ¬SameRegion L.sheets c₀ (s.cubeOn !up))
    (hre : ∀ y ∈ s.carrier, (G y).im = 0 → 0 < (G y).re) {w : ℝ × ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hI : ∀ y ∈ s.carrier, y ∉ O → -(1 / 2) ≤ -(L.sideFactor s up * (G y).im) →
      ∃ u, PointsInto s y u ∧ 0 < fderiv ℝ w y u ∧
        (|(G y).im| ≤ 1 / 2 → 0 < -(L.sideFactor s up * fderiv ℝ (fun z => (G z).im) y u))) :
    ∃ V : ℝ × ℝ × ℝ → ℝ, HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ c₁, SameRegion L.sheets c₀ (coarseCube M c₁) → ∀ f, IsSubsquare M s f →
        0 < (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f →
        (∃ y ∈ s.carrier ∩ O, ‖point (M : ℝ)⁻¹ (f.cubeOn up) - y‖ ≤ (M : ℝ)⁻¹) ∨
        ∃ b, IsNextSubsquare M s b f ∧
          (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f ≤
            (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ b ∧
          V (point (M : ℝ)⁻¹ (f.cubeOn up)) < V (point (M : ℝ)⁻¹ (b.cubeOn up)) := by
  set k := L.sideFactor s up
  have hk : |k| = 1 := L.abs_sideFactor s up
  set h : ℝ × ℝ × ℝ → ℝ := fun z => -(k * (G z).im) with hh
  have him : ContDiff ℝ ∞ fun z => (G z).im := Complex.imCLM.contDiff.comp hG.contDiff
  have hsm : ContDiff ℝ ∞ h := (contDiff_const.mul him).neg
  have hdh : ∀ y u, fderiv ℝ h y u = -(k * fderiv ℝ (fun z => (G z).im) y u) := fun y u => by
    rw [((((him.differentiable (by simp)) y).hasFDerivAt.const_mul k).fun_neg).fderiv]
    rfl
  have habs : ∀ z, |(G z).im| = |h z| := fun z => by rw [hh, abs_neg, abs_mul, hk, one_mul]
  -- small values near the face keep the real part positive
  obtain ⟨δ', hδ', hδ'', η₀, hη₀, hpos⟩ := exists_re_pos_near s hG.contDiff.continuous hre
  -- the rates
  set Y := (s.carrier ∩ {y | -δ' ≤ h y}) \ O
  have hY : IsCompact Y :=
    ((isCompact_carrier s).inter_right (isClosed_le continuous_const hsm.continuous)).diff hO
  have hI' : ∀ y ∈ Y, ∃ u, PointsInto s y u ∧ 0 < fderiv ℝ w y u ∧
      (|h y| ≤ 1 / 2 → 0 < fderiv ℝ h y u) := fun y ⟨⟨hy, hy'⟩, hyO⟩ => by
    simp only [hdh]
    obtain ⟨u, hu, hwu, hstrict⟩ := hI y hy hyO
      (show -(1 / 2) ≤ h y from le_trans (by linarith) hy')
    exact ⟨u, hu, hwu, fun e => hstrict ((habs y).trans_le e)⟩
  obtain ⟨c, hc, hrate⟩ := exists_rate (s := s) (φ := h) hsm
    (hY.inter_right (isClosed_le hsm.continuous.abs continuous_const) : IsCompact
      (Y ∩ {y | |h y| ≤ δ' / 2}))
    fun y ⟨hy, hy'⟩ => by
      obtain ⟨u, hu, -, hpos⟩ := hI' y hy
      exact ⟨u, hu, hpos (le_trans hy' (by linarith))⟩
  obtain ⟨C, hC⟩ := (isCompact_carrier s).exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  set C' := max C 0 + 1
  have hC'₀ : 0 < C' := by positivity
  have hC' : ∀ y ∈ s.carrier, ‖fderiv ℝ w y‖ + 1 ≤ C' := fun y hy => by
    linarith [hC y hy, le_max_left C 0]
  set ε := c / (12 * C')
  have hε : 0 < ε := by positivity
  set V : ℝ × ℝ × ℝ → ℝ := fun z => levelOff (h z) + ε * w z
  have hVs : ContDiff ℝ ∞ V := (contDiff_levelOff.comp hsm).add (contDiff_const.mul hw)
  obtain ⟨c', hc', hrate'⟩ := exists_rate (s := s) (φ := V) hVs hY fun y hy => by
    obtain ⟨u, hu, hwu, hpos⟩ := hI' y hy
    refine ⟨u, hu, ?_⟩
    have hd : HasFDerivAt V (deriv levelOff (h y) • fderiv ℝ h y + ε • fderiv ℝ w y) y :=
      (((contDiff_levelOff.differentiable (by simp)) (h y)).hasDerivAt.comp_hasFDerivAt y
        ((hsm.differentiable (by simp)) y).hasFDerivAt).fun_add
        (((hw.differentiable (by simp)) y).hasFDerivAt.const_mul ε)
    rw [hd.fderiv]
    change 0 < deriv levelOff (h y) * fderiv ℝ h y u + ε * fderiv ℝ w y u
    refine add_pos_of_nonneg_of_pos ?_ (mul_pos hε hwu)
    rcases le_or_gt |h y| (1 / 2) with h2 | h2
    · exact mul_nonneg monotone_levelOff.deriv_nonneg (hpos h2).le
    · have hgt : 3 / 8 < h y := by
        have : -δ' ≤ h y := hy.1.2
        rcases lt_abs.1 h2 with h' | h' <;> linarith
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 / 2 : ℝ))
        ((eventually_ge_nhds hgt).mono fun t => levelOff_of_ge), deriv_const, zero_mul]
  obtain ⟨η₁, hη₁, hstep₁⟩ := exists_forall_abs_sub_sub_le s hsm
    (show (0 : ℝ) < c / 6 by positivity)
  obtain ⟨η₂, hη₂, hstep₂⟩ := exists_forall_abs_sub_sub_le s hw one_pos
  obtain ⟨η₃, hη₃, hstep₃⟩ := exists_forall_abs_sub_sub_le s hVs
    (show (0 : ℝ) < c' / 6 by positivity)
  obtain ⟨η₄, hη₄, hmod⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_carrier s).cthickening (r := 1) |>.uniformContinuousOn_of_continuous
      hsm.continuous.continuousOn) (δ' / 8) (by positivity)
  obtain ⟨r₀, hr₀⟩ := ((isCompact_carrier s).cthickening (r := 1)).isBounded.exists_norm_le
  set η := min (min (min η₁ η₂) (min η₃ η₀)) (min η₄ 1) / 3 with hηdef
  have hη : 0 < η := div_pos (lt_min (lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₀))
    (lt_min hη₄ one_pos)) three_pos
  refine ⟨V, (holdsForFineSamplings_bounds N L c₀ g r₀ (show (0 : ℝ) < δ' / 4 by positivity)
    (show (0 : ℝ) < c / 24 by positivity) hη 0).mono
    fun M R δ l ⟨hR, hδ₀, hδ, hl, hmesh, _, hgood⟩ c₁ hc₁ f hf hfr => ?_⟩
  have hM := hgood.pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hi : 0 < (M : ℝ)⁻¹ := inv_pos.2 hM'
  have e : ∀ a, min (min (min η₁ η₂) (min η₃ η₀)) (min η₄ 1) ≤ a → 3 * (M : ℝ)⁻¹ ≤ a :=
    fun a ha => by linarith
  have e₁ : 3 * (M : ℝ)⁻¹ ≤ η₁ := e _ (by simp)
  have e₂ : 3 * (M : ℝ)⁻¹ ≤ η₂ := e _ (by simp)
  have e₃ : 3 * (M : ℝ)⁻¹ ≤ η₃ := e _ (by simp)
  have e₀ : 3 * (M : ℝ)⁻¹ ≤ η₀ := e _ (by simp)
  have e₄ : 3 * (M : ℝ)⁻¹ ≤ η₄ := e _ (by simp)
  have e₅ : 3 * (M : ℝ)⁻¹ ≤ 1 := e _ (by simp)
  have hM1 : 1 < M := by
    by_contra h1
    obtain rfl : M = 1 := by omega
    norm_num at e₅
  obtain ⟨y, hy, hpy, hsteps⟩ := exists_near_steps hM1 hf up
  by_cases hyO : y ∈ O
  · exact .inl ⟨y, ⟨hy, hyO⟩, hpy⟩
  -- values and ranks of the subsquares near the point
  set pt : Square → ℝ × ℝ × ℝ := fun a => point (M : ℝ)⁻¹ (a.cubeOn up)
  set val : Square → ℝ := fun a => h (pt a) + -k * tilt l (pt a)
  have hat : ∀ a, IsSubsquare M s a → ‖pt a - y‖ ≤ 2 * (M : ℝ)⁻¹ →
      -k * sheetValue N M g l (a.cubeOn up) = val a ∧
        |sheetValue N M g l (a.cubeOn up)| = |val a| ∧
        |h (pt a) - h y| < δ' / 8 ∧ |val a - h (pt a)| ≤ δ / 8 ∧
        (|h (pt a)| ≤ δ' → a.cubeOn up ∉ slabCubes N M L c₀ g R δ l → δ ≤ |val a|) ∧
        (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ a =
          colourRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) (L.neg s == up)
            (a.cubeOn up) := fun a ha hay => by
    have hin : pt a ∈ cthickening 1 s.carrier :=
      mem_cthickening_of_dist_le _ y 1 _ hy (by rw [dist_eq_norm]; linarith)
    have hRa : ‖pt a‖ ≤ R := (hr₀ _ hin).trans hR
    have hv : -k * sheetValue N M g l (a.cubeOn up) = val a := by
      rw [sheetValue, hG.apply_centre hM ha]
      change -k * ((G (pt a)).im + tilt l (pt a)) = -(k * (G (pt a)).im) + -k * tilt l (pt a)
      ring
    have habsv : |sheetValue N M g l (a.cubeOn up)| = |val a| := by
      rw [← hv, abs_mul, abs_neg, hk, one_mul]
    refine ⟨hv, habsv, ?_, ?_, fun hsmall hns => ?_, ?_⟩
    · have := hmod _ hin _ (self_subset_cthickening _ hy) (by rw [dist_eq_norm]; linarith)
      rwa [Real.dist_eq] at this
    · simp only [val, add_sub_cancel_left]
      rw [abs_mul, abs_neg, hk, one_mul]
      exact hgood.tilt_le _ hRa
    · by_contra hlt
      refine hns ((mem_slabCubes hM).2 ⟨?_, hRa, habsv ▸ not_le.1 hlt, ?_⟩)
      · rw [ha.coarseCube_cubeOn hM]
        exact hs.2
      · rw [hG.apply_centre hM ha]
        exact hpos _ y hy (hay.trans (by linarith)) ((habs _).trans_le hsmall)
    · rw [Layout.splitRank_eq (up := up) ((Layout.sameRegion_refined_iff hM).2
        (hc₁.symm.trans (ha.coarseCube_cubeOn hM up ▸ hs.2))) fun h => hother (by
          have := hc₁.trans ((Layout.sameRegion_refined_iff hM).1 h)
          rwa [ha.coarseCube_cubeOn hM] at this), (Layout.refined_keep hM ha).1]
  have hrank2 : ∀ a, IsSubsquare M s a → ‖pt a - y‖ ≤ 2 * (M : ℝ)⁻¹ → δ ≤ val a →
      ∀ f', (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f' ≤
        (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ a :=
    fun a ha hay hva f' => by
    obtain ⟨hv, habsv, -, -, -, hr⟩ := hat a ha hay
    have hns : a.cubeOn up ∉ slabCubes N M L c₀ g R δ l := fun hsl => by
      have := ((mem_slabCubes hM).1 hsl).2.2.1
      rw [habsv] at this
      linarith [le_abs_self (val a)]
    refine le_trans ?_ (le_of_eq (b := _) ?_ : (2 : ℕ) ≤ _)
    · simp only [Layout.splitRank, colourRank]
      split_ifs <;> omega
    rw [hr, colourRank, if_neg hns, if_pos (sheetAbove_eq_of_pos (hδ₀.trans_le (hva.trans_eq
      hv.symm)))]
  obtain ⟨hfv, hfabs, hfy, hfval, hfsmall, hfrank⟩ := hat f hf (by linarith [hpy])
  -- the value of one of positive rank is above minus the threshold
  have hflow : -δ < val f ∧ (f.cubeOn up ∉ slabCubes N M L c₀ g R δ l → 0 ≤ val f) := by
    rw [hfrank, colourRank] at hfr
    by_cases hsl : f.cubeOn up ∈ slabCubes N M L c₀ g R δ l
    · have := ((mem_slabCubes hM).1 hsl).2.2.1
      rw [hfabs] at this
      exact ⟨(abs_lt.1 this).1, fun h => absurd hsl h⟩
    suffices 0 ≤ val f from ⟨by linarith, fun _ => this⟩
    rw [if_neg hsl] at hfr
    rw [← hfv]
    exact nonneg_of_sheetAbove_eq (by_contra fun h' => by rw [if_neg h'] at hfr; omega)
  obtain ⟨hfy₁, hfy₂⟩ := abs_lt.1 hfy
  obtain ⟨hfval₁, hfval₂⟩ := abs_le.1 hfval
  have hylo : -(δ' / 2) < h y := by linarith [hflow.1]
  have hyY : y ∈ Y := ⟨⟨hy, show -δ' ≤ h y by linarith⟩, hyO⟩
  have hnear : ∀ x, ‖x - pt f‖ ≤ (M : ℝ)⁻¹ → ‖x - y‖ ≤ 2 * (M : ℝ)⁻¹ := fun x hx => by
    have := norm_sub_le_norm_sub_add_norm_sub x (pt f) y
    linarith
  by_cases hsmall : |h y| ≤ δ' / 2
  · -- near the rim the values rise
    obtain ⟨u, hu, hin, hru⟩ := hrate y ⟨hyY, hsmall⟩
    obtain ⟨b, hbf, hd, hlin⟩ := hsteps (fderiv ℝ h y) u c hc hu hin hru
    have hby := hnear _ hd
    obtain ⟨-, hbabs, hby', -, hbsmall, hbrank⟩ := hat b hbf.isSubsquare.1 hby
    have h₁ := (hstep₁ y hy (pt f) (pt b) (hpy.trans (by linarith)) (hd.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ c / 6 by positivity))
    have h₂ : |tilt l (pt b) - tilt l (pt f)| ≤ c / 24 * (3 * (M : ℝ)⁻¹) := by
      rw [Sampling.tilt_sub, Sampling.tiltDeriv_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
        (c / 24 * (M : ℝ)⁻¹) fun m _ => ?_).trans (by simp; linarith))
      rw [abs_mul]
      refine mul_le_mul (hl m) ?_ (abs_nonneg _) (by positivity)
      refine le_trans ?_ hd
      fin_cases m <;> simp [Sampling.coords, Prod.norm_def, pt]
    have h₂' : |-k * (tilt l (pt b) - tilt l (pt f))| ≤ c / 24 * (3 * (M : ℝ)⁻¹) := by
      rwa [abs_mul, abs_neg, hk, one_mul]
    obtain ⟨h₁l, h₁u⟩ := abs_le.1 h₁
    obtain ⟨h₂l, h₂u⟩ := abs_le.1 h₂'
    have hcM : 0 < c * (M : ℝ)⁻¹ := mul_pos hc hi
    have hvlt : val f < val b := by simp only [val]; linarith
    refine .inr ⟨b, hbf, ?_, ?_⟩
    · by_cases hbs : b.cubeOn up ∈ slabCubes N M L c₀ g R δ l
      · rw [hfrank, hbrank, colourRank, colourRank, if_pos hbs]
        by_cases hfs : f.cubeOn up ∈ slabCubes N M L c₀ g R δ l
        · rw [if_pos hfs]
        · exfalso
          have hfv' := hfsmall (by linarith [abs_sub_abs_le_abs_sub (h (pt f)) (h y)]) hfs
          rw [abs_of_nonneg (hflow.2 hfs)] at hfv'
          have hbv := ((mem_slabCubes hM).1 hbs).2.2.1
          rw [hbabs] at hbv
          linarith [le_abs_self (val b)]
      · refine hrank2 b hbf.isSubsquare.1 hby ?_ f
        have hbv := hbsmall (by linarith [abs_sub_abs_le_abs_sub (h (pt b)) (h y)]) hbs
        rcases le_abs.1 hbv with h' | h' <;> linarith [hflow.1]
    · have hwD : |fderiv ℝ w y (pt b - pt f)| ≤ ‖fderiv ℝ w y‖ * (M : ℝ)⁻¹ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ w y).le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
      have h₃ := (hstep₂ y hy (pt f) (pt b) (hpy.trans (by linarith))
          (hd.trans (by linarith))).trans
        (mul_le_mul_of_nonneg_left hd zero_le_one)
      have h₄ : -(C' * (M : ℝ)⁻¹) ≤ w (pt b) - w (pt f) := by
        have hCy := mul_le_mul_of_nonneg_right (hC' y hy) hi.le
        rw [add_mul] at hCy
        linarith [(abs_le.1 h₃).1, (abs_le.1 hwD).1]
      have h₅ : -(c / 12 * (M : ℝ)⁻¹) ≤ ε * (w (pt b) - w (pt f)) := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₄ hε.le)
        simp only [ε]
        field_simp
      change levelOff (h (pt f)) + ε * w (pt f) < levelOff (h (pt b)) + ε * w (pt b)
      rw [levelOff_of_le (by linarith [(abs_lt.1 hfy).2, le_abs_self (h y)]),
        levelOff_of_le (by linarith [(abs_lt.1 hby').2, le_abs_self (h y)])]
      linarith
  · -- away from it both ranks are the highest
    have hhy : δ' / 2 < h y := by
      rcases lt_abs.1 (not_le.1 hsmall) with h' | h' <;> linarith
    obtain ⟨u, hu, hin, hru⟩ := hrate' y hyY
    obtain ⟨b, hbf, hd, hlin⟩ := hsteps (fderiv ℝ V y) u c' hc' hu hin hru
    have hby := hnear _ hd
    obtain ⟨-, -, hby', hbval, -, -⟩ := hat b hbf.isSubsquare.1 hby
    refine .inr ⟨b, hbf, hrank2 b hbf.isSubsquare.1 hby
      (by linarith [(abs_lt.1 hby').1, (abs_le.1 hbval).1]) f, ?_⟩
    have h₁ := (hstep₃ y hy (pt f) (pt b) (hpy.trans (by linarith)) (hd.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ c' / 6 by positivity))
    have hcM : 0 < c' * (M : ℝ)⁻¹ := mul_pos hc' hi
    change V (pt f) < V (pt b)
    linarith [(abs_le.1 h₁).1]

end FloerLinks.Lattice

end

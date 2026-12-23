/-
Lemmas only: the retraction of the collar of a region between finitely many sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Invariance
import Canon.Lemmas.FloerLinks.Detection.Collar.Retraction
import Canon.Lemmas.FloerLinks.Detection.Collar.Value

/-!
# The retraction of the collar of a region

Far from finitely many sheets the field against the directions vanishes and the smoothed indicator
is one.  The inner cells within growing balls exhaust the region between the sheets, so the collar
flows give a retraction of it: the identity from the level `c₀` on, and below the level `b` a
projection along the field to one level, submersive on the levels.

## Main results

* `FloerLinks.Lattice.exists_radius`: far from the sheets.
* `FloerLinks.Lattice.exists_regionRetraction`: the retraction.
-/

open Grid.Cubical Finset
open scoped ContDiff Topology

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {κ : ℝ}

/-- Where no vertex near the point reaches a sheet, the field vanishes and the value is one. -/
theorem far_from_sheets {p : ℝ × ℝ × ℝ}
    (h : ∀ v o q, IsNear v p → ¬IsExposed sheets v o q) :
    collarField sheets p = 0 ∧ cellValue sheets κ p = 1 := by
  constructor
  · rw [collarField, mixedField, neg_eq_zero]
    refine sum_eq_zero fun a _ => ?_
    by_cases h0 : vertexWeight (octantCube (upperCorner p) a) p = 0
    · simp [h0]
    have hw := isNear_of_vertexWeight_ne_zero h0
    have hz : directionAt sheets (cubesAt p) (octantCube (upperCorner p) a) = 0 := by
      rw [directionAt]
      split_ifs with hh
      · obtain ⟨o, -, hd⟩ := hh.choose_spec
        have : ∀ q, hh.choose q = 0 := fun q => (hd.1 q).2 fun o' _ => h _ _ _ hw
        simp [directionVec, this]
      · rfl
    rw [hz, smul_zero]
  · have huniv : sector sheets (nearestVertex p) (nearOctant p) = univ := by
      refine eq_univ_of_forall fun a => mem_sector.2 ?_
      have step : ∀ (b : Octant) q, SameSector sheets (nearestVertex p) (nearOctant p) b →
          SameSector sheets (nearestVertex p) (nearOctant p) (b.flip q) :=
        fun b q hb => hb.trans (SameSector.flip (h _ _ _ (isNear_nearestVertex p)))
      have move : ∀ (b : Octant) q (s : Bool), SameSector sheets (nearestVertex p)
          (nearOctant p) b →
          ∃ b', SameSector sheets (nearestVertex p) (nearOctant p) b' ∧ b'.side q = s ∧
            ∀ r, r ≠ q → b'.side r = b.side r := fun b q s hb => by
        by_cases e : b.side q = s
        · exact ⟨b, hb, e, fun _ _ => rfl⟩
        · refine ⟨b.flip q, step b q hb, ?_, fun r hr => b.side_flip_of_ne hr⟩
          rw [Octant.side_flip_self]
          exact Bool.eq_not.2 (Ne.symm e) |>.symm
      obtain ⟨b₁, h₁, e₁, -⟩ := move _ .yz (a.side .yz) .refl
      obtain ⟨b₂, h₂, e₂, k₂⟩ := move b₁ .xz (a.side .xz) h₁
      obtain ⟨b₃, h₃, e₃, k₃⟩ := move b₂ .xy (a.side .xy) h₂
      have : b₃ = a := Octant.ext_side fun r => by
        cases r
        exacts [e₃, (k₃ _ (by decide)).trans e₂,
          ((k₃ _ (by decide)).trans (k₂ _ (by decide))).trans e₁]
      exact this ▸ h₃
    rw [cellValue, sectorFun, huniv, sum_octantWeight]

/-- **Far from finitely many sheets** no vertex reaches one. -/
theorem exists_radius (hfin : sheets.Finite) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ p : ℝ × ℝ × ℝ, ρ < ‖p‖ →
      ∀ v o q, IsNear v p → ¬IsExposed sheets v o q := by
  obtain ⟨B, hB⟩ := (hfin.image fun s : Square =>
    ‖((s.base.x : ℝ), (s.base.y : ℝ), (s.base.z : ℝ))‖).bddAbove
  refine ⟨max B 0 + 2, by positivity, fun p hp v o q hv he => ?_⟩
  have hs : ‖(((octantFace v o q).base.x : ℝ), ((octantFace v o q).base.y : ℝ),
      ((octantFace v o q).base.z : ℝ))‖ ≤ B := hB ⟨_, he, rfl⟩
  have hle : ∀ r, |pointCoord r p| ≤ max B 0 + 2 := fun r => by
    have h₁ : ((normalCoord r v : ℝ) - (normalCoord r (octantFace v o q).base : ℝ)) ∈
        Set.Icc (0 : ℝ) 1 := by
      obtain ⟨a, b, c⟩ := o
      cases q <;> cases r <;> cases a <;> cases b <;> cases c <;>
        simp [octantFace, normalCoord]
    have h₂ : |(normalCoord r (octantFace v o q).base : ℝ)| ≤ B := by
      refine le_trans ?_ hs
      refine le_trans (le_of_eq ?_) (abs_pointCoord_le r _)
      cases r <;> rfl
    obtain ⟨h₃, h₄⟩ := abs_lt.1 (hv r)
    obtain ⟨h₅, h₆⟩ := abs_le.1 h₂
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, le_max_left B 0]
  refine absurd hp (not_lt.2 ?_)
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨hle .yz, hle .xz, hle .xy⟩

/-- **The retraction of the collar of a region.** -/
theorem exists_regionRetraction (hac : ∀ u, IsAcuteAt sheets u) (hfin : sheets.Finite)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R))
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {b c₀ : ℝ} (hb : b < c₀) (hc : c₀ < 1) :
    ∃ (ψ : ℝ → ℝ) (r : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), Monotone ψ ∧ (∀ y, b < y → 0 < deriv ψ y) ∧
      (∀ y, y ≤ b → ψ y = ψ b) ∧ b < ψ b ∧ ψ b < c₀ ∧
      ContDiffOn ℝ ∞ r (openCells sheets R) ∧
      (∀ x ∈ openCells sheets R, c₀ ≤ cellValue sheets κ x → r x = x) ∧
      ∀ x ∈ openCells sheets R, cellValue sheets κ x < c₀ → r x ∈ openCells sheets R ∧
        cellValue sheets κ (r x) = ψ (cellValue sheets κ x) ∧ ψ (cellValue sheets κ x) < c₀ ∧
        (∀ u, fderiv ℝ (cellValue sheets κ) (r x) u = 0 →
          ∃ w, fderiv ℝ (cellValue sheets κ) x w = 0 ∧ fderiv ℝ r x w = u) ∧
        (cellValue sheets κ x ≤ b → fderiv ℝ r x (collarField sheets x) = 0) ∧
        (b < cellValue sheets κ x → Function.Injective (fderiv ℝ r x)) ∧
        ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = x ∧ γ τ = r x ∧
          ∀ t ∈ Set.Icc 0 τ, γ t ∈ openCells sheets R ∧
            ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_radius hfin
  set U := openCells sheets R
  set δ : ℕ → ℝ := fun n => 1 / (16 * ((n : ℝ) + 1)) with hδdef
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hδ₁ : ∀ n, δ n ≤ 1 / 16 := fun n => by
    simp only [hδdef]
    gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hδs : ∀ n, δ (n + 1) < δ n := fun n => by
    simp only [hδdef]
    gcongr
    linarith
  have hδlim : ∀ ε > 0, ∃ n, ∀ m, n ≤ m → δ m ≤ ε := fun ε hε => by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (16 * ε))
    refine ⟨n, fun m hm => ?_⟩
    have : (n : ℝ) ≤ m := Nat.cast_le.2 hm
    rw [div_lt_iff₀ (by positivity)] at hn
    simp only [hδdef]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set K : ℕ → Set (ℝ × ℝ × ℝ) := fun n =>
    innerCells sheets R (δ n) ∩ Metric.closedBall 0 (ρ + 1 + n) with hKdef
  have hint : ∀ {x : ℝ × ℝ × ℝ} {ε : ℝ}, 0 < ε → ∀ n, Metric.ball x (δ n + ε) ⊆ U →
      ‖x‖ + ε ≤ ρ + 1 + n → x ∈ interior (K n) := fun {x ε} hε n hball hnorm => by
    refine mem_interior.2 ⟨Metric.ball x ε, fun y hy => ⟨?_, ?_⟩, Metric.isOpen_ball,
      Metric.mem_ball_self hε⟩
    · exact (Metric.ball_subset_ball' (by linarith [Metric.mem_ball.1 hy])).trans hball
    · rw [Metric.mem_closedBall, dist_zero_right]
      have := norm_le_norm_add_norm_sub' y x
      rw [← dist_eq_norm] at this
      linarith [Metric.mem_ball.1 hy]
  refine Detection.exists_collarRetraction (K := K) (isOpen_openCells sheets R)
    (contDiffOn_cellValue hac hκ hκ₁) (contDiffOn_collarField hac R)
    (fun n => (isCompact_closedBall _ _).inter_left (isClosed_innerCells _))
    (fun n x hx => innerCells_subset (hδ n) hx.1) (fun n x hx => ?_)
    (isOpen_openCells sheets R) (fun x hx => ?_) hb (show c₀ < (c₀ + 1) / 2 by linarith)
    (fun x hx h => absurd hx h)
    (fun n x hx hx1 => ?_) fun n γ k _ hk hγ h0 t ht => ?_
  · refine hint (ε := min (δ n - δ (n + 1)) 1) (lt_min (by linarith [hδs n]) one_pos) _ ?_ ?_
    · exact (Metric.ball_subset_ball (by linarith [min_le_left (δ n - δ (n + 1)) 1])).trans hx.1
    · have := hx.2
      rw [Metric.mem_closedBall, dist_zero_right] at this
      push_cast
      linarith [min_le_right (δ n - δ (n + 1)) 1]
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_openCells sheets R) x hx
    obtain ⟨n, hn⟩ := hδlim (ε / 2) (half_pos hε)
    obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ + ε)
    refine ⟨max n m, hint (half_pos hε) _
      ((Metric.ball_subset_ball (by linarith [hn _ (le_max_left n m)])).trans hball) ?_⟩
    have : (m : ℝ) ≤ (max n m : ℕ) := Nat.cast_le.2 (le_max_right _ _)
    linarith
  · exact fderiv_cellValue_collarField_pos hac hκ hκ₁ (innerCells_subset (hδ n) hx.1)
      (by linarith)
  · exact mem_innerCells_of_curve hac hR (hδ n) (hδ₁ n)
      (show ρ < ρ + 1 + n by linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun x hx => (far_from_sheets (κ := κ) (hρ x hx)).1) hk hγ h0 ht

end FloerLinks.Lattice

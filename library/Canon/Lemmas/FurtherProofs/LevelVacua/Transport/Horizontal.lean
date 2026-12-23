/-
Covariantly constant vacua along paths and over squares of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Horizontal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionShift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Square
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.MotionDifference
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Vacua

/-!
# Covariantly constant vacua

A transport chart of a family of pointed curves gives over an open set of parameters the moving
spaces of functions, motions in all directions and the normalised connection.  Where a path is
covered by charts and its vacua have constant dimension, each vacuum at one time is the value of
one and only one covariantly constant family of vacua.  Over a square a family which is covariantly
constant in the second parameter is so in the first as soon as it is at one time, when the
connection is flat on the vacua.

## Main definitions

* `LevelVacua.IsParallelOn`: covariantly constant vacua on a set of times.

## Main results

* `LevelVacua.exists_isHorizontal_vacua`: existence.
* `LevelVacua.isHorizontal_vacua_unique`: uniqueness.
* `LevelVacua.isHorizontal_fst_of_square`: invariance over a square.
-/

noncomputable section

open BordismB CFT Filter Set FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology

namespace LevelVacua

variable {S : MarkedSurface} {m : ℕ}

variable [DecidableEq (PointIndex S m)] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {D : LevelData} {l : S.points → D.Label}

omit [DecidableEq (PointIndex S m)] in
variable (D l) in
/-- On `I` the forms are vacua and covariantly constant for every motion. -/
def IsParallelOn (c : ℝ → PointedCurve S m) (I : Set ℝ) (Φ : ℝ → Module.Dual ℂ (StateSpace D l m)) :
    Prop :=
  ∀ t ∈ I, Φ t ∈ vacua D (c t) l ∧ ∀ V (ℓ σ : PointIndex S m → LaurentSeries ℂ),
    PointedCurve.IsMotion c t V ℓ → IsNormalisedConnectionAt (c t) σ → ∀ u,
      HasDerivAt (fun τ => Φ τ u) (Φ t (connectionOperator D l ℓ σ u)) t

section Chart

variable {c : ℝ → PointedCurve S m} {J I : Set ℝ}
  {ℓ : ℝ → ℝ → PointIndex S m → LaurentSeries ℂ} {σ : ℝ → PointIndex S m → LaurentSeries ℂ}

/-- Parallel forms solve the equation of the chart. -/
theorem hasDerivAt_of_isParallelOn (h : IsTransportChart c J ℓ σ)
    {Φ : ℝ → Module.Dual ℂ (StateSpace D l m)} (hΦ : IsParallelOn D l c I Φ) {t : ℝ} (ht : t ∈ I)
    (htJ : t ∈ J) (u : StateSpace D l m) :
    HasDerivAt (fun τ => Φ τ u) (Φ t (connectionOperator D l (ℓ t 1) (σ t) u)) t := by
  obtain ⟨V, hV⟩ := h.exists_isMotion htJ
  exact (hΦ t ht).2 V _ _ hV (h.isNormalised t htJ) u

/-- Parallel forms agree on an interval of a chart when they agree at one of its times. -/
theorem eq_of_isParallelOn (h : IsTransportChart c J ℓ σ) (hI : IsOpen I) (hIc : IsPreconnected I)
    (hIJ : I ⊆ J) {Φ Ψ : ℝ → Module.Dual ℂ (StateSpace D l m)} (hΦ : IsParallelOn D l c I Φ)
    (hΨ : IsParallelOn D l c I Ψ) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h₀ : Φ t₀ = Ψ t₀) : ∀ t ∈ I, Φ t = Ψ t :=
  parallel_vacua_unique h.isOpen (le_of_eq rfl) h.hasFunctionFamilies (h.isMotionSeries 1)
    h.isSeriesFamily_connection hI hIc hIJ (fun τ hτ => (hΦ τ hτ).1)
    (fun _ ht => hasDerivAt_of_isParallelOn h hΦ ht (hIJ ht)) (fun τ hτ => (hΨ τ hτ).1)
    (fun _ ht => hasDerivAt_of_isParallelOn h hΨ ht (hIJ ht)) ht₀ h₀

/-- Parallel vacua exist over a chart. -/
theorem exists_isParallelOn (h : IsTransportChart c J ℓ σ)
    (hdim : ∀ s t, Module.finrank ℂ (vacua D (c s) l) = Module.finrank ℂ (vacua D (c t) l)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) {Φ₀ : Module.Dual ℂ (StateSpace D l m)} (hΦ₀ : Φ₀ ∈ vacua D (c t₀) l) :
    ∃ Φ, Φ t₀ = Φ₀ ∧ IsParallelOn D l c J Φ := by
  obtain ⟨Φ, hΦ₀', hΦ, hd⟩ := exists_parallel_vacua h.isOpen h.isPreconnected (le_of_eq rfl)
    h.hasFunctionFamilies (h.isMotionSeries 1) h.isSeriesFamily_connection
    (fun s _ t _ => hdim s t) ht₀ hΦ₀
  refine ⟨Φ, hΦ₀', fun t ht => ⟨hΦ t ht, fun V ℓ' σ' hV hσ' u => ?_⟩⟩
  obtain ⟨W, hW⟩ := h.exists_isMotion ht
  exact hasDerivAt_of_isMotion (hΦ t ht) hW (h.isNormalised t ht) (hd t ht) hV hσ' u

end Chart

variable {c : ℝ → PointedCurve S m}

omit [DecidableEq (PointIndex S m)] in
/-- Parallelism is inherited by smaller sets. -/
theorem IsParallelOn.mono {I I' : Set ℝ} {Φ : ℝ → Module.Dual ℂ (StateSpace D l m)}
    (h : IsParallelOn D l c I Φ) (hsub : I' ⊆ I) : IsParallelOn D l c I' Φ :=
  fun t ht => h t (hsub ht)

omit [DecidableEq (PointIndex S m)] in
/-- Parallelism depends on the forms near each time alone. -/
theorem IsParallelOn.congr {I : Set ℝ} {Φ Ψ : ℝ → Module.Dual ℂ (StateSpace D l m)}
    (h : IsParallelOn D l c I Φ) (hI : IsOpen I) (he : ∀ t ∈ I, Ψ t = Φ t) :
    IsParallelOn D l c I Ψ := fun t ht => by
  refine ⟨(he t ht).symm ▸ (h t ht).1, fun V ℓ σ hV hσ u => ?_⟩
  rw [he t ht]
  exact ((h t ht).2 V ℓ σ hV hσ u).congr_of_eventuallyEq
    (eventually_of_mem (hI.mem_nhds ht) fun τ hτ => congrArg (fun φ => φ u) (he τ hτ))

/-- **Parallel vacua are unique** on an open interval. -/
theorem IsParallelOn.eq (hc : HasTransportCharts c) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {Φ Ψ : ℝ → Module.Dual ℂ (StateSpace D l m)}
    (hΦ : IsParallelOn D l c I Φ) (hΨ : IsParallelOn D l c I Ψ) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h₀ : Φ t₀ = Ψ t₀) : ∀ t ∈ I, Φ t = Ψ t := by
  intro t ht
  refine (hIc.induction₂ (fun x y => Φ x = Ψ x ↔ Φ y = Ψ y) (fun x hx => ?_)
    (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm) ht₀ ht).1 h₀
  obtain ⟨J, ℓ, σ, hxJ, hJ⟩ := hc x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hI.inter hJ.isOpen) x ⟨hx, hxJ⟩
  have hP : ∀ a b, a ∈ Metric.ball x ε → b ∈ Metric.ball x ε → Φ a = Ψ a → Φ b = Ψ b :=
    fun a b ha hb h => eq_of_isParallelOn hJ Metric.isOpen_ball (convex_ball x ε).isPreconnected
      (fun τ hτ => (hball hτ).2) (hΦ.mono fun τ hτ => (hball hτ).1)
      (hΨ.mono fun τ hτ => (hball hτ).1) ha h b hb
  exact eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)) fun y hy =>
    ⟨hP x y (Metric.mem_ball_self hε) hy, hP y x hy (Metric.mem_ball_self hε)⟩

/-- Parallel vacua on two overlapping intervals give parallel vacua on their union. -/
theorem exists_isParallelOn_union (hc : HasTransportCharts c) {I I' : Set ℝ} (hI : IsOpen I)
    (hI' : IsOpen I') (hII' : IsPreconnected (I ∩ I')) {Φ Ψ : ℝ → Module.Dual ℂ (StateSpace D l m)}
    (hΦ : IsParallelOn D l c I Φ) (hΨ : IsParallelOn D l c I' Ψ) {t₁ : ℝ} (ht₁ : t₁ ∈ I ∩ I')
    (h₁ : Φ t₁ = Ψ t₁) : ∃ Θ, (∀ t ∈ I, Θ t = Φ t) ∧ IsParallelOn D l c (I ∪ I') Θ := by
  classical
  have heq := (hΦ.mono inter_subset_left).eq hc (hI.inter hI') hII' (hΨ.mono inter_subset_right)
    ht₁ h₁
  refine ⟨fun t => if t ∈ I then Φ t else Ψ t, fun t ht => if_pos ht, fun t ht => ?_⟩
  rcases ht with ht | ht
  · exact hΦ.congr hI (fun τ hτ => if_pos hτ) t ht
  · refine hΨ.congr (Ψ := fun t => if t ∈ I then Φ t else Ψ t) hI' (fun τ hτ => ?_) t ht
    split_ifs with h
    exacts [heq τ ⟨h, hτ⟩, rfl]

/-- **Parallel vacua exist on every bounded interval.** -/
theorem exists_isParallelOn_Ioo (hc : HasTransportCharts c)
    (hdim : ∀ s t, Module.finrank ℂ (vacua D (c s) l) = Module.finrank ℂ (vacua D (c t) l)) (t₀ : ℝ)
    {Φ₀ : Module.Dual ℂ (StateSpace D l m)} (hΦ₀ : Φ₀ ∈ vacua D (c t₀) l) (R : ℝ) :
    ∃ Φ, Φ t₀ = Φ₀ ∧ IsParallelOn D l c (Ioo (t₀ - R) (t₀ + R)) Φ := by
  choose J ℓ σ hpJ hJ using hc
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc (a := t₀ - (|R| + 1)) (b := t₀ + (|R| + 1))) (c := J) (fun i => (hJ i).isOpen)
    fun x _ => mem_iUnion.2 ⟨x, hpJ x⟩
  set η := min δ 1
  have hη : 0 < η := lt_min hδ one_pos
  have hstep : ∀ k : ℕ, (k : ℝ) * (η / 2) ≤ |R| + 1 → ∃ Φ, Φ t₀ = Φ₀ ∧
      IsParallelOn D l c (Ioo (t₀ - (k + 1) * (η / 2)) (t₀ + (k + 1) * (η / 2))) Φ := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨i, hi⟩ := hcov t₀ ⟨by linarith [abs_nonneg R], by linarith [abs_nonneg R]⟩
      obtain ⟨Φ, h₀, hΦ⟩ := exists_isParallelOn (hJ i) hdim (hi (Metric.mem_ball_self hδ)) hΦ₀
      refine ⟨Φ, h₀, hΦ.mono fun t ht => hi ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      simp only [Nat.cast_zero, zero_add, one_mul, mem_Ioo] at ht
      constructor <;> linarith [min_le_left δ 1]
    | succ k ih =>
      intro hk
      push_cast at hk
      obtain ⟨Φ, h₀, hΦ⟩ := ih (by linarith)
      set b := (k + 1 : ℝ) * (η / 2)
      have hb : 0 < b := by positivity
      have hηδ : η ≤ δ := min_le_left _ _
      have hext : ∀ (I : Set ℝ) (Θ : ℝ → Module.Dual ℂ (StateSpace D l m)) (e t₁ : ℝ),
          IsOpen I → IsPreconnected (I ∩ Metric.ball e η) →
            IsParallelOn D l c I Θ → |e - t₀| ≤ |R| + 1 → t₁ ∈ I ∩ Metric.ball e η →
              ∃ Θ', (∀ t ∈ I, Θ' t = Θ t) ∧ IsParallelOn D l c (I ∪ Metric.ball e η) Θ' := by
        intro I Θ e t₁ hI hpre hΘ he ht₁
        obtain ⟨he1, he2⟩ := abs_le.1 he
        obtain ⟨i, hi⟩ := hcov e ⟨by linarith, by linarith⟩
        have hsub : Metric.ball e η ⊆ J i := (Metric.ball_subset_ball hηδ).trans hi
        obtain ⟨Ψ, hΨ₁, hΨ⟩ := exists_isParallelOn (hJ i) hdim (hsub ht₁.2) (hΘ t₁ ht₁.1).1
        exact exists_isParallelOn_union (fun p => ⟨J p, ℓ p, σ p, hpJ p, hJ p⟩) hI
          Metric.isOpen_ball hpre hΘ (hΨ.mono hsub) ht₁ hΨ₁.symm
      have hpre : ∀ x y e : ℝ, IsPreconnected (Ioo x y ∩ Metric.ball e η) := fun x y e =>
        ((convex_Ioo x y).inter (convex_ball e η)).isPreconnected
      obtain ⟨Φ₁, he₁, hΦ₁⟩ := hext _ Φ (t₀ + b) (t₀ + b - η / 4) isOpen_Ioo (hpre _ _ _) hΦ
        (by rwa [add_sub_cancel_left, abs_of_pos hb])
        ⟨⟨by linarith [show η / 2 ≤ b by simp only [b]; nlinarith [Nat.cast_nonneg (α := ℝ) k]],
          by linarith⟩, by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith⟩
      have hsub₁ : Ioo (t₀ - b) (t₀ + b + η / 2) ⊆ Ioo (t₀ - b) (t₀ + b) ∪ Metric.ball (t₀ + b) η :=
        fun t ht => by
          by_cases h : t < t₀ + b
          · exact Or.inl ⟨ht.1, h⟩
          · refine Or.inr ?_
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [ht.2]
      obtain ⟨Φ₂, he₂, hΦ₂⟩ := hext _ Φ₁ (t₀ - b) (t₀ - b + η / 4) isOpen_Ioo (hpre _ _ _)
        (hΦ₁.mono hsub₁)
        (by rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hb])
        ⟨⟨by linarith, by linarith⟩, by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith⟩
      have ht₀ : t₀ ∈ Ioo (t₀ - b) (t₀ + b) := ⟨by linarith, by linarith⟩
      refine ⟨Φ₂, (he₂ t₀ ⟨ht₀.1, by linarith⟩).trans ((he₁ t₀ ht₀).trans h₀),
        hΦ₂.mono fun t ht => ?_⟩
      have hb' : ((k : ℝ) + 1 + 1) * (η / 2) = b + η / 2 := by simp only [b]; ring
      push_cast at ht
      rw [hb'] at ht
      by_cases h : t₀ - b < t
      · exact Or.inl ⟨h, by linarith [ht.2]⟩
      · refine Or.inr ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1]
  set k := ⌊(|R| + 1) / (η / 2)⌋₊
  have hk : (k : ℝ) * (η / 2) ≤ |R| + 1 :=
    (le_div_iff₀ (half_pos hη)).1 (Nat.floor_le (by positivity))
  have hk' : |R| + 1 < (k + 1 : ℝ) * (η / 2) :=
    (div_lt_iff₀ (half_pos hη)).1 (Nat.lt_floor_add_one _)
  obtain ⟨Φ, h₀, hΦ⟩ := hstep k hk
  exact ⟨Φ, h₀, hΦ.mono (Ioo_subset_Ioo (by linarith [le_abs_self R])
    (by linarith [le_abs_self R]))⟩

/-- **Covariantly constant vacua exist** along a path with charts and constant dimension. -/
theorem exists_isHorizontal_vacua (hc : HasTransportCharts c)
    (hdim : ∀ s t, Module.finrank ℂ (vacua D (c s) l) = Module.finrank ℂ (vacua D (c t) l)) (t₀ : ℝ)
    {Φ₀ : Module.Dual ℂ (StateSpace D l m)} (hΦ₀ : Φ₀ ∈ vacua D (c t₀) l) :
    ∃ Φ : ℝ → Module.Dual ℂ (StateSpace D l m), Φ t₀ = Φ₀ ∧ (∀ t, Φ t ∈ vacua D (c t) l) ∧
      IsHorizontal D c l Φ := by
  choose Φ h₀ hΦ using fun k : ℕ => exists_isParallelOn_Ioo hc hdim t₀ hΦ₀ ((k : ℝ) + 1)
  set I := fun k : ℕ => Ioo (t₀ - ((k : ℝ) + 1)) (t₀ + ((k : ℝ) + 1))
  have hmono : ∀ {i j : ℕ}, i ≤ j → I i ⊆ I j := fun {i j} h => by
    have : (i : ℝ) ≤ j := by exact_mod_cast h
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  have heq : ∀ i j : ℕ, i ≤ j → ∀ t ∈ I i, Φ i t = Φ j t := fun i j h =>
    (hΦ i).eq hc isOpen_Ioo isPreconnected_Ioo ((hΦ j).mono (hmono h))
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], by linarith [Nat.cast_nonneg (α := ℝ) i]⟩
      ((h₀ i).trans (h₀ j).symm)
  let F : ℝ → Module.Dual ℂ (StateSpace D l m) := fun t => Φ ⌊|t - t₀|⌋₊ t
  have hin : ∀ t, t ∈ I ⌊|t - t₀|⌋₊ := fun t => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (Nat.lt_floor_add_one |t - t₀|)
    exact ⟨by linarith, by linarith⟩
  have hF : ∀ k, ∀ t ∈ I k, F t = Φ k t := fun k t ht => by
    rcases le_total ⌊|t - t₀|⌋₊ k with h | h
    · exact heq _ _ h t (hin t)
    · exact (heq _ _ h t ht).symm
  have hP : ∀ t, F t ∈ vacua D (c t) l ∧ ∀ V (ℓ σ : PointIndex S m → LaurentSeries ℂ),
      PointedCurve.IsMotion c t V ℓ → IsNormalisedConnectionAt (c t) σ → ∀ u,
        HasDerivAt (fun τ => F τ u) (F t (connectionOperator D l ℓ σ u)) t :=
    fun t => (hΦ _).congr isOpen_Ioo (hF _) t (hin t)
  exact ⟨F, h₀ _, fun t => (hP t).1, fun t => (hP t).2⟩

/-- **Covariantly constant vacua are unique.** -/
theorem isHorizontal_vacua_unique (hc : HasTransportCharts c)
    {Φ Ψ : ℝ → Module.Dual ℂ (StateSpace D l m)} (hΦv : ∀ t, Φ t ∈ vacua D (c t) l)
    (hΦ : IsHorizontal D c l Φ) (hΨv : ∀ t, Ψ t ∈ vacua D (c t) l) (hΨ : IsHorizontal D c l Ψ)
    {t₀ : ℝ} (h₀ : Φ t₀ = Ψ t₀) : Φ = Ψ :=
  funext fun t => IsParallelOn.eq (D := D) (l := l) (I := univ) hc isOpen_univ
    isPreconnected_univ (fun τ _ => ⟨hΦv τ, hΦ τ⟩) (fun τ _ => ⟨hΨv τ, hΨ τ⟩) (mem_univ t₀) h₀ t
    (mem_univ t)

variable (D l) in
/-- The connection is flat on the vacua of a family over the plane. -/
def IsFlatOnVacua (H : ℝ × ℝ → PointedCurve S m) : Prop :=
  ∀ J ℓ σ, IsTransportChart H J ℓ σ → ∀ q ∈ J, ∀ φ ∈ vacua D (H q) l, ∀ u a b,
    HasWeakLineDerivAt (fun p => connectionOperator D l (ℓ p (0, 1)) (σ p) u) a q (1, 0) →
      HasWeakLineDerivAt (fun p => connectionOperator D l (ℓ p (1, 0)) (σ p) u) b q (0, 1) →
        φ (connectionOperator D l (ℓ q (1, 0)) (σ q)
            (connectionOperator D l (ℓ q (0, 1)) (σ q) u) -
          connectionOperator D l (ℓ q (0, 1)) (σ q)
            (connectionOperator D l (ℓ q (1, 0)) (σ q) u) + a - b) = 0

/-- **Invariance over a square.**  Vacua covariantly constant in the second parameter are so in
the first at every time as soon as they are at one time. -/
theorem isHorizontal_fst_of_square {H : ℝ × ℝ → PointedCurve S m} (hc : HasTransportCharts H)
    (hflat : IsFlatOnVacua D l H) {F : ℝ × ℝ → Module.Dual ℂ (StateSpace D l m)}
    (hF : ∀ p, F p ∈ vacua D (H p) l)
    (hFt : ∀ s, IsHorizontal D (fun t => H (s, t)) l fun t => F (s, t)) {t₀ : ℝ}
    (h₀ : IsHorizontal D (fun s => H (s, t₀)) l fun s => F (s, t₀)) (t : ℝ) :
    IsHorizontal D (fun s => H (s, t)) l fun s => F (s, t) := by
  intro s₀
  let Q : ℝ → ℝ → Prop := fun s t => ∀ V (ℓ σ : PointIndex S m → LaurentSeries ℂ),
    PointedCurve.IsMotion (fun x => H (x, t)) s V ℓ → IsNormalisedConnectionAt (H (s, t)) σ →
      ∀ u, HasDerivAt (fun x => F (x, t) u) (F (s, t) (connectionOperator D l ℓ σ u)) s
  suffices h : ∀ᶠ s in 𝓝 s₀, Q s t from h.self_of_nhds
  refine (isPreconnected_univ.induction₂
    (fun x y => (∀ᶠ s in 𝓝 s₀, Q s x) ↔ ∀ᶠ s in 𝓝 s₀, Q s y) (fun x _ => ?_)
    (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm) (mem_univ t₀) (mem_univ t)).1
    (Eventually.of_forall fun s => h₀ s)
  obtain ⟨J, ℓ, σ, hxJ, hJ⟩ := hc (s₀, x)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ.isOpen _ hxJ
  rw [← ball_prod_same] at hball
  obtain ⟨r, U, π, hred⟩ := exists_isReduction_relations (D := D) (pointWeight D l)
    hJ.hasFunctionFamilies
  have hP : ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε,
      (∀ᶠ s in 𝓝 s₀, Q s y) → ∀ᶠ s in 𝓝 s₀, Q s z := fun y hy z hz h => by
    obtain ⟨δ, hδ, hQ⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (Metric.ball_mem_nhds s₀ hε))
    have hsub : Metric.ball s₀ δ ×ˢ Metric.ball x ε ⊆ J := fun p hp =>
      hball ⟨(hQ p.1 hp.1).2, hp.2⟩
    refine eventually_of_mem (Metric.ball_mem_nhds s₀ hδ) fun s hs V ℓ' σ' hV hσ' u => ?_
    obtain ⟨W, hW⟩ := (hJ.exists_isMotion_coordinates (p := (s, z)) (hsub ⟨hs, hz⟩)).1
    refine hasDerivAt_of_isMotion (c := fun a => H (a, z)) (hF (s, z)) hW
      (hJ.isNormalised _ (hsub ⟨hs, hz⟩)) (fun v => ?_) hV hσ' u
    refine hred.hasDerivAt_fst_of_parallel
      (R := fun p => tupleRelations _ (H p).insertion.expansions)
      (A := fun p => connectionOperator D l (ℓ p (0, 1)) (σ p))
      (B := fun p => connectionOperator D l (ℓ p (1, 0)) (σ p)) (Φ := F)
      (isRelationFamilies_relationFamilies (fun i => D.isSmoothModule_rep _)
        hJ.hasFunctionFamilies.exists_eq)
      (isStableAlong_relations hJ.isOpen (le_of_eq rfl) (hJ.isMotionSeries _)
        hJ.isSeriesFamily_connection)
      (isStableAlong_relations hJ.isOpen (le_of_eq rfl) (hJ.isMotionSeries _)
        hJ.isSeriesFamily_connection)
      hJ.isOpen hsub Metric.isOpen_ball Metric.isOpen_ball (convex_ball x ε).ordConnected
      (le_of_eq rfl) (fun p _ => vacua_eq_dualAnnihilator (D := D) (l := l) (H p) ▸ hF p)
      (fun p hp v => ?_) (fun p hp v a b ha hb => hflat J ℓ σ hJ p (hsub hp) _ (hF p) v a b ha hb)
      hy (fun a ha v => ?_) (p := (s, z)) ⟨hs, hz⟩ v
    · obtain ⟨W', hW'⟩ := (hJ.exists_isMotion_coordinates (hsub hp)).2
      exact hFt p.1 p.2 W' _ _ hW' (hJ.isNormalised _ (hsub hp)) v
    · obtain ⟨W', hW'⟩ := (hJ.exists_isMotion_coordinates (p := (a, y)) (hsub ⟨ha, hy⟩)).1
      exact (hQ a ha).1 W' _ _ hW' (hJ.isNormalised _ (hsub ⟨ha, hy⟩)) v
  exact eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)) fun y hy =>
    ⟨hP x (Metric.mem_ball_self hε) y hy, hP y hy x (Metric.mem_ball_self hε)⟩

end LevelVacua

end

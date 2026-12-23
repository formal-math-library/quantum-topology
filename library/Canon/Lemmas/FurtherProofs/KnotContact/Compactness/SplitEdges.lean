/-
Clusters with a second positive end: the edges on its two sides.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chains
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitDisc

/-!
# Clusters with split edges

In a cluster with one small end of negative action the edges right of this end and left of it lie in
two disjoint parts of the boundary.  The same holds for the limit disc and for the cluster that is
left at the puncture from which this end comes.

## Main definitions

* `KnotContact.Compactness.HasSplitEdges`: the edges on the two sides of a small end.

## Main results

* `KnotContact.Compactness.LimitDisc.map_mem`: the edges of the limit disc.
* `KnotContact.Compactness.HasSplitEdges.part`: the cluster that is left at the puncture.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι} {i₀ : κ}

/-- The edges right of the small end `i₀` are in `L₁`, those left of it in `L₀`. -/
def HasSplitEdges (L₀ L₁ : Set Phase) (u : ℕ → ℂ → Phase) (x ρ : ℕ → ℝ) (p r : ℕ → κ → ℝ)
    (i₀ : κ) : Prop :=
  ∀ᶠ n in atTop, ∀ s : ℝ, |s - x n| ≤ ρ n → (∀ i, r n i ≤ |s - p n i|) →
    (p n i₀ < s → u n s ∈ L₁) ∧ (s < p n i₀ → u n s ∈ L₀)

/-- Covectors whose relative distance to `x` tends to zero tend to `x`. -/
theorem tendsto_of_relDist_right {α : Type*} {l : Filter α} {f : α → Phase} {y : Phase}
    (hy : y.2 ≠ 0) (h : Tendsto (fun k => relDist (f k) y) l (𝓝 0)) : Tendsto f l (𝓝 y) := by
  have h1 (k : α) : ‖f k - y‖ ≤ (1 + ‖y.2‖) * relDist (f k) y := by
    have h2 := norm_snd_sub_le hy (f k)
    have h3 : ‖(f k).1 - y.1‖ ≤ relDist (f k) y := le_add_of_nonneg_right (by positivity)
    have h4 := relDist_nonneg (f k) y
    refine max_le (?_ : ‖(f k).1 - y.1‖ ≤ _) (?_ : ‖(f k).2 - y.2‖ ≤ _)
    · nlinarith [norm_nonneg y.2]
    · linarith
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h1 ?_)
  simpa using h.const_mul (1 + ‖y.2‖)

/-- The points of the coordinates of a limit disc are in the half disc of the cluster. -/
theorem LimitDisc.eventually_abs_sub_le (D : LimitDisc 𝒯 L R V T u x ρ c p) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ M → |D.shift n + D.unit n * s - x n| ≤ ρ n := by
  filter_upwards [D.isDiscLimit.inside (1 + |M|)] with n hn s hs
  have h1 := (D.isDiscLimit.scale_pos n).1
  have h2 := abs_add_le (D.shift n - x n) (D.unit n * s)
  rw [abs_mul, abs_of_pos h1] at h2
  have h3 : D.shift n + D.unit n * s - x n = D.shift n - x n + D.unit n * s := by ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left (hs.trans (le_abs_self M)) h1.le
  nlinarith [abs_nonneg M, abs_nonneg (D.shift n - x n)]

/-- The edges on the two sides, in the coordinates of a limit disc. -/
theorem HasSplitEdges.eventually_mem (hs : HasSplitEdges L₀ L₁ u x ρ p r i₀)
    (D : LimitDisc 𝒯 L R V T u x ρ c p) (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁)
    (M : ℝ) : ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ M →
      (∀ i, r n i / D.unit n ≤ |s - (p n i - D.shift n) / D.unit n|) →
      ((p n i₀ - D.shift n) / D.unit n < s →
        scaleFibre (D.factor n) (u n (D.shift n + D.unit n * (s : ℝ))) ∈ L₁) ∧
      (s < (p n i₀ - D.shift n) / D.unit n →
        scaleFibre (D.factor n) (u n (D.shift n + D.unit n * (s : ℝ))) ∈ L₀) := by
  filter_upwards [hs, D.eventually_abs_sub_le M] with n hn h1 s hsM hr
  obtain ⟨h2, h3⟩ := D.isDiscLimit.scale_pos n
  obtain ⟨h4, h5⟩ := hn (D.shift n + D.unit n * s) (h1 s hsM) fun i => by
    have h4 : D.shift n + D.unit n * s - p n i =
        D.unit n * (s - (p n i - D.shift n) / D.unit n) := by
      field_simp
      ring
    rw [h4, abs_mul, abs_of_pos h2]
    exact (div_le_iff₀' h2).1 (hr i)
  push_cast at h4 h5
  refine ⟨fun h => hL₁.scale_mem _ (h4 ?_) _ h3, fun h => hL₀.scale_mem _ (h5 ?_) _ h3⟩
  · linarith [(div_lt_iff₀' h2).1 h]
  · linarith [(lt_div_iff₀' h2).1 h]

variable [Finite κ]

/-- In the coordinates of a limit disc the small ends are small and near its punctures. -/
theorem LimitDisc.eventually_ends (D : LimitDisc 𝒯 L R V T u x ρ c p)
    (hD : ∀ a ∈ D.points, D.IsPart r e a) : ∀ᶠ n in atTop, ∀ i,
      |(p n i - D.shift n) / D.unit n - D.point i| + r n i / D.unit n ≤ D.radius n := by
  refine eventually_all.2 fun i => ?_
  filter_upwards [(hD _ (D.mem_points i)).isCluster.inside ⟨i, rfl⟩ 1] with n hn
  simpa using hn

/-- Away from the punctures of a limit disc there are no small ends. -/
theorem LimitDisc.eventually_le_abs_sub (D : LimitDisc 𝒯 L R V T u x ρ c p)
    (hD : ∀ a ∈ D.points, D.IsPart r e a) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ i, ∀ s : ℝ,
      δ ≤ |s - D.point i| → r n i / D.unit n ≤ |s - (p n i - D.shift n) / D.unit n| := by
  filter_upwards [D.eventually_ends hD,
    D.isDiscLimit.tendsto_radius.eventually_le_const (half_pos hδ)] with n h1 h2 i s hs
  have h3 := abs_sub_le s ((p n i - D.shift n) / D.unit n) (D.point i)
  linarith [h1 i]

/-- **The edges of the limit disc.** -/
theorem LimitDisc.map_mem (D : LimitDisc 𝒯 L R V T u x ρ c p)
    (hD : ∀ a ∈ D.points, D.IsPart r e a) (hs : HasSplitEdges L₀ L₁ u x ρ p r i₀)
    (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁) {s : ℝ} (hsD : ∀ a ∈ D.points, s ≠ a) :
    (D.point i₀ < s → D.map s ∈ L₁) ∧ (s < D.point i₀ → D.map s ∈ L₀) := by
  have hsU : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hp : (D.map s).2 ≠ 0 := D.isDiscLimit.hasCylinderEnds.mapsTo
    ⟨fun a ha h => hsD a ha (by exact_mod_cast h), hsU⟩
  obtain ⟨δ, hδ, hδi⟩ : ∃ δ > 0, ∀ a ∈ D.points, δ ≤ |s - a| := by
    obtain h0 | h0 := D.points.eq_empty_or_nonempty
    · exact ⟨1, one_pos, by simp [h0]⟩
    · obtain ⟨a, ha, h1⟩ := D.points.exists_min_image (fun a => |s - a|) h0
      exact ⟨_, abs_pos.2 (sub_ne_zero.2 (hsD a ha)), h1⟩
  have hlim : Tendsto (fun n => scaleFibre (D.factor n) (u n (D.shift n + D.unit n * (s : ℝ))))
      atTop (𝓝 (D.map s)) := by
    refine tendsto_of_relDist_right hp (tendsto_order.2 ⟨fun ε hε => .of_forall fun n =>
      hε.trans_le (relDist_nonneg _ _), fun ε hε => ?_⟩)
    filter_upwards [D.isDiscLimit.near _ (half_pos hε), D.eventually_abs_sub_le |s|,
      D.isDiscLimit.tendsto_radius.eventually_le_const hδ] with n h1 h2 h3
    refine (h1 s hsU ?_ fun a ha => ?_).trans_lt (half_lt_self hε)
    · have h4 := h2 s le_rfl
      rwa [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_mul] at h4
    · rw [← Complex.ofReal_sub, Complex.norm_real]
      exact h3.trans (hδi a ha)
  have hev := (hs.eventually_mem D hL₀ hL₁ |s|).and (D.eventually_le_abs_sub hD hδ)
  refine ⟨fun h => hL₁.mem_of_mem_closure _ (mem_closure_of_tendsto hlim ?_) hp,
    fun h => hL₀.mem_of_mem_closure _ (mem_closure_of_tendsto hlim ?_) hp⟩
  · filter_upwards [hev, (D.tendsto_point i₀).eventually_lt_const h] with n h1 h2
    exact (h1.1 s le_rfl fun i => h1.2 i s (hδi _ (D.mem_points i))).1 h2
  · filter_upwards [hev, (D.tendsto_point i₀).eventually_const_lt h] with n h1 h2
    exact (h1.1 s le_rfl fun i => h1.2 i s (hδi _ (D.mem_points i))).2 h2

/-- **The cluster that is left** at the puncture of the small end has split edges, too. -/
theorem HasSplitEdges.part (hs : HasSplitEdges L₀ L₁ u x ρ p r i₀)
    (D : LimitDisc 𝒯 L R V T u x ρ c p) (hD : ∀ a ∈ D.points, D.IsPart r e a)
    (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁) :
    HasSplitEdges (κ := {i // D.point i = D.point i₀}) L₀ L₁
      (fun n z => scaleFibre (D.factor n) (u n (D.shift n + D.unit n * z)))
      (fun _ => D.point i₀) D.radius (fun n i => (p n i - D.shift n) / D.unit n)
      (fun n i => r n i / D.unit n) ⟨i₀, rfl⟩ := by
  obtain ⟨δ, hδ, hδi⟩ : ∃ δ > 0, ∀ a ∈ D.points, a ≠ D.point i₀ → δ ≤ |D.point i₀ - a| := by
    obtain h0 | h0 := (D.points.erase (D.point i₀)).eq_empty_or_nonempty
    · exact ⟨1, one_pos, fun a ha h => absurd (Finset.mem_erase.2 ⟨h, ha⟩) (by simp [h0])⟩
    · obtain ⟨a, ha, h1⟩ := (D.points.erase (D.point i₀)).exists_min_image
        (fun a => |D.point i₀ - a|) h0
      exact ⟨_, abs_pos.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase ha).symm),
        fun b hb h => h1 b (Finset.mem_erase.2 ⟨h, hb⟩)⟩
  filter_upwards [hs.eventually_mem D hL₀ hL₁ (|D.point i₀| + 1),
    D.eventually_le_abs_sub hD (half_pos hδ),
    D.isDiscLimit.tendsto_radius.eventually_le_const (half_pos hδ),
    D.isDiscLimit.tendsto_radius.eventually_le_const one_pos] with n h1 h2 h3 h4 s hsr hsi
  refine h1 s ?_ fun i => ?_
  · have h5 := abs_sub_abs_le_abs_sub s (D.point i₀)
    linarith
  · by_cases hi : D.point i = D.point i₀
    · exact hsi ⟨i, hi⟩
    · have h5 := hδi _ (D.mem_points i) hi
      have h6 := abs_sub_le (D.point i₀) s (D.point i)
      rw [abs_sub_comm (D.point i₀) s] at h6
      exact h2 i s (by linarith)

end KnotContact.Compactness

/-
The sides of the discs in a limit of discs with two positive ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeenDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StarPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoHeadedDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.StarDegrees

/-!
# Sides of limits of two levels

Let discs with a second positive end, at which the boundary changes from one part of the conical
Lagrangian to another one, converge to a building of two levels.  Then each disc of the building has
positive ends alone or is such a disc, too.  So for degrees that count such discs the building has
at most one broken puncture if the degrees differ by at most two.

## Main results

* `KnotContact.Compactness.StarLimit.pos_or_hasSides`,
  `KnotContact.Compactness.StarLimit.pos_or_hasSides_lower`: the discs of the two levels.
* `KnotContact.Compactness.StarLimit.broken_eq_empty_or_of_sides`: discs with one parameter.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι κ : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- The values of discs at a point of the boundary tend to that of the limit. -/
theorem TendstoDisc.tendsto_edge [Finite κ] {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase}
    {b : κ → ℝ} {w : ℂ → Phase} (hu : TendstoDisc D a u b w) {x : ℝ} (hx : ∀ i, x ≠ b i)
    (hw : (w x).2 ≠ 0) (hD : ∀ᶠ n in atTop, (x : ℂ) ∈ D n) :
    Tendsto (fun n => u n x) atTop (𝓝 (w x)) :=
  tendsto_of_relDist_right hw (hu.tendsto_relDist le_rfl (fun i => ⟨‖(x - b i : ℂ)‖,
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hx i (Complex.ofReal_injective h)),
      .of_forall fun _ => le_rfl⟩) hD)

/-- The edges of a limit of discs with sides. -/
theorem HasSides.mem_of_tendsto {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {e : κ → ι} {i₀ : κ}
    (hs : ∀ n, HasSides V L₀ L₁ (a n) e i₀ (u n)) (hL₀ : IsLagrangianCone L₀)
    (hL₁ : IsLagrangianCone L₁) {x r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hx : ∀ᶠ n in atTop, ∀ i, x n ≠ a n i) {y : Phase} (hy : y.2 ≠ 0)
    (h : Tendsto (fun n => scaleFibre (r n) (u n (x n))) atTop (𝓝 y)) :
    ((∀ᶠ n in atTop, a n i₀ < x n) → y ∈ L₁) ∧ ((∀ᶠ n in atTop, x n < a n i₀) → y ∈ L₀) := by
  constructor <;> intro h1
  · refine hL₁.mem_of_mem_closure _ (mem_closure_of_tendsto h ?_) hy
    filter_upwards [hx, h1] with n h2 h3 using hL₁.scale_mem _ ((hs n).right _ h3 h2) _ (hr n)
  · refine hL₀.mem_of_mem_closure _ (mem_closure_of_tendsto h ?_) hy
    filter_upwards [hx, h1] with n h2 h3 using hL₀.scale_mem _ ((hs n).left _ h3 h2) _ (hr n)

/-- Sides do not depend on the order of the punctures. -/
theorem HasSides.comp_equiv {κ' : Type*} {b : κ → ℝ} {e : κ → ι} {i₀ : κ} {w : ℂ → Phase}
    (hs : HasSides V L₀ L₁ b e i₀ w) (σ : κ' ≃ κ) :
    HasSides V L₀ L₁ (fun i => b (σ i)) (fun i => e (σ i)) (σ.symm i₀) w := by
  refine ⟨by simpa using hs.action_neg, fun i hi => hs.action_pos _ fun h => hi (by simp [← h]),
    fun x hx hx' => hs.right x (by simpa using hx) fun i => by simpa using hx' (σ.symm i),
    fun x hx hx' => hs.left x (by simpa using hx) fun i => by simpa using hx' (σ.symm i)⟩

/-- The boundary of a disc of the setting has no zero covectors away from the punctures. -/
theorem IsEndDisc.snd_ofReal_ne_zero {T : Target} {b : κ → ℝ} {c : ι} {e : κ → ι} {w : ℂ → Phase}
    (hw : IsEndDisc T L R V b c e w) {x : ℝ} (hx : ∀ i, x ≠ b i) : (w x).2 ≠ 0 :=
  hw.continuousOn.2 x (by simp [upperHalf]) fun i h => hx i (Complex.ofReal_injective h)

namespace StarLimit

variable {k : ℕ} {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}
  (s : StarLimit 𝒯 L R V T a u c e)

/-- The boundary values of the upper disc. -/
theorem tendsto_edge {x : ℝ} (hx : ∀ i, x ≠ s.point i) :
    Tendsto (fun n => scaleFibre (s.factor n) (u (s.index n) (s.shift n + s.unit n * x : ℝ))) atTop
      (𝓝 (s.map x)) := by
  have h1 : ∀ᶠ n in atTop, ∀ i, (x : ℂ) ≠ s.place n i ∧ s.radius n i ≤ ‖(x - s.place n i : ℂ)‖ :=
    eventually_all.2 fun i => by
      have h2 : Tendsto (fun n => ‖(x - s.place n i : ℂ)‖) atTop (𝓝 ‖(x - s.point i : ℂ)‖) :=
        ((s.tendstoStar.top.tendsto_point i).ofReal.const_sub _).norm
      have h3 : 0 < ‖(x - s.point i : ℂ)‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun h => hx i (Complex.ofReal_injective h))
      filter_upwards [(s.tendstoStar.tendsto_radius_zero i).eventually_lt h2 h3,
        h2.eventually_const_lt h3] with n h4 h5
      exact ⟨sub_ne_zero.1 (norm_pos_iff.1 h5), h4.le⟩
  simpa using s.tendstoStar.top.tendsto_edge hx (s.isEndDisc.snd_ofReal_ne_zero hx)
    (h1.mono fun n hn => ⟨by simp [upperHalf], hn⟩)

/-- The boundary values of the lower discs. -/
theorem tendsto_edge_lower {i : Fin s.arity} (hi : i ∈ s.broken) {x : ℝ}
    (hx : ∀ j, s.source j = i → x ≠ s.lowerPoint j) :
    Tendsto (fun n => scaleFibre (s.lowerFactor n i) (scaleFibre (s.factor n)
      (u (s.index n) (s.shift n + s.unit n * (s.place n i + s.size n i * x) : ℝ)))) atTop
        (𝓝 (s.lower i x)) := by
  have hl := s.tendstoStar.lower i hi
  have h1 : ∀ᶠ n in atTop, s.size n i * ‖(x : ℂ)‖ ≤ s.radius n i := by
    filter_upwards [(s.tendstoStar.tendsto_radius i hi).2.eventually_ge_atTop ‖(x : ℂ)‖] with n hn
    rwa [le_div_iff₀' (s.tendstoStar.pos n i hi).1] at hn
  have h2 : ∀ᶠ n in atTop, ∀ j : {j // s.source j = i},
      (a (s.index n) j - s.shift n) / s.unit n ≠ s.place n i + s.size n i * x :=
    eventually_all.2 fun j => by
      filter_upwards [(hl.tendsto_point j).eventually_ne (hx j j.2).symm] with n h2 h3
      exact h2 (by rw [h3, add_sub_cancel_left, mul_div_cancel_left₀ _
        (s.tendstoStar.pos n i hi).1.ne'])
  simpa using hl.tendsto_edge (fun j => hx j j.2)
    ((s.isEndDisc_lower i hi).2.snd_ofReal_ne_zero fun j => hx j j.2)
    ((h1.and h2).mono fun n hn => ⟨by simp [upperHalf], hn.1, fun j hj h => hn.2 ⟨j, hj⟩
      (by exact_mod_cast h.symm)⟩)

variable {i₀ : Fin k} (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁)
  (hs : ∀ n, HasSides V L₀ L₁ (a n) e i₀ (u n))
include hL₀ hL₁ hs

/-- The edges of the upper disc. -/
theorem map_mem {x : ℝ} (hx : ∀ i, x ≠ s.point i) :
    (s.point (s.source i₀) < x → s.map x ∈ L₁) ∧ (x < s.point (s.source i₀) → s.map x ∈ L₀) := by
  have h1 := s.tendstoStar.tendsto_puncture
  obtain ⟨h2, h3⟩ := HasSides.mem_of_tendsto (fun n => hs (s.index n)) hL₀ hL₁
    (fun n => (s.pos n).2) (x := fun n => s.shift n + s.unit n * x) (eventually_all.2 fun j => by
      filter_upwards [(h1 j).eventually_ne (hx _).symm] with n h2 h3
      exact h2 (by rw [← h3, add_sub_cancel_left, mul_div_cancel_left₀ _ (s.pos n).1.ne']))
    (s.isEndDisc.snd_ofReal_ne_zero hx) (s.tendsto_edge hx)
  refine ⟨fun h => h2 ?_, fun h => h3 ?_⟩
  · filter_upwards [(h1 i₀).eventually_lt_const h] with n hn
    rwa [div_lt_iff₀' (s.pos n).1, sub_lt_iff_lt_add'] at hn
  · filter_upwards [(h1 i₀).eventually_const_lt h] with n hn
    rwa [lt_div_iff₀' (s.pos n).1, lt_sub_iff_add_lt'] at hn

/-- The edges of the lower disc that has the second positive end. -/
theorem lower_mem {i : Fin s.arity} (hi : i ∈ s.broken) (hi₀ : s.source i₀ = i) {x : ℝ}
    (hx : ∀ j, s.source j = i → x ≠ s.lowerPoint j) :
    (s.lowerPoint i₀ < x → s.lower i x ∈ L₁) ∧ (x < s.lowerPoint i₀ → s.lower i x ∈ L₀) := by
  have hpos n := s.tendstoStar.pos n i hi
  have h1 (j : {j // s.source j = i}) := (s.tendstoStar.lower i hi).tendsto_point j
  have h2 : Tendsto (fun n => s.place n i + s.size n i * x) atTop (𝓝 (s.point i)) := by
    simpa using (s.tendstoStar.top.tendsto_point i).add
      ((s.tendstoStar.tendsto_size hi).mul_const x)
  obtain ⟨h3, h4⟩ := HasSides.mem_of_tendsto (fun n => hs (s.index n)) hL₀ hL₁
    (r := fun n => s.lowerFactor n i * s.factor n) (fun n => mul_pos (hpos n).2.1 (s.pos n).2)
    (x := fun n => s.shift n + s.unit n * (s.place n i + s.size n i * x))
    (eventually_all.2 fun j => by
      by_cases hj : s.source j = i
      · filter_upwards [(h1 ⟨j, hj⟩).eventually_ne (hx j hj).symm] with n h3 h4
        exact h3 (by rw [← h4, add_sub_cancel_left, mul_div_cancel_left₀ _ (s.pos n).1.ne',
          add_sub_cancel_left, mul_div_cancel_left₀ _ (hpos n).1.ne'])
      · have h3 := (s.tendstoStar.tendsto_puncture j).sub h2
        filter_upwards [h3.eventually_ne (sub_ne_zero.2 (s.strictMono_point.injective.ne hj))]
          with n h4 h5
        exact h4 (by rw [← h5, add_sub_cancel_left, mul_div_cancel_left₀ _ (s.pos n).1.ne',
          sub_self]))
    ((s.isEndDisc_lower i hi).2.snd_ofReal_ne_zero fun j => hx j j.2)
    (by simpa only [scaleFibre_scaleFibre] using s.tendsto_edge_lower hi hx)
  refine ⟨fun h => h3 ?_, fun h => h4 ?_⟩
  · filter_upwards [(h1 ⟨i₀, hi₀⟩).eventually_lt_const h] with n hn
    rwa [div_lt_iff₀' (hpos n).1, sub_lt_iff_lt_add', div_lt_iff₀' (s.pos n).1,
      sub_lt_iff_lt_add'] at hn
  · filter_upwards [(h1 ⟨i₀, hi₀⟩).eventually_const_lt h] with n hn
    rwa [lt_div_iff₀' (hpos n).1, lt_sub_iff_add_lt', lt_div_iff₀' (s.pos n).1,
      lt_sub_iff_add_lt'] at hn

omit hL₀ hL₁

/-- The cylinders of the upper disc have positive action, but for that with the second positive end
beneath it. -/
theorem action_chord_pos_of_ne (h : IsSetting 𝒯 L R V) {i : Fin s.arity} (hi : i ≠ s.source i₀) :
    0 < V.action (s.chord i) :=
  s.action_chord_pos h fun j hj => (hs 0).action_pos j fun h1 => hi (hj ▸ congrArg s.source h1)

include hL₀ hL₁

/-- **The upper disc** has positive ends alone, or a second positive end. -/
theorem pos_or_hasSides (h : IsSetting 𝒯 L R V) :
    0 < V.action c ∧ (∀ i, 0 < V.action (s.chord i)) ∨
      ∃ i, HasSides V L₀ L₁ s.point s.chord i s.map := by
  obtain h1 | h1 := (h.action_ne_zero (s.chord (s.source i₀))).lt_or_gt
  · exact .inr ⟨_, h1, fun i => s.action_chord_pos_of_ne hs h, fun x hx hx' =>
      (s.map_mem hL₀ hL₁ hs hx').1 hx, fun x hx hx' => (s.map_mem hL₀ hL₁ hs hx').2 hx⟩
  · have h2 (i) : 0 < V.action (s.chord i) := by
      by_cases hi : i = s.source i₀
      exacts [hi ▸ h1, s.action_chord_pos_of_ne hs h hi]
    exact .inl ⟨(Finset.sum_pos (fun i _ => h2 i) ⟨s.source i₀, Finset.mem_univ _⟩).trans_le
      (s.isEndDisc.sum_action_le h s.mem_target), h2⟩

/-- **The lower discs** have positive ends alone, or a second positive end. -/
theorem pos_or_hasSides_lower (h : IsSetting 𝒯 L R V) {i : Fin s.arity} (hi : i ∈ s.broken) :
    0 < V.action (s.chord i) ∧ (∀ j : {j // s.source j = i}, 0 < V.action (e j)) ∨
      ∃ j, HasSides V L₀ L₁ (fun j : {j // s.source j = i} => s.lowerPoint j) (fun j => e j) j
        (s.lower i) := by
  by_cases h1 : s.source i₀ = i
  · refine .inr ⟨⟨i₀, h1⟩, (hs 0).action_neg, fun j hj => (hs 0).action_pos j fun h2 =>
      hj (Subtype.ext h2), fun x hx hx' => ?_, fun x hx hx' => ?_⟩
    exacts [(s.lower_mem hL₀ hL₁ hs hi h1 fun j hj => hx' ⟨j, hj⟩).1 hx,
      (s.lower_mem hL₀ hL₁ hs hi h1 fun j hj => hx' ⟨j, hj⟩).2 hx]
  · exact .inl ⟨s.action_chord_pos_of_ne hs h (Ne.symm h1), fun j => (hs 0).action_pos j
      fun h2 => h1 (h2 ▸ j.2)⟩

/-- **Discs with two positive ends and one parameter** have limits that break at most once, into
rigid discs. -/
theorem broken_eq_empty_or_of_sides (h : IsSetting 𝒯 L R V) {deg : ι → ℤ}
    (hdeg : IsSidedDegree 𝒯 L R V L₀ L₁ deg) (hr : deg c ≤ ∑ i, deg (e i) + 2) :
    s.broken = ∅ ∨ ∃ i, s.broken = {i} ∧ deg c = ∑ i, deg (s.chord i) + 1 ∧
      deg (s.chord i) = ∑ j with s.source j = i, deg (e j) + 1 := by
  refine s.broken_eq_empty_or_of_lt (hdeg _ s.mem_target _ _ _ _ _ s.isEndDisc
    (s.pos_or_hasSides hL₀ hL₁ hs h) s.action_lt) (fun i hi => ?_) hr
  obtain ⟨m, σ, hw, hm, hσ⟩ := s.exists_equiv hi
  exact hσ deg ▸ hdeg _ (s.isEndDisc_lower i hi).1 _ _ _ _ _ hw
    ((s.pos_or_hasSides_lower hL₀ hL₁ hs h hi).imp (fun h => ⟨h.1, fun j => h.2 _⟩)
      fun ⟨j, hj⟩ => ⟨_, hj.comp_equiv σ⟩) hm

end StarLimit

end KnotContact.Compactness

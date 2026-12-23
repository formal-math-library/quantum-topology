/-
Discs in a torus with edges on a meridian and a longitude that are open maps off a closed set.
-/
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Discs in a torus that are open off a set

A Whitney disc in the torus of two angles between a meridian and a longitude lifts to the plane,
with its edges on a horizontal and a vertical line.  A half line that starts on one of them and has
no edge points has no image point if the disc is open at the points over it, as the image would be
the whole half line.  So a disc that is open at its points over a neighbourhood of the two circles,
up to countably many values, is nowhere open there.

## Main results

* `FurtherProofs.FloerNaturality.not_nhds_le_map_of_isWhitneyDisk`: the theorem.
-/

open Set Metric Filter Topology HeegaardFloer
open Complex (I)

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A map of a compact space to the plane that is open at the points over an open half line has no
value on it. -/
theorem ne_of_halfLine {X : Type*} [TopologicalSpace X] [CompactSpace X] {v : X → ℂ}
    (hv : Continuous v) {a q : ℂ} (hq : q ≠ 0)
    (hopen : ∀ w, ∀ b : ℝ, 0 < b → v w = a + b * q → 𝓝 (v w) ≤ map v (𝓝 w)) (w : X) {b : ℝ}
    (hb : 0 < b) : v w ≠ a + b * q := by
  intro hw
  have hγ : Continuous fun b : ℝ => a + b * q := by fun_prop
  have hcl : IsClosed ((fun b : ℝ => a + b * q) ⁻¹' range v) :=
    (isCompact_range hv).isClosed.preimage hγ
  obtain ⟨C, hC⟩ := (isCompact_range hv).isBounded.exists_norm_le
  -- a value on the half line would give all of it
  have hall : Ioi (0 : ℝ) ⊆ (fun b : ℝ => a + b * q) ⁻¹' range v := by
    have hop : IsOpen (Ioi (0 : ℝ) ∩ (fun b : ℝ => a + b * q) ⁻¹' range v) := by
      refine isOpen_iff_mem_nhds.2 fun c ⟨hc, x, hx⟩ => inter_mem (Ioi_mem_nhds hc) ?_
      have h := mem_of_superset (hopen x c hc hx (image_mem_map univ_mem)) (image_subset_range _ _)
      rw [hx] at h
      exact hγ.continuousAt.preimage_mem_nhds h
    have h := isPreconnected_Ioi.subset_of_closure_inter_subset hop ⟨b, hb, hb, w, hw⟩
      fun c ⟨hc, hc0⟩ => ⟨hc0, hcl.closure_subset (closure_mono inter_subset_right hc)⟩
    exact fun c hc => (h hc).2
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hpos : 0 < (|C| + ‖a‖ + 1) / ‖q‖ := by positivity
  obtain ⟨x, hx⟩ := hall (mem_Ioi.2 hpos)
  have h1 := hC _ ⟨x, rfl⟩
  have hx' : v x - a = ((|C| + ‖a‖ + 1) / ‖q‖ : ℝ) * q := by
    rw [hx]
    ring
  have h2 : ‖v x - a‖ = |C| + ‖a‖ + 1 := by
    rw [hx', norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ hqn.ne']
  linarith [norm_sub_le (v x) a, le_abs_self C]

/-- A lift is open where the map is. -/
theorem nhds_le_map_of_proj {X : Type*} [TopologicalSpace X] {u : X → AngleTorus} {v : X → ℂ}
    (hv : Continuous v) (h : ∀ w, AngleTorus.proj (v w) = u w) {w : X}
    (hu : 𝓝 (u w) ≤ map u (𝓝 w)) : 𝓝 (v w) ≤ map v (𝓝 w) := by
  intro N hN
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chart_proj (u w) (v w)
    (by rw [h w]; exact mem_chart_source ℂ (u w))
  have h1 := hu (image_mem_map (inter_mem hN (hv.continuousAt.eventually hc)))
  have h2 : AngleTorus.proj ⁻¹' (u '' _) ∈ 𝓝 (v w) :=
    AngleTorus.continuous_proj.continuousAt.preimage_mem_nhds (by rw [h w]; exact h1)
  filter_upwards [h2, hc] with y ⟨x, ⟨hx, hxc⟩, he⟩ hyc
  have hxy : v x = y := by
    rw [mem_ofPred_eq, h x, he, hyc] at hxc
    exact (add_right_cancel hxc).symm
  exact hxy ▸ hx

variable {x₀ y₀ : ℝ} {x y : AngleTorus} {u : C(closedBall (0 : ℂ) 1, AngleTorus)}

/-- Off the longitude, a disc that is open at its points over a longitude meets this in the meridian
only. -/
theorem snd_eq_of_isWhitneyDisk
    (hu : IsWhitneyDisk {p : AngleTorus | p.2 = Circle.exp y₀}
      {p : AngleTorus | p.1 = Circle.exp x₀} x y u) {θ : Circle} (hθ : θ ≠ Circle.exp x₀)
    (hopen : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 → (u w).1 = θ → 𝓝 (u w) ≤ map u (𝓝 w))
    (w : closedBall (0 : ℂ) 1) (hw : (u w).1 = θ) : (u w).2 = Circle.exp y₀ := by
  obtain ⟨v, hv, hvi, hvr⟩ := TorusDisk.exists_lift_of_isWhitneyDisk hu
  have h1 : ∀ w, Circle.exp (v w).re = (u w).1 := fun w => congrArg Prod.fst (hv w)
  have h2 : ∀ w, Circle.exp (v w).im = (u w).2 := fun w => congrArg Prod.snd (hv w)
  have hline : ∀ w', (v w').re = (v w).re → (v w').im ≠ y₀ → 𝓝 (v w') ≤ map v (𝓝 w') := by
    intro w' hr hi
    have hθ' : (u w').1 = θ := by rw [← h1, hr, h1, hw]
    refine nhds_le_map_of_proj v.continuous hv (hopen w' ?_ hθ')
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 w'.2) fun hn => ?_
    rcases le_total 0 (w' : ℂ).re with h | h
    · exact hi (hvi w' hn h)
    · exact hθ (by rw [← hθ', ← h1, hvr w' hn h])
  by_contra hne
  have hne' : (v w).im ≠ y₀ := fun h => hne (by rw [← h2, h])
  rcases lt_or_gt_of_ne hne' with h | h
  · refine ne_of_halfLine v.continuous (a := (v w).re + y₀ * I) (q := -I)
      (neg_ne_zero.2 Complex.I_ne_zero) (fun w' b hb he => hline w' ?_ ?_) w (sub_pos.2 h) ?_
    · simp [he]
    · simp [he, hb.ne']
    · apply Complex.ext <;> simp
  · refine ne_of_halfLine v.continuous (a := (v w).re + y₀ * I) (q := I)
      Complex.I_ne_zero (fun w' b hb he => hline w' ?_ ?_) w (sub_pos.2 h) ?_
    · simp [he]
    · simp [he, hb.ne']
    · apply Complex.ext <;> simp

/-- Off the meridian, a disc that is open at its points over a meridian meets this in the longitude
only. -/
theorem fst_eq_of_isWhitneyDisk
    (hu : IsWhitneyDisk {p : AngleTorus | p.2 = Circle.exp y₀}
      {p : AngleTorus | p.1 = Circle.exp x₀} x y u) {θ : Circle} (hθ : θ ≠ Circle.exp y₀)
    (hopen : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 → (u w).2 = θ → 𝓝 (u w) ≤ map u (𝓝 w))
    (w : closedBall (0 : ℂ) 1) (hw : (u w).2 = θ) : (u w).1 = Circle.exp x₀ := by
  obtain ⟨v, hv, hvi, hvr⟩ := TorusDisk.exists_lift_of_isWhitneyDisk hu
  have h1 : ∀ w, Circle.exp (v w).re = (u w).1 := fun w => congrArg Prod.fst (hv w)
  have h2 : ∀ w, Circle.exp (v w).im = (u w).2 := fun w => congrArg Prod.snd (hv w)
  have hline : ∀ w', (v w').im = (v w).im → (v w').re ≠ x₀ → 𝓝 (v w') ≤ map v (𝓝 w') := by
    intro w' hr hi
    have hθ' : (u w').2 = θ := by rw [← h2, hr, h2, hw]
    refine nhds_le_map_of_proj v.continuous hv (hopen w' ?_ hθ')
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 w'.2) fun hn => ?_
    rcases le_total 0 (w' : ℂ).re with h | h
    · exact hθ (by rw [← hθ', ← h2, hvi w' hn h])
    · exact hi (hvr w' hn h)
  by_contra hne
  have hne' : (v w).re ≠ x₀ := fun h => hne (by rw [← h1, h])
  rcases lt_or_gt_of_ne hne' with h | h
  · refine ne_of_halfLine v.continuous (a := x₀ + (v w).im * I) (q := -1)
      (neg_ne_zero.2 one_ne_zero) (fun w' b hb he => hline w' ?_ ?_) w (sub_pos.2 h) ?_
    · simp [he]
    · simp [he, hb.ne']
    · apply Complex.ext <;> simp
  · refine ne_of_halfLine v.continuous (a := x₀ + (v w).im * I) (q := 1)
      one_ne_zero (fun w' b hb he => hline w' ?_ ?_) w (sub_pos.2 h) ?_
    · simp [he]
    · simp [he, hb.ne']
    · apply Complex.ext <;> simp

/-- The angles of countably many points of the circle are countably many. -/
theorem countable_preimage_exp {C : Set Circle} (hC : C.Countable) :
    (Circle.exp ⁻¹' C).Countable := by
  rw [← biUnion_preimage_singleton]
  refine hC.biUnion fun c _ => ?_
  refine (countable_range fun m : ℤ => (c : ℂ).arg + m * (2 * Real.pi)).mono fun t ht => ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((mem_singleton_iff.1 ht).trans (Circle.exp_arg c).symm)
  exact ⟨m, hm.symm⟩

/-- **A disc that is open off a set is nowhere open near the circles.**  Let the set `Q` miss the
points with first angle in `A` or second angle in `B`, and let the disc be open at its inner points
with values off `Q` and off a countable set. Then it is open at no inner point with a value whose
first angle is in `A` or whose second is in `B`. -/
theorem not_nhds_le_map_of_isWhitneyDisk
    (hu : IsWhitneyDisk {p : AngleTorus | p.2 = Circle.exp y₀}
      {p : AngleTorus | p.1 = Circle.exp x₀} x y u) {Q C : Set AngleTorus} (hC : C.Countable)
    (hopen : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 → u w ∉ Q → u w ∉ C →
      𝓝 (u w) ≤ map u (𝓝 w)) {A B : Set Circle} (hA : IsOpen A) (hB : IsOpen B)
    (hQA : ∀ p ∈ Q, p.1 ∉ A) (hQB : ∀ p ∈ Q, p.2 ∉ B) {w : closedBall (0 : ℂ) 1}
    (hw : (u w).1 ∈ A ∨ (u w).2 ∈ B) : ¬ 𝓝 (u w) ≤ map u (𝓝 w) := by
  intro hle
  obtain ⟨v, hv, -, -⟩ := TorusDisk.exists_lift_of_isWhitneyDisk hu
  have h1 : ∀ w, Circle.exp (v w).re = (u w).1 := fun w => congrArg Prod.fst (hv w)
  have h2 : ∀ w, Circle.exp (v w).im = (u w).2 := fun w => congrArg Prod.snd (hv w)
  have hrange : range v ∈ 𝓝 (v w) := mem_of_superset
    (nhds_le_map_of_proj v.continuous hv hle (image_mem_map univ_mem)) (image_subset_range _ _)
  have hexp := Circle.exp.continuous
  -- values with prescribed countable sets of angles avoided
  have key : ∀ {C₁ C₂ : Set Circle}, C₁.Countable → C₂.Countable → ∀ O ∈ 𝓝 (v w),
      ∃ w', v w' ∈ O ∧ (u w').1 ∉ C₁ ∧ (u w').2 ∉ C₂ := by
    intro C₁ C₂ h₁ h₂ O hO
    have hd₁ := (countable_preimage_exp h₁).dense_compl ℝ
    have hd₂ := (countable_preimage_exp h₂).dense_compl ℝ
    have hd := (hd₁.prod hd₂).preimage (f := Complex.equivRealProdCLM.toHomeomorph)
      Complex.equivRealProdCLM.toHomeomorph.isOpenMap
    obtain ⟨p, hp, hpO⟩ := hd.exists_mem_open isOpen_interior
      ⟨v w, mem_interior_iff_mem_nhds.2 (inter_mem hO hrange)⟩
    obtain ⟨hpO, w', rfl⟩ := interior_subset hpO
    exact ⟨w', hpO, h1 w' ▸ hp.1, h2 w' ▸ hp.2⟩
  rcases hw with hw | hw
  · obtain ⟨w', hO, hn₁, hn₂⟩ := key ((hC.image Prod.fst).insert (Circle.exp x₀))
      (countable_singleton (Circle.exp y₀)) _ ((hA.preimage (hexp.comp
        Complex.continuous_re)).mem_nhds (show Circle.exp (v w).re ∈ A from (h1 w).symm ▸ hw))
    have hA' : (u w').1 ∈ A := h1 w' ▸ hO
    exact hn₂ (snd_eq_of_isWhitneyDisk hu (fun h => hn₁ (Or.inl h)) (fun w'' hw'' he =>
      hopen w'' hw'' (fun hQ => hQA _ hQ (he ▸ hA')) fun hC' => hn₁ (Or.inr ⟨_, hC', he⟩)) w' rfl)
  · obtain ⟨w', hO, hn₁, hn₂⟩ := key (countable_singleton (Circle.exp x₀))
      ((hC.image Prod.snd).insert (Circle.exp y₀)) _ ((hB.preimage (hexp.comp
        Complex.continuous_im)).mem_nhds (show Circle.exp (v w).im ∈ B from (h2 w).symm ▸ hw))
    have hB' : (u w').2 ∈ B := h2 w' ▸ hO
    exact hn₁ (fst_eq_of_isWhitneyDisk hu (fun h => hn₂ (Or.inl h)) (fun w'' hw'' he =>
      hopen w'' hw'' (fun hQ => hQB _ hQ (he ▸ hB')) fun hC' => hn₂ (Or.inr ⟨_, hC', he⟩)) w' rfl)

end FurtherProofs.FloerNaturality

end

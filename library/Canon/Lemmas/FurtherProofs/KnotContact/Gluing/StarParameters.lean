/-
The motions that match the ends of discs near a building with those of its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CurveEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarScales

/-!
# Parameters near a building

Let discs converge to a building of framed discs.  There are small motions of the discs of the
building that carry their punctures to those of the converging discs, with dilations for which the
discs come near each other at the ends with a rate.

## Main results

* `KnotContact.Gluing.IsStar.exists_upper_parameters`: the upper disc.
* `KnotContact.Gluing.IsStar.exists_lower_parameters`: the lower discs.
-/

open Set Filter Topology Metric Bornology Asymptotics

namespace KnotContact.Gluing

open Compactness (Cylinders IsEndDisc IsSetting Target TendstoDisc TendstoStar relDist)

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {a : ℕ → StarIndex p k' → ℝ}
  {u : ℕ → ℂ → Phase} {q t r : ℕ → Fin k → ℝ} {s : ℕ → ℝ} {𝒯 : Set Target} {L : Set Phase}
  {N : Phase → Phase} {R : ℝ} {V : Cylinders ν} {δ δ₀ : ℝ} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- The parameters of the motion of the upper disc: translations of the punctures, the dilations of
the necks, and elsewhere dilations that match the ends. -/
theorem IsStar.exists_upper_parameters (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hV : IsSetting 𝒯 L R V) (hr : HasRate 𝒯 L R V δ₀) (hδ₀ : 0 < δ₀)
    (M : StarMap 𝒯 L N V δ δ₀ D E p e T)
    (hu : ∀ m, IsEndDisc (T (s m)) L R V (a m) c (starEnds p e e') (u m))
    (hs : TendstoStar (source p k') (range p) a u D.point D.map (starPoint p E) (lowerMap p E) q t
      (fun m _ => Real.exp (s m)) r) :
    ∃ θ : ℕ → Fin k × Fin 2 ⊕ Unit → ℝ, Tendsto θ atTop (𝓝 0) ∧
      (∀ m j, D.radius * θ m (.inl (j, 0)) = q m j - D.point j) ∧
      (∀ m i, 1 + θ m (.inl (p i, 1)) = t m (p i) / M.scale (s m) i) ∧
      (∀ m, ∀ j ∉ range p, (fun z : ℂ => jetDist ‖z - D.point j‖ D.map
        (fun y => u m (q m j + (1 + θ m (.inl (j, 1)) : ℝ) * (y - D.point j))) z)
          =O[𝓝[upperHalf \ {(D.point j : ℂ)}] (D.point j : ℂ)] fun z => ‖z - D.point j‖ ^ δ₀) ∧
      ∀ m, (fun z : ℂ => jetDist ‖z‖ D.map (fun y => u m ((1 + θ m (.inr ()) : ℝ) * y)) z)
        =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-δ₀) := by
  have hb : Function.Injective D.point := h.isSpread.2.injective
  obtain ⟨hDT, hD⟩ := h.isEndDisc
  obtain ⟨c₀, hc₀, hsep⟩ := exists_separation hb hs
  -- the dilations about the punctures
  have h1 (j : Fin k) : ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 1) ∧
      (∀ i, p i = j → ∀ m, d m = t m j / M.scale (s m) i) ∧
      (j ∉ range p → ∀ m, (fun z : ℂ => jetDist ‖z - D.point j‖ D.map
        (fun y => u m (q m j + d m * (y - D.point j))) z)
          =O[𝓝[upperHalf \ {(D.point j : ℂ)}] (D.point j : ℂ)] fun z => ‖z - D.point j‖ ^ δ₀) := by
    by_cases hj : j ∈ range p
    · obtain ⟨i, rfl⟩ := hj
      exact ⟨_, M.tendsto_div_scale hδ₀ hb h.injective hs i, fun i' hi' m => by
        rw [h.injective hi'], fun hj => absurd (mem_range_self i) hj⟩
    · have h2 := hs.free (.inl ⟨j, hj⟩) hj
      have h3 : ∀ᶠ m in atTop, ∀ᶠ z in 𝓝[upperHalf \ {(q m j : ℂ)}] (q m j : ℂ),
          z ∈ {z | z ∈ upperHalf ∧ ∀ i, z ≠ q m i ∧ r m i ≤ ‖z - q m i‖} := by
        filter_upwards [hsep] with m hm
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (ball_mem_nhds (q m j : ℂ) hc₀)] with z hz hz'
        refine ⟨hz.1, fun i => ?_⟩
        by_cases hi : i = j
        · rw [hi]
          exact ⟨hz.2, (h2 m).2.trans_le (norm_nonneg _)⟩
        · have h3 := norm_sub_le (z - q m i) (z - q m j)
          rw [sub_sub_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            at h3
          have h4 := (hm j).2 i hi
          have h5 := mem_ball_iff_norm.1 hz'
          refine ⟨fun h => ?_, by linarith [(hm i).1]⟩
          rw [h, sub_self, norm_zero] at h3
          rw [h] at h5
          linarith
      have h4 (m : ℕ) : HasCylinderAt 𝒯 L R V (e j) (q m j) (u m) := by
        have h5 := (hu m).hasCylinderAt (h.mem (s m)) (.inl ⟨j, hj⟩)
        rwa [← (h2 m).1] at h5
      obtain ⟨d, hd, hd'⟩ := hs.top.exists_rate hV hr j h3 h4 (hD.hasCylinderAt hDT j)
      exact ⟨d, hd, fun i hi => absurd ⟨i, hi⟩ hj, fun _ m => (hd' m).2⟩
  choose d hd hdp hdr using h1
  -- the dilation at infinity
  have h2 (m : ℕ) : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf,
      z ∈ {z | z ∈ upperHalf ∧ ∀ i, z ≠ q m i ∧ r m i ≤ ‖z - q m i‖} := by
    have h1 (i : Fin k) : ∀ᶠ z : ℂ in cobounded ℂ, max 1 (r m i) ≤ ‖z - q m i‖ :=
      (tendsto_norm_cobounded_atTop.comp
        (tendsto_sub_const_cobounded (q m i : ℂ))).eventually_ge_atTop _
    filter_upwards [mem_inf_of_right (mem_principal_self upperHalf),
      Eventually.filter_mono inf_le_left (eventually_all.2 h1)] with z hz hz'
    refine ⟨hz, fun i => ⟨fun h => ?_, (le_max_right _ _).trans (hz' i)⟩⟩
    have h2 := (le_max_left _ _).trans (hz' i)
    rw [h, sub_self, norm_zero] at h2
    exact h2.not_gt one_pos
  obtain ⟨d', hd', hdr'⟩ := hs.top.exists_rate_top hV hr (.of_forall h2)
    (fun m => (hu m).hasCylinderAtTop (h.mem (s m))) (hD.hasCylinderAtTop hDT)
  have hρ := h.isSpread.1.radius_pos
  refine ⟨fun m => Sum.elim (fun x => if x.2 = 0 then (q m x.1 - D.point x.1) / D.radius else
    d x.1 m - 1) fun _ => d' m - 1, ?_, fun m j => ?_, fun m i => ?_, fun m j hj => ?_, fun m => ?_⟩
  · refine tendsto_pi_nhds.2 ?_
    rintro (⟨j, l⟩ | _)
    · by_cases hl : l = 0
      · simpa [hl] using ((hs.top.tendsto_point j).sub_const (D.point j)).div_const D.radius
      · simpa [hl] using (hd j).sub_const 1
    · simpa using hd'.sub_const 1
  · simp [mul_div_cancel₀ _ hρ.ne']
  · simpa using hdp (p i) i rfl m
  · simpa using hdr j hj m
  · simpa using (hdr' m).2

omit [DecidableEq ι] in
/-- The parameters of the motions of the lower discs. -/
theorem IsStar.exists_lower_parameters (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hV : IsSetting 𝒯 L R V) (hr : HasRate 𝒯 L R V δ₀)
    (hu : ∀ m, IsEndDisc (T (s m)) L R V (a m) c (starEnds p e e') (u m))
    (hs : TendstoStar (source p k') (range p) a u D.point D.map (starPoint p E) (lowerMap p E) q t
      (fun m _ => Real.exp (s m)) r) (i : ι) :
    ∃ θ : ℕ → Fin (k' i) × Fin 2 → ℝ, Tendsto θ atTop (𝓝 0) ∧
      (∀ m l, (E i).radius * θ m (l, 0) =
        (a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) - (E i).point l) ∧
      ∀ m l, (fun z : ℂ => jetDist ‖z - (E i).point l‖ (E i).map (fun y =>
        scaleFibre (Real.exp (s m)) (u m (q m (p i) + t m (p i) *
          (((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) : ℝ) +
            (1 + θ m (l, 1) : ℝ) * (y - (E i).point l))))) z)
          =O[𝓝[upperHalf \ {((E i).point l : ℂ)}] ((E i).point l : ℂ)]
            fun z => ‖z - (E i).point l‖ ^ δ₀ := by
  have hi : p i ∈ range p := mem_range_self i
  have ht (m : ℕ) : 0 < t m (p i) := (hs.pos m _ hi).1
  have hlow := tendstoDisc_lower h.injective hs i
  obtain ⟨hET, hE⟩ := h.isEndDisc_lower i
  have h1 (l : Fin (k' i)) : ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 1) ∧
      ∀ m, (fun z : ℂ => jetDist ‖z - (E i).point l‖ (E i).map (fun y =>
        scaleFibre (Real.exp (s m)) (u m (q m (p i) + t m (p i) *
          (((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) : ℝ) + d m * (y - (E i).point l))))) z)
          =O[𝓝[upperHalf \ {((E i).point l : ℂ)}] ((E i).point l : ℂ)]
            fun z => ‖z - (E i).point l‖ ^ δ₀ := by
    have h2 : ∀ᶠ m in atTop, ∀ᶠ z : ℂ in
        𝓝[upperHalf \ {(((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) : ℝ) : ℂ)}]
          (((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) : ℝ) : ℂ),
        z ∈ {z | z ∈ upperHalf ∧ t m (p i) * ‖z‖ ≤ r m (p i) ∧
          ∀ l, q m (p i) + t m (p i) * z ≠ a m (.inr ⟨i, l⟩)} := by
      have h3 := (hlow.tendsto_point l).abs
      filter_upwards [h3.eventually_lt_const (lt_add_one _),
        (hs.tendsto_radius _ hi).2.eventually_gt_atTop (|(E i).point l| + 1)] with m hm hm'
      have h4 : ∀ᶠ z : ℂ in 𝓝 (((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) : ℝ) : ℂ),
          ‖z‖ < r m (p i) / t m (p i) := by
        refine continuous_norm.continuousAt.eventually_lt_const ?_
        beta_reduce
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hm.trans hm'
      have h5 (l' : Fin (k' i)) (hl : l' ≠ l) :
          ∀ᶠ z : ℂ in 𝓝 (((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) : ℝ) : ℂ),
            q m (p i) + t m (p i) * z ≠ a m (.inr ⟨i, l'⟩) := by
        have h6 : Continuous fun z : ℂ => (q m (p i) : ℂ) + t m (p i) * z := by fun_prop
        refine h6.continuousAt.eventually_ne ?_
        rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Ne, Complex.ofReal_inj,
          mul_div_cancel₀ _ (ht m).ne', add_sub_cancel]
        exact fun h7 => hl (by simpa using (hu m).1 h7.symm)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h4, nhdsWithin_le_nhds
        (eventually_all.2 fun l' => eventually_imp_distrib_left.2 (h5 l'))] with z hz hz' hz''
      refine ⟨hz.1, ?_, fun l' h7 => ?_⟩
      · rw [← le_div_iff₀' (ht m)]
        exact hz'.le
      · by_cases hl : l' = l
        · refine hz.2 ?_
          rw [hl] at h7
          have := Complex.ofReal_ne_zero.2 (ht m).ne'
          rw [mem_singleton_iff]
          push_cast
          rw [← h7]
          field_simp
          ring
        · exact hz'' l' hl h7
    have h3 (m : ℕ) : HasCylinderAt 𝒯 L R V (e' i l) ((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i))
        fun z => scaleFibre (Real.exp (s m)) (u m (q m (p i) + t m (p i) * z)) := by
      have h4 := ((hu m).hasCylinderAt (h.mem (s m)) (.inr ⟨i, l⟩)).comp_affine hV
        (Real.exp_pos (s m)) (ht m) ((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i))
      have h5 (z : ℂ) : (a m (.inr ⟨i, l⟩) : ℂ) +
          t m (p i) * (z - ((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) : ℝ)) =
            q m (p i) + t m (p i) * z := by
        have := Complex.ofReal_ne_zero.2 (ht m).ne'
        push_cast
        field_simp
        ring
      simp only [h5] at h4
      exact h4
    obtain ⟨d, hd, hd'⟩ := hlow.exists_rate hV hr l h2 h3 (hE.hasCylinderAt hET l)
    exact ⟨d, hd, fun m => (hd' m).2⟩
  choose d hd hdr using h1
  have hρ := (h.isSpread_lower i).1.radius_pos
  refine ⟨fun m x => if x.2 = 0 then ((a m (.inr ⟨i, x.1⟩) - q m (p i)) / t m (p i) -
    (E i).point x.1) / (E i).radius else d x.1 m - 1, ?_, fun m l => ?_, fun m l => ?_⟩
  · refine tendsto_pi_nhds.2 fun ⟨l, l'⟩ => ?_
    by_cases hl : l' = 0
    · simpa [hl] using ((hlow.tendsto_point l).sub_const ((E i).point l)).div_const (E i).radius
    · simpa [hl] using (hd l).sub_const 1
  · simp [mul_div_cancel₀ _ hρ.ne']
  · simpa using hdr l m

end KnotContact.Gluing

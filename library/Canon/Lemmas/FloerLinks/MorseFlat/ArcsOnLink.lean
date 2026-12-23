/-
Arcs on links and the segments of drawings that reach the rim of a disc.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FloerLinks.MorseFlat.RimBounds
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.FoamCategories.Lasagna.DrawnLink

/-!
# Arcs on links

An injective arc on a link is run through forwards or backwards by the parameter.  Two arcs from
one point that meet nowhere else are not both forward.  In a drawing of a link that crosses the
rim of a disc transversally some segment outside the disc ends at each point of the link on the
rim.

## Main definitions

* `FloerLinks.MorseFlat.RunsForward`: an arc run through forwards.

## Main results

* `FloerLinks.MorseFlat.runsForward_or`: forwards or backwards.
* `FloerLinks.MorseFlat.RunsForward.of_smul`: the direction from proportional velocities.
* `FloerLinks.MorseFlat.exists_outer_at`: segments outside at the rim.
-/

open Set FoamCat Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.MorseFlat

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 n} {L' : Knot.Link 𝓘(ℝ, R3) R3 m}
  {α β : ℝ → R3}

/-- The arc `α` on the unit interval runs forwards along a component of the link. -/
def RunsForward (L : Knot.Link 𝓘(ℝ, R3) R3 n) (α : ℝ → R3) : Prop :=
  ∃ i u, ContinuousOn u (Icc (0 : ℝ) 1) ∧ StrictMonoOn u (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, L i (u s) = α s

/-- An injective arc on a link runs forwards or backwards. -/
theorem runsForward_or (hc : ContinuousOn α (Icc 0 1)) (hinj : InjOn α (Icc 0 1))
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ L.carrier) :
    RunsForward L α ∨ RunsForward L fun s => α (1 - s) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hLc : ∀ i, Continuous (L i) := fun i => (L.contMDiff i).continuous
  obtain ⟨i, hi⟩ := TangleB.exists_subset_of_isPreconnected
    (isPreconnected_Icc.image α hc) ((nonempty_of_mem h0).image α) (C := fun i => range (L i))
    (fun i => by
      rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
      exact (isCompact_Icc.image (hLc i)).isClosed)
    (fun i j hij => disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ =>
      hij (L.injective (hs.trans ht.symm)).1)
    (by rintro _ ⟨s, hs, rfl⟩; exact hmem s hs)
  set γ : ℝ → R3 := fun t => L i (2 * Real.pi * t)
  obtain ⟨τ, hτ⟩ := TangleB.exists_notMem_iUnion_image (ι := Unit) (γ := γ)
    ((hLc i).comp (by fun_prop))
    (fun t => by simp only [γ, mul_add, mul_one, L.periodic i _])
    (fun a ha b hb hab => by
      obtain ⟨-, k, hk⟩ := L.injective hab
      have hk' : a - b = k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
      have h1 : (k : ℝ) < 1 := by linarith [ha.2, hb.1]
      have h2 : (-1 : ℝ) < k := by linarith [ha.1, hb.2]
      have : k = 0 := by
        have a1 : k < 1 := by exact_mod_cast h1
        have a2 : -1 < k := by exact_mod_cast h2
        omega
      simpa [this, sub_eq_zero] using hk')
    (α := fun _ => α) (fun _ => hc) (fun _ => hinj) (fun _ _ h => absurd (Subsingleton.elim _ _) h)
  set w := 2 * Real.pi * τ
  have hw : L i w ∉ α '' Icc 0 1 := hτ ()
  obtain ⟨f, t₀, t₁, -, -, -, hfc, hdir, -, hf⟩ := TangleB.exists_window
    (γ := L i) (u := w) (v := w + 2 * Real.pi) (hLc i).continuousOn
    (fun a ha b hb hab => by
      obtain ⟨-, k, hk⟩ := L.injective hab
      have h1 : (k : ℝ) < 1 := by nlinarith [ha.2, hb.1, Real.two_pi_pos]
      have h2 : (-1 : ℝ) < k := by nlinarith [ha.1, hb.2, Real.two_pi_pos]
      have : k = 0 := by
        have a1 : k < 1 := by exact_mod_cast h1
        have a2 : -1 < k := by exact_mod_cast h2
        omega
      simpa [this, sub_eq_zero] using hk)
    hc hinj (by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨t, ht⟩ := hi (mem_image_of_mem α hs)
      obtain ⟨t', ht', e⟩ := (L.periodic i).exists_mem_Ico Real.two_pi_pos t w
      refine ⟨t', ⟨ht'.1.lt_of_ne fun e' => hw ⟨s, hs, ?_⟩, ht'.2⟩, e.symm.trans ht⟩
      rw [← ht, e, e'])
    hw (by rw [L.periodic i w]; exact hw)
  rcases hdir with ⟨hm, -⟩ | ⟨ha, -⟩
  · exact .inl ⟨i, f, hfc, hm, hf⟩
  · have hrev : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact .inr ⟨i, fun s => f (1 - s),
      hfc.comp (continuous_const.sub continuous_id).continuousOn hrev,
      fun a ha' b hb' hab => ha (hrev hb') (hrev ha') (by linarith),
      fun s hs => hf _ (hrev hs)⟩

/-- An arc does not run forwards both ways with another from the same first point that it meets
nowhere else. -/
theorem RunsForward.false_of_zero (hα : RunsForward L α) (hβ : RunsForward L β) (h : α 0 = β 0)
    (hmeet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α s = β t → s = 0 ∨ t = 0) : False := by
  obtain ⟨i, u, huc, hum, hu⟩ := hα
  obtain ⟨j, w, hwc, hwm, hw⟩ := hβ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨rfl, k, hk⟩ := L.injective ((hu 0 h0).trans (h.trans (hw 0 h0).symm))
  set M := min (u 1 - u 0) (w 1 - w 0)
  have hM : 0 < M := lt_min (by linarith [hum h0 h1 one_pos]) (by linarith [hwm h0 h1 one_pos])
  obtain ⟨s, hs, hus⟩ := intermediate_value_Icc zero_le_one huc
    (show u 0 + M ∈ Icc (u 0) (u 1) from
      ⟨by linarith, by linarith [min_le_left (u 1 - u 0) (w 1 - w 0)]⟩)
  obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc zero_le_one hwc
    (show w 0 + M ∈ Icc (w 0) (w 1) from
      ⟨by linarith, by linarith [min_le_right (u 1 - u 0) (w 1 - w 0)]⟩)
  have he : α s = β t := by
    rw [← hu s hs, ← hw t ht, hus, hwt, show u 0 + M = (w 0 + M) + k * (2 * Real.pi) by linarith]
    exact (L.periodic i).int_mul k _
  rcases hmeet s hs t ht he with rfl | rfl <;> linarith

/-- Nor with one to the same last point. -/
theorem RunsForward.false_of_one (hα : RunsForward L α) (hβ : RunsForward L β) (h : α 1 = β 1)
    (hmeet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α s = β t → s = 1 ∨ t = 1) : False := by
  obtain ⟨i, u, huc, hum, hu⟩ := hα
  obtain ⟨j, w, hwc, hwm, hw⟩ := hβ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨rfl, k, hk⟩ := L.injective ((hu 1 h1).trans (h.trans (hw 1 h1).symm))
  set M := min (u 1 - u 0) (w 1 - w 0)
  have hM : 0 < M := lt_min (by linarith [hum h0 h1 one_pos]) (by linarith [hwm h0 h1 one_pos])
  obtain ⟨s, hs, hus⟩ := intermediate_value_Icc zero_le_one huc
    (show u 1 - M ∈ Icc (u 0) (u 1) from
      ⟨by linarith [min_le_left (u 1 - u 0) (w 1 - w 0)], by linarith⟩)
  obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc zero_le_one hwc
    (show w 1 - M ∈ Icc (w 0) (w 1) from
      ⟨by linarith [min_le_right (u 1 - u 0) (w 1 - w 0)], by linarith⟩)
  have he : α s = β t := by
    rw [← hu s hs, ← hw t ht, hus, hwt, show u 1 - M = (w 1 - M) + k * (2 * Real.pi) by linarith]
    exact (L.periodic i).int_mul k _
  rcases hmeet s hs t ht he with rfl | rfl <;> linarith

/-- An arc that runs forwards along one link runs so along another that has it, if somewhere
inside the velocities have the same direction. -/
theorem RunsForward.of_smul (hα : RunsForward L α) (hinj : InjOn α (Icc 0 1))
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ L'.carrier)
    (hdir : ∃ s ∈ Ioo (0 : ℝ) 1, ∀ i θ j η, L i θ = α s → L' j η = α s →
      ∃ a : ℝ, 0 < a ∧ deriv (L' j) η = a • deriv (L i) θ) :
    RunsForward L' α := by
  obtain ⟨i, u, huc, hum, hu⟩ := hα
  have hc : ContinuousOn α (Icc 0 1) :=
    ((L.contMDiff i).continuous.comp_continuousOn huc).congr fun s hs => (hu s hs).symm
  refine (runsForward_or hc hinj hmem).resolve_right fun ⟨j, w, hwc, hwm, hw⟩ => ?_
  obtain ⟨s, hs, hdir⟩ := hdir
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hrev : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hw' : ∀ t ∈ Icc (0 : ℝ) 1, L' j (w (1 - t)) = α t := fun t ht => by
    rw [hw _ (hrev ht)]
    simp
  obtain ⟨a, ha, hv⟩ := hdir i (u s) j (w (1 - s)) (hu s hs') (hw' s hs')
  set v := deriv (L' j) (w (1 - s))
  have hd : ∀ {k : ℕ} (K : Knot.Link 𝓘(ℝ, R3) R3 k) l θ,
      HasDerivAt (fun x => inner ℝ (K l x) v) (inner ℝ (deriv (K l) θ) v) θ := fun K l θ => by
    simpa using (((K.contDiff l).differentiable (by simp)) θ).hasDerivAt.inner ℝ
      (hasDerivAt_const θ v)
  have hvv : 0 < inner ℝ v v := real_inner_self_pos.2 (L'.deriv_ne_zero j _)
  have hu' : 0 < inner ℝ (deriv (L i) (u s)) v := by
    rw [show deriv (L i) (u s) = a⁻¹ • v by rw [hv, inv_smul_smul₀ ha.ne'], real_inner_smul_left]
    exact mul_pos (inv_pos.2 ha) hvv
  -- the two functions increase at the point
  have key : ∀ {g : ℝ → ℝ} {d x : ℝ}, HasDerivAt g d x → 0 < d →
      ∀ᶠ y in 𝓝 x, (x < y → g x < g y) ∧ (y < x → g y < g x) := fun {g d x} hg hd => by
    filter_upwards [eventually_nhdsWithin_iff.1
      ((hasDerivAt_iff_tendsto_slope.1 hg).eventually (lt_mem_nhds hd))] with y hy
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> have hp := hy (show y ≠ x by linarith) <;>
      simp only [slope_def_field] at hp
    · linarith [(div_pos_iff_of_pos_right (sub_pos.2 h)).1 hp]
    · rw [div_pos_iff] at hp
      rcases hp with ⟨-, h2⟩ | ⟨h1, -⟩ <;> linarith
  have e₁ : Tendsto u (𝓝[>] s) (𝓝 (u s)) :=
    ((huc.continuousAt (Icc_mem_nhds hs.1 hs.2)).tendsto).mono_left nhdsWithin_le_nhds
  have e₂ : Tendsto (fun t => w (1 - t)) (𝓝[>] s) (𝓝 (w (1 - s))) :=
    (((hwc.continuousAt (x := 1 - s) (Icc_mem_nhds (by linarith [hs.2]) (by linarith [hs.1]))).comp
      (continuous_const.sub continuous_id).continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨k₁, k₂⟩, ht⟩, htlt⟩ := (((e₁.eventually (key (hd L i (u s)) hu')).and
    (e₂.eventually (key (hd L' j _) hvv))).and (Ioo_mem_nhdsGT hs.2)).and
      (self_mem_nhdsWithin (s := Ioi s)) |>.exists
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, ht.1], ht.2.le⟩
  have a₁ := k₁.1 (hum hs' ht' htlt)
  have a₂ := k₂.2 (hwm (hrev ht') (hrev hs') (by linarith [ht.1]))
  rw [hu s hs', hu t ht'] at a₁
  rw [hw' s hs', hw' t ht'] at a₂
  linarith

variable {D : GlFoam.DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {U : Set (ℝ × ℝ)}

variable {r : ℝ}

/-- **Segments at the rim.**  Where the projection of the link crosses the rim transversally a
segment outside the disc ends. -/
theorem exists_outer_at (hr : 0 < r) (hD : Draws D L h)
    (hfit : ∀ e, InDisc D (roundDisc 0 r) e ∨
      segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc 0 r) = ∅)
    (hin : ∀ p, (h p ∈ roundDisc 0 r ↔ p ∈ roundDisc 0 r) ∧
      (h p ∈ interior (roundDisc 0 r) ↔ p ∈ interior (roundDisc 0 r)))
    (htrans : ∀ i θ, planeProj (L i θ) ∈ frontier (roundDisc 0 r) →
      deriv (fun t => L i t 0 ^ 2 + L i t 1 ^ 2) θ ≠ 0)
    {P : ℝ × ℝ} (hP : P ∈ frontier (roundDisc 0 r))
    {x : R3} (hx : x ∈ L.carrier) (hxP : planeProj x = h P) :
    ∃ e, ¬InDisc D (roundDisc 0 r) e ∧ (D.tail e = P ∨ D.head e = P) := by
  classical
  obtain ⟨-, -, comp, u, hu, hjoin, hall, -⟩ := hD
  set V := roundDisc (0 : ℝ × ℝ) r
  have hmemV : ∀ p : ℝ × ℝ, (p ∈ V ↔ discFun 0 r p ≤ 0) ∧ (p ∈ interior V ↔ discFun 0 r p < 0) :=
    fun p => ⟨mem_roundDisc_iff_discFun, mem_interior_iff_discFun hr.ne'⟩
  by_contra hno
  simp only [not_exists, not_and, not_or] at hno
  obtain ⟨i, θ₀, rfl⟩ := mem_iUnion.1 hx
  have hP0 := (mem_frontier_iff_discFun hr.ne').1 hP
  have hP' : P ∉ interior V := fun h' => ((hmemV P).2.1 h').ne hP0
  have hPV : P ∈ V := (hmemV P).1.2 hP0.le
  have hhP : planeProj (L i θ₀) ∈ frontier V := by
    rw [hxP, mem_frontier_iff_discFun hr.ne']
    exact le_antisymm ((hmemV _).1.1 ((hin P).1.2 hPV))
      (not_lt.1 fun h' => hP' ((hin P).2.1 ((hmemV _).2.2 h')))
  refine htrans i θ₀ hhP ?_
  -- the sign of the disc function along segments
  set φ : ℝ → ℝ := fun t => discFun 0 r (planeProj (L i t))
  have hφ₀ : φ θ₀ = 0 := (mem_frontier_iff_discFun hr.ne').1 hhP
  have hφd : deriv (fun t => L i t 0 ^ 2 + L i t 1 ^ 2) θ₀ = deriv φ θ₀ := by
    simp only [φ, discFun, planeProj, Prod.fst_zero, Prod.snd_zero, sub_zero, deriv_sub_const]
  rw [hφd]
  have hsign : ∀ e, ∀ k : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, comp e = i →
      if InDisc D V e then φ (u e t + k * (2 * Real.pi)) ≤ 0
      else 0 ≤ φ (u e t + k * (2 * Real.pi)) := by
    intro e k t ht hi
    have e' : φ (u e t + k * (2 * Real.pi)) =
        discFun 0 r (h (AffineMap.lineMap (D.tail e) (D.head e) t)) := by
      simp only [φ, ← (hu e).2.2 t ht, hi]
      rw [(L.periodic i).int_mul k]
    have hm : AffineMap.lineMap (D.tail e) (D.head e) t ∈ segment ℝ (D.tail e) (D.head e) := by
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    rw [e']
    split_ifs with hd
    · exact (hmemV _).1.1 ((hin _).1.2
        ((strictConvex_roundDisc 0 r).convex.segment_subset hd.1 hd.2 hm))
    · exact not_lt.1 fun h' => eq_empty_iff_forall_notMem.1 ((hfit e).resolve_left hd) _
        ⟨hm, (hin _).2.1 ((hmemV _).2.2 h')⟩
  -- a segment containing the point, and its neighbour
  obtain ⟨e, s, hs, he⟩ := hall i θ₀
  have hes : AffineMap.lineMap (D.tail e) (D.head e) s = P :=
    h.injective (((hu e).2.2 s hs).symm.trans ((congrArg planeProj he).symm.trans hxP))
  obtain ⟨hi, k, hk⟩ := L.injective he
  have hext : ∀ e₁ e₂, ∀ k₁ k₂ : ℤ, ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      comp e₁ = i → comp e₂ = i → 0 < s₁ → s₂ < 1 →
      u e₁ s₁ + k₁ * (2 * Real.pi) = θ₀ → u e₂ s₂ + k₂ * (2 * Real.pi) = θ₀ →
      (InDisc D V e₁ ↔ InDisc D V e₂) → deriv φ θ₀ = 0 := by
    intro e₁ e₂ k₁ k₂ s₁ hs₁ s₂ hs₂ h₁ h₂ p₁ p₂ q₁ q₂ hiff
    have l₁ : u e₁ 0 + k₁ * (2 * Real.pi) < θ₀ := by
      linarith [(hu e₁).2.1 (left_mem_Icc.2 zero_le_one) hs₁ p₁]
    have l₂ : θ₀ < u e₂ 1 + k₂ * (2 * Real.pi) := by
      linarith [(hu e₂).2.1 hs₂ (right_mem_Icc.2 zero_le_one) p₂]
    have hnear : ∀ y ∈ Ioo (u e₁ 0 + k₁ * (2 * Real.pi)) (u e₂ 1 + k₂ * (2 * Real.pi)),
        if InDisc D V e₁ then φ y ≤ 0 else 0 ≤ φ y := by
      intro y hy
      rcases le_total y θ₀ with hle | hle
      · obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hs₁.1 ((hu e₁).1.mono
          (Icc_subset_Icc le_rfl hs₁.2)) (show y - k₁ * (2 * Real.pi) ∈ Icc (u e₁ 0) (u e₁ s₁) from
            ⟨by linarith [hy.1], by linarith⟩)
        have := hsign e₁ k₁ t ⟨ht.1, ht.2.trans hs₁.2⟩ h₁
        rwa [hty, sub_add_cancel] at this
      · obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hs₂.2 ((hu e₂).1.mono
          (Icc_subset_Icc hs₂.1 le_rfl)) (show y - k₂ * (2 * Real.pi) ∈ Icc (u e₂ s₂) (u e₂ 1) from
            ⟨by linarith, by linarith [hy.2]⟩)
        have := hsign e₂ k₂ t ⟨hs₂.1.trans ht.1, ht.2⟩ h₂
        rw [hty, sub_add_cancel] at this
        split_ifs with hd
        · rwa [if_pos (hiff.1 hd)] at this
        · rwa [if_neg (mt hiff.2 hd)] at this
    have hnhds := Ioo_mem_nhds l₁ l₂
    by_cases hd : InDisc D V e₁
    · exact IsLocalMax.deriv_eq_zero (show IsLocalMax φ θ₀ by
        filter_upwards [hnhds] with y hy
        rw [hφ₀]
        simpa [hd] using hnear y hy)
    · exact IsLocalMin.deriv_eq_zero (show IsLocalMin φ θ₀ by
        filter_upwards [hnhds] with y hy
        rw [hφ₀]
        simpa [hd] using hnear y hy)
  have hpar : u e s + k * (2 * Real.pi) = θ₀ := by linarith
  have hall' : ∀ g, D.tail g = P ∨ D.head g = P → InDisc D V g := fun g hg =>
    by_contra fun hn => hg.elim (hno g hn).1 (hno g hn).2
  rcases hs.1.eq_or_lt with rfl | hs0
  · rw [AffineMap.lineMap_apply_zero] at hes
    obtain ⟨g, hg, -⟩ := D.existsUnique_prev e
    obtain ⟨hc, k', hk'⟩ := L.injective (hjoin g e hg.symm)
    exact hext g e (k + k') k 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
      (hc.symm.trans hi.symm) hi.symm one_pos one_pos (by push_cast; linarith) hpar
      (iff_of_true (hall' g (.inr (hg.trans hes))) (hall' e (.inl hes)))
  rcases hs.2.eq_or_lt with rfl | hs1
  · rw [AffineMap.lineMap_apply_one] at hes
    obtain ⟨g, hg, -⟩ := D.existsUnique_next e
    obtain ⟨hc, k', hk'⟩ := L.injective (hjoin e g hg)
    exact hext e g k (k - k') 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
      hi.symm (hc.trans hi.symm) one_pos one_pos hpar (by push_cast; linarith)
      (iff_of_true (hall' e (.inr hes)) (hall' g (.inl (hg.trans hes))))
  exact hext e e k k s hs s hs hi.symm hi.symm hs0 hs1 hpar hpar Iff.rfl

end FloerLinks.MorseFlat

end

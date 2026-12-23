/-
What is seen of discs that converge to a building, from places of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderExponent
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs

/-!
# What a place sees

Discs that converge to a building of two levels may be seen from places of the half plane: in affine
coordinates, with their covectors scaled.  If they converge there, the limit is one of the discs of
the building, a cylinder or a constant map.  A place that runs to the real line or to infinity sees
only what is near its way: a translate of a cylinder at a puncture, at infinity and in the neck
between two discs, and one point elsewhere.

## Main results

* `KnotContact.Compactness.TendstoDisc.tendstoStar`: one disc is a building.
* `KnotContact.Compactness.IsSetting.exists_seen`: what a place sees.
* `KnotContact.Compactness.IsEndDisc.eq_one`: discs that are cylinders on the open half plane.
-/

open Set Filter Topology Bornology Metric

noncomputable section

namespace KnotContact.Compactness

section

variable {α : Type*} {l : Filter α} {x y z : α → Phase}

/-- The triangle inequality for relative distances that tend to zero. -/
theorem tendsto_relDist_trans (hy : ∀ᶠ n in l, (y n).2 ≠ 0) (hz : ∀ᶠ n in l, (z n).2 ≠ 0)
    (h : Tendsto (fun n => relDist (x n) (y n)) l (𝓝 0))
    (h' : Tendsto (fun n => relDist (y n) (z n)) l (𝓝 0)) :
    Tendsto (fun n => relDist (x n) (z n)) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => relDist_nonneg _ _) ?_
    (by simpa using (h.mul (h'.const_add 1)).add h')
  filter_upwards [hy, hz] with n hy hz
  exact relDist_le hy hz _

/-- Covectors near covectors that are not zero are not zero. -/
theorem eventually_ne_zero_of_relDist (hy : ∀ᶠ n in l, (y n).2 ≠ 0)
    (h : Tendsto (fun n => relDist (x n) (y n)) l (𝓝 0)) : ∀ᶠ n in l, (x n).2 ≠ 0 := by
  filter_upwards [hy, h.eventually_lt_const one_pos] with n hy h hx
  have h₁ := norm_snd_sub_le hy (x n)
  rw [hx, zero_sub, norm_neg] at h₁
  exact h₁.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.2 hy) h)

/-- Relative distances that tend to zero may be turned about. -/
theorem tendsto_relDist_symm (hy : ∀ᶠ n in l, (y n).2 ≠ 0)
    (h : Tendsto (fun n => relDist (x n) (y n)) l (𝓝 0)) :
    Tendsto (fun n => relDist (y n) (x n)) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => relDist_nonneg _ _) ?_
    (by simpa using h.const_mul 2)
  filter_upwards [eventually_ne_zero_of_relDist hy h, hy, h.eventually_le_const one_half_pos]
    with n hx hy h
  exact relDist_le_two_mul hx hy h

/-- Convergent covectors have relative distances from the limit that tend to zero. -/
theorem tendsto_relDist_of_tendsto {x₀ : Phase} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun n => relDist (x n) x₀) l (𝓝 0) := by
  have h : Continuous fun x => relDist x x₀ := by
    unfold relDist
    fun_prop
  simpa [relDist, Function.comp_def] using (h.tendsto x₀).comp hx

/-- Small relative distances. -/
theorem tendsto_relDist_zero (h : ∀ ε > 0, ∀ᶠ n in l, relDist (x n) (y n) ≤ ε) :
    Tendsto (fun n => relDist (x n) (y n)) l (𝓝 0) :=
  (nhds_basis_closedBall.tendsto_right_iff).2 fun ε hε => (h ε hε).mono fun n hn => by
    rwa [mem_closedBall_zero_iff, Real.norm_of_nonneg (relDist_nonneg _ _)]

/-- If multiples of convergent covectors converge, so do the factors. -/
theorem exists_tendsto_factor [l.NeBot] {v : α → Phase} {τ : α → ℝ} {x₀ v₀ : Phase}
    (hτ : ∀ᶠ n in l, 0 < τ n) (hx : Tendsto x l (𝓝 x₀)) (hx₀ : x₀.2 ≠ 0) (hv : Tendsto v l (𝓝 v₀))
    (hv₀ : v₀.2 ≠ 0) (h : Tendsto (fun n => relDist (x n) (scaleFibre (τ n) (v n))) l (𝓝 0)) :
    Tendsto τ l (𝓝 (‖x₀.2‖ / ‖v₀.2‖)) ∧ x₀ = scaleFibre (‖x₀.2‖ / ‖v₀.2‖) v₀ := by
  have hv' : ∀ᶠ n in l, (v n).2 ≠ 0 := (continuous_snd.tendsto v₀).comp hv |>.eventually_ne hv₀
  have hτv : ∀ᶠ n in l, (scaleFibre (τ n) (v n)).2 ≠ 0 := by
    filter_upwards [hτ, hv'] with n hτ hn using smul_ne_zero hτ.ne' hn
  have hx' : ∀ᶠ n in l, (x n).2 ≠ 0 := (continuous_snd.tendsto x₀).comp hx |>.eventually_ne hx₀
  have h₁ : Tendsto (fun n => scaleFibre (τ n) (v n)) l (𝓝 x₀) :=
    tendsto_of_relDist hx₀ hτv (tendsto_relDist_trans hx' hτv (tendsto_relDist_symm
      (Eventually.of_forall fun _ => hx₀) (tendsto_relDist_of_tendsto hx)) h)
  have h₂ : Tendsto τ l (𝓝 (‖x₀.2‖ / ‖v₀.2‖)) := by
    refine (h₁.snd_nhds.norm.div hv.snd_nhds.norm (norm_ne_zero_iff.2 hv₀)).congr' ?_
    filter_upwards [hτ, hv'] with n hτ hn
    rw [Pi.div_apply, scaleFibre, norm_smul, Real.norm_of_nonneg hτ.le,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hn)]
  exact ⟨h₂, tendsto_nhds_unique h₁ (hv.fst_nhds.prodMk_nhds (h₂.smul hv.snd_nhds))⟩

end

/-- Points of the open half plane are not real. -/
theorem ne_ofReal_of_im_pos {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z ≠ x := fun h => by
  simp [h] at hz

/-- Points with given coordinates at a place have comparable distances from zero. -/
theorem norm_affine_le {y σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : 0 < z.im) (z' : ℂ) :
    ‖(y + σ * z' : ℂ)‖ ≤ (1 + ‖z' - z‖ / z.im) * ‖(y + σ * z : ℂ)‖ := by
  have h₁ : σ * z.im ≤ ‖(y + σ * z : ℂ)‖ := by
    simpa using Complex.im_le_norm (y + σ * z)
  have h₂ : ‖(σ * (z' - z) : ℂ)‖ ≤ ‖z' - z‖ / z.im * ‖(y + σ * z : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le, div_mul_eq_mul_div, le_div_iff₀ hz]
    nlinarith [norm_nonneg (z' - z)]
  calc ‖(y + σ * z' : ℂ)‖ = ‖(y + σ * z : ℂ) + σ * (z' - z)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- Along an ultrafilter a function converges or leaves all bounded sets. -/
theorem exists_tendsto_or_cobounded {α E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    (l : Ultrafilter α) (f : α → E) : (∃ x, Tendsto f l (𝓝 x)) ∨ Tendsto f l (cobounded E) := by
  by_cases h : ↑(l.map f) ≤ cobounded E
  · exact Or.inr h
  · obtain ⟨s, hs, hsl⟩ := Filter.not_le.1 h
    have hsl' : closure sᶜ ∈ l.map f :=
      mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hsl) subset_closure
    obtain ⟨x, -, hx⟩ := (IsBounded.isCompact_closure
      (isBounded_def.2 (by rwa [compl_compl]))).ultrafilter_le_nhds (l.map f)
        (le_principal_iff.2 hsl')
    exact Or.inl ⟨x, hx⟩

variable {ι κ κ₁ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- Curves near translates of a cylinder, seen from places, tend to a cylinder or to a constant
map. -/
theorem IsSetting.exists_cylinder_or_const (h : IsSetting 𝒯 L R V) {l : Ultrafilter ℕ} {i : ι}
    {y σ τ : ℕ → ℝ} (hσ : ∀ n, 0 < σ n) (hτ : ∀ n, 0 < τ n) {X : ℕ → ℂ → Phase} {W : ℂ → Phase}
    (hW : ∀ z : ℂ, 0 < z.im → (W z).2 ≠ 0 ∧ Tendsto (fun n => X n z) l (𝓝 (W z)))
    (hX : ∀ z : ℂ, 0 < z.im → Tendsto (fun n =>
      relDist (X n z) (scaleFibre (τ n) (V.map i (y n + σ n * z)))) l (𝓝 0)) :
    (∃ i, ∃ x₀ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (V.map i (z - x₀))) ∨
      ∃ y₀, ∀ z : ℂ, 0 < z.im → W z = y₀ := by
  obtain ⟨κ, hκ⟩ := h.map_mul i
  -- in coordinates in which the points converge
  have key {a : ℕ → ℝ} (ha : ∀ᶠ n in l, 0 < a n) {v : ℕ → ℂ → ℂ} {v₀ : ℂ → ℂ}
      (hv : ∀ z : ℂ, 0 < z.im → Tendsto (fun n => v n z) l (𝓝 (v₀ z)) ∧ v₀ z ∈ upperHalf ∧
        v₀ z ≠ 0 ∧ ∀ᶠ n in l, v n z ∈ upperHalf ∧ v n z ≠ 0 ∧ y n + σ n * z = a n * v n z) :
      ∃ ρ₀ > 0, ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (V.map i (v₀ z)) := by
    have h₁ (z : ℂ) (hz : 0 < z.im) := by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hv z hz
      refine exists_tendsto_factor (τ := fun n => τ n * a n ^ κ) (v := fun n => V.map i (v n z)) ?_
        (hW z hz).2 (hW z hz).1 (((h.continuousOn_map i) (v₀ z) ⟨h₃, h₂⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨h₁, h₄.mono fun n hn => ⟨hn.2.1, hn.1⟩⟩))
        (h.map_snd_ne_zero i h₂ h₃) ((hX z hz).congr' ?_)
      · filter_upwards [ha] with n hn using mul_pos (hτ n) (Real.rpow_pos_of_pos hn _)
      · filter_upwards [ha, h₄] with n hn h₅
        rw [h₅.2.2, hκ _ hn _ h₅.1 h₅.2.1, scaleFibre_scaleFibre]
    have hI : (0 : ℝ) < Complex.I.im := by simp
    refine ⟨_, div_pos (norm_pos_iff.2 (hW _ hI).1) (norm_pos_iff.2 (h.map_snd_ne_zero i
      (hv _ hI).2.1 (hv _ hI).2.2.1)), fun z hz => ?_⟩
    rw [tendsto_nhds_unique (h₁ _ hI).1 (h₁ z hz).1]
    exact (h₁ z hz).2
  have hpos {v : ℂ} (hv : 0 < v.im) : v ∈ upperHalf ∧ v ≠ 0 :=
    ⟨hv.le, fun h => by simp [h] at hv⟩
  obtain ⟨x₁, hx₁⟩ | hc := exists_tendsto_or_cobounded l fun n => y n / σ n
  · obtain ⟨ρ₀, hρ, h₁⟩ := key (a := σ) (v := fun n z => (y n / σ n : ℝ) + z)
      (v₀ := fun z => x₁ + z) (Eventually.of_forall hσ) fun z hz =>
        ⟨((Complex.continuous_ofReal.tendsto _).comp hx₁).add_const z, (hpos (by simpa)).1,
          (hpos (by simpa)).2, Eventually.of_forall fun n => ⟨(hpos (by simpa)).1,
            (hpos (by simpa)).2, by
              have : (σ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hσ n).ne'
              push_cast
              field_simp⟩⟩
    exact Or.inl ⟨i, -x₁, ρ₀, hρ, fun z hz => by simpa [add_comm] using h₁ z hz⟩
  · have h₁ : Tendsto (fun n => |y n / σ n|) l atTop := tendsto_norm_cobounded_atTop.comp hc
    have h₂ : ∀ᶠ n in l, y n ≠ 0 := (h₁.eventually_gt_atTop 0).mono fun n hn h => by simp [h] at hn
    -- the sign of the places
    obtain ⟨ε, hε, h₃⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ᶠ n in l, y n = |y n| * ε := by
      obtain h₃ | h₃ := Ultrafilter.eventually_or.1 (h₂.mono fun n hn => lt_or_gt_of_ne hn)
      · exact ⟨-1, by simp, h₃.mono fun n hn => by rw [abs_of_neg hn]; ring⟩
      · exact ⟨1, one_ne_zero, h₃.mono fun n hn => by rw [abs_of_pos hn, mul_one]⟩
    have h₄ : Tendsto (fun n => σ n / |y n|) l (𝓝 0) := by
      refine h₁.inv_tendsto_atTop.congr fun n => ?_
      rw [Pi.inv_apply, abs_div, abs_of_pos (hσ n), inv_div]
    obtain ⟨ρ₀, hρ, h₅⟩ := key (a := fun n => |y n|) (v := fun n z => ε + (σ n / |y n| : ℝ) * z)
      (v₀ := fun _ => ε) (h₂.mono fun n hn => abs_pos.2 hn) fun z hz => by
        refine ⟨?_, by simp [upperHalf], Complex.ofReal_ne_zero.2 hε, ?_⟩
        · simpa using
            (((Complex.continuous_ofReal.tendsto _).comp h₄).mul_const z).const_add (ε : ℂ)
        · filter_upwards [h₂, h₃] with n hn h₃
          have h₆ := abs_pos.2 hn
          have h₇ : (0 : ℝ) < (ε + (σ n / |y n| : ℝ) * z).im := by
            rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
            exact mul_pos (div_pos (hσ n) h₆) hz
          refine ⟨(hpos h₇).1, (hpos h₇).2, ?_⟩
          have h₈ : ((|y n| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₆.ne'
          nth_rw 1 [h₃]
          push_cast
          field_simp
    exact Or.inr ⟨_, h₅⟩

/-- The ends of a disc at its punctures. -/
theorem IsEndDisc.exists_end {T : Target} {b : κ → ℝ} {c : ι} {e : κ → ι} {w : ℂ → Phase}
    (hw : IsEndDisc T L R V b c e w) (i : κ) : ∃ s : ℝ, 0 < s ∧ Tendsto
      (fun z => relDist (w z) (scaleFibre s (V.map (e i) (z - b i))))
        (𝓝[upperHalf \ {(b i : ℂ)}] b i) (𝓝 0) := by
  obtain ⟨-, Z, e', hZ, he, hw⟩ := hw
  rw [← he i]
  exact hw.ends _ (Finset.mem_coe.1 (hZ ▸ mem_range_self i))

/-- The end of a disc at infinity. -/
theorem IsEndDisc.exists_top {T : Target} {b : κ → ℝ} {c : ι} {e : κ → ι} {w : ℂ → Phase}
    (hw : IsEndDisc T L R V b c e w) : ∃ s : ℝ, 0 < s ∧ Tendsto
      (fun z => relDist (w z) (scaleFibre s (V.map c z))) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) :=
  hw.2.choose_spec.choose_spec.2.2.top

/-- Discs are continuous up to the real line off their punctures, and their covectors are not
zero. -/
theorem IsEndDisc.continuousOn {T : Target} {b : κ → ℝ} {c : ι} {e : κ → ι} {w : ℂ → Phase}
    (hw : IsEndDisc T L R V b c e w) : ContinuousOn w {z | z ∈ upperHalf ∧ ∀ i, z ≠ b i} ∧
      ∀ z ∈ upperHalf, (∀ i, z ≠ b i) → (w z).2 ≠ 0 := by
  obtain ⟨-, Z, e', hZ, he, hw⟩ := hw
  have h {z : ℂ} (hz : ∀ i, z ≠ b i) : ∀ a ∈ Z, z ≠ (a : ℂ) := fun a ha => by
    obtain ⟨i, rfl⟩ : a ∈ range b := hZ ▸ Finset.mem_coe.2 ha
    exact hz i
  exact ⟨hw.contDiffOn.continuousOn.mono fun z hz => ⟨h hz.2, hz.1⟩, fun z hz hz' =>
    hw.mapsTo ⟨h hz', hz⟩⟩

section Level

variable {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ → ℝ} {w : ℂ → Phase}
  {l : Filter ℕ} {z : ℕ → ℂ}

/-- At points away from the punctures. -/
theorem TendstoDisc.tendsto_relDist [Finite κ] (hu : TendstoDisc D a u b w) (hl : l ≤ atTop)
    (hz : ∀ i, ∃ t > 0, ∀ᶠ n in l, t ≤ ‖z n - b i‖) (hD : ∀ᶠ n in l, z n ∈ D n) :
    Tendsto (fun n => relDist (u n (z n)) (w (z n))) l (𝓝 0) := by
  choose t ht hz using hz
  obtain ⟨t₀, h₁, h₂⟩ : ∃ t₀ > 0, ∀ i, t₀ ≤ t i := by
    have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, s ≤ t i := eventually_all.2 fun i =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (ht i))
    obtain ⟨s, hs, hs'⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨s, hs', hs⟩
  refine tendsto_relDist_zero fun ε hε => ?_
  filter_upwards [hl (hu.near t₀ h₁ ε hε), hD, eventually_all.2 hz] with n h₃ h₄ h₅
  exact h₃ _ h₄ fun i => (h₂ i).trans (h₅ i)

/-- At points that tend to a puncture. -/
theorem TendstoDisc.tendsto_relDist_point (hu : TendstoDisc D a u b w) (hl : l ≤ atTop) {i : κ}
    (hz : Tendsto z l (𝓝 (b i))) (hD : ∀ᶠ n in l, z n ∈ D n) :
    Tendsto (fun n => relDist (u n (z n)) (w (z n - a n i + b i))) l (𝓝 0) := by
  obtain ⟨t, ht, h⟩ := hu.near_point
  refine tendsto_relDist_zero fun ε hε => ?_
  have h₁ : Tendsto (fun n => z n - a n i) l (𝓝 0) := by
    simpa using hz.sub ((Complex.continuous_ofReal.tendsto _).comp
      ((hu.tendsto_point i).mono_left hl))
  filter_upwards [hl (h ε hε), hD, h₁.norm.eventually_le_const (norm_zero.trans_lt ht)]
    with n h₃ h₄ h₅ using h₃ i _ h₄ h₅

/-- Near a puncture the curves are near translates of a cylinder. -/
theorem TendstoDisc.exists_end (h : IsSetting 𝒯 L R V) {T : Target} {c : ι} {e : κ → ι}
    (hw : IsEndDisc T L R V b c e w) (hu : TendstoDisc D a u b w) (i : κ) :
    ∃ s : ℝ, 0 < s ∧ ∀ {l : Filter ℕ} {z : ℕ → ℂ}, l ≤ atTop → Tendsto z l (𝓝 (b i)) →
      (∀ᶠ n in l, z n ∈ D n ∧ 0 < (z n).im) → Tendsto
        (fun n => relDist (u n (z n)) (scaleFibre s (V.map (e i) (z n - a n i)))) l (𝓝 0) := by
  obtain ⟨s, hs, h₁⟩ := hw.exists_end i
  refine ⟨s, hs, fun {l z} hl hz hD => ?_⟩
  have h₂ : ∀ᶠ n in l, 0 < (z n - a n i + b i).im := hD.mono fun n hn => by simpa using hn.2
  have h₃ : Tendsto (fun n => z n - a n i + b i) l (𝓝[upperHalf \ {(b i : ℂ)}] b i) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h₂.mono fun n hn => ⟨hn.le, ne_ofReal_of_im_pos hn _⟩⟩
    simpa using (hz.sub ((Complex.continuous_ofReal.tendsto _).comp
      ((hu.tendsto_point i).mono_left hl))).add_const (b i : ℂ)
  refine tendsto_relDist_trans (h₂.mono fun n hn => hw.continuousOn.2 _ hn.le fun j =>
    ne_ofReal_of_im_pos hn _) (hD.mono fun n hn => smul_ne_zero hs.ne' ?_)
    (hu.tendsto_relDist_point hl hz (hD.mono fun n hn => hn.1))
    ((h₁.comp h₃).congr fun n => by simp)
  have h₄ : 0 < (z n - a n i).im := by simpa using hn.2
  exact h.map_snd_ne_zero _ h₄.le (by simpa using ne_ofReal_of_im_pos h₄ 0)

/-- Far out the curves are near translates of a cylinder. -/
theorem TendstoDisc.exists_top [Finite κ] (h : IsSetting 𝒯 L R V) {T : Target} {c : ι} {e : κ → ι}
    (hw : IsEndDisc T L R V b c e w) (hu : TendstoDisc D a u b w) :
    ∃ s : ℝ, 0 < s ∧ ∀ {l : Filter ℕ} {z : ℕ → ℂ}, l ≤ atTop → Tendsto z l (cobounded ℂ) →
      (∀ᶠ n in l, z n ∈ D n ∧ 0 < (z n).im) →
        Tendsto (fun n => relDist (u n (z n)) (scaleFibre s (V.map c (z n)))) l (𝓝 0) := by
  obtain ⟨s, hs, h₁⟩ := hw.exists_top
  refine ⟨s, hs, fun {l z} hl hz hD => ?_⟩
  refine tendsto_relDist_trans (hD.mono fun n hn => hw.continuousOn.2 _ hn.2.le fun j =>
    ne_ofReal_of_im_pos hn.2 _) (hD.mono fun n hn => smul_ne_zero hs.ne'
      (h.map_snd_ne_zero _ hn.2.le (by simpa using ne_ofReal_of_im_pos hn.2 0)))
    (hu.tendsto_relDist hl (fun i => ⟨1, one_pos, ?_⟩) (hD.mono fun n hn => hn.1))
    (h₁.comp (tendsto_inf.2 ⟨hz, tendsto_principal.2 (hD.mono fun n hn => hn.2.le)⟩))
  filter_upwards [(tendsto_norm_cobounded_atTop.comp hz).eventually_ge_atTop (1 + ‖(b i : ℂ)‖)]
    with n hn
  have h₂ := norm_sub_norm_le (z n) (b i)
  rw [Function.comp_apply] at hn
  linarith

/-- What is seen of one disc. -/
theorem IsSetting.exists_seen_level (h : IsSetting 𝒯 L R V) [Finite κ] {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) {T : Target} {c : ι} {e : κ → ι} (hw : IsEndDisc T L R V b c e w)
    (hu : TendstoDisc D a u b w) {y σ ρ : ℕ → ℝ} (hpos : ∀ n, 0 < σ n ∧ 0 < ρ n) {W : ℂ → Phase}
    (hW : ∀ z : ℂ, 0 < z.im → (W z).2 ≠ 0 ∧
      Tendsto (fun n => scaleFibre (ρ n) (u n (y n + σ n * z))) l (𝓝 (W z)))
    (hD : ∀ z : ℂ, 0 < z.im → ∀ᶠ n in l, (y n + σ n * z : ℂ) ∈ D n) :
    (∃ y₀ σ₀ ρ₀ : ℝ, 0 < σ₀ ∧ 0 < ρ₀ ∧ Tendsto y l (𝓝 y₀) ∧ Tendsto σ l (𝓝 σ₀) ∧
      Tendsto ρ l (𝓝 ρ₀) ∧ ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (w (y₀ + σ₀ * z))) ∨
    (∃ i, ∃ x₀ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (V.map i (z - x₀))) ∨
      ∃ y₀, ∀ z : ℂ, 0 < z.im → W z = y₀ := by
  have hp (n : ℕ) {z : ℂ} (hz : 0 < z.im) : 0 < (y n + σ n * z : ℂ).im := by
    simpa using mul_pos (hpos n).1 hz
  obtain ⟨ζ, hζ⟩ | hζ := exists_tendsto_or_cobounded l fun n => (y n + σ n * Complex.I : ℂ)
  · have hy : Tendsto y l (𝓝 ζ.re) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto ζ).comp hζ
    have hσ : Tendsto σ l (𝓝 ζ.im) := by
      simpa [Function.comp_def] using (Complex.continuous_im.tendsto ζ).comp hζ
    have hσ₀ : 0 ≤ ζ.im := ge_of_tendsto' hσ fun n => (hpos n).1.le
    have hz (z : ℂ) : Tendsto (fun n => (y n + σ n * z : ℂ)) l (𝓝 (ζ.re + ζ.im * z)) :=
      ((Complex.continuous_ofReal.tendsto _).comp hy).add
        (((Complex.continuous_ofReal.tendsto _).comp hσ).mul_const z)
    by_cases hb : ζ.im = 0 ∧ ∃ i, ζ.re = b i
    · obtain ⟨h₀, i, hi⟩ := hb
      obtain ⟨s, hs, h₁⟩ := hu.exists_end h hw i
      refine Or.inr (h.exists_cylinder_or_const (i := e i) (y := fun n => y n - a n i)
        (fun n => (hpos n).1) (fun n => mul_pos (hpos n).2 hs) hW fun z hz' => ?_)
      refine (h₁ hl (by simpa [h₀, hi] using hz z)
        ((hD z hz').mono fun n hn => ⟨hn, hp n hz'⟩)).congr fun n => ?_
      rw [← relDist_scaleFibre (hpos n).2, scaleFibre_scaleFibre]
      congr 3
      push_cast
      ring
    · have hb' {z : ℂ} (hz : 0 < z.im) : (ζ.re + ζ.im * z : ℂ) ∈ upperHalf ∧
          ∀ i, (ζ.re + ζ.im * z : ℂ) ≠ b i := by
        obtain h₀ | h₀ := hσ₀.eq_or_lt
        · rw [← h₀]
          refine ⟨by simp [upperHalf], fun i hi => hb ⟨h₀.symm, i, ?_⟩⟩
          simpa using congrArg Complex.re hi
        · have h₁ : 0 < (ζ.re + ζ.im * z : ℂ).im := by simpa using mul_pos h₀ hz
          exact ⟨h₁.le, fun i => ne_ofReal_of_im_pos h₁ _⟩
      have h₁ (z : ℂ) (hz' : 0 < z.im) := exists_tendsto_factor (τ := ρ)
        (v := fun n => w (y n + σ n * z)) (Eventually.of_forall fun n => (hpos n).2) (hW z hz').2
        (hW z hz').1 ((hw.continuousOn.1 _ (hb' hz')).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hz z, Eventually.of_forall fun n => ⟨(hp n hz').le, fun i =>
            ne_ofReal_of_im_pos (hp n hz') _⟩⟩)) (hw.continuousOn.2 _ (hb' hz').1 (hb' hz').2) (by
          simp only [relDist_scaleFibre (hpos _).2]
          refine hu.tendsto_relDist hl (fun i => ?_) (hD z hz')
          have h₂ := norm_pos_iff.2 (sub_ne_zero.2 ((hb' hz').2 i))
          exact ⟨_, half_pos h₂, ((hz z).sub_const _).norm.eventually_const_le (half_lt_self h₂)⟩)
      have hI : 0 < Complex.I.im := by simp
      have h₂ (z : ℂ) (hz : 0 < z.im) := (h₁ z hz).2
      have h₃ := (h₁ _ hI).1
      have h₄ := div_pos (norm_pos_iff.2 (hW _ hI).1)
        (norm_pos_iff.2 (hw.continuousOn.2 _ (hb' hI).1 (hb' hI).2))
      generalize ‖(W Complex.I).2‖ / ‖(w (ζ.re + ζ.im * Complex.I)).2‖ = ρ₀ at h₃ h₄
      replace h₂ (z : ℂ) (hz : 0 < z.im) : W z = scaleFibre ρ₀ (w (ζ.re + ζ.im * z)) := by
        rw [tendsto_nhds_unique h₃ (h₁ z hz).1]
        exact h₂ z hz
      obtain h₀ | h₀ := hσ₀.eq_or_lt
      · exact Or.inr (Or.inr ⟨scaleFibre ρ₀ (w ζ.re), fun z hz => by simpa [← h₀] using h₂ z hz⟩)
      · exact Or.inl ⟨_, _, ρ₀, h₀, h₄, hy, hσ, h₃, h₂⟩
  · obtain ⟨s, hs, h₁⟩ := hu.exists_top h hw
    refine Or.inr (h.exists_cylinder_or_const (i := c) (y := y)
      (fun n => (hpos n).1) (fun n => mul_pos (hpos n).2 hs) hW fun z hz' => ?_)
    refine (h₁ hl ?_ ((hD z hz').mono fun n hn => ⟨hn, hp n hz'⟩)).congr fun n => ?_
    · have h₂ : 0 < 1 + ‖Complex.I - z‖ / z.im := by positivity
      refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun n => ?_)
        ((tendsto_norm_cobounded_atTop.comp hζ).atTop_div_const h₂))
      rw [Function.comp_apply, div_le_iff₀' h₂]
      exact norm_affine_le (hpos n).1 hz' _
    · rw [← relDist_scaleFibre (hpos n).2, scaleFibre_scaleFibre]

end Level

/-- Sequences that converge along a finer filter have convergent subsequences. -/
theorem exists_strictMono_tendsto {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {f : ℕ → E} {x : E} (h : Tendsto f l (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => f (φ n)) atTop (𝓝 x) :=
  (h.mapClusterPt.mono hl).tendsto_subseq

variable {T : ℕ → Target} {T' : Target} {T'' : κ₁ → Target} {f : κ → κ₁} {A : Set κ₁} {e : κ → ι}
  {e₁ : κ₁ → ι} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ₁ → ℝ} {w : ℂ → Phase} {b' : κ → ℝ}
  {w' : κ₁ → ℂ → Phase} {q t s r : ℕ → κ₁ → ℝ} {c : ι}

/-- Discs that converge to one disc converge to a building without lower discs. -/
theorem TendstoDisc.tendstoStar {b : κ → ℝ}
    (h : TendstoDisc (fun n => {z | z ∈ upperHalf ∧ ∀ i, z ≠ a n i}) a u b w) :
    TendstoStar id ∅ a u b w b' (fun _ => w) a (fun _ _ => 1) (fun _ _ => 1) fun _ _ => 0 where
  pos _ _ hi := absurd hi (notMem_empty _)
  tendsto_radius _ hi := absurd hi (notMem_empty _)
  existsUnique i _ := ⟨i, rfl, fun _ => id⟩
  free _ _ _ := ⟨rfl, rfl⟩
  top := by simpa using h
  lower _ hi := absurd hi (notMem_empty _)

/-- In the neck between two discs of a building the curves are near translates of one cylinder. -/
theorem IsSetting.exists_neck (h : IsSetting 𝒯 L R V) [Finite κ] [Finite κ₁]
    (hw : IsEndDisc T' L R V b c e₁ w) (hu : TendstoStar f A a u b w b' w' q t s r) {i : κ₁}
    (hi : i ∈ A)
    (hw' : IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i)) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ {l : Filter ℕ} {z : ℕ → ℂ}, l ≤ atTop → (∀ n, 0 < (z n).im) →
      Tendsto z l (𝓝 0) → Tendsto (fun n => ‖z n‖ / t n i) l atTop →
        Tendsto (fun n => relDist (u n (q n i + z n)) (scaleFibre s₀ (V.map (e₁ i) (z n)))) l
          (𝓝 0) := by
  have hi' (n : ℕ) := hu.pos n i hi
  obtain ⟨s₀, hs₀, h₁⟩ := hu.top.exists_end h hw i
  obtain ⟨s₁, hs₁, h₂⟩ := (hu.lower i hi).exists_top h hw'
  obtain ⟨k, hk⟩ := h.map_mul (e₁ i)
  have hV {z : ℂ} (hz : 0 < z.im) : (V.map (e₁ i) z).2 ≠ 0 :=
    h.map_snd_ne_zero _ hz.le (by simpa using ne_ofReal_of_im_pos hz 0)
  have hc (n : ℕ) : 0 < (s n i)⁻¹ * (s₁ * (t n i)⁻¹ ^ k) := mul_pos (inv_pos.2 (hi' n).2.1)
    (mul_pos hs₁ (Real.rpow_pos_of_pos (inv_pos.2 (hi' n).1) _))
  -- outside the half circle between the levels
  have key₁ {l : Filter ℕ} {z : ℕ → ℂ} (hl : l ≤ atTop) (hz : ∀ n, 0 < (z n).im)
      (hz₀ : Tendsto z l (𝓝 0)) (hr : ∀ᶠ n in l, r n i ≤ ‖z n‖) :
      Tendsto (fun n => relDist (u n (q n i + z n)) (scaleFibre s₀ (V.map (e₁ i) (z n)))) l
        (𝓝 0) := by
    have hq (j : κ₁) : Tendsto (fun n => (q n j : ℂ)) l (𝓝 (b j)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((hu.top.tendsto_point j).mono_left hl)
    have h₃ : Tendsto (fun n => q n i + z n) l (𝓝 (b i)) := by simpa using (hq i).add hz₀
    refine (h₁ hl h₃ ?_).congr fun n => by rw [add_sub_cancel_left]
    have h₄ : ∀ᶠ n in l, ∀ j, r n j ≤ ‖q n i + z n - q n j‖ := eventually_all.2 fun j => by
      obtain rfl | hj := eq_or_ne j i
      · simpa using hr
      · have h₅ : 0 < ‖(b i - b j : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h =>
          hj (hw.1 (Complex.ofReal_injective h)).symm)
        have h₆ : ∀ᶠ n in l, r n j ≤ ‖(b i - b j : ℂ)‖ / 2 := by
          by_cases hA : j ∈ A
          · exact hl ((hu.tendsto_radius j hA).1.eventually_le_const (half_pos h₅))
          · obtain ⟨j, rfl, -⟩ := hu.existsUnique j hA
            exact Eventually.of_forall fun n => by
              rw [(hu.free j hA n).2]
              exact (half_pos h₅).le
        filter_upwards [h₆, (h₃.sub (hq j)).norm.eventually_const_le (half_lt_self h₅)]
          with n h₆ h₇ using h₆.trans h₇
    filter_upwards [h₄] with n hn
    have h₅ : 0 < (q n i + z n).im := by simpa using hz n
    exact ⟨⟨h₅.le, fun j => ⟨ne_ofReal_of_im_pos h₅ _, hn j⟩⟩, h₅⟩
  -- inside
  have key₂ {l : Filter ℕ} {z : ℕ → ℂ} (hl : l ≤ atTop) (hz : ∀ n, 0 < (z n).im)
      (hz₀ : Tendsto (fun n => ‖z n‖ / t n i) l atTop) (hr : ∀ᶠ n in l, ‖z n‖ ≤ r n i) :
      Tendsto (fun n => relDist (u n (q n i + z n)) (scaleFibre ((s n i)⁻¹ * (s₁ * (t n i)⁻¹ ^ k))
        (V.map (e₁ i) (z n)))) l (𝓝 0) := by
    have h₃ (n : ℕ) : t n i * (((t n i)⁻¹ : ℝ) * z n) = z n := by
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hi' n).1.ne', Complex.ofReal_one,
        one_mul]
    have h₄ (n : ℕ) : ‖(((t n i)⁻¹ : ℝ) * z n : ℂ)‖ = ‖z n‖ / t n i := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hi' n).1).le,
        div_eq_inv_mul]
    refine (h₂ (z := fun n => ((t n i)⁻¹ : ℝ) * z n) hl
      (tendsto_norm_atTop_iff_cobounded.1 (by simpa only [h₄] using hz₀)) ?_).congr fun n => ?_
    · filter_upwards [hr] with n hn
      have h₅ : 0 < (((t n i)⁻¹ : ℝ) * z n : ℂ).im := by
        rw [Complex.im_ofReal_mul]
        exact mul_pos (inv_pos.2 (hi' n).1) (hz n)
      refine ⟨⟨h₅.le, by rwa [h₄, mul_div_cancel₀ _ (hi' n).1.ne'], fun j _ => ?_⟩, h₅⟩
      rw [h₃]
      exact ne_ofReal_of_im_pos (by simpa using hz n) _
    · rw [h₃, hk _ (inv_pos.2 (hi' n).1) _ (hz n).le (by simpa using ne_ofReal_of_im_pos (hz n) 0),
        scaleFibre_scaleFibre, ← relDist_scaleFibre (inv_pos.2 (hi' n).2.1), scaleFibre_scaleFibre,
        scaleFibre_scaleFibre, inv_mul_cancel₀ (hi' n).2.1.ne']
      simp [scaleFibre]
  -- the two factors
  have key₃ : Tendsto (fun n => |(s n i)⁻¹ * (s₁ * (t n i)⁻¹ ^ k) / s₀ - 1|) atTop (𝓝 0) := by
    have hI (n : ℕ) : 0 < (r n i * Complex.I : ℂ).im := by simpa using (hi' n).2.2
    have hn (n : ℕ) : ‖(r n i * Complex.I : ℂ)‖ = r n i := by
      simp [abs_of_pos (hi' n).2.2]
    have h₃ := key₁ le_rfl hI (tendsto_zero_iff_norm_tendsto_zero.2
      (by simpa only [hn] using (hu.tendsto_radius i hi).1))
      (Eventually.of_forall fun n => (hn n).ge)
    have h₄ := key₂ le_rfl hI (by simpa only [hn] using (hu.tendsto_radius i hi).2)
      (Eventually.of_forall fun n => (hn n).le)
    have h₅ : ∀ᶠ n in atTop, (scaleFibre s₀ (V.map (e₁ i) (r n i * Complex.I))).2 ≠ 0 :=
      Eventually.of_forall fun n => smul_ne_zero hs₀.ne' (hV (hI n))
    exact (tendsto_relDist_trans (eventually_ne_zero_of_relDist h₅ h₃) h₅ (tendsto_relDist_symm
      (Eventually.of_forall fun n => smul_ne_zero (hc n).ne' (hV (hI n))) h₄) h₃).congr fun n =>
        relDist_scaleFibre_self (hV (hI n)) _ hs₀
  refine ⟨s₀, hs₀, fun {l z} hl hz hz₀ hz₁ => (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_⟩
  obtain h₃ | h₃ := Ultrafilter.eventually_or.1
    (Eventually.of_forall (f := (g : Filter ℕ)) fun n => le_total (r n i) ‖z n‖)
  · exact key₁ (hg.trans hl) hz (hz₀.mono_left hg) h₃
  · exact tendsto_relDist_trans (Eventually.of_forall fun n => smul_ne_zero (hc n).ne' (hV (hz n)))
      (Eventually.of_forall fun n => smul_ne_zero hs₀.ne' (hV (hz n)))
      (key₂ (hg.trans hl) hz (hz₁.mono_left hg) h₃) ((key₃.mono_left (hg.trans hl)).congr fun n =>
        (relDist_scaleFibre_self (hV (hz n)) _ hs₀).symm)

/-- What a place sees along an ultrafilter: one of the discs of the building, if the place converges
there, and a cylinder or one point otherwise. -/
theorem IsSetting.seen_ultrafilter (h : IsSetting 𝒯 L R V) [Finite κ] [Finite κ₁]
    (hw : IsEndDisc T' L R V b c e₁ w)
    (hw' : ∀ i ∈ A,
      IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    (hu : TendstoStar f A a u b w b' w' q t s r) {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    {y σ ρ : ℕ → ℝ} (hpos : ∀ n, 0 < σ n ∧ 0 < ρ n) {W : ℂ → Phase}
    (hW : ∀ z : ℂ, 0 < z.im → (W z).2 ≠ 0 ∧
      Tendsto (fun n => scaleFibre (ρ n) (u n (y n + σ n * z))) l (𝓝 (W z))) :
    (∃ y₀ σ₀ ρ₀ : ℝ, 0 < σ₀ ∧ 0 < ρ₀ ∧ Tendsto y l (𝓝 y₀) ∧ Tendsto σ l (𝓝 σ₀) ∧
      Tendsto ρ l (𝓝 ρ₀) ∧ ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (w (y₀ + σ₀ * z))) ∨
    (∃ i ∈ A, ∃ y₀ σ₀ ρ₀ : ℝ, 0 < σ₀ ∧ 0 < ρ₀ ∧
      Tendsto (fun n => (y n - q n i) / t n i) l (𝓝 y₀) ∧
      Tendsto (fun n => σ n / t n i) l (𝓝 σ₀) ∧ Tendsto (fun n => ρ n / s n i) l (𝓝 ρ₀) ∧
      ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (w' i (y₀ + σ₀ * z))) ∨
    (∃ i, ∃ x₀ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (V.map i (z - x₀))) ∨
      ∃ y₀, ∀ z : ℂ, 0 < z.im → W z = y₀ := by
  have hp (n : ℕ) {z : ℂ} (hz : 0 < z.im) : 0 < (y n + σ n * z : ℂ).im := by
    simpa using mul_pos (hpos n).1 hz
  by_cases h₁ : ∀ z : ℂ, 0 < z.im → ∀ᶠ n in l, ∀ i, r n i ≤ ‖(y n + σ n * z : ℂ) - q n i‖
  · exact (h.exists_seen_level hl hw hu.top hpos hW fun z hz => (h₁ z hz).mono fun n hn =>
      ⟨(hp n hz).le, fun i => ⟨ne_ofReal_of_im_pos (hp n hz) _, hn i⟩⟩).imp_right Or.inr
  -- otherwise the place is near a point where a lower disc hangs
  push Not at h₁
  obtain ⟨z₀, hz₀, h₁⟩ := h₁
  rw [Ultrafilter.eventually_exists_iff] at h₁
  obtain ⟨i, h₁⟩ := h₁
  have hi : i ∈ A := by
    by_contra hi
    obtain ⟨j, rfl, -⟩ := hu.existsUnique i hi
    obtain ⟨n, hn⟩ := h₁.exists
    rw [(hu.free j hi n).2] at hn
    exact hn.not_ge (norm_nonneg _)
  have hi' (n : ℕ) := hu.pos n i hi
  by_cases h₂ : ∀ z : ℂ, 0 < z.im → ∀ᶠ n in l, ‖(y n + σ n * z : ℂ) - q n i‖ ≤ r n i
  · have h₃ (n : ℕ) (z : ℂ) :
        q n i + t n i * (((y n - q n i) / t n i : ℝ) + (σ n / t n i : ℝ) * z) = y n + σ n * z := by
      have := Complex.ofReal_ne_zero.2 (hi' n).1.ne'
      push_cast
      field_simp
      ring
    have h₄ (z : ℂ) (hz : 0 < z.im) : ∀ᶠ n in l,
        (((y n - q n i) / t n i : ℝ) + (σ n / t n i : ℝ) * z : ℂ) ∈ {z | z ∈ upperHalf ∧
          t n i * ‖z‖ ≤ r n i ∧ ∀ j, f j = i → q n i + t n i * z ≠ a n j} := by
      filter_upwards [h₂ z hz] with n hn
      refine ⟨?_, ?_, fun j _ => ?_⟩
      · simpa [upperHalf] using mul_nonneg (div_pos (hpos n).1 (hi' n).1).le hz.le
      · rw [← h₃, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hi' n).1.le] at hn
        exact hn
      · rw [h₃]
        exact ne_ofReal_of_im_pos (hp n hz) _
    exact Or.inr ((h.exists_seen_level hl (hw' i hi) (hu.lower i hi)
      (y := fun n => (y n - q n i) / t n i) (σ := fun n => σ n / t n i) (ρ := fun n => ρ n / s n i)
      (fun n => ⟨div_pos (hpos n).1 (hi' n).1, div_pos (hpos n).2 (hi' n).2.1⟩)
      (fun z hz => ⟨(hW z hz).1, (hW z hz).2.congr fun n => by
        rw [scaleFibre_scaleFibre, div_mul_cancel₀ _ (hi' n).2.1.ne', h₃]⟩) h₄).imp_left
          fun h₂ => ⟨i, hi, h₂⟩)
  -- the place is in the neck between the two discs
  push Not at h₂
  obtain ⟨z₁, hz₁, h₂⟩ := h₂
  refine Or.inr (Or.inr ?_)
  obtain ⟨s₀, hs₀, h₃⟩ := h.exists_neck hw hu hi (hw' i hi)
  refine h.exists_cylinder_or_const (i := e₁ i) (y := fun n => y n - q n i) (fun n => (hpos n).1)
    (fun n => mul_pos (hpos n).2 hs₀) hW fun z hz => ?_
  have h₄ (n : ℕ) (z : ℂ) : ((y n - q n i : ℝ) + σ n * z : ℂ) = y n + σ n * z - q n i := by
    push_cast
    ring
  have h₅ (n : ℕ) : 0 < ((y n - q n i : ℝ) + σ n * z : ℂ).im := by
    simpa [h₄] using hp n hz
  refine (h₃ hl h₅ ?_ ?_).congr fun n => ?_
  · refine squeeze_zero_norm' (a := fun n => (1 + ‖z - z₀‖ / z₀.im) * r n i) ?_
      (by simpa using ((hu.tendsto_radius i hi).1.mono_left hl).const_mul (1 + ‖z - z₀‖ / z₀.im))
    filter_upwards [h₁] with n hn
    rw [← h₄] at hn
    exact (norm_affine_le (hpos n).1 hz₀ z).trans (mul_le_mul_of_nonneg_left hn.le (by positivity))
  · have h₆ : 0 < 1 + ‖z₁ - z‖ / z.im := by positivity
    have h₉ := ((hu.tendsto_radius i hi).2.mono_left hl).atTop_div_const h₆
    refine tendsto_atTop_mono' _ ?_ h₉
    filter_upwards [h₂] with n hn
    rw [← h₄] at hn
    have h₇ := hn.le.trans (norm_affine_le (hpos n).1 hz z₁)
    have h₈ := (hi' n).1
    rw [div_right_comm]
    gcongr
    rwa [div_le_iff₀' h₆]
  · rw [← relDist_scaleFibre (hpos n).2, scaleFibre_scaleFibre, h₄, add_sub_cancel]

/-- **What a place sees.**  Discs that converge to a building of two levels and are seen from places
with the coordinates `(z - y n) / σ n` converge there, if at all, to one of its discs, to a cylinder
or to a constant map. -/
theorem IsSetting.exists_seen (h : IsSetting 𝒯 L R V) [Finite κ] [Finite κ₁]
    (hw : T' ∈ 𝒯 ∧ IsEndDisc T' L R V b c e₁ w)
    (hw' : ∀ i ∈ A, T'' i ∈ 𝒯 ∧
      IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    (hu : TendstoStar f A a u b w b' w' q t s r) {y σ ρ : ℕ → ℝ} (hpos : ∀ n, 0 < σ n ∧ 0 < ρ n)
    {W : ℂ → Phase} (hW : ∀ z : ℂ, 0 < z.im → (W z).2 ≠ 0)
    (hlim : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n => scaleFibre (ρ n) (u n (y n + σ n * z))) atTop (𝓝 (W z))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ y₀ σ₀ ρ₀ : ℝ, 0 < σ₀ ∧ 0 < ρ₀ ∧ Tendsto (fun n => y (φ n)) atTop (𝓝 y₀) ∧
          Tendsto (fun n => σ (φ n)) atTop (𝓝 σ₀) ∧ Tendsto (fun n => ρ (φ n)) atTop (𝓝 ρ₀) ∧
          ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (w (y₀ + σ₀ * z))) ∨
        (∃ i ∈ A, ∃ y₀ σ₀ ρ₀ : ℝ, 0 < σ₀ ∧ 0 < ρ₀ ∧
          Tendsto (fun n => (y (φ n) - q (φ n) i) / t (φ n) i) atTop (𝓝 y₀) ∧
          Tendsto (fun n => σ (φ n) / t (φ n) i) atTop (𝓝 σ₀) ∧
          Tendsto (fun n => ρ (φ n) / s (φ n) i) atTop (𝓝 ρ₀) ∧
          ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (w' i (y₀ + σ₀ * z))) ∨
        (∃ i, ∃ x₀ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ z : ℂ, 0 < z.im → W z = scaleFibre ρ₀ (V.map i (z - x₀))) ∨
        ∃ y₀, ∀ z : ℂ, 0 < z.im → W z = y₀) := by
  obtain ⟨y₀, σ₀, ρ₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ | ⟨i, hi, y₀, σ₀, ρ₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ | h₁ :=
    h.seen_ultrafilter hw.2 (fun i hi => (hw' i hi).2) hu Nat.hyperfilter_le_atTop hpos
      fun z hz => ⟨hW z hz, (hlim z hz).mono_left Nat.hyperfilter_le_atTop⟩
  · obtain ⟨φ, hφ, h₇⟩ := exists_strictMono_tendsto Nat.hyperfilter_le_atTop
      (h₃.prodMk_nhds (h₄.prodMk_nhds h₅))
    exact ⟨φ, hφ, Or.inl ⟨y₀, σ₀, ρ₀, h₁, h₂, h₇.fst_nhds, h₇.snd_nhds.fst_nhds,
      h₇.snd_nhds.snd_nhds, h₆⟩⟩
  · obtain ⟨φ, hφ, h₇⟩ := exists_strictMono_tendsto Nat.hyperfilter_le_atTop
      (h₃.prodMk_nhds (h₄.prodMk_nhds h₅))
    exact ⟨φ, hφ, Or.inr (Or.inl ⟨i, hi, y₀, σ₀, ρ₀, h₁, h₂, h₇.fst_nhds, h₇.snd_nhds.fst_nhds,
      h₇.snd_nhds.snd_nhds, h₆⟩)⟩
  · exact ⟨id, strictMono_id, Or.inr (Or.inr h₁)⟩

/-- Cylinders have no limits at their ends. -/
theorem IsSetting.not_tendsto_relDist_map (h : IsSetting 𝒯 L R V) (i : ι) {α : Type*} {l : Filter α}
    [l.NeBot] {a : α → ℝ} (ha : Tendsto a l (𝓝[>] 0) ∨ Tendsto a l atTop) {τ : ℝ} (hτ : 0 < τ)
    {x : α → Phase} {x₀ : Phase} (hx : Tendsto x l (𝓝 x₀)) (hx₀ : x₀.2 ≠ 0) :
    ¬ Tendsto (fun n => relDist (x n) (scaleFibre τ (V.map i (a n * Complex.I)))) l (𝓝 0) := by
  obtain ⟨k, hk, hV⟩ := h.exists_exponent i
  intro h₁
  have ha' : ∀ᶠ n in l, 0 < a n := by
    obtain ha | ha := ha
    · exact ha.eventually self_mem_nhdsWithin
    · exact ha.eventually_gt_atTop 0
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have hI' := h.map_snd_ne_zero i hI Complex.I_ne_zero
  obtain ⟨h₂, -⟩ := exists_tendsto_factor (τ := fun n => τ * a n ^ k)
    (v := fun _ => V.map i Complex.I)
    (ha'.mono fun n hn => mul_pos hτ (Real.rpow_pos_of_pos hn _)) hx hx₀ tendsto_const_nhds hI'
    (h₁.congr' (ha'.mono fun n hn => by
      rw [hV _ hn _ hI Complex.I_ne_zero, scaleFibre_scaleFibre]))
  have h₃ := (((Real.continuousAt_log (div_pos (norm_pos_iff.2 hx₀)
    (norm_pos_iff.2 hI')).ne').tendsto.comp h₂).sub_const (Real.log τ)).div_const k
  replace h₃ := h₃.congr' (ha'.mono fun n hn => by
    rw [Function.comp_apply, Real.log_mul hτ.ne' (Real.rpow_pos_of_pos hn _).ne', Real.log_rpow hn,
      add_sub_cancel_left, mul_div_cancel_left₀ _ hk])
  obtain ha | ha := ha
  · exact not_tendsto_nhds_of_tendsto_atBot (Real.tendsto_log_nhdsGT_zero.comp ha) _ h₃
  · exact not_tendsto_nhds_of_tendsto_atTop (Real.tendsto_log_atTop.comp ha) _ h₃

/-- The imaginary axis runs to infinity in the half plane. -/
theorem tendsto_mul_I : Tendsto (fun a : ℝ => (a * Complex.I : ℂ)) atTop
    (cobounded ℂ ⊓ 𝓟 upperHalf) := by
  refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
  · simpa using tendsto_abs_atTop_atTop
  · filter_upwards [eventually_ge_atTop 0] with a ha
    simpa [upperHalf] using ha

/-- A disc that on the open half plane is a cylinder in a coordinate `v`, with one end of the
cylinder at the real point `x₀`, has one puncture. -/
theorem IsEndDisc.eq_one_of_eq (h : IsSetting 𝒯 L R V) {m : ℕ} {b : Fin m → ℝ} {e : Fin m → ι}
    (hw : IsEndDisc T' L R V b c e w) {i : ι} {x₀ ρ₀ : ℝ} (hρ : 0 < ρ₀) {v : ℂ → ℂ} {a : ℝ → ℝ}
    (hV : ∀ z : ℂ, 0 < z.im → 0 < (v z).im ∧ w z = scaleFibre ρ₀ (V.map i (v z)))
    (hv : ∀ x : ℝ, x ≠ x₀ → ∃ y : ℝ, y ≠ 0 ∧ Tendsto v (𝓝 x) (𝓝 y))
    (hva : ∀ t : ℝ, 0 < t → v (x₀ + t * Complex.I) = a t * Complex.I)
    (ha : Tendsto a (𝓝[>] 0) (𝓝[>] 0) ∨ Tendsto a (𝓝[>] 0) atTop) : m = 1 := by
  have him {x t : ℝ} (ht : 0 < t) : 0 < (x + t * Complex.I : ℂ).im := by simpa using ht
  have hlim (x : ℝ) : Tendsto (fun t : ℝ => (x + t * Complex.I : ℂ)) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous fun t : ℝ => (x + t * Complex.I : ℂ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  -- the end of the cylinder is a puncture
  obtain ⟨j, rfl⟩ : ∃ j, b j = x₀ := by
    by_contra! hb
    have h₂ : (x₀ : ℂ) ∈ upperHalf ∧ ∀ j, (x₀ : ℂ) ≠ b j :=
      ⟨by simp [upperHalf], fun j h => hb j (Complex.ofReal_injective h).symm⟩
    refine h.not_tendsto_relDist_map i ha hρ
      ((hw.continuousOn.1 _ h₂).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim x₀, ?_⟩))
      (hw.continuousOn.2 _ h₂.1 h₂.2) (tendsto_const_nhds.congr' ?_)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact ⟨(him ht).le, fun j => ne_ofReal_of_im_pos (him ht) _⟩
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [(hV _ (him ht)).2, hva t ht, relDist]
  -- there is no other one
  have h₂ (k : Fin m) : b k = b j := by
    by_contra hk
    obtain ⟨s, hs, h₃⟩ := hw.exists_end k
    obtain ⟨y, hy, h₄⟩ := hv _ hk
    have h₅ : (y : ℂ) ∈ upperHalf ∧ (y : ℂ) ≠ 0 :=
      ⟨by simp [upperHalf], Complex.ofReal_ne_zero.2 hy⟩
    have h₆ : Tendsto (fun t : ℝ => w (b k + t * Complex.I)) (𝓝[>] 0)
        (𝓝 (scaleFibre ρ₀ (V.map i y))) := by
      have h₆ := ((h.continuousOn_map i) _ ⟨h₅.2, h₅.1⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h₄.comp (hlim (b k)), by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have h₇ := (hV _ (him (x := b k) ht)).1
          exact ⟨by simpa using ne_ofReal_of_im_pos h₇ 0, h₇.le⟩⟩)
      refine (h₆.fst_nhds.prodMk_nhds (h₆.snd_nhds.const_smul ρ₀)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [(hV _ (him ht)).2]
      rfl
    refine h.not_tendsto_relDist_map (e k) (Or.inl tendsto_id) hs h₆
      (smul_ne_zero hρ.ne' (h.map_snd_ne_zero _ h₅.1 h₅.2)) ((h₃.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim (b k), ?_⟩)).congr fun t => by simp)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ⟨(him ht).le, ne_ofReal_of_im_pos (him ht) _⟩
  exact Fintype.card_fin m ▸ Fintype.card_eq_one_iff.2 ⟨j, fun k => hw.1 (h₂ k)⟩

/-- A disc that is a cylinder on the open half plane has one puncture, and none is constant
there. -/
theorem IsEndDisc.eq_one (h : IsSetting 𝒯 L R V) {m : ℕ} {b : Fin m → ℝ}
    {e : Fin m → ι} (hw : IsEndDisc T' L R V b c e w) :
    ((∃ i, ∃ x₀ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ z : ℂ, 0 < z.im → w z = scaleFibre ρ₀ (V.map i (z - x₀))) →
      m = 1) ∧ ¬ ∃ y₀, ∀ z : ℂ, 0 < z.im → w z = y₀ := by
  constructor
  · rintro ⟨i, x₀, ρ₀, hρ, hV⟩
    refine hw.eq_one_of_eq h hρ (v := fun z => z - x₀) (fun z hz => ⟨by simpa using hz, hV z hz⟩)
      (fun x hx => ⟨x - x₀, sub_ne_zero.2 hx, ?_⟩) (fun t _ => by simp) (Or.inl tendsto_id)
    simpa using (continuous_sub_right (x₀ : ℂ)).tendsto x
  · rintro ⟨y₀, hy⟩
    obtain ⟨s, hs, h₁⟩ := hw.exists_top
    have hI : 0 < Complex.I.im := by simp
    have h₂ := hy _ hI ▸ hw.continuousOn.2 _ hI.le fun j => ne_ofReal_of_im_pos hI _
    refine h.not_tendsto_relDist_map c (Or.inr tendsto_id) hs tendsto_const_nhds h₂
      ((h₁.comp tendsto_mul_I).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with a ha
    rw [Function.comp_apply, hy _ (by simpa using ha), id]

end KnotContact.Compactness

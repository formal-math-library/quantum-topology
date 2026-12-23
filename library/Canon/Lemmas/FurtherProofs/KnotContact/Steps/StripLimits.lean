/-
Limits of strips near a pair of chords that are born together.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscOfEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FirstDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LocalLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniqueEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Near
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldChords
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldStrip

/-!
# Limits of strips at a fold

Strips near a fold, for structures that converge to one for which the coordinates are holomorphic,
converge to the strip for this structure, up to the symmetries.

## Main results

* `KnotContact.LineFamily.IsFold.exists_tendsto`: limits of strips at a fold.
-/

open Set Filter Topology Metric UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact

namespace Compactness

/-- Points that are near members of a set in the relative distance are in its closure. -/
theorem mem_closure_of_relDist {O : Set Phase} {y : Phase} (hy : y.2 ≠ 0)
    (h : ∀ ε > 0, ∃ x ∈ O, relDist x y ≤ ε) : y ∈ closure O := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hy' : 0 < 1 + ‖y.2‖ := by positivity
  obtain ⟨x, hx, h1⟩ := h (ε / 2 / (1 + ‖y.2‖)) (by positivity)
  refine ⟨x, hx, ?_⟩
  rw [le_div_iff₀ hy'] at h1
  have h2 := norm_snd_sub_le hy x
  have h3 : ‖x.1 - y.1‖ ≤ relDist x y := le_add_of_nonneg_right (by positivity)
  have h4 := relDist_nonneg x y
  rw [dist_comm, dist_eq_norm]
  exact max_lt (by nlinarith [norm_nonneg y.2] : ‖x.1 - y.1‖ < ε)
    (by nlinarith [norm_nonneg y.2] : ‖x.2 - y.2‖ < ε)

/-- Limits of targets are unique. -/
theorem TendstoTarget.isSame {T : ℕ → Target} {T' T'' : Target} (h : TendstoTarget T T')
    (h' : TendstoTarget T T'') : T'.IsSame T'' :=
  ⟨fun x hx => tendsto_nhds_unique (h.1.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
      (h'.1.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩),
    fun x hx => tendsto_nhds_unique (h.2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
      (h'.2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)⟩

/-- The scalings keep the targets of a cylindrical structure. -/
theorem isSame_scale_of_isCylindrical {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    {T : Target} (hT : T ∈ cylindricalTargets J) {c : ℝ} (hc : 0 < c) : (T.scale c).IsSame T := by
  have h := (isFamily_cylindricalTargets hJ).scale_mem T hT c hc
  exact ⟨h.1.trans hT.1.symm, h.2.trans hT.2.symm⟩

variable {ι : Type*} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : ℕ → Target}
  {u : ℕ → ℂ → Phase} {x ρ y σ s t : ℕ → ℝ} {c : ι} {T' : Target} {Z : Finset ℝ} {e : ℝ → ι}
  {w : ℂ → Phase}

/-- Limits of discs are uniform away from the real line and infinity. -/
theorem IsDiscLimit.eventually_relDist_le (h : IsDiscLimit L R V T u x ρ c y σ s t T' Z e w)
    (M : ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ M → ε ≤ z.im →
      relDist (scaleFibre (s n) (u n (y n + σ n * z))) (w z) ≤ η := by
  filter_upwards [h.near η hη, h.inside (max 1 M), h.tendsto_radius.eventually_le_const hε]
    with n h1 h2 h3 z hz hz'
  refine h1 z (hε.le.trans hz') (le_trans ?_ h2) fun a _ => (h3.trans hz').trans ?_
  · have h4 : (y n : ℂ) + σ n * z - x n = ((y n - x n : ℝ) : ℂ) + σ n * z := by
      push_cast
      ring
    have h5 := (h.scale_pos n).1
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos h5, mul_add]
    exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _))
      ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (hz.trans (le_max_right _ _)) h5.le))
  · simpa using (le_abs_self _).trans (Complex.abs_im_le_norm (z - a))

/-- If the values of a disc are in a cone that is closed off the zero section, so are the chords at
its punctures. -/
theorem HasCylinderEnds.reebFlow_mem {T : Target} {e : ℝ → Chord L × Bool} {c : Chord L × Bool}
    (hw : HasCylinderEnds T L R (chordCylinders L) Z c e w) {a : ℝ} (ha : a ∈ Z) {f : Chord L}
    (he : e a = (f, false)) {O : Set Phase} (hclosed : ∀ z ∈ closure O, z.2 ≠ 0 → z ∈ O)
    (hcone : ∀ z ∈ O, ∀ c : ℝ, 0 < c → scaleFibre c z ∈ O) (hO : ∀ z : ℂ, 0 < z.im → w z ∈ O) :
    ∀ τ ∈ Icc 0 f.length, reebFlow τ f.start ∈ O := by
  obtain ⟨s, hs, h1⟩ := hw.ends a ha
  rw [he] at h1
  have hℓ := f.length_pos
  have hf : f.start.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [f.norm_start])
  have key : ∀ τ ∈ Ioo 0 f.length, reebFlow τ f.start ∈ O := by
    intro τ hτ
    refine hclosed _ (mem_closure_of_relDist hf fun ε hε => ?_) hf
    have hθ : τ / f.length * Real.pi ∈ Ioo 0 Real.pi :=
      ⟨mul_pos (div_pos hτ.1 hℓ) Real.pi_pos, mul_lt_of_lt_one_left Real.pi_pos
        ((div_lt_one hℓ).2 hτ.2)⟩
    set q : ℝ → ℂ := fun x => ⟨x, τ / f.length * Real.pi⟩ with hq
    have him (x : ℝ) : 0 < (Complex.exp (q x)).im := by
      rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    have h2 : Tendsto (fun x => (a + Complex.exp (q x) : ℂ)) atBot
        (𝓝[upperHalf \ {(a : ℂ)}] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun x => ⟨?_, by simp⟩⟩
      · have h3 : Tendsto (fun x => Complex.exp (q x)) atBot (𝓝 0) :=
          Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 tendsto_id)
        simpa using h3.const_add (a : ℂ)
      · simpa [upperHalf] using (him x).le
    obtain ⟨x, hx⟩ := ((h1.comp h2).eventually_le_const hε).exists
    have h4 : (chordCylinders L).map (f, false) (Complex.exp (q x)) =
        scaleFibre (Real.exp (f.length / Real.pi * x)) (reebFlow τ f.start) := by
      have h5 : τ / f.length * Real.pi / Real.pi * f.length = τ := by field_simp
      have h6 : halfLog (Complex.exp (q x)) = q x := halfLog_exp hθ.1.le hθ.2.le
      change flowCylinder f.start f.length (halfLog (Complex.exp (q x))) = _
      rw [h6]
      simp only [flowCylinder, scaleFibre, reebFlow, hq, h5]
    rw [Function.comp_apply, add_sub_cancel_left, h4, scaleFibre_scaleFibre] at hx
    have h5 : 0 < s * Real.exp (f.length / Real.pi * x) := by positivity
    refine ⟨_, hcone _ (hO (a + Complex.exp (q x)) (by simpa using him x)) _ (inv_pos.2 h5), ?_⟩
    rwa [← scaleFibre_inv_scaleFibre h5.ne' (reebFlow τ f.start), relDist_scaleFibre (inv_pos.2 h5)]
  intro τ hτ
  rw [← closure_Ioo hℓ.ne] at hτ
  refine hclosed _ (map_mem_closure (f := fun τ => reebFlow τ f.start) ?_ hτ key) hf
  unfold reebFlow
  fun_prop

end Compactness

namespace LineFamily

open Compactness

variable {F : LineFamily} {L : Set Phase} {r b ϱ a ε R : ℝ} {h : ℝ → ℝ} {𝒯 : Set Target}
  {J₀ : Phase → Phase →L[ℝ] Phase} {T₀ : Target} {x y : Chord L} {O : Set Phase}

/-- A disc near a fold with shorter chords at its punctures is a strip from the longer chord of the
fold to the shorter one. -/
theorem IsFold.exists_isDisc_of_hasCylinderEnds (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a)
    (hS : IsSetting 𝒯 L R (chordCylinders L)) (hnd : ∀ c : Chord L, c.IsNondegenerate)
    (hJ₀ : IsCylindrical J₀) (hT₀ : T₀ ∈ cylindricalTargets J₀) (h𝒯 : T₀ ∈ 𝒯)
    (hx : x.start = F.point (a, 0) 0 1 ∧ x.length = h a)
    (hy : y.start = F.point (-a, 0) 0 1 ∧ y.length = h (-a)) (hO : O ⊆ F.region r b)
    (hclosed : ∀ z ∈ closure O, z.2 ≠ 0 → z ∈ O)
    (hcone : ∀ z ∈ O, ∀ c : ℝ, 0 < c → scaleFibre c z ∈ O) {Z : Finset ℝ} (hZ : Z.Nonempty)
    {e : ℝ → Chord L × Bool} {w : ℂ → Phase}
    (hw : HasCylinderEnds T₀ L R (chordCylinders L) Z (x, false) e w)
    (he : ∀ q ∈ Z, 0 < (chordCylinders L).action (e q) ∧ (chordCylinders L).action (e q) < x.length)
    (hwO : ∀ z : ℂ, 0 < z.im → w z ∈ O) :
    ∃ q : ℝ, IsDisc L J₀ (fun _ : Fin 1 => q) w (flowCylinder (F.point (a, 0) 0 1) (h a))
        (fun _ => flowCylinder (F.point (-a, 0) 0 1) (h (-a))) ∧
      ∀ z ∈ upperHalf, z ≠ q → w z ∈ F.region r b := by
  have h1 : ∀ q ∈ Z, e q = (y, false) := by
    intro q hq
    obtain ⟨h2, h3⟩ := he q hq
    obtain ⟨⟨c, _ | _⟩, hc⟩ : ∃ c, e q = c := ⟨_, rfl⟩
    · rw [hc] at h2 h3 ⊢
      obtain ⟨s, h4, h5, h6⟩ := hF.exists_eq_point c fun τ hτ =>
        hO (hw.reebFlow_mem hq hc hclosed hcone hwO τ hτ)
      rcases (abs_eq ha.le).1 h4 with rfl | rfl
      · exact absurd (h6.trans hx.2.symm) h3.ne
      · rw [Complex.ofReal_neg, ← hy.1] at h5
        exact congrArg (·, false) (Chord.ext h5 (h6.trans hy.2.symm))
    · rw [hc] at h2
      exact absurd h2 (by simpa [chordCylinders] using c.length_pos.le)
  obtain ⟨q, rfl⟩ : ∃ q, Z = {q} := by
    refine Finset.card_eq_one.1 (le_antisymm ?_ hZ.card_pos)
    have h2 := hw.sum_action_le hS h𝒯
    rw [Finset.sum_congr rfl fun q hq => by rw [h1 q hq], Finset.sum_const, nsmul_eq_mul] at h2
    change Z.card * y.length ≤ x.length at h2
    rw [hx.2, hy.2] at h2
    by_contra! h3
    have h4 : (2 : ℝ) ≤ Z.card := by exact_mod_cast h3
    have h5 := y.length_pos
    rw [hy.2] at h5
    nlinarith [(hF.length_lt ha).2]
  refine ⟨q, ?_, fun z hz hzq => ?_⟩
  · have h2 := HasCylinderEnds.isDisc hJ₀ hS.isLagrangianCone hnd hT₀
      (x := fun _ : Fin 1 => q) (Subsingleton.strictMono _) (by simpa using hw)
    have h3 (c : Chord L) : stripCylinder (c, false) = flowCylinder c.start c.length := rfl
    rwa [h1 q (by simp), h3, h3, hx.1, hx.2, hy.1, hy.2] at h2
  · have hz' : z ∈ {z | ∀ a ∈ ({q} : Finset ℝ), z ≠ (a : ℂ)} ∩ upperHalf :=
      ⟨by simpa using hzq, hz⟩
    refine hO (hclosed _ (ContinuousWithinAt.mem_closure ?_
      (inter_upperHalf_subset_closure hw.isOpen hz') fun z hz => hwO z hz.2) (hw.mapsTo hz'))
    exact (hw.contDiffOn.continuousOn z hz').mono
      (inter_subset_inter_right _ fun z (hz : 0 < z.im) => hz.le)

/-- **Limits of strips at a fold.**  Let structures converge to one for which the coordinates are
holomorphic.  Strips near the fold from the longer chord to the shorter one have a subsequence that
converges, after symmetries, to the strip for the limit. -/
theorem IsFold.exists_tendsto (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a)
    (hS : IsSetting 𝒯 L R (chordCylinders L)) (hnd : ∀ c : Chord L, c.IsNondegenerate)
    (hJ₀ : IsCylindrical J₀) (hs : F.IsSplit J₀ r b) (hT₀ : T₀ ∈ cylindricalTargets J₀)
    (h𝒯 : T₀ ∈ 𝒯) {J : ℕ → Phase → Phase →L[ℝ] Phase} {R' : ℝ} {T : ℕ → Target}
    (hJ : ∀ n, IsCylindrical (J n)) (hlim : StructureTendsto R' J J₀)
    (hT : ∀ n, T n ∈ cylindricalTargets (J n)) (hT𝒯 : ∀ n, T n ∈ 𝒯)
    (hx : x.start = F.point (a, 0) 0 1 ∧ x.length = h a)
    (hy : y.start = F.point (-a, 0) 0 1 ∧ y.length = h (-a)) (hO : O ⊆ F.region r b)
    (hclosed : ∀ z ∈ closure O, z.2 ≠ 0 → z ∈ O)
    (hcone : ∀ z ∈ O, ∀ c : ℝ, 0 < c → scaleFibre c z ∈ O) {v : ℕ → HalfMap}
    (hv : ∀ n, v n ∈ cylinderMaps (T n) L R (chordCylinders L) (x, false)
      fun _ : Fin 1 => (y, false)) (hvO : ∀ n z, v n z ∈ O) {u : ℂ → Phase}
    (hu : IsDisc L J₀ (fun _ : Fin 1 => 0) u (flowCylinder (F.point (a, 0) 0 1) (h a))
      fun _ => flowCylinder (F.point (-a, 0) 0 1) (h (-a)))
    (hur : ∀ z ∈ upperHalf, z ≠ 0 → u z ∈ F.region r b) {U : HalfMap} (hU : ∀ z : ℍ, U z = u z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v' : ℕ → HalfMap,
      (∀ n, HalfMap.IsMoved (Units.posSubgroup ℝ) (v (φ n)) (v' n)) ∧
      (∀ n, v' n ∈ cylinderMaps (T (φ n)) L R (chordCylinders L) (x, false)
        fun _ : Fin 1 => (y, false)) ∧ Tendsto v' atTop (𝓝 U) := by
  choose d w hd hw hvw using hv
  have h1 : ∀ n, ∃ e : ℝ → Chord L × Bool, (∀ i, e (d n i) = (y, false)) ∧ HasCylinderEnds (T n) L R
      (chordCylinders L) (Finset.univ.image (d n)) (x, false) e (w n) := by
    intro n
    obtain ⟨-, Z, e, hZ, he, hw⟩ := hw n
    refine ⟨e, he, ?_⟩
    convert hw
    exact Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, image_univ, hZ])
  choose e he hwe using h1
  obtain ⟨ρ, rr, hcl, -⟩ := IsCluster.of_isDisc hT𝒯 hd he hwe
  have hy0 : ¬ (chordCylinders L).action (y, false) < 0 := y.length_pos.le.not_gt
  obtain ⟨φ, hφ, p, σ, s, t, T', -, Z, e', w', f, hl, hf, hZ⟩ := hcl.exists_isDiscLimit hS
    ⟨fun i hi => absurd hi hy0, fun i hi => absurd hi hy0⟩ fun _ _ => (by
      change y.length ≠ x.length
      rw [hx.2, hy.2]
      exact (hF.length_lt ha).1.ne)
  have hsame : T'.IsSame T₀ := hl.tendsto_target.isSame ((hlim.comp hφ.tendsto_atTop).tendstoTarget
    (fun n => (isFamily_cylindricalTargets (hJ (φ n))).scale_mem _ (hT (φ n)) _
      (inv_pos.2 (hl.scale_pos n).2)) hT₀)
  have hw₀ := hsame.hasCylinderEnds hl.hasCylinderEnds
  have hw0 (z : ℍ) : (w' z).2 ≠ 0 := hw₀.mem_punctured z
  have hwO : ∀ z : ℂ, 0 < z.im → w' z ∈ O := by
    intro z hz
    refine hclosed _ (mem_closure_of_relDist (hw0 ⟨z, hz⟩) fun η hη => ?_) (hw0 ⟨z, hz⟩)
    obtain ⟨n, hn⟩ := (hl.eventually_relDist_le ‖z‖ hz hη).exists
    obtain ⟨h2, h3⟩ := hl.scale_pos n
    refine ⟨_, hcone _ ?_ _ h3, hn z le_rfl le_rfl⟩
    have h4 := hvO (φ n) ⟨p n + σ n * z, by simpa using mul_pos h2 hz⟩
    rwa [hvw] at h4
  obtain ⟨q, hq, hqr⟩ := hF.exists_isDisc_of_hasCylinderEnds ha hS hnd hJ₀ hT₀ h𝒯 hx hy hO hclosed
    hcone ⟨f 0, hf 0⟩ hw₀ (fun a ha => ⟨(hZ a ha).1 fun j hj => absurd hj hy0,
      (hZ a ha).2.1 fun j hj => absurd hj hy0⟩) hwO
  obtain ⟨k, c, hk, hc, hkc⟩ := hF.exists_eq_of_isDisc ha hJ₀ hs hu hq (by simpa using hur) hqr
  have hσ (n : ℕ) : 0 < σ n / k := div_pos (hl.scale_pos n).1 hk
  have hcs (n : ℕ) : 0 < c⁻¹ * s n := mul_pos (inv_pos.2 hc) (hl.scale_pos n).2
  choose g _ hg using fun n => exists_smul_eq_add_mul (p n + σ n * q) (hσ n)
  have hmove (n : ℕ) (z : ℍ) : (v (φ n)).move (g n) (c⁻¹ * s n) z = scaleFibre (c⁻¹ * s n)
      (w (φ n) ((p n + σ n * q : ℝ) + (σ n / k : ℝ) * z)) := by
    rw [← hg, ← hvw]
    rfl
  refine ⟨φ, hφ, fun n => (v (φ n)).move (g n) (c⁻¹ * s n), fun n => ⟨g n, Units.mk0 _ (hcs n).ne',
    hcs n, rfl⟩, fun n => ⟨_, _, Subsingleton.strictMono _,
      (isSame_scale_of_isCylindrical (hJ _) (hT _) (inv_pos.2 (hcs n))).isEndDisc
        ((hw (φ n)).comp_affine hS (hT𝒯 _) (hσ n) _ (hcs n)), hmove n⟩,
        tendsto_iff_isNearMap.2 fun η hη => ?_⟩
  have hU0 (z : ℍ) : (U z).2 ≠ 0 := by
    rw [hU]
    exact hu.fibre_ne_zero z ⟨z.im_pos.le, fun _ => by simpa using ne_zero z⟩
  obtain ⟨δ, hδ, h2⟩ := exists_isNearMap_of_relDist hU0 hη
  filter_upwards [hl.eventually_relDist_le (|q| + η⁻¹ / k) (div_pos hη hk) hδ] with n hn
  refine h2 _ fun z hz hz' => ?_
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have h3 : u z = scaleFibre c⁻¹ (w' (q + z / k)) := by
    rw [hkc _ (by simpa [upperHalf] using div_nonneg z.im_pos.le hk.le)
      (div_ne_zero (ne_zero z) hk'), scaleFibre_inv_scaleFibre hc.ne', mul_div_cancel₀ _ hk']
    simp
  have h4 : ((p n + σ n * q : ℝ) + (σ n / k : ℝ) * z : ℂ) = p n + σ n * (q + z / k) := by
    push_cast
    ring
  rw [hmove, hU, h3, h4, ← scaleFibre_scaleFibre, relDist_scaleFibre (inv_pos.2 hc)]
  refine hn _ ?_ ?_
  · refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le]
    exact div_le_div_of_nonneg_right hz hk.le
  · simpa using div_le_div_of_nonneg_right hz' hk.le

end LineFamily

end KnotContact

end

/-
Diffeomorphisms of a 3-manifold that stretch a meridian disk and fix the link.
-/
import Canon.InstantonFloer.Meridian
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.ImplantIsotopy

/-!
# Stretching a meridian disk

A strongly monotone map of a part of the plane, such as a dilation, is the restriction to the
middle slice of the end of an isotopy of `ℝ × ℂ` that fixes the axis. Read through a thickened
meridian disk of a link it gives a diffeomorphism of the 3-manifold that fixes the link.

## Main results

* `FurtherProofs.SingularDetection.exists_supportedFamily_of_monotone`: the isotopy.
* `FurtherProofs.SingularDetection.exists_diffeomorph_stretch`: the diffeomorphism.
-/

open Function Module Set Metric Topology Manifold SingularInstanton
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.SingularDetection

/-- The differential of a strongly monotone map is strongly monotone. -/
theorem mul_norm_sq_le_inner_of_hasFDerivAt {g : ℂ → ℂ} {g' : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hg : HasFDerivAt g g' z) {c : ℝ}
    (h : ∀ᶠ w in 𝓝 z, c * ‖w - z‖ ^ 2 ≤ ⟪g w - g z, w - z⟫) (v : ℂ) :
    c * ‖v‖ ^ 2 ≤ ⟪g' v, v⟫ := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 : HasDerivAt (fun t : ℝ => g (z + t • v)) (g' v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hg) h1
  have h3 := h2.tendsto_slope_zero_right.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))
  refine ge_of_tendsto h3 ?_
  have h4 : Filter.Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
    have := h1.continuousAt.tendsto
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h4.eventually h, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, inner_smul_right] at ht
  simp only [zero_add, zero_smul, add_zero, inner_smul_left, conj_trivial]
  rw [← div_eq_inv_mul, le_div_iff₀ ht0]
  exact le_of_mul_le_mul_left (by linarith) ht0

/-- **The isotopy of a strongly monotone map**: it starts at the identity, is supported near the
middle slice, fixes the axis and ends on the middle slice with the map. -/
theorem exists_supportedFamily_of_monotone {κ U : Set ℂ} (hκ : IsCompact κ) (hU : IsOpen U)
    (hκU : κ ⊆ U) (h0 : 0 ∈ U) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g U) (hg0 : g 0 = 0) {c : ℝ}
    (hc : 0 < c) (hgc : ∀ z ∈ U, ∀ w ∈ U, c * ‖w - z‖ ^ 2 ≤ ⟪g w - g z, w - z⟫)
    {O : Set (ℝ × ℂ)} (hO : IsOpen O) {B : Set ℂ} (hB : Convex ℝ B) (hκB : κ ⊆ B)
    (hgB : MapsTo g κ B) (hBO : ∀ z ∈ B, (0, z) ∈ O) :
    ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ, IsSupportedFamily O Θ ∧ (∀ t s, Θ t (s, 0) = (s, 0)) ∧
      ∀ z ∈ κ, Θ 1 (0, z) = (0, g z) := by
  let f (s : ℝ) (x : ℝ × ℂ) : ℝ × ℂ := (x.1, (1 - s) • x.2 + s • g x.2)
  have hmon : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v w : ℂ, c * ‖v‖ ^ 2 ≤ ⟪w, v⟫ →
      (1 - s) • v + s • w = 0 → v = 0 := fun s hs v w h h1 => by
    have h2 : (1 - s) * ‖v‖ ^ 2 + s * ⟪w, v⟫ = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← real_inner_smul_left,
        ← inner_add_left, h1, inner_zero_left]
    have h3 : (1 - s + s * c) * ‖v‖ ^ 2 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left h hs.1
      linarith
    have h4 : 0 < 1 - s + s * c := by
      rcases hs.2.eq_or_lt with rfl | h5
      · simpa using hc
      · have := mul_nonneg hs.1 hc.le
        linarith
    have h5 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h3 h4
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _)))
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ U, ∀ w ∈ U, (f s (0, w)).2 = (f s (0, z)).2 → w = z :=
    fun s hs z hz w hw h => sub_eq_zero.1 (hmon s hs _ _ (hgc z hz w hw) (by
      rw [smul_sub, smul_sub, sub_add_sub_comm]
      exact sub_eq_zero.2 h))
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (univ ×ˢ U)) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℂ => g p.2.2) (univ ×ˢ (univ ×ˢ U)) :=
      hg.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun p hp => hp.2.2
    exact (contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      (((contDiff_const.sub contDiff_fst).smul (contDiff_snd.comp contDiff_snd)).contDiffOn.add
        (contDiff_fst.contDiffOn.smul h1))
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0} : Set ℝ) ×ˢ κ, Bijective (fderiv ℝ (f s) y) := by
    rintro s hs ⟨_, z⟩ ⟨rfl, hz⟩
    have h1 := ((hg.contDiffAt (hU.mem_nhds (hκU hz))).differentiableAt (by simp)).hasFDerivAt
    have h2 := mul_norm_sq_le_inner_of_hasFDerivAt h1 (by
      filter_upwards [hU.mem_nhds (hκU hz)] with w hw using hgc z (hκU hz) w hw)
    have h3 : HasFDerivAt (fun x : ℝ × ℂ => g x.2) ((fderiv ℝ g z).comp (.snd ℝ ℝ ℂ)) (0, z) :=
      HasFDerivAt.comp (g := g) ((0, z) : ℝ × ℂ) h1 hasFDerivAt_snd
    have h4 : HasFDerivAt (f s) _ ((0, z) : ℝ × ℂ) := hasFDerivAt_fst.prodMk
      ((hasFDerivAt_snd.const_smul (1 - s)).add (h3.const_smul s))
    have h5 : Injective (fderiv ℝ (f s) (0, z)) := (injective_iff_map_eq_zero _).2 fun p hp => by
      rw [h4.fderiv] at hp
      exact Prod.ext (Prod.ext_iff.1 hp).1 (hmon s hs _ _ (h2 p.2) (Prod.ext_iff.1 hp).2)
    exact ⟨h5, (fderiv ℝ (f s) (0, z)).toLinearMap.injective_iff_surjective.1 h5⟩
  obtain ⟨Θ, τ, hΘ, -, -, hA, -, -, hτ1, -, hΘκ⟩ := exists_supportedFamily_extending_fixing
    (K := {0} ×ˢ κ) (W := univ ×ˢ U) (f := f) (O := O) (V := ∅) (A₀ := {x | x.2 = 0})
    (isCompact_singleton.prod hκ) (isOpen_univ.prod hU) (prod_mono (subset_univ _) hκU)
    hf (fun y _ => by simp [f]) hO isOpen_empty (fun _ _ h => h.1.elim)
    (fun s hs x hx y hy h => Prod.ext (hx.1.trans hy.1.symm)
      (hinj s hs _ (hκU hy.2) _ (hκU hx.2) (Prod.ext_iff.1 h).2)) hder
    (fun s hs y hy => Or.inl (by
      rw [show f s y = (0, (1 - s) • y.2 + s • g y.2) from Prod.ext hy.1 rfl]
      exact hBO _ (hB (hκB hy.2) (hgB hy.2) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s))))
    (isClosed_eq continuous_snd continuous_const)
    (fun s _ y hy => Prod.ext rfl (by simp [f, show y.2 = 0 from hy.1, hg0]))
    (fun s hs y hy h => hinj s hs 0 h0 _ (hκU hy.2) (by
      rw [show (f s (0, y.2)).2 = 0 from h]
      simp [f, hg0]))
  refine ⟨Θ, hΘ, fun t s => hA t (s, 0) rfl, fun z hz => ?_⟩
  have h1 := hΘκ.self_of_nhdsSet (0, z) ⟨rfl, hz⟩ 1
  rw [hτ1] at h1
  simpa [f] using h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ}
  {v : TangentSpace (𝓡 3) (L i t)}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A thickened meridian disk whose axis runs in the link meets the link only in the axis, near the
disk. -/
theorem eventually_snd_eq_zero (T : Knot.Tube L) (D : MeridianDisk L i t v) {q : ℝ × ℂ → M}
    (hq : ∀ w ∈ closedBall (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q (0, w))
    (hqD : ∀ w, q (0, w) = D w) (hqL : ∀ s, q (s, 0) = L i (t + s)) :
    ∀ᶠ x in 𝓝ˢ (({0} : Set ℝ) ×ˢ closedBall (0 : ℂ) 1), q x ∈ L.carrier → x.2 = 0 := by
  refine eventually_nhdsSet_iff_forall.2 ?_
  rintro ⟨_, w⟩ ⟨rfl, hw⟩
  have hc : ContinuousAt q (0, w) := (hq w hw).contMDiffAt.continuousAt
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨Ψ, h0, hΨ⟩ := hq 0 (by simp)
    have h1 : ∀ᶠ s in 𝓝 t, ((s - t, 0) : ℝ × ℂ) ∈ Ψ.source :=
      (Continuous.prodMk_left (0 : ℂ) |>.comp (continuous_sub_right t)).continuousAt.eventually
        (Ψ.open_source.mem_nhds (by simpa using h0))
    have h2 : T i '' ({s | ((s - t, 0) : ℝ × ℂ) ∈ Ψ.source} ×ˢ univ) ∈ 𝓝 (q (0, 0)) := by
      rw [hqL, add_zero, ← T.core i t]
      exact (T.isOpenMap i).image_mem_nhds (prod_mem_nhds h1 Filter.univ_mem)
    filter_upwards [hc.preimage_mem_nhds h2, Ψ.open_source.mem_nhds h0]
      with x ⟨⟨s, w⟩, ⟨hs, _⟩, hx⟩ hxΨ hxL
    obtain ⟨j, s', h3⟩ := Knot.Link.mem_carrier.1 hxL
    have h4 : w = 0 := (T.injective (hx.trans (h3.symm.trans (T.core j s').symm))).2.1
    have h5 : q x = q (s - t, 0) := by rw [hqL, add_sub_cancel, ← T.core, ← hx, h4]
    rw [hΨ hxΨ, hΨ hs] at h5
    exact congrArg Prod.snd (Ψ.injOn hxΨ hs h5)
  · have h1 : q (0, w) ∉ L.carrier := fun h => by
      obtain ⟨j, s, h⟩ := Knot.Link.mem_carrier.1 h
      exact hw0 (D.eq_zero_of_apply_eq (mem_closedBall_zero_iff.1 hw) ((hqD w).symm.trans h.symm))
    filter_upwards [hc.preimage_mem_nhds (L.isCompact_carrier.isClosed.isOpen_compl.mem_nhds h1)]
      with x hx hx'
    exact absurd hx' hx

/-- **Stretching a meridian disk**: a diffeomorphism of the manifold that fixes the link moves the
points of a meridian disk with a thickening as a strongly monotone map does. -/
theorem exists_diffeomorph_stretch (o : Orientation (𝓡 3) M) (T : Knot.Tube L)
    (D : MeridianDisk L i t v) {q : ℝ × ℂ → M}
    (hq : ∀ w ∈ closedBall (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q (0, w))
    (hqD : ∀ w, q (0, w) = D w) (hqL : ∀ s, q (s, 0) = L i (t + s)) {κ U : Set ℂ}
    (hκ : IsCompact κ) (hU : IsOpen U) (hκU : κ ⊆ U) (h0 : 0 ∈ U) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ g U) (hg0 : g 0 = 0) {c : ℝ} (hc : 0 < c)
    (hgc : ∀ z ∈ U, ∀ w ∈ U, c * ‖w - z‖ ^ 2 ≤ ⟪g w - g z, w - z⟫)
    (hκB : κ ⊆ closedBall 0 1) (hgB : MapsTo g κ (closedBall 0 1)) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o Ξ ∧ (∀ j s, Ξ (L j s) = L j s) ∧
      ∀ z ∈ κ, Ξ (D z) = D (g z) := by
  set B : Set (ℝ × ℂ) := {0} ×ˢ closedBall 0 1
  have hinj : InjOn q B := by
    rintro ⟨_, w⟩ ⟨rfl, hw⟩ ⟨_, w'⟩ ⟨rfl, hw'⟩ h
    rw [hqD, hqD] at h
    exact Prod.ext rfl (D.injOn hw hw' h)
  obtain ⟨S, hS, hSq⟩ := hinj.exists_mem_nhdsSet
    (isCompact_singleton.prod (isCompact_closedBall 0 1)) (by
      rintro ⟨_, w⟩ ⟨rfl, hw⟩
      exact (hq w hw).contMDiffAt.continuousAt) (by
      rintro ⟨_, w⟩ ⟨rfl, hw⟩
      obtain ⟨Ψ, h0, hΨ⟩ := hq w hw
      exact ⟨Ψ.source, Ψ.open_source.mem_nhds h0, hΨ.injOn_iff.2 Ψ.injOn⟩)
  let W : Set (ℝ × ℂ) := interior S ∩ {x | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q x} ∩
    interior {x | q x ∈ L.carrier → x.2 = 0}
  have hW : IsOpen W := by
    refine (isOpen_interior.inter (isOpen_iff_mem_nhds.2 fun x hx => ?_)).inter isOpen_interior
    obtain ⟨Ψ, h0, hΨ⟩ := hx
    exact Filter.mem_of_superset (Ψ.open_source.mem_nhds h0) fun y hy => ⟨Ψ, hy, hΨ⟩
  have hBW : ∀ z ∈ closedBall (0 : ℂ) 1, ((0, z) : ℝ × ℂ) ∈ W := fun z hz =>
    ⟨⟨subset_interior_iff_mem_nhdsSet.2 hS ⟨rfl, hz⟩, hq z hz⟩,
      subset_interior_iff_mem_nhdsSet.2 (eventually_snd_eq_zero T D hq hqD hqL) ⟨rfl, hz⟩⟩
  obtain ⟨Θ, hΘ, hΘ0, hΘg⟩ := exists_supportedFamily_of_monotone hκ hU hκU h0 hg hg0 hc hgc hW
    (convex_closedBall 0 1) hκB hgB hBW
  have hbij := hΘ.bijective
  have hdet := hΘ.det_fderiv_pos
  obtain ⟨h1, h2, -, C, hC, hCW, hCfix⟩ := hΘ
  obtain ⟨Ξ, hΞo, hΞC, hΞ⟩ := exists_diffeomorph_implantOn o hW (fun x hx => hx.1.2)
    (hSq.mono fun x hx => interior_subset hx.1.1) (C := C) (φ := Θ)
    ⟨h1, h2, hC, hCfix, hbij, hdet⟩ hCW
  refine ⟨Ξ, hΞo, fun j s => ?_, fun z hz => ?_⟩
  · by_cases h : L j s ∈ q '' C
    · obtain ⟨⟨s', w⟩, hx, hxs⟩ := h
      have h3 : w = 0 := interior_subset (hCW hx).2 (by rw [hxs]; exact L.apply_mem_carrier j s)
      rw [← hxs, hΞ _ (hCW hx), h3, hΘ0]
    · exact hΞC _ h
  · rw [← hqD, hΞ _ (hBW z (hκB hz)), hΘg z hz, hqD]

end FurtherProofs.SingularDetection

end

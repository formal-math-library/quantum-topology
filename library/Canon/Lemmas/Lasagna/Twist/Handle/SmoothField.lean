/-
Smooth framings of surfaces of four-space with prescribed values on a closed set.
-/
import Canon.Lemmas.Lasagna.Twist.Turn

/-!
# Smooth framings with prescribed values

A diagram may be reframed by any smooth field of `ℝ⁴` which is transverse to its surface and is
the framing on the boundary, and diagrams whose framings are homotopic rel boundary are isotopic.
A continuous transverse field is joined, by segments of transverse fields, to a field smooth on
all of `ℝ⁴` which on a closed set has the values of any smooth field on the same side.  So a
diagram whose framing is homotopic rel boundary to a field is isotopic rel boundary to one with
such a framing.

## Main results

* `Lasagna.Diagram.exists_withSurface`: the diagram with another surface of the same points.
* `Lasagna.Diagram.isIsotopicRel_of_homotopy`: homotopic framings give isotopic diagrams.
* `Lasagna.Surface.IsPartner.exists_smoothed`: the smooth field.
* `Lasagna.Diagram.exists_smoothed`: the isotopic diagram with a smooth framing.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The determinant is linear in the third vector. -/
theorem vol_add_smul_third (a b d w w' : E4) (α β : ℝ) :
    vol a b (α • w + β • w') d = α * vol a b w d + β * vol a b w' d := by
  simp only [vol_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The determinant changes with the last two vectors by the determinant of the change. -/
theorem vol_change_last (a b c d : E4) (α β γ δ : ℝ) :
    vol a b (α • c + β • d) (γ • c + δ • d) = (α * δ - β * γ) * vol a b c d := by
  simp only [vol_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A vector in a nonzero determinant is off the plane of the first two. -/
theorem notMem_span_of_vol_ne_zero {a b w d : E4} (h : vol a b w d ≠ 0) :
    w ∉ Submodule.span ℝ ({a, b} : Set E4) := by
  intro hmem
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hmem
  refine h ?_
  simp only [vol_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

namespace Surface

variable {S : Surface (𝓡 4) E4}

/-- The field turned by a further quarter is a partner of the turned field. -/
theorem IsPartner.turn {n m : E4 → E4} (hm : S.IsPartner n m) (φ : E4 → ℝ) :
    S.IsPartner (turnField n m φ) (turnField n m fun x => φ x + Real.pi / 2) := by
  intro q hq
  refine lt_of_lt_of_eq (hm q hq) ?_
  simp only [turnField, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [vol_change_last, show Real.cos (φ q.1.proj) * Real.cos (φ q.1.proj) -
    Real.sin (φ q.1.proj) * -Real.sin (φ q.1.proj) = 1 by
      linear_combination Real.cos_sq_add_sin_sq (φ q.1.proj), one_mul]

/-- A turned field is continuous. -/
theorem continuousOn_turnField {n m : E4 → E4} {φ : E4 → ℝ} {s : Set E4} (hn : ContinuousOn n s)
    (hm : ContinuousOn m s) (hφ : ContinuousOn φ s) : ContinuousOn (turnField n m φ) s :=
  ((Real.continuous_cos.comp_continuousOn hφ).smul hn).add
    ((Real.continuous_sin.comp_continuousOn hφ).smul hm)

/-- **Smoothing a field.**  It is joined by transverse segments to a smooth field with given values
on a closed set, if these are on its side. -/
theorem IsPartner.exists_smoothed {v m : E4 → E4} (hm : S.IsPartner v m)
    (hmc : ContinuousOn m S.carrier) {A O : Set E4} (hA : IsClosed A) (hO : IsOpen O) (hAO : A ⊆ O)
    {w : E4 → E4} (hw : ContDiffOn ℝ ∞ w O)
    (hwA : ∀ q ∈ S.frames, q.1.proj ∈ A →
      0 < vol (fibreVec q.1) (fibreVec q.2) (w q.1.proj) (m q.1.proj)) :
    ∃ N : E4 → E4, ContDiff ℝ ∞ N ∧ EqOn N w A ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ S.frames,
      (1 - s) • v q.1.proj + s • N q.1.proj ∉
        Submodule.span ℝ ({fibreVec q.1, fibreVec q.2} : Set E4) := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, -, -, -, -, -, hc, -, -, -⟩ := S.exists_parametrization'
  have hcl : IsClosed S.carrier := hc ▸ (isCompact_range hi.continuous).isClosed
  let t : E4 → Set E4 := fun y => {u | (y ∈ A → u = w y) ∧ ∀ q ∈ S.frames, q.1.proj = y →
    0 < vol (fibreVec q.1) (fibreVec q.2) u (m y)}
  have htc : ∀ y, Convex ℝ (t y) := fun y u hu u' hu' α β hα hβ hαβ =>
    ⟨fun hy => by rw [hu.1 hy, hu'.1 hy, ← add_smul, hαβ, one_smul], fun q hq hqy => by
      refine lt_of_lt_of_eq ?_ (vol_add_smul_third _ _ _ u u' α β).symm
      rcases hα.eq_or_lt with e | hα'
      · rw [← e, show β = 1 by linarith, zero_mul, zero_add, one_mul]
        exact hu'.2 q hq hqy
      · exact add_pos_of_pos_of_nonneg (mul_pos hα' (hu.2 q hq hqy))
          (mul_nonneg hβ (hu'.2 q hq hqy).le)⟩
  -- a field with positive values near a point
  have hpos : ∀ (u : E4 → E4) (y : E4) (B : Set E4), B ∈ 𝓝 y → ContinuousOn u B →
      (∀ q ∈ S.frames, q.1.proj = y → 0 < vol (fibreVec q.1) (fibreVec q.2) (u y) (m y)) →
      ∀ᶠ z in 𝓝 y, ∀ q ∈ S.frames, q.1.proj = z →
        0 < vol (fibreVec q.1) (fibreVec q.2) (u z) (m z) := by
    intro u y B hB hu huy
    by_cases hy : y ∈ S.carrier
    · obtain ⟨V, T₁, T₂, hV, h₁, h₂, hT⟩ := S.exists_local_frames hy
      have hyV := mem_of_mem_nhds hV
      have hcont := continuousOn_vol (h₁.mono (inter_subset_left (t := B)))
        (h₂.mono inter_subset_left) (hu.mono inter_subset_right)
        (hmc.mono (inter_subset_left.trans inter_subset_left))
      have hd := huy _ (hT y ⟨hy, hyV⟩) rfl
      have hev := (hcont y ⟨⟨hy, hyV⟩, mem_of_mem_nhds hB⟩).eventually (lt_mem_nhds hd)
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev, hV, hB] with z hz hzV hzB q hq hqz
      have hzS : z ∈ S.carrier := hqz ▸ (S.proj_mem_carrier_of_mem_frames hq).1
      obtain ⟨α, β, γ, δ, hdet, e₁, e₂⟩ := S.frames_rel (hT z ⟨hzS, hzV⟩) hq hqz.symm
      rw [e₁, e₂]
      exact lt_of_lt_of_eq (mul_pos hdet (hz ⟨⟨hzS, hzV⟩, hzB⟩))
        (vol_change (T₁ z) (T₂ z) (u z) (m z) α β γ δ).symm
    · exact eventually_of_mem (hcl.isOpen_compl.mem_nhds hy) fun z hz q hq hqz =>
        absurd (hqz ▸ (S.proj_mem_carrier_of_mem_frames hq).1) hz
  have hloc : ∀ y : E4, ∃ U ∈ 𝓝 y, ∃ g : E4 → E4, ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ g U ∧ ∀ z ∈ U, g z ∈ t z := by
    intro y
    by_cases hy : y ∈ A
    · refine ⟨_, inter_mem (hO.mem_nhds (hAO hy)) (hpos w y O (hO.mem_nhds (hAO hy)) hw.continuousOn
        fun q hq hqy => ?_), w, (hw.mono inter_subset_left).contMDiffOn,
        fun z hz => ⟨fun _ => rfl, hz.2⟩⟩
      have := hwA q hq (hqy.symm ▸ hy)
      rwa [hqy] at this
    · refine ⟨_, inter_mem (hA.isOpen_compl.mem_nhds hy) (hpos (fun _ => v y) y univ univ_mem
        continuousOn_const fun q hq hqy => ?_), fun _ => v y, contMDiffOn_const,
        fun z hz => ⟨fun h => absurd h hz.1, hz.2⟩⟩
      have := hm q hq
      rwa [hqy] at this
  obtain ⟨N, hN⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, E4) htc hloc
  refine ⟨N, N.contMDiff.contDiff, fun x hx => (hN x).1 hx, fun s hs q hq =>
    notMem_span_of_vol_ne_zero (d := m q.1.proj) (ne_of_gt ?_)⟩
  rw [vol_add_smul_third]
  rcases hs.1.eq_or_lt with e | h
  · rw [← e, sub_zero, one_mul, zero_mul, add_zero]
    exact hm q hq
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) (hm q hq).le)
      (mul_pos h ((hN q.1.proj).2 q hq rfl))

end Surface

namespace Diagram

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- **The diagram with another surface** of the same points and positive bases which has the
framing of the diagram on the boundary. -/
theorem exists_withSurface (D : Diagram L T) (S : Surface (𝓡 4) E4)
    (hc : S.carrier = D.surface.carrier) (hb : S.boundary = D.surface.boundary)
    (hf : S.frames = D.surface.frames)
    (hn : ∀ v ∈ D.surface.normal, v.proj ∈ D.surface.boundary → v ∈ S.normal) :
    ∃ D' : Diagram L T, D'.ball = D.ball ∧ D'.surface = S := by
  have hbd : ∀ {φ : Ball (Manifold.Orientation.euclidean 4)} {K : SphereLink},
      φ.sphereMap '' K.carrier ⊆ D.surface.boundary → D.surface.Crosses φ K → S.Crosses φ K := by
    intro φ K hsub h
    refine ⟨hc.symm ▸ h.1, hf.symm ▸ h.2.1, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hmem := h.2.2 (mem_image_of_mem _ hv)
    exact hn _ hmem
      (hsub (h.1 ▸ ⟨D.surface.proj_mem_carrier_of_mem_normal hmem, v.proj, rfl⟩))
  exact ⟨{
    ball := D.ball
    surface := S
    disjoint' := D.disjoint'
    inter_image' := fun i => hc.symm ▸ D.inter_image' i
    crosses' := fun i => hbd (fun x hx => D.boundary_eq' ▸ Or.inr (mem_iUnion.2 ⟨i, hx⟩))
      (D.crosses' i)
    image_subset' := D.image_subset'
    carrier_subset' := hc.symm ▸ D.carrier_subset'
    crosses_standard' := hbd (fun x hx => D.boundary_eq' ▸ Or.inl hx) D.crosses_standard'
    boundary_eq' := hb.trans D.boundary_eq' }, rfl, rfl⟩

/-- **Homotopic framings give isotopic diagrams.** -/
theorem isIsotopicRel_of_homotopy (D D' : Diagram L T)
    (hball : ∀ i, ∀ p ∈ Metric.closedBall (0 : E4) 1, (D.ball i).toFun p = (D'.ball i).toFun p)
    (hc : D.surface.carrier = D'.surface.carrier) (hf : D.surface.frames = D'.surface.frames)
    (H : ℝ → E4 → E4)
    (hHc : ContinuousOn (fun p : ℝ × E4 => H p.1 p.2) (Icc 0 1 ×ˢ D.surface.carrier))
    (hHt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ D.surface.frames,
      H t q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4))
    (hHb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.surface.boundary, H t x = H 0 x)
    (h0 : D.surface.normal =
      (fun x => (⟨x, H 0 x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (h1 : D'.surface.normal =
      (fun x => (⟨x, H 1 x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier) :
    D.IsIsotopicRel D' := by
  have hbd : D'.surface.boundary = D.surface.boundary := by
    rw [D.boundary_eq', D'.boundary_eq']
    exact congrArg _ (iUnion_congr fun i => image_congr fun p _ =>
      (hball i _ (Metric.sphere_subset_closedBall p.2)).symm)
  refine ⟨hball, fun _ => Diffeomorph.refl _ _ ∞, H, contDiff_snd, fun _ => rfl,
    fun _ p => ⟨rfl, fun _ => rfl⟩, ?_, ?_, hc ▸ hHc, hf ▸ hHt,
    fun t ht x hx => hHb t ht x (hbd ▸ hx), ?_, hc ▸ h1⟩
  · simpa [Diffeomorph.coe_refl] using hc
  · simpa [tangentMap_id, Prod.map, Diffeomorph.coe_refl] using hf
  · simp only [Diffeomorph.coe_refl, tangentMap_id, image_id]
    exact hc ▸ h0

/-- **An isotopic diagram with a smooth framing.**  A framing homotopic rel boundary to a field
is smoothed with given values on a closed set which holds the boundary. -/
theorem exists_smoothed (D : Diagram L T) {G : ℝ → E4 → E4}
    (hGc : ContinuousOn (fun p : ℝ × E4 => G p.1 p.2) (Icc 0 1 ×ˢ D.surface.carrier))
    (hGt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ D.surface.frames,
      G t q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4))
    (hGb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.surface.boundary, G t x = G 0 x)
    (hnormal : D.surface.normal =
      (fun x => (⟨x, G 0 x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    {m : E4 → E4} (hm : D.surface.IsPartner (G 1) m) (hmc : ContinuousOn m D.surface.carrier)
    {A O : Set E4} (hA : IsClosed A) (hO : IsOpen O) (hAO : A ⊆ O) {w : E4 → E4}
    (hw : ContDiffOn ℝ ∞ w O)
    (hwA : ∀ q ∈ D.surface.frames, q.1.proj ∈ A →
      0 < vol (fibreVec q.1) (fibreVec q.2) (w q.1.proj) (m q.1.proj))
    (hb : ∀ x ∈ D.surface.boundary, x ∈ A ∧ w x = G 0 x) :
    ∃ (N : E4 → E4) (D' : Diagram L T), ContDiff ℝ ∞ N ∧ EqOn N w A ∧ D'.ball = D.ball ∧
      D'.surface.carrier = D.surface.carrier ∧ D'.surface.boundary = D.surface.boundary ∧
      D'.surface.frames = D.surface.frames ∧
      D'.surface.normal = (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ D.surface.frames, (1 - s) • G 1 q.1.proj + s • N q.1.proj ∉
        Submodule.span ℝ ({fibreVec q.1, fibreVec q.2} : Set E4)) ∧
      D.IsIsotopicRel D' := by
  obtain ⟨N, hN, hNA, hNt⟩ := hm.exists_smoothed hmc hA hO hAO hw hwA
  let H : ℝ → E4 → E4 := fun s x =>
    (1 - max (2 * s - 1) 0) • G (min (2 * s) 1) x + max (2 * s - 1) 0 • N x
  have hHc : ContinuousOn (fun p : ℝ × E4 => H p.1 p.2) (Icc 0 1 ×ˢ D.surface.carrier) := by
    have hr : Continuous fun p : ℝ × E4 => max (2 * p.1 - 1) 0 :=
      ((continuous_const.mul continuous_fst).sub continuous_const).max continuous_const
    have hG : ContinuousOn (fun p : ℝ × E4 => G (min (2 * p.1) 1) p.2)
        (Icc 0 1 ×ˢ D.surface.carrier) :=
      hGc.comp (f := fun p : ℝ × E4 => (min (2 * p.1) 1, p.2))
        ((((continuous_const.mul continuous_fst).min continuous_const).prodMk
          continuous_snd)).continuousOn
        fun p hp => ⟨⟨le_min (by linarith [hp.1.1]) zero_le_one, min_le_right _ _⟩, hp.2⟩
    exact ((continuousOn_const.sub hr.continuousOn).smul hG).add
      (hr.continuousOn.smul (hN.continuous.comp continuous_snd).continuousOn)
  have hHt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ D.surface.frames,
      H s q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := fun s hs q hq => by
    rcases le_or_gt (2 * s) 1 with h | h
    · simp only [H, max_eq_right (by linarith : 2 * s - 1 ≤ 0), sub_zero, one_smul, zero_smul,
        add_zero, min_eq_left h]
      exact hGt _ ⟨by linarith [hs.1], h⟩ q hq
    · simp only [H, min_eq_right h.le, max_eq_left (by linarith : 0 ≤ 2 * s - 1)]
      exact hNt _ ⟨by linarith, by linarith [hs.2]⟩ q hq
  have hH1 : ∀ x, H 1 x = N x := fun x => by simp [H]; norm_num
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := D.surface.exists_field hN fun q hq => by
    rw [← hH1]
    exact hHt 1 ⟨zero_le_one, le_rfl⟩ q hq
  obtain ⟨D', hball, rfl⟩ := D.exists_withSurface S hSc hSb hSf fun v hv hvb => by
    rw [hnormal] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    obtain ⟨hxA, hxw⟩ := hb x hvb
    rw [hSn]
    exact ⟨x, hx, congrArg (fun u : E4 => (⟨x, u⟩ : TangentBundle (𝓡 4) E4))
      ((hNA hxA).trans hxw)⟩
  refine ⟨N, D', hN, hNA, hball, hSc, hSb, hSf, hSn, hNt, D.isIsotopicRel_of_homotopy D'
    (fun i p _ => by rw [hball]) hSc.symm hSf.symm H hHc hHt (fun s hs x hx => ?_) ?_ ?_⟩
  · obtain ⟨hxA, hxw⟩ := hb x hx
    simp only [H, hNA hxA, hxw, hGb (min (2 * s) 1)
      ⟨le_min (by linarith [hs.1]) zero_le_one, min_le_right _ _⟩ x hx]
    simp
    module
  · rw [hnormal]
    exact image_congr fun x hx => by simp [H]
  · rw [hSn]
    exact image_congr fun x hx => by rw [hH1]

end Diagram

end Lasagna

end

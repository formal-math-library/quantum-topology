/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsEnds
import Canon.Lemmas.Tangle.FramedStraighten

/-!
# The ends of framed tangles moved near the faces

Framed tangles in the box of another framed tangle, with the same words of signs, get its end points
by a shear that does not change them between two given levels.

## Main results

* `FurtherTheorems.SLnInjective.exists_xShear_sameEnds`: the shear.
* `FurtherTheorems.SLnInjective.mem_xShear_iff`: it changes nothing between the levels.
-/

open scoped ContDiff Topology
open Set Skein TangleB Real Filter

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- A shear of a box that is a given rescaling of the width at the bottom, another one at the top,
and the identity between two levels. -/
theorem exists_isXShear_ends {w H a b : ℝ} {k k' : ℝ → ℝ} (hk : IsIncrDiffeo k)
    (hk' : IsIncrDiffeo k') (hk0 : k 0 = 0) (hkw : k w = w) (hk0' : k' 0 = 0) (hkw' : k' w = w)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < H) :
    ∃ χ : ℝ × ℝ → ℝ, IsXShear χ w ∧ (∀ x z, z ≤ a / 2 → χ (x, z) = k x) ∧
      (∀ x, ∀ z ∈ Icc a b, χ (x, z) = x) ∧ ∀ x z, (b + H) / 2 ≤ z → χ (x, z) = k' x := by
  let ρ (z : ℝ) : ℝ := smoothTransition (2 * (a - z) / a)
  let ρ' (z : ℝ) : ℝ := smoothTransition (2 * (z - b) / (H - b))
  have hρ : ContDiff ℝ ∞ ρ := smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const a)
  have hρ' : ContDiff ℝ ∞ ρ' := smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const (H - b))
  have h0 (z : ℝ) (hz : a ≤ z) : ρ z = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
  have h1 (z : ℝ) (hz : z ≤ a / 2) : ρ z = 1 :=
    smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith))
  have h0' (z : ℝ) (hz : z ≤ b) : ρ' z = 0 :=
    smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have h1' (z : ℝ) (hz : (b + H) / 2 ≤ z) : ρ' z = 1 :=
    smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  refine ⟨fun p => p.1 + ρ p.2 * (k p.1 - p.1) + ρ' p.2 * (k' p.1 - p.1),
    ⟨?_, fun z => ?_, fun z => by simp [hk0, hk0'], fun z => by simp [hkw, hkw']⟩,
    fun x z hz => ?_, fun x z hz => ?_, fun x z hz => ?_⟩
  · exact (contDiff_fst.add ((hρ.comp contDiff_snd).mul ((hk.contDiff.comp contDiff_fst).sub
      contDiff_fst))).add ((hρ'.comp contDiff_snd).mul ((hk'.contDiff.comp contDiff_fst).sub
        contDiff_fst))
  · dsimp only
    obtain hz | hz := le_total z b
    · simp only [h0' z hz, zero_mul, add_zero]
      exact hk.lerp_id (smoothTransition.nonneg _) (smoothTransition.le_one _)
    · simp only [h0 z (hab.trans hz), zero_mul, add_zero]
      exact hk'.lerp_id (smoothTransition.nonneg _) (smoothTransition.le_one _)
  · simp only [h1 z hz, h0' z (by linarith)]
    ring
  · simp only [h0 z hz.1, h0' z hz.2]
    ring
  · simp only [h0 z (by linarith), h1' z hz]
    ring

/-- **End points moved by a shear near the faces.**  Framed tangles in the box of another framed
tangle, with the same words of signs, get its end points by a shear which is the identity between
two given levels. -/
theorem exists_xShear_sameEnds {ι : Type*} [Nonempty ι] {N M : ι → ℕ}
    {V : ∀ i, FramedTangleB (N i) (M i)} (hv : ∀ i, (V i).toTangleB.HasVerticalEnds)
    (hs : ∀ i j, SameEnds (V i) (V j)) {v w : List Bool} (he : ∀ i, (V i).HasEnds v w) {a c : ℕ}
    {T₀ : FramedTangleB a c} (h₀ : T₀.toTangleB.HasVerticalEnds) (he₀ : T₀.HasEnds v w)
    (hw : ∀ i, (V i).width = T₀.width) (hh : ∀ i, (V i).height = T₀.height) {lo hi : ℝ}
    (h0 : 0 < lo) (h1 : lo ≤ hi) (h2 : hi < T₀.height) :
    ∃ χ : ℝ × ℝ → ℝ, IsXShear χ T₀.width ∧ (∀ x, ∀ z ∈ Icc lo hi, χ (x, z) = x) ∧
      ∀ i (hχ : IsXShear χ (V i).width), ((V i).xShear χ hχ).toTangleB.HasVerticalEnds ∧
        SameEnds T₀ ((V i).xShear χ hχ) := by
  have i₀ : ι := Classical.arbitrary ι
  obtain ⟨k, hk, hk0, hkw, hkm⟩ := exists_isIncrDiffeo_face (V i₀).toTangleB T₀.toTangleB false
    ((he i₀).1.trans he₀.1.symm)
  obtain ⟨k', hk', hk0', hkw', hkm'⟩ := exists_isIncrDiffeo_face (V i₀).toTangleB T₀.toTangleB true
    ((he i₀).2.trans he₀.2.symm)
  have hw₀ : (V i₀).toTangleB.width = T₀.toTangleB.width := hw i₀
  rw [hw₀] at hkw hkw'
  obtain ⟨χ, hχ, hlo, hmid, hhi⟩ := exists_isXShear_ends hk hk' hk0 hkw hk0' hkw' h0 h1 h2
  refine ⟨χ, hχ, hmid, fun i hχi => ?_⟩
  have hv' : ((V i).xShear χ hχi).toTangleB.HasVerticalEnds := by
    refine (hv i).xShear hχi (δ := min (lo / 2) ((T₀.height - hi) / 2))
      (lt_min (by linarith) (by linarith)) (fun x z hz => ?_) fun x z hz => ?_
    · rw [hlo x z (hz.trans (min_le_left _ _)), hlo x 0 (by linarith)]
    · have e : (V i).toTangleB.height = T₀.height := hh i
      rw [e] at hz ⊢
      have := min_le_right (lo / 2) ((T₀.height - hi) / 2)
      rw [hhi x z (by linarith), hhi x _ (by linarith)]
  have hbot (p : ℝ × ℝ × ℝ) (x : ℝ) :
      p = (x, 0, 0) ↔ (χ (p.1, p.2.2), p.2.1, p.2.2) = (k x, 0, 0) := by
    constructor
    · rintro rfl
      dsimp only
      rw [hlo _ _ (by linarith)]
    · intro e
      obtain ⟨e1, e'⟩ := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e'
      rw [e3, hlo _ _ (by linarith)] at e1
      exact Prod.ext (hk.strictMono.injective e1) (Prod.ext e2 e3)
  have htop (p : ℝ × ℝ × ℝ) (x : ℝ) : p = (x, 0, (V i).height) ↔
      (χ (p.1, p.2.2), p.2.1, p.2.2) = (k' x, 0, (V i).height) := by
    constructor
    · rintro rfl
      dsimp only
      rw [hhi _ _ (by rw [hh]; linarith)]
    · intro e
      obtain ⟨e1, e'⟩ := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e'
      rw [e3, hhi _ _ (by rw [hh]; linarith)] at e1
      exact Prod.ext (hk'.strictMono.injective e1) (Prod.ext e2 e3)
  refine ⟨hv', (hw i).symm, (hh i).symm, fun x v => ?_, fun x v => ?_⟩
  · refine (mem_face_iff h₀ false x v).trans (Iff.trans ?_ (mem_face_iff hv' false x v).symm)
    refine exists_congr fun s => and_congr_left fun _ => ?_
    obtain ⟨x, rfl⟩ := hk.surjective x
    exact (hkm x s).symm.trans ((exists_arc_iff_mem (hv i₀) false s x).trans
      (((hs i₀ i).bot x _).trans ((exists_arc_iff_mem (hv i) false s x).symm.trans
        (exists_congr fun j => hbot _ x))))
  · refine (mem_face_iff h₀ true x v).trans (Iff.trans ?_ (mem_face_iff hv' true x v).symm)
    refine exists_congr fun s => and_congr_left fun _ => ?_
    obtain ⟨x, rfl⟩ := hk'.surjective x
    exact (hkm' x s).symm.trans ((exists_arc_iff_mem (hv i₀) true s x).trans
      (((hs i₀ i).top x _).trans ((exists_arc_iff_mem (hv i) true s x).symm.trans
        (exists_congr fun j => htop _ x))))

/-- Between levels at which a shear is the identity, it does not change a framed tangle. -/
theorem mem_xShear_iff {a c : ℕ} {T : FramedTangleB a c} {χ : ℝ × ℝ → ℝ}
    (hχ : IsXShear χ T.width) {lo hi : ℝ} (hmid : ∀ x, ∀ z ∈ Icc lo hi, χ (x, z) = x)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q.1.2.2 ∈ Ioo lo hi) :
    (q ∈ (T.xShear χ hχ).orientedCarrier ↔ q ∈ T.orientedCarrier) ∧
      (q ∈ (T.xShear χ hχ).framing ↔ q ∈ T.framing) := by
  have key (p v : ℝ × ℝ × ℝ) (hp : p.2.2 ∈ Ioo lo hi) :
      (xShearMap χ p, xShearVec χ p v) = (p, v) := by
    have h1 : χ =ᶠ[𝓝 (p.1, p.2.2)] Prod.fst := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show (p.1, p.2.2) ∈ univ ×ˢ Ioo lo hi from ⟨mem_univ _, hp⟩)] with r hr
      exact hmid r.1 r.2 ⟨hr.2.1.le, hr.2.2.le⟩
    refine Prod.ext (Prod.ext (hmid _ _ ⟨hp.1.le, hp.2.le⟩) rfl) (Prod.ext ?_ rfl)
    show fderiv ℝ χ (p.1, p.2.2) (v.1, v.2.2) = v.1
    rw [h1.fderiv_eq, fderiv_fst]
    rfl
  have h (A : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
      q ∈ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (xShearMap χ q.1, xShearVec χ q.1 q.2)) '' A ↔
        q ∈ A := by
    constructor
    · rintro ⟨r, hr, rfl⟩
      have e := key r.1 r.2 hq
      exact mem_of_eq_of_mem e hr
    · exact fun h => ⟨q, h, key q.1 q.2 hq⟩
  exact ⟨(orientedCarrier_xShear T.toTangleB hχ) ▸ h _,
    (FramedTangleB.framing_xShear T hχ) ▸ h _⟩

/-- Rescaled framed tangles with the same end points have the same end points. -/
theorem SameEnds.rescale {a c a' c' : ℕ} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (h : SameEnds T T') {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0)
    (hg0 : g 0 = 0) :
    SameEnds (T.rescale f g hf hg hf0 hg0) (T'.rescale f g hf hg hf0 hg0) := by
  have key {a c a' c' : ℕ} {T : FramedTangleB a c} {T' : FramedTangleB a' c'} {z : ℝ} (x : ℝ)
      (v : ℝ × ℝ × ℝ)
      (h : ∀ x v, ((x, 0, z), v) ∈ T.orientedCarrier → ((x, 0, z), v) ∈ T'.orientedCarrier)
      (hx : ((x, 0, g z), v) ∈ (T.rescale f g hf hg hf0 hg0).orientedCarrier) :
      ((x, 0, g z), v) ∈ (T'.rescale f g hf hg hf0 hg0).orientedCarrier := by
    have e : (T.rescale f g hf hg hf0 hg0).orientedCarrier = _ :=
      orientedCarrier_rescale T.toTangleB hf hg hf0 hg0
    have e' : (T'.rescale f g hf hg hf0 hg0).orientedCarrier = _ :=
      orientedCarrier_rescale T'.toTangleB hf hg hf0 hg0
    rw [e] at hx
    rw [e']
    obtain ⟨⟨⟨x', y', z'⟩, v'⟩, hq, hq'⟩ := hx
    obtain ⟨h1, h2⟩ := Prod.mk.inj hq'
    obtain ⟨h3, h4⟩ := Prod.mk.inj h1
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    obtain rfl : y' = 0 := h5
    obtain rfl : z' = z := hg.strictMono.injective h6
    exact ⟨_, h x' v' hq, hq'⟩
  have hh : g T.height = g T'.height := by rw [h.height]
  refine ⟨congrArg f h.width, hh, fun x v => ?_, fun x v => ?_⟩
  · have h1 := key x v fun x v => (h.bot x v).1
    have h2 := key x v fun x v => (h.bot x v).2
    rw [hg0] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := key x v fun x v hx => h.height.symm ▸ (h.top x v).1 hx
    have h2 := key x v fun x v hx => (h.top x v).2 (h.height ▸ hx)
    have e : (T.rescale f g hf hg hf0 hg0).height = g T.height := rfl
    have e' : (T'.rescale f g hf hg hf0 hg0).height = g T'.height := rfl
    rw [e, e', ← h.height]
    exact ⟨h1, h2⟩

end FurtherTheorems.SLnInjective

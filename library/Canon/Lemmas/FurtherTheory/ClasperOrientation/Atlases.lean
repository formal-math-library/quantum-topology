/-
Two atlases of one clasper differ by turning charts over and rotating nodes; the cores of a leaf.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Normalise
import Mathlib.Topology.Homotopy.Basic

/-!
# The cores of the leaves in two atlases of a clasper

Turning some charts of a second atlas of star charts over and rotating its nodes by whole slots
aligns it with the first one.  The charts which are turned over are told by the twists, and the
cores of a leaf in two aligned atlases are homotopic in the leaf.

## Main results

* `FurtherTheory.exists_aligned_turn`: the charts turned over, the rotations and the twists.
* `FurtherTheory.homotopic_core_of_aligned`: the cores of a leaf in two aligned atlases.
-/

open Set Function Metric Clasper
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherTheory

variable {nl nd nn ne : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {γ γ' : Set M} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist twist' : Fin ne → Bool}
  {χ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The symmetry of the plane of a piece that turns it over if `b` holds, after a rotation by `m`
slots. -/
private def planeSymmetry (b : Bool) (m : Fin 3) : ℂ →L[ℝ] ℂ :=
  (if b then (Complex.conjCLE : ℂ →L[ℝ] ℂ) else ContinuousLinearMap.id ℝ ℂ).comp
    (slotDir m • ContinuousLinearMap.id ℝ ℂ)

private theorem turn_slotRot_zero (b : Bool) (m : Fin 3) (z : ℂ) :
    turn b (slotRot m ((0 : ℝ), z)) = (0, planeSymmetry b m z) := by
  cases b <;> simp [planeSymmetry, turn, turnOver, slotRot]

private theorem det_planeSymmetry (b : Bool) (m : Fin 3) :
    (planeSymmetry b m).det = if b then -1 else 1 := by
  have h1 := Manifold.complexCross_unit_mul (norm_slotDir m) 1 Complex.I
  rw [Manifold.det_eq_complexCross]
  cases b
  · simpa [planeSymmetry, Manifold.complexCross] using h1
  · have : Manifold.complexCross (conj (slotDir m * 1)) (conj (slotDir m * Complex.I)) =
        -Manifold.complexCross (slotDir m * 1) (slotDir m * Complex.I) := by
      simp only [Manifold.complexCross, Complex.conj_re, Complex.conj_im]
      ring
    rw [h1] at this
    simpa [planeSymmetry, Manifold.complexCross] using this

/-- **Aligning a second atlas to a first one**, with the charts turned over and the twists. -/
theorem exists_aligned_turn (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends' twist' χ') :
    ∃ (S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool) (r : Fin nn → Fin 3),
      (∀ c, Aligned χ (fun c => (χ' c ∘ turn (S c)) ∘ slotRot (rotateAt r c)) c) ∧
      (∀ x, (ends' (turnPlace S (rotatePlace r x))).1 = (ends x).1) ∧
      turnTwist ends' twist' S = twist := by
  have hone : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, (1 : ℂ) ∈ interior (piecePlane c) :=
    mem_interior_piecePlane_of_norm_eq_one norm_one
  choose U₀ φ₀ hU₀ hAU₀ hφ₀ hinj₀ hdet₀ hA₀ hint₀ hfr₀ heq₀ hun₀ hchord₀ using
    fun c => h.exists_discTransition h' c
  let S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool := fun c => decide ((fderiv ℝ (φ₀ c) 1).det < 0)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin nl ⊕ Fin nd ⊕ Fin nn → Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      ∀ c, endConstituent (x₀ c) = c ∧ endSlot (x₀ c) = 0 :=
    ⟨Sum.map id (Sum.map id fun v => (v, 0)), by rintro (l | d | v) <;> exact ⟨rfl, rfl⟩⟩
  choose y₀ hy₀ hy₀' using fun c =>
    exists_slot_map_chord (hAU₀ c) (hφ₀ c) (hA₀ c) (hchord₀ c) (x₀ c) (hx₀ c).1
  let r : Fin nn → Fin 3 := fun v => -endSlot (y₀ (Sum.inr (Sum.inr v)))
  have hr : ∀ c, rotateAt r c = -endSlot (y₀ c) := by
    rintro (l | d | v)
    · rcases hb : y₀ (Sum.inl l) with l' | d' | vk <;> have := hy₀ (Sum.inl l) <;>
        rw [hb] at this <;> cases this
      simp [rotateAt, endSlot]
    · rcases hb : y₀ (Sum.inr (Sum.inl d)) with l' | d' | vk <;>
        have := hy₀ (Sum.inr (Sum.inl d)) <;> rw [hb] at this <;> cases this
      simp [rotateAt, endSlot]
    · rfl
  have h₂ := (h'.turn S).rotate r
  have hal : ∀ c, Aligned χ (fun c => (χ' c ∘ turn (S c)) ∘ slotRot (rotateAt r c)) c := fun c => by
    obtain ⟨U, φ, hU, hAU, hφ, hinj, hdet, hA, hint, hfr, heq, huniq, -⟩ :=
      h.exists_discTransition h₂ c
    have hL : ∀ z ∈ piecePlane c, planeSymmetry (S c) (rotateAt r c) z ∈ piecePlane c :=
      fun z hz => by
        have h2 := turn_mem_stdPiece (S c) (slotRot_mem_stdPiece (rotateAt r c)
          ((mem_stdPiece_iff c (0, z)).2 ⟨rfl, hz⟩))
        rw [turn_slotRot_zero, mem_stdPiece_iff] at h2
        exact h2.2
    obtain ⟨hEq, hd⟩ := h.transition_comp (q := χ' c)
      (q₁ := (χ' c ∘ turn (S c)) ∘ slotRot (rotateAt r c))
      (L := planeSymmetry (S c) (rotateAt r c)) (hU₀ c) (hAU₀ c) (hφ₀ c) (hA₀ c) (heq₀ c) hA heq hL
      (fun z _ => congrArg (χ' c) (turn_slotRot_zero _ _ z))
    have hcancel : planeSymmetry (S c) (rotateAt r c) (slotDir (endSlot (y₀ c))) = 1 := by
      have : slotDir (rotateAt r c) * slotDir (endSlot (y₀ c)) = 1 := by
        rw [hr, ← slotDir_add, neg_add_cancel, slotDir_eq_cases]
        rfl
      cases S c <;> simp [planeSymmetry, this]
    have hz₁ : slotDir (endSlot (y₀ c)) ∈ interior (piecePlane c) :=
      mem_interior_piecePlane_of_norm_eq_one (norm_slotDir _) c
    have hpos : 0 < (fderiv ℝ φ (slotDir (endSlot (y₀ c)))).det := by
      rw [hd _ hz₁, hcancel, det_planeSymmetry]
      have hne := hdet₀ c 1 (hAU₀ c (interior_subset (hone c)))
      by_cases hS : (fderiv ℝ (φ₀ c) 1).det < 0
      · simp [S, hS]
      · simpa [S, hS] using lt_of_le_of_ne (not_lt.1 hS) (Ne.symm hne)
    have hk : ∀ z ∈ discPlane, slotCoord (endSlot (y₀ c)) z = 2 →
        φ z ∈ discPlane ∧ slotCoord (endSlot (y₀ c)) (φ z) = 2 := fun z hz hz2 => by
      obtain ⟨i, hik, hi⟩ := exists_discCap (endSlot (y₀ c)) false
      have hzA : z ∈ piecePlane c := by
        obtain ⟨t, ht, rfl⟩ := (discShape_mem_cap_iff hi z).2 ⟨hz, hik.symm ▸ hz2⟩
        exact frontier_discPlane_subset_piecePlane c (discShape.pt_mem_frontier i ht)
      rw [hEq hzA]
      refine hy₀' c _ (piecePlane_subset c (hL z hzA)) ?_
      have h0 : slotDir 0 = 1 := by
        rw [slotDir_eq_cases]
        rfl
      have e : ∀ y : ℂ, slotCoord (endSlot (y₀ c)) y = (slotDir (-endSlot (y₀ c)) * y).re :=
        fun y => by rw [← conj_slotDir]; rfl
      rw [(hx₀ c).2, ← hz2, e, ← hr]
      cases S c <;> simp [planeSymmetry, slotCoord, h0]
    obtain ⟨U', hU'U, hU'o, hAU', hdet', hfix⟩ :=
      exists_fixed_caps hU hAU hφ hinj hdet hA hfr (interior_subset hz₁) hpos hk
    exact ⟨U', φ, hU'o, hAU', hφ.mono hU'U, hinj.mono hU'U, hdet', hA, hint, hfr, heq,
      fun z hz => huniq z (hU'U hz), hfix⟩
  have he := fun x => h.edge_eq_of_aligned h₂ x (hal _)
  exact ⟨S, r, hal, he, h.twist_eq_of_aligned (h₂.congr_ends (ends' := ends) fun x => (he x).symm)
    hal⟩

/-- A point of the rim and its image under an alignment are joined by a segment outside the disc
of radius two. -/
private theorem segment_subset_of_aligned {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U)
    (hQU : frontier discPlane ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U) (hinj : InjOn φ U)
    (hdet : ∀ z ∈ U, 0 < (fderiv ℝ φ z).det)
    (hfr : MapsTo φ (frontier discPlane) (frontier discPlane))
    (hfix : ∀ i, φ (discShape.pt i (discShape.lo i)) = discShape.pt i (discShape.lo i) ∧
      φ (discShape.pt i (discShape.hi i)) = discShape.pt i (discShape.hi i))
    {w : ℂ} (hw : w ∈ frontier discPlane) : ∀ v ∈ segment ℝ (φ w) w, v ∈ discPlane ∧ 2 ≤ ‖v‖ := by
  obtain ⟨i, t, ht, rfl⟩ := discShape.mem_frontier_iff.1 hw
  obtain ⟨u, u', -, -, -, hu⟩ := discShape.exists_param hU hQU hφ hinj hdet hfr (i₀ := i) (hfix i).1
    (hfix i).2 i
  obtain ⟨hut, e, -⟩ := hu t ht
  have hh : ∀ t ∈ Icc (discShape.lo i) (discShape.hi i),
      2 ≤ discShape.across i (discShape.pt i t) := fun t ht => by
    rw [discShape.across_pt]
    show 2 ≤ discHeight i t
    by_cases hi : discIsArc i
    · have := arcHeight_lb (t := t) (abs_le.2 (by simpa [discShape, discEnd, hi] using ht))
      rw [discHeight, if_pos hi]
      linarith
    · rw [discHeight, if_neg hi]
  intro v hv
  refine ⟨convex_discPlane.segment_subset (isCompact_discPlane.isClosed.frontier_subset (hfr hw))
    (isCompact_discPlane.isClosed.frontier_subset hw) hv, ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  have h1 : 2 ≤ discShape.across i (a • φ (discShape.pt i t) + b • discShape.pt i t) := by
    rw [map_add, map_smul, map_smul, e, smul_eq_mul, smul_eq_mul]
    nlinarith [hh _ hut, hh t ht]
  refine h1.trans ((Complex.re_le_norm _).trans_eq ?_)
  exact (norm_mul _ _).trans (by rw [RCLike.norm_conj, discShape.norm_dir, one_mul])

/-- The plane annulus of a leaf. -/
private abbrev Ring : Type := {z : ℂ // z ∈ discPlane \ ball (0 : ℂ) (1 / 2)}

/-- The way outwards from a point of the unit circle to the rim, at the time `s`. -/
private def toRim (s : ℝ) (z : Circle) : ℂ :=
  (1 - s + s * (gauge discPlane (z : ℂ))⁻¹) • (z : ℂ)

private theorem discPlane_mem_nhds : discPlane ∈ 𝓝 (0 : ℂ) :=
  mem_interior_iff_mem_nhds.1 discShape.zero_mem

private theorem gauge_circle (z : Circle) :
    0 < gauge discPlane (z : ℂ) ∧ gauge discPlane (z : ℂ) ≤ 1 / 2 := by
  have h1 := le_gauge_discPlane (z : ℂ)
  have h2 := gauge_discPlane_le (z : ℂ)
  rw [Circle.norm_coe] at h1 h2
  exact ⟨by linarith, h2⟩

private theorem continuous_toRim : Continuous fun p : unitInterval × Circle => toRim p.1 p.2 := by
  have : Continuous fun p : unitInterval × Circle => (gauge discPlane (p.2 : ℂ))⁻¹ :=
    ((continuous_gauge convex_discPlane discPlane_mem_nhds).comp (by fun_prop)).inv₀
      fun p => (gauge_circle p.2).1.ne'
  unfold toRim
  fun_prop

private theorem toRim_factor {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : Circle) :
    1 ≤ 1 - s + s * (gauge discPlane (z : ℂ))⁻¹ ∧
      gauge discPlane (toRim s z) = (1 - s) * gauge discPlane (z : ℂ) + s := by
  obtain ⟨h0, h2⟩ := gauge_circle z
  have h1 : 1 ≤ (gauge discPlane (z : ℂ))⁻¹ := (one_le_inv₀ h0).2 (by linarith)
  have h3 : 1 ≤ 1 - s + s * (gauge discPlane (z : ℂ))⁻¹ := by nlinarith [hs.1]
  refine ⟨h3, ?_⟩
  rw [toRim, gauge_smul_of_nonneg (by linarith), smul_eq_mul, add_mul, mul_assoc,
    inv_mul_cancel₀ h0.ne', mul_one]

private theorem toRim_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : Circle) :
    toRim s z ∈ discPlane \ ball (0 : ℂ) (1 / 2) := by
  obtain ⟨h1, h2⟩ := toRim_factor hs z
  refine ⟨?_, fun hb => ?_⟩
  · rw [← isCompact_discPlane.isClosed.closure_eq, ← gauge_le_one_iff_mem_closure
      convex_discPlane discPlane_mem_nhds, h2]
    nlinarith [hs.1, hs.2, (gauge_circle z).2]
  · rw [mem_ball_zero_iff, toRim, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by linarith)] at hb
    linarith

private theorem toRim_one_mem_frontier (z : Circle) : toRim 1 z ∈ frontier discPlane := by
  rw [← gauge_eq_one_iff_mem_frontier convex_discPlane discPlane_mem_nhds,
    (toRim_factor (right_mem_Icc.2 zero_le_one) z).2]
  simp

/-- The circle at the time `s` on the way to the rim. -/
private def ringCircle (s : unitInterval) : C(Circle, Ring) :=
  ⟨fun z => ⟨toRim s z, toRim_mem s.2 z⟩,
    (continuous_toRim.comp (by fun_prop : Continuous fun z : Circle => (s, z))).subtype_mk _⟩

private theorem homotopic_ringCircle : (ringCircle 0).Homotopic (ringCircle 1) :=
  ⟨⟨⟨fun p => ⟨toRim p.1 p.2, toRim_mem p.1.2 p.2⟩, continuous_toRim.subtype_mk _⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

omit [TopologicalSpace M] in
/-- **The cores of a leaf** in two aligned atlases are homotopic in the leaf. -/
theorem homotopic_core_of_aligned {l : Fin nl} (hal : Aligned χ χ' (Sum.inl l)) {X : Type*}
    [TopologicalSpace X] {j : M → X}
    (hj : ContinuousOn (fun z : ℂ => j (χ (Sum.inl l) (0, z))) (discPlane \ ball 0 (1 / 2)))
    {a b : C(Circle, X)} (ha : ∀ z : Circle, a z = j (χ (Sum.inl l) (0, (z : ℂ))))
    (hb : ∀ z : Circle, b z = j (χ' (Sum.inl l) (0, (z : ℂ)))) : a.Homotopic b := by
  obtain ⟨U, φ, hU, hAU, hφ, hinj, hdet, hA, -, hfr, heq, -, hfix⟩ := hal
  have hQU :=
    (frontier_discPlane_subset_piecePlane (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn)).trans hAU
  obtain ⟨G, hG⟩ : ∃ G : C(Ring, X), ∀ z, G z = j (χ (Sum.inl l) (0, z.1)) :=
    ⟨⟨_, hj.domRestrict⟩, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : C(Ring, Ring), ∀ z, (Φ z).1 = φ z.1 :=
    ⟨⟨fun z => ⟨φ z.1, hA.le (mem_image_of_mem φ z.2)⟩,
      ((hφ.continuousOn.mono hAU).domRestrict).subtype_mk _⟩, fun _ => rfl⟩
  have hrim : (Φ.comp (ringCircle 1)).Homotopic (ringCircle 1) := by
    have hc : Continuous fun p : unitInterval × Circle =>
        (1 - (p.1 : ℝ)) • (Φ (ringCircle 1 p.2)).1 + (p.1 : ℝ) • (ringCircle 1 p.2).1 := by
      have h1 := (ringCircle 1).continuous.comp (continuous_snd (X := unitInterval))
      have h2 := continuous_subtype_val.comp (continuous_fst (X := unitInterval) (Y := Circle))
      exact ((continuous_const.sub h2).smul
        (continuous_subtype_val.comp (Φ.continuous.comp h1))).add
        (h2.smul (continuous_subtype_val.comp h1))
    have hmem : ∀ p : unitInterval × Circle, (1 - (p.1 : ℝ)) • (Φ (ringCircle 1 p.2)).1 +
        (p.1 : ℝ) • (ringCircle 1 p.2).1 ∈ discPlane \ ball (0 : ℂ) (1 / 2) := fun p => by
      obtain ⟨h1, h2⟩ := segment_subset_of_aligned hU hQU hφ hinj hdet hfr hfix
        (toRim_one_mem_frontier p.2) _
        ⟨1 - p.1, p.1, by linarith [p.1.2.2], p.1.2.1, by ring, rfl⟩
      rw [hΦ]
      exact ⟨h1, fun hb => absurd (mem_ball_zero_iff.1 hb) (not_lt.2 (le_trans (by norm_num) h2))⟩
    exact ⟨⟨⟨fun p => ⟨_, hmem p⟩, hc.subtype_mk hmem⟩, fun z => Subtype.ext (by simp),
      fun z => Subtype.ext (by simp)⟩⟩
  have e0 : ∀ z : Circle, (ringCircle 0 z).1 = z := fun z => by simp [ringCircle, toRim]
  have ea : a = G.comp (ringCircle 0) := ContinuousMap.ext fun z => by
    rw [ha, ContinuousMap.comp_apply, hG, e0]
  have eb : b = G.comp (Φ.comp (ringCircle 0)) := ContinuousMap.ext fun z => by
    rw [hb, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hG, hΦ,
      heq _ (ringCircle 0 z).2, e0]
  rw [ea, eb]
  exact (ContinuousMap.Homotopic.refl G).comp (homotopic_ringCircle.trans
    (hrim.symm.trans ((ContinuousMap.Homotopic.refl Φ).comp homotopic_ringCircle.symm)))

end FurtherTheory

end

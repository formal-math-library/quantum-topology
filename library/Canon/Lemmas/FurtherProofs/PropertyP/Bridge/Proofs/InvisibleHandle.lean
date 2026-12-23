/-
Holes with a handle are invisible.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.EmptyPlace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Fourfold
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.HandleNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Ring
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.DividedPlaces

/-!
# Holes with a handle

If a hole has a handle, then there is a neck over a surface of genus two around it.  The space
behind the neck is compact, and copies of the surface can be moved there and vanish.  But four
copies do not make the numbers zero.  So all numbers are zero.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.IsHandleChart.isInvisible`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

namespace HoledCylinder.IsHandleChart

variable {C : HoledCylinder} {κ : ℂ × ℝ → C} {t₀ δ : ℝ} {Φ : ℂ × ℝ → ℝ}

/-- **Holes with a handle are invisible.** -/
theorem isInvisible {n : Counting} (hn : IsInvariant n) (hn4 : HasFourfold n) (hΦ : IsHandle Φ)
    (hC : C.IsHandleChart κ t₀ δ Φ) :
    C.IsInvisible n ((fun p : ℝ × ℂ × ℝ => (t₀ + δ * p.1, κ p.2)) '' handleRegion) := by
  intro v hv hv1 X j hj hX l hl hlj
  obtain ⟨K, k, ε, ⟨hK, hKl⟩, hε, hk, hkv, hkb, hks⟩ := hC.exists_neck hΦ hv hv1
  have hε1 : ε * Real.exp (-1) < ε :=
    mul_lt_of_lt_one_right hε (Real.exp_lt_one_iff.2 (by norm_num))
  set κ' : ℝ × ℂ × ℝ → ℝ × C := fun p => (t₀ + δ * p.1, κ p.2)
  have hκi : InjOn κ' handleRegion := fun p hp q hq h => Prod.ext
    (mul_left_cancel₀ hC.pos.ne' (add_left_cancel (congrArg Prod.fst h)))
    (hC.injOn hp.2 hq.2 (congrArg Prod.snd h))
  have hκl {p} (hp : p ∈ handleRegion) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ × ℝ) (𝓘(ℝ).prod (𝓡 3)) ∞ κ' p :=
    isLocalDiffeomorphAt_cylinderChart hC.pos.ne' t₀ (hC.isLocalDiffeomorphAt hp.2)
  have hk' : Piece.IsPart fun x => j (k x) := hj.isPart.comp hk
  have hkv' : Piece.CarriesField (fun x => j (k x)) (fun _ => unitI) X.complexField :=
    hj.carriesField.comp hkv hj.isPart hk
  -- the parts of the region where the height has given values
  let H : Set (ℝ × ℂ × ℝ) := {p | p.2.1 ≠ 0 ∧ 0 < turnedHeight Φ p}
  have hH : H ⊆ handleRegion := fun p hp => hΦ.mem_of_turnedHeight_pos hp.1 hp.2
  let D (T : Set ℝ) : Set X.toPiece := j '' (C.base ⁻¹' (κ' '' (H ∩ turnedHeight Φ ⁻¹' T)))
  have hD {T : Set ℝ} {y : C.piece} {p : ℝ × ℂ × ℝ} (hp : p ∈ H) (hy : C.base y = κ' p) :
      j y ∈ D T ↔ turnedHeight Φ p ∈ T := by
    refine ⟨?_, fun h => ⟨y, ⟨p, ⟨hp, h⟩, hy.symm⟩, rfl⟩⟩
    rintro ⟨y', ⟨p', hp', hy'⟩, h⟩
    rw [hj.isPart.injective h, hy] at hy'
    exact hκi (hH hp'.1) (hH hp) hy' ▸ hp'.2
  have hHo : IsOpen {p : ℝ × ℂ × ℝ | p.2.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  have hHT {T : Set ℝ} (hT : IsOpen T) : IsOpen (H ∩ turnedHeight Φ ⁻¹' T) := by
    convert hΦ.continuousOn_turnedHeight.isOpen_inter_preimage hHo (isOpen_Ioi.inter hT)
      (s := {p : ℝ × ℂ × ℝ | p.2.1 ≠ 0}) (t := Ioi 0 ∩ T) using 1
    ext p
    exact and_assoc
  have hDo {T : Set ℝ} (hT : IsOpen T) : IsOpen (D T) := by
    refine hj.isPart.isOpenEmbedding.isOpenMap _ (IsOpen.preimage contMDiff_base.continuous ?_)
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [← (hκl (hH hp.1)).map_nhds_eq']
    exact Filter.image_mem_map ((hHT hT).mem_nhds hp)
  have hDc : IsCompact (D (Ici ε)) := by
    have h1 : H ∩ turnedHeight Φ ⁻¹' Ici ε = {p | p.2.1 ≠ 0 ∧ ε ≤ turnedHeight Φ p} :=
      Set.ext fun p => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hε.trans_le h.2⟩, h.2⟩⟩
    refine (isCompact_preimage_base (((h1 ▸ hΦ.isCompact_le_turnedHeight hε)).image_of_continuousOn
      fun p hp => (hκl (hH hp.1)).contMDiffAt.continuousAt.continuousWithinAt) ?_).image
      hj.isPart.contMDiff.continuous
    rintro _ ⟨p, hp, rfl⟩
    have h2 := hH hp.1
    exact ⟨hC.mem_region h2.1 h2.2, fun h3 => turnedHole_ne_zero hp.1.2
      (turnedHole_eq_zero_iff.2 ((hC.hole_eq_zero h2.1 h2.2).1 h3))⟩
  have hDg {T : Set ℝ} (g : Fin 2 → ℤˣ) : ∀ x ∈ D T, g • x ∈ D T := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨g • y, (congrArg (· ∈ κ' '' (H ∩ turnedHeight Φ ⁻¹' T))
      (HoledCylinder.base_smul g y)).mpr hy, hj.isPart.map_smul g y⟩
  -- the neck
  have hkD {T : Set ℝ} (x : K.piece) : j (k x) ∈ D T ↔ ε * ‖K.plane x‖ ∈ T := by
    obtain ⟨p, h0, h1, h2, -⟩ := hkb x
    have h3 : 0 < turnedHeight Φ p := h2 ▸ mul_pos hε (norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x))
    rw [hD ⟨h0, h3⟩ h1, h2]
  have hks' {x : X.toPiece} (h : x ∈ D (Ioo (ε * Real.exp (-1)) (ε * Real.exp 1))) :
      x ∈ range fun x => j (k x) := by
    obtain ⟨y, ⟨p, hp, hy⟩, rfl⟩ := h
    obtain ⟨x, rfl⟩ := hks p hp.1.1 hp.2 y hy.symm
    exact ⟨x, rfl⟩
  -- the angle
  let u : ℝ × ℂ × ℝ → ℂ := fun p => turnedHole Φ p / ‖turnedHole Φ p‖
  let Ω : X.toPiece → ℂ := Function.extend j
    (fun y => u (Function.invFunOn κ' handleRegion (C.base y))) 1
  have hΩ {y : C.piece} {p : ℝ × ℂ × ℝ} (hp : p ∈ handleRegion) (hy : C.base y = κ' p) :
      Ω (j y) = u p := by
    refine (hj.isPart.injective.extend_apply _ _ y).trans ?_
    rw [hy, hκi.leftInvOn_invFunOn hp]
  have hkr : (range fun x => j (k x)) ⊆ j '' (C.base ⁻¹' (κ' '' handleRegion)) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, h0, h2, h3, -⟩ := hkb x
    exact ⟨k x, ⟨p, hH ⟨h0, h3 ▸ mul_pos hε (norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x))⟩,
      h2.symm⟩, rfl⟩
  have hs : K.IsSeparating fun x => j (k x) := by
    refine ⟨(D (Ici ε))ᶜ, hDc.isClosed.isOpen_compl, fun g x hx h2 => hx ?_, ?_, ?_, ?_⟩
    · have h3 := hDg g⁻¹ _ h2
      rwa [inv_smul_smul] at h3
    · convert (hDo (isOpen_Ioi (a := ε))).isClosed_compl using 1
      ext x
      constructor
      · rintro (hx | ⟨x, hx, rfl⟩) h2
        · obtain ⟨y, ⟨p, hp, hy⟩, rfl⟩ := h2
          exact hx ((hD hp.1 hy.symm).2 (Ioi_subset_Ici_self hp.2))
        · have h3 : ε < ε * ‖K.plane x‖ := (hkD x).1 h2
          rw [show ‖K.plane x‖ = 1 from hx, mul_one] at h3
          exact h3.false
      · intro hx
        refine or_iff_not_imp_left.2 fun h2 => ?_
        obtain ⟨y, ⟨p, hp, hy⟩, rfl⟩ := not_not.1 h2
        have h3 : turnedHeight Φ p = ε :=
          (not_lt.1 fun h3 => hx ((hD hp.1 hy.symm).2 h3)).antisymm hp.2
        obtain ⟨x, h4⟩ := hks' (x := j y) ((hD hp.1 hy.symm).2 (by
          rw [h3]
          exact ⟨hε1, lt_mul_of_one_lt_right hε (Real.one_lt_exp_iff.2 one_pos)⟩))
        have h5 : j (k x) ∈ D {ε} := (show j (k x) = j y from h4) ▸ (hD hp.1 hy.symm).2 h3
        exact ⟨x, (mul_eq_left₀ hε.ne').1 ((hkD x).1 h5), h4⟩
    · rintro _ ⟨x, hx, rfl⟩ h2
      exact ((mul_lt_iff_lt_one_right hε).2 hx).not_ge ((hkD x).1 h2)
    · refine disjoint_left.2 ?_
      rintro _ hx ⟨x, h2, rfl⟩
      exact hx ((hkD x).2 (le_mul_of_one_le_right hε.le (le_of_lt h2)))
  -- every surface is divided
  obtain ⟨V, W, hVo, hVG, hVW, hkV, h1⟩ := hn4 hk' hK hKl hkv' hs hX
  have hf (l) : SurfaceNeck.neckForm (K := K) (J := Empty) (e := fun t => t.elim) (fun t => t.elim)
      l n 1 = n X l := by
    refine (SurfaceNeck.neckForm_monomial _ 0).trans ?_
    rw [SurfaceNeck.allPlaces, Finset.univ_eq_empty, Finset.toList_empty, List.flatMap_nil,
      List.nil_append]
  by_contra h0
  obtain ⟨l₀, l₁, hl', h2, h3, h4, h5⟩ := SurfaceNeck.exists_neckForm_ne_zero (K := K) (T := Empty)
    (d := fun t => t.elim) (fun t => t.elim) (fun t => t.elim) hn hX hVo.1 hVo.2 hVG.1 hVG.2 hVW hl
    (fun _ _ t => t.elim) (fun p hp x hx => hkV fun h => disjoint_left.1 (hlj p hp) hx (hkr h))
    (P := 1) (by rwa [hf, Int.cast_ne_zero])
  have hlj' (p) (hp : p ∈ l₀ ++ l₁) :
      Disjoint p.zeros (j '' (C.base ⁻¹' (κ' '' handleRegion))) := by
    obtain ⟨p', hp', hp''⟩ := h4 p hp
    exact (hlj p' hp').mono_left hp''
  rw [hf, Int.cast_ne_zero] at h5
  refine h1 hl' (fun p hp => (hlj' p hp).mono_right hkr)
    (List.forall_mem_append.2 ⟨fun p hp => .inr (h2 p hp), fun p hp => .inl (h3 p hp)⟩) h5
    (hn.number_places_eq_zero hX hk' (W := D (Ioi (ε * Real.exp (-1)))) (Z := D (Ici ε)) (Ω := Ω)
      (hDo isOpen_Ioi) ?_ hDc hDg ?_ ?_ ?_ ?_ ?_ hl' ?_ 3)
  · -- the neck is in the region
    rintro _ ⟨x, rfl⟩
    exact (hkD x).2 (mul_lt_mul_of_pos_left (SurfaceNeck.base_mem x).1 hε)
  · -- the part behind the neck
    ext x
    constructor
    · rintro ⟨y, ⟨p, hp, hy⟩, rfl⟩
      rcases le_or_gt ε (turnedHeight Φ p) with h | h
      · exact .inl ((hD hp.1 hy.symm).2 h)
      · obtain ⟨x, hx⟩ := hks' ((hD hp.1 hy.symm).2 ⟨hp.2, h.trans_le (le_mul_of_one_le_right hε.le
          (Real.one_le_exp zero_le_one))⟩)
        refine .inr ⟨x, ?_, hx⟩
        have h2 : j (k x) ∈ D (Iio ε) := (show j (k x) = j y from hx) ▸ (hD hp.1 hy.symm).2 h
        exact (mul_lt_iff_lt_one_right hε).1 ((hkD x).1 h2)
    · rintro (⟨y, ⟨p, hp, hy⟩, rfl⟩ | ⟨x, -, rfl⟩)
      · exact (hD hp.1 hy.symm).2 (hε1.trans_le hp.2)
      · exact (hkD x).2 (mul_lt_mul_of_pos_left (SurfaceNeck.base_mem x).1 hε)
  · -- the angle is smooth
    rintro _ ⟨y, ⟨p, hp, hy⟩, rfl⟩
    refine ((hj.isPart.isLocalDiffeomorph y).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    rw [show Ω ∘ j = (fun b => u (Function.invFunOn κ' handleRegion b)) ∘ C.base from
      funext fun y => hj.isPart.injective.extend_apply
        (fun y => u (Function.invFunOn κ' handleRegion (C.base y))) 1 y]
    refine ContMDiffAt.comp y ?_ (contMDiff_base y)
    rw [← hy]
    refine (hκl (hH hp.1)).contMDiffAt_comp_iff.1 ?_
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => z / ‖z‖) (turnedHole Φ p) :=
      contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ
        (turnedHole_ne_zero hp.1.2))).inv (by simpa using turnedHole_ne_zero hp.1.2))
    refine (h2.comp p (hΦ.contDiffOn_turnedHole.contDiffAt
      (hHo.mem_nhds hp.1.1))).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_handleRegion.mem_nhds (hH hp.1)] with q hq
    exact congrArg u (hκi.leftInvOn_invFunOn hq)
  · rintro _ ⟨y, ⟨p, hp, hy⟩, rfl⟩
    rw [hΩ (hH hp.1) hy.symm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (turnedHole_ne_zero hp.1.2))]
  · rintro g _ ⟨y, ⟨p, hp, hy⟩, rfl⟩
    rw [← hj.isPart.map_smul, hΩ (hH hp.1) hy.symm,
      hΩ (hH hp.1) ((HoledCylinder.base_smul g y).trans hy.symm)]
  · intro x
    obtain ⟨p, h0, h2, h3, r, hr, h4⟩ := hkb x
    have h5 : p ∈ handleRegion := hH ⟨h0, h3 ▸ mul_pos hε
      (norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x))⟩
    refine (hΩ h5 h2).trans ?_
    show turnedHole Φ p / ‖turnedHole Φ p‖ = _
    rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  · exact fun p hp => (hlj' p hp).mono_right (image_mono (preimage_mono (image_mono fun p hp =>
      hH hp.1)))

end HoledCylinder.IsHandleChart

end FurtherProofs.PropertyP

/-
Model singular connections for the links with an arc that come from meridian disks.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.FurtherProofs.SingularModel.DiskCoordinates
import Canon.Lemmas.FurtherProofs.SingularModel.ModelMap

/-!
# Model singular connections exist

The link with an arc of a meridian disk `D` consists of a link `K` crossed by the disk, the boundary
of the disk and a radius.  With the coordinates `w` and `h` about the disk the map
`(1 - |w|² + i h, w)` carries it to the Hopf link with its arc near the disk, and away from the disk
the first number is replaced by `-1` and the second one by a function that vanishes on `K`.

## Main definition

* `FurtherProofs.SingularModel.diskMap`: a meridian disk as a map to the quaternions.

## Main results

* `FurtherProofs.SingularModel.exists_isModelMap`: the map to the Hopf link.
* `FurtherProofs.SingularModel.exists_isSingularModel`: model singular connections exist.
-/

open scoped Quaternion ContDiff Topology Manifold
open Metric Filter SingularInstanton SingularInstanton.ArcLink

noncomputable section

namespace FurtherProofs.SingularModel

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n}
  {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- A meridian disk of a link in the 3-sphere, as a map to the quaternions. -/
def diskMap (D : MeridianDisk K i t v) (z : ℂ) : ℍ[ℝ] := toQuaternion (D z)

/-- A meridian disk lies on the unit sphere. -/
theorem norm_diskMap (D : MeridianDisk K i t v) (z : ℂ) : ‖diskMap D z‖ = 1 :=
  (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (D z).2)

/-- A meridian disk is smooth as a map to the quaternions. -/
theorem contDiff_diskMap (D : MeridianDisk K i t v) : ContDiff ℝ ∞ (diskMap D) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contDiff_toQuaternion.comp
    (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp D.contMDiff))

/-- The differential of a meridian disk as a map to the quaternions. -/
theorem fderiv_diskMap (D : MeridianDisk K i t v) (z u : ℂ) :
    fderiv ℝ (diskMap D) z u = toQuaternion
      ((mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (D z) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D z : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) u)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (D z) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp z h1 (D.mdifferentiableAt z)
  rw [mfderiv_eq_fderiv] at h2
  have h3 : DifferentiableAt ℝ (fun z => (D z : EuclideanSpace ℝ (Fin 4))) z :=
    (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp D.contMDiff)).differentiable
      (n := ∞) (by simp) z
  refine (DFunLike.congr_fun (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv
    |>.hasFDerivAt.comp z h3.hasFDerivAt).fderiv u).trans ?_
  exact congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => toQuaternion (L u)) h2

/-- A meridian disk is an immersion as a map to the quaternions. -/
theorem injective_fderiv_diskMap (D : MeridianDisk K i t v) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Function.Injective (fderiv ℝ (diskMap D) z) := fun u u' h => by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [fderiv_diskMap, fderiv_diskMap] at h
  exact D.mfderiv_injective hz (Manifold.injective_mfderiv_coe_sphere (m := 3) (D z)
    (Quaternion.linearIsometryEquivTuple.symm.injective h))

/-- The velocity of the link at the centre of a meridian disk is not tangent to the disk. -/
theorem fderiv_diskMap_ne (D : MeridianDisk K i t v) (u : ℂ) :
    fderiv ℝ (diskMap D) 0 u ≠
      toQuaternion (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t) := fun h => by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [fderiv_diskMap, deriv_coe_eq_mfderiv (K.contMDiff i)] at h
  exact D.mfderiv_ne u (Manifold.injective_mfderiv_coe_sphere (m := 3) (D 0)
    ((Quaternion.linearIsometryEquivTuple.symm.injective h).trans
      (mfderiv_coe_congr_point D.apply_zero.symm _)))

/-- The points of the link and the arc of a meridian disk. -/
theorem mem_singularSet_arcLink (D : MeridianDisk K i t v) {x : ℍ[ℝ]} :
    x ∈ D.arcLink.singularSet ↔ (∃ j s, x = toQuaternion (K j s)) ∨
      ∃ z : ℂ, x = diskMap D z ∧ (‖z‖ = 1 ∨ z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1) := by
  constructor
  · rintro (⟨j, s, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [D.arcLink_link_last]
        exact Or.inr ⟨_, rfl, Or.inl (Complex.norm_exp_ofReal_mul_I s)⟩
      · rw [D.arcLink_link_castSucc]
        exact Or.inl ⟨j, s, rfl⟩
    · exact Or.inr ⟨s, rfl, Or.inr (by simpa using hs)⟩
  · rintro (⟨j, s, rfl⟩ | ⟨z, rfl, hz | ⟨h1, h2⟩⟩)
    · exact Or.inl ⟨j.castSucc, s, by rw [D.arcLink_link_castSucc]⟩
    · obtain ⟨s, rfl⟩ := Complex.norm_eq_one_iff _ |>.1 hz
      exact Or.inl ⟨Fin.last n, s, by rw [D.arcLink_link_last]; rfl⟩
    · refine Or.inr ⟨z.re, h2, ?_⟩
      rw [show z = (z.re : ℂ) from Complex.ext rfl h1]
      rfl

/-- The link with an arc of a meridian disk has a model map.  On the disk its second number is the
parameter.  The component which the disk meets crosses the ray of the first numbers in `[0, ∞)` at
the centre of the disk, and the rest of the link lies off this ray. -/
theorem exists_isModelMap (D : MeridianDisk K i t v) :
    ∃ Ψ, IsModelMap D.arcLink Ψ ∧ (∀ z, ‖z‖ ≤ 1 → Ψ (diskMap D z) = (1 - (‖z‖ : ℂ) ^ 2, z)) ∧
      (∀ j s, K j s ≠ D 0 → -(Ψ (toQuaternion (K j s))).1 ∈ Complex.slitPlane) ∧
        (fderiv ℝ Ψ (diskMap D 0) (toQuaternion
          (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t))).1.im ≠ 0 := by
  set Γ := D.arcLink with hΓ
  set X := diskMap D with hXdef
  have hX : ContDiff ℝ ∞ X := contDiff_diskMap D
  have hn : ∀ z, ‖X z‖ = 1 := norm_diskMap D
  set c : ℝ → ℍ[ℝ] := fun s => toQuaternion (Γ.link i.castSucc s) with hc
  have hcK (j : Fin n) (s : ℝ) : toQuaternion (Γ.link j.castSucc s) = toQuaternion (K j s) := by
    rw [hΓ, D.arcLink_link_castSucc]
  have hct : c t = X 0 := by
    rw [hc, hXdef, diskMap, D.apply_zero]
    exact hcK i t
  obtain ⟨V, w, h, hV, hw, hh, hXV, hh0, hw0, hwc, hker⟩ := exists_diskCoordinates hX hn
    (fun z hz => injective_fderiv_diskMap D hz) (fun z hz z' hz' e => D.injOn hz hz'
      (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective e)))
    (contDiff_link i.castSucc) (norm_link i.castSucc) hct fun u e => fderiv_diskMap_ne D u <| by
      rw [e, (hasDerivAt_link i.castSucc t).deriv, hΓ, D.arcLink_link_castSucc]
  have hXn (z : ℂ) (hz : ‖z‖ ≤ 1) : V ∈ 𝓝 (X z) := hV.mem_nhds (hXV z hz).1
  have hws : IsSubmersive w (c t) := fun z => by
    rw [hct]
    refine ⟨fderiv ℝ X 0 z, inner_fderiv_disk_eq_zero hX hn 0 z, ?_⟩
    have h1 : DifferentiableAt ℝ w (X 0) :=
      (hw.contDiffAt (hXn 0 (by simp))).differentiableAt (by simp)
    exact DFunLike.congr_fun ((h1.hasFDerivAt.comp 0
      (hX.differentiable (by simp) 0).hasFDerivAt).unique ((hasFDerivAt_id _).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (closedBall_mem_nhds 0 one_pos) fun z hz =>
          (hXV z (mem_closedBall_zero_iff.1 hz)).2.1))) z
  obtain ⟨ζ, hζ, hζw, hζs⟩ := exists_isSubmersive_eventuallyEq (Γ := Γ) (w := w)
    (Filter.mem_of_superset (show V ∈ 𝓝 (c t) from hct ▸ hXn 0 (by simp)) fun y hy =>
      hw.contDiffAt (hV.mem_nhds hy)) hwc hws
  -- the part of the link away from the disk
  set U : Set ℍ[ℝ] := {y | ζ =ᶠ[𝓝 y] w}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun y hy => eventually_eventually_nhds.2 hy
  set S : Set ℍ[ℝ] := ⋃ j, Set.range fun s => toQuaternion (K j s)
  have hS : IsClosed S := isClosed_iUnion_of_finite fun j => by
    have h1 := ((K.isCompact_range j).image continuous_subtype_val).image
      contDiff_toQuaternion.continuous
    rw [← Set.range_comp, ← Set.range_comp] at h1
    exact h1.isClosed
  have hSΓ {x : ℍ[ℝ]} (hx : x ∈ S) : ∃ j s, x = toQuaternion (Γ.link (Fin.castSucc j) s) := by
    obtain ⟨j, s, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨j, s, (hcK j s).symm⟩
  have hSX (z : ℂ) (hz : ‖z‖ ≤ 1) (hx : X z ∈ S) : z = 0 := by
    obtain ⟨j, s, e⟩ := Set.mem_iUnion.1 hx
    exact D.eq_zero_of_apply_eq hz
      (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective e)).symm
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℍ[ℝ])
    (n := (⊤ : ℕ∞)) (s := Vᶜ ∪ S ∩ Uᶜ) (t := X '' closedBall 0 1)
    (hV.isClosed_compl.union (hS.inter hU.isClosed_compl))
    ((isCompact_closedBall 0 1).image hX.continuous).isClosed (by
      rw [Set.disjoint_right]
      rintro _ ⟨z, hz, rfl⟩ (hx | ⟨hx, hx'⟩)
      · exact hx (hXV z (mem_closedBall_zero_iff.1 hz)).1
      · rw [hSX z (mem_closedBall_zero_iff.1 hz) hx, ← hct] at hx'
        exact hx' hζw)
  have hβs : ContDiff ℝ ∞ β := β.contMDiff.contDiff
  set q : ℍ[ℝ] → ℂ := fun y => Complex.equivRealProdCLM.symm (1 - ‖w y‖ ^ 2, h y)
  have hq : ContDiffOn ℝ ∞ q V := Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
    ((contDiffOn_const.sub (hw.norm_sq ℝ)).prodMk hh)
  set Ψ : ℍ[ℝ] → ℂ × ℂ := fun y =>
    (β y • q y - ((1 - β y : ℝ) : ℂ), β y • w y + (1 - β y) • ζ y) with hΨ
  have hΨX (z : ℂ) (hz : ‖z‖ ≤ 1) : Ψ =ᶠ[𝓝 (X z)] fun y => (q y, w y) := by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hβ1 _ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩]
      with y hy
    simp [hΨ, hy]
  have hΨS (x : ℍ[ℝ]) (hx : x ∈ S) : (fun y => (Ψ y).2) =ᶠ[𝓝 x] ζ := by
    by_cases hxU : x ∈ U
    · filter_upwards [hxU] with y hy
      simp only [hΨ, hy, ← add_smul, add_sub_cancel, one_smul]
    · filter_upwards [eventually_nhdsSet_iff_forall.1 hβ0 x (Or.inr ⟨hx, hxU⟩)] with y hy
      simp [hΨ, hy]
  have hqr (y : ℍ[ℝ]) : (q y).re = 1 - ‖w y‖ ^ 2 := rfl
  have hqi (y : ℍ[ℝ]) : (q y).im = h y := rfl
  have hΨ1 (x : ℍ[ℝ]) (hx : x ∈ S) (hx0 : x ≠ X 0) : -(Ψ x).1 ∈ Complex.slitPlane := by
    by_cases hβx : β x = 0
    · simp [hΨ, hβx]
    have hxVU : x ∈ V ∧ x ∈ U := by
      by_contra hcon
      refine hβx (hβ0.self_of_nhdsSet x ?_)
      by_cases hxV : x ∈ V
      · exact Or.inr ⟨hx, fun hxU => hcon ⟨hxV, hxU⟩⟩
      · exact Or.inl hxV
    obtain ⟨j, s, rfl⟩ := hSΓ hx
    have hw00 : w (toQuaternion (Γ.link j.castSucc s)) = 0 :=
      (Eventually.self_of_nhds hxVU.2).symm.trans (hζs _ _).1
    have hh00 : h (toQuaternion (Γ.link j.castSucc s)) ≠ 0 := fun e =>
      hx0 ((hh0 _ hxVU.1 (norm_link _ _) e).trans (by rw [hw00]))
    refine Or.inr ?_
    simp [hΨ, hqi, hβx, hh00]
  have hΨs : ContDiff ℝ ∞ Ψ := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ V
    · exact ((hβs.contDiffAt.smul (hq.contDiffAt (hV.mem_nhds hy))).sub
        (Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_const.sub hβs.contDiffAt))).prodMk
        ((hβs.contDiffAt.smul (hw.contDiffAt (hV.mem_nhds hy))).add
          ((contDiffAt_const.sub hβs.contDiffAt).smul hζ.contDiffAt))
    · refine (contDiffAt_const (c := (-1 : ℂ)).prodMk hζ.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hβ0 y (Or.inl hy)] with z hz
      simp [hΨ, hz]
  have hsing {x : ℍ[ℝ]} (hx : x ∈ Γ.singularSet) :
      (∃ z, ‖z‖ ≤ 1 ∧ x = X z) ∨ x ∈ S ∧ x ≠ X 0 := by
    rcases (mem_singularSet_arcLink D).1 hx with ⟨j, s, rfl⟩ | ⟨z, rfl, hz⟩
    · by_cases h0 : toQuaternion (K j s) = X 0
      · exact Or.inl ⟨0, by simp, h0⟩
      · exact Or.inr ⟨Set.mem_iUnion.2 ⟨j, s, rfl⟩, h0⟩
    · refine Or.inl ⟨z, hz.elim le_of_eq fun h => ?_, rfl⟩
      rw [show z = (z.re : ℂ) from Complex.ext rfl h.1, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg h.2.1]
      exact h.2.2
  have hΨd (z : ℂ) (hz : ‖z‖ ≤ 1) (v : ℍ[ℝ]) : fderiv ℝ Ψ (X z) v =
      (Complex.equivRealProdCLM.symm (-(2 * inner ℝ z (fderiv ℝ w (X z) v)), fderiv ℝ h (X z) v),
        fderiv ℝ w (X z) v) := by
    have h1 := ((hw.contDiffAt (hXn z hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hh.contDiffAt (hXn z hz)).differentiableAt (by simp)).hasFDerivAt
    have h3 := (Complex.equivRealProdCLM.symm.hasFDerivAt.comp (X z)
      ((h1.norm_sq.const_sub 1).prodMk h2)).prodMk h1
    refine (DFunLike.congr_fun ((hΨX z hz).fderiv_eq.trans h3.fderiv) v).trans ?_
    simp [(hXV z hz).2.1]
    ring
  refine ⟨Ψ, ⟨hΨs, fun x hx => ?_, fun x hx => ?_, fun j s => ?_, fun s hs => ?_⟩, fun z hz =>
    (hΨX z hz).self_of_nhds.trans (Prod.ext (Complex.ext
      (by simp [hqr, (hXV z hz).2.1, ← Complex.ofReal_pow])
        (by simp [hqi, (hXV z hz).2.2, ← Complex.ofReal_pow])) (hXV z hz).2.1),
          fun j s hs => ?_, fun h1 => ?_⟩
  · rcases hsing hx with ⟨z, hz, rfl⟩ | ⟨hxS, hx0⟩
    · rw [(hΨX z hz).self_of_nhds]
      intro e
      have h1 : z = 0 := (hXV z hz).2.1.symm.trans (congrArg Prod.snd e)
      have h2 : 1 - ‖w (X z)‖ ^ 2 = 0 := congrArg (fun p : ℂ × ℂ => p.1.re) e
      rw [(hXV z hz).2.1, h1] at h2
      simp at h2
    · exact fun e => Complex.slitPlane_ne_zero (hΨ1 x hxS hx0) (by simp [e])
  · rcases hsing hx with ⟨z, hz, rfl⟩ | ⟨hxS, hx0⟩
    · filter_upwards [hΨX z hz, hXn z hz] with y hy hyV hyc
      rw [hy]
      have hw1 : w y ≠ 0 := fun e => by
        obtain ⟨s, rfl⟩ := hw0 y hyV hyc.1 e
        exact hyc.2 (Or.inl ⟨_, s, rfl⟩)
      have hh1 (e : h y = 0) (e' : ‖w y‖ = 1 ∨ (w y).im = 0 ∧ 0 ≤ (w y).re ∧ (w y).re ≤ 1) :
          False := hyc.2 ((mem_singularSet_arcLink D).2 (Or.inr ⟨w y, hh0 y hyV hyc.1 e, e'⟩))
      refine ⟨fun e => hh1 (congrArg Complex.im e) (Or.inl ?_), hw1, ?_⟩
      · have h1 : 1 - ‖w y‖ ^ 2 = 0 := congrArg Complex.re e
        nlinarith [norm_nonneg (w y)]
      · by_contra hcon
        push Not at hcon
        obtain ⟨h1, h2, h3, h4⟩ := hcon
        refine hh1 h1 (Or.inr ⟨h3, h4, ?_⟩)
        have h5 : 0 ≤ 1 - ‖w y‖ ^ 2 := h2
        nlinarith [Complex.re_le_norm (w y), norm_nonneg (w y)]
    · obtain ⟨j, s, rfl⟩ := hSΓ hxS
      have h1 : ∀ᶠ y in 𝓝 (toQuaternion (Γ.link j.castSucc s)), -(Ψ y).1 ∈ Complex.slitPlane :=
        (hΨs.continuous.fst.neg.continuousAt).preimage_mem_nhds
          (Complex.isOpen_slitPlane.mem_nhds (hΨ1 _ hxS hx0))
      filter_upwards [h1, hΨS _ hxS, (hζs j.castSucc s).2.eventually_exists_eq
        (c := fun s => toQuaternion (Γ.link j.castSucc s)) hζ.contDiffAt
        (contDiff_link j.castSucc) (norm_link j.castSucc)
        (Eventually.of_forall fun r => (hζs _ r).1) (deriv_link_ne_zero _ _) univ_mem]
        with y hy hyS hyζ hyc
      refine ⟨fun e => Complex.slitPlane_ne_zero hy (by simp [e]), fun e => ?_, ?_⟩
      · obtain ⟨r, -, hr⟩ := hyζ hyc.1 (hyS.symm.trans e)
        exact hyc.2 (Or.inl ⟨_, r, hr⟩)
      · rcases hy with hy | hy
        · exact Or.inr (Or.inl (by simpa using hy))
        · exact Or.inl (by simpa using hy)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · set z := Complex.exp (s * Complex.I)
      have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I s
      have hx (r : ℝ) : toQuaternion (Γ.link (Fin.last n) r) = X (Complex.exp (r * Complex.I)) := by
        rw [hΓ, D.arcLink_link_last]
        rfl
      have hd : toQuaternion (deriv (fun u => (Γ.link (Fin.last n) u : EuclideanSpace ℝ (Fin 4))) s)
          = fderiv ℝ X z (z * Complex.I) := by
        refine (hasDerivAt_link (Fin.last n) s).unique ?_
        simp only [hx]
        exact (hX.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt s
          (Knot.Tube.hasDerivAt_cexp_mul_I s)
      refine ⟨_, Or.inr rfl, ?_, fun v hv hv' => ?_⟩
      · rw [hx, (hΨX z hz.le).self_of_nhds]
        exact Complex.ext (by simp [hqr, (hXV z hz.le).2.1, hz]) (by simp [hqi, (hXV z hz.le).2.2])
      · rw [hx] at hv hv'
        rw [hΨd z hz.le] at hv'
        set δ := fderiv ℝ w (X z) v
        have h1 : -(2 * inner ℝ z δ) = (0 : ℝ) := congrArg Complex.re hv'
        have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
          rw [← one_pow (M := ℝ) 2, ← hz, Complex.sq_norm, Complex.normSq_apply]
          ring
        refine ⟨z.re * δ.im - z.im * δ.re, (hker z hz.le v hv (congrArg Complex.im hv')).trans ?_⟩
        rw [hd, ← map_smul]
        congr 1
        rw [Complex.inner] at h1
        simp at h1
        apply Complex.ext
        · simp
          linear_combination -δ.re * h2 + z.re * h1
        · simp
          linear_combination -δ.im * h2 + z.im * h1
    · refine ⟨_, Or.inl rfl, (hΨS _ ?_).self_of_nhds.trans (hζs _ s).1, fun v hv hv' => ?_⟩
      · rw [hcK]
        exact Set.mem_iUnion.2 ⟨j, s, rfl⟩
      · rw [← (hasDerivAt_link j.castSucc s).deriv]
        have h1 : DifferentiableAt ℝ (fun s => toQuaternion (Γ.link j.castSucc s)) s :=
          (contDiff_link _).differentiable (by simp) s
        refine (hζs j.castSucc s).2.exists_eq_smul (norm_link _ s) (deriv_link_ne_zero _ s)
          (inner_deriv_eq_zero_of_norm_eq_one (norm_link _) h1.hasDerivAt) (fderiv_deriv_eq_zero
            (hζ.differentiable (by simp) _) h1 (Eventually.of_forall fun r => (hζs _ r).1)) hv ?_
        rw [← (hΨS _ (by rw [hcK]; exact Set.mem_iUnion.2 ⟨j, s, rfl⟩)).fderiv_eq]
        exact (DFunLike.congr_fun
          (hΨs.differentiable (by simp) _).hasFDerivAt.snd.fderiv v).trans hv'
  · have hs1 : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
      exact hs.2.le
    have hx (r : ℝ) : toQuaternion (Γ.arcCoe r) = X r := rfl
    have hd : toQuaternion (deriv Γ.arcCoe s) = fderiv ℝ X s 1 := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := by
        simpa using (hasDerivAt_id s).ofReal_comp
      exact (hasDerivAt_toQuaternion
        (Γ.contDiff_arcCoe.differentiable (by simp) s).hasDerivAt).unique
          ((hX.differentiable (by simp) s).hasFDerivAt.comp_hasDerivAt s h1)
    have h1 : Ψ (X s) = (q (X s), w (X s)) := (hΨX s hs1).self_of_nhds
    refine ⟨?_, ?_, fun v hv hv' => ?_⟩
    · rw [hx, h1, hqr, (hXV s hs1).2.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact ⟨by nlinarith [hs.1, hs.2], hs.1⟩
    · rw [hx, h1, imPair_apply, hqi, (hXV s hs1).2.1, (hXV s hs1).2.2]
      rfl
    · rw [hx] at hv hv'
      rw [hΨd s hs1] at hv'
      refine ⟨(fderiv ℝ w (X s) v).re, (hker s hs1 v hv (congrArg Prod.fst hv')).trans ?_⟩
      have h2 : (fderiv ℝ w (X s) v).im = 0 := congrArg Prod.snd hv'
      rw [hd, ← map_smul]
      congr 1
      exact Complex.ext (by simp) (by simpa using h2)
  · exact hΨ1 _ (Set.mem_iUnion.2 ⟨j, s, rfl⟩) fun h1 =>
      hs (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h1))
  · rw [hΨd 0 (by simp)] at h1
    have h2 := hasDerivAt_link i.castSucc t (Γ := Γ)
    have h3 := inner_deriv_eq_zero_of_norm_eq_one (norm_link i.castSucc) h2
    rw [show toQuaternion (Γ.link i.castSucc t) = X 0 from hct, hΓ, D.arcLink_link_castSucc] at h3
    exact fderiv_diskMap_ne D _ (hker 0 (by simp) _ h3 h1).symm

/-- **Model singular connections exist** for the link with an arc of every meridian disk. -/
theorem exists_isSingularModel (D : MeridianDisk K i t v) : ∃ A, IsSingularModel D.arcLink A :=
  (exists_isModelMap D).elim fun _ h => h.1.exists_isSingularModel

end FurtherProofs.SingularModel

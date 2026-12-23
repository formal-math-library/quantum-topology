/-
Regions of the complement of the tori in a neck on which the characters are trivial.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckConnected
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Character
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusColumns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StartInsertions

/-!
# Regions off the wall

A neck around a surface of genus `k + 1` in a connected twisted space contains `k` tori.  They lie
in a wall, the slice at the time zero.  The characters of the complement of the tori are trivial off
the wall.  Every component of the space off the wall comes near to all the tori, so that it contains
strips of tori on their necks.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.forall_mem`: parts of the neck are connected.
* `FurtherProofs.PropertyP.BandedSurface.exists_regions`: the regions and the characters.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {k : ℕ} [NeZero k]

namespace BandedSurface

variable (B : BandedSurface)

/-- The part of the piece over an interval of times lies in one of two disjoint open sets which
cover it. -/
theorem forall_mem {S : Set ℝ} (hS : S.OrdConnected) (hSo : IsOpen S)
    {P : Piece (Fin 2 → ℤˣ) pairTwist} {κ : B.piece isPlaneFun_one k → P} (hκ : Piece.IsPart κ)
    {D D' : Set P} (hD : IsOpen D) (hD' : IsOpen D') (hDD' : Disjoint D D')
    (hDG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ D, g • x ∈ D)
    (h : ∀ y, B.time isPlaneFun_one k y ∈ S → κ y ∈ D ∨ κ y ∈ D')
    (hne : ∃ y, B.time isPlaneFun_one k y ∈ S ∧ κ y ∈ D) {y : B.piece isPlaneFun_one k}
    (hy : B.time isPlaneFun_one k y ∈ S) : κ y ∈ D := by
  have := connectedSpace_rootSpace B.isAnnularBand B.isConnected (k := k)
  let O : Set ℂ := {w | w.re ∈ Ioo (-1 : ℝ) 1 ∩ (fun r => 8 * (Real.exp r ^ 2 - 1)) ⁻¹' S}
  have hO : IsPreconnected O := ((ordConnected_Ioo.inter (hS.preimage_mono fun r s hrs => by
    have := Real.exp_le_exp.2 hrs
    show 8 * (Real.exp r ^ 2 - 1) ≤ 8 * (Real.exp s ^ 2 - 1)
    gcongr)).convex.is_linear_preimage Complex.reLm.isLinear).isPreconnected
  let F : ℂ × RootSpace k (bandFun B.isAnnularBand) → RootSpace k (B.hole isPlaneFun_one) :=
    fun p => .mk (Complex.exp p.1, p.2.proj) p.2.root p.2.root_ne_zero
      ((B.hole_one_apply _).trans p.2.root_pow.symm)
  have hF : Continuous F := by
    have h1 : Continuous fun p : ℂ × RootSpace k (bandFun B.isAnnularBand) => p.2.root :=
      RootSpace.continuous_root.comp continuous_snd
    exact RootSpace.continuous_iff.2 ⟨(Complex.continuous_exp.comp continuous_fst).prodMk
      (RootSpace.continuous_proj.comp continuous_snd), h1⟩
  let C : Opens (B.piece isPlaneFun_one k) :=
    ⟨{y | B.time isPlaneFun_one k y ∈ S}, hSo.preimage (B.contMDiff_time _).continuous⟩
  have hC : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ C, g • y ∈ C := fun g y hy => by
    show B.time isPlaneFun_one k (g • y) ∈ S
    rwa [B.time_smul]
  have hCc : ((B.piece isPlaneFun_one k).restrict C hC).IsConnected := by
    refine IsLabelling.isConnected_restrict (hE := SurfaceNeck.finrank_neck)
      (he := B.isLocalFrameOn isPlaneFun_one k)
      ((hO.prod isPreconnected_univ).image F hF.continuousOn) C hC ?_ fun y => ⟨fun hy => ?_, ?_⟩
    · rintro _ ⟨p, ⟨⟨hp, -⟩, -⟩, rfl⟩
      show Real.exp (-1) < ‖Complex.exp p.1‖ ∧ ‖Complex.exp p.1‖ < Real.exp 1
      rw [Complex.norm_exp]
      exact ⟨Real.exp_lt_exp.2 hp.1, Real.exp_lt_exp.2 hp.2⟩
    · let q := B.base isPlaneFun_one k y
      have h1 : Real.exp (-1) < ‖q.proj.1‖ ∧ ‖q.proj.1‖ < Real.exp 1 := IsLabelling.base_mem y
      have h2 : 0 < ‖q.proj.1‖ := (Real.exp_pos _).trans h1.1
      refine ⟨(Complex.log q.proj.1, .mk q.proj.2 q.root q.root_ne_zero
        ((B.hole_one_apply _).symm.trans q.root_pow.symm)), ⟨⟨?_, ?_⟩, trivial⟩,
          RootSpace.ext (Prod.ext (Complex.exp_log (norm_pos_iff.1 h2)) rfl) rfl⟩
      · rw [Complex.log_re]
        exact ⟨(Real.lt_log_iff_exp_lt h2).2 h1.1, (Real.log_lt_iff_lt_exp h2).2 h1.2⟩
      · rw [Complex.log_re, mem_preimage, Real.exp_log h2]
        exact hy
    · rintro ⟨p, ⟨⟨-, hp⟩, -⟩, hpy⟩
      rw [mem_preimage, ← Complex.norm_exp] at hp
      exact (congrArg (fun q : RootSpace k (B.hole isPlaneFun_one) => planeTime q.proj.1 ∈ S)
        hpy).mp hp
  obtain ⟨z, hz, hzD⟩ := hne
  exact hCc.forall_mem (hκ.comp (Piece.isEmbedding_val C hC).isPart) hD hD' hDD' hDG
    (fun y => h _ y.2) ⟨⟨z, hz⟩, hzD⟩ ⟨y, hy⟩

/-! ### Strips around the tori -/

variable {B}
variable {n : Fin 2 → ℤ} {X : TwistedSpace}
  {κ : B.piece isPlaneFun_one k → X.toPiece} {φ : (torusHalf (.whole k) n).toPiece → X.toPiece}
  {Ψ : rootsOfUnity k ℂ → (Fin 2 → ℝ) × ℂ → B.piece isPlaneFun_one k} {l : ℤˣ} {a : ℤ}
  {L : TwistedHalf (slicesFrame k) (slicesTurn n) fun _ => unitI} {j ρ : L.toPiece → X.toPiece}

/-- The points on the neck, in the coordinates around the tori. -/
private theorem exists_apply_neck_eq (hφΨ : ∀ ξ p, φ (sheetCoordinates n ξ p) = κ (Ψ ξ p))
    (hΨ : ∀ ξ p, (B.base isPlaneFun_one k (Ψ ξ p)).proj = tubePoint B.band l a p)
    (hρ : L.IsHalfMap j φ ρ) (ζ : rootsOfUnity k ℂ) {t : ℝ} (ht : 3 / 2 < t) (x : Fin 3 → ℝ) :
    ∃ s : ℝ, 0 < s ∧ (t < 13 / 8 → 3 / 8 < s) ∧ ∃ y, ρ (L.neck (t, slicePoint ζ x)) = κ y ∧
      B.time isPlaneFun_one k y =
        tubeTime (‖PuncturedPlane.outerPoint s‖ * Real.sin (2 * Real.pi * x 2)) := by
  obtain ⟨s, hs, -, h1⟩ := hρ.exists_apply_neck t (slicePoint ζ x) ht
  have hs0 : 0 < s := by linarith [hs.1]
  refine ⟨s, hs0, fun ht' => ?_, _,
    h1.trans ((congrArg φ (neck_torusHalf_whole n ζ hs0 x)).trans (hφΨ _ _)), ?_⟩
  · by_contra! h2
    exact hρ.image_eq.subset ⟨L.neck (t, slicePoint ζ x), (L.isProductEnd.height (t, _)
      (show 0 < t by linarith)).trans_lt ht', rfl⟩ ⟨_, ((torusHalf (.whole k) n).isProductEnd.height
        (s, slicePoint ζ x) hs0).trans_le h2, h1.symm⟩
  · rw [time, hΨ, planeTime_tubePoint]
    refine congrArg tubeTime
      ((congrArg Complex.im (PuncturedPlane.outerPoint_eq ⟨s, x 2⟩)).trans ?_)
    rw [PuncturedPlane.norm_outerPoint, PuncturedPlane.norm_outerPoint, Complex.im_ofReal_mul,
      Complex.ofReal_re]
    congr 1
    rw [Complex.exp_im]
    simp

/-- Bounded times are large at large numbers. -/
private theorem lt_abs_tubeTime {t : ℝ} (ht : 1 / 2 < |t|) : 1 / 2 < |tubeTime t| := by
  have h1 {s : ℝ} (hs : |s| ≤ 3) : tubeTime s = s := tubeTime_eq_self hs
  rcases lt_abs.1 ht with h | h
  · refine lt_abs.2 (.inl ?_)
    have h2 := strictMono_tubeTime h
    rwa [h1 (by norm_num [abs_le])] at h2
  · refine lt_abs.2 (.inr ?_)
    have h2 := strictMono_tubeTime (lt_neg.1 h)
    rw [h1 (s := -(1 / 2)) (by norm_num [abs_le])] at h2
    linarith

/-- Over an interval on which the sine is large there are strips off the wall. -/
private theorem exists_strips (hφΨ : ∀ ξ p, φ (sheetCoordinates n ξ p) = κ (Ψ ξ p))
    (hΨ : ∀ ξ p, (B.base isPlaneFun_one k (Ψ ξ p)).proj = tubePoint B.band l a p)
    (hκ : Function.Injective κ) (hρ : L.IsHalfMap j φ ρ) {α β : ℝ} (hαβ : α < β) (hβ : β ≤ α + 1)
    (hs : ∀ s ∈ Ioo α β, 1 / 2 ≤ |Real.sin (2 * Real.pi * s)|) :
    ∃ C : rootsOfUnity k ℂ → TorusColumn (𝓡 3) (HalfTori k) (Fin 2 → ℤˣ), IsColumnSystem univ C ∧
      ∀ ζ t x, 3 / 2 < t → x 2 ∈ Ioo α β → ∀ s y, 0 < s → (L.later 0).neck (s, (C ζ).coord y) ∈
        connectedComponentIn {x | ρ x ∉ κ '' {y | |B.time isPlaneFun_one k y| ≤ 1 / 2}}
          (L.neck (t, slicePoint ζ x)) := by
  obtain ⟨C, hC, hC'⟩ := isTorusUnion_slicePoint.exists_isColumnSystem
    (fun g ζ x => smul_slicePoint (k := k) g ζ x) hαβ hβ
  refine ⟨C, hC, fun ζ t x ht hx s y hs' => ?_⟩
  let O : Set (ℝ × (Fin 3 → ℝ)) := Ioi (3 / 2) ×ˢ {x | x 2 ∈ Ioo α β}
  have hO : IsPreconnected ((fun p => L.neck (p.1, slicePoint ζ p.2)) '' O) := by
    refine (isPreconnected_Ioi.prod ((convex_Ioo α β).is_linear_preimage
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).isLinear).isPreconnected).image _
        (L.isProductEnd.contMDiffOn.continuousOn.comp ?_ fun p hp => ?_)
    · exact (continuous_fst.prodMk ((isTorusUnion_slicePoint.isLocalDiffeomorph
        ζ).contMDiff.continuous.comp continuous_snd)).continuousOn
    · exact L.isProductEnd.isProductPart.mem_source (p := (p.1, slicePoint ζ p.2))
        (show 0 < p.1 by linarith [show 3 / 2 < p.1 from hp.1])
  obtain ⟨z, hz, hz'⟩ := hC' ζ y
  refine hO.subset_connectedComponentIn (mem_image_of_mem _ (show (t, x) ∈ O from ⟨ht, hx⟩)) ?_
    ⟨(s + 2, z), ⟨show 3 / 2 < s + 2 by linarith, hz'⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ ⟨y, hy, hyp⟩
    obtain ⟨r, hr, -, y', hy', hr'⟩ := exists_apply_neck_eq hφΨ hΨ hρ ζ hp.1 p.2
    rw [← hκ (hyp.trans hy')] at hr'
    have h1 := PuncturedPlane.norm_outerPoint_ge (s := r) (by simpa using hr.le)
    have h2 := lt_abs_tubeTime (t := ‖PuncturedPlane.outerPoint r‖ *
      Real.sin (2 * Real.pi * p.2 2)) (by
        rw [abs_mul, abs_norm]
        nlinarith [hs _ hp.2])
    rw [← hr'] at h2
    exact h2.not_ge hy
  · rw [TwistedHalf.later_neck, hz]
    simp

/-- Far from the time zero the piece does not meet the tori. -/
private theorem notMem_image (hφΨ : ∀ ξ p, φ (sheetCoordinates n ξ p) = κ (Ψ ξ p))
    (hΨ : ∀ ξ p, (B.base isPlaneFun_one k (Ψ ξ p)).proj = tubePoint B.band l a p)
    (hκ : Function.Injective κ) {y : B.piece isPlaneFun_one k}
    (hy : tubeTime ‖PuncturedPlane.outerPoint (3 / 8 : ℝ)‖ < B.time isPlaneFun_one k y ∨
      B.time isPlaneFun_one k y < tubeTime (-‖PuncturedPlane.outerPoint (3 / 8 : ℝ)‖)) :
    κ y ∉ φ '' {y | (torusHalf (.whole k) n).neckTime y ≤ 3 / 8} := by
  rintro ⟨z, hz, hzy⟩
  obtain ⟨ξ, p, rfl⟩ := (isTorusAtlas_sheetCoordinates n).exists_eq z
  rw [hφΨ] at hzy
  rw [← hκ hzy, time, hΨ, planeTime_tubePoint, strictMono_tubeTime.lt_iff_lt,
    strictMono_tubeTime.lt_iff_lt] at hy
  have h1 : ‖PuncturedPlane.outerPoint (3 / 8 : ℝ)‖ < ‖p.2‖ := by
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm p.2)
    exact lt_abs.2 (hy.imp_right lt_neg.1)
  obtain ⟨s, hs⟩ := PuncturedPlane.exists_outerPoint_eq
    (norm_pos_iff.1 ((norm_nonneg _).trans_lt h1))
  have h2 : (torusHalf (.whole k) n).neckTime (sheetCoordinates n ξ p) ≤ 3 / 8 := hz
  rw [neckTime_sheetCoordinates, ← hs, PuncturedPlane.outerTime_outerPoint] at h2
  rw [← hs, PuncturedPlane.norm_outerPoint, PuncturedPlane.norm_outerPoint, Complex.ofReal_re] at h1
  have h3 : 3 / 8 < s.re := by
    by_contra! h3
    refine h1.not_ge ?_
    gcongr
  rw [lateTime_of_ge (by linarith)] at h2
  linarith

/-- The sine is large near a quarter of its period. -/
private theorem half_le_abs_sin {s : ℝ} (h : 3 / 16 < |s|) (h' : |s| < 5 / 16) :
    1 / 2 ≤ |Real.sin (2 * Real.pi * s)| := by
  have h1 : |Real.sin (2 * Real.pi * s)| = |Real.cos (2 * Real.pi * |s| - Real.pi / 2)| := by
    rw [Real.cos_sub_pi_div_two]
    rcases abs_choice s with h2 | h2 <;> rw [h2]
    rw [mul_neg, Real.sin_neg, abs_neg]
  have h2 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * |s| - Real.pi / 2)
  have h3 := Real.pi_pos
  have h4 := Real.pi_lt_four
  rw [h1]
  refine le_trans ?_ (h2.trans (le_abs_self _))
  have h5 : |2 * Real.pi * |s| - Real.pi / 2| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  nlinarith [sq_abs (2 * Real.pi * |s| - Real.pi / 2), abs_nonneg (2 * Real.pi * |s| - Real.pi / 2)]

/-- The components of the complement of the wall which do not lie near the wall contain strips. -/
private theorem hasStrip_of_notMem (hX : X.IsConnected) (hκ : Piece.IsPart κ)
    (hφΨ : ∀ ξ p, φ (sheetCoordinates n ξ p) = κ (Ψ ξ p))
    (hΨ : ∀ ξ p, (B.base isPlaneFun_one k (Ψ ξ p)).proj = tubePoint B.band l a p)
    (hL : L.IsComplement j φ) (hρ : L.IsHalfMap j φ ρ) {W : Set L.toPiece}
    (hW : W = {x | ρ x ∉ κ '' {y | |B.time isPlaneFun_one k y| ≤ 1 / 2}}) (hWo : IsOpen W)
    (hWg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) {x : L.toPiece}
    (hx : j x ∉ κ '' {y | |B.time isPlaneFun_one k y| ≤ 4}) :
    (L.later 0).HasStrip (connectedComponentIn W x) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) L.toPiece
  let Z : Set L.toPiece := {x | L.neckTime x < 13 / 8}
  let D (q : Set L.toPiece → Prop) : Set L.toPiece := {x | x ∈ W ∧ q (connectedComponentIn W x)}
  have hD (q) : IsOpen (D q) := isOpen_iff_mem_nhds.2 fun x hx =>
    mem_of_superset (hWo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.1))
      fun y hy => ⟨connectedComponentIn_subset _ _ hy, connectedComponentIn_eq hy ▸ hx.2⟩
  let p : Set L.toPiece → Prop := (L.later 0).HasStrip
  have hp (g : Fin 2 → ℤˣ) (x) (hx : x ∈ D p) : g • x ∈ D p := by
    have h1 := hx.2.smul_mem hWg g (mem_connectedComponentIn hx.1)
    exact ⟨hWg g x hx.1, connectedComponentIn_eq h1 ▸ hx.2⟩
  have hp' (g : Fin 2 → ℤˣ) (x) (hx : x ∈ D fun U => ¬p U) : g • x ∈ D fun U => ¬p U :=
    ⟨hWg g x hx.1, fun h => hx.2 (by
      have h1 := hp g⁻¹ _ ⟨hWg g x hx.1, h⟩
      rw [inv_smul_smul] at h1
      exact h1.2)⟩
  have hZ {V : Set L.toPiece} (hV : IsOpen V) (hVg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V) :
      IsOpen (ρ '' (Z ∩ V)) := (hρ.isPartOn.mono (hρ.isPartOn.isOpen.inter hV)
    (fun g x hx => ⟨hρ.isPartOn.smul_mem g hx.1, hVg g x hx.2⟩) inter_subset_left).isOpen_image
  have hd : Disjoint (ρ '' (Z ∩ D p)) (ρ '' (Z ∩ D fun U => ¬p U)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain rfl := hρ.isPartOn.injOn hy.1 hx.1 hyx
    exact hy.2.2 hx.2.2
  have hg (g : Fin 2 → ℤˣ) (x) (hx : x ∈ ρ '' (Z ∩ D p)) : g • x ∈ ρ '' (Z ∩ D p) := by
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨g • x, ⟨hρ.isPartOn.smul_mem g hx.1, hp g x hx.2⟩, hρ.map_smul g x⟩
  have hor {z} (hz : z ∉ φ '' {y | (torusHalf (.whole k) n).neckTime y ≤ 3 / 8})
      (hz' : z ∉ κ '' {y | |B.time isPlaneFun_one k y| ≤ 1 / 2}) :
      z ∈ ρ '' (Z ∩ D p) ∨ z ∈ ρ '' (Z ∩ D fun U => ¬p U) := by
    obtain ⟨x, hx, rfl⟩ := hρ.image_eq.superset hz
    have h1 : x ∈ W := hW ▸ hz'
    exact (em (p (connectedComponentIn W x))).imp (fun h => ⟨x, ⟨hx, h1, h⟩, rfl⟩)
      fun h => ⟨x, ⟨hx, h1, h⟩, rfl⟩
  have h0 : 3 ≤ ‖PuncturedPlane.outerPoint (3 / 8 : ℝ)‖ :=
    PuncturedPlane.norm_outerPoint_ge (by norm_num)
  have h1 := strictMono_tubeTime.monotone h0
  have h2 := strictMono_tubeTime.monotone (neg_le_neg h0)
  rw [tubeTime_eq_self (t := 3) (by norm_num)] at h1
  rw [tubeTime_eq_self (t := -3) (by norm_num)] at h2
  -- each side of the wall
  have key {S : Set ℝ} (hS : S.OrdConnected) (hSo : IsOpen S)
      (hS1 : ∀ t ∈ S, tubeTime ‖PuncturedPlane.outerPoint (3 / 8 : ℝ)‖ < t ∨
        t < tubeTime (-‖PuncturedPlane.outerPoint (3 / 8 : ℝ)‖)) {α β m : ℝ} (hm : m ∈ Ioo α β)
      (hβ : β ≤ α + 1) (hs : ∀ s ∈ Ioo α β, 1 / 2 ≤ |Real.sin (2 * Real.pi * s)|)
      (hmS : ∀ r, ‖PuncturedPlane.outerPoint (3 / 8 : ℝ)‖ < r →
        tubeTime (r * Real.sin (2 * Real.pi * m)) ∈ S) {y} (hy : B.time isPlaneFun_one k y ∈ S) :
      κ y ∈ ρ '' (Z ∩ D p) := by
    refine B.forall_mem hS hSo hκ (hZ (hD p) hp) (hZ (hD fun U => ¬p U) hp') hd hg (fun y hy => ?_)
      ?_ hy
    · refine hor (notMem_image hφΨ hΨ hκ.injective (hS1 _ hy)) ?_
      rintro ⟨z, hz, hzy⟩
      obtain ⟨h3, h4⟩ := abs_le.1 (show |B.time isPlaneFun_one k z| ≤ 1 / 2 from hz)
      rw [hκ.injective hzy] at h3 h4
      rcases hS1 _ hy with h5 | h5 <;> linarith
    · obtain ⟨C, -, hC⟩ := exists_strips hφΨ hΨ hκ.injective hρ (hm.1.trans hm.2) hβ hs
      rw [← hW] at hC
      have h3 := hC 1 (25 / 16) ![0, 0, m] (by norm_num) hm
      obtain ⟨s, -, hs', y, hy, hys⟩ := exists_apply_neck_eq hφΨ hΨ hρ 1
        (show (3 / 2 : ℝ) < 25 / 16 by norm_num) ![0, 0, m]
      refine ⟨y, ?_, L.neck (25 / 16, slicePoint 1 ![0, 0, m]), ⟨?_, ?_, C 1, h3⟩, hy⟩
      · rw [hys]
        refine hmS _ ?_
        rw [PuncturedPlane.norm_outerPoint, PuncturedPlane.norm_outerPoint, Complex.ofReal_re,
          Complex.ofReal_re]
        have := hs' (by norm_num)
        gcongr
      · exact (L.isProductEnd.height (25 / 16, _) (show (0 : ℝ) < 25 / 16 by norm_num)).trans_lt
          (by norm_num)
      · exact connectedComponentIn_nonempty_iff.1 ⟨_, h3 1 0 one_pos⟩
  have h3 {y} (hy : |B.time isPlaneFun_one k y| = 4) : κ y ∈ ρ '' (Z ∩ D p) := by
    rcases eq_or_eq_neg_of_abs_eq hy with hy | hy
    · refine key (S := Ioi (tubeTime ‖PuncturedPlane.outerPoint (3 / 8 : ℝ)‖)) (α := 3 / 16)
        (β := 5 / 16) (m := 1 / 4) ordConnected_Ioi isOpen_Ioi (fun t => .inl)
        ⟨by norm_num, by norm_num⟩ (by norm_num) (fun s hs => ?_) (fun r hr => ?_) ?_
      · have h3 : |s| = s := abs_of_pos (by linarith [hs.1])
        exact half_le_abs_sin (hs.1.trans_eq h3.symm) (h3.trans_lt hs.2)
      · rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
        exact strictMono_tubeTime hr
      · exact ((abs_lt.1 (abs_tubeTime_lt _)).2).trans_eq hy.symm
    · refine key (S := Iio (tubeTime (-‖PuncturedPlane.outerPoint (3 / 8 : ℝ)‖))) (α := -(5 / 16))
        (β := -(3 / 16)) (m := -(1 / 4)) ordConnected_Iio isOpen_Iio (fun t => .inr)
        ⟨by norm_num, by norm_num⟩ (by norm_num) (fun s hs => ?_) (fun r hr => ?_) ?_
      · have h3 : |s| = -s := abs_of_neg (by linarith [hs.2])
        exact half_le_abs_sin (by linarith [hs.2]) (by linarith [hs.1])
      · rw [show 2 * Real.pi * -(1 / 4) = -(Real.pi / 2) by ring, Real.sin_neg,
          Real.sin_pi_div_two, mul_neg_one]
        exact strictMono_tubeTime (neg_lt_neg hr)
      · exact hy.trans_lt (abs_lt.1 (abs_tubeTime_lt _)).1
  have h4 : range φ ⊆ κ '' {y | |B.time isPlaneFun_one k y| < 4} := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨ξ, p, rfl⟩ := (isTorusAtlas_sheetCoordinates n).exists_eq y
    refine ⟨Ψ ξ p, ?_, (hφΨ ξ p).symm⟩
    rw [mem_ofPred, time, hΨ, planeTime_tubePoint]
    exact abs_tubeTime_lt _
  have h5 : κ '' {y | |B.time isPlaneFun_one k y| < 4} ⊆
      κ '' {y | |B.time isPlaneFun_one k y| ≤ 4} :=
    image_mono fun y (hy : |B.time isPlaneFun_one k y| < 4) => hy.le
  have ht : Continuous fun y => |B.time isPlaneFun_one k y| := (B.contMDiff_time _).continuous.abs
  have hκ4 : IsClosed (κ '' {y | |B.time isPlaneFun_one k y| ≤ 4}) :=
    ((isCompact_abs_time_le le_rfl).image hκ.contMDiff.continuous).isClosed
  have h6 := Piece.IsConnected.forall_mem (Q := X.toPiece) (P := X.toPiece) hX.2 Piece.IsPart.id
    (D := ρ '' (Z ∩ D p) ∪ κ '' {y | |B.time isPlaneFun_one k y| < 4})
    (D' := (ρ '' (Z ∩ D fun U => ¬p U)) \ κ '' {y | |B.time isPlaneFun_one k y| ≤ 4})
    ((hZ (hD p) hp).union (hκ.isOpenEmbedding.isOpenMap _ (isOpen_lt ht continuous_const)))
    ((hZ (hD fun U => ¬p U) hp').sdiff hκ4) ?_ ?_ ?_ ?_ (j x)
  · obtain ⟨x', hx', hxx⟩ | h6 := h6
    · have h7 : j x ∉ range φ := fun h => hx (h5 (h4 h))
      obtain rfl := hρ.isPartOn.injOn hx'.1 (show x ∈ Z from (hL.neckTime_eq x h7).trans_lt
        (by norm_num)) (hxx.trans (hρ.apply_eq x h7).symm)
      exact hx'.2.2
    · exact absurd (h5 h6) hx
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain hz | hz := hz
    · exact disjoint_left.1 hd hz hz'.1
    · exact hz'.2 (h5 hz)
  · rintro g z (hz | ⟨y, hy, rfl⟩)
    · exact .inl (hg g z hz)
    · refine .inr ⟨g • y, ?_, hκ.map_smul g y⟩
      rwa [mem_ofPred, B.time_smul]
  · intro z
    by_cases hz : z ∈ κ '' {y | |B.time isPlaneFun_one k y| ≤ 4}
    · obtain ⟨y, hy, rfl⟩ := hz
      rcases lt_or_eq_of_le (show |B.time isPlaneFun_one k y| ≤ 4 from hy) with h6 | h6
      · exact .inl (.inr ⟨y, h6, rfl⟩)
      · exact .inl (.inl (h3 h6))
    · refine (hor (fun h => hz ?_) fun h => hz ?_).imp .inl fun h => ⟨h, hz⟩
      · exact h5 (h4 (image_subset_range _ _ h))
      · exact image_mono (fun y (hy : |B.time isPlaneFun_one k y| ≤ 1 / 2) =>
          hy.trans (by norm_num)) h
  · obtain ⟨y, hy, hy'⟩ := h4 ⟨sheetCoordinates n 1 0, rfl⟩
    exact ⟨κ y, .inr ⟨y, hy, rfl⟩⟩

variable (B)

/-- **Regions and characters.**  The maps `Ψ ξ` are coordinates around the tori in a neck of a
connected space, and `L` is the complement of the tori.  The set `W` is the part off the wall at the
time zero.  Its components reach the necks of the tori, and all characters are trivial on it. -/
theorem exists_regions (hX : X.IsConnected) (hκ : Piece.IsPart κ) (hφ : Piece.IsPart φ)
    (hφΨ : ∀ ξ p, φ (sheetCoordinates n ξ p) = κ (Ψ ξ p))
    (hΨ : ∀ ξ p, (B.base isPlaneFun_one k (Ψ ξ p)).proj = tubePoint B.band l a p ∧
      (B.base isPlaneFun_one k (Ψ ξ p)).root =
        (ξ : ℂˣ) * Complex.exp (2 * Real.pi * Canon.Band.step p.2.re / k * Complex.I))
    (hL : L.IsComplement j φ) :
    ∃ (W : Set L.toPiece) (b : ℝ≥0)
      (C : rootsOfUnity k ℂ → TorusColumn (𝓡 3) (HalfTori k) (Fin 2 → ℤˣ)),
      IsOpen W ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) ∧ IsColumnSystem univ C ∧
      (∀ ζ t x, 0 < t → (L.later b).neck (t, (C ζ).coord x) ∈ W) ∧
      (∀ x, j x ∉ κ '' {y | |B.time isPlaneFun_one k y| ≤ 4} →
        x ∈ W ∧ (L.later b).HasStrip (connectedComponentIn W x)) ∧
      ∀ σ : rootsOfUnity k ℂ → ℤˣ, ∏ᶠ ζ, σ ζ = 1 → ∃ w : L.toPiece → ℍ[ℝ],
        IsSignedField (𝓡 4) pairTwist univ w ∧
        (∀ ζ, ∃ u, IsSignedTurn (σ ζ) u ∧ ∀ t x, 0 < t →
          w ((L.later b).neck (t, slicePoint ζ x)) = u x ∨
          w ((L.later b).neck (t, slicePoint ζ x)) = -u x) ∧
        (∀ x ∈ W, w x = 1 ∨ w x = -1) ∧ ∃ r, ∀ x, r < L.time x → w x = 1 ∨ w x = -1 := by
  obtain ⟨ρ, hρ⟩ := hL.exists_isHalfMap
  have hK : IsCompact (κ '' {y | |B.time isPlaneFun_one k y| ≤ 1 / 2}) :=
    (isCompact_abs_time_le (by norm_num)).image hκ.contMDiff.continuous
  let W : Set L.toPiece := {x | ρ x ∉ κ '' {y | |B.time isPlaneFun_one k y| ≤ 1 / 2}}
  have hW : IsOpen W := hK.isClosed.isOpen_compl.preimage hρ.contMDiff.continuous
  have hWg (g : Fin 2 → ℤˣ) (x) (hx : x ∈ W) : g • x ∈ W := by
    rintro ⟨y, hy, hyx⟩
    refine hx ⟨g⁻¹ • y, ?_, ?_⟩
    · rwa [mem_ofPred, B.time_smul]
    · rw [hκ.map_smul, hyx, hρ.map_smul, inv_smul_smul]
  obtain ⟨C, hC, hC'⟩ := exists_strips hφΨ (fun ξ p => (hΨ ξ p).1) hκ.injective hρ
    (show (3 / 16 : ℝ) < 5 / 16 by norm_num) (by norm_num) fun s hs => half_le_abs_sin
      (hs.1.trans_le (le_abs_self s)) (by rw [abs_of_pos (by linarith [hs.1])]; exact hs.2)
  refine ⟨W, 0, C, hW, hWg, hC, fun ζ t x ht => connectedComponentIn_subset _ _
    (hC' ζ 2 ![0, 0, 1 / 4] (by norm_num) ⟨by simp; norm_num, by simp; norm_num⟩ t x ht),
    fun x hx => ?_, fun σ hσ => ?_⟩
  · have h1 := hasStrip_of_notMem hX hκ hφΨ (fun ξ p => (hΨ ξ p).1) hL hρ rfl hW hWg hx
    refine ⟨?_, h1⟩
    obtain ⟨C, hC⟩ := h1
    exact connectedComponentIn_nonempty_iff.1 ⟨_, hC 1 0 one_pos⟩
  · obtain ⟨w, hw, hw1, hw2⟩ := B.exists_isSignedField hκ hφ hφΨ hΨ hρ hσ
    refine ⟨w, hw, fun ζ => ?_, hw2, (hρ.exists_notMem hK).imp fun r hr x hx => hw2 x (hr x hx)⟩
    obtain ⟨u, hu, hu1⟩ := hw1 ζ
    refine ⟨u, hu, fun t x ht => ?_⟩
    rw [TwistedHalf.later_neck]
    exact hu1 _ x (by
      rw [NNReal.coe_zero]
      linarith)

end BandedSurface

end FurtherProofs.PropertyP

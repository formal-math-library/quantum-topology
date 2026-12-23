/-
Homotopies of a capped surface that keep the new points, read on the surface before surgery.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.TwistAction
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TrivialOnLoops
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Motions of the capped surface

A homotopy of the capped surface with the basepoint and the two new points at rest moves the points
of the surface before surgery off the circle. Near the circle they stay in the band, so there the
track of a point is a path round the band. The twists about a circle parallel to the circle of the
cut are ends of such motions.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.IsMotion`

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsMotion.mk_trans_track`,
  `FurtherProofs.FloerNaturality.Cut.IsMotion.exists_track`: the tracks;
* `FurtherProofs.FloerNaturality.Cut.exists_isMotion`: isotopies are motions;
* `FurtherProofs.FloerNaturality.Cut.exists_twist`: twists close to the circle.
-/

noncomputable section

open Set Filter Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology unitInterval

open Path.Homotopic.Quotient renaming mk → qmk

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A path of the punctured plane in polar coordinates. -/
private theorem exists_turnPolar_lift {z : I → EuclideanSpace ℝ (Fin 2)} (hz : Continuous z)
    (h0 : ∀ t, z t ≠ 0) {q : ℝ × ℝ} (hq : 0 < q.2) (hqz : turnPolar q = z 0) :
    ∃ L : C(I, ℝ × ℝ), L 0 = q ∧ ∀ t, 0 < (L t).2 ∧ turnPolar (L t) = z t := by
  let γ : C(I, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨Complex.orthonormalBasisOneI.repr.symm (z t),
    fun h => h0 t ((LinearIsometryEquiv.map_eq_zero_iff _).1 h)⟩, by fun_prop⟩
  let e : ℂ := Real.log q.2 + (2 * Real.pi * q.1 : ℝ) * Complex.I
  have he : Complex.exp e = Complex.orthonormalBasisOneI.repr.symm (z 0) := by
    rw [← hqz, turnPolar, LinearIsometryEquiv.symm_apply_apply, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log hq]
  have hγ : γ 0 = (⟨_, e.exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) := Subtype.ext he.symm
  let l := Complex.isCoveringMap_exp.liftPath γ e hγ
  have hl : ∀ t, Complex.exp (l t) = Complex.orthonormalBasisOneI.repr.symm (z t) := fun t =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ e hγ) t)
  have hl0 : l 0 = e := Complex.isCoveringMap_exp.liftPath_zero γ e hγ
  refine ⟨⟨fun t => ((l t).im / (2 * Real.pi), Real.exp (l t).re), by fun_prop⟩, ?_, fun t =>
    ⟨Real.exp_pos _, ?_⟩⟩
  · show ((l 0).im / (2 * Real.pi), Real.exp (l 0).re) = q
    rw [hl0]
    refine Prod.ext ?_ ?_
    · simp [e]
    · simp [e, Real.exp_log hq]
  · have h1 : 2 * Real.pi * ((l t).im / (2 * Real.pi)) = (l t).im := by field_simp
    show turnPolar ((l t).im / (2 * Real.pi), Real.exp (l t).re) = z t
    rw [turnPolar]
    simp only [h1]
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, hl,
      LinearIsometryEquiv.apply_symm_apply]

/-- The sides of a square. -/
private theorem mk_trans_eq_of_square {X : Type*} [TopologicalSpace X] (Φ : C(I × I, X))
    {a b c d : X} (p₀ : Path a b) (q₁ : Path b c) (q₀ : Path a d) (p₁ : Path d c)
    (h₁ : ∀ t, p₀ t = Φ (t, 0)) (h₂ : ∀ t, q₁ t = Φ (1, t)) (h₃ : ∀ t, q₀ t = Φ (0, t))
    (h₄ : ∀ t, p₁ t = Φ (t, 1)) : (qmk p₀).trans (qmk q₁) = (qmk q₀).trans (qmk p₁) := by
  let G : C(ℝ × ℝ, X) := Φ.comp ⟨fun q => (projIcc 0 1 zero_le_one q.1,
    projIcc 0 1 zero_le_one q.2), by fun_prop⟩
  have hG : ∀ s t : I, G (s, t) = Φ (s, t) := fun s t => by simp [G]
  refine AxisPunctures.square_trans G ?_ ?_ ?_ ?_ p₀ q₁ q₀ p₁ (fun t => ?_) (fun t => ?_)
    (fun t => ?_) fun t => ?_
  · exact (hG 0 0).trans ((h₁ 0).symm.trans p₀.source)
  · exact (hG 1 0).trans ((h₁ 1).symm.trans p₀.target)
  · exact (hG 1 1).trans ((h₂ 1).symm.trans q₁.target)
  · exact (hG 0 1).trans ((h₃ 1).symm.trans q₀.target)
  · exact (h₁ t).trans (hG t 0).symm
  · exact (h₂ t).trans (hG 1 t).symm
  · exact (h₃ t).trans (hG 0 t).symm
  · exact (h₄ t).trans (hG t 1).symm

/-- A family of maps that fix the points off a compact set, extended by the identity along an open
embedding. -/
private theorem continuous_extend_family {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ψ : X → Y} (hψ : Topology.IsOpenEmbedding ψ) {C : Set X}
    (hC : IsCompact C) {g : T × X → X} (hg : Continuous g) (hgC : ∀ t, ∀ x ∉ C, g (t, x) = x) :
    Continuous fun q : T × Y => extend ψ (fun x => ψ (g (q.1, x))) id q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
  by_cases hy : y ∈ range ψ
  · obtain ⟨x, rfl⟩ := hy
    refine (Topology.IsOpenEmbedding.id.prodMap hψ).continuousAt_iff (x := (t, x)).1 ?_
    have h : (fun q : T × Y => extend ψ (fun x => ψ (g (q.1, x))) id q.2) ∘ Prod.map id ψ =
        ψ ∘ g := funext fun q => hψ.injective.extend_apply (fun x => ψ (g (q.1, x))) id q.2
    rw [h]
    exact (hψ.continuous.comp hg).continuousAt
  · have hopen : IsOpen (ψ '' C)ᶜ := (hC.image hψ.continuous).isClosed.isOpen_compl
    refine continuousAt_snd.congr (f := fun q : T × Y => q.2) ?_
    filter_upwards [continuousAt_snd.eventually_mem (hopen.mem_nhds (x := y)
      fun h => hy (image_subset_range _ _ h))] with q hq
    by_cases h : q.2 ∈ range ψ
    · obtain ⟨x, hx⟩ := h
      rw [← hx, hψ.injective.extend_apply, hgC _ _ fun h => hq ⟨x, h, hx⟩]
    · exact (extend_apply' (fun x => ψ (g (q.1, x))) id _ h).symm

namespace Cut

variable {F : BasedSurface} {K : Cut F}

variable (K) in
/-- The homotopy `H` of the capped surface fixes the basepoint and the centres of the caps, keeps
the surface without the centres, and leads there from the identity to the map `f`. -/
structure IsMotion (H : C(I × K.cap.surface.carrier, K.cap.surface.carrier)) (f : F → F) :
    Prop where
  zero : ∀ y, H (0, y) = y
  point : ∀ t, H (t, K.cap.toFun F.point) = K.cap.toFun F.point
  centre : ∀ t, ∀ z ∈ K.cap.centres, H (t, z) = z
  notMem : ∀ t, ∀ y ∉ K.cap.centres, H (t, y) ∉ K.cap.centres
  one : ∀ x ∉ K.curve.range, K.cap.invFun (H (1, K.cap.toFun x)) = f x

variable {H : C(I × K.cap.surface.carrier, K.cap.surface.carrier)} {f : F → F}

/-- A path from the basepoint off the circle, followed by the track of its end, is the image of the
path. -/
theorem IsMotion.mk_trans_track (h : K.IsMotion H f) {x y : F} (p : Path F.point x)
    (hp : ∀ s, p s ∉ K.curve.range) (q : Path x y)
    (hq : ∀ t, q t = K.cap.invFun (H (t, K.cap.toFun x))) (p' : Path F.point y)
    (hp' : ∀ s, p' s = f (p s)) : (qmk p).trans (qmk q) = qmk p' := by
  have h1 : Continuous fun s => K.cap.toFun (p s) :=
    K.cap.contMDiffOn_toFun.continuousOn.comp_continuous p.continuous hp
  have h2 : ∀ s t, H (t, K.cap.toFun (p s)) ∉ K.cap.centres := fun s t =>
    h.notMem t _ (K.cap.mapsTo_toFun (hp s))
  let Φ : C(I × I, F) := ⟨fun q => K.cap.invFun (H (q.2, K.cap.toFun (p q.1))),
    K.cap.contMDiffOn_invFun.continuousOn.comp_continuous
      (H.continuous.comp (continuous_snd.prodMk (h1.comp continuous_fst))) fun q => h2 q.1 q.2⟩
  have h3 := mk_trans_eq_of_square Φ p q (Path.refl _) p' (fun s => ?_) (fun t => ?_) (fun t => ?_)
    fun s => ?_
  · rw [h3, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  · show p s = K.cap.invFun (H (0, K.cap.toFun (p s)))
    rw [h.zero, K.cap.leftInvOn (hp s)]
  · show q t = K.cap.invFun (H (t, K.cap.toFun (p 1)))
    rw [hq, p.target]
  · show F.point = K.cap.invFun (H (t, K.cap.toFun (p 0)))
    rw [p.source, h.point, K.cap.leftInvOn K.notMem]
  · show p' s = K.cap.invFun (H (1, K.cap.toFun (p s)))
    rw [hp', h.one _ (hp s)]

/-- Near the circle the tracks run in the band. -/
theorem IsMotion.exists_track (h : K.IsMotion H f) : ∃ r > 0, ∀ s : ℝ, s ≠ 0 → |s| ≤ r →
    f (K.cap.band (0, s)) = K.cap.band (0, s) → ∃ (m : ℤ) (L : Path ((0 : ℝ), s) ((m : ℝ), s)),
      ∀ t, K.cap.band (L t) = K.cap.invFun (H (t, K.cap.toFun (K.cap.band (0, s)))) := by
  let d : Bool → EuclideanSpace ℝ (Fin 2) → K.cap.surface.carrier := K.disc
  have hd : ∀ b, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d b) := K.isLocalDiffeomorph_disc
  have hinj : ∀ b, Injective (d b) := fun b => by
    cases b
    exacts [K.cap.injective_disc₂, K.cap.injective_disc₁]
  have hemb : ∀ b, Topology.IsOpenEmbedding (d b) := fun b =>
    .of_continuous_injective_isOpenMap (hd b).contMDiff.continuous (hinj b)
      (hd b).isLocalHomeomorph.isOpenMap
  have h0 : ∀ b, d b 0 ∈ K.cap.centres := fun b => K.range_disc_zero ▸ ⟨b, rfl⟩
  have hnear : ∀ b, ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ t ∈ (univ : Set I),
      H (t, d b v) ∈ range (d b) := fun b => by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun q : EuclideanSpace ℝ (Fin 2) × I => H (q.2, d b q.1) :=
      H.continuous.comp (continuous_snd.prodMk ((hemb b).continuous.comp continuous_fst))
    exact hc.continuousAt.eventually_mem ((hemb b).isOpen_range.mem_nhds
      ⟨0, (h.centre t _ (h0 b)).symm⟩)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 ((hnear true).and (hnear false))
  refine ⟨r / 2, half_pos hr, fun s hs hsr hfs => ?_⟩
  set b : Bool := decide (0 < s) with hb
  have hsn : K.cap.band (0, s) ∉ K.curve.range := K.band_notMem hs
  have hy : K.cap.toFun (K.cap.band (0, s)) = d b (turnPolar (0, |s|)) :=
    K.toFun_band (q := (0, s)) hs
  have hrange : ∀ t, H (t, K.cap.toFun (K.cap.band (0, s))) ∈ range (d b) := fun t => by
    have h1 := hball (y := turnPolar (0, |s|)) (by
      rw [dist_zero_right, norm_turnPolar, abs_abs]
      linarith)
    rw [hy]
    cases b
    exacts [h1.2 t trivial, h1.1 t trivial]
  choose z hz using hrange
  have hzc : Continuous z := (hemb b).isInducing.continuous_iff.2 (by
    rw [show d b ∘ z = fun t => H (t, K.cap.toFun (K.cap.band (0, s))) from funext hz]
    fun_prop)
  have hz0 : ∀ t, z t ≠ 0 := fun t ht => h.notMem t _ (K.cap.mapsTo_toFun hsn) (by
    rw [← hz, ht]
    exact h0 b)
  obtain ⟨L, hL0, hL⟩ := exists_turnPolar_lift hzc hz0 (q := (0, |s|)) (abs_pos.2 hs)
    (hinj b (by rw [hz, h.zero, hy]))
  obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ, ε * |s| = s ∧ ∀ u > 0, ε * u ≠ 0 ∧ |ε * u| = u ∧
      decide (0 < ε * u) = b := by
    rcases hs.lt_or_gt with h1 | h1
    · refine ⟨-1, by rw [abs_of_neg h1]; ring, fun u hu => ⟨by linarith, by simp [abs_of_pos hu],
        ?_⟩⟩
      rw [hb, decide_eq_false h1.not_gt, decide_eq_false (by linarith)]
    · refine ⟨1, by rw [abs_of_pos h1]; ring, fun u hu => ⟨by linarith, by simp [hu.le], ?_⟩⟩
      rw [hb, decide_eq_true h1, decide_eq_true (by linarith)]
  have hband : ∀ t, K.cap.band ((L t).1, ε * (L t).2) =
      K.cap.invFun (H (t, K.cap.toFun (K.cap.band (0, s)))) := fun t => by
    obtain ⟨h1, h2⟩ := hL t
    obtain ⟨h3, h4, h5⟩ := hεs _ h1
    have h6 := K.toFun_band (q := ((L t).1, ε * (L t).2)) h3
    rw [← K.cap.leftInvOn (K.band_notMem (q := ((L t).1, ε * (L t).2)) h3), ← hz]
    refine congrArg K.cap.invFun (h6.trans ?_)
    simp only [h4, h5]
    exact congrArg (d b) h2
  obtain ⟨h1, m, hm⟩ := K.cap.isAnnularBand_band.injective_mod (0, s) ((L 1).1, ε * (L 1).2)
    (by rw [hband, h.one _ hsn, hfs])
  refine ⟨m, ⟨⟨fun t => ((L t).1, ε * (L t).2), by fun_prop⟩, ?_, ?_⟩, hband⟩
  · show ((L 0).1, ε * (L 0).2) = _
    rw [hL0, hε]
  · exact Prod.ext (hm.trans (zero_add _)) h1.symm

/-- The plane is turned by an angle that depends on the radius. -/
private def spin (δ : ℝ) (N : ℤ) (q : I × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  polarRotation (N * q.1 * (Band.step (‖q.2‖ / δ - 1) - 1)) q.2

/-- The twist about a circle parallel to the circle of the cut is the end of a motion. -/
private theorem exists_isMotion_twist {δ : ℝ} (hδ : 0 < δ) (N : ℤ)
    (hw : ∀ q : ℝ × ℝ, 0 < q.2 → K.cap.band q = F.point → 2 * δ ≤ q.2) :
    ∃ H, K.IsMotion H (Band.twist (fun q => K.cap.band (q.1, δ * (q.2 + 1))) N) := by
  have hemb : Topology.IsOpenEmbedding K.cap.disc₁ :=
    .of_continuous_injective_isOpenMap K.cap.isLocalDiffeomorph_disc₁.contMDiff.continuous
      K.cap.injective_disc₁ K.cap.isLocalDiffeomorph_disc₁.isLocalHomeomorph.isOpenMap
  have hstep : Continuous Band.step := Band.contDiff_step.continuous
  have hg : Continuous (spin δ N) := by
    unfold spin polarRotation
    simp only [LinearIsometryEquiv.trans_apply, rotation_apply]
    fun_prop
  have hg1 : ∀ u v, 2 * δ ≤ ‖v‖ → spin δ N (u, v) = v := fun u v hv => by
    have h1 : Band.step (‖v‖ / δ - 1) = 1 := Real.smoothTransition.one_of_one_le (by
      have : 2 ≤ ‖v‖ / δ := (le_div_iff₀ hδ).2 hv
      linarith)
    simp [spin, h1, polarRotation]
  have hgC : ∀ u, ∀ v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * δ),
      spin δ N (u, v) = v := fun u v hv =>
    hg1 u v (not_le.1 (mt mem_closedBall_zero_iff.2 hv)).le
  let H : C(I × K.cap.surface.carrier, K.cap.surface.carrier) :=
    ⟨_, continuous_extend_family hemb (isCompact_closedBall _ _) hg hgC⟩
  have hin : ∀ u v, H (u, K.cap.disc₁ v) = K.cap.disc₁ (spin δ N (u, v)) := fun u v =>
    K.cap.injective_disc₁.extend_apply (fun v => K.cap.disc₁ (spin δ N (u, v))) id v
  have hout : ∀ u, ∀ y ∉ range K.cap.disc₁, H (u, y) = y := fun u y hy =>
    extend_apply' (fun v => K.cap.disc₁ (spin δ N (u, v))) id _ hy
  have h2 : K.cap.disc₂ 0 ∉ range K.cap.disc₁ := fun h =>
    disjoint_left.1 K.cap.disjoint_discs h ⟨0, rfl⟩
  have hband : ∀ x ∉ K.curve.range, ∀ v, K.cap.disc₁ v = K.cap.toFun x → ∃ q : ℝ × ℝ, 0 < q.2 ∧
      K.cap.band q = x ∧ turnPolar q = v := fun x hx v hv => by
    have hv0 : v ≠ 0 := fun h => K.cap.mapsTo_toFun hx (.inl (by rw [← hv, h]))
    obtain ⟨q, hq, hqb, -, hqv, h⟩ := K.exists_band_eq true hv0
    have hq0 : 0 < q.2 := of_decide_eq_true hqb
    refine ⟨q, hq0, ?_, by rwa [abs_of_pos hq0] at hqv⟩
    rw [← K.cap.leftInvOn (K.band_notMem hq), ← K.cap.leftInvOn hx, ← hv]
    exact congrArg K.cap.invFun h
  refine ⟨H, fun y => ?_, fun u => ?_, fun u z hz => ?_, fun u y hy => ?_, fun x hx => ?_⟩
  · by_cases hy : y ∈ range K.cap.disc₁
    · obtain ⟨v, rfl⟩ := hy
      rw [hin]
      simp [spin, polarRotation]
    · exact hout _ _ hy
  · by_cases hy : K.cap.toFun F.point ∈ range K.cap.disc₁
    · obtain ⟨v, hv⟩ := hy
      obtain ⟨q, hq, h, rfl⟩ := hband _ K.notMem v hv
      rw [← hv, hin, hg1]
      rw [norm_turnPolar, abs_of_pos hq]
      exact hw q hq h
    · exact hout _ _ hy
  · rcases hz with rfl | rfl
    · rw [hin]
      simp [spin]
    · exact hout _ _ h2
  · by_cases hy' : y ∈ range K.cap.disc₁
    · obtain ⟨v, rfl⟩ := hy'
      rw [hin]
      rintro (h | h)
      · exact hy (.inl (congrArg _ ((LinearIsometryEquiv.map_eq_zero_iff _).1
          (K.cap.injective_disc₁ h))))
      · exact h2 ⟨_, h⟩
    · rwa [hout _ _ hy']
  · have hB : IsAnnularBand (𝓡 2) fun q => K.cap.band (q.1, δ * (q.2 + 1)) :=
      K.cap.isAnnularBand_band.comp_height (φ := fun s => δ * (s + 1)) (by fun_prop)
        (fun s t h => by simpa [hδ.ne'] using h) fun s => by
          simp [hδ.ne']
    by_cases hy : K.cap.toFun x ∈ range K.cap.disc₁
    · obtain ⟨v, hv⟩ := hy
      obtain ⟨q, hq, rfl, rfl⟩ := hband _ hx v hv
      have h1 : δ * (q.2 / δ - 1 + 1) = q.2 := by field_simp; ring
      have h3 := Band.twist_apply hB N (q.1, q.2 / δ - 1)
      simp only [h1, Band.shear] at h3
      have h4 : ∀ u : ℝ, K.cap.invFun (K.cap.disc₁ (turnPolar (u, q.2))) = K.cap.band (u, q.2) :=
        fun u => by
          rw [← K.cap.toFun_band_pos (u, q.2) hq, K.cap.leftInvOn (K.band_notMem (q := (u, q.2))
            hq.ne')]
      rw [h3, ← hv, hin, spin, norm_turnPolar, abs_of_pos hq, polarRotation_turnPolar, h4,
        ← K.cap.isAnnularBand_band.apply_add_int _ _ N]
      congr 2
      simp
      ring
    · rw [hout _ _ hy, K.cap.leftInvOn hx]
      refine (Band.twist_apply_of_forall_ne hB N fun u s hs h => hy ?_).symm
      have h1 : 0 < δ * (s + 1) := mul_pos hδ (by linarith [(abs_lt.1 hs).1])
      rw [← h, K.cap.toFun_band_pos (u, δ * (s + 1)) h1]
      exact ⟨_, rfl⟩

/-- A diffeomorphism that carries a cut to itself keeps the surface off the circle. -/
theorem Induces.apply_notMem {g : Diffeo F F} {h : Diffeo K.base K.base} (hK : K.Induces K g h)
    {x : F} (hx : x ∉ K.curve.range) : g x ∉ K.curve.range := fun hgx => by
  rw [← hK.image_curve] at hgx
  exact hx ((g.toDiffeomorph.injective.mem_set_image).1 hgx)

/-- A diffeomorphism of the capped surface that is the end of a motion is trivial. -/
theorem IsMotion.isTrivial {g : Diffeo F F} (h : K.IsMotion H g) {k : Diffeo K.base K.base}
    (hk : K.Induces K g k) : k.IsTrivial := by
  have hk1 : ∀ y : K.cap.surface.carrier, H (1, y) = k y := by
    refine congrFun ((H.continuous.comp (Continuous.prodMk_right 1)).ext_on
      (dense_compl_of_finite (EuclideanSpace ℝ (Fin 2)) K.cap.finite_centres)
      k.toDiffeomorph.continuous fun y hy => ?_)
    have h1 := h.one _ (K.cap.mapsTo_invFun hy)
    have h2 := hk.apply_toFun _ (K.cap.mapsTo_invFun hy)
    rw [K.cap.rightInvOn hy] at h1 h2
    exact (K.cap.rightInvOn (h.notMem 1 y hy)).symm.trans ((congrArg K.cap.toFun h1).trans h2.symm)
  let G : (ContinuousMap.id K.base).Homotopy ⟨k, k.toDiffeomorph.continuous⟩ :=
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := h.zero
      map_one_left := hk1 }
  refine k.isTrivial_of_loops_eq (MonoidHom.ext fun a => ?_)
  induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [Diffeo.loops, FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact (Path.Homotopic.Quotient.eq.2 (Surface.PointPush.homotopic_map_of_homotopy_fixing G h.point
    p (fun _ => rfl) fun _ => rfl)).symm

/-- An isotopy of the capped surface is a motion. -/
theorem exists_isMotion {g : Diffeo F F} {h : Diffeo K.base K.base} (hK : K.Induces K g h)
    (hh : Homeomorph.IsotopicThrough (Homeomorph.fixing (insert K.base.point K.cap.centres))
      h.toDiffeomorph.toHomeomorph 1) : ∃ H, K.IsMotion H g := by
  obtain ⟨H, h0, h1, hH⟩ := Homeomorph.isotopicThrough_iff.1 hh.symm
  have hfix : ∀ t, ∀ z ∈ insert K.base.point K.cap.centres, H (t, z) = z := fun t z hz => by
    obtain ⟨k, hk, hkH⟩ := hH t
    rw [← hkH]
    exact hk z hz
  refine ⟨H, h0, fun t => hfix t _ (.inl rfl), fun t z hz => hfix t z (.inr hz),
    fun t y hy hy' => hy ?_, fun x hx => ?_⟩
  · obtain ⟨k, hk, hkH⟩ := hH t
    have h2 : k (H (t, y)) = H (t, y) := hk _ (.inr hy')
    rw [← hkH] at h2 hy'
    rwa [k.injective h2] at hy'
  · exact (congrArg K.cap.invFun ((h1 _).trans (hK.apply_toFun x hx))).trans
      (K.cap.leftInvOn (hK.apply_notMem hx))

/-- Twists about a circle parallel to the circle of the cut, as close to it as one likes. -/
theorem exists_twist (K : Cut F) {δ : ℝ} (hδ : 0 < δ) (N : ℤ)
    (hw : ∀ q : ℝ × ℝ, 0 < q.2 → K.cap.band q = F.point → 2 * δ ≤ q.2) :
    ∃ (t : Diffeo F F) (k : Diffeo K.base K.base), K.Induces K t k ∧ k.IsTrivial ∧
      (∀ x, t x = Band.twist (fun q => K.cap.band (q.1, δ * (q.2 + 1))) N x) ∧
      (∀ x ∉ range K.cap.band, t x = x) ∧
      (∀ q : ℝ × ℝ, t (K.cap.band q) = K.cap.band (q.1 + N * Band.step (q.2 / δ - 1), q.2)) ∧
      ∃ H, K.IsMotion H t := by
  have hB : IsAnnularBand (𝓡 2) fun q => K.cap.band (q.1, δ * (q.2 + 1)) :=
    K.cap.isAnnularBand_band.comp_height (φ := fun s => δ * (s + 1)) (by fun_prop)
      (fun s t h => by simpa [hδ.ne'] using h) fun s => by simp [hδ.ne']
  obtain ⟨H, hH⟩ := K.exists_isMotion_twist hδ N hw
  have hband : ∀ q : ℝ × ℝ, Band.twist (fun q => K.cap.band (q.1, δ * (q.2 + 1))) N
      (K.cap.band q) = K.cap.band (q.1 + N * Band.step (q.2 / δ - 1), q.2) := fun q => by
    have h1 : δ * (q.2 / δ - 1 + 1) = q.2 := by field_simp; ring
    have h3 := Band.twist_apply hB N (q.1, q.2 / δ - 1)
    simpa only [h1, Band.shear] using h3
  have hfix : ∀ x ∉ range K.cap.band,
      Band.twist (fun q => K.cap.band (q.1, δ * (q.2 + 1))) N x = x := fun x hx =>
    Band.twist_of_notMem (fun ⟨q, hq⟩ => hx ⟨_, hq⟩) N
  have hpoint : Band.twist (fun q => K.cap.band (q.1, δ * (q.2 + 1))) N F.point = F.point := by
    rw [← hH.one _ K.notMem, hH.point, K.cap.leftInvOn K.notMem]
  let t : Diffeo F F :=
    ⟨⟨(Band.twistHomeomorph hB N).toEquiv, Band.contMDiff_twist hB N, Band.contMDiff_twist hB (-N)⟩,
      Band.isOrientationPreserving_twist _ hB N, hpoint⟩
  obtain ⟨k, hk⟩ := exists_induces_of_band (K := K) (K' := K) (ε := δ / 2) t
    (.inl rfl : (1 : ℝ) = 1 ∨ _) (.inl rfl : (1 : ℝ) = 1 ∨ _) (half_pos hδ) fun q hq => by
      have h1 : Band.step (q.2 / δ - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by
        have : q.2 / δ ≤ 1 / 2 := (div_le_iff₀ hδ).2 (by linarith [(abs_lt.1 hq).2])
        linarith)
      rw [one_mul, one_mul]
      refine (hband q).trans ?_
      rw [h1, mul_zero, add_zero]
  exact ⟨t, k, hk, IsMotion.isTrivial (H := H) hH hk, fun _ => rfl, hfix, hband, H, hH⟩

end Cut

end FurtherProofs.FloerNaturality

end

/-
Velocities of arcs of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformChart
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Coordinate
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Velocity

/-!
# Velocities of arcs of discs

The discs of an arc near a regular disc are pairs of a section along it and of a motion of the
domain.  So the velocity of the arc is a solution of the linearised equation in the weighted
space, up to the velocity of a motion.

## Main results

* `KnotContact.Gluing.MarkedDisc.exists_arcVelocity`: the velocity of an arc of discs.
-/

open MeasureTheory Set Filter Topology UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc cylinderMaps relDist punctured)
open ScaledHalfPlane (area jet scale)

variable {L : Set Phase} {N : Phase → Phase}

/-- In the charts a path of vectors has the velocity of the path of points. -/
theorem hasDerivAt_of_nearby_eq {J : Phase → Phase →L[ℝ] Phase} {x : Phase}
    (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hx : x.2 ≠ 0)
    (hi : (complexFrame J x).IsInvertible) {w : ℝ → Vec} {g : ℝ → Phase} {g' : Phase}
    (hw : Tendsto w (𝓝 0) (𝓝 0)) (hg : HasDerivAt g g' 0)
    (h : ∀ᶠ s in 𝓝 0, nearby N J x (w s) = g s) :
    HasDerivAt w ((complexFrame J x).inverse g') 0 := by
  obtain ⟨e, he⟩ := hi
  have h0 : HasFDerivAt (nearby N J x) (e : Vec →L[ℝ] Phase) 0 := he ▸ hasFDerivAt_nearby_zero hN hx
  have hs : HasStrictFDerivAt (nearby N J x) (e : Vec →L[ℝ] Phase) 0 := by
    have h1 : ContDiffAt ℝ ∞ (nearby N J x) 0 :=
      ContDiffAt.comp (g := fun a : Phase × Vec => nearby N J a.1 a.2) (f := fun v => (x, v)) 0
        (contDiffAt_nearby hN hJ hx (by simpa using hx)) (contDiffAt_const.prodMk contDiffAt_id)
    exact h1.hasStrictFDerivAt' h0 (by simp)
  have hw0 : w 0 = 0 := tendsto_nhds_unique (tendsto_pure_nhds w 0) (hw.mono_left (pure_le_nhds 0))
  have hg0 : g 0 = nearby N J x 0 := by rw [← h.self_of_nhds, hw0]
  have h2 := hs.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hg hg0.symm
  rw [← he, ContinuousLinearMap.inverse_equiv]
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h, hw.eventually hs.eventually_left_inverse] with s h3 h4
  rw [Function.comp_apply, ← h3, h4]

/-- An arc of maps as a function of the time and of the point. -/
theorem _root_.KnotContact.IsSmoothArcAt.exists_hasFDerivAt {γ : ℝ → HalfMap} {t : ℝ}
    (hγ : IsSmoothArcAt γ t) (z : ℍ) : ∃ A : ℝ × ℂ →L[ℝ] Phase,
      HasFDerivAt (fun q : ℝ × ℂ => (γ q.1).toComplex q.2) A (t, (z : ℂ)) ∧
        A (1, 0) = arcVelocity γ t z ∧ ∀ ζ, A (0, ζ) = fderiv ℝ (γ t).toComplex z ζ := by
  obtain ⟨U, hU, hs⟩ := hγ
  have h1 := ((hs.contDiffAt (x := (t, (z : ℂ))) (prod_mem_nhds hU
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos))).differentiableAt
      (by simp)).hasFDerivAt
  refine ⟨_, h1, ?_, fun ζ => ?_⟩
  · have h2 := h1.comp_hasDerivAt (f := fun s : ℝ => (s, (z : ℂ))) t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (z : ℂ)))
    rw [arcVelocity, ← h2.deriv]
    exact congrArg (deriv · t) (funext fun s => (γ s).toComplex_coe z)
  · have h2 := HasFDerivAt.comp (g := fun q : ℝ × ℂ => (γ q.1).toComplex q.2)
      (f := fun y : ℂ => (t, y)) (z : ℂ) h1
        ((hasFDerivAt_const t (z : ℂ)).prodMk (hasFDerivAt_id (z : ℂ)))
    have h3 : fderiv ℝ (γ t).toComplex z = _ := h2.fderiv
    rw [h3]
    rfl

variable {𝒯 : Set Target} {ι : Type*} {R : ℝ} {V : Cylinders ι}

/-- **The velocity of an arc of discs** near a framed disc with the same ends is a solution of the
linearised equation in the weighted space, up to the velocity of a motion. -/
theorem MarkedDisc.exists_arcVelocity (h : IsSetting 𝒯 L R V) (hN : IsRetraction L N) {δ δ₀ : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hV : HasRate 𝒯 L R V δ₀) {k n : ℕ} (D : MarkedDisc k n)
    (hD : D.IsSpread) (hmono : StrictMono D.point) {c : ι} {e : Fin k → ι}
    (hdisc : IsEndDisc D.target L R V D.point c e D.map) {m : ℕ} {C M : ℝ}
    (hf : D.closedPiece.IsFramed 𝒯 L N m C M (endWeight D.marks δ δ)) {γ : ℝ → HalfMap} {t : ℝ}
    (hγ : IsSmoothArcAt γ t) (ht : ∀ z : ℍ, γ t z = D.map z)
    (hmem : ∀ᶠ s in 𝓝 t, γ s ∈ cylinderMaps D.target L R V c e) :
    ∃ (ξ : ℂ → Vec) (p : Fin k × Fin 2 ⊕ Unit → ℝ), ContDiffOn ℝ ∞ ξ (upperHalf \ D.marks) ∧
      (∀ s : ℝ, (s : ℂ) ∉ D.marks → ξ s ∈ boundarySpace N D.target.acs (D.map s)) ∧
      MemLp (jet D.marks ξ) 4 (area D.marks (endWeight D.marks δ δ)) ∧
      (∀ z ∈ upperHalf \ D.marks, fderivWithin ℝ ξ upperHalf z 1 +
        Complex.I • fderivWithin ℝ ξ upperHalf z Complex.I +
          linearTerm N D.target.acs D.map z (ξ z) +
            ∑ j, p j • (D.closedPiece.operator N (endWeight D.marks δ δ)).vector j z = 0) ∧
      ∀ z : ℍ, complexFrame D.target.acs (D.map z) (ξ z) = arcVelocity γ t z +
        fderiv ℝ D.map z (∑ j, p j • Sum.elim (endField D.point D.radius)
          (fun _ y => (1 - bump 0 D.radius⁻¹ y) • y) j z) := by
  have hX : ScaledHalfPlane.IsMarking D.marks := hf.isAdmissible.isMarking
  obtain ⟨κ, hκ, hκw⟩ := exists_le_endWeight hX.1 hδ.le
  obtain ⟨ρ, hρ, hvel⟩ := exists_velocity (U := Fin k × Fin 2 ⊕ Unit) (Q := Fin n) h.isFamily
    h.isLagrangianCone hN m hκ C M
  obtain ⟨r, hr, K, hK, hchart⟩ := hN.exists_chart h.isFamily h.isLagrangianCone C
  set J := D.target.acs with hJdef
  set mo := D.closedPiece.motion with hmo
  have hJs : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0} := h.isFamily.contDiffOn_acs _ hf.mem
  have hu : IsBoundedMap L D.marks C D.map := hf.isBoundedMap
  have hmot : mo.IsMotion D.closedPiece.punctures := hf.isMotion
  have hmem' : ∀ z : ℂ, 0 < z.im → z ∈ upperHalf \ D.marks := fun z h0 =>
    ⟨h0.le, fun hzX => (hX.2 z hzX).not_gt h0⟩
  have hchart' := fun {z : ℂ} (hz : z ∈ upperHalf \ (D.marks : Set ℂ)) =>
    hchart D.target hf.mem (D.map z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)
  have hcurve : ∀ z ∈ upperHalf \ D.marks, fderivWithin ℝ D.map upperHalf z 1 +
      J (D.map z) (fderivWithin ℝ D.map upperHalf z Complex.I) = 0 := fun z hz => by
    obtain ⟨-, Z, e', hZ, -, hends⟩ := hdisc
    refine hends.holomorphic z ⟨fun a ha hza => hz.2 ?_, hz.1⟩
    obtain ⟨i, rfl⟩ : a ∈ range D.point := hZ ▸ ha
    rw [hza, Finset.mem_coe, MarkedDisc.marks]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  -- the disc itself is the pair zero
  have hzero : IsNearby N J D.marks (endWeight D.marks δ δ) D.map mo (min ρ r) 0 0 := by
    refine ⟨contDiffOn_const, fun s _ => zero_mem _, ?_, fun z _ => ?_, fun z => ?_, fun z hz => ?_⟩
    · have h1 : jet D.marks (0 : ℂ → Vec) = 0 := by
        funext z
        simp [jet, show (0 : ℂ → Vec) = fun _ => 0 from rfl]
      rw [h1]
      exact MemLp.zero
    · simpa using (lt_min hρ hr).le
    · simpa using (lt_min hρ hr).le
    · have h1 : mo.IsSmall 0 := fun z => by simp
      have h2 : slope (mo.map 0) z = Complex.I := by
        rw [hmot.slope_eq 0 h1 z hz.1, _root_.map_zero]
        simp [slopeOf]
      simp only [Pi.zero_apply, nearby_zero, h2]
      simpa [turn] using hcurve z hz
  -- near discs are pairs
  have hpair : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ f : (ℂ → Vec) × (Fin k × Fin 2 ⊕ Unit → ℝ),
      IsNearby N J D.marks (endWeight D.marks δ δ) D.map mo (min ρ r) f.1 f.2 ∧
        ∀ z : ℂ, 0 < z.im →
          nearby N J (D.map z) (f.1 z) = (γ (t + s)).toComplex (mo.map f.2 z) := by
    have h1 : Tendsto (fun s => t + s) (𝓝 0) (𝓝 t) := by
      simpa using (continuous_const_add t).tendsto (0 : ℝ)
    have h2 : Tendsto γ (𝓝 t) (𝓝[cylinderMaps D.target L R V c e] (γ t)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt, hmem⟩
    refine ((h2.comp h1).eventually (MarkedDisc.eventually_isNearby h hN hδ₀ hV hf.mem hD hmono
      hdisc ht (lt_min hρ hr))).mono ?_
    rintro s ⟨v, q, hvq⟩
    exact ⟨(v, q), hvq⟩
  obtain ⟨f₀, hf₀⟩ := hpair.choice
  set f : ℝ → (ℂ → Vec) × (Fin k × Fin 2 ⊕ Unit → ℝ) := Function.update f₀ 0 0 with hfdef
  have hf0 : f 0 = 0 := Function.update_self ..
  have hfs : ∀ᶠ s in 𝓝 (0 : ℝ),
      IsNearby N J D.marks (endWeight D.marks δ δ) D.map mo (min ρ r) (f s).1 (f s).2 ∧
        ∀ z : ℂ, 0 < z.im →
          nearby N J (D.map z) ((f s).1 z) = (γ (t + s)).toComplex (mo.map (f s).2 z) := by
    filter_upwards [hf₀] with s hs
    rcases eq_or_ne s 0 with rfl | h0
    · refine ⟨by simpa [hf0] using hzero, fun z hz => ?_⟩
      have h1 := (γ t).toComplex_coe ⟨z, hz⟩
      rw [ht] at h1
      simpa [hf0, nearby_zero, hmot.map_zero] using h1.symm
    · rwa [hfdef, Function.update_of_ne h0]
  -- where the equations read the motions are the identity
  have hfix : ∀ j, ∀ z ∈ (D.form j).support, ∀ q, mo.map q z = z := fun j z hz q => by
    obtain ⟨-, h1, h2⟩ := hD.form_mem j z hz
    have h3 : bump 0 D.radius⁻¹ z = 1 :=
      bump_eq_one (inv_pos.2 hD.radius_pos) (by simpa using h1.le)
    change (discMotion D.point D.radius D.radius⁻¹).map q z = z
    rw [discMotion_map_eq, endMotion_map_of_le hD.radius_pos _ fun i => (h2 i).le, h3]
    simp
  -- the velocities of the values
  have hval : ∀ j, ∀ z ∈ (D.form j).support, ∃ a, HasDerivAt (fun s => (f s).1 z) a 0 :=
    fun j z hz => by
    have hz0 := (hD.form_mem j z hz).1
    have hzX := hmem' z hz0
    obtain ⟨G, hG, -, -⟩ := hγ.exists_hasFDerivAt ⟨z, hz0⟩
    have h1 : HasDerivAt (fun s => (γ (t + s)).toComplex z) (G (1, 0)) 0 :=
      hG.comp_hasDerivAt_of_eq (f := fun s : ℝ => (t + s, z)) 0
        (((hasDerivAt_id (0 : ℝ)).const_add t).prodMk (hasDerivAt_const 0 z)) (by simp)
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), nearby N J (D.map z) ((f s).1 z) = (γ (t + s)).toComplex z := by
      filter_upwards [hfs] with s hs
      rw [hs.2 z hz0, hfix j z hz]
    have h3 : (γ t).toComplex z = D.map z := ((γ t).toComplex_coe ⟨z, hz0⟩).trans (ht _)
    have hi : (complexFrame J (D.map z)).IsInvertible := by
      have h4 := ((hchart' hzX).1 0 (by simpa using hr.le)).2.2
      rwa [(hasFDerivAt_nearby_zero hN.contDiffOn (hu.fibre_ne_zero z hzX)).fderiv] at h4
    refine ⟨_, hasDerivAt_of_nearby_eq hN.contDiffOn hJs (hu.fibre_ne_zero z hzX) hi ?_ h1 h2⟩
    have h5 : Tendsto (fun s => K * relDist ((γ (t + s)).toComplex z) (D.map z)) (𝓝 0) (𝓝 0) := by
      have h6 : ContinuousAt (fun s => K * relDist ((γ (t + s)).toComplex z) (D.map z)) 0 := by
        have := h1.continuousAt
        unfold relDist
        fun_prop
      simpa [ContinuousAt, h3, relDist] using h6
    refine squeeze_zero_norm' ?_ h5
    filter_upwards [hfs, h2] with s hs h7
    have h8 := ((hchart' hzX).2.1 ((f s).1 z) 0 ((hs.1.norm_le z hzX).trans (min_le_right _ _))
      (by simpa using hr.le)).1
    rwa [sub_zero, nearby_zero, h7] at h8
  choose! a ha using hval
  have hdef : ∀ z ∈ upperHalf \ D.marks, defect N J D.marks D.map z = 0 := fun z hz => by
    rw [defect, lowTerm_zero hN.contDiffOn (hu.fibre_ne_zero z hz)]
    have h1 (y : Phase) : turn J (D.map z) Complex.I (scale D.marks z • y) =
        scale D.marks z • J (D.map z) y := by simp [turn]
    rw [h1, ← smul_add, hcurve z hz, smul_zero, _root_.map_zero]
  obtain ⟨ξ, p, h1, h2, h3, h4, hp, hξ⟩ := hvel D.target hf.mem D.marks D.closedPiece.punctures _
    D.map mo D.form hf.isAdmissible hf.isInvertible hu hκw hmot
    (contDiff_part_discMotion hD.radius_pos (inv_pos.2 hD.radius_pos))
    (fun b hb => Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, Complex.ofReal_im b⟩,
      Complex.ofReal_re b⟩) hf.norm_part_le
    hf.eLpNorm_part_le hdef (fun s => (f s).1) (fun s => (f s).2)
    (fun j => (D.form j).sum fun z ℓ => ℓ (a j z)) (hfs.mono fun s hs => { hs.1 with
      norm_le := fun z hz => (hs.1.norm_le z hz).trans (min_le_left _ _)
      norm_part_le := fun z => (hs.1.norm_part_le z).trans (min_le_left _ _) })
    (fun j => by simp [hf0, Finsupp.sum]) (hasDerivAt_pi.2 fun j => HasDerivAt.fun_sum fun z hz =>
      (D.form j z).hasFDerivAt.comp_hasDerivAt 0 (ha j z hz))
  refine ⟨ξ, p, h1, h2, h3, h4, fun z => ?_⟩
  obtain ⟨G, hG, hG1, hG2⟩ := hγ.exists_hasFDerivAt z
  have h5 : HasDerivAt (fun s => nearby N J (D.map z) ((f s).1 z))
      (complexFrame J (D.map z) (ξ z)) 0 :=
    (hasFDerivAt_nearby_zero hN.contDiffOn (hu.fibre_ne_zero _
      (hmem' z z.im_pos))).comp_hasDerivAt_of_eq (0 : ℝ) (hξ z z.im_pos) (by simp [hf0])
  have h6 : HasDerivAt (fun s => mo.map (f s).2 z) (∑ j, p j • Sum.elim
      (endField D.point D.radius) (fun _ y => (1 - bump 0 D.radius⁻¹ y) • y) j (z : ℂ)) 0 :=
    (HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 hp j).smul_const _).const_add _
  have h7 := hG.comp_hasDerivAt_of_eq (f := fun s : ℝ => (t + s, mo.map (f s).2 z)) 0
    (((hasDerivAt_id (0 : ℝ)).const_add t).prodMk h6) (by simp [hf0, hmot.map_zero])
  have h8 := h5.unique (h7.congr_of_eventuallyEq (hfs.mono fun s hs => hs.2 z z.im_pos))
  have h9 : (γ t).toComplex =ᶠ[𝓝 (z : ℂ)] D.map := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with y hy
    exact ((γ t).toComplex_coe ⟨y, hy⟩).trans (ht _)
  rw [h8, ← hG1, ← h9.fderiv_eq, ← hG2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

end KnotContact.Gluing

end

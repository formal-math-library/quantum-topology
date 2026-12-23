/-
Two systems of orientations agree over discs that are constant on the circle.
-/
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.PlaneFrames
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Ratio
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Juxtaposition
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SplicedSpheres

/-!
# Discs that are constant on the circle

A disc that is constant on the circle is the constant disc with a sphere spliced in.  Where the two
subsets have gradings by a complex volume form, the complex frames of the constant disc extend
along the sphere.  So two systems of orientations have over this disc the ratio of the constant
one, which is one.

## Main results

* `SeidelSmith.IsStraightPair.hasSignRatio_const`: constant discs.
* `SeidelSmith.IsStraightPair.hasSignRatio_one`: discs that are constant on the circle.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open SeidelSmith.StripIndex (IsEndBasis IsPhasedPair IsStripGauge fderiv_coordChange_mem
  isUnit_fderiv_coordChange)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The constant disc. -/
theorem isWhitneyDisk_const {x : X} (hx : x ∈ Tα ∩ Tβ) :
    IsWhitneyDisk Tα Tβ x x (ContinuousMap.const (closedBall (0 : ℂ) 1) x) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩

/-- An isomorphism that carries the real vectors to tangent vectors of a flattened subset carries
them onto its tangent space. -/
theorem image_realVectors_eq {T : Set X} (hT : GLUB.IsFlattened (d := d) T) {z : X} (hz : z ∈ T)
    {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A)
    (h : ∀ v ∈ realVectors d, A v ∈ tangentVectors T z) :
    A '' realVectors d = tangentVectors T z := by
  obtain ⟨χ, hχ, hzχ, hχT⟩ := hT z hz
  obtain ⟨-, hu⟩ := isUnit_fderiv_coordChange hχ hzχ
  have hD : ∀ v ∈ tangentVectors T z, fderiv ℝ ((chartAt (Fin d → ℂ) z).symm ≫ₕ χ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) v ∈ realVectors d := fun v hv => by
    have h1 := fderiv_coordChange_mem hχ hχT (mem_extChartAt_source z) hzχ hv
    rwa [chartDeriv_self] at h1
  set D := fderiv ℝ ((chartAt (Fin d → ℂ) z).symm ≫ₕ χ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)
  refine Subset.antisymm (image_subset_iff.2 h) fun v hv => ?_
  have h2 := inverse_mem_realVectors (hu.mul hA) (fun w hw => hD _ (h w hw)) (hD v hv)
  refine ⟨_, h2, ?_⟩
  have h3 := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu.mul hA)) (D v)
  exact (ContinuousLinearMap.isUnit_iff_bijective.1 hu).1 h3

/-- The edges in a rotated basis of a common point. -/
theorem IsStraightPair.image_endBasis (h : IsStraightPair (d := d) Tα Tβ) {x : X}
    (hx : x ∈ Tα ∩ Tβ) {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : Fin d → ℝ}
    (hB : IsEndBasis Tα Tβ x B a) :
    (B * TR.endRotation a 1) '' realVectors d = tangentVectors Tα x ∧
      (B * TR.endRotation a 0) '' realVectors d = tangentVectors Tβ x := by
  have h0 : TR.endRotation a 0 = 1 := ContinuousLinearMap.ext fun v => funext fun k => by simp
  rw [h0, mul_one]
  exact ⟨image_realVectors_eq h.flattened_fst hx.1 (hB.isUnit.mul (isUnit_endRotation a 1)) hB.fst,
    image_realVectors_eq h.flattened_snd hx.2 hB.isUnit hB.snd⟩

/-- A representative of the constant disc, in a rotated basis. -/
theorem IsStraightPair.isOver_const (h : IsStraightPair (d := d) Tα Tβ) {x : X}
    (hx : x ∈ Tα ∩ Tβ) {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : Fin d → ℝ}
    (hB : IsEndBasis Tα Tβ x B a) :
    (frameRep (fun _ => x) (fun q => B * TR.endRotation a q.1) fun _ => diagI a).IsOver
      (Quot.mk _ ⟨_, isWhitneyDisk_const hx⟩ : WhitneyClass Tα Tβ x x) := by
  have hend (σ : ℤˣ) : (frameRep (fun _ => x) (fun q => B * TR.endRotation a q.1)
      fun _ => diagI a).HasEnd x σ :=
    hasEnd_frameRep (R := 0) hB.isUnit (chartDeriv_self _) (fun q _ _ => ⟨rfl, rfl⟩)
      (EndLimit.const _ σ)
  exact isOver_frameRep (fun q => ⟨hB.isUnit.mul (isUnit_endRotation _ _),
      hB.commute.mul_left (commute_endRotation _ _)⟩) contMDiff_const
    (fun q z _ => (contDiff_const.mul
      (contDiff_const.mul ((TR.contDiff_endRotation a).comp contDiff_fst))).contDiffAt)
    contDiffOn_const ⟨_, isWhitneyDisk_const hx, rfl, fun q _ => by simp [diskExtension]⟩
    (fun _ => h.image_endBasis hx hB) (hend _) (hend _)

section Const

variable [T2Space X] {x : ↥(Tα ∩ Tβ)}
  {o o' : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ}

/-- Over a constant disc two systems agree. -/
theorem IsStraightPair.hasSignRatio_const (h : IsStraightPair (d := d) Tα Tβ)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) :
    HasSignRatio (x := x) (y := x) o o' (Quot.mk _ ⟨_, isWhitneyDisk_const x.2⟩) 1 := by
  set φ : WhitneyClass Tα Tβ (x : X) x := Quot.mk _ ⟨_, isWhitneyDisk_const x.2⟩
  obtain ⟨ε, hε⟩ := h.exists_sign_ratio hα hβ hI hJ o o' φ
  have h1 : juxtapose φ φ = φ :=
    congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun p => ite_self _))
  have h2 := h.hasSignRatio_juxtapose hα hβ hI hJ hε hε
  rwa [h1, Int.units_mul_self] at h2

end Const

section Boxed

variable [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [NeZero d]
  {ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : X → ℝ}

/-- Over a disc that is constant on the circle there is a representative with complex frames that
has a sphere spliced in and is constant outside it. -/
theorem IsStraightPair.exists_isSpliced (h : IsStraightPair (d := d) Tα Tβ)
    (hν : IsPhasedPair ν Tα Tβ gα gβ) {x : X} (hx : x ∈ Tα ∩ Tβ)
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : Fin d → ℝ} (hB : IsEndBasis Tα Tβ x B a)
    {w : C(closedBall (0 : ℂ) 1, X)} (hw : IsWhitneyDisk Tα Tβ x x w)
    (hwx : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) :
    ∃ r : StripRep d X, r.IsOver (Quot.mk _ ⟨w, hw⟩ : WhitneyClass Tα Tβ x x) ∧
      (∀ q, Commute (r.frame q) (Gauge.mulI d)) ∧
      ∃ (S : C(OnePoint ℂ, X)) (c : ℝ × ℝ) (ρ : ℝ), StripRep.IsSpliced (fun _ => x) r.map S c ρ ∧
        ∀ q, ρ ≤ StripRep.distFrom c q → r.map q = x ∧ r.frame q = B * TR.endRotation a q.1 := by
  obtain ⟨v, hv, hvx, u', hu', hclass, hmap⟩ := exists_boxMap (d := d) hw hwx
  obtain ⟨k, Ψ, hΨu, hΨs, hΨout⟩ := exists_wideBoxFrame hv hvx ⟨hB.isUnit, hB.commute⟩ a
  set m : ℝ × ℝ → X := fun q => v (scaled q)
  have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ m :=
    hv.comp (contMDiff_iff_contDiff.2 contDiff_scaled)
  have hmx : ∀ q : ℝ × ℝ, 1 ≤ |(scaled q).1| ∨ 1 ≤ |(scaled q).2| → m q = x := fun q h => hvx _ h
  obtain ⟨S, hS, -⟩ := exists_static_potential a (shiftEnd k a)
  set r : StripRep d X := frameRep m Ψ S
  -- the two ends
  have hneg : ∀ q : ℝ × ℝ, q.2 ≤ -3 → m q = x ∧ Ψ q = B * TR.endRotation a q.1 := fun q hq => by
    have h1 : (scaled q).2 ≤ -2 := by simp [scaled]; linarith
    refine ⟨hmx q (Or.inr (le_abs.2 (Or.inr (by linarith)))), ?_⟩
    rw [hΨout q (Or.inr (Or.inl h1)), turnAngle, phaseShare,
      Real.smoothTransition.zero_of_nonpos (by linarith), if_neg (by linarith)]
    simp [firstScale_one]
  have hpos : ∀ q : ℝ × ℝ, 3 ≤ q.2 → m q = x ∧ Ψ q = B * TR.endRotation (shiftEnd k a) q.1 :=
    fun q hq => by
    have h1 : 3 ≤ (scaled q).2 := by simp [scaled]; linarith
    refine ⟨hmx q (Or.inr (le_abs.2 (Or.inl (by linarith)))), ?_⟩
    rw [hΨout q (Or.inr (Or.inr h1)), turnAngle, phaseShare,
      Real.smoothTransition.one_of_one_le (by linarith), if_pos (by linarith), mul_assoc,
      ← endRotation_mul_firstScale]
    simp
  have hr : r.IsOver (Quot.mk _ ⟨w, hw⟩ : WhitneyClass Tα Tβ x x) := by
    refine isOver_frameRep hΨu hm hΨs hS.contDiffOn ⟨u', hu', hclass, hmap⟩ (fun t => ?_)
      (hasEnd_frameRep (R := 3) hB.isUnit (chartDeriv_self _)
        (fun q _ hq => hneg q (by simp at hq; linarith)) hS.endLimit_left)
      (hasEnd_frameRep (R := 3) hB.isUnit (chartDeriv_self _)
        (fun q _ hq => hpos q (by simpa using hq)) hS.endLimit_right)
    have h0 : 2 ≤ |(scaled (0, t)).1| := by norm_num [scaled]
    have h1 : 2 ≤ |(scaled (1, t)).1| := by norm_num [scaled]
    rw [hmx _ (Or.inl (one_le_two.trans h0)), hmx _ (Or.inl (one_le_two.trans h1)),
      hΨout _ (Or.inl h0), hΨout _ (Or.inl h1),
      (turn_edge k t).1, (turn_edge k t).2, firstScale_one, mul_one, mul_one]
    exact h.image_endBasis hx hB
  -- the volume form allows no turns
  have hk : k = 0 := by
    have hB' : IsEndBasis Tα Tβ x B (shiftEnd k a) :=
      ⟨hB.isUnit, hB.commute, isGeneric_shiftEnd k hB.isGeneric, hB.snd,
        fun v hv => by rw [endRotation_shiftEnd_one]; exact hB.fst v hv⟩
    have hG : IsStripGauge r x x B B a (shiftEnd k a) fun _ => 1 := by
      refine ⟨contDiffOn_const, fun _ _ => isUnit_one, fun q _ => ?_, fun _ _ _ _ => Iff.rfl,
        (EndLimit.of_fst (contDiffOn_const.mul (contDiffOn_rotation a)) _).congr (T₀ := 3)
          fun q _ hq => ?_,
        (EndLimit.of_fst (contDiffOn_const.mul (contDiffOn_rotation _)) _).congr (T₀ := 3)
          fun q _ hq => ?_⟩
      · rw [mul_one]
        exact (hΨu q).2
      · obtain ⟨e1, e2⟩ := hneg q (by simp at hq; linarith)
        show (chartDeriv x (m q) * Ψ q) * 1 = _
        rw [e1, e2, chartDeriv_self, mul_one, one_mul]
      · obtain ⟨e1, e2⟩ := hpos q (by simpa using hq)
        show (chartDeriv x (m q) * Ψ q) * 1 = _
        rw [e1, e2, chartDeriv_self, mul_one, one_mul]
    have hsum := hν.sum_sub_sum hr hG hB hB'
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (0 : Fin d) (fun i _ hi => by
      simp [shiftEnd, Fin.val_eq_zero_iff, hi]) (by simp)] at hsum
    have h2 : 2 * Real.pi * k = 0 := by simpa [shiftEnd] using hsum
    simpa [Real.pi_ne_zero] using h2
  subst hk
  -- the sphere
  have hhalf : ∀ q, StripRep.distFrom ((1 / 2 : ℝ), (0 : ℝ)) q ≤ 7 / 16 →
      q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun q h => by
    obtain ⟨z, rfl, -⟩ := exists_eq_add ((1 / 2 : ℝ), (0 : ℝ)) q
    rw [distFrom_add] at h
    have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans h)
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> simp <;> linarith
  have hball : ∀ z : ℂ, 7 / 16 / 3 ≤ ‖z‖ →
      m (((1 / 2 : ℝ), (0 : ℝ)) + Complex.equivRealProdCLM z) = x := fun z hz => by
    refine hmx _ ?_
    by_contra h
    simp [scaled, abs_mul] at h
    have := Complex.norm_le_abs_re_add_abs_im z
    linarith
  obtain ⟨Sph, hsp⟩ := exists_isSpliced_of_const hm.continuous (by norm_num) hball hhalf
  refine ⟨r, hr, fun q => (hΨu q).2, Sph, _, _, hsp, fun q h => ?_⟩
  obtain ⟨z, rfl, -⟩ := exists_eq_add ((1 / 2 : ℝ), (0 : ℝ)) q
  rw [distFrom_add] at h
  set q := ((1 / 2 : ℝ), (0 : ℝ)) + Complex.equivRealProdCLM z
  have hz := h.trans (Complex.norm_le_abs_re_add_abs_im z)
  have hbox : 2 ≤ |(scaled q).1| ∨ (scaled q).2 ≤ -2 ∨ 3 ≤ (scaled q).2 := by
    by_contra hc
    simp [q, scaled, abs_mul] at hc
    rcases abs_cases z.im with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hz <;> linarith
  refine ⟨hball z (by linarith), (hΨout q hbox).trans ?_⟩
  simp [firstScale_one]

end Boxed

/-- **Over a disc that is constant on the circle two systems agree.** -/
theorem IsStraightPair.hasSignRatio_one [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    {x : ↥(Tα ∩ Tβ)}
    {o o' : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ}
    (h : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hJ : IsTamedPath Tα Tβ J) {ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : X → ℝ}
    (hν : IsPhasedPair ν Tα Tβ gα gβ) {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyDisk Tα Tβ (x : X) x w)
    (hwx : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) :
    HasSignRatio (x := x) (y := x) o o' (Quot.mk _ ⟨w, hw⟩) 1 := by
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X) := hJ.complex.1
  have h₀ := h.hasSignRatio_const hα hβ hI hJ (x := x) (o := o) (o' := o')
  rcases eq_or_ne d 0 with rfl | hd
  · have := ChartedSpace.discreteTopology (Fin 0 → ℂ) X
    have hconst : w = ContinuousMap.const _ (x : X) := ContinuousMap.ext fun z =>
      ((Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected).constant
        w.continuous).trans (hwx ⟨1, by simp⟩ (by simp))
    subst hconst
    exact h₀
  have : NeZero d := ⟨hd⟩
  obtain ⟨B, a, hB⟩ := h.exists_isEndBasis hJ x.2
  obtain ⟨r, hr, hc, S, c, ρ, hS, hout⟩ := h.exists_isSpliced hν x.2 hB hw hwx
  obtain ⟨ε, hε⟩ := h.exists_sign_ratio hα hβ hI hJ o o' (Quot.mk _ ⟨w, hw⟩)
  exact (h.ratio_eq_of_isSpliced hI hJ (h.isOver_const x.2 hB) hr
    (fun q _ => hB.commute.mul_left (commute_endRotation a q.1)) (fun q _ => hc q) hS
    (fun q _ hq => hout q hq) h₀ hε) ▸ hε

end SeidelSmith

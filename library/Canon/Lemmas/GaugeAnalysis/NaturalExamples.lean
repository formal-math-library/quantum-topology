/-
The sets on which the reduced and the unreduced singular instanton complexes are formed.
-/
import Canon.InstantonFloer.Natural
import Canon.Lemmas.InstantonFloer.HopfBall
import Canon.Lemmas.InstantonFloer.MeridianDisk
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.Stereographic

/-!
# The meridian, the Hopf link and the arc

The complexes of the reduced and of the unreduced singular instanton homology of a link `K` in the
3-sphere are formed on the complements of `K♮` and of `K♯` with their arcs.  These lemmas compute
these sets and show the features of the construction of Kronheimer and Mrowka: the arc of `K♮`
joins the component of the basepoint to the meridian, which does not meet `K`; the Hopf link and
the arc of `K♯` lie in a ball that misses `K` and form one connected set; the two circles in
a ball, a circle and its meridian, are linked once in the 3-sphere.

## Main results

* `GaugeAnalysis.NaturalExamples.singularSet_meridianDisk`, `singularSet_hopfBall`: the two sets.
* `GaugeAnalysis.NaturalExamples.isConnected_meridianDisk`: the arc joins `K` to the meridian.
* `GaugeAnalysis.NaturalExamples.exists_hopfBall_split`: the Hopf link is split from `K` by the ball.
* `GaugeAnalysis.NaturalExamples.exists_hopfBall_linked`: linking number one.
* `GaugeAnalysis.NaturalExamples.unitField_eq_of_pos_smul`: the field of length one on a positive ray.
-/

open scoped Manifold ContDiff Quaternion
open Metric Set SingularInstanton

noncomputable section

namespace GaugeAnalysis.NaturalExamples

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n}
  {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- The points of the unit circle and of the segment from the centre to `1`. -/
theorem norm_le_one_of_mem {w : ℂ}
    (h : w ∈ sphere (0 : ℂ) 1 ∪ Complex.ofReal '' Icc (0 : ℝ) 1) : ‖w‖ ≤ 1 := by
  rcases h with h | ⟨s, hs, rfl⟩
  · exact (mem_sphere_zero_iff_norm.1 h).le
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2

/-- The boundary of a meridian disk is the image of the unit circle. -/
theorem range_circle (D : MeridianDisk K i t v) : range (D.circle 0) = D '' sphere (0 : ℂ) 1 := by
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff w).1 (mem_sphere_zero_iff_norm.1 hw)
    exact ⟨θ, rfl⟩

/-- **The singular set of `K♮`**: the link, the boundary of the disk and its radius. -/
theorem singularSet_meridianDisk (D : MeridianDisk K i t v) :
    D.arcLink.singularSet = (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion x) ''
      (K.carrier ∪ D '' (sphere (0 : ℂ) 1 ∪ Complex.ofReal '' Icc (0 : ℝ) 1)) := by
  ext q
  constructor
  · rintro (⟨j, θ, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · refine ⟨_, Or.inr ?_, rfl⟩
        rw [MeridianDisk.arcLink_link_last]
        exact image_mono subset_union_left (range_circle D ▸ mem_range_self θ)
      · exact ⟨K j θ, Or.inl (mem_iUnion.2 ⟨j, θ, rfl⟩), by rw [MeridianDisk.arcLink_link_castSucc]⟩
    · exact ⟨D (s : ℂ), Or.inr ⟨s, Or.inr ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨x, hx | ⟨w, hw | ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
    · obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hx
      exact Or.inl ⟨j.castSucc, θ, by rw [MeridianDisk.arcLink_link_castSucc]⟩
    · obtain ⟨θ, hθ⟩ : D w ∈ range (D.circle 0) := range_circle D ▸ mem_image_of_mem _ hw
      exact Or.inl ⟨Fin.last n, θ, by rw [MeridianDisk.arcLink_link_last, hθ]⟩
    · exact Or.inr ⟨s, hs, rfl⟩

/-- The meridian misses the link, and the arc meets it in the basepoint alone. -/
theorem inter_carrier_meridianDisk (D : MeridianDisk K i t v) :
    D '' (sphere (0 : ℂ) 1 ∪ Complex.ofReal '' Icc (0 : ℝ) 1) ∩ K.carrier = {K i t} ∧
      Disjoint (D '' sphere (0 : ℂ) 1) K.carrier := by
  have key : ∀ w : ℂ, ‖w‖ ≤ 1 → D w ∈ K.carrier → w = 0 := fun w hw h => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
    exact D.eq_zero_of_apply_eq hw hs.symm
  refine ⟨subset_antisymm ?_ ?_, disjoint_left.2 ?_⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, hK⟩
    rw [key w (norm_le_one_of_mem hw) hK]
    exact D.apply_zero
  · rintro _ rfl
    exact ⟨⟨0, Or.inr ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩, D.apply_zero⟩,
      mem_iUnion.2 ⟨i, t, rfl⟩⟩
  · rintro _ ⟨w, hw, rfl⟩ hK
    have h1 := mem_sphere_zero_iff_norm.1 hw
    rw [key w h1.le hK, norm_zero] at h1
    exact one_ne_zero h1.symm

/-- The unit circle with the segment from its centre to `1` is connected. -/
theorem isConnected_circle_union_segment :
    IsConnected (sphere (0 : ℂ) 1 ∪ Complex.ofReal '' Icc (0 : ℝ) 1) := by
  refine IsConnected.union ⟨1, by simp, 1, right_mem_Icc.2 zero_le_one, by simp⟩
    (isConnected_sphere ?_ _ zero_le_one)
    ((isConnected_Icc zero_le_one).image _ Complex.continuous_ofReal.continuousOn)
  rw [Complex.rank_real_complex]
  norm_num

/-- **The arc joins `K` to the meridian**: the component of the basepoint, the meridian and the
arc form one connected set, although the component and the meridian are disjoint. -/
theorem isConnected_meridianDisk (D : MeridianDisk K i t v) :
    IsConnected (range (K i) ∪ D '' (sphere (0 : ℂ) 1 ∪ Complex.ofReal '' Icc (0 : ℝ) 1)) ∧
      Disjoint (range (K i)) (D '' sphere (0 : ℂ) 1) := by
  refine ⟨IsConnected.union ⟨K i t, mem_range_self t, 0, Or.inr ⟨0, by simp, by simp⟩,
      D.apply_zero⟩ (isConnected_range (K.contMDiff i).continuous)
    (isConnected_circle_union_segment.image _ D.contMDiff.continuous.continuousOn), ?_⟩
  exact ((inter_carrier_meridianDisk D).2.mono_right (subset_iUnion _ i)).symm

/-- **The singular set of `K♯`**: the link and, in the ball, the two standard circles and the
segment between them. -/
theorem singularSet_hopfBall (B : HopfBall K) :
    B.arcLink.singularSet = (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion x) ''
      (K.carrier ∪ B ''
      (range ballCircle ∪ ballDisk '' (sphere (0 : ℂ) 1 ∪ Complex.ofReal '' Icc (0 : ℝ) 1))) := by
  have hc : B.link.carrier = K.carrier ∪ B '' range ballCircle := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hx
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [HopfBall.link_last]
        exact Or.inr ⟨_, mem_range_self θ, rfl⟩
      · rw [HopfBall.link_castSucc]
        exact Or.inl (mem_iUnion.2 ⟨j, θ, rfl⟩)
    · rintro (hx | ⟨_, ⟨θ, rfl⟩, rfl⟩)
      · obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨j.castSucc, θ, by rw [HopfBall.link_castSucc]⟩
      · exact mem_iUnion.2 ⟨Fin.last n, θ, by rw [HopfBall.link_last]; rfl⟩
  show B.meridianDisk.arcLink.singularSet = _
  rw [singularSet_meridianDisk, hc, union_assoc]
  congr 2
  rw [image_union B, image_image]
  rfl

/-- **The Hopf link of `K♯` is split from `K`**: the two circles and the arc lie in the ball,
which misses `K`, and they form a connected set; the two circles do not meet. -/
theorem exists_hopfBall_split (B : HopfBall K) :
    ∃ H : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), H ⊆ B '' closedBall 0 1 ∧ IsConnected H ∧
      Disjoint (B '' closedBall 0 1) K.carrier ∧
      Disjoint (range (B.unknot 0)) (range (B.meridianDisk.circle 0)) ∧
      B.arcLink.singularSet =
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion x) '' (K.carrier ∪ H) := by
  refine ⟨_, ?_, ?_, disjoint_left.2 ?_, disjoint_left.2 ?_, singularSet_hopfBall B⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨p, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rcases hp with ⟨θ, rfl⟩ | ⟨w, hw, rfl⟩
    · exact norm_ballCircle θ
    · exact norm_ballDisk (norm_le_one_of_mem hw)
  · refine IsConnected.image ?_ _ B.contMDiff.continuous.continuousOn
    refine IsConnected.union ⟨ballCircle 0, mem_range_self 0, 0, Or.inr ⟨0, by simp, by simp⟩,
      ballDisk_zero⟩ (isConnected_range contDiff_ballCircle.continuous) ?_
    exact isConnected_circle_union_segment.image _ contDiff_ballDisk.continuous.continuousOn
  · rintro _ ⟨p, hp, rfl⟩ hK
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hK
    exact B.apply_ne (mem_closedBall_zero_iff.1 hp) j s hs.symm
  · rintro _ ⟨θ, rfl⟩ ⟨φ, hφ⟩
    exact B.meridianDisk.apply_ne_circle (Fin.last n) θ φ
      (by rw [HopfBall.link_last]; exact hφ.symm)

/-- A ball away from the empty link of the 3-sphere in which the two circles of `∅♯` have linking
number one: the circle and its meridian are not split. -/
theorem exists_hopfBall_linked :
    ∃ B : HopfBall (Knot.trivialLink 0).toSphere,
      B.arcLink.link.sphereLinkingNumber 0 1 = 1 := by
  let I₀ : HopfBall (Knot.trivialLink 0) :=
    { toFun := id
      contMDiff' := contMDiff_id
      mfderiv_injective' := fun p _ => by rw [mfderiv_id]; exact Function.injective_id
      injOn' := injOn_id _
      apply_ne' := fun _ _ j => j.elim0 }
  let q : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 4 : ℝ) (by norm_num))
  have hlink : I₀.arcLink.link = (Knot.hopfLink.reorient ![false, true]).mapEquiv q := by
    refine Knot.Link.ext fun j θ => ?_
    fin_cases j
    · show I₀.arcLink.link (Fin.last 0).castSucc θ = (1 / 4 : ℝ) • Knot.hopfCurve 0 θ
      rw [HopfBall.arcLink_link_castSucc_last]
      show ballCircle θ = _
      ext k
      fin_cases k <;> simp [ballCircle, Knot.hopfCurve] <;> ring
    · show I₀.arcLink.link (Fin.last 1) θ = (1 / 4 : ℝ) • Knot.hopfCurve 1 (-θ)
      rw [HopfBall.arcLink_link_last]
      show ballDisk _ = _
      rw [ballDisk_exp]
      ext k
      fin_cases k <;> simp [Knot.hopfCurve] <;> ring
  have hdet : 0 < ((q : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))).det := by
    have e : ((q : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (1 / 4 : ℝ) • LinearMap.id := LinearMap.ext fun p => rfl
    rw [ContinuousLinearMap.det, e, LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  refine ⟨I₀.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective, ?_⟩
  have hmap := congrArg ArcLink.link (HopfBall.arcLink_map I₀ Knot.stereoInv
    Knot.contMDiff_stereoInv Knot.stereoInv_injective Knot.mfderiv_stereoInv_injective)
  refine (congrArg (fun L => Knot.Link.sphereLinkingNumber L 0 1) hmap).trans ?_
  refine (Knot.Link.sphereLinkingNumber_toSphere I₀.arcLink.link 0 1).trans ?_
  rw [
    (hlink ▸ Knot.Link.isotopic_mapEquiv_of_det_pos _ q hdet :
      I₀.arcLink.link.IsotopicB (Knot.hopfLink.reorient ![false, true])).linkingNumber_eq,
    Knot.Link.linkingNumber_reorient_of_ne _ (by decide),
    Knot.Link.linkingNumber_hopfLink (by decide), neg_neg]

section UnitField

variable (G : Gram) (v v' : Fin 3 → ℍ[ℝ] → ℝ) (x : ℍ[ℝ])

/-- The field divided by its length is the one positive multiple of the field of length one: any
field `v'` that at `x` is a positive multiple of `v` and has length one there is that field. -/
theorem unitField_eq_of_pos_smul {c : ℝ} (hc : 0 < c) (h : ∀ a, v a x = c * v' a x)
    (h1 : ∑ b, ∑ e, G x b e * v' b x * v' e x = 1) (a : Fin 3) :
    unitField G v a x = v' a x := by
  have e : ∑ b, ∑ e, G x b e * v b x * v e x = c ^ 2 := by
    calc ∑ b, ∑ e, G x b e * v b x * v e x
        = ∑ b, ∑ e, c ^ 2 * (G x b e * v' b x * v' e x) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by rw [h b, h e]; ring
      _ = c ^ 2 := by simp only [← Finset.mul_sum, h1, mul_one]
  unfold unitField
  rw [e, Real.sqrt_sq hc.le, h a, mul_div_cancel_left₀ _ hc.ne']

end UnitField

end GaugeAnalysis.NaturalExamples

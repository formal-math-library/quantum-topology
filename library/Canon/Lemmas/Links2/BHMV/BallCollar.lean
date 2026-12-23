import Canon.Export.TQFT.StandardStateSpace
import Canon.Lemmas.Links2.BHMV.Contraction
import Canon.Lemmas.Links2.Collar.Heights
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.WRT.SphereSplitting

/-!
# A collar of the boundary of the standard ball

The standard handlebody of genus zero is an open round cylinder, which is diffeomorphic to space.
The spheres about the origin of space give a collar of its boundary, parametrised by the 2-sphere.

## Main results

* `Published2.BHMV.ballDiffeomorph`: the cylinder as a copy of space.
* `Published2.BHMV.exists_isBoundaryCollar_ball`: a collar of the boundary of the ball.
* `Published2.BHMV.exists_ofLink_map_eq`: a trivial knot in a collar of a boundary sphere.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.BHMV

open Export Skein Collar

/-- The points of the standard handlebody of genus zero. -/
theorem mem_standardHandlebodies_zero {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ standardHandlebodies [0] ↔ 0 < 4 - (p 0 ^ 2 + p 1 ^ 2) ∧ 0 < 1 - (2 * p 2 - 1) ^ 2 := by
  rw [mem_standardHandlebodies_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
    subst hk0
    have h0 := hk (.inl 0)
    have h1 := hk (.inl 1)
    have h2 := hk (.inl 2)
    simp only [wall, List.get_eq_getElem, List.getElem_cons_zero, Nat.cast_zero] at h0 h1 h2
    constructor
    · linarith
    · nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨0, Nat.one_pos⟩, ?_⟩
    have h3 : |2 * p 2 - 1| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (by linarith)
    obtain ⟨h4, h5⟩ := abs_lt.1 h3
    rintro (i | j)
    · fin_cases i <;> simp [wall] <;> linarith
    · exact j.elim0

/-- Space shrunk onto the standard handlebody of genus zero. -/
private def toBall (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * q 0 / √(1 + (q 0 ^ 2 + q 1 ^ 2)), 2 * q 1 / √(1 + (q 0 ^ 2 + q 1 ^ 2)),
    (1 + q 2 / √(1 + q 2 ^ 2)) / 2]

/-- The inverse of `toBall`. -/
private def ofBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 / √(4 - (p 0 ^ 2 + p 1 ^ 2)), p 1 / √(4 - (p 0 ^ 2 + p 1 ^ 2)),
    (2 * p 2 - 1) / √(1 - (2 * p 2 - 1) ^ 2)]

private theorem toBall_zero (q : EuclideanSpace ℝ (Fin 3)) :
    toBall q 0 = 2 * q 0 / √(1 + (q 0 ^ 2 + q 1 ^ 2)) := rfl

private theorem toBall_one (q : EuclideanSpace ℝ (Fin 3)) :
    toBall q 1 = 2 * q 1 / √(1 + (q 0 ^ 2 + q 1 ^ 2)) := rfl

private theorem toBall_two (q : EuclideanSpace ℝ (Fin 3)) :
    toBall q 2 = (1 + q 2 / √(1 + q 2 ^ 2)) / 2 := rfl

private theorem four_sub_toBall (q : EuclideanSpace ℝ (Fin 3)) :
    4 - (toBall q 0 ^ 2 + toBall q 1 ^ 2) = (2 / √(1 + (q 0 ^ 2 + q 1 ^ 2))) ^ 2 := by
  have h : (0 : ℝ) < 1 + (q 0 ^ 2 + q 1 ^ 2) := by positivity
  rw [toBall_zero, toBall_one, div_pow, div_pow, div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

private theorem one_sub_toBall (q : EuclideanSpace ℝ (Fin 3)) :
    1 - (2 * toBall q 2 - 1) ^ 2 = (1 / √(1 + q 2 ^ 2)) ^ 2 := by
  have h : (0 : ℝ) < 1 + q 2 ^ 2 := by positivity
  have h1 : 2 * toBall q 2 - 1 = q 2 / √(1 + q 2 ^ 2) := by
    rw [toBall_two]
    ring
  rw [h1, div_pow, div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

private theorem toBall_mem (q : EuclideanSpace ℝ (Fin 3)) : toBall q ∈ standardHandlebodies [0] := by
  rw [mem_standardHandlebodies_zero, four_sub_toBall, one_sub_toBall]
  constructor <;> positivity

private theorem ofBall_toBall (q : EuclideanSpace ℝ (Fin 3)) : ofBall (toBall q) = q := by
  have h : (0 : ℝ) < √(1 + (q 0 ^ 2 + q 1 ^ 2)) := Real.sqrt_pos.2 (by positivity)
  have h' : (0 : ℝ) < √(1 + q 2 ^ 2) := Real.sqrt_pos.2 (by positivity)
  ext i
  fin_cases i
  · show toBall q 0 / √(4 - (toBall q 0 ^ 2 + toBall q 1 ^ 2)) = q 0
    rw [four_sub_toBall, Real.sqrt_sq (by positivity), toBall_zero]
    field_simp
  · show toBall q 1 / √(4 - (toBall q 0 ^ 2 + toBall q 1 ^ 2)) = q 1
    rw [four_sub_toBall, Real.sqrt_sq (by positivity), toBall_one]
    field_simp
  · show (2 * toBall q 2 - 1) / √(1 - (2 * toBall q 2 - 1) ^ 2) = q 2
    rw [one_sub_toBall, Real.sqrt_sq (by positivity), toBall_two]
    field_simp
    ring

private theorem toBall_ofBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandlebodies [0]) :
    toBall (ofBall p) = p := by
  obtain ⟨h1, h2⟩ := mem_standardHandlebodies_zero.1 hp
  have h3 : 1 + ((p 0 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 +
      (p 1 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2) = (2 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 := by
    rw [div_pow, div_pow, div_pow, Real.sq_sqrt h1.le]
    field_simp
    ring
  have h4 : 1 + ((2 * p 2 - 1) / √(1 - (2 * p 2 - 1) ^ 2)) ^ 2 =
      (1 / √(1 - (2 * p 2 - 1) ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt h2.le]
    field_simp
    ring
  have h5 := Real.sqrt_pos.2 h1
  have h6 := Real.sqrt_pos.2 h2
  ext i
  fin_cases i
  · show 2 * (p 0 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) / √(1 + ((p 0 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 +
      (p 1 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2)) = p 0
    rw [h3, Real.sqrt_sq (by positivity)]
    field_simp
  · show 2 * (p 1 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) / √(1 + ((p 0 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 +
      (p 1 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2)) = p 1
    rw [h3, Real.sqrt_sq (by positivity)]
    field_simp
  · show (1 + (2 * p 2 - 1) / √(1 - (2 * p 2 - 1) ^ 2) /
      √(1 + ((2 * p 2 - 1) / √(1 - (2 * p 2 - 1) ^ 2)) ^ 2)) / 2 = p 2
    rw [h4, Real.sqrt_sq (by positivity)]
    field_simp
    ring

private theorem contDiff_toBall : ContDiff ℝ ∞ toBall := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hr : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => √(1 + (q 0 ^ 2 + q 1 ^ 2)) :=
    (contDiff_const.add (((hc 0).pow 2).add ((hc 1).pow 2))).sqrt fun q => by positivity
  have hs : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => √(1 + q 2 ^ 2) :=
    (contDiff_const.add ((hc 2).pow 2)).sqrt fun q => by positivity
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul (hc 0)).div hr fun q => by positivity
  · exact (contDiff_const.mul (hc 1)).div hr fun q => by positivity
  · exact (contDiff_const.add ((hc 2).div hs fun q => by positivity)).div_const _

private theorem contDiffOn_ofBall :
    ContDiffOn ℝ ∞ ofBall (standardHandlebodies [0] : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hc : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p i)
      (standardHandlebodies [0] : Set (EuclideanSpace ℝ (Fin 3))) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffOn
  have hr : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => √(4 - (p 0 ^ 2 + p 1 ^ 2)))
      (standardHandlebodies [0] : Set (EuclideanSpace ℝ (Fin 3))) :=
    (contDiffOn_const.sub (((hc 0).pow 2).add ((hc 1).pow 2))).sqrt fun p hp =>
      (mem_standardHandlebodies_zero.1 hp).1.ne'
  have h2 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => 2 * p 2 - 1)
      (standardHandlebodies [0] : Set (EuclideanSpace ℝ (Fin 3))) :=
    (contDiffOn_const.mul (hc 2)).sub contDiffOn_const
  have hs : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => √(1 - (2 * p 2 - 1) ^ 2))
      (standardHandlebodies [0] : Set (EuclideanSpace ℝ (Fin 3))) :=
    (contDiffOn_const.sub (h2.pow 2)).sqrt fun p hp => (mem_standardHandlebodies_zero.1 hp).2.ne'
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hc 0).div hr fun p hp => (Real.sqrt_pos.2 (mem_standardHandlebodies_zero.1 hp).1).ne'
  · exact (hc 1).div hr fun p hp => (Real.sqrt_pos.2 (mem_standardHandlebodies_zero.1 hp).1).ne'
  · exact h2.div hs fun p hp => (Real.sqrt_pos.2 (mem_standardHandlebodies_zero.1 hp).2).ne'

/-- The standard handlebody of genus zero as a copy of space. -/
def ballDiffeomorph :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ standardHandlebodies [0] where
  toFun q := ⟨toBall q, toBall_mem q⟩
  invFun p := ofBall p
  left_inv := ofBall_toBall
  right_inv p := Subtype.ext (toBall_ofBall p.2)
  contMDiff_toFun := Manifold.contMDiff_opens_iff.2 contDiff_toBall.contMDiff
  contMDiff_invFun := fun p => by
    have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ofBall (p : EuclideanSpace ℝ (Fin 3)) :=
      (contDiffOn_ofBall.contDiffAt ((standardHandlebodies [0]).isOpen.mem_nhds p.2)).contMDiffAt
    exact h.comp p contMDiff_subtype_val.contMDiffAt

/-- The parts of polar coordinates over sets of heights. -/
private theorem image_polar {S : Set ℝ} :
    WRT.Hemisphere.polar '' {p | p.2 ∈ S} = {q | q ≠ 0 ∧ Real.log ‖q‖ ∈ S} := by
  have v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨WRT.Hemisphere.polar_ne_zero p, ?_⟩
    rwa [WRT.Hemisphere.norm_polar, Real.log_exp]
  · rintro ⟨hq, hS⟩
    exact ⟨(WRT.Hemisphere.polarDiffeomorph v).invFun q, hS,
      (WRT.Hemisphere.polarDiffeomorph v).right_inv' hq⟩

/-- **A collar of the boundary of the ball.**  For one of the orientations of the 2-sphere, the
spheres about the origin of space give a collar of the boundary of the standard handlebody of genus
zero. -/
theorem exists_isBoundaryCollar_ball :
    ∃ (oF : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → standardHandlebodies [0]),
      IsBoundaryCollar oF (standardHandlebodiesOrientation [0]) e := by
  set e := ballDiffeomorph ∘ WRT.Hemisphere.polar with he
  have hloc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (WRT.Hemisphere.isLocalDiffeomorph_polar p)
      (ballDiffeomorph.isLocalDiffeomorph _)
  have hinj : Injective e := ballDiffeomorph.injective.comp WRT.Hemisphere.injective_polar
  have hcl : IsClosed (e '' {p | 0 ≤ p.2}) := by
    rw [he, image_comp]
    refine ballDiffeomorph.toHomeomorph.isClosedMap _ ?_
    have : WRT.Hemisphere.polar '' {p | 0 ≤ p.2} = {q | 1 ≤ ‖q‖} := by
      refine (image_polar (S := Ici 0)).trans (Set.ext fun q => ?_)
      rw [mem_ofPred_eq, mem_ofPred_eq, mem_Ici]
      refine ⟨fun h => (Real.log_nonneg_iff (norm_pos_iff.2 h.1)).1 h.2, fun h => ?_⟩
      exact ⟨norm_pos_iff.1 (one_pos.trans_le h), Real.log_nonneg h⟩
    rw [this]
    exact isClosed_le continuous_const continuous_norm
  have hK : IsCompact (e '' {p | 0 < p.2})ᶜ := by
    have h1 : (e '' {p | 0 < p.2})ᶜ = ballDiffeomorph '' Metric.closedBall 0 1 := by
      rw [he, image_comp]
      refine (image_compl_eq ballDiffeomorph.bijective).symm.trans (congrArg _ ?_)
      refine (congrArg _ (image_polar (S := Ioi 0))).trans (Set.ext fun q => ?_)
      rw [mem_compl_iff, mem_ofPred_eq, mem_Ioi, mem_closedBall_zero_iff, not_and, not_lt]
      refine ⟨fun h => ?_, fun h _ => Real.log_nonpos (norm_nonneg q) h⟩
      by_contra hq
      rw [not_le] at hq
      exact (Real.log_pos hq).not_ge (h (norm_pos_iff.1 (one_pos.trans hq)))
    rw [h1]
    exact (isCompact_closedBall 0 1).image ballDiffeomorph.continuous
  have hf := hloc.contMDiff.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)
  have hf' : ∀ x, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x) :=
    fun x => (hloc.mfderivToContinuousLinearEquiv (by norm_num) x).bijective
  have := WRT.Hemisphere.preconnectedSpace_prod
  rcases Manifold.Orientation.eq_or_eq_neg (thickenedOrientation (Manifold.sphereOrientation 2))
    ((standardHandlebodiesOrientation [0]).comap e hf hf') with h | h
  · exact ⟨Manifold.sphereOrientation 2, e, ⟨hloc, hinj,
      (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 h, hcl⟩, hK⟩
  · refine ⟨-Manifold.sphereOrientation 2, e, ⟨hloc, hinj,
      (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 ?_, hcl⟩, hK⟩
    exact (Manifold.Orientation.neg_prod _ Manifold3.realLine).trans
      ((congrArg _ h).trans (Manifold.Orientation.neg_neg _))

/-- A trivial framed knot in a collar of a boundary sphere has the vector `-A² - A⁻²` times that of
the handlebodies. -/
theorem exists_ofLink_map_eq {genera : List ℕ}
    {oF : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → standardHandlebodies genera}
    (h : IsCollarOfEnd oF (standardHandlebodiesOrientation genera) e) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ),
      StandardStateSpace.ofLink R A (L.map e) =
        -((A : R) * A + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • StandardStateSpace.ofLink R A ∅ := by
  obtain ⟨L, hL⟩ := exists_isTrivialUnion (thickenedOrientation oF) (by simp) ∅
    (x := (⟨EuclideanSpace.single 0 1, by simp⟩, 0)) BoundarylessManifold.isInteriorPoint
  refine ⟨L, ?_⟩
  have h1 := congrArg (SkeinModule.map (thickenedOrientation oF)
    (standardHandlebodiesOrientation genera) R A e) (SkeinModule.mk_trivialUnion _ R A hL)
  rw [map_neg, map_smul, SkeinModule.map_mk h.1.contMDiff h.2.1 h.2.2.1,
    SkeinModule.map_mk h.1.contMDiff h.2.1 h.2.2.1, FramedLink.map_empty] at h1
  refine (congrArg (StandardStateSpace.radical genera R A).mkQ h1).trans ?_
  rw [map_neg, map_smul, neg_smul]
  rfl

end Published2.BHMV

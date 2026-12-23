/-
Orientations of finitary smooth manifolds and of their disjoint unions in the two parts of the library.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Basic
import Canon.Lemmas.Manifold.BallChart
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Orientations given by signs, and their disjoint unions

An orientation `SmoothMfld.Orientation M` is a sign at each point, measured against the preferred
chart; an orientation `Canon.ManifoldOrientation` is an orientation of each tangent space.  The two
are in bijection: the sign is `1` where the tangent orientation, read in the preferred chart, is the
standard one.  The bijection carries the orientation of a disjoint union to the orientation of the
disjoint union.

## Main results

* `signEquiv`: the two types of orientations of a manifold are in bijection.
* `signEquiv_sum`: the bijection respects disjoint unions.
-/

open scoped Manifold Topology ContDiff
open Module Filter

noncomputable section

namespace Published3.Links.OrientationSum

variable {n : ℕ}

/-- The orientations of the vector space `ℝⁿ`. -/
abbrev FrameClass (n : ℕ) : Type :=
  _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))

open Classical in
/-- The sign of an orientation of `ℝⁿ` against the standard one. -/
def frameSign (a : FrameClass n) : SignType :=
  if a = Canon.euclideanOrientation n then 1 else -1

/-- An orientation of `ℝⁿ` is the standard one or its opposite. -/
theorem eq_or_eq_neg_euclideanOrientation (a : FrameClass n) :
    a = Canon.euclideanOrientation n ∨ a = -Canon.euclideanOrientation n :=
  a.eq_or_eq_neg _ (by simp)

/-- The standard orientation has sign `1`. -/
theorem frameSign_euclideanOrientation : frameSign (Canon.euclideanOrientation n) = 1 :=
  if_pos rfl

/-- The opposite of the standard orientation has sign `-1`. -/
theorem frameSign_neg_euclideanOrientation : frameSign (-Canon.euclideanOrientation n) = -1 :=
  if_neg fun h => Module.Ray.ne_neg_self (Canon.euclideanOrientation n) h.symm

/-- The sign of an orientation is not zero. -/
theorem frameSign_ne_zero (a : FrameClass n) : frameSign a ≠ 0 := by
  rcases eq_or_eq_neg_euclideanOrientation a with rfl | rfl
  · rw [frameSign_euclideanOrientation]; decide
  · rw [frameSign_neg_euclideanOrientation]; decide

/-- An orientation of `ℝⁿ` is determined by its sign. -/
theorem frameSign_injective : Function.Injective (frameSign (n := n)) := by
  intro a b h
  rcases eq_or_eq_neg_euclideanOrientation a with rfl | rfl <;>
    rcases eq_or_eq_neg_euclideanOrientation b with rfl | rfl <;>
    simp [frameSign_euclideanOrientation, frameSign_neg_euclideanOrientation] at h ⊢

/-- Each non-zero sign is that of an orientation. -/
theorem exists_frameSign_eq {s : SignType} (hs : s ≠ 0) : ∃ a : FrameClass n, frameSign a = s := by
  cases s
  · exact absurd rfl hs
  · exact ⟨_, frameSign_neg_euclideanOrientation⟩
  · exact ⟨_, frameSign_euclideanOrientation⟩

/-- A linear map carries one orientation of `ℝⁿ` to another exactly when their signs differ by the
sign of its determinant. -/
theorem preservesOrientation_iff_frameSign
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (a b : FrameClass n) :
    Canon.PreservesOrientation A.toLinearMap a b ↔
      frameSign b = frameSign a * SignType.sign A.det := by
  have hneg : Canon.PreservesOrientation A.toLinearMap (Canon.euclideanOrientation n)
      (-Canon.euclideanOrientation n) ↔ A.det < 0 := by
    constructor
    · intro h
      refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) ?_
      · exact ((Canon.preservesOrientation_self_iff_det_pos _ _).2 h').not_neg h
      · exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ h.bijective)).ne_zero
    · intro h
      have hb : Function.Bijective A.toLinearMap :=
        (LinearMap.equivOfDetNeZero A.toLinearMap h.ne).bijective
      exact (Canon.preservesOrientation_or_neg hb _ _).resolve_left fun h' =>
        h.not_gt ((Canon.preservesOrientation_self_iff_det_pos _ _).1 h')
  have hpos : Canon.PreservesOrientation A.toLinearMap (Canon.euclideanOrientation n)
      (Canon.euclideanOrientation n) ↔ 0 < A.det :=
    Canon.preservesOrientation_self_iff_det_pos _ _
  rcases eq_or_eq_neg_euclideanOrientation a with rfl | rfl <;>
    rcases eq_or_eq_neg_euclideanOrientation b with rfl | rfl
  · rw [hpos, frameSign_euclideanOrientation, one_mul, eq_comm, sign_eq_one_iff]
  · rw [hneg, frameSign_euclideanOrientation, frameSign_neg_euclideanOrientation, one_mul,
      eq_comm, sign_eq_neg_one_iff]
  · have h : Canon.PreservesOrientation A.toLinearMap (-Canon.euclideanOrientation n)
        (Canon.euclideanOrientation n) ↔ A.det < 0 := by
      refine Iff.trans ?_ hneg
      refine Iff.trans ?_ Canon.preservesOrientation_neg_iff
      exact iff_of_eq (congrArg _ (neg_neg (Canon.euclideanOrientation n)).symm)
    rw [h, frameSign_euclideanOrientation, frameSign_neg_euclideanOrientation, neg_one_mul,
      eq_comm, neg_eq_iff_eq_neg, sign_eq_neg_one_iff]
  · rw [Canon.preservesOrientation_neg_iff, hpos, frameSign_neg_euclideanOrientation, neg_one_mul,
      neg_inj, eq_comm, sign_eq_one_iff]

/-- A map between smooth manifolds preserves given tangent orientations at a point exactly when
their signs against the preferred charts differ by the Jacobian sign of the map. -/
theorem preservesOrientation_differential_iff {M N : SmoothMfld n} (f : M.carrier → N.carrier)
    (x : M.carrier) (a b : FrameClass n) :
    Canon.PreservesOrientation (Canon.differential (𝓡 n) (𝓡 n) f x).toLinearMap a b ↔
      frameSign b = frameSign a * SmoothMfld.jacobianSign f x :=
  preservesOrientation_iff_frameSign _ a b

/-- The Jacobian sign of an embedding is not zero. -/
theorem jacobianSign_ne_zero {M N : SmoothMfld n} (f : M ⟶ N) (x : M.carrier) :
    SmoothMfld.jacobianSign f x ≠ 0 := by
  have hu := (LinearEquiv.isUnit_det'
    (f.2.2.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv).ne_zero
  refine sign_ne_zero.2 fun h => hu ?_
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L.det)
    (f.2.2.mfderivToContinuousLinearEquiv_coe (by simp) x)).trans h

/-- Multiplying twice by a non-zero sign changes nothing. -/
theorem sign_mul_mul_self {s : SignType} (hs : s ≠ 0) (a : SignType) : a * s * s = a := by
  revert a s
  decide

/-- The differential of an embedding is bijective. -/
theorem bijective_differential {M N : SmoothMfld n} (f : M ⟶ N) (x : M.carrier) :
    Function.Bijective (Canon.differential (𝓡 n) (𝓡 n) f x) :=
  (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
    Function.Bijective L) (f.2.2.mfderivToContinuousLinearEquiv_coe (by simp) x)).mp
    (f.2.2.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- The orientation by signs of a smooth manifold with oriented tangent spaces. -/
def toSign {M : SmoothMfld n} (o : Canon.ManifoldOrientation (𝓡 n) M.carrier) :
    SmoothMfld.Orientation M where
  sign x := frameSign (o.orient x)
  sign_ne_zero x := frameSign_ne_zero _
  isLocallyConstant φ := by
    let p := o.comap φ (φ.2.2.contMDiff.of_le (by simp)) (bijective_differential φ)
    have hp (y : EuclideanSpace ℝ (Fin n)) : frameSign (o.orient (φ y)) *
        SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) φ y = frameSign (p.orient y) := by
      rw [(preservesOrientation_differential_iff (M := SmoothMfld.euclidean n) φ y _ _).1
        (o.isOrientationPreserving_comap φ _ _ y)]
      exact sign_mul_mul_self (jacobianSign_ne_zero φ y) _
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    filter_upwards [p.eventually_preserves y] with z hz
    refine (hp z).trans (Eq.trans ?_ (hp y).symm)
    have h := (preservesOrientation_iff_frameSign _ _ _).1 hz
    have ht : tangentCoordChange (𝓡 n) z y z = ContinuousLinearMap.id ℝ _ := by
      ext v
      simp
    rw [ht, show (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = 1 from
      LinearMap.det_id, sign_one, mul_one] at h
    exact h.symm

/-- The tangent orientations of a smooth manifold oriented by signs. -/
def ofSign {M : SmoothMfld n} (o : SmoothMfld.Orientation M) :
    Canon.ManifoldOrientation (𝓡 n) M.carrier where
  orient x := Classical.choose (exists_frameSign_eq (n := n) (o.sign_ne_zero x))
  eventually_preserves x₀ := by
    obtain ⟨i, hi, hinj, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin n)) x₀
    have hopen : Topology.IsOpenEmbedding i :=
      .of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj hi.isOpenMap
    let φ : SmoothMfld.euclidean n ⟶ M := SmoothMfld.homMk i hopen hi
    obtain ⟨a, ha⟩ := exists_frameSign_eq (n := n)
      (mul_ne_zero (o.sign_ne_zero (i 0)) (jacobianSign_ne_zero φ 0))
    refine (Canon.ManifoldOrientation.ofVectorSpace a).eventually_preserves_of_map (f := i) _
      (hi.contMDiff.of_le (by simp)).contMDiffAt (hopen.isOpenMap.nhds_le 0)
      (Eventually.of_forall fun y => ?_)
    refine (preservesOrientation_differential_iff (M := SmoothMfld.euclidean n) i y _ _).2 ?_
    rw [Classical.choose_spec (exists_frameSign_eq (n := n) (o.sign_ne_zero (i y)))]
    refine Eq.trans ?_ (congrArg (· * SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) i y)
      (((o.isLocallyConstant φ).apply_eq_of_preconnectedSpace y 0).trans ha.symm))
    exact (sign_mul_mul_self (jacobianSign_ne_zero φ y) _).symm

/-- An orientation by signs is determined by its signs. -/
theorem signOrientation_ext {M : SmoothMfld n} {o o' : SmoothMfld.Orientation M}
    (h : ∀ x, o.sign x = o'.sign x) : o = o' := by
  have h' : o.sign = o'.sign := funext h
  cases o
  cases o'
  cases h'
  rfl

/-- The orientations of the tangent spaces of a finitary smooth manifold correspond to the
orientations by signs: the sign at a point is `1` when the tangent orientation, read in the
preferred chart there, is the standard one. -/
def signEquiv (M : SmoothMfld n) :
    Canon.ManifoldOrientation (𝓡 n) M.carrier ≃ SmoothMfld.Orientation M where
  toFun := toSign
  invFun := ofSign
  left_inv o := Canon.ManifoldOrientation.ext (funext fun x => frameSign_injective
    (Classical.choose_spec (exists_frameSign_eq (n := n) ((toSign o).sign_ne_zero x))))
  right_inv o := signOrientation_ext fun x =>
    Classical.choose_spec (exists_frameSign_eq (n := n) (o.sign_ne_zero x))

/-- The sign of an orientation at a point is that of the tangent orientation there. -/
@[simp] theorem signEquiv_sign (M : SmoothMfld n)
    (o : Canon.ManifoldOrientation (𝓡 n) M.carrier) (x : M.carrier) :
    (signEquiv M o).sign x = frameSign (o.orient x) := rfl

/-- A map preserves tangent orientations exactly when the signs at the two ends differ by its
Jacobian sign. -/
theorem isOrientationPreserving_iff_signEquiv {M N : SmoothMfld n} (f : M.carrier → N.carrier)
    (o : Canon.ManifoldOrientation (𝓡 n) M.carrier)
    (o' : Canon.ManifoldOrientation (𝓡 n) N.carrier) :
    Canon.IsOrientationPreserving o o' f ↔ ∀ x, (signEquiv N o').sign (f x) =
      (signEquiv M o).sign x * SmoothMfld.jacobianSign f x :=
  forall_congr' fun _ => preservesOrientation_differential_iff f _ _ _

/-- **Disjoint unions.**  The orientation `SmoothMfld.Orientation.sum` of a disjoint union is
`Canon.ManifoldOrientation.sum` of the corresponding tangent orientations. -/
theorem signEquiv_sum {M N : SmoothMfld n} (o : Canon.ManifoldOrientation (𝓡 n) M.carrier)
    (o' : Canon.ManifoldOrientation (𝓡 n) N.carrier) :
    signEquiv (M.sum N) (o.sum o') = (signEquiv M o).sum (signEquiv N o') :=
  signOrientation_ext fun x => by cases x <;> rfl

end Published3.Links.OrientationSum

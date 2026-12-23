/-
Positive meridian disks and the oriented link `K ⊔ L`.
-/
import Canon.InstantonFloer.OrientedMeridian
import Canon.Knot.LinkingNumber
import Canon.Lemmas.InstantonFloer.MeridianFrame
import Canon.Lemmas.InstantonFloer.UnknotDisk
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Positive meridian disks

A meridian disk `D` of a link is positive for an orientation of the 3-manifold exactly when the
basis formed by its frame is positive (`Canon.Lemmas.InstantonFloer.MeridianFrame`).

## Main results

* `SingularInstanton.MeridianDisk.isPositive_iff`: positivity in terms of the basis of the frame.
* `SingularInstanton.MeridianDisk.isPositive_conj_iff`: exactly one of a disk and its mirror
  image is positive.
* `SingularInstanton.MeridianDisk.isPositive_neg_iff`: reversing the orientation of the manifold
  exchanges positive and non-positive disks.
* `SingularInstanton.MeridianDisk.isPositive_euclidean_iff`: in `ℝ³` with its standard orientation
  a disk is positive exactly when the determinant of its frame is.
* `SingularInstanton.MeridianDisk.isPositive_map_iff`: an embedding that preserves orientation at
  the basepoint carries positive disks to positive disks.
* `SingularInstanton.MeridianDisk.orientedArcLink_conj`,
  `SingularInstanton.MeridianDisk.orientedArcLink_map`: the oriented link `K ⊔ L` is the same for
  a disk and its mirror image, and commutes with such embeddings.
* `SingularInstanton.not_isPositive_unknotDisk`,
  `SingularInstanton.unknotDisk_conj_arcLink_link`: the flat meridian disk of the unknot is not
  positive, and the link of its mirror image is the Hopf link with its second circle reversed.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace SingularInstanton

namespace MeridianDisk

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- The mirror image of the mirror image of a meridian disk is the disk. -/
@[simp] theorem conj_conj (D : MeridianDisk K i t v) : D.conj.conj = D :=
  ext fun w => by
    show D (starRingEnd ℂ (starRingEnd ℂ w)) = D w
    rw [Complex.conj_conj]

/-- The boundary circle of the mirror image of a meridian disk is the boundary circle of the disk
run through in the opposite direction. -/
theorem conj_circle_apply (D : MeridianDisk K i t v) (j : Fin 1) (θ : ℝ) :
    D.conj.circle j θ = D.circle j (-θ) := by
  show D (starRingEnd ℂ (Complex.exp (θ * Complex.I))) =
    D (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))
  rw [← Complex.exp_conj]
  congr 2
  simp

/-- The frame of the mirror image of a meridian disk: the second vector changes sign. -/
theorem frame_conj (D : MeridianDisk K i t v) :
    D.conj.frame = ![D.frame 0, -D.frame 1, D.frame 2] := by
  have h0 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.conj 0 (1 : ℂ) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 (1 : ℂ) := by
    refine (D.mfderiv_comp_conj_apply 0 1 (map_zero _)).trans ?_
    rw [map_one]
  have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.conj 0 Complex.I =
      -mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 Complex.I := by
    refine (D.mfderiv_comp_conj_apply 0 Complex.I (map_zero _)).trans ?_
    rw [Complex.conj_I]
    exact map_neg (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) Complex.I
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · rfl

/-- The basis formed by the frame of the mirror image of a meridian disk has the opposite
orientation. -/
theorem orientation_frameBasis_conj (D : MeridianDisk K i t v) :
    D.conj.frameBasis.orientation = -D.frameBasis.orientation := by
  have e : D.conj.frameBasis = D.frameBasis.unitsSMul
      (Function.update 1 (Fin.cast finrank_euclideanSpace_fin.symm 1) (-1)) := by
    refine Basis.eq_of_apply_eq fun j => ?_
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, j = Fin.cast finrank_euclideanSpace_fin.symm k :=
      ⟨Fin.cast finrank_euclideanSpace_fin j, by simp⟩
    rw [Basis.unitsSMul_apply, frameBasis_apply, frameBasis_apply, frame_conj,
      Function.update_apply]
    fin_cases k <;> simp [Fin.ext_iff]
  rw [e, Basis.orientation_neg_single]

variable [IsManifold (𝓡 3) 1 M]

/-- A meridian disk is positive exactly when the basis formed by its frame is positive. -/
theorem isPositive_iff (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v) :
    D.IsPositive o ↔ D.frameBasis.orientation = o.toFun (K i t) :=
  D.exists_basis_frame_iff (o.toFun (K i t))

/-- Exactly one of a meridian disk and its mirror image is positive. -/
theorem isPositive_conj_iff (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v) :
    D.conj.IsPositive o ↔ ¬ D.IsPositive o := by
  rw [isPositive_iff, isPositive_iff, orientation_frameBasis_conj]
  exact orientation_neg_eq_iff_ne (V := EuclideanSpace ℝ (Fin 3)) _ _ (Fintype.card_fin _)

/-- Reversing the orientation of the 3-manifold exchanges the positive and the non-positive
meridian disks. -/
theorem isPositive_neg_iff (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v) :
    D.IsPositive (-o) ↔ ¬ D.IsPositive o := by
  rw [isPositive_iff, isPositive_iff]
  exact D.orientation_frameBasis_eq_neg_iff (o.toFun (K i t))

/-- The oriented link `K ⊔ L` of a positive meridian disk is the link of the disk. -/
theorem orientedArcLink_of_isPositive {o : Manifold.Orientation (𝓡 3) M}
    {D : MeridianDisk K i t v} (h : D.IsPositive o) : D.orientedArcLink o = D.arcLink :=
  if_pos h

/-- The oriented link `K ⊔ L` of a meridian disk that is not positive is the link of its mirror
image. -/
theorem orientedArcLink_of_not_isPositive {o : Manifold.Orientation (𝓡 3) M}
    {D : MeridianDisk K i t v} (h : ¬ D.IsPositive o) : D.orientedArcLink o = D.conj.arcLink :=
  if_neg h

/-- The oriented link `K ⊔ L` is the same for a meridian disk and for its mirror image. -/
theorem orientedArcLink_conj (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v) :
    D.conj.orientedArcLink o = D.orientedArcLink o := by
  by_cases h : D.IsPositive o
  · rw [orientedArcLink_of_isPositive h,
      orientedArcLink_of_not_isPositive (fun h' => (isPositive_conj_iff o D).1 h' h), conj_conj]
  · rw [orientedArcLink_of_not_isPositive h,
      orientedArcLink_of_isPositive ((isPositive_conj_iff o D).2 h)]

/-- For the reversed orientation of the 3-manifold, the oriented link `K ⊔ L` is that of the
mirror image of the disk. -/
theorem orientedArcLink_neg (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v) :
    D.orientedArcLink (-o) = D.conj.orientedArcLink (-o) ∧
      (D.IsPositive o → D.orientedArcLink (-o) = D.conj.arcLink) ∧
        (¬ D.IsPositive o → D.orientedArcLink (-o) = D.arcLink) :=
  ⟨(orientedArcLink_conj (-o) D).symm,
    fun h => orientedArcLink_of_not_isPositive fun h' => (isPositive_neg_iff o D).1 h' h,
    fun h => orientedArcLink_of_isPositive ((isPositive_neg_iff o D).2 h)⟩

end General

section Euclidean

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n} {t : ℝ}
  {v : TangentSpace (𝓡 3) (K i t)}

/-- In `ℝ³` with its standard orientation a meridian disk is positive exactly when the
determinant of its frame with respect to the standard basis is positive. -/
theorem isPositive_euclidean_iff (D : MeridianDisk K i t v) :
    D.IsPositive (Manifold.Orientation.euclidean 3) ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det D.frame :=
  (isPositive_iff _ D).trans D.orientation_frameBasis_eq_euclidean_iff

end Euclidean

section Map

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ}
  {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- The mirror image of the image of a meridian disk under an embedding is the image of the
mirror image. -/
theorem conj_map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (D : MeridianDisk K i t v) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    (D.map f hf hinj hd).conj = D.conj.map f hf hinj hd :=
  rfl

variable [IsManifold (𝓡 3) 1 M] [IsManifold (𝓡 3) 1 M']

/-- An embedding of oriented 3-manifolds that preserves orientation at the basepoint carries
positive meridian disks to positive meridian disks, and no others. -/
theorem isPositive_map_iff [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
    (D : MeridianDisk K i t v) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (ho : o.PreservesAt o' f (K i t)) :
    (D.map f hf hinj hd).IsPositive o' ↔ D.IsPositive o :=
  (isPositive_iff o' (D.map f hf hinj hd)).trans
    ((D.orientation_frameBasis_map_iff f hf hinj hd ho).trans (isPositive_iff o D).symm)

/-- The oriented link `K ⊔ L` commutes with embeddings of oriented 3-manifolds that preserve
orientation at the basepoint. -/
theorem orientedArcLink_map [IsManifold (𝓡 3) ∞ M'] [T2Space M'] {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) M'} (D : MeridianDisk K i t v) (f : M → M')
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (ho : o.PreservesAt o' f (K i t)) :
    (D.map f hf hinj hd).orientedArcLink o' = (D.orientedArcLink o).map f hf hinj hd := by
  by_cases h : D.IsPositive o
  · rw [orientedArcLink_of_isPositive h,
      orientedArcLink_of_isPositive ((isPositive_map_iff D f hf hinj hd ho).2 h), arcLink_map]
  · rw [orientedArcLink_of_not_isPositive h,
      orientedArcLink_of_not_isPositive (fun h' => h ((isPositive_map_iff D f hf hinj hd ho).1 h')),
      conj_map, arcLink_map]

end Map

end MeridianDisk

/-! ### The flat meridian disk of the unknot -/

/-- The flat meridian disk of the unknot is not positive for the standard orientation of `ℝ³`:
its frame `(1, 0, 0), (0, 0, 1), (0, 1, 0)` has determinant `-1`. -/
theorem not_isPositive_unknotDisk :
    ¬ unknotDisk.IsPositive (Manifold.Orientation.euclidean 3) := by
  rw [MeridianDisk.isPositive_euclidean_iff, det_frame_unknotDisk]
  norm_num

/-- The link `K ⊔ L` of the mirror image of the flat meridian disk of the unknot is the Hopf
link with its second circle reversed. -/
theorem unknotDisk_conj_arcLink_link :
    unknotDisk.conj.arcLink.link = Knot.hopfLink.reorient ![false, true] := by
  refine Knot.Link.ext fun j θ => ?_
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [MeridianDisk.arcLink_link_last, MeridianDisk.conj_circle_apply]
    show unknotDisk.arcLink.link (Fin.last 1) (-θ) = Knot.hopfLink (Fin.last 1) (-θ)
    rw [unknotDisk_arcLink_link]
  · rw [MeridianDisk.arcLink_link_castSucc]
    fin_cases j'
    show Knot.unknotCurve θ = Knot.hopfCurve 0 θ
    rw [Knot.hopfCurve_zero]

/-- The oriented link `K ⊔ L` of the flat meridian disk of the unknot, for the standard
orientation of `ℝ³`, is the Hopf link with its second circle reversed. -/
theorem unknotDisk_orientedArcLink_link :
    (unknotDisk.orientedArcLink (Manifold.Orientation.euclidean 3)).link =
      Knot.hopfLink.reorient ![false, true] := by
  rw [MeridianDisk.orientedArcLink_of_not_isPositive not_isPositive_unknotDisk,
    unknotDisk_conj_arcLink_link]

/-- Reversing the second circle of the Hopf link gives a link whose two circles have linking
number `1`. -/
theorem linkingNumber_reorient_hopfLink_last :
    (Knot.hopfLink.reorient ![false, true]).linkingNumber 0 1 = 1 := by
  rw [Knot.Link.linkingNumber_reorient_of_ne _ (by decide),
    Knot.Link.linkingNumber_hopfLink (by decide), neg_neg]

end SingularInstanton

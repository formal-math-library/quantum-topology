/-
The frame of a meridian disk of a link at the basepoint, and its orientation.
-/
import Canon.InstantonFloer.Meridian
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.InstantonFloer.MeridianDisk

/-!
# The frame of a meridian disk

The frame of a meridian disk `D` of a link `K` is the triple formed by the velocities of `D` at
its centre in the directions `1` and `i` and the velocity of `K` at the basepoint.  It is a basis
of the tangent space of the 3-manifold at the basepoint.

## Main results

* `SingularInstanton.orientation_neg_eq_iff_ne`, `SingularInstanton.orientation_map_eq_iff`,
  `SingularInstanton.orientation_eq_euclidean_iff_det_pos`: orientations of a real vector space.
* `SingularInstanton.MeridianDisk.frame`, `SingularInstanton.MeridianDisk.frameBasis`: the frame
  and the basis that it forms.
* `SingularInstanton.MeridianDisk.exists_basis_frame_iff`: a basis with the vectors of the frame
  and a given orientation exists exactly when the basis of the frame has that orientation.
* `SingularInstanton.MeridianDisk.orientation_frameBasis_eq_euclidean_iff`: in `ℝ³` the basis of
  the frame has the standard orientation exactly when the determinant of the frame is positive.
* `SingularInstanton.MeridianDisk.frame_map`: the frame of the image of a disk under an embedding.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace SingularInstanton

/-! ### Orientations of a real vector space -/

section LinearAlgebra

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {ι : Type*} [Fintype ι]

/-- Of two opposite orientations of a finite-dimensional real vector space, exactly one is a
given orientation. -/
theorem orientation_neg_eq_iff_ne [FiniteDimensional ℝ V] (x y : Orientation ℝ V ι)
    (h : Fintype.card ι = finrank ℝ V) : -x = y ↔ ¬ x = y := by
  constructor
  · intro h1 h2
    rw [h2] at h1
    exact Module.Ray.ne_neg_self _ h1.symm
  · intro h1
    rcases Orientation.eq_or_eq_neg y x h with h2 | h2
    · exact absurd h2.symm h1
    · exact h2.symm

/-- A linear equivalence that carries the orientation `x` to the orientation `y` carries the
bases with orientation `x`, and no others, to bases with orientation `y`. -/
theorem orientation_map_eq_iff {N : ℕ} (b : Basis (Fin N) ℝ V) (A : V ≃ₗ[ℝ] W)
    (x : Orientation ℝ V (Fin N)) (y : Orientation ℝ W (Fin N)) (h : N = N)
    (hxy : Orientation.reindex ℝ W (finCongr h) (Orientation.map (Fin N) A x) = y) :
    (b.map A).orientation = y ↔ b.orientation = x := by
  have e : Orientation.map (Fin N) A x = y := by
    simpa using hxy
  rw [Basis.orientation_map, ← e]
  exact (Orientation.map (Fin N) A).injective.eq_iff

/-- A basis of `ℝ³` with vectors `u 0, u 1, u 2` has the standard orientation exactly when the
determinant of `u` with respect to the standard basis is positive. -/
theorem orientation_eq_euclidean_iff_det_pos
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hu : ∀ j, b j = u (Fin.cast finrank_euclideanSpace_fin j)) :
    b.orientation = (Manifold.Orientation.euclidean 3).toFun x ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det u := by
  have h : (Manifold.Orientation.euclidean 3).toFun x =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation := by
    rw [Basis.orientation_reindex]
    rfl
  rw [h, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  have e : (⇑b ∘ ⇑(finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) = u := by
    funext j
    rw [Function.comp_apply, hu]
    rfl
  rw [e]

/-- The determinant of three vectors of `ℝ³` with respect to the standard basis, in
coordinates. -/
theorem det_basisFun_three (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det u =
      u 0 0 * u 1 1 * u 2 2 - u 0 0 * u 2 1 * u 1 2 - u 1 0 * u 0 1 * u 2 2 +
        u 1 0 * u 2 1 * u 0 2 + u 2 0 * u 0 1 * u 1 2 - u 2 0 * u 1 1 * u 0 2 := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]

/-- Three vectors `u 0, u 1, u 2` of `ℝ³` are the vectors of a basis with the standard
orientation exactly when their determinant with respect to the standard basis is positive. -/
theorem exists_basis_orientation_eq_euclidean_iff (x : EuclideanSpace ℝ (Fin 3))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)),
      b.orientation = (Manifold.Orientation.euclidean 3).toFun x ∧
        ∀ j, b j = u (Fin.cast finrank_euclideanSpace_fin j)) ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det u := by
  constructor
  · rintro ⟨b, hb, hj⟩
    exact (orientation_eq_euclidean_iff_det_pos b x u hj).1 hb
  · intro hdet
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).2
      (IsUnit.mk0 _ hdet.ne')
    have hj : ∀ j, ((Basis.mk hli hsp.ge).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) j =
        u (Fin.cast finrank_euclideanSpace_fin j) := by
      intro j
      rw [Basis.reindex_apply, Basis.coe_mk]
      rfl
    exact ⟨_, (orientation_eq_euclidean_iff_det_pos _ x u hj).2 hdet, hj⟩

/-- Three vectors `u 0, u 1, u 2` of `ℝ³` are the vectors of a basis with the orientation opposite
to the standard one exactly when their determinant with respect to the standard basis is
negative. -/
theorem exists_basis_orientation_eq_neg_euclidean_iff (x : EuclideanSpace ℝ (Fin 3))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)),
      b.orientation = -(Manifold.Orientation.euclidean 3).toFun x ∧
        ∀ j, b j = u (Fin.cast finrank_euclideanSpace_fin j)) ↔
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det u < 0 := by
  have hc : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 3)) := Fintype.card_fin _
  constructor
  · rintro ⟨b, hb, hj⟩
    have h1 : ¬ 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det u := by
      intro hpos
      have h2 := (orientation_eq_euclidean_iff_det_pos b x u hj).2 hpos
      rw [hb] at h2
      exact Module.Ray.ne_neg_self _ h2.symm
    have h3 : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det u ≠ 0 := by
      have e : u = ⇑(b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))) := by
        funext k
        rw [Basis.reindex_apply, hj]
        rfl
      rw [e]
      exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det _).ne_zero
    exact lt_of_le_of_ne (not_lt.1 h1) h3
  · intro hdet
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).2
      (IsUnit.mk0 _ hdet.ne)
    have hj : ∀ j, ((Basis.mk hli hsp.ge).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) j =
        u (Fin.cast finrank_euclideanSpace_fin j) := by
      intro j
      rw [Basis.reindex_apply, Basis.coe_mk]
      rfl
    refine ⟨_, ?_, hj⟩
    rcases Orientation.eq_or_eq_neg (((Basis.mk hli hsp.ge).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation)
      ((Manifold.Orientation.euclidean 3).toFun x) hc with h1 | h1
    · exact absurd ((orientation_eq_euclidean_iff_det_pos _ x u hj).1 h1) (not_lt.2 hdet.le)
    · exact h1

end LinearAlgebra

namespace MeridianDisk

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- Two meridian disks with the same points are equal. -/
theorem ext {D D' : MeridianDisk K i t v} (h : ∀ w, D w = D' w) : D = D' := by
  cases D
  cases D'
  congr
  exact funext h

/-- The frame of a meridian disk: the velocities of the disk at its centre in the directions `1`
and `i`, followed by the velocity of the link at the basepoint. -/
def frame (D : MeridianDisk K i t v) : Fin 3 → TangentSpace (𝓡 3) (K i t) :=
  ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 Complex.I,
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)]

/-- The vectors of the frame of a meridian disk are linearly independent. -/
theorem linearIndependent_frame (D : MeridianDisk K i t v) : LinearIndependent ℝ D.frame :=
  Knot.Link.linearIndependent_apply_one_apply_I (F := EuclideanSpace ℝ (Fin 3))
    (φ := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0) (D.mfderiv_injective (w := 0) (by simp))
    (fun w => D.mfderiv_ne w)

/-- The basis of the tangent space at the basepoint formed by the frame of a meridian disk. -/
def frameBasis (D : MeridianDisk K i t v) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (K i t)) :=
  basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) (V := EuclideanSpace ℝ (Fin 3))
    (fun j => D.frame (Fin.cast finrank_euclideanSpace_fin j))
    (D.linearIndependent_frame.comp _ (Fin.cast_injective _)) (by simp)

/-- The vectors of the basis formed by the frame of a meridian disk. -/
theorem frameBasis_apply (D : MeridianDisk K i t v)
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
    D.frameBasis j = D.frame (Fin.cast finrank_euclideanSpace_fin j) :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (K := ℝ)
    (V := EuclideanSpace ℝ (Fin 3)) _ _ _) j

/-- A basis of the tangent space at the basepoint with the vectors of the frame of a meridian
disk and a given orientation exists exactly when the basis formed by the frame has that
orientation. -/
theorem exists_basis_frame_iff (D : MeridianDisk K i t v)
    (x : Orientation ℝ (TangentSpace (𝓡 3) (K i t))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (K i t)),
      b.orientation = x ∧ ∀ j, b j = D.frame (Fin.cast finrank_euclideanSpace_fin j)) ↔
      D.frameBasis.orientation = x := by
  constructor
  · rintro ⟨b, hb, hj⟩
    have e : b = D.frameBasis := Basis.eq_of_apply_eq fun j => by
      rw [hj, frameBasis_apply]
    rw [← e]
    exact hb
  · intro h
    exact ⟨D.frameBasis, h, fun j => D.frameBasis_apply j⟩

/-- The basis formed by the frame of a meridian disk has a given orientation or its opposite,
and not both. -/
theorem orientation_frameBasis_eq_neg_iff (D : MeridianDisk K i t v)
    (x : Orientation ℝ (TangentSpace (𝓡 3) (K i t))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    D.frameBasis.orientation = -x ↔ ¬ D.frameBasis.orientation = x :=
  (neg_eq_iff_eq_neg (a := D.frameBasis.orientation) (b := x)).symm.trans
    (orientation_neg_eq_iff_ne (V := EuclideanSpace ℝ (Fin 3)) _ _ (Fintype.card_fin _))

end General

section Euclidean

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n} {t : ℝ}
  {v : TangentSpace (𝓡 3) (K i t)}

/-- In `ℝ³` the basis formed by the frame of a meridian disk has the standard orientation
exactly when the determinant of the frame with respect to the standard basis is positive. -/
theorem orientation_frameBasis_eq_euclidean_iff (D : MeridianDisk K i t v) :
    D.frameBasis.orientation = (Manifold.Orientation.euclidean 3).toFun (K i t) ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det D.frame :=
  orientation_eq_euclidean_iff_det_pos D.frameBasis (K i t) D.frame D.frameBasis_apply

/-- The frame of a meridian disk of a link in `ℝ³` in terms of derivatives in the sense of
calculus. -/
theorem frame_eq_fderiv (D : MeridianDisk K i t v) :
    D.frame = ![fderiv ℝ D 0 (1 : ℂ), fderiv ℝ D 0 Complex.I, deriv (K i) t] := by
  have h1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ D 0 :=
    mfderiv_eq_fderiv
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ) = deriv (K i) t :=
    (congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ (1 : ℝ))
      (mfderiv_eq_fderiv (f := K i) (x := t))).trans fderiv_apply_one_eq_deriv
  funext j
  fin_cases j
  · exact congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ 1) h1
  · exact congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ Complex.I) h1
  · exact h2

end Euclidean

section Map

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ}
  {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- The frame of the image of a meridian disk under an embedding is the image of the frame under
the differential of the embedding at the basepoint. -/
theorem frame_map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (D : MeridianDisk K i t v) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (j : Fin 3) :
    (D.map f hf hinj hd).frame j =
      (mfderiv (𝓡 3) (𝓡 3) f (K i t) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (D.frame j) := by
  fin_cases j
  · exact (D.mfderiv_comp_apply hf 0 1).trans
      (Knot.Link.mfderiv_apply_congr_point f D.apply_zero _)
  · exact (D.mfderiv_comp_apply hf 0 Complex.I).trans
      (Knot.Link.mfderiv_apply_congr_point f D.apply_zero _)
  · exact mfderiv_comp_link_apply_one K i t hf

variable [IsManifold (𝓡 3) 1 M] [IsManifold (𝓡 3) 1 M']

/-- Under an embedding of oriented 3-manifolds that preserves orientation at the basepoint, the
basis formed by the frame of the image of a meridian disk is positive exactly when the basis
formed by the frame of the disk is. -/
theorem orientation_frameBasis_map_iff [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) M'} (D : MeridianDisk K i t v) (f : M → M')
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (ho : o.PreservesAt o' f (K i t)) :
    (D.map f hf hinj hd).frameBasis.orientation = o'.toFun (f (K i t)) ↔
      D.frameBasis.orientation = o.toFun (K i t) := by
  obtain ⟨A, hA, hAo⟩ := ho
  have e : (D.map f hf hinj hd).frameBasis = D.frameBasis.map A := by
    refine Basis.eq_of_apply_eq fun j => ?_
    have h1 := (D.map f hf hinj hd).frameBasis_apply j
    have h2 := frame_map D f hf hinj hd (Fin.cast finrank_euclideanSpace_fin j)
    have h3 : (D.frameBasis.map A) j = A (D.frame (Fin.cast finrank_euclideanSpace_fin j)) := by
      rw [Basis.map_apply, frameBasis_apply]
    exact h1.trans (h2.trans ((hA _).symm.trans h3.symm))
  rw [e]
  exact orientation_map_eq_iff D.frameBasis A (o.toFun (K i t)) (o'.toFun (f (K i t))) _ hAo

end Map

end MeridianDisk

end SingularInstanton

/-
The change between two frames along a map of parts of two three-manifolds.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameMap
import Canon.Lemmas.Manifold.Orientation.SphereFrame

/-!
# The change of frame along a map

For frames of two three-manifolds the differential of a map of open parts, read in the frames, is
a continuous family of linear maps of `ℝ × ℂ`.  It carries the coordinates of a vector to those of
its image, and it has positive determinant where the map preserves orientations for which both
frames are positive.

## Main results

* `FloerTheory.NegativeDefinite.frameChange`: the family.
* `FloerTheory.NegativeDefinite.frameChange_frameCoord`, `continuousOn_frameChange`,
  `det_frameChange_pos`.
-/

open scoped Manifold ContDiff Topology
open Set Module Manifold FloerAnalysis.SpinClass

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preservesAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N} {f : M → N} {x : M}
    (hf : o.PreservesAt o' f x) (h : finrank ℝ E = finrank ℝ E')
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    ∃ c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (f x)), c.orientation = o'.toFun (f x) ∧
      ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i) := by
  obtain ⟨A, hA, hAo⟩ := hf
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := b
  let A₀ : E ≃ₗ[ℝ] E' := A
  have key : _root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A₀ b₀.orientation) =
        ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  refine ⟨(b₀.map A₀).reindex (finCongr A₀.finrank_eq), ?_, fun i => ?_⟩
  · refine key.symm.trans ?_
    rw [← hb] at hAo
    exact hAo
  · have h1 : ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)) (Fin.cast h i) = A₀ (b₀ i) := by
      rw [Basis.reindex_apply, Basis.map_apply]
      rfl
    exact ((hA _).symm.trans rfl).trans h1.symm

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  {e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)

/-- The vector with given coordinates, as a linear map of the coordinates. -/
def frameVectorLinear (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x) (x : N) :
    ℝ × ℂ →ₗ[ℝ] TangentSpace (𝓡 3) x :=
  (LinearMap.fst ℝ ℝ ℂ).smulRight (e 0 x) +
    (Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)).smulRight (e 1 x) +
    (Complex.imLm.comp (LinearMap.snd ℝ ℝ ℂ)).smulRight (e 2 x)

omit [IsManifold (𝓡 3) ∞ N] in
/-- Its values. -/
theorem frameVectorLinear_apply (x : N) (p : ℝ × ℂ) :
    frameVectorLinear e x p = frameVector e x p := by
  simp [frameVectorLinear, frameVector, Fin.sum_univ_three]

/-- The differential of `Ψ` read in the two frames. -/
def frameChange (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x) (Ψ : N → M) (x : N) :
    (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
  LinearMap.toContinuousLinearMap ((frameMap he' (Ψ x)).comp
    ((mfderiv (𝓡 3) (𝓡 3) Ψ x).toLinearMap.comp (frameVectorLinear e x)))

/-- It carries coordinates to coordinates. -/
theorem frameChange_frameCoord (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (Ψ : N → M) (x : N) (u : TangentSpace (𝓡 3) x) :
    frameChange he' e Ψ x (frameCoord he x u) = frameCoord he' (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x u) :=
        by
  show frameMap he' (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x (frameVectorLinear e x (frameCoord he x u))) = _
  rw [frameVectorLinear_apply, frameVector_frameCoord, frameMap_apply]

/-- It is continuous where the map is smooth. -/
theorem continuousOn_frameChange (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {U : Set N} (hU : IsOpen U) {Ψ : N → M} (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) 1 Ψ U) :
    ContinuousOn (frameChange he' e Ψ) U := by
  refine continuousOn_clm_apply.2 fun p => ?_
  have hv : ContinuousOn (fun x => (⟨x, frameVector e x p⟩ : TangentBundle (𝓡 3) N)) U :=
    continuousOn_frameVector he continuousOn_id continuousOn_const
  have ht := (hΨ.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn).comp hv fun x hx => hx
  refine ((continuous_frameMap he').comp_continuousOn ht).congr fun x hx => ?_
  show frameMap he' (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x (frameVectorLinear e x p)) =
    frameMap he' _ (mfderivWithin (𝓡 3) (𝓡 3) Ψ U x (frameVector e x p))
  rw [frameVectorLinear_apply, mfderivWithin_of_isOpen hU hx]

/-- The coordinates of `ℝ × ℂ` as a basis. -/
def coordBasis : Basis (Fin 3) ℝ (ℝ × ℂ) :=
  Basis.ofEquivFun
    { toFun := fun p => ![p.1, p.2.re, p.2.im]
      invFun := fun f => (f 0, ⟨f 1, f 2⟩)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun f => by ext i; fin_cases i <;> simp }

/-- It has positive determinant where orientations of which both frames are positive are kept. -/
theorem det_frameChange_pos (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) M} {Ψ : N → M} {x : N}
    (hpos : ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hpos' : ((he'.toBasisAt (mem_univ (Ψ x))).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o'.toFun (Ψ x))
    (h : o.PreservesAt o' Ψ x) : 0 < LinearMap.det (frameChange he' e Ψ x).toLinearMap := by
  obtain ⟨c, hc, hbc⟩ := exists_basis_of_preservesAt h rfl _ hpos
  rw [← hpos', eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex] at hc
  have hcol : ∀ j : Fin 3, frameVector e x (coordBasis j) = e j x := fun j => by
    fin_cases j <;> simp [coordBasis, frameVector, Fin.sum_univ_three, Basis.coe_ofEquivFun]
  have hdet : LinearMap.det (frameChange he' e Ψ x).toLinearMap =
      coordBasis.det fun j => frameChange he' e Ψ x (coordBasis j) := by
    have := Basis.det_comp coordBasis (frameChange he' e Ψ x).toLinearMap coordBasis
    rw [Basis.det_self, mul_one] at this
    exact this.symm
  rw [hdet]
  refine lt_of_lt_of_eq hc ?_
  rw [Basis.det_apply, Basis.det_apply]
  congr 1
  ext i j
  have hj : frameChange he' e Ψ x (coordBasis j) =
      frameMap he' (Ψ x) (c (finCongr finrank_euclideanSpace_fin.symm j)) := by
    show frameMap he' (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x (frameVectorLinear e x (coordBasis j))) = _
    rw [frameVectorLinear_apply, hcol]
    congr 1
    have := hbc (finCongr finrank_euclideanSpace_fin.symm j)
    simpa using this
  simp only [Basis.toMatrix_apply, Function.comp_apply, hj, frameMap_apply]
  fin_cases i <;> simp [coordBasis, Basis.ofEquivFun_repr_apply, frameCoord, IsLocalFrameOn.coeff]

end FloerTheory.NegativeDefinite

end

/-
The product of the line of time with a surface that carries a Heegaard diagram.
-/
import Canon.Lemmas.Links3.HeegaardDiagram.Domains
import Canon.Manifold3.MappingTorusQuotient
import Canon.Published3.Dynamics.FlowDomain

/-!
# The flow of time over a Heegaard diagram

On the product of the line of time with an oriented surface the unit vector of time is a field
without zeros, and the curves of a Heegaard diagram on the surface sweep out surfaces.  Where two of
them cross, a positive chart of the diagram gives the vectors along the curves and the four quarters
between them.

## Main results

* `Published3.Dynamics.ProductDomain.isPositiveTriple_iff`: the vectors that are positive together
  with the unit vector of time.
* `Published3.Dynamics.ProductDomain.eventually_corner`: the corner of a function at a crossing is
  its alternating sum over the quarters.
* `Published3.Dynamics.ProductDomain.exists_isPositiveTriple`: there are positive vectors along the
  two curves.
-/

open Set Filter Topology Module FloerAnalysis FloerAnalysis.CornerChart Published3.HeegaardDiagram
open Manifold3 (realLineOrientation)
open scoped Manifold

noncomputable section

namespace Published3.Dynamics.ProductDomain

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}

/-- The coordinates of the points near the centre of a positive chart have a derivative, and its
inverse carries the standard basis of the plane to a positive basis. -/
theorem exists_hasFDerivAt (ht : 0 ∈ c.target) (hp : (c.symm 0 : S) = p) (h : IsPositiveChart o c) :
    ∃ A : Plane ≃L[ℝ] Plane,
      HasFDerivAt (fun v => Complex.orthonormalBasisOneI.repr
        (c ⟨pointNear (I := 𝓡 2) (c := p) v, mem_univ _⟩)) (A : Plane →L[ℝ] Plane) 0 ∧
      Orientation.reindex ℝ Plane (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map A.symm.toLinearEquiv).orientation =
          o.toFun p ∧
      HasMFDerivAt (𝓡 2) (𝓡 2)
        (fun v => (c.symm (Complex.orthonormalBasisOneI.repr.symm v) : S)) (0 : Plane)
        (A.symm : Plane →L[ℝ] Plane) := by
  set κ := Complex.orthonormalBasisOneI.repr
  set f : Plane → S := fun v => (c.symm (κ.symm v) : S) with hf
  have hf0 : f 0 = p := by simp only [hf, map_zero, hp]
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) f 0 := Virtual.mdifferentiableAt_of_preservesAt h
  obtain ⟨B, hB, hBo⟩ := h
  let B' : Plane ≃L[ℝ] Plane := (show Plane ≃ₗ[ℝ] Plane from B).toContinuousLinearEquiv
  set x₀ : Plane := extChartAt (𝓡 2) p p with hx₀
  have h1 : HasFDerivAt (fun v => extChartAt (𝓡 2) p (f v) - x₀) (B' : Plane →L[ℝ] Plane) 0 := by
    have h2 : HasFDerivAt (fun v => extChartAt (𝓡 2) (f 0) (f v)) (B' : Plane →L[ℝ] Plane) 0 :=
      (hasFDerivAt_extChartAt hd).congr_fderiv (ContinuousLinearMap.ext fun v => (hB v).symm)
    rw [hf0] at h2
    exact h2.sub_const _
  have hnear : Continuous fun v : Plane => x₀ + v := by fun_prop
  have hpt : ContinuousAt (fun v : Plane => pointNear (I := 𝓡 2) (c := p) v) 0 := by
    refine ContinuousAt.comp_of_eq (continuousAt_extChartAt_symm p) hnear.continuousAt ?_
    simp
  have hpt0 : pointNear (I := 𝓡 2) (c := p) (0 : Plane) = p := by
    refine Eq.trans (congrArg (extChartAt (𝓡 2) p).symm (add_zero _)) ?_
    exact extChartAt_to_inv p
  have hpc : (⟨p, mem_univ _⟩ : (univ : Set S)) = c.symm 0 := Subtype.ext hp.symm
  have hsrc : (⟨p, mem_univ _⟩ : (univ : Set S)) ∈ c.source := hpc ▸ c.map_target ht
  have hpt' : ContinuousAt
      (fun v : Plane => (⟨pointNear (I := 𝓡 2) (c := p) v, mem_univ _⟩ : (univ : Set S))) 0 :=
    hpt.codRestrict _
  have hcont : ContinuousAt (fun v : Plane =>
      κ (c ⟨pointNear (I := 𝓡 2) (c := p) v, mem_univ _⟩)) 0 := by
    refine κ.continuous.continuousAt.comp (ContinuousAt.comp_of_eq (c.continuousAt hsrc) hpt' ?_)
    exact Subtype.ext hpt0
  have h00 : κ (c ⟨pointNear (I := 𝓡 2) (c := p) (0 : Plane), mem_univ _⟩) = 0 := by
    have : (⟨pointNear (I := 𝓡 2) (c := p) (0 : Plane), mem_univ _⟩ : (univ : Set S)) = c.symm 0 :=
      Subtype.ext (hpt0.trans hp.symm)
    rw [this, c.right_inv ht, map_zero]
  refine ⟨B'.symm, HasFDerivAt.of_local_left_inverse (f := fun v => extChartAt (𝓡 2) p (f v) - x₀)
    hcont (h00.symm ▸ h1) ?_, ?_, ?_⟩
  · have h3 : ∀ᶠ v : Plane in 𝓝 0, x₀ + v ∈ (extChartAt (𝓡 2) p).target :=
      hnear.continuousAt.eventually_mem (by
        rw [add_zero]
        exact extChartAt_target_mem_nhds p)
    have h4 : ∀ᶠ v : Plane in 𝓝 0,
        (⟨pointNear (I := 𝓡 2) (c := p) v, mem_univ _⟩ : (univ : Set S)) ∈ c.source :=
      hpt'.eventually_mem (c.open_source.mem_nhds (by
        rwa [show (⟨pointNear (I := 𝓡 2) (c := p) (0 : Plane), mem_univ _⟩ : (univ : Set S)) =
          ⟨p, mem_univ _⟩ from Subtype.ext hpt0]))
    filter_upwards [h3, h4] with v h5 h6
    simp only [hf, κ.symm_apply_apply, c.left_inv h6]
    refine (congrArg (· - x₀) ((extChartAt (𝓡 2) p).right_inv h5)).trans ?_
    exact add_sub_cancel_left _ _
  · have h5 : (show Orientation ℝ Plane (Fin (finrank ℝ Plane)) from o.toFun (f 0)) = o.toFun p :=
      congrArg (fun q => (show Orientation ℝ Plane (Fin (finrank ℝ Plane)) from o.toFun q)) hf0
    refine Eq.trans ?_ (hBo.trans h5)
    rfl
  · exact hd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun v => (hB v).symm)

/-- The basis of the product of the line of time with the plane that consists of the unit vector of
time and a basis of the plane. -/
def timeBasis (f : Basis (Fin 2) ℝ Plane) : Basis (Fin 3) ℝ (ℝ × Plane) :=
  ((Basis.singleton (Fin 1) ℝ).prod f).reindex finSumFinEquiv

/-- The product orientation of the line of time and the plane is given by such a basis. -/
theorem prod_orientation (f : Basis (Fin 2) ℝ Plane) :
    Orientation.prod
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
        (f.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
      Orientation.reindex ℝ (ℝ × Plane) (finCongr (by simp : 3 = finrank ℝ (ℝ × Plane)))
        (timeBasis f).orientation := by
  rw [Orientation.prod_basis_orientation, ← Basis.orientation_reindex]
  congr 1
  apply Basis.eq_of_apply_eq
  intro k
  obtain ⟨s, rfl⟩ := (Orientation.finSumFinrankEquiv ℝ ℝ Plane).surjective k
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply, timeBasis,
    Basis.reindex_apply]
  have h : finSumFinEquiv.symm ((finCongr (by simp : 3 = finrank ℝ (ℝ × Plane))).symm
      (Orientation.finSumFinrankEquiv ℝ ℝ Plane s)) =
        s.map (finCongr (finrank_self ℝ)) (finCongr finrank_euclideanSpace_fin) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rcases s with i | j <;> simp [Orientation.finSumFinrankEquiv] <;> rfl
  rw [h]
  rcases s with i | j <;> simp

/-- The determinant of the unit vector of time and two vectors in such a basis is that of the parts
along the plane. -/
theorem det_timeBasis (f : Basis (Fin 2) ℝ Plane) (a b : ℝ × Plane) :
    (timeBasis f).det ![((1, 0) : ℝ × Plane), a, b] =
      f.repr a.2 0 * f.repr b.2 1 - f.repr a.2 1 * f.repr b.2 0 := by
  have h0 : (timeBasis f).repr ((1, 0) : ℝ × Plane) = Finsupp.single 0 1 := by
    rw [← (timeBasis f).repr_self 0]
    congr 1
    rw [timeBasis, Basis.reindex_apply]
    simp [show (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 from rfl]
  have h1 (x : ℝ × Plane) : (timeBasis f).repr x 1 = f.repr x.2 0 := by
    rw [timeBasis, Basis.repr_reindex_apply]
    exact Basis.prod_repr_inr _ _ _ _
  have h2 (x : ℝ × Plane) : (timeBasis f).repr x 2 = f.repr x.2 1 := by
    rw [timeBasis, Basis.repr_reindex_apply]
    exact Basis.prod_repr_inr _ _ _ _
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, h0, h1, h2, mul_comm]

/-- The unit vector of time and two vectors `a` and `b` are positive on the product of the line of
time with the surface if and only if the parts of `a` and `b` along the surface have a positive
determinant in a positive basis. -/
theorem isPositiveTriple_iff {f : Basis (Fin 2) ℝ Plane}
    (hf : Orientation.reindex ℝ Plane
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) f.orientation = o.toFun p)
    (t : ℝ) (a b : ℝ × Plane) :
    IsPositiveTriple (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (realLineOrientation.prod o)
        ((1, 0) : ℝ × Plane) a b ↔
      0 < f.repr a.2 0 * f.repr b.2 1 - f.repr a.2 1 * f.repr b.2 0 := by
  have h3 : 3 = finrank ℝ (ℝ × Plane) := by simp
  have h1 : (f.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
      (o.toFun p : Orientation ℝ Plane (Fin (finrank ℝ Plane))) :=
    (Basis.orientation_reindex _ _).trans hf
  have hO : Orientation.reindex ℝ (ℝ × Plane) (finCongr h3) (timeBasis f).orientation =
      (realLineOrientation.prod o).toFun (t, p) :=
    (prod_orientation f).symm.trans (congrArg (fun x : Orientation ℝ Plane _ =>
      Orientation.prod
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation x) h1)
  rw [← det_timeBasis]
  constructor
  · rintro ⟨e, h, he, h5⟩
    have h2 : e.orientation = (timeBasis f).orientation :=
      (Orientation.reindex ℝ (ℝ × Plane) (finCongr h3)).injective (h5.trans hO.symm)
    exact (((timeBasis f).orientation_eq_iff_det_pos e).1 h2.symm).trans_eq
      (congrArg (timeBasis f).det he)
  · intro h
    obtain ⟨h2, h4⟩ := (Basis.is_basis_iff_det (timeBasis f)).2 h.ne'.isUnit
    refine ⟨Basis.mk h2 h4.ge, h3, Basis.coe_mk _ _, ?_⟩
    have h5 : (Basis.mk h2 h4.ge).orientation = (timeBasis f).orientation := by
      refine (((timeBasis f).orientation_eq_iff_det_pos _).2 ?_).symm
      rwa [Basis.coe_mk]
    exact (congrArg (Orientation.reindex ℝ (ℝ × Plane) (finCongr h3)) h5).trans hO

/-- A function of time that vanishes at zero has soon the sign of its derivative. -/
theorem eventually_pos {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (h0 : f 0 = 0) {e : ℝ}
    (hd : 0 < e * d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < e * f r := by
  have h1 := (hf.const_mul e).tendsto_slope_zero_right
  filter_upwards [h1.eventually (eventually_gt_nhds hd), self_mem_nhdsWithin] with r hr hr0
  rw [zero_add, h0, mul_zero, sub_zero, smul_eq_mul] at hr
  exact pos_of_mul_pos_right hr (inv_nonneg.2 (le_of_lt hr0))

section Corner

variable {A B : Set S} {L : Plane →L[ℝ] Plane} {n : S → ℤ}

omit [IsManifold (𝓡 2) 1 S] in
/-- The point itself is the point near it that is given by the zero vector. -/
theorem pointNear_zero : pointNear (I := 𝓡 2) (c := p) (0 : Plane) = p :=
  (congrArg (extChartAt (𝓡 2) p).symm (add_zero _)).trans (extChartAt_to_inv p)

omit [IsManifold (𝓡 2) 1 S] in
/-- The points near a point depend continuously on the vector. -/
theorem continuousAt_pointNear :
    ContinuousAt (fun v : Plane => pointNear (I := 𝓡 2) (c := p) v) 0 := by
  have h : Continuous fun v : Plane => extChartAt (𝓡 2) p p + v := by fun_prop
  refine ContinuousAt.comp_of_eq (continuousAt_extChartAt_symm p) h.continuousAt ?_
  simp

omit [IsManifold (𝓡 2) 1 S] in
/-- In the direction of a vector with coordinates of given signs lies one quarter of the chart, off
the two curves. -/
theorem eventually_eq_quadrantPoint (hc : Manifold3.IsCrossingChart univ A B p c)
    (hL : HasFDerivAt (fun v => Complex.orthonormalBasisOneI.repr
      (c ⟨pointNear (I := 𝓡 2) (c := p) v, mem_univ _⟩)) L 0)
    (hn : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, n y = n x) {u : Plane} {j : ZMod 4}
    (h0 : 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * L u 0) (h1 : 0 < (-1 : ℝ) ^ (j.val / 2) * L u 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, pointNear (I := 𝓡 2) (c := p) (r • u) ∉ A ∪ B ∧
      n (pointNear (I := 𝓡 2) (c := p) (r • u)) = n (quadrantPoint c j) := by
  set z : ℝ → ℂ := fun r => c ⟨pointNear (I := 𝓡 2) (c := p) (r • u), mem_univ _⟩ with hz
  have ht : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have hpt (v : Plane) (hv : v = 0) :
      (⟨pointNear (I := 𝓡 2) (c := p) v, mem_univ _⟩ : (univ : Set S)) = c.symm 0 := by
    subst hv
    exact Subtype.ext (pointNear_zero.trans hc.2.1.symm)
  have hz0 : z 0 = 0 := by
    rw [hz]
    simp only
    rw [hpt _ (zero_smul _ _), c.right_inv ht]
  have hu : Continuous fun r : ℝ => r • u := by fun_prop
  have hd (i : Fin 2) : HasDerivAt (fun r : ℝ => Complex.orthonormalBasisOneI.repr (z r) i)
      (L u i) 0 := by
    have h2 : HasDerivAt (fun r : ℝ => r • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).comp_hasDerivAt 0
      (hL.comp_hasDerivAt_of_eq (0 : ℝ) h2 (zero_smul ℝ u).symm)
  have hre : ∀ r, Complex.orthonormalBasisOneI.repr (z r) 0 = (z r).re := fun r => by simp
  have him : ∀ r, Complex.orthonormalBasisOneI.repr (z r) 1 = (z r).im := fun r => by simp
  have h2 := eventually_pos (hd 0) (by simp [hz0]) h0
  have h3 := eventually_pos (hd 1) (by simp [hz0]) h1
  have hcs : ContinuousAt (fun r : ℝ =>
      (⟨pointNear (I := 𝓡 2) (c := p) (r • u), mem_univ _⟩ : (univ : Set S))) 0 :=
    (ContinuousAt.comp_of_eq continuousAt_pointNear hu.continuousAt (zero_smul _ _)).codRestrict _
  have h4 : ∀ᶠ r : ℝ in 𝓝 0,
      (⟨pointNear (I := 𝓡 2) (c := p) (r • u), mem_univ _⟩ : (univ : Set S)) ∈ c.source :=
    hcs.eventually_mem (c.open_source.mem_nhds (by
      rw [hpt _ (zero_smul _ _)]
      exact c.map_target ht))
  filter_upwards [h2, h3, nhdsWithin_le_nhds h4] with r h5 h6 h7
  rw [hre] at h5
  rw [him] at h6
  have h8 : z r ∈ HeegaardFloer.sector j := (Manifold3.mem_sector_iff j _).2
    ⟨mem_ball_zero_iff.1 (hc.1 ▸ c.map_source h7), h5, h6⟩
  have h9 := hc.2.2 (z r) (hc.1 ▸ c.map_source h7)
  rw [c.left_inv h7] at h9
  refine ⟨?_, by rw [← apply_eq_quadrantPoint hn hc h8, c.left_inv h7]⟩
  rintro (h | h)
  · exact right_ne_zero_of_mul h6.ne' (h9.1.1 h)
  · exact right_ne_zero_of_mul h5.ne' (h9.2.1 h)

omit [IsManifold (𝓡 2) 1 S] in
/-- A vector that is tangent to the product of the line of time with a set on which a coordinate of
the chart vanishes has no such coordinate. -/
theorem apply_eq_zero_of_isTangentTo (hc : Manifold3.IsCrossingChart univ A B p c)
    (hL : HasFDerivAt (fun v => Complex.orthonormalBasisOneI.repr
      (c ⟨pointNear (I := 𝓡 2) (c := p) v, mem_univ _⟩)) L 0) {C : Set S} {l : Fin 2}
    (hC : ∀ z ∈ c.target, (c.symm z : S) ∈ C → Complex.orthonormalBasisOneI.repr z l = 0) {t : ℝ}
    {a : ℝ × Plane}
    (ha : IsTangentTo (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (univ ×ˢ C) a) : L a.2 l = 0 := by
  obtain ⟨γ, h0, h1, h2⟩ := ha
  have ht : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have hp0 : (γ 0).2 = p := congrArg Prod.snd h0
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (γ s).2) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight a.2) := by
    refine ((hasMFDerivAt_snd (γ 0)).comp 0 h2).congr_mfderiv ?_
    exact ContinuousLinearMap.ext_ring (show ((1 : ℝ) • a).2 = (1 : ℝ) • a.2 from rfl)
  -- the curve in the preferred chart
  set x₀ : Plane := extChartAt (𝓡 2) p p with hx₀
  set v : ℝ → Plane := fun s => extChartAt (𝓡 2) p (γ s).2 - x₀ with hv
  have h4 : HasDerivAt v a.2 0 := by
    have h5 : HasFDerivAt (fun s => extChartAt (𝓡 2) (γ 0).2 (γ s).2)
        ((1 : ℝ →L[ℝ] ℝ).smulRight a.2) 0 := by
      have := hasFDerivAt_extChartAt h3.mdifferentiableAt
      rwa [h3.mfderiv] at this
    rw [hp0] at h5
    exact (h5.hasDerivAt.sub_const x₀).congr_deriv (one_smul ℝ a.2)
  have hv0 : v 0 = 0 := by rw [hv]; simp only; rw [hp0, sub_self]
  have h6 := ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt).comp_hasDerivAt 0
    (hL.comp_hasDerivAt_of_eq (0 : ℝ) h4 hv0.symm)
  refine h6.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
  have h7 : ContinuousAt (fun s => (γ s).2) 0 := h3.continuousAt
  have h8 : ∀ᶠ s in 𝓝 0, (γ s).2 ∈ (extChartAt (𝓡 2) p).source :=
    h7.eventually_mem (by rw [hp0]; exact extChartAt_source_mem_nhds p)
  have h9 : ∀ᶠ s in 𝓝 0, (⟨(γ s).2, mem_univ _⟩ : (univ : Set S)) ∈ c.source := by
    refine (h7.codRestrict fun _ => mem_univ _).eventually_mem (c.open_source.mem_nhds ?_)
    have e : (⟨(γ 0).2, mem_univ _⟩ : (univ : Set S)) = c.symm 0 :=
      Subtype.ext (hp0.trans hc.2.1.symm)
    change (⟨(γ 0).2, mem_univ _⟩ : (univ : Set S)) ∈ c.source
    exact e ▸ c.map_target ht
  filter_upwards [h1, h8, h9] with s k1 k2 k3
  have k4 : pointNear (I := 𝓡 2) (c := p) (v s) = (γ s).2 := by
    refine (congrArg (extChartAt (𝓡 2) p).symm ?_).trans ((extChartAt (𝓡 2) p).left_inv k2)
    exact add_sub_cancel x₀ _
  have k5 : (⟨pointNear (I := 𝓡 2) (c := p) (v s), mem_univ _⟩ : (univ : Set S)) =
      ⟨(γ s).2, mem_univ _⟩ := Subtype.ext k4
  refine (congrArg (fun q => Complex.orthonormalBasisOneI.repr (c q) l) k5).trans ?_
  exact hC _ (c.map_source k3) (by rw [c.left_inv k3]; exact k1.2)


omit [IsManifold (𝓡 2) 1 S] in
/-- The directions of the curves through the centre of a chart are tangent to their products with
the line of time. -/
theorem isTangentTo_prod {g : Plane → S} {B : Plane →L[ℝ] Plane}
    (hg : HasMFDerivAt (𝓡 2) (𝓡 2) g (0 : Plane) B) (h0 : g 0 = p) {C : Set S} {u : Plane}
    (hC : ∀ᶠ s : ℝ in 𝓝 0, g (s • u) ∈ C) (t : ℝ) :
    IsTangentTo (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (univ ×ˢ C) ((0, B u) : ℝ × Plane) := by
  refine ⟨fun s => (t, g (s • u)), congrArg (Prod.mk t) ((congrArg g (zero_smul ℝ u)).trans h0),
    hC.mono fun s hs => ⟨mem_univ _, hs⟩, ?_⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => s • u) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight u) :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight u).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => g (s • u)) 0
      (B.comp ((1 : ℝ →L[ℝ] ℝ).smulRight u)) := by
    refine HasMFDerivAt.comp (I' := 𝓡 2) (g := g) (f := fun s : ℝ => s • u) 0 ?_ h1
    rw [zero_smul]
    exact hg
  refine ((hasMFDerivAt_const t (0 : ℝ)).prodMk h2).congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  change ((0 : ℝ), B ((1 : ℝ) • u)) = (1 : ℝ) • ((0 : ℝ), B u)
  rw [one_smul, one_smul]

omit [IsManifold (𝓡 2) 1 S] in
/-- Near a point of the product of the line of time with the surface, vectors add to the time and
move the point of the surface. -/
theorem pointNear_prod (t : ℝ) (v : ℝ × Plane) :
    pointNear (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) v =
      (t + v.1, pointNear (I := 𝓡 2) (c := p) v.2) := by
  change (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (t, p)).symm
    (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (t, p) (t, p) + v) = _
  rw [extChartAt_prod]
  rfl

/-- **The corner of a function at a crossing**: on the product of the line of time with the surface,
for vectors along the two curves that are positive together with the unit vector of time, it is the
alternating sum over the quarters of a positive chart. -/
theorem eventually_corner (hc : Manifold3.IsCrossingChart univ A B p c) (ho : IsPositiveChart o c)
    (hn : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, n y = n x) {φ : ℝ × S → ℤ}
    (hφ : ∀ t, ∀ q ∉ A ∪ B, φ (t, q) = n q) {t : ℝ} {a b : ℝ × Plane}
    (ha : IsTangentTo (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (univ ×ˢ A) a)
    (hb : IsTangentTo (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (univ ×ˢ B) b)
    (hab : IsPositiveTriple (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (realLineOrientation.prod o)
      ((1, 0) : ℝ × Plane) a b) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      φ (pointNear (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (r • (a + b))) -
        φ (pointNear (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (r • (b - a))) +
        φ (pointNear (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (-(r • (a + b)))) -
        φ (pointNear (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (r • (a - b))) =
      alternatingSum n c := by
  obtain ⟨L, hL, hLo, -⟩ := exists_hasFDerivAt (by rw [hc.1]; simp) hc.2.1 ho
  have ha1 : L a.2 1 = 0 := apply_eq_zero_of_isTangentTo hc hL
    (fun z hz h => by simpa using (hc.2.2 z (hc.1 ▸ hz)).1.1 h) ha
  have hb0 : L b.2 0 = 0 := apply_eq_zero_of_isTangentTo hc hL
    (fun z hz h => by simpa using (hc.2.2 z (hc.1 ▸ hz)).2.1 h) hb
  have hrepr (v : Plane) (i : Fin 2) :
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map L.symm.toLinearEquiv).repr v i = L v i := rfl
  rw [isPositiveTriple_iff hLo, hrepr, hrepr, hrepr, hrepr, ha1, zero_mul, sub_zero] at hab
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have key (u : ℝ × Plane) (j : ZMod 4) (h0 : 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * L u.2 0)
      (h1 : 0 < (-1 : ℝ) ^ (j.val / 2) * L u.2 1) : ∀ᶠ r : ℝ in 𝓝[>] 0,
        φ (pointNear (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (r • u)) = n (quadrantPoint c j) := by
    filter_upwards [eventually_eq_quadrantPoint hc hL hn h0 h1] with r hr
    rw [pointNear_prod]
    exact (hφ _ _ hr.1).trans hr.2
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · filter_upwards [key (a + b) 0 (by simpa [hb0] using h4) (by simpa [ha1] using h5),
      key (b - a) 1 (by simpa [hb0, v1] using h4) (by simpa [ha1, v1] using h5),
      key (-(a + b)) 2 (by simpa [hb0, v2] using h4) (by simpa [ha1, v2] using h5),
      key (a - b) 3 (by simpa [hb0, v3] using h4) (by simpa [ha1, v3] using h5)] with r k0 k1 k2 k3
    rw [smul_neg] at k2
    rw [k0, k1, k2, k3, alternatingSum]
  · filter_upwards [key (a + b) 2 (by simpa [hb0, v2] using h4) (by simpa [ha1, v2] using h5),
      key (b - a) 3 (by simpa [hb0, v3] using h4) (by simpa [ha1, v3] using h5),
      key (-(a + b)) 0 (by simpa [hb0] using h4) (by simpa [ha1] using h5),
      key (a - b) 1 (by simpa [hb0, v1] using h4) (by simpa [ha1, v1] using h5)] with r k0 k1 k2 k3
    rw [smul_neg] at k2
    rw [k0, k1, k2, k3, alternatingSum]
    ring


/-- At the centre of a positive crossing chart there are vectors along the two curves that are
positive together with the unit vector of time. -/
theorem exists_isPositiveTriple (hc : Manifold3.IsCrossingChart univ A B p c)
    (ho : IsPositiveChart o c) (t : ℝ) : ∃ a b : ℝ × Plane,
      IsTangentTo (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (univ ×ˢ A) a ∧
      IsTangentTo (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (univ ×ˢ B) b ∧
      IsPositiveTriple (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (c := (t, p)) (realLineOrientation.prod o)
        ((1, 0) : ℝ × Plane) a b := by
  obtain ⟨L, hL, hLo, hg⟩ := exists_hasFDerivAt (by rw [hc.1]; simp) hc.2.1 ho
  have h0 : (c.symm (Complex.orthonormalBasisOneI.repr.symm 0) : S) = p := by
    rw [map_zero, hc.2.1]
  have hball (u : Plane) : ∀ᶠ s : ℝ in 𝓝 0,
      Complex.orthonormalBasisOneI.repr.symm (s • u) ∈ Metric.ball (0 : ℂ) 1 := by
    have h : Continuous fun s : ℝ => Complex.orthonormalBasisOneI.repr.symm (s • u) := by fun_prop
    refine h.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds ?_)
    simp
  have hrepr (v : Plane) (i : Fin 2) :
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map L.symm.toLinearEquiv).repr v i = L v i := rfl
  refine ⟨_, _, isTangentTo_prod hg h0 (u := EuclideanSpace.single 0 1)
    ((hball _).mono fun s hs => (hc.2.2 _ hs).1.2 ?_) t, isTangentTo_prod hg h0
    (u := EuclideanSpace.single 1 1) ((hball _).mono fun s hs => (hc.2.2 _ hs).2.2 ?_) t,
    (isPositiveTriple_iff hLo _ _ _).2 ?_⟩
  · simp
  · simp
  · rw [hrepr, hrepr, hrepr, hrepr]
    simp

end Corner

/-- A tuple with a point on each of some disjoint curves has each of its points once. -/
theorem count_points {S : Type*} [TopologicalSpace S] [DecidableEq S] {d : ℕ} {a : Fin d → Set S}
    {x : SymmetricProductSpace S d} (ha : Pairwise (Function.onFun Disjoint a))
    (hx : x ∈ HeegaardFloer.torus a) (t : ℝ) (p : S) :
    ((SymmetricProductSpace.points x).count p : ℤ) =
      (univ ×ˢ {p | p ∈ SymmetricProductSpace.points x} : Set (ℝ × S)).indicator 1 (t, p) := by
  have h : (SymmetricProductSpace.points x).Nodup := by
    obtain ⟨q, hq, rfl⟩ := hx
    refine SymmetricProductSpace.nodup_points_mk.2 fun i j hij => ?_
    by_contra hne
    exact disjoint_left.1 (ha hne) (hq i) (hij ▸ hq j)
  rw [Multiset.count_eq_of_nodup h, indicator_apply]
  simp

end Published3.Dynamics.ProductDomain

/-
Positive crossing charts of an oriented surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Virtual.SurfaceMap
import Canon.Manifold.Orientation.Euclidean

/-!
# Positive crossing charts

Two families of curves that cross at a point `p` of a surface are the two axes of a crossing chart
at `p`.  When the surface is oriented, the chart is positive if its inverse has at the centre an
invertible differential that keeps the orientation.  Two positive crossing charts at a point have
the same quarters, up to a half turn, so an alternating sum over the quarters does not depend on
the chart.

## Main definitions and results

* `Published3.HeegaardDiagram.IsPositiveChart`: the chart is positive for the orientation.
* `Published3.HeegaardDiagram.IsPositiveChart.alternatingSum_eq`: two positive crossing charts
  give the same alternating sum of a function that is constant on the regions.
* `Published3.HeegaardDiagram.isPositiveChart_of_hasFDerivAt`: the positive charts of a complex
  curve.
-/

noncomputable section

open Set Metric Filter Topology Module FloerAnalysis FloerAnalysis.CornerChart
open scoped Manifold ContDiff

namespace Published3.HeegaardDiagram

/-- If `G` is differentiable at `T 0` with the identity as its derivative, `T` is continuous at
`0` and `G ∘ T` has the derivative `M` there, then so has `T`. -/
theorem hasFDerivAt_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G T : E → E}
    {M : E →L[ℝ] E} (hG : HasFDerivAt G (ContinuousLinearMap.id ℝ E) (T 0))
    (hT : ContinuousAt T 0) (hGT : HasFDerivAt (fun v => G (T v)) M 0) : HasFDerivAt T M 0 := by
  have h1 : (fun v => G (T v) - G (T 0) - (T v - T 0)) =o[𝓝 0] fun v => T v - T 0 :=
    hG.isLittleO.comp_tendsto hT
  have h2 : (fun v => G (T v) - G (T 0) - M (v - 0)) =o[𝓝 0] fun v => v - 0 := hGT.isLittleO
  have h3 : (fun v => G (T v) - G (T 0)) =O[𝓝 0] fun v => v - 0 := by
    refine (h2.isBigO.add (M.isBigO_comp (fun v => v - 0) (𝓝 0))).congr_left fun v => ?_
    abel
  have h4 : (fun v => T v - T 0) =O[𝓝 0] fun v => G (T v) - G (T 0) := by
    refine h1.right_isBigO_add.congr_right fun v => ?_
    abel
  refine .of_isLittleO ?_
  refine (h2.sub (h1.trans_isBigO (h4.trans h3))).congr_left fun v => ?_
  abel

section Charts

variable {S : Type*} [TopologicalSpace S] {A B : Set S} {p : S}
  {c c' : OpenPartialHomeomorph (univ : Set S) ℂ}

/-- Two crossing charts at a point whose change of coordinates has a derivative of positive
determinant at the centre give the same alternating sum. -/
theorem alternatingSum_eq_of_det_pos {f : S → ℤ}
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hc : Manifold3.IsCrossingChart univ A B p c) (hc' : Manifold3.IsCrossingChart univ A B p c')
    {M : ℂ →L[ℝ] ℂ} (hM : HasFDerivAt (fun z => c' (c.symm z)) M 0) (hdet : 0 < M.det) :
    alternatingSum f c = alternatingSum f c' := by
  obtain ⟨r, e₁, e₂, hr, hr1, h₁, h₂, hT⟩ := exists_signs hc hc'
  set T : ℂ → ℂ := fun z => c' (c.symm z) with hTdef
  have hT0 : T 0 = 0 := by
    have hpp : c.symm 0 = c'.symm 0 := Subtype.ext (hc.2.1.trans hc'.2.1.symm)
    simp only [hTdef, hpp]
    exact c'.right_inv (by rw [hc'.1]; simp)
  have hdir : ∀ v : ℂ, HasDerivAt (fun t : ℝ => T (t • v)) (M v) 0 := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact hM.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have hmem : ∀ v : ℂ, ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ ball (0 : ℂ) r := fun v => by
    have hv : Continuous fun t : ℝ => t • v := by fun_prop
    exact hv.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hr))
  -- along each axis the derivative has the sign of the coordinate
  have hsign : ∀ (L : ℂ →L[ℝ] ℝ) (v : ℂ) (e : ℤ), L v = 1 →
      (∀ z ∈ ball (0 : ℂ) r, L z ≠ 0 → 0 < (e : ℝ) * (L z * L (T z))) →
      0 ≤ (e : ℝ) * L (M v) := by
    intro L v e hLv hpos
    have hd1 : HasDerivAt (fun t : ℝ => (e : ℝ) * L (T (t • v))) ((e : ℝ) * L (M v)) 0 :=
      (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdir v)).const_mul _
    refine ge_of_tendsto hd1.tendsto_slope_zero_right ?_
    filter_upwards [nhdsWithin_le_nhds (hmem v), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have hLt : L (t • v) = t := by rw [map_smul, hLv, smul_eq_mul, mul_one]
    have h := hpos _ ht (by rw [hLt]; exact ht0.ne')
    rw [hLt] at h
    have h' : 0 ≤ (e : ℝ) * L (T (t • v)) :=
      (pos_of_mul_pos_right (a := t) (by nlinarith) ht0.le).le
    simpa [hT0] using mul_nonneg (inv_nonneg.2 ht0.le) h'
  have hre : 0 ≤ (e₁ : ℝ) * (M 1).re :=
    hsign Complex.reCLM 1 e₁ (by simp) fun z hz => (hT z hz).2.1
  have him : 0 ≤ (e₂ : ℝ) * (M Complex.I).im :=
    hsign Complex.imCLM Complex.I e₂ (by simp) fun z hz => (hT z hz).2.2
  -- the real axis goes to itself
  have hM1 : (M 1).im = 0 := by
    have hzero : ∀ᶠ t : ℝ in 𝓝 0, (T (t • (1 : ℂ))).im = 0 := by
      filter_upwards [hmem 1] with t ht
      have hm := (hT _ ht).1
      have hb := hc'.2.2 _ (hc'.1 ▸ c'.map_source hm)
      rw [c'.left_inv hm] at hb
      exact hb.1.1 ((hc.2.2 _ (ball_subset_ball hr1 ht)).1.2 (by simp))
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdir 1)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  have hdet2 : M.det = (M 1).re * (M Complex.I).im - (M Complex.I).re * (M 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [hdet2, hM1, mul_zero, sub_zero] at hdet
  have he : e₁ * e₂ = 1 := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp at hre him ⊢ <;>
      nlinarith
  have h := apply_quadrantPoint_eq hf hc hc' hr h₁ h₂ hT
  simp only [alternatingSum, h]
  rw [alternate_quarterFlip h₁ h₂ fun j => f (quadrantPoint c' j), he, one_mul]

end Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The derivative of a map of a vector space into a manifold is its differential, when the map is
read in the chart at the image point. -/
theorem hasFDerivAt_extChartAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → S}
    {x : V} (hf : MDifferentiableAt 𝓘(ℝ, V) I f x) :
    HasFDerivAt (fun v => extChartAt I (f x) (f v)) (mfderiv 𝓘(ℝ, V) I f x) x := by
  have h := hf.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, id_eq, Function.comp_def] at h
  exact hasFDerivWithinAt_univ.1 h

/-- A continuous map of a vector space into a manifold whose reading in the chart at the image
point has a derivative is differentiable, with this differential. -/
theorem hasMFDerivAt_of_extChartAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → S}
    {x : V} {D : V →L[ℝ] E} (hc : ContinuousAt f x)
    (h : HasFDerivAt (fun v => extChartAt I (f x) (f v)) D x) : HasMFDerivAt 𝓘(ℝ, V) I f x D := by
  refine ⟨hc, ?_⟩
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, id_eq, Function.comp_def]
  exact hasFDerivWithinAt_univ.2 h

variable [IsManifold I 1 S]

/-- The chart `c` of a surface, onto a disc of the complex plane about `0`, is *positive* for the
orientation `o`: its inverse, read on `ℝ²`, has at the origin an invertible differential that
carries the standard orientation to `o`. -/
def IsPositiveChart (o : Manifold.Orientation I S) (c : OpenPartialHomeomorph (univ : Set S) ℂ) :
    Prop :=
  (Manifold.Orientation.euclidean 2).PreservesAt o
    (fun v => (c.symm (Complex.orthonormalBasisOneI.repr.symm v) : S)) 0

variable {o : Manifold.Orientation I S} {c c' : OpenPartialHomeomorph (univ : Set S) ℂ} {p : S}

/-- The change of coordinates of two positive charts with one centre has there a derivative of
positive determinant. -/
theorem IsPositiveChart.exists_hasFDerivAt (h : IsPositiveChart o c) (h' : IsPositiveChart o c')
    (ht : 0 ∈ c.target) (ht' : 0 ∈ c'.target) (hp : c.symm 0 = c'.symm 0) :
    ∃ M : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => c' (c.symm z)) M 0 ∧ 0 < M.det := by
  set κ := Complex.orthonormalBasisOneI.repr with hκ
  set f : EuclideanSpace ℝ (Fin 2) → S := fun v => (c.symm (κ.symm v) : S) with hf
  set g : EuclideanSpace ℝ (Fin 2) → S := fun v => (c'.symm (κ.symm v) : S) with hg
  set T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => κ (c' (c.symm (κ.symm v))) with hT
  have hT0 : T 0 = 0 := by
    simp only [hT, map_zero, hp, c'.right_inv ht']
  have hsrc : c.symm 0 ∈ c'.source := hp ▸ c'.map_target ht'
  have hcont : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 2) => c.symm (κ.symm v)) 0 :=
    ContinuousAt.comp_of_eq (c.continuousAt_symm ht) κ.symm.continuous.continuousAt (map_zero _)
  have hTc : ContinuousAt T 0 :=
    κ.continuous.continuousAt.comp
      (ContinuousAt.comp_of_eq (c'.continuousAt hsrc) hcont (by rw [map_zero]))
  have hgT : g ∘ T =ᶠ[𝓝 0] f := by
    have hev := hcont.eventually_mem (c'.open_source.mem_nhds (by rwa [map_zero]))
    filter_upwards [hev] with v hv
    simp only [hf, hg, hT, Function.comp_apply, κ.symm_apply_apply, c'.left_inv hv]
  have hfd : MDifferentiableAt (𝓡 2) I f 0 := Virtual.mdifferentiableAt_of_preservesAt h
  have hgd : MDifferentiableAt (𝓡 2) I g 0 := Virtual.mdifferentiableAt_of_preservesAt h'
  have hfg : f 0 = g 0 := by simp only [hf, hg, map_zero, hp]
  -- the change of coordinates is differentiable
  obtain ⟨A, hA, -⟩ := id h'
  set L' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E :=
    (show EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] E from A).toContinuousLinearEquiv with hL'
  have hF' : HasFDerivAt (fun v => extChartAt I (g 0) (g v))
      (L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (T 0) := by
    rw [hT0]
    exact (hasFDerivAt_extChartAt hgd).congr_fderiv (ContinuousLinearMap.ext fun v => (hA v).symm)
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
      HasFDerivAt (fun v => extChartAt I (g 0) (f v)) L 0 :=
    hfg ▸ ⟨_, hasFDerivAt_extChartAt hfd⟩
  have hTd : DifferentiableAt ℝ T 0 := by
    refine (hasFDerivAt_of_comp (G := fun v => L'.symm (extChartAt I (g 0) (g v)))
      (M := (L'.symm : E →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp L) ?_ hTc ?_).differentiableAt
    · exact (L'.symm.hasFDerivAt.comp _ hF').congr_fderiv (by ext v : 1; simp)
    · refine (L'.symm.hasFDerivAt.comp 0 hL).congr_of_eventuallyEq ?_
      filter_upwards [hgT] with v hv
      exact congrArg (fun q => L'.symm (extChartAt I (g 0) q)) hv
  -- and keeps the orientation
  have hdet := Manifold.Orientation.det_pos_of_preservesAt_euclidean
    (Manifold.Orientation.PreservesAt.of_comp_left (f := T) (x := 0) (hT0.symm ▸ h')
      (h.congr_of_eventuallyEq hgT.symm) (hT0.symm ▸ hgd) hTd.mdifferentiableAt)
  set κ' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := κ.symm.toContinuousLinearEquiv
  refine ⟨(κ' : _ →L[ℝ] ℂ).comp ((fderiv ℝ T 0).comp (κ'.symm : ℂ →L[ℝ] _)), ?_, ?_⟩
  · have h1 : HasFDerivAt (fun z => T (κ'.symm z))
        ((fderiv ℝ T 0).comp (κ'.symm : ℂ →L[ℝ] _)) 0 :=
      HasFDerivAt.comp (g := T) 0 (by rw [map_zero]; exact hTd.hasFDerivAt) κ'.symm.hasFDerivAt
    refine (κ'.hasFDerivAt.comp 0 h1).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    show c' (c.symm z) = κ.symm (κ (c' (c.symm (κ.symm (κ z)))))
    rw [κ.symm_apply_apply, κ.symm_apply_apply]
  · exact hdet.trans_eq (LinearMap.det_conj (fderiv ℝ T 0).toLinearMap κ'.toLinearEquiv).symm

/-- Two positive crossing charts at a point give the same alternating sum of the values of a
function that is constant on the regions. -/
theorem IsPositiveChart.alternatingSum_eq {A B : Set S} {f : S → ℤ}
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hc : Manifold3.IsCrossingChart univ A B p c) (hc' : Manifold3.IsCrossingChart univ A B p c')
    (h : IsPositiveChart o c) (h' : IsPositiveChart o c') :
    alternatingSum f c = alternatingSum f c' := by
  obtain ⟨M, hM, hdet⟩ := h.exists_hasFDerivAt h' (by rw [hc.1]; simp) (by rw [hc'.1]; simp)
    (Subtype.ext (hc.2.1.trans hc'.2.1.symm))
  exact alternatingSum_eq_of_det_pos hf hc hc' hM hdet

section Complex

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)

include ho

/-- On a complex curve, oriented by the frames `1, i`, a chart is positive when its inverse, read in
the complex coordinate, has at the centre a derivative of positive determinant. -/
theorem isPositiveChart_of_hasFDerivAt {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (ht : 0 ∈ c.target) {D : ℂ →L[ℝ] ℂ}
    (hd : HasFDerivAt (fun z => chartAt ℂ (c.symm 0 : S) (c.symm z)) D 0) (hdet : 0 < D.det) :
    IsPositiveChart o c := by
  set κ := Complex.orthonormalBasisOneI.repr with hκ
  set f : EuclideanSpace ℝ (Fin 2) → S := fun v => (c.symm (κ.symm v) : S) with hf
  have hf0 : f 0 = c.symm 0 := by simp only [hf, map_zero]
  have hfd : HasFDerivAt (fun v => chartAt ℂ (f 0) (f v))
      (D.comp (κ.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) 0 := by
    rw [hf0]
    exact HasFDerivAt.comp (g := fun z => chartAt ℂ (c.symm 0 : S) (c.symm z)) 0
      (by rw [map_zero]; exact hd) κ.symm.toContinuousLinearEquiv.hasFDerivAt
  have hfc : ContinuousAt f 0 := continuous_subtype_val.continuousAt.comp
    (ContinuousAt.comp_of_eq (c.continuousAt_symm ht) κ.symm.continuous.continuousAt (map_zero _))
  have hm : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f 0 =
      D.comp (κ.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    (hasMFDerivAt_of_extChartAt (I := 𝓘(ℝ, ℂ)) hfc hfd).mfderiv
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 2) (by simp)
    Complex.finrank_real_complex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis Complex.basisOneI
    ?_ (ho _) ?_
  · exact (Basis.orientation_reindex _ _).symm
  · have h1 : (fun i => (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f 0
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) : ℂ)) =
        (D : ℂ →ₗ[ℝ] ℂ) ∘ Complex.basisOneI := by
      funext i
      rw [hm]
      show D (κ.symm ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = D (Complex.basisOneI i)
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, hκ,
        OrthonormalBasis.repr_symm_single, ← Complex.toBasis_orthonormalBasisOneI,
        OrthonormalBasis.coe_toBasis]
    refine hdet.trans_eq (Eq.trans ?_ (congrArg Complex.basisOneI.det h1).symm)
    rw [Basis.det_comp, Basis.det_self, mul_one]

/-- On a complex curve, oriented by the frames `1, i`, a straightening chart is positive. -/
theorem isPositiveChart_of_isStraightening {n : ℕ∞} (hn : n ≠ 0) {p : S}
    {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening n p Ψ) :
    IsPositiveChart o (onUniv Ψ) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hs : ((onUniv Ψ).symm 0 : S) = p := by
    rw [onUniv_symm_apply, ← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  refine isPositiveChart_of_hasFDerivAt ho (D := fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) 0) ?_ ?_
    (hΨ.det_pos 0 h0)
  · rw [onUniv, OpenPartialHomeomorph.trans_target, hΨ.target_eq]
    exact ⟨h0, mem_univ _⟩
  · rw [hs]
    exact ((hΨ.contDiffOn.differentiableOn (by exact_mod_cast hn)).differentiableAt
      (isOpen_ball.mem_nhds h0)).hasFDerivAt

end Complex

end Published3.HeegaardDiagram

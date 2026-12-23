/-
Cooriented surfaces at a side and positive frames along a field out of the side.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Lemmas.Manifold.ChartMixDeriv
import Canon.Lemmas.Sutured.DiagramOfField.Frames

/-!
# Coorientations and frames

A surface in the zero level of a function which increases along a field is cooriented with the
side where the function is not negative exactly when the field followed by the two basic vectors
of the surface is a positive frame.

## Main results

* `FloerTheory.BorderedSides.isPositiveFrame_of_isCooriented`: the frames of a cooriented surface.
* `FloerTheory.BorderedSides.isPositiveFrame_of_punctured`: the frame at a punctured centre.
* `FloerTheory.BorderedSides.isCooriented_of_isPositiveFrame`: the coorientation from the frames.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function BorderedFloer Sutured Sutured.EndFlow

noncomputable section

namespace FloerTheory.BorderedSides

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {f : Y → ℝ}
  {w : ∀ q : Y, TangentSpace (𝓡∂ 3) q}

/-- The determinant is cyclic. -/
theorem spaceDet_rotate (a b c : EuclideanSpace ℝ (Fin 3)) :
    spaceDet ![a, b, c] = spaceDet ![c, a, b] := by
  simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  ring

omit [IsManifold (𝓡∂ 3) ∞ Y] in
/-- The differential of a smooth function kills the differential of a map into a level of it. -/
theorem mfderiv_comp_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : S → Y}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) {x : S} (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) g x)
    {c : ℝ} (hc : ∀ᶠ z in 𝓝 x, f (g z) = c) (v : ℂ) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (g x) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x v)) = 0 := by
  have h := mfderiv_comp x (hf.mdifferentiableAt (by simp)) hg
  rw [(show f ∘ g =ᶠ[𝓝 x] fun _ => c from hc).mfderiv_eq, mfderiv_const] at h
  exact (DFunLike.congr_fun h v).symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {g : H.Surface → Y} {S : Set Y}

/-- **The frames of a cooriented surface** in a level of a function which is at least that value
on the side and increases along the field. -/
theorem isPositiveFrame_of_isCooriented (h : H.IsCooriented o g S)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) {x : H.Surface} (hx : x ≠ H.puncture)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) g x) (hzero : ∀ᶠ z in 𝓝 x, f (g z) = 0)
    (hside : ∀ᶠ q in 𝓝[S] (g x), 0 ≤ f q)
    (hw : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (g x) (w (g x)))) :
    IsPositiveFrame o (g x) ![w (g x), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x Complex.I] := by
  obtain ⟨γ, b, hγ0, hγS, hγd, h2, h0, h1, hor⟩ := h x hx
  set d1 : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x (1 : ℂ)
  set di : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x Complex.I
  set u : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ)
  have hB : IsPositiveFrame o (g x) ![d1, di, u] :=
    ⟨b, fun i => by
      obtain ⟨i, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective i
      fin_cases i
      exacts [h0, h1, h2], hor⟩
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (g x)
  have hd1 : D d1 = 0 := mfderiv_comp_eq_zero hf hg hzero 1
  have hdi : D di = 0 := mfderiv_comp_eq_zero hf hg hzero Complex.I
  -- the function does not decrease into the side
  have hu : 0 ≤ D u := by
    have hd : HasDerivAt (f ∘ γ) (D u) 0 := by
      have hm := (hf.mdifferentiableAt (x := γ 0) (by simp)).hasMFDerivAt.comp (0 : ℝ)
        hγd.hasMFDerivAt
      rw [hγ0] at hm
      have hl : HasFDerivAt (f ∘ γ)
          (D.comp (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))) 0 :=
        hasMFDerivAt_iff_hasFDerivAt.1 hm
      exact hl.hasDerivAt
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    have hlim : Tendsto γ (𝓝[>] 0) (𝓝[S] (g x)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ0 ▸ hγd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hγS⟩
    filter_upwards [hlim.eventually hside, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    simp only [comp_apply, zero_add, hγ0, hzero.self_of_nhds, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ht0.le) ht
  -- the field in this basis
  set c : Fin 3 → ℝ := fun i => b.repr (w (g x)) (i.cast finrank_euclideanSpace_fin.symm)
  have hwc : (w (g x) : EuclideanSpace ℝ (Fin 3)) = c 0 • d1 + c 1 • di + c 2 • u := by
    refine (b.sum_repr (w (g x))).symm.trans ?_
    rw [← (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm).sum_comp
      fun i => b.repr (w (g x)) i • b i, Fin.sum_univ_three]
    simp only [c, finCongr_apply, h0, h1, h2]
    rfl
  have hc : 0 < c 2 := by
    have hDw : D (w (g x)) = c 2 * D u := by
      rw [hwc, map_add, map_add, map_smul, map_smul, map_smul, hd1, hdi]
      simp
    have hw' : 0 < D (w (g x)) := hw
    rw [hDw] at hw'
    exact pos_of_mul_pos_left hw' hu
  rw [isPositiveFrame_iff_det] at hB ⊢
  have hdet : spaceDet ![(w (g x) : EuclideanSpace ℝ (Fin 3)), d1, di] =
      c 2 * spaceDet ![d1, di, u] := by
    rw [hwc, spaceDet_rotate d1 di u]
    simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
    ring
  change 0 < o.sign spaceBasis.orientation (g x) *
    spaceDet ![(w (g x) : EuclideanSpace ℝ (Fin 3)), d1, di]
  rw [hdet, mul_left_comm]
  exact mul_pos hc hB

/-- **At a centre punctured from positive frames the frame is positive**, when it is one at all. -/
theorem isPositiveFrame_of_punctured {g : ℂ → Y} {O : Set ℂ} (hO : IsOpen O) {x : ℂ} (hx : x ∈ O)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ g O)
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) Y))
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hzero : ∀ᶠ z in 𝓝 x, f (g z) = 0)
    (hpos : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (g x) (w (g x))))
    (hinj : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x))
    (hnear : ∀ᶠ z in 𝓝[≠] x, IsPositiveFrame o (g z) ![w (g z),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z Complex.I]) :
    IsPositiveFrame o (g x) ![w (g x), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x Complex.I] := by
  set d1 : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x (1 : ℂ)
  set di : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x Complex.I
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (g x)
  have hgx := (hg.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
  let W : EuclideanSpace ℝ (Fin 3) := w (g x)
  have hli : LinearIndependent ℝ ![W, d1, di] := by
    refine Fintype.linearIndependent_iff.2 fun a ha => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val] at ha
    have h0 := congrArg D ha
    rw [map_zero, map_add, map_add, map_smul, map_smul, map_smul,
      show D d1 = 0 from mfderiv_comp_eq_zero hf hgx hzero 1,
      show D di = 0 from mfderiv_comp_eq_zero hf hgx hzero Complex.I] at h0
    have ha0 : a 0 = 0 := by
      rcases mul_eq_zero.1 (show a 0 * D W = 0 by simpa using h0) with h | h
      · exact h
      · exact absurd h (show 0 < D W from hpos).ne'
    rw [ha0, zero_smul, zero_add] at ha
    let T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g x
    have hv : T (a 1 • (1 : ℂ) + a 2 • Complex.I) = T 0 := by
      rw [map_add, map_smul, map_smul, map_zero]
      exact ha
    have h12 := hinj hv
    have h1 : a 1 = 0 := by simpa using congrArg Complex.re h12
    have h2 : a 2 = 0 := by simpa using congrArg Complex.im h12
    intro i
    fin_cases i <;> assumption
  have hdet : spaceDet ![(w (g x) : EuclideanSpace ℝ (Fin 3)), d1, di] ≠ 0 :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det.1 ⟨hli,
      hli.span_eq_top_of_card_eq_finrank
        ((Fintype.card_fin 3).trans finrank_euclideanSpace_fin.symm)⟩).ne_zero
  rcases isPositiveFrame_or_neg (o := o) hdet with h | h
  · exact h
  exfalso
  have hvec : ∀ v : ℂ, ContinuousAt (fun z : ℂ =>
      (⟨g z, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z v⟩ : TangentBundle (𝓡∂ 3) Y)) x := fun v => by
    have hsec : Continuous fun z : ℂ => (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp (Continuous.prodMk_left v)
    have h1 := ((hg.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn).comp
      hsec.continuousOn fun z (hz : z ∈ O) => hz).continuousAt (hO.mem_nhds hx)
    refine h1.congr ?_
    filter_upwards [hO.mem_nhds hx] with z hz
    simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hO hz]
  have hm : ∀ z, (![w (g z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z (-Complex.I)] : Fin 3 → TangentSpace (𝓡∂ 3) (g z)) =
      ![w (g z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z (1 : ℂ),
        -mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z Complex.I] := fun z => by
    congr 4
    exact map_neg (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z) Complex.I
  have hev := eventually_isPositiveFrame (o := o) (π := g)
    (v := fun z => ![w (g z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z (-Complex.I)]) (s₀ := x) (fun i => ?_) ((hm x).symm ▸ h)
  · obtain ⟨z, hz, hz'⟩ := (hnear.and (hev.filter_mono nhdsWithin_le_nhds)).exists
    rw [hm z] at hz'
    rw [isPositiveFrame_iff_det] at hz hz'
    have hneg := frameDet_combine (w (g z)) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z Complex.I) 1 0 0 (-1)
    rw [one_smul, zero_smul, zero_smul, add_zero, zero_add, neg_one_smul] at hneg
    rw [hneg] at hz'
    linarith
  · fin_cases i
    exacts [hw.continuous.continuousAt.comp (f := g) hgx.continuousAt, hvec _, hvec _]

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  {ι : P → Y}

/-- **The coorientation from the frames**: if the field is out of the side, a surface with
positive frames at a level is cooriented with that side. -/
theorem isCooriented_of_isPositiveFrame (hι : IsInteriorModel (n := 3) ι) {V : Set P}
    (hV : ∀ y, 0 < f (ι y) → y ∉ V) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    {e : H.Surface → P} (hzero : ∀ x, f (ι (e x)) = 0)
    (hw : ∀ x, 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (ι (e x)) (w (ι (e x)))))
    (hframe : ∀ x, IsPositiveFrame o ((ι ∘ e) x) ![w ((ι ∘ e) x),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ e) x (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ e) x Complex.I]) :
    H.IsCooriented o (ι ∘ e) (ι '' Vᶜ) := by
  intro x _
  set q := ι (e x)
  let A := (hι.isLocalDiffeomorph (e x)).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨c, hc0, hc⟩ := Manifold.exists_curve_hasMFDerivAt (I := 𝓡 3) (e x) (A.symm (w q))
  have hγ := ((hι.contMDiff.mdifferentiableAt (x := c 0) (by simp)).hasMFDerivAt.comp (0 : ℝ) hc)
  rw [hc0] at hγ
  have hγ1 : (mfderiv 𝓘(ℝ) (𝓡∂ 3) (ι ∘ c) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = w q := by
    rw [hγ.mfderiv]
    show mfderiv (𝓡 3) (𝓡∂ 3) ι (e x) ((1 : ℝ) • A.symm (w q)) = _
    rw [one_smul]
    exact A.apply_symm_apply (w q)
  obtain ⟨b, hb, hbo⟩ : IsPositiveFrame o q ![mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ e) x (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ e) x Complex.I, w q] := by
    have h := hframe x
    rw [isPositiveFrame_iff_det] at h ⊢
    refine lt_of_lt_of_eq h (congrArg _ ?_)
    exact (spaceDet_rotate _ _ _).symm
  refine ⟨ι ∘ c, b, congrArg ι hc0, ?_, hγ.mdifferentiableAt, ?_, ?_, ?_, hbo⟩
  · have hd : HasDerivAt (f ∘ (ι ∘ c))
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) 0 := by
      have hm := (hf.mdifferentiableAt (x := (ι ∘ c) 0) (by simp)).hasMFDerivAt.comp (0 : ℝ) hγ
      rw [show (ι ∘ c) 0 = q from congrArg ι hc0] at hm
      have hl : HasFDerivAt (f ∘ (ι ∘ c))
          ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q).comp
            (mfderiv 𝓘(ℝ) (𝓡∂ 3) (ι ∘ c) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))) 0 := by
        rw [hγ.mfderiv]
        exact hasMFDerivAt_iff_hasFDerivAt.1 hm
      refine hl.hasDerivAt.congr_deriv ?_
      exact congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q) hγ1
    filter_upwards [(hd.tendsto_slope_zero_right).eventually (lt_mem_nhds (hw x)),
      self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    simp only [comp_apply, zero_add, hc0, show f (ι (e x)) = 0 from hzero x, sub_zero,
      smul_eq_mul] at ht
    exact mem_image_of_mem ι (hV _ (pos_of_mul_pos_right ht (inv_nonneg.2 ht0.le)))
  · exact (hb _).trans hγ1.symm
  all_goals exact hb _

end FloerTheory.BorderedSides

end

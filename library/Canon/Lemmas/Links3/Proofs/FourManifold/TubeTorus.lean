/-
The tori of a family of framed tori are smoothly embedded.
-/
import Canon.Lemmas.DiscEmbedding.Good.DualSystem
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleStage
import Canon.Lemmas.Links3.FourManifold.TorusTube
import Canon.Models.CircleEmbedding.PlaneCircle

/-!
# The tori of a tube

A tube whose periods are the Gaussian integers is a family of tori, one over each fibre coordinate.
Here each of them is parametrised by two circles, and it is shown to be smoothly embedded and
framed.

## Main results

* `Published3.Links.TubeTorus.slice_exp`: the torus in the coordinates of the tube.
* `Published3.Links.TubeTorus.isSmoothEmbedding_slice`: it is smoothly embedded.
* `Published3.Links.TubeTorus.exists_framing_slice`: it is framed.
-/

open Set Complex Function DiscEmbedding
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Published3.Links.TubeTorus

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M]

/-! ### Immersions given by a chart -/

/-- The inner part of the range of a model with corners, as a chart of the model space. -/
def innerChart (J : ModelWithCorners ℝ EM HM) : OpenPartialHomeomorph EM HM where
  toFun := J.symm
  invFun := J
  source := interior (range J)
  target := J ⁻¹' interior (range J)
  map_source' v hv := by
    rwa [mem_preimage, J.right_inv (interior_subset hv)]
  map_target' _ hx := hx
  left_inv' _ hv := J.right_inv (interior_subset hv)
  right_inv' x _ := J.left_inv x
  open_source := isOpen_interior
  open_target := isOpen_interior.preimage J.continuous
  continuousOn_toFun := J.continuous_symm.continuousOn
  continuousOn_invFun := J.continuous.continuousOn

variable {E₀ E F : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N]

/-- A map that is a linear inclusion in a chart, followed by a local diffeomorphism into the
interior of a manifold, is an immersion. -/
theorem isImmersionAtOfComplement_of_chart [IsManifold J ∞ M] [IsManifold I ∞ N] {f : N → M} {x : N}
    {φ : OpenPartialHomeomorph N H} (hφ : φ ∈ IsManifold.maximalAtlas I ∞ N) (hx : x ∈ φ.source)
    (hx0 : φ.extend I x ≠ 0) (e : (E × F) ≃L[ℝ] E₀) {R : E₀ → M} {q : E₀}
    (hR : IsLocalDiffeomorphAt 𝓘(ℝ, E₀) J ∞ R (q + e (φ.extend I x, 0)))
    (hf : ∀ y ∈ φ.source, f y = R (q + e (φ.extend I y, 0))) :
    Manifold.IsImmersionAtOfComplement F I J ∞ f x := by
  let A : E₀ ≃L[ℝ] EM := hR.mfderivToContinuousLinearEquiv (by simp)
  have hne : A (e (φ.extend I x, 0)) ≠ 0 := fun h =>
    hx0 (congrArg Prod.fst (e.injective ((A.injective (h.trans (map_zero A).symm)).trans
      (map_zero e).symm)))
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ interior (range J), v ≠ 0 := by
    have : Nontrivial EM := ⟨_, _, hne⟩
    have := Module.punctured_nhds_neBot ℝ EM 0
    exact (dense_compl_singleton (0 : EM)).inter_open_nonempty _ isOpen_interior J.nonempty_interior
  obtain ⟨B, hB⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hne hv0
  let L : E₀ ≃L[ℝ] EM := A.trans B
  obtain ⟨Ψ, hxΨ, hΨ⟩ := hR
  let aff : E₀ ≃ₜ EM := (Homeomorph.subRight q).trans L.toHomeomorph
  let χ : OpenPartialHomeomorph M HM :=
    Ψ.toOpenPartialHomeomorph.symm ≫ₕ aff.toOpenPartialHomeomorph ≫ₕ innerChart J
  let O : Set E := {u | q + e (u, 0) ∈ Ψ.source ∧ L (e (u, 0)) ∈ interior (range J)}
  have hO : IsOpen O := (Ψ.open_source.preimage (f := fun u => q + e (u, 0)) (by fun_prop)).inter
    (isOpen_interior.preimage (f := fun u => L (e (u, 0))) (by fun_prop))
  have hs : IsOpen (φ.source ∩ φ.extend I ⁻¹' O) := by
    have h := (φ.continuousOn_extend (I := I)).isOpen_inter_preimage φ.isOpen_extend_source hO
    rwa [φ.extend_source] at h
  have hχ : χ ∈ IsManifold.maximalAtlas J ∞ M := by
    refine χ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · have h1 : ContMDiffOn J 𝓘(ℝ, EM) ∞ (fun m => L (Ψ.invFun m - q)) Ψ.target :=
        (L.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
          Ψ.contMDiffOn_invFun
      exact J.contMDiffOn_symm.comp (h1.mono fun m hm => hm.1) fun m hm =>
        interior_subset (s := range J) hm.2.2
    · have h1 : ContMDiff J 𝓘(ℝ, E₀) ∞ (fun h : HM => L.symm (J h) + q) :=
        (L.symm.contDiff.add contDiff_const).contMDiff.comp J.contMDiff
      exact Ψ.contMDiffOn_toFun.comp h1.contMDiffOn fun m hm => hm.2
  have key : ∀ y ∈ φ.source ∩ φ.extend I ⁻¹' O,
      f y ∈ χ.source ∧ J (χ (f y)) = L (e (φ.extend I y, 0)) := by
    rintro y ⟨hy, h1, h2⟩
    have h3 : Ψ.invFun (f y) - q = e (φ.extend I y, 0) := by
      rw [hf y hy, hΨ h1]
      exact sub_eq_of_eq_add' (Ψ.left_inv' h1)
    have h4 : aff (Ψ.invFun (f y)) = L (e (φ.extend I y, 0)) := congrArg L h3
    refine ⟨⟨?_, trivial, ?_⟩, ?_⟩
    · rw [hf y hy, hΨ h1]
      exact Ψ.map_source' h1
    · change aff (Ψ.invFun (f y)) ∈ interior (range J)
      rwa [h4]
    · change J (J.symm (aff (Ψ.invFun (f y)))) = _
      rw [h4]
      exact J.right_inv (interior_subset h2)
  have hxO : x ∈ φ.source ∩ φ.extend I ⁻¹' O := ⟨hx, hxΨ, by
    change B (A _) ∈ _
    rwa [hB]⟩
  let ψ : OpenPartialHomeomorph N H := φ.restr (φ.source ∩ φ.extend I ⁻¹' O)
  have hψ : ψ.source ⊆ φ.source ∩ φ.extend I ⁻¹' O := fun y hy => interior_subset hy.2
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts (e.trans L) ψ χ
    ⟨hx, by rwa [hs.interior_eq]⟩ (key x hxO).1 (restr_mem_maximalAtlas _ hφ hs) hχ
    (fun y hy => (key y (hψ hy)).1) fun u hu => ?_
  have h := (ψ.extend I).map_target hu
  rw [ψ.extend_source] at h
  have h1 : φ.extend I ((ψ.extend I).symm u) = u := (ψ.extend I).right_inv hu
  exact (key _ (hψ h)).2.trans (congrArg (fun u => L (e (u, 0))) h1)

/-! ### The tori of a tube -/

variable {R : ℂ × ℂ → M} {w : ℂ}

/-- The torus over the fibre coordinate `w`, parametrised by two circles. -/
def slice (R : ℂ × ℂ → M) (w : ℂ) (p : Circle × Circle) : M :=
  R (⟨arg p.1 / (2 * π), arg p.2 / (2 * π)⟩, w)

/-- The torus in the coordinates of the tube. -/
theorem slice_exp (hR : IsTube J gaussLattice R) (w : ℂ) (a b : ℝ) :
    slice R w (Circle.exp a, Circle.exp b) = R (⟨a / (2 * π), b / (2 * π)⟩, w) := by
  have h (x : ℝ) : ∃ m : ℤ, x / (2 * π) - arg (Circle.exp x) / (2 * π) = m := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x)).symm
    refine ⟨m, ?_⟩
    rw [← sub_div, sub_eq_of_eq_add' hm]
    field_simp
  exact (hR.eq_iff _ _).2 ⟨rfl, mem_gaussLattice.2 ⟨h a, h b⟩⟩

/-- The torus in the coordinates of the tube, whose periods are `1` and `i`. -/
theorem slice_exp_two_pi (hR : IsTube J gaussLattice R) (z w : ℂ) :
    slice R w (Circle.exp (2 * π * z.re), Circle.exp (2 * π * z.im)) = R (z, w) := by
  refine (slice_exp hR w _ _).trans (congrArg R (Prod.ext (Complex.ext ?_ ?_) rfl)) <;>
    exact mul_div_cancel_left₀ _ (by positivity)

omit [TopologicalSpace M] in
/-- The torus passes through the point `0` at `1`. -/
theorem slice_one (R : ℂ × ℂ → M) (w : ℂ) : slice R w 1 = R (0, w) :=
  congrArg R (Prod.ext (Complex.ext (by simp) (by simp)) rfl)

/-- Different points of the tori are different. -/
theorem slice_eq_iff (hR : IsTube J gaussLattice R) {w w' : ℂ} {p q : Circle × Circle} :
    slice R w p = slice R w' q ↔ w = w' ∧ p = q := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨h1, h2⟩ := (hR.eq_iff _ _).1 h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 h2
  have h3 {x y : Circle} {m : ℤ} (h : arg y / (2 * π) - arg x / (2 * π) = m) : x = y := by
    rw [← Circle.exp_arg x, ← Circle.exp_arg y]
    refine (Circle.exp_eq_exp.2 ⟨m, ?_⟩).symm
    rw [← h]
    field_simp
    ring
  exact ⟨h1, Prod.ext (h3 hm) (h3 hn)⟩

/-- The angles of a torus and a fibre coordinate as coordinates of the tube. -/
def angles : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℂ) ≃L[ℝ] ℂ × ℂ :=
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).trans
      (.unitsEquivAut ℝ (.mk0 (2 * π)⁻¹ (by positivity))))
  ((e.prodCongr e).trans equivRealProdCLM.symm).prodCongr (.refl ℝ ℂ)

/-- The value of the coordinates. -/
theorem angles_apply (a b : ℝ) (w : ℂ) :
    angles ((!₂[a], !₂[b]), w) = (⟨a / (2 * π), b / (2 * π)⟩, w) := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · rfl
  · rfl

/-- The tori of a tube are immersed. -/
theorem isImmersionAtOfComplement_slice [CompleteSpace EM] [IsManifold J ∞ M]
    (hR : IsTube J gaussLattice R) (w : ℂ) (p : Circle × Circle) :
    Manifold.IsImmersionAtOfComplement ℂ ((𝓡 1).prod (𝓡 1)) J ∞ (slice R w) p := by
  let c (x : Circle) : Circle := x * Circle.exp (-1)
  have hπ := Real.two_le_pi
  have hc (x : Circle) : (c x)⁻¹ * x = Circle.exp 1 := by
    rw [mul_inv, Circle.exp_neg, inv_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have harg : arg (Circle.exp 1) = 1 := Circle.arg_exp (by linarith) (by linarith)
  let φ := (KnotEmbedding.angleChartAt (c p.1)).prod (KnotEmbedding.angleChartAt (c p.2))
  have hφ : φ ∈ IsManifold.maximalAtlas ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle) :=
    IsManifold.mem_maximalAtlas_prod (KnotEmbedding.angleChartAt_mem_maximalAtlas _)
      (KnotEmbedding.angleChartAt_mem_maximalAtlas _)
  have hx (x : Circle) : x ∈ (KnotEmbedding.angleChartAt (c x)).source := by
    refine ⟨trivial, ?_⟩
    change (((c x)⁻¹ * x : Circle) : ℂ) ∈ slitPlane
    rw [hc, mem_slitPlane_iff_arg, harg]
    exact ⟨by linarith, Circle.coe_ne_zero _⟩
  refine isImmersionAtOfComplement_of_chart hφ ⟨hx p.1, hx p.2⟩ (fun h => ?_) angles
    (R := R) (q := (⟨arg (c p.1) / (2 * π), arg (c p.2) / (2 * π)⟩, w))
    (hR.isLocalDiffeomorphAt _) fun y hy => ?_
  · have h1 : arg ((c p.1)⁻¹ * p.1 : Circle) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => v.1 0) h
    rw [hc, harg] at h1
    exact one_ne_zero h1
  · have h1 (x y : Circle) : Circle.exp (arg (c x) + arg ((c x)⁻¹ * y : Circle)) = y := by
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_inv_cancel_left]
    have h2 := slice_exp hR w (arg (c p.1) + arg ((c p.1)⁻¹ * y.1 : Circle))
      (arg (c p.2) + arg ((c p.2)⁻¹ * y.2 : Circle))
    rw [h1, h1] at h2
    refine h2.trans (congrArg R ?_)
    refine Eq.trans ?_ (congrArg _ (angles_apply (arg ((c p.1)⁻¹ * y.1 : Circle))
      (arg ((c p.2)⁻¹ * y.2 : Circle)) 0).symm)
    refine Prod.ext (Complex.ext ?_ ?_) (add_zero w).symm <;> exact add_div _ _ _

/-- **The tori of a tube** are smoothly embedded. -/
theorem isSmoothEmbedding_slice [CompleteSpace EM] [IsManifold J ∞ M] [T2Space M]
    (hR : IsTube J gaussLattice R) (w : ℂ) :
    Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) J ∞ (slice R w) := by
  have h : Manifold.IsImmersionOfComplement ℂ ((𝓡 1).prod (𝓡 1)) J ∞ (slice R w) :=
    isImmersionAtOfComplement_slice hR w
  exact ⟨h.isImmersion, (h.contMDiff.continuous.isClosedEmbedding fun p q h =>
    ((slice_eq_iff hR).1 h).2).isEmbedding⟩

/-- **The tori of a tube** are framed by the fibre coordinate. -/
theorem exists_framing_slice [CompleteSpace EM] [IsManifold J ∞ M] (hR : IsTube J gaussLattice R)
    (w : ℂ) : ∃ F : (Circle × Circle) × ℂ → M,
      IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) J ∞ F ∧ Injective F ∧
        ∀ p, F (p, 0) = slice R w p :=
  ⟨fun q => slice R (w + q.2) q.1, DualTorusModel.isLocalDiffeomorph_of_lift
    (by positivity : 2 * π ≠ 0) (hR.translate_snd w).isLocalDiffeomorphAt
    fun z v => slice_exp_two_pi hR z (w + v), fun q q' h =>
      let ⟨h1, h2⟩ := (slice_eq_iff hR).1 h
      Prod.ext h2 (add_left_cancel h1), fun p => congrArg (slice R · p) (add_zero w)⟩

end Published3.Links.TubeTorus

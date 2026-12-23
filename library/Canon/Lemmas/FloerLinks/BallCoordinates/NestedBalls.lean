/-
Nested balls as the unit ball and the ball of half the radius.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.FloerLinks.BallCoordinates.DiscTheorem
import Canon.Lemmas.FloerLinks.BallCoordinates.Parametrisation
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.SphereFrame

/-!
# Nested balls

By the disc theorem the outer ball of a morphism of linked balls is the unit ball in such a way
that the inner ball is the concentric ball of half the radius.

## Main results

* `FloerLinks.Ball.exists_diffeomorph_pt`: a diffeomorphism of `ℝ⁴` that keeps the closed ball
  restricts to one of the ball.
* `FloerLinks.Ball.exists_nested_diffeomorph`: the outer ball with the inner one in it.
* `FloerLinks.Ball.nested_images`, `FloerLinks.Ball.nested_norms`: the inner ball, the region
  outside it and the two spheres in these coordinates.
-/

open Set Function Metric Module Manifold FoamCat
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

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

/-- A diffeomorphism of four-space that keeps the closed unit ball restricts to the ball. -/
theorem exists_diffeomorph_pt (G : E₄ ≃ₘ⟮𝓡 4, 𝓡 4⟯ E₄) (hG : ∀ x, ‖G x‖ ≤ 1 ↔ ‖x‖ ≤ 1) :
    ∃ g : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ UnitBall.Pt,
      ∀ q, UnitBall.val (g q) = G (UnitBall.val q) := by
  have hG' : ∀ x, ‖G.symm x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by
    rw [← hG, G.apply_symm_apply]
  have h1 : ∀ q : UnitBall.Pt, ‖G (UnitBall.val q)‖ ≤ 1 := fun q =>
    (hG _).2 (UnitBall.norm_val_le q)
  have h2 : ∀ q : UnitBall.Pt, ‖G.symm (UnitBall.val q)‖ ≤ 1 := fun q =>
    (hG' _).2 (UnitBall.norm_val_le q)
  refine ⟨⟨⟨fun q => UnitBall.retract (G (UnitBall.val q)),
    fun q => UnitBall.retract (G.symm (UnitBall.val q)), fun q => UnitBall.val_injective ?_,
    fun q => UnitBall.val_injective ?_⟩, ?_, ?_⟩, fun q => UnitBall.coe_retract (h1 q)⟩
  · simp [UnitBall.coe_retract (h1 q), UnitBall.coe_retract, UnitBall.norm_val_le]
  · simp [UnitBall.coe_retract (h2 q), UnitBall.coe_retract, UnitBall.norm_val_le]
  · exact UnitBall.contMDiffOn_retract.comp_contMDiff
      (G.contMDiff.comp UnitBall.contMDiff_val) fun q => mem_closedBall_zero_iff.2 (h1 q)
  · exact UnitBall.contMDiffOn_retract.comp_contMDiff
      (G.symm.contMDiff.comp UnitBall.contMDiff_val) fun q => mem_closedBall_zero_iff.2 (h2 q)

/-- A point of the unit ball is interior when its norm is less than one. -/
theorem mem_interior_pt_iff {q : UnitBall.Pt} :
    q ∈ (𝓡∂ 4).interior UnitBall.Pt ↔ ‖UnitBall.val q‖ < 1 := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
  show ¬ (𝓡∂ 4).IsBoundaryPoint q ↔ _
  rw [UnitBall.isBoundaryPoint_iff]
  exact ⟨fun h => (UnitBall.norm_val_le q).lt_of_ne h, fun h => h.ne⟩

/-- **Nested balls.**  The outer ball is positively the unit ball so that the inner ball, also
positively a unit ball, is the ball of half the radius. -/
theorem exists_nested_diffeomorph {X Y : BallLink} {framed : Bool} (f : BallCobordism X Y framed) :
    ∃ (P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) (Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space),
      UnitBall.orientation.Preserves Y.orientation P ∧
        UnitBall.orientation.Preserves X.orientation Q ∧
          ∀ q, P (UnitBall.half q) = f.embedding (Q q) := by
  obtain ⟨PX, hX⟩ := exists_preserves_diffeomorph X
  obtain ⟨PY, hY⟩ := exists_preserves_diffeomorph Y
  have hY' : Y.orientation.Preserves UnitBall.orientation PY.symm :=
    hY.of_inverse PY.apply_symm_apply (PY.contMDiff.mdifferentiable (by simp))
      (PY.symm.contMDiff.mdifferentiable (by simp))
  set gm : UnitBall.Pt → UnitBall.Pt := fun q => PY.symm (f.embedding (PX q))
  have hgm : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ gm :=
    PY.symm.contMDiff.comp (f.contMDiff_embedding'.comp PX.contMDiff)
  have hgo : UnitBall.orientation.Preserves UnitBall.orientation gm := fun q =>
    (hY' _).comp ((f.preserves_embedding' _).comp (hX q)
        ((f.contMDiff_embedding' _).mdifferentiableAt (by simp))
        ((PX.contMDiff q).mdifferentiableAt (by simp)))
      ((PY.symm.contMDiff _).mdifferentiableAt (by simp))
      (((f.contMDiff_embedding'.comp PX.contMDiff) q).mdifferentiableAt (by simp))
  have hgint : ∀ q, ‖UnitBall.val (gm q)‖ < 1 := fun q => mem_interior_pt_iff.1 <| by
    rw [← Brouwer.image_interior_of_homeomorph (𝓡∂ 4) (𝓡∂ 4) PY.symm.toHomeomorph]
    exact mem_image_of_mem _ (f.range_subset_interior' ⟨_, rfl⟩)
  -- the inner ball read in the space
  set e : E₄ → E₄ := fun x => UnitBall.val (gm (UnitBall.retract x))
  have hes : ContDiffOn ℝ ∞ e (closedBall 0 1) := contMDiffOn_iff_contDiffOn.1
    ((UnitBall.contMDiff_val.comp hgm).comp_contMDiffOn UnitBall.contMDiffOn_retract)
  have hu : ∀ {x : E₄}, x ∈ closedBall (0 : E₄) 1 →
      UniqueMDiffWithinAt (𝓡 4) (closedBall (0 : E₄) 1) x := fun hx =>
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [interior_closedBall]) _ hx)
  have hde : ∀ x ∈ closedBall (0 : E₄) 1, ∀ w, fderivWithin ℝ e (closedBall 0 1) x w =
      UnitBall.dVal (gm (UnitBall.retract x))
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) gm (UnitBall.retract x)
          (mfderivWithin (𝓡 4) (𝓡∂ 4) UnitBall.retract (closedBall 0 1) x w)) := fun x hx w => by
    have h := mfderiv_comp_mfderivWithin (I' := 𝓡∂ 4) (I'' := 𝓡 4) (g := UnitBall.val ∘ gm) x
      (((UnitBall.contMDiff_val.comp hgm) _).mdifferentiableAt (by simp))
      ((UnitBall.contMDiffOn_retract x hx).mdifferentiableWithinAt (by simp)) (hu hx)
    rw [mfderivWithin_eq_fderivWithin, mfderiv_comp _
      ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
      ((hgm _).mdifferentiableAt (by simp))] at h
    exact DFunLike.congr_fun h w
  have hebij : ∀ x ∈ closedBall (0 : E₄) 1,
      Bijective (fderivWithin ℝ e (closedBall 0 1) x) := fun x hx => by
    obtain ⟨A, hA, -⟩ := hgo (UnitBall.retract x)
    have hinj : Injective (fderivWithin ℝ e (closedBall 0 1) x) := fun v w h => by
      rw [hde x hx, hde x hx, ← hA, ← hA] at h
      have := A.injective ((UnitBall.bijective_mfderiv_val _).1 h)
      rw [← UnitBall.mfderiv_val_retract (mem_closedBall_zero_iff.1 hx) v, this,
        UnitBall.mfderiv_val_retract (mem_closedBall_zero_iff.1 hx) w]
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderivWithin ℝ e (closedBall 0 1) x).toLinearMap) hinj⟩
  have hdet : 0 < LinearMap.det (fderivWithin ℝ e (closedBall 0 1) 0 : E₄ →ₗ[ℝ] E₄) := by
    have h0 : (0 : E₄) ∈ closedBall (0 : E₄) 1 := mem_closedBall_self zero_le_one
    obtain ⟨b, hb, hbo⟩ := UnitBall.exists_positive_basis (mem_closedBall_zero_iff.1 h0)
    obtain ⟨c, hco, hc⟩ := exists_basis_of_preservesAt (hgo _) rfl b hbo
    have hp := UnitBall.det_pos_of_positive_basis
      (v := fun i => c (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i))
      (fun i => rfl) hco
    rw [show (fun i => UnitBall.dVal _ (c (Fin.cast
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i))) =
      (fderivWithin ℝ e (closedBall 0 1) 0 : E₄ →ₗ[ℝ] E₄) ∘
        ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis from funext fun i => by
      rw [comp_apply, ContinuousLinearMap.coe_coe, hde 0 h0, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, ← hb i, hc]
      simp, Basis.det_comp, Basis.det_self, mul_one] at hp
    exact hp
  have heinj : InjOn e (closedBall 0 1) := fun x hx y hy h => by
    refine UnitBall.injOn_retract hx hy (PX.injective (f.injective_embedding' ?_))
    exact PY.symm.injective (UnitBall.val_injective h)
  obtain ⟨G, ⟨r, hr, hGr⟩, hGe⟩ := exists_diffeomorph_half_smul_eq hes heinj hebij hdet
    fun x _ => mem_ball_zero_iff.2 (hgint _)
  have hG : ∀ x, ‖G x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by
    constructor <;> intro h <;> by_contra hx
    · rw [hGr x (hr.le.trans (not_le.1 hx).le)] at h
      exact hx h
    · rw [← G.injective (hGr (G x) (hr.le.trans (not_le.1 hx).le))] at h
      exact hx h
  obtain ⟨g, hg⟩ := exists_diffeomorph_pt G hG
  have hgh : ∀ q, g (UnitBall.half q) = gm q := fun q => UnitBall.val_injective <| by
    rw [hg, UnitBall.coe_half, hGe _ (mem_closedBall_zero_iff.2 (UnitBall.norm_val_le q))]
    show UnitBall.val (gm (UnitBall.retract (UnitBall.val q))) = _
    rw [show UnitBall.retract (UnitBall.val q) = q from
      UnitBall.val_injective (UnitBall.coe_retract (UnitBall.norm_val_le q))]
  have hPh : ∀ q, g.trans PY (UnitBall.half q) = f.embedding (PX q) := fun q =>
    (congrArg PY (hgh q)).trans (PY.apply_symm_apply _)
  refine ⟨g.trans PY, PX, (hY.comp ?_ (PY.contMDiff.mdifferentiable (by simp))
    (g.contMDiff.mdifferentiable (by simp))), hX, hPh⟩
  -- the diffeomorphism of the ball is the identity near the boundary
  have hnear : ∀ q, r < ‖UnitBall.val q‖ →
      UnitBall.orientation.PreservesAt UnitBall.orientation g q := fun q hq => by
    have he : ⇑g =ᶠ[𝓝 q] id := by
      filter_upwards [(isOpen_lt continuous_const
        (UnitBall.contMDiff_val.continuous.norm)).mem_nhds hq] with y hy
      exact UnitBall.val_injective ((hg y).trans (hGr _ (le_of_lt hy)))
    exact (Manifold.Orientation.Preserves.id _ q).congr_of_eventuallyEq he.symm
  intro q
  have : ConnectedSpace UnitBall.Pt := isConnected_iff_connectedSpace.1
    ((convex_closedBall (0 : E₄) 1).isPathConnected ⟨0, by simp⟩).isConnected
  exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
    isPreconnected_univ (g.contMDiff.of_le (by simp)).contMDiffOn
    (fun y _ => (g.mfderivToContinuousLinearEquiv (by simp) y).bijective)
    (mem_univ (UnitBall.retract (EuclideanSpace.single 0 1)))
    (hnear _ (by rw [UnitBall.coe_retract (by simp)]; simpa using hr)) (mem_univ q)

/-- The outer boundary and the inner ball of nested balls. -/
theorem nested_images {X Y : BallLink} {framed : Bool} {f : BallCobordism X Y framed}
    {P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} {Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space}
    (h : ∀ q, P (UnitBall.half q) = f.embedding (Q q)) :
    P '' (UnitBall.half '' (𝓡∂ 4).interior UnitBall.Pt) =
        f.embedding '' (𝓡∂ 4).interior X.space ∧
      P '' (UnitBall.half '' (𝓡∂ 4).boundary UnitBall.Pt) =
        f.embedding '' (𝓡∂ 4).boundary X.space := by
  constructor <;> rw [image_image] <;> simp only [h] <;> rw [← image_image f.embedding Q]
  · exact congrArg _ (Brouwer.image_interior_of_homeomorph (𝓡∂ 4) (𝓡∂ 4) Q.toHomeomorph)
  · exact congrArg _ (Brouwer.image_boundary_of_homeomorph (𝓡∂ 4) (𝓡∂ 4) Q.toHomeomorph)

/-- In these coordinates the region outside the inner ball is that of norm at least one half, and
the inner sphere that of norm one half. -/
theorem nested_norms {X Y : BallLink} {framed : Bool} {f : BallCobordism X Y framed}
    {P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} {Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space}
    (h : ∀ q, P (UnitBall.half q) = f.embedding (Q q)) (y : Y.space) :
    (y ∈ (f.embedding '' (𝓡∂ 4).interior X.space)ᶜ ↔ 1 / 2 ≤ ‖UnitBall.val (P.symm y)‖) ∧
      (y ∈ f.embedding '' (𝓡∂ 4).boundary X.space ↔ ‖UnitBall.val (P.symm y)‖ = 1 / 2) ∧
      (y ∈ (𝓡∂ 4).boundary Y.space ↔ ‖UnitBall.val (P.symm y)‖ = 1) := by
  have hP : Injective (⇑P) := P.injective
  obtain ⟨q, rfl⟩ : ∃ q, P q = y := ⟨P.symm y, P.apply_symm_apply y⟩
  obtain ⟨hi, hb⟩ := nested_images h
  rw [P.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_compl_iff, ← hi, hP.mem_set_image, UnitBall.image_half_interior]
    exact ⟨fun h => le_of_not_gt h, fun h => h.not_gt⟩
  · rw [← hb, hP.mem_set_image, UnitBall.image_half_boundary]
    rfl
  · rw [← Brouwer.image_boundary_of_homeomorph (𝓡∂ 4) (𝓡∂ 4) P.toHomeomorph]
    exact hP.mem_set_image.trans (UnitBall.isBoundaryPoint_iff q)

end FloerLinks.Ball

end

/-
A sphere with class a generator meets some cocore transversally in signs that add up to minus one.
-/
import Canon.Lemmas.Kirby.ExoticTrace.CocoreSurface.CoreClass
import Canon.Lemmas.Kirby.ZeroTrace.Boundary
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SingularHomology.EuclideanDegree
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The signed count of the points on a cocore

By Sard's theorem a sphere in the interior of a trace meets a cocore arbitrarily near to the middle
one transversally, in finitely many points.  The class of the cocore chart on the sphere is the
sum of their signs times one fixed class, so the signs add up to a unit if the class of the sphere
goes to a generator; conjugating the plane of the sphere makes the sum equal to minus one.

## Main results

* `Kirby.ExoticTrace.isLocalDiffeomorphAt_handleInv`: the coordinates of the open handle.
* `Kirby.ExoticTrace.exists_transverse_cocore`: the sphere, the cocore and the points.
-/

open Set Metric Function Filter CategoryTheory AlgebraicTopology MeasureTheory
open scoped Topology ContDiff Manifold ComplexConjugate

noncomputable section

namespace Kirby.ExoticTrace

/-- The open handle. -/
abbrev openBox : Set (ℂ × ℂ) := ball 0 1 ×ˢ ball 0 1

/-- The Jacobian determinant of a map of the plane. -/
abbrev jacobian (g : ℂ → ℂ) (z : ℂ) : ℝ := (fderiv ℝ g z).det

/-- The sphere read with the conjugate coordinate. -/
def InteriorSphere.conjugate {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] (S : InteriorSphere W) : InteriorSphere W where
  toFun := S.toFun ∘ OnePoint.map conj
  goodAt_coe z := GoodAt.comp (g := fun z : ℂ => S.toFun z) (h := fun z : ℂ => conj z)
    (S.goodAt_coe _) Complex.conjCLE.contDiff.contDiffAt (by
      rw [show (fun z : ℂ => conj z) = Complex.conjCLE from rfl, Complex.conjCLE.fderiv]
      exact Complex.conjCLE.injective)
  goodAt_inf := by
    have e : (S.toFun ∘ OnePoint.map conj) ∘ infChart =
        (S.toFun ∘ infChart) ∘ fun z : ℂ => conj z := by
      funext w
      rcases eq_or_ne w 0 with rfl | hw
      · simp [infChart_zero, OnePoint.map_infty]
      · simp [infChart_of_ne_zero hw, infChart_of_ne_zero
          (show conj w ≠ 0 by simpa using hw), OnePoint.map_some]
    rw [e]
    refine GoodAt.comp (by rw [map_zero]; exact S.goodAt_inf) Complex.conjCLE.contDiff.contDiffAt ?_
    rw [show (fun z : ℂ => conj z) = Complex.conjCLE from rfl, Complex.conjCLE.fderiv]
    exact Complex.conjCLE.injective
  injective := S.injective.comp (Option.map_injective (starRingEnd ℂ).injective)
  mem_interior x := S.mem_interior _

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] (G : TraceGluing T W)

include G in
/-- An interior point of the closed handle is off its free side. -/
theorem norm_snd_lt_one {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ ≤ 1)
    (h : (𝓡∂ 4).IsInteriorPoint (G.handle q)) : ‖q.2‖ < 1 := by
  refine h2.lt_of_ne fun e => ?_
  have hb := G.handle_mem_boundary h1 e
  rw [← ModelWithCorners.compl_interior] at hb
  exact hb h

include G in
/-- In the open handle the map of the handle is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_handle {q : ℂ × ℂ} (h1 : ‖q.1‖ < 1) (h2 : ‖q.2‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ G.handle q := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
      (show q ∈ openBox from ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩)] with y hy
    exact (goodAt_handle G (mem_ball_zero_iff.1 hy.1) (mem_ball_zero_iff.1 hy.2)).1
  · have hinj := (goodAt_handle G h1 h2).2
    let A : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) G.handle q).toLinearMap
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A)
      (by simp [Complex.finrank_real_complex])).1 hinj⟩

include G in
/-- The image of the open handle is open. -/
theorem isOpen_image_openBox : IsOpen (G.handle '' openBox) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt (isOpen_ball.prod isOpen_ball) fun _ hq =>
    isLocalDiffeomorphAt_handle G (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq.2)

include G in
/-- The coordinates of the open handle are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_handleInv {x : W} (hx : x ∈ G.handle '' openBox) :
    IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (handleInv G) x := by
  have hsub : openBox ⊆ closedBox := prod_mono ball_subset_closedBall ball_subset_closedBall
  obtain ⟨q, hq, rfl⟩ := hx
  have hinv := Manifold.isLocalDiffeomorphAt_invFunOn (isOpen_ball.prod isOpen_ball)
    (G.injOn_handle.mono hsub) hq
    (isLocalDiffeomorphAt_handle G (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq.2))
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hinv ?_
  filter_upwards [(isOpen_image_openBox G).mem_nhds ⟨q, hq, rfl⟩] with y hy
  obtain ⟨q', hq', rfl⟩ := hy
  rw [(G.injOn_handle.mono hsub).leftInvOn_invFunOn hq']
  exact (handleInv_handle G (mem_ball_zero_iff.1 hq'.1).le (mem_ball_zero_iff.1 hq'.2).le).symm

/-- The first handle coordinate along a sphere. -/
def cocoreCoord (S : InteriorSphere W) (z : ℂ) : ℂ := (handleInv G (S.toFun z)).1

include G in
/-- The first handle coordinate is smooth where the sphere is in the open handle. -/
theorem contDiffAt_cocoreCoord (S : InteriorSphere W) {z : ℂ}
    (hz : S.toFun z ∈ G.handle '' openBox) : ContDiffAt ℝ ∞ (cocoreCoord G S) z := by
  have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun w : ℂ => handleInv G (S.toFun w)) z :=
    (isLocalDiffeomorphAt_handleInv G hz).contMDiffAt.comp z (S.goodAt_coe z).1
  exact contDiffAt_fst.comp z h.contDiffAt

include G in
/-- The part of the sphere over the handle without its attaching region is in the open handle. -/
theorem mem_openBox_of_mem_freeBox (S : InteriorSphere W) {x : OnePoint ℂ}
    (hx : S.toFun x ∈ G.handle '' freeBox) : S.toFun x ∈ G.handle '' openBox := by
  obtain ⟨q, ⟨h1, h2⟩, e⟩ := hx
  refine ⟨q, ⟨h1, mem_ball_zero_iff.2 (norm_snd_lt_one G (mem_ball_zero_iff.1 h1).le
    (mem_closedBall_zero_iff.1 h2) ?_)⟩, e⟩
  rw [e]
  exact S.mem_interior x

/-- Near a point where the first coordinate is regular it stays on one side of the origin with
its differential. -/
theorem exists_ball_segment_ne_zero {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hd : jacobian g z ≠ 0) :
    ∃ ρ > 0, ∀ w ∈ ball z ρ, w ≠ z → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • (g w - g z) + s • fderiv ℝ g z (w - z) ≠ 0 := by
  set L := (fderiv ℝ g z).toContinuousLinearEquivOfDetNeZero hd
  set c : ℝ := ‖(L.symm : ℂ →L[ℝ] ℂ)‖ + 1
  have hc : 0 < c := by positivity
  obtain ⟨ρ, hρ, hρe⟩ := Metric.eventually_nhds_iff.1
    ((hg.hasFDerivAt.isLittleO).def (show 0 < 1 / (2 * c) by positivity))
  refine ⟨ρ, hρ, fun w hw hne s hs e => ?_⟩
  have he := hρe hw
  set v := w - z
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 : ‖v‖ ≤ (c - 1) * ‖fderiv ℝ g z v‖ := by
    have h := (L.symm : ℂ →L[ℝ] ℂ).le_opNorm (L v)
    rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h
    simpa [c, L] using h
  have h2 : fderiv ℝ g z v = -((1 - s) • (g w - g z - fderiv ℝ g z v)) := by
    rw [eq_neg_iff_add_eq_zero, ← e]
    module
  have h3 : ‖fderiv ℝ g z v‖ ≤ 1 / (2 * c) * ‖v‖ := by
    conv_lhs => rw [h2]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans he
  have h4 : (c - 1) * ‖fderiv ℝ g z v‖ ≤ c * (1 / (2 * c) * ‖v‖) :=
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h3 hc.le)
  rw [show c * (1 / (2 * c) * ‖v‖) = ‖v‖ / 2 by field_simp] at h4
  linarith

include G in
/-- **The sum of the signs.**  If a cocore is met only in the finitely many regular points `z i`
of the plane, the sum of their signs is a unit. -/
theorem isUnit_sum_signs (S : InteriorSphere W) {a₀ : ℂ} (ha : ‖a₀‖ < 1)
    (hS : Surjective (HomologicalComplex.homologyMap
          (singularChainMap ℤ (⟨S.toFun, S.continuous⟩ : C(OnePoint ℂ, W))) 2 ≫
        (cocoreChart G ha).localClass ℤ 2).hom)
    {I : Type} [Fintype I] (z : I → ℂ) (hz : Injective z)
    (hmem : ∀ x, S.toFun x ∈ (cocoreChart G ha).zeroSet ↔ ∃ i, x = (z i : OnePoint ℂ))
    (hreg : ∀ i, jacobian (cocoreCoord G S) (z i) ≠ 0) :
    IsUnit (∑ i, if 0 < jacobian (cocoreCoord G S) (z i) then (1 : ℤ) else -1) := by
  classical
  have := G.t2Space
  set σ : C(OnePoint ℂ, W) := ⟨S.toFun, S.continuous⟩
  set c := cocoreChart G ha
  set g := cocoreCoord G S
  have hzc : ∀ i, S.toFun (z i) ∈ c.zeroSet := fun i => (hmem _).2 ⟨i, rfl⟩
  have hzo : ∀ i, S.toFun (z i) ∈ G.handle '' openBox := fun i =>
    mem_openBox_of_mem_freeBox G S (c.zeroSet_subset (hzc i))
  have hgz : ∀ i, g (z i) = a₀ := fun i => by
    obtain ⟨b, hb, e⟩ := (mem_zeroSet_cocoreChart G ha).1 (hzc i)
    show (handleInv G (S.toFun (z i))).1 = a₀
    rw [← e, handleInv_handle G ha.le hb]
  have hρ : ∀ i, ∃ ρ > 0, ∀ w ∈ ball (z i) ρ, S.toFun w ∈ G.handle '' openBox ∧
      (w ≠ z i → ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • (g w - a₀) + s • fderiv ℝ g (z i) (w - z i) ≠ 0) := fun i => by
    obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_ball_segment_ne_zero
      ((contDiffAt_cocoreCoord G S (hzo i)).differentiableAt (by simp)) (hreg i)
    have hev : ∀ᶠ w : ℂ in 𝓝 (z i), S.toFun w ∈ G.handle '' openBox :=
      (S.goodAt_coe (z i)).1.continuousAt.preimage_mem_nhds
        ((isOpen_image_openBox G).mem_nhds (hzo i))
    obtain ⟨ρ₂, hρ₂, h₂⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun w hw => ⟨h₂ ((mem_ball.1 hw).trans_le (min_le_right _ _)),
      fun hne => ?_⟩⟩
    rw [← hgz i]
    exact h₁ w (ball_subset_ball (min_le_left _ _) hw) hne
  choose ρ hρ0 hρ using hρ
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ > 0, ∀ i j, i ≠ j → 2 * δ ≤ dist (z i) (z j) := by
    have hfin : ∀ p : I × I, ∀ᶠ δ : ℝ in 𝓝[>] 0, p.1 ≠ p.2 → 2 * δ ≤ dist (z p.1) (z p.2) :=
      fun p => by
        rcases eq_or_ne p.1 p.2 with h | h
        · exact .of_forall fun _ hne => absurd h hne
        · have : ∀ᶠ δ : ℝ in 𝓝 0, 2 * δ < dist (z p.1) (z p.2) :=
            (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
              (by simpa using dist_pos.2 (hz.ne h))
          exact (this.filter_mono nhdsWithin_le_nhds).mono fun δ hd _ => hd.le
    obtain ⟨δ, h1, h2⟩ := ((eventually_all.2 hfin).and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, fun i j h => h1 (i, j) h⟩
  set η : I → ℝ := fun i => min (ρ i) δ
  set V : I → Set (OnePoint ℂ) := fun i => ((↑) : ℂ → OnePoint ℂ) '' ball (z i) (η i)
  have hVo : ∀ i, IsOpen (V i) := fun i => OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hVbox : ∀ i, ∀ w ∈ ball (z i) (η i), S.toFun w ∈ G.handle '' openBox := fun i w hw =>
    (hρ i w (ball_subset_ball (min_le_left _ _) hw)).1
  have hsub : G.handle '' openBox ⊆ c.nhd :=
    image_mono (prod_mono subset_rfl ball_subset_closedBall)
  let c' : ZeroSetChart (OnePoint ℂ) (Fin 2 → ℝ) :=
    { nhd := σ ⁻¹' c.nhd
      isOpen_nhd := c.isOpen_nhd.preimage σ.continuous
      toMap := c.toMap.comp ⟨fun x => ⟨σ x, x.2⟩, by fun_prop⟩
      isClosed_zeroSet := by
        convert c.isClosed_zeroSet.preimage σ.continuous using 1
        ext x
        refine ⟨?_, fun h => ⟨⟨x, c.zeroSet_subset h⟩, (c.mem_zeroSet_iff _).1 h, rfl⟩⟩
        rintro ⟨y, hy, rfl⟩
        exact ⟨⟨σ y, y.2⟩, hy, rfl⟩ }
  have hc'z : ∀ x, x ∈ c'.zeroSet ↔ ∃ i, x = (z i : OnePoint ℂ) := fun x => by
    rw [← hmem]
    refine ⟨?_, fun h => ⟨⟨x, c.zeroSet_subset h⟩, (c.mem_zeroSet_iff _).1 h, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨⟨σ y, y.2⟩, hy, rfl⟩
  have hVc : ∀ i, V i ⊆ c'.nhd := by
    rintro i _ ⟨w, hw, rfl⟩
    exact hsub (hVbox i w hw)
  have hfin : c'.zeroSet.Finite :=
    (finite_range fun i => (z i : OnePoint ℂ)).subset fun x hx => by
      obtain ⟨i, rfl⟩ := (hc'z x).1 hx
      exact mem_range_self i
  have hcov : c'.zeroSet ⊆ ⋃ i, V i := fun x hx => by
    obtain ⟨i, rfl⟩ := (hc'z x).1 hx
    exact mem_iUnion.2 ⟨i, z i, mem_ball_self (lt_min (hρ0 i) hδ), rfl⟩
  let c₀ := c'.restrict (⋃ i, V i) (isOpen_iUnion hVo) (iUnion_subset hVc)
    (by rw [inter_eq_left.2 hcov]; exact c'.isClosed_zeroSet)
  let d : I → ZeroSetChart (OnePoint ℂ) (Fin 2 → ℝ) := fun i =>
    c'.restrict (V i) (hVo i) (hVc i) (hfin.subset inter_subset_left).isClosed
  have hdisj : Pairwise (Function.onFun Disjoint fun i => (d i).nhd) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    obtain rfl : w' = w := OnePoint.coe_injective e
    have h1 : dist w' (z i) < δ := (mem_ball.1 hw).trans_le (min_le_right _ _)
    have h2 : dist w' (z j) < δ := (mem_ball.1 hw').trans_le (min_le_right _ _)
    linarith [dist_triangle_left (z i) (z j) w', hδd i j hij]
  set u := (planeChart 0).localClass ℤ 2
  set sgn : I → ℤ := fun i => if 0 < jacobian g (z i) then 1 else -1
  -- each point contributes its sign
  have hd : ∀ i, (d i).localClass ℤ 2 = sgn i • u := fun i => by
    set L := fderiv ℝ g (z i)
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      LinearMap.toMatrix' (cplx.toLinearEquiv.conj (L : ℂ →ₗ[ℝ] ℂ))
    have hA : A.det = jacobian g (z i) := by
      rw [LinearMap.det_toMatrix', LinearEquiv.conj_apply]
      exact LinearMap.det_conj (L : ℂ →ₗ[ℝ] ℂ) cplx.toLinearEquiv
    let Acl : C(Fin 2 → ℝ, Fin 2 → ℝ) :=
      ⟨fun y => cplx (L (cplx.symm y)), cplx.continuous.comp (L.continuous.comp cplx.symm.continuous)⟩
    have hAcl : ∀ y, Acl y = A.mulVec y := fun y => by
      rw [LinearMap.toMatrix'_mulVec]
      rfl
    have hm : MapsTo Acl ({0}ᶜ : Set (Fin 2 → ℝ)) {0}ᶜ :=
      relativeHomology.mapsTo_mulVec (by rw [hA]; exact hreg i) hAcl
    have hVr : V i ⊆ (planeChart (z i)).nhd := by
      rw [nhd_planeChart]
      exact image_subset_range _ _
    let p := (planeChart (z i)).restrict (V i) (hVo i) hVr
      ((((finite_singleton _).subset (zeroSet_planeChart (z i)).le).subset
        inter_subset_left).isClosed)
    let q : ZeroSetChart (OnePoint ℂ) (Fin 2 → ℝ) :=
      { nhd := V i
        isOpen_nhd := hVo i
        toMap := Acl.comp p.toMap
        isClosed_zeroSet := by
          convert p.isClosed_zeroSet using 1
          refine congrArg (Subtype.val '' ·) (Set.ext fun y => ⟨fun h => ?_, fun h => ?_⟩)
          · by_contra h0
            exact hm h0 h
          · show Acl (p.toMap y) = 0
            rw [(h : p.toMap y = 0)]
            show cplx (L (cplx.symm 0)) = 0
            simp }
    have hseg : (d i).localClass ℤ 2 = q.localClass ℤ 2 := by
      refine ZeroSetChart.localClass_eq_of_segment ℤ (d i) q rfl
        (isClosed_singleton (x := (z i : OnePoint ℂ)))
        (singleton_subset_iff.2 ⟨z i, mem_ball_self (lt_min (hρ0 i) hδ), rfl⟩) ?_ 2
      rintro _ ⟨w, hw, rfl⟩ hne s hs e
      have hwz : w ≠ z i := fun h => hne (by rw [h]; rfl)
      refine (hρ i w (ball_subset_ball (min_le_left _ _) hw)).2 hwz s hs (cplx.injective ?_)
      rw [map_zero, ← e, map_add, map_smul, map_smul]
      show _ = (1 - s) • cplx ((handleInv G (S.toFun w)).1 - a₀) +
        s • cplx (L (cplx.symm ((planeChart (z i)).toMap ⟨(w : OnePoint ℂ), _⟩)))
      rw [toMap_planeChart, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [hseg, p.localClass_postcomp ℤ Acl hm q rfl (fun y => rfl)
        (show cplx (L (cplx.symm 0)) = 0 by simp),
      (planeChart (z i)).localClass_eq_of_subset ℤ p hVr (fun y => rfl) (by
        rw [zeroSet_planeChart, singleton_subset_iff]
        exact ⟨z i, mem_ball_self (lt_min (hρ0 i) hδ), rfl⟩), localClass_planeChart_eq]
    rcases lt_or_gt_of_ne (hreg i) with h | h
    · have e : relativeHomology.map ℤ Acl (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm 2 =
          -𝟙 _ := relativeHomology.map_mulVec_of_det_neg ℤ (hA.trans_lt h) hAcl hm
      rw [e]
      simp [sgn, not_lt.2 h.le, u]
    · rw [relativeHomology.map_mulVec_of_det_pos ℤ (by rw [hA]; exact h) hAcl hm]
      simp [sgn, h, u]
  have htot : HomologicalComplex.homologyMap (singularChainMap ℤ σ) 2 ≫ c.localClass ℤ 2 =
      (∑ i, sgn i) • u := by
    rw [c.localClass_comp_map ℤ c' σ (fun x hx => hx) (fun y => rfl)
        (fun x hx => c.zeroSet_subset hx),
      ← c'.localClass_eq_of_subset ℤ c₀ (iUnion_subset hVc) (fun y => rfl) hcov,
      c₀.localClass_eq_sum ℤ d (fun i => subset_iUnion V i) (fun i y => rfl) hdisj subset_rfl,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hd i
  obtain ⟨eN⟩ := relativeHomology.nonempty_linearEquiv_pi_compl_zero ℤ 2
  obtain ⟨w, hw⟩ := hS (eN 1)
  rw [htot, ModuleCat.hom_zsmul] at hw
  change (∑ i, sgn i) • u.hom w = eN 1 at hw
  refine IsUnit.of_mul_eq_one (eN.symm (u.hom w)) ?_
  have := congrArg eN.symm hw
  rwa [map_zsmul, eN.symm_apply_apply, smul_eq_mul] at this

omit [IsManifold (𝓡∂ 4) ∞ W] in
include G in
/-- The first handle coordinate of the conjugate sphere. -/
theorem cocoreCoord_conjugate (S : InteriorSphere W) :
    cocoreCoord G S.conjugate = fun z => cocoreCoord G S (conj z) :=
  funext fun _ => rfl

include G in
/-- **The transverse cocore.**  A sphere whose class goes to a generator meets, after its
coordinate is perhaps conjugated, a cocore near the middle one transversally in `2 r + 1` points,
of which exactly `r` are positive. -/
theorem exists_transverse_cocore (S : InteriorSphere W)
    (hS : ∀ (a₀ : ℂ) (h : ‖a₀‖ < 1), Surjective (HomologicalComplex.homologyMap
          (singularChainMap ℤ (⟨S.toFun, S.continuous⟩ : C(OnePoint ℂ, W))) 2 ≫
        (cocoreChart G h).localClass ℤ 2).hom) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : InteriorSphere W) (a₀ : ℂ) (r : ℕ) (z : Fin (2 * r + 1) → ℂ) (P : Fin (2 * r + 1) → Prop),
      ‖a₀‖ < ε ∧ ‖a₀‖ < 1 ∧ Injective z ∧ Nat.card {i // P i} = r ∧
      (∀ i, jacobian (cocoreCoord G S') (z i) ≠ 0 ∧
        (0 < jacobian (cocoreCoord G S') (z i) ↔ P i)) ∧
      (∀ i, ∃ b, ‖b‖ < 1 ∧ G.handle (a₀, b) = S'.toFun (z i)) ∧
      ∀ x b, ‖b‖ ≤ 1 → G.handle (a₀, b) = S'.toFun x → ∃ i, x = (z i : OnePoint ℂ) := by
  classical
  have := G.t2Space
  set g := cocoreCoord G S
  set crit : Set ℂ := {w | S.toFun w ∈ G.handle '' openBox ∧ jacobian g w = 0}
  set bad : Set ℂ := g '' crit ∪ {(handleInv G (S.toFun OnePoint.infty)).1}
  have hbad : volume bad = 0 := measure_union_null
    (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ g)
      (fun w hw => ((contDiffAt_cocoreCoord G S hw.1).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) fun w hw => hw.2) (measure_singleton _)
  obtain ⟨a₀, ha, hab⟩ : ∃ a ∈ ball (0 : ℂ) (min ε 1), a ∉ bad := not_subset.1 fun h =>
    (measure_ball_pos volume (0 : ℂ) (lt_min hε one_pos)).ne' (measure_mono_null h hbad)
  rw [mem_ball_zero_iff] at ha
  have ha1 : ‖a₀‖ < 1 := ha.trans_le (min_le_right _ _)
  set c := cocoreChart G ha1
  set Z : Set ℂ := {w | S.toFun w ∈ c.zeroSet}
  have hinf : S.toFun OnePoint.infty ∉ c.zeroSet := fun h => by
    obtain ⟨b, hb, e⟩ := (mem_zeroSet_cocoreChart G ha1).1 h
    refine hab (Or.inr ?_)
    rw [mem_singleton_iff, ← e, handleInv_handle G ha1.le hb]
  have hval : ∀ w ∈ Z, S.toFun w ∈ G.handle '' openBox ∧ g w = a₀ := fun w hw => by
    refine ⟨mem_openBox_of_mem_freeBox G S (c.zeroSet_subset hw), ?_⟩
    obtain ⟨b, hb, e⟩ := (mem_zeroSet_cocoreChart G ha1).1 hw
    show (handleInv G (S.toFun w)).1 = a₀
    rw [← e, handleInv_handle G ha1.le hb]
  have hreg : ∀ w ∈ Z, jacobian g w ≠ 0 := fun w hw h =>
    hab (Or.inl ⟨w, ⟨(hval w hw).1, h⟩, (hval w hw).2⟩)
  have hZc : IsCompact Z := by
    have h : IsCompact (S.toFun ⁻¹' c.zeroSet) :=
      (c.isClosed_zeroSet.preimage S.continuous).isCompact
    have hr : S.toFun ⁻¹' c.zeroSet ⊆ range ((↑) : ℂ → OnePoint ℂ) := fun x hx => by
      induction x using OnePoint.rec with
      | infty => exact absurd hx hinf
      | coe w => exact mem_range_self w
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_iff.2
      (by rwa [show ((↑) : ℂ → OnePoint ℂ) '' Z = S.toFun ⁻¹' c.zeroSet from
        (image_preimage_eq_inter_range.trans (inter_eq_left.2 hr))])
  have hiso : ∀ w ∈ Z, ∀ᶠ y in 𝓝 w, y ∈ Z → y = w := fun w hw => by
    obtain ⟨ρ, hρ, h⟩ := exists_ball_segment_ne_zero
      ((contDiffAt_cocoreCoord G S (hval w hw).1).differentiableAt (by simp)) (hreg w hw)
    filter_upwards [ball_mem_nhds w hρ] with y hy hyZ
    by_contra hne
    exact h y hy hne 0 ⟨le_rfl, zero_le_one⟩ (by simp [(hval y hyZ).2, (hval w hw).2, g])
  have hZf : Z.Finite := by
    obtain ⟨t, -, ht⟩ := hZc.elim_nhds_subcover (fun w => {y | y ∈ Z → y = w}) hiso
    refine t.finite_toSet.subset fun w hw => ?_
    obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 (ht hw)
    exact (h hw).symm ▸ hv
  have := hZf.fintype
  have hmem : ∀ x, S.toFun x ∈ c.zeroSet ↔ ∃ i : Z, x = ((i : ℂ) : OnePoint ℂ) := fun x => by
    constructor
    · intro hx
      induction x using OnePoint.rec with
      | infty => exact absurd hx hinf
      | coe w => exact ⟨⟨w, hx⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  have hu := isUnit_sum_signs G S ha1 (hS a₀ ha1) (fun i : Z => (i : ℂ))
    Subtype.val_injective hmem fun i => hreg i i.2
  set pos : Finset Z := Finset.univ.filter fun i => 0 < jacobian g i
  have hsum : (∑ i : Z, if 0 < jacobian g i then (1 : ℤ) else -1) =
      (pos.card : ℤ) - (posᶜ.card : ℤ) := by
    rw [Finset.sum_ite, Finset.compl_filter]
    simp [pos, sub_eq_add_neg]
  rw [hsum] at hu
  have hopen : ∀ w ∈ Z, ∃ b, ‖b‖ < 1 ∧ G.handle (a₀, b) = S.toFun w := fun w hw => by
    obtain ⟨b, hb, e⟩ := (mem_zeroSet_cocoreChart G ha1).1 hw
    exact ⟨b, norm_snd_lt_one G (q := (a₀, b)) ha1.le hb (e ▸ S.mem_interior _), e⟩
  have honly : ∀ x b, ‖b‖ ≤ 1 → G.handle (a₀, b) = S.toFun x →
      ∃ i : Z, x = ((i : ℂ) : OnePoint ℂ) :=
    fun x b hb e => (hmem x).1 ((mem_zeroSet_cocoreChart G ha1).2 ⟨b, hb, e⟩)
  have htotal : pos.card + posᶜ.card = Fintype.card Z := Finset.card_add_card_compl pos
  rcases Int.isUnit_iff.1 hu with h | h
  · -- conjugate the plane
    have hcard : Fintype.card Z = 2 * posᶜ.card + 1 := by omega
    let en := (Fintype.equivFinOfCardEq hcard).symm
    have hjac : ∀ i : Z, jacobian (cocoreCoord G S.conjugate) (conj (i : ℂ)) = -jacobian g i :=
      fun i => by
        rw [jacobian, cocoreCoord_conjugate,
          show (fun z => cocoreCoord G S (conj z)) = g ∘ Complex.conjCLE from rfl,
          fderiv_comp _ ?_ Complex.conjCLE.differentiableAt, Complex.conjCLE.fderiv]
        · show LinearMap.det ((fderiv ℝ g (conj (conj (i : ℂ)))).toLinearMap ∘ₗ
            (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) = _
          rw [LinearMap.det_comp, Complex.det_conjLIE, Complex.conj_conj, mul_neg_one]
        · rw [show Complex.conjCLE (conj (i : ℂ)) = i from Complex.conj_conj _]
          exact (contDiffAt_cocoreCoord G S (hval _ i.2).1).differentiableAt (by simp)
    refine ⟨S.conjugate, a₀, posᶜ.card, fun i => conj (en i : ℂ), fun i => en i ∈ posᶜ,
      ha.trans_le (min_le_left _ _), ha1,
      (starRingEnd ℂ).injective.comp (Subtype.val_injective.comp en.injective), ?_, fun i => ?_,
      fun i => ?_, fun x b hb e => ?_⟩
    · rw [Nat.card_congr (en.subtypeEquiv (q := (· ∈ posᶜ)) fun i => Iff.rfl),
        Nat.card_eq_finsetCard]
    · rw [hjac]
      refine ⟨neg_ne_zero.2 (hreg _ (en i).2), ?_⟩
      simp only [Finset.mem_compl, pos, Finset.mem_filter, Finset.mem_univ, true_and, neg_pos,
        not_lt]
      exact ⟨le_of_lt, fun h => h.lt_of_ne (hreg _ (en i).2)⟩
    · obtain ⟨b, hb, e⟩ := hopen _ (en i).2
      exact ⟨b, hb, e.trans (congrArg S.toFun (by simp [OnePoint.map_some]))⟩
    · obtain ⟨i, hi⟩ := honly (OnePoint.map conj x) b hb e
      refine ⟨en.symm i, ?_⟩
      induction x using OnePoint.rec with
      | infty => simp [OnePoint.map_infty] at hi
      | coe w =>
        rw [OnePoint.map_some, OnePoint.coe_eq_coe] at hi
        simp [← hi]
  · have hcard : Fintype.card Z = 2 * pos.card + 1 := by omega
    let en := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨S, a₀, pos.card, fun i => (en i : ℂ), fun i => en i ∈ pos,
      ha.trans_le (min_le_left _ _), ha1, Subtype.val_injective.comp en.injective, ?_,
      fun i => ⟨hreg _ (en i).2, by simp [pos, g]⟩, fun i => hopen _ (en i).2,
      fun x b hb e => ?_⟩
    · rw [Nat.card_congr (en.subtypeEquiv (q := (· ∈ pos)) fun i => Iff.rfl),
        Nat.card_eq_finsetCard]
    · obtain ⟨i, hi⟩ := honly x b hb e
      exact ⟨en.symm i, by simpa using hi⟩

end Kirby.ExoticTrace

end

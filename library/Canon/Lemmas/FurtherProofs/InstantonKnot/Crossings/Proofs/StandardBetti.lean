/-
The first Betti number of the standard closure of a knot.
-/
import Canon.Lemmas.Knot.Solvable.MeridianClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AnnulusLog
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Proofs.StandardClosure
import Canon.Lemmas.FurtherProofs.PropertyP.End.Generation

/-!
# The first Betti number of the standard closure of a knot

The three coordinate circles on the torus side of the standard closure are a basis of its first
homology.

## Main results

* `InstantonKnot.finrank_integralH1_closed`
-/

open Set Topology Real AlgebraicTopology SingularHomology
open scoped Manifold ContDiff
open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The coordinate circles of the torus through the point with the coordinates `-1`. -/
def coordinatePoint (k : Fin 3) (z : Circle) : T3 :=
  Manifold.FlatTorus.piCircle.symm (Function.update (fun _ => Circle.exp π) k (Circle.exp π * z))

theorem torusCoord_coordinatePoint (i k : Fin 3) (z : Circle) :
    torusCoord i (coordinatePoint k z) =
      if i = k then Circle.exp π * z else Circle.exp π := by
  rw [torusCoord, coordinatePoint, Diffeomorph.apply_symm_apply, Function.update_apply]

theorem coordinatePoint_mem_piece (k : Fin 3) (z : Circle) : coordinatePoint k z ∈ piece := by
  by_cases hk : k = 1
  · exact slice_subset_piece (by
      show torusCoord 2 _ = _
      rw [torusCoord_coordinatePoint, hk, if_neg (by decide)])
  · exact mem_piece_of_re_nonpos (by
      rw [torusCoord_coordinatePoint, if_neg (Ne.symm hk)]
      simp)

theorem coordinatePoint_notMem_openSquare (k : Fin 3) (z : Circle) :
    coordinatePoint k z ∉ openSquare := by
  rintro ⟨h1, h2⟩
  rw [torusCoord_coordinatePoint] at h1 h2
  have hπ : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  by_cases hk : 1 = k
  · rw [if_neg (hk ▸ by decide), hπ] at h2
    simp [Complex.mem_slitPlane_iff] at h2
    linarith
  · rw [if_neg hk, hπ] at h1
    simp at h1
    linarith

/-- The coordinate circles on the torus side of the closure. -/
def coordinateCircle (k : Fin 3) : C(Circle, Closed T) :=
  ⟨fun z => PropertyP.side T (coordinatePoint k z), PropertyP.continuous_side T
    (Manifold.FlatTorus.piCircle.symm.contMDiff.continuous.comp
      (continuous_const.update k (by fun_prop))) (coordinatePoint_mem_piece k)⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The class of a loop along a closed curve. -/
theorem loopClass_eq_map {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) {y : X} (p : Path y y)
    (h : ∀ t : unitInterval, p t = γ (Circle.exp (2 * π * t))) :
    Hurewicz.loopClass (coeffEquiv.{0} ℤ) y
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
      integralH1.map γ integralH1.circleGenerator := by
  obtain rfl : γ 1 = y := by
    rw [← p.source, h]
    simp
  rw [integralH1.map_circleGenerator]
  refine congrArg (fun q => Hurewicz.loopClass (coeffEquiv.{0} ℤ) (γ 1)
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)))) ?_
  exact Path.ext (funext h)

/-- The loops on the torus side are sums of the coordinate circles. -/
theorem range_map_inr_le :
    LinearMap.range (integralH1.map ⟨(gluing T).inr, (gluing T).continuous_inr⟩) ≤
      Submodule.span ℤ (range fun k =>
        integralH1.map (coordinateCircle T k) integralH1.circleGenerator) := by
  set V := Submodule.span ℤ (range fun k =>
    integralH1.map (coordinateCircle T k) integralH1.circleGenerator)
  have : PathConnectedSpace piece := pathConnectedSpace_iff_univ.2
    ((gluing T).isOpenEmbedding_inr.isInducing.isPathConnected_iff.2
      (image_univ.symm ▸ PropertyP.isPathConnected_range_inr T))
  rintro _ ⟨x, rfl⟩
  let b : piece := ⟨torusPoint (Circle.exp π) (Circle.exp π) (Circle.exp π),
    mem_piece_of_re_nonpos (by simp)⟩
  let y : Closed T := (gluing T).inr b
  let L := Hurewicz.loopClass (coeffEquiv.{0} ℤ) y
  let S : Subgroup (FundamentalGroup (Closed T) y) :=
    (AddSubgroup.toSubgroup V.toAddSubgroup).comap (AddMonoidHom.toMultiplicativeRight L)
  have hS (k : Fin 3) (p : Path y y)
      (hp : ∀ t : unitInterval, p t = coordinateCircle T k (Circle.exp (2 * π * t))) :
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ∈ S := by
    show L _ ∈ V
    exact (loopClass_eq_map _ p hp).symm ▸ Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨q, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) b x
  induction q using Additive.rec with | ofMul q =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  have h := PropertyP.mem_of_forall_range_inr (T := T) (y := y) (S := S) ?_
    (fun p hp => hS 0 p fun t => (hp t).trans ?_) (fun p hp => hS 1 p fun t => (hp t).trans ?_)
    (fun p hp => hS 2 p fun t => (hp t).trans ?_) (q.map (gluing T).continuous_inr)
    fun t => ⟨q t, rfl⟩
  · exact (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ)
      (⟨(gluing T).inr, (gluing T).continuous_inr⟩ : C(piece, Closed T)) b _).symm ▸ h
  · exact (PropertyP.side_of_mem T b.2).symm
  all_goals
    refine congrArg (fun f => PropertyP.side T (Manifold.FlatTorus.piCircle.symm f)) ?_
    rw [Circle.exp_add]
    funext i
    fin_cases i <;> rfl

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)

/-- The first homology of the open exterior is generated by a meridian. -/
theorem surjective_map_meridianPoint {r : ℝ} (hr : 1 < r) (m : C(Circle, exteriorInterior T))
    (hm : ∀ c, m c = meridianPoint T hr c) : Function.Surjective (integralH1.map m) := by
  have hr0 : 0 < r := one_pos.trans hr
  let U := T.scale r hr0.ne'
  have hU (t : ℝ) (w : ℂ) : T 0 (t, w) = U 0 (t, (r : ℂ)⁻¹ * w) := by
    rw [Knot.Tube.scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr0.ne')]
  have hc (x : exteriorInterior T) : x.1 ∈ K.complement :=
    T.exterior_subset_coe_complement ((mem_exterior_iff T _).2 (le_of_lt x.2))
  have hs (s : unitInterval) (x : exteriorInterior T) : U.shrink s x.1 ∈ exteriorInterior T := by
    by_cases hx : x.1 ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, hx⟩ := hx
      have hw : 1 < ‖w‖ := (apply_mem_exteriorInterior_iff T t w).1 (hx ▸ x.2)
      rw [← hx, hU, Knot.Tube.shrink_apply, Knot.Tube.scale_apply, apply_mem_exteriorInterior_iff,
        norm_mul, Knot.Tube.norm_radial_max s.2.1 (mul_ne_zero (inv_ne_zero
          (Complex.ofReal_ne_zero.2 hr0.ne')) (norm_pos_iff.1 (one_pos.trans hw))), norm_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      refine hw.trans_le ?_
      rw [← inv_mul_le_iff₀ hr0]
      exact le_max_left _ _
    · rw [U.shrink_of_forall_ne s fun i p hp => hx ⟨(p.1, r * p.2), ?_⟩]
      · exact x.2
      · rw [← hp, Fin.eq_zero i, Knot.Tube.scale_apply]
  have he {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ U.exterior) :
      x ∈ exteriorInterior T := by
    by_cases hx' : x ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hx'
      rw [hU, U.apply_mem_exterior_iff, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, le_inv_mul_iff₀ hr0, mul_one] at hx
      exact (apply_mem_exteriorInterior_iff T t w).2 (hr.trans_le hx)
    · show 0 < levelFn T x
      rw [levelFn_of_notMem T hx']
      exact one_pos
  let i : C(U.exterior, exteriorInterior T) :=
    ⟨fun x => ⟨x.1, he x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let j : C(exteriorInterior T, K.complement) :=
    ⟨fun x => ⟨x.1, hc x⟩, continuous_subtype_val.subtype_mk _⟩
  have h1 : Function.Surjective (integralH1.map i) :=
    integralH1.surjective_map_of_comp_homotopic_id (g := U.exteriorRetraction.comp j)
      (ContinuousMap.Homotopic.symm ⟨{
        toFun := fun q => ⟨U.shrink q.1 q.2.1, hs q.1 q.2⟩
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
          (U.shrinkHomotopy.continuous.comp (continuous_id.prodMap j.continuous))) _
        map_zero_left := fun x => Subtype.ext (U.shrink_zero x.1)
        map_one_left := fun x => rfl }⟩)
  let μ : C(Circle, U.exterior) := ⟨fun c => ⟨U 0 (0, c), U.apply_mem_exterior_iff.2
    c.norm_coe.ge⟩, ((U.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  have h2 : m = i.comp μ := ContinuousMap.ext fun c => (hm c).trans
    (Subtype.ext (T.scale_apply r hr0.ne' 0 0 c).symm)
  rw [h2, integralH1.map_comp]
  exact h1.comp (U.surjective_map_meridian_exterior μ fun _ => rfl)

/-- The first homology of the exterior comes from the torus side. -/
theorem range_map_inl_le :
    LinearMap.range (integralH1.map ⟨(gluing T).inl, (gluing T).continuous_inl⟩) ≤
      LinearMap.range (integralH1.map ⟨(gluing T).inr, (gluing T).continuous_inr⟩) := by
  have hr : (1 : ℝ) < 3 / 2 := by norm_num
  let m : C(Circle, exteriorInterior T) := ⟨meridianPoint T hr,
    ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  have hm (c : Circle) : m c ∈ (gluing T).U := ⟨(0, _), ⟨trivial, mem_ball_zero_iff.2 (by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num)⟩, rfl⟩
  let n : C(Circle, piece) := ⟨fun c => (gluing T).σ (m c), continuous_iff_continuousAt.2 fun c =>
    ((gluing T).continuousOn_σ.continuousAt ((gluing T).U.isOpen.mem_nhds (hm c))).comp
      m.continuous.continuousAt⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := surjective_map_meridianPoint T hr m (fun _ => rfl) x
  refine ⟨integralH1.map n y, ?_⟩
  rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
  exact congrArg (fun f => integralH1.map f y) (ContinuousMap.ext fun c => (gluing T).inr_σ (hm c))

/-- A closed curve in the circle as a class. -/
theorem circleHomologyOneEquiv_map (γ : C(Circle, Circle)) :
    Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
      (integralH1.map γ integralH1.circleGenerator) = Circle.degree γ := by
  rw [integralH1.map_circleGenerator]
  refine (Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ) (γ 1) _).trans ?_
  rw [Circle.fundamentalGroupEquiv_circleClass]
  rfl

variable {T} {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {δ : ℝ}
  {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}

/-- Maps to the circle dual to the coordinate circles. -/
theorem exists_dual_coordinateCircle (h : IsSeifertMap T F δ θ) :
    ∃ d : Fin 3 → C(Closed T, Circle), ∀ i k,
      Circle.degree ((d i).comp (coordinateCircle T k)) = if i = k then 1 else 0 := by
  -- the values on the torus side only depend on one coordinate
  have key (E : Closed T → ℂ) (hE : Continuous E) (hn : ∀ y, ‖E y‖ = 1) (i : Fin 3) (g : Circle → ℂ)
      (hg : ∀ k z, E (coordinateCircle T k z) = g (torusCoord i (coordinatePoint k z)))
      (l : Circle → ℝ) (hl : Continuous l)
      (hgl : ∀ z, g z = z * Complex.exp (l z * Complex.I)) :
      ∃ d : C(Closed T, Circle), ∀ k,
        Circle.degree (d.comp (coordinateCircle T k)) = if i = k then 1 else 0 := by
    let d : C(Closed T, Circle) :=
      ⟨fun y => ⟨E y, mem_sphere_zero_iff_norm.2 (hn y)⟩, hE.subtype_mk _⟩
    refine ⟨d, fun k => ?_⟩
    split_ifs with hk
    · rw [← Circle.degree_id]
      refine (sameClassOn_circle_iff.1 ⟨fun z => π + l (Circle.exp π * z), by fun_prop,
        fun z _ => ?_⟩).symm
      refine (hg k z).trans ?_
      rw [torusCoord_coordinatePoint, if_pos hk, hgl, Circle.coe_mul, Circle.coe_exp]
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc, mul_left_comm]
      rfl
    · rw [← Circle.degree_const (d (coordinateCircle T k 1))]
      refine congrArg _ (ContinuousMap.ext fun z => Circle.ext ?_)
      refine (hg k z).trans (Eq.trans ?_ (hg k 1).symm)
      rw [torusCoord_coordinatePoint, torusCoord_coordinatePoint, if_neg hk, if_neg hk]
  have hside (k : Fin 3) (z : Circle) : coordinateCircle T k z =
      (gluing T).inr ⟨_, coordinatePoint_mem_piece k z⟩ := PropertyP.side_of_mem T _
  obtain ⟨l, hl, hlδ⟩ := exists_log_collapse h.pos h.le_one
  obtain ⟨l₁, hl₁, hlδ₁⟩ := exists_log_collapse one_pos le_rfl
  obtain ⟨d₀, h₀⟩ := key (cappedDual T δ θ) h.contMDiff_cappedDual.continuous h.norm_cappedDual 0
    (fun z => collapse δ z) (fun k z => by rw [hside, h.cappedDual_inr]) l hl hlδ
  obtain ⟨d₂, h₂⟩ := key (fun y => -surfaceDual T y) (contMDiff_surfaceDual T).continuous.neg
    (fun y => (norm_neg _).trans (norm_surfaceDual T y)) 2 (fun z => z) (fun k z => by
      rw [hside, surfaceDual, glueFun_inr T fun x hx => innerDual_toPiece T hx, innerDual,
        if_neg (coordinatePoint_notMem_openSquare k z), neg_neg]) 0 continuous_const (by simp)
  have hg (y : T3) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞
      (fun y : T3 => collapse 1 (Circle.exp π * torusCoord 1 y : Circle)) y :=
    (contDiffAt_collapse one_pos le_rfl (Circle.norm_coe _)).contMDiffAt.comp y
      ((contMDiff_coe_sphere.comp (contMDiff_const.mul (contMDiff_torusCoord 1) :
        ContMDiff (𝓡 3) (𝓡 1) ∞ fun y : T3 => Circle.exp π * torusCoord 1 y)) y)
  have hS : ∀ x ∈ shellBand T,
      collapse 1 (Circle.exp π * torusCoord 1 (toPiece T x.1).1 : Circle) = -1 := fun x hx =>
    collapse_of_re_le one_pos (by
      rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul, Complex.neg_re,
        sub_self]
      exact neg_nonpos.2 (le_of_lt (toPiece_mem T hx).1))
  obtain ⟨d₁, h₁⟩ := key (glueFun T (fun _ => -1) fun y : piece =>
      collapse 1 (Circle.exp π * torusCoord 1 y.1 : Circle))
    (contMDiff_glueFun T contMDiff_const (fun y => (hg y.1).comp y (contMDiff_subtype_val y))
      hS).continuous (fun y => by
      obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj y
      · exact (norm_neg _).trans norm_one
      · exact (congrArg norm (glueFun_inr T hS y)).trans
          (norm_collapse one_pos le_rfl (Circle.norm_coe _))) 1
    (fun z => collapse 1 (Circle.exp π * z : Circle)) (fun k z => by
      rw [hside, glueFun_inr T hS]) (fun z => π + l₁ (Circle.exp π * z)) (by fun_prop) fun z => by
      rw [hlδ₁, Circle.coe_mul, Circle.coe_exp]
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc, mul_left_comm]
  refine ⟨![d₀, d₁, d₂], fun i => ?_⟩
  fin_cases i
  exacts [h₀, h₁, h₂]

/-- **The first Betti number** of the standard closure of a knot is three. -/
theorem finrank_integralH1_closed (h : IsSeifertMap T F δ θ) :
    Module.finrank ℤ (integralH1 (Closed T)) = 3 := by
  obtain ⟨d, hd⟩ := exists_dual_coordinateCircle h
  have := K.pathConnectedSpace_complement_knot
  let e (k : Fin 3) := integralH1.map (coordinateCircle T k) integralH1.circleGenerator
  have h1 : ⊤ ≤ Submodule.span ℤ (range e) := by
    have hi : PathConnectedSpace (exteriorInterior T) := pathConnectedSpace_iff_univ.2
      ((gluing T).isOpenEmbedding_inl.isInducing.isPathConnected_iff.2
        (image_univ.symm ▸ PropertyP.isPathConnected_range_inl T))
    have hj : PathConnectedSpace piece := pathConnectedSpace_iff_univ.2
      ((gluing T).isOpenEmbedding_inr.isInducing.isPathConnected_iff.2
        (image_univ.symm ▸ PropertyP.isPathConnected_range_inr T))
    rw [← integralH1.range_map_sup_range_map_eq_top (X := Closed T)
      (f := ⟨(gluing T).inl, (gluing T).continuous_inl⟩)
      (g := ⟨(gluing T).inr, (gluing T).continuous_inr⟩) (gluing T).isOpenEmbedding_inl
      (gluing T).isOpenEmbedding_inr ?_ (PropertyP.isPathConnected_inter T)]
    · exact sup_le ((range_map_inl_le T).trans (range_map_inr_le T)) (range_map_inr_le T)
    · exact eq_univ_of_forall fun y => by
        obtain ⟨x | x, rfl⟩ := (gluing T).surjective_proj y
        exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
  have h2 : LinearIndependent ℤ e := by
    let Φ : integralH1 (Closed T) →ₗ[ℤ] Fin 3 → ℤ := LinearMap.pi fun i =>
      (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toLinearMap ∘ₗ integralH1.map (d i)
    have h3 : Φ ∘ e = fun k => Pi.single k 1 := by
      funext k i
      rw [Pi.single_apply, ← hd i k, ← circleHomologyOneEquiv_map, integralH1.map_comp_apply]
      rfl
    refine LinearIndependent.of_comp Φ ?_
    rw [h3]
    exact Pi.linearIndependent_single_one (Fin 3) ℤ
  rw [Module.finrank_eq_card_basis (Module.Basis.mk h2 h1), Fintype.card_fin]

end FurtherProofs.InstantonKnot

end

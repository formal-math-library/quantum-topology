/-
Half of the solid angle of a link off a spanning surface.
-/
import Canon.Lemmas.GordonLitherland.Colouring
import Canon.Lemmas.GordonLitherland.SlopeMeridian
import Mathlib.Analysis.Convex.Contractible

/-!
# Half the solid angle off a spanning surface

Let `Φ` be the sum of the solid angles of the components of a link, in `ℝ / 4π`.  Near each point
there is off a spanning surface `F` a continuous `ψ` with `ψ + ψ = Φ` which extends across `F` at no
point off the link: across the interior its two sides differ by `2π`, and round the edge `Φ`
increases by `± 4π`.  Two of these differ near each point by a constant, so they glue over the
simply connected space to one such `ψ` off `F`.

## Main results

* `Knot.GordonLitherland.exists_halfAngle`: the function `ψ`.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

namespace AddCircle

/-- On an open star-shaped set a continuous circle-valued function has a real lift. -/
theorem exists_continuousOn_lift_starConvex {p : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} {x₀ : E} (hU : StarConvex ℝ x₀ U) (hx₀ : x₀ ∈ U)
    (hUo : IsOpen U) {Φ : E → AddCircle p} (hΦ : ContinuousOn Φ U) :
    ∃ θ : E → ℝ, ContinuousOn θ U ∧ ∀ y ∈ U, (θ y : AddCircle p) = Φ y := by
  classical
  have : ContractibleSpace U := hU.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (Φ x₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts
    ⟨fun y : U => Φ y, continuousOn_iff_continuous_domRestrict.1 hΦ⟩ (a₀ := ⟨x₀, hx₀⟩) (e₀ := r) hr
  have hres : U.domRestrict (fun y => if h : y ∈ U then F ⟨y, h⟩ else 0) = F :=
    funext fun y => dif_pos y.2
  refine ⟨fun y => if h : y ∈ U then F ⟨y, h⟩ else 0, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, hres]
    exact F.continuous
  · simp only [dif_pos hy]
    exact congrFun hF ⟨y, hy⟩

end AddCircle

namespace Knot.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}

/-- The sum of the solid angles of the components of a link. -/
def linkSolidAngle (L : Link (𝓡 3) E3 n) : E3 → AddCircle (4 * Real.pi) :=
  angleSum (fun _ : Fin n => (1 : ℤ)) fun i => L i

/-- The solid angle of a link is continuous off it. -/
theorem continuousOn_linkSolidAngle (L : Link (𝓡 3) E3 n) :
    ContinuousOn (linkSolidAngle L) L.carrierᶜ :=
  continuousOn_angleSum (fun i => (L.contDiff i).of_le ENat.LEInfty.out) L.periodic

/-- The points of order two of the circle `ℝ / 4π`. -/
def halfTurns : AddSubgroup (AddCircle (4 * Real.pi)) :=
  (nsmulAddMonoidHom 2).ker

/-- The points of order two double to zero. -/
theorem mem_halfTurns {d : AddCircle (4 * Real.pi)} : d ∈ halfTurns ↔ d + d = 0 := by
  rw [halfTurns, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul]

/-- There are two points of order at most two. -/
theorem eq_zero_or_eq_two_pi {d : AddCircle (4 * Real.pi)} (hd : d ∈ halfTurns) :
    d = 0 ∨ d = ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective d
  rw [mem_halfTurns, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at hd
  obtain ⟨k, hk⟩ := hd
  rw [zsmul_eq_mul] at hk
  rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
  · refine .inl ((AddCircle.coe_eq_zero_iff _).2 ⟨l, ?_⟩)
    rw [zsmul_eq_mul]
    push_cast at hk
    linarith
  · refine .inr ?_
    rw [← sub_eq_zero, ← AddCircle.coe_sub]
    refine (AddCircle.coe_eq_zero_iff _).2 ⟨l, ?_⟩
    rw [zsmul_eq_mul]
    push_cast at hk
    linarith

/-- A half turn is not a whole one. -/
theorem two_pi_ne_zero' : ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 h
  rw [zsmul_eq_mul] at hk
  have : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by
    push_cast
    nlinarith [Real.pi_pos]
  have : 2 * k = 1 := by exact_mod_cast this
  omega

/-- Twice the half turn is zero. -/
theorem two_pi_mem_halfTurns :
    ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) ∈ halfTurns := by
  rw [mem_halfTurns, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
  exact ⟨1, by rw [one_zsmul]; ring⟩

/-- The points of order two are isolated. -/
theorem finite_halfTurns : (halfTurns : Set (AddCircle (4 * Real.pi))).Finite :=
  (toFinite {0, ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi))}).subset fun _ hd =>
    eq_zero_or_eq_two_pi hd

/-- Off `F` in `V` the function `ψ` is half the solid angle of the link, and it extends
continuously across `F` at no point of `V` off the link. -/
structure IsHalfAngle (L : Link (𝓡 3) E3 n) (F V : Set E3)
    (ψ : E3 → AddCircle (4 * Real.pi)) : Prop where
  /-- The function is continuous off the surface. -/
  continuousOn : ContinuousOn ψ (V \ F)
  /-- Its double is the solid angle. -/
  add_self : ∀ y ∈ V \ F, ψ y + ψ y = linkSolidAngle L y
  /-- It does not extend across the surface. -/
  not_extends : ∀ x ∈ (V ∩ F) \ L.carrier, ∀ W ∈ 𝓝 x, ∀ g : E3 → AddCircle (4 * Real.pi),
    ContinuousOn g W → ∃ y ∈ W \ F, g y ≠ ψ y

namespace IsHalfAngle

variable {V V' : Set E3} {ψ ψ' : E3 → AddCircle (4 * Real.pi)}

/-- A half angle restricts. -/
theorem mono (h : IsHalfAngle L F V ψ) (hV : V' ⊆ V) : IsHalfAngle L F V' ψ :=
  ⟨h.continuousOn.mono (sdiff_subset_sdiff_left hV),
    fun y hy => h.add_self y ⟨hV hy.1, hy.2⟩, fun x hx => h.not_extends x ⟨⟨hV hx.1.1, hx.1.2⟩,
      hx.2⟩⟩

/-- Two half angles differ by half turns. -/
theorem sub_mem (h : IsHalfAngle L F V ψ) (h' : IsHalfAngle L F V ψ') {y : E3}
    (hy : y ∈ V \ F) : ψ y - ψ' y ∈ halfTurns := by
  rw [mem_halfTurns, sub_add_sub_comm, h.add_self y hy, h'.add_self y hy, sub_self]

end IsHalfAngle

/-- A function with values of order two that is continuous on a preconnected set is constant. -/
theorem eq_of_mapsTo_halfTurns {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → AddCircle (4 * Real.pi)} (hf : ContinuousOn f S)
    (hmap : ∀ y ∈ S, f y ∈ halfTurns) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y :=
  hS.constant_of_mapsTo finite_halfTurns.isDiscrete hf hmap hx hy

variable (hF : L.IsSpanningSurface F)
include hF

/-- The link lies in its spanning surface. -/
theorem carrier_subset : L.carrier ⊆ F := fun _ hz => by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
  exact hF.apply_mem i t

/-- Every point is adherent to the complement of the surface. -/
theorem mem_closure_compl_surface (x : E3) : x ∈ closure Fᶜ := by
  by_cases hx : x ∈ F
  swap; · exact subset_closure hx
  obtain ⟨φ, hxs, hx0, hFφ⟩ : ∃ φ : OpenPartialHomeomorph E3 E3, x ∈ φ.source ∧ φ x 0 = 0 ∧
      ∀ y ∈ φ.source, y ∈ F → φ y 0 = 0 := by
    by_cases hxL : x ∈ L.carrier
    · obtain ⟨φ, -, hxs, hφF, -⟩ := hF.2.2.2 x hxL
      exact ⟨φ, hxs, ((mem_iff_of_image_eq hφF hxs).1 hx).1,
        fun y hy hyF => ((mem_iff_of_image_eq hφF hy).1 hyF).1⟩
    · obtain ⟨φ, -, hxs, hφF⟩ := hF.2.2.1 x ⟨hx, hxL⟩
      exact ⟨φ, hxs, (mem_iff_of_image_eq hφF hxs).1 hx,
        fun y hy hyF => (mem_iff_of_image_eq hφF hy).1 hyF⟩
  refine mem_closure_of_chart hxs (T := {w | w 0 ≠ 0}) (fun y hy h hyF => h (hFφ y hy hyF))
    (mem_closure_of_segment (v := EuclideanSpace.single 0 1) ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [hx0, (mem_Ioi.1 ht).ne']

/-- The chart of an interior point in a small ball off the link, with a lift. -/
theorem exists_planeChart {x : E3} (hx : x ∈ F \ L.carrier) {V : Set E3} (hV : V ∈ 𝓝 x) :
    ∃ φ : OpenPartialHomeomorph E3 E3, ∃ (r : ℝ) (θ : E3 → ℝ), 0 < r ∧ x ∈ φ.source ∧ φ x 0 = 0 ∧
      ball (φ x) r ⊆ φ.target ∧ (∀ y ∈ φ.source, y ∈ F ↔ φ y 0 = 0) ∧
      (∀ y ∈ φ.source, φ y ∈ ball (φ x) r → y ∈ V ∧ y ∉ L.carrier) ∧
      ContinuousOn θ (φ.source ∩ φ ⁻¹' ball (φ x) r) ∧
      ∀ y ∈ φ.source ∩ φ ⁻¹' ball (φ x) r,
        (θ y : AddCircle (4 * Real.pi)) = linkSolidAngle L y := by
  obtain ⟨φ, -, hxs, hφF⟩ := hF.2.2.1 x hx
  have hLc : IsClosed L.carrier := isClosed_curveSupport
    (fun i => (L.contDiff i).continuous) L.periodic
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hxs))
    (φ.tendsto_symm hxs (inter_mem hV (hLc.isOpen_compl.mem_nhds hx.2))))
  have hback : ∀ y ∈ φ.source, φ y ∈ ball (φ x) r → y ∈ V ∧ y ∉ L.carrier := fun y hy h => by
    have := (hrt h).2
    rwa [mem_preimage, φ.left_inv hy] at this
  obtain ⟨θ, hθ, hθe⟩ := AddCircle.exists_continuousOn_lift_convex (convex_ball (φ x) r)
    ⟨φ x, mem_ball_self hr⟩ (Φ := fun w => linkSolidAngle L (φ.symm w))
    ((continuousOn_linkSolidAngle L).comp (φ.continuousOn_symm.mono fun w hw => (hrt hw).1)
      fun w hw => (hrt hw).2.2)
  exact ⟨φ, r, fun y => θ (φ y), hr, hxs, (mem_iff_of_image_eq hφF hxs).1 hx.1,
    fun w hw => (hrt hw).1, fun y hy => mem_iff_of_image_eq hφF hy, hback,
    hθ.comp (φ.continuousOn.mono inter_subset_left) fun y hy => hy.2,
    fun y hy => by rw [hθe _ hy.2, φ.left_inv hy.1]⟩

/-- Near a point of the edge: a chart with a lift off the half-plane. -/
theorem exists_edgeBall {x : E3} (hx : x ∈ L.carrier) {V : Set E3} (hV : V ∈ 𝓝 x) :
    ∃ φ : OpenPartialHomeomorph E3 E3, ∃ (r : ℝ) (θ : E3 → ℝ),
      φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3 ∧ 0 < r ∧ x ∈ φ.source ∧ φ x 0 = 0 ∧ φ x 1 = 0 ∧
      (∀ y ∈ φ.source, (y ∈ F ↔ φ y 0 = 0 ∧ 0 ≤ φ y 1) ∧
        (y ∈ L.carrier ↔ φ y 0 = 0 ∧ φ y 1 = 0)) ∧
      ball (φ x) r ⊆ φ.target ∧ (∀ y ∈ φ.source, φ y ∈ ball (φ x) r → y ∈ V) ∧
      (∀ (c : E3) (a : ℝ), c 0 = 0 → c 1 = 0 → 0 < a →
        (∀ t, c + a • axisDir t ∈ ball (φ x) r) →
          |∑ i, linkingIntegral (L i) (axisCircle φ c a)| = 4 * Real.pi) ∧
      IsPreconnected ((φ.source ∩ φ ⁻¹' ball (φ x) r) \ F) ∧
      ContinuousOn θ ((φ.source ∩ φ ⁻¹' ball (φ x) r) \ F) ∧
      ∀ y ∈ (φ.source ∩ φ ⁻¹' ball (φ x) r) \ F,
        (θ y : AddCircle (4 * Real.pi)) = linkSolidAngle L y := by
  obtain ⟨φ, hφ, hxs, hφF, hφL⟩ := hF.2.2.2 x hx
  obtain ⟨r₁, hr₁, hr₁t, hmer⟩ := exists_ball_abs_sum_linkingIntegral_eq hφ hxs hx hφL
  obtain ⟨r₂, hr₂, hr₂t⟩ := Metric.mem_nhds_iff.1 (φ.tendsto_symm hxs hV)
  obtain ⟨hq0, hq1⟩ := (mem_iff_of_image_eq hφL hxs).1 hx
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball : ball (φ x) r ⊆ φ.target :=
    (ball_subset_ball (min_le_left _ _)).trans hr₁t
  set H : Set E3 := {w | w 0 = 0 ∧ 0 ≤ w 1} with hH
  set U : Set E3 := ball (φ x) r \ H with hU
  have hHc : IsClosed H :=
    (isClosed_eq (by fun_prop : Continuous fun w : E3 => w 0) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop : Continuous fun w : E3 => w 1))
  set c₀ : E3 := φ x - (r / 2) • EuclideanSpace.single 1 1 with hc₀
  have hc₀U : c₀ ∈ U := by
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_ball, dist_eq_norm, hc₀, sub_sub_cancel_left, norm_neg, norm_smul]
      simp [abs_of_pos hr]
      linarith
    · have := h.2
      simp [hc₀, hq1] at this
      linarith
  have hstar : StarConvex ℝ c₀ U := fun w hw α β hα hβ hαβ => by
    refine ⟨convex_ball _ _ hc₀U.1 hw.1 hα hβ hαβ, fun hz => hw.2 ?_⟩
    have h0 := hz.1
    have h1 := hz.2
    simp [hc₀, hq0, hq1] at h0 h1
    rcases hβ.eq_or_lt with rfl | hβ'
    · rw [add_zero] at hαβ
      subst hαβ
      simp at h1
      linarith
    refine ⟨h0.resolve_left hβ'.ne', ?_⟩
    nlinarith [mul_nonneg hα hr.le]
  have hUsub : U ⊆ φ.target := fun w hw => hball hw.1
  have himage : φ.symm '' U = (φ.source ∩ φ ⁻¹' ball (φ x) r) \ F := by
    ext y
    refine ⟨?_, fun hy => ⟨φ y, ⟨hy.1.2, fun h => hy.2 ((mem_iff_of_image_eq hφF hy.1.1).2 h)⟩,
      φ.left_inv hy.1.1⟩⟩
    rintro ⟨w, hw, rfl⟩
    refine ⟨⟨φ.map_target (hUsub hw), ?_⟩, fun h => hw.2 ?_⟩
    · rw [mem_preimage, φ.right_inv (hUsub hw)]
      exact hw.1
    · have := (mem_iff_of_image_eq hφF (φ.map_target (hUsub hw))).1 h
      rwa [φ.right_inv (hUsub hw)] at this
  obtain ⟨θ, hθ, hθe⟩ := AddCircle.exists_continuousOn_lift_starConvex hstar hc₀U
    (isOpen_ball.sdiff hHc) (Φ := fun w => linkSolidAngle L (φ.symm w))
    ((continuousOn_linkSolidAngle L).comp (φ.continuousOn_symm.mono hUsub) fun w hw h =>
      (himage ▸ mem_image_of_mem φ.symm hw : φ.symm w ∈ _ \ F).2 (carrier_subset hF h))
  refine ⟨φ, r, fun y => θ (φ y), hφ, hr, hxs, hq0, hq1,
    fun y hy => ⟨mem_iff_of_image_eq hφF hy, mem_iff_of_image_eq hφL hy⟩, hball,
    fun y hy h => ?_, fun c a hc hc' ha hm =>
      (hmer c a hc hc' ha fun t => ball_subset_ball (min_le_left _ _) (hm t)).1, ?_, ?_, ?_⟩
  · have := hr₂t (ball_subset_ball (min_le_right _ _) h)
    rwa [mem_preimage, φ.left_inv hy] at this
  · rw [← himage]
    exact (hstar.isPathConnected hc₀U).isConnected.isPreconnected.image _
      (φ.continuousOn_symm.mono hUsub)
  · exact hθ.comp (φ.continuousOn.mono fun y hy => hy.1.1) fun y hy =>
      ⟨hy.1.2, fun h => hy.2 ((mem_iff_of_image_eq hφF hy.1.1).2 h)⟩
  · intro y hy
    rw [hθe (φ y) ⟨hy.1.2, fun h => hy.2 ((mem_iff_of_image_eq hφF hy.1.1).2 h)⟩,
      φ.left_inv hy.1.1]

/-- A half angle near a point of the edge. -/
theorem exists_halfAngle_edge {p : E3} (hp : p ∈ L.carrier) :
    ∃ V ∈ 𝓝 p, ∃ ψ, IsHalfAngle L F V ψ := by
  classical
  obtain ⟨φ, r, θ, hφ, hr, hps, hq0, hq1, hiff, hball, -, hmer, -, hθ, hθe⟩ :=
    exists_edgeBall hF hp univ_mem
  set V := φ.source ∩ φ ⁻¹' ball (φ p) r with hV
  have hVo : IsOpen V := φ.isOpen_inter_preimage isOpen_ball
  have hFc : IsClosed F := hF.1.isClosed
  set ψ : E3 → AddCircle (4 * Real.pi) := fun y => ((θ y / 2 : ℝ) : AddCircle (4 * Real.pi))
  have hψc : ContinuousOn ψ (V \ F) :=
    (AddCircle.continuous_mk' _).comp_continuousOn (hθ.div_const 2)
  have hψ2 : ∀ y ∈ V \ F, ψ y + ψ y = linkSolidAngle L y := fun y hy => by
    rw [← AddCircle.coe_add, add_halves, hθe y hy]
  refine ⟨V, hVo.mem_nhds ⟨hps, mem_preimage.2 (mem_ball_self hr)⟩, ψ, hψc, hψ2, ?_⟩
  rintro x ⟨⟨hxV, hxF⟩, hxL⟩ W hW g hg
  by_contra hno
  push Not at hno
  obtain ⟨⟨hx0, hx1⟩, hxL'⟩ := And.intro ((hiff x hxV.1).1.1 hxF)
    (fun h => hxL ((hiff x hxV.1).2.2 h))
  have ha : 0 < φ x 1 := lt_of_le_of_ne hx1 fun h => hxL' ⟨hx0, h.symm⟩
  set a := φ x 1 with haa
  set c : E3 := φ x - a • EuclideanSpace.single 1 1 with hc
  have hc0 : c 0 = 0 := by simp [hc, hx0]
  have hc1 : c 1 = 0 := by simp [hc, haa]
  have hmem : ∀ t, c + a • axisDir t ∈ ball (φ p) r := fun t => by
    have hd : ‖c + a • axisDir t - φ p‖ = ‖φ x - φ p‖ := by
      obtain ⟨d0, d1, d2⟩ := axisDir_apply t
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp [Fin.sum_univ_three, hc, hq0, hq1, hx0, ← haa, d0, d1, d2]
      linear_combination a ^ 2 * Real.sin_sq_add_cos_sq t
    rw [mem_ball, dist_eq_norm, hd, ← dist_eq_norm]
    exact hxV.2
  set γ := axisCircle φ c a with hγ
  have hγφ : ∀ t, φ (γ t) = c + a • axisDir t := fun t => φ.right_inv (hball (hmem t))
  have hγV : ∀ t, γ t ∈ V := fun t =>
    ⟨φ.map_target (hball (hmem t)), by rw [mem_preimage, hγφ]; exact hmem t⟩
  have hγs : ContDiff ℝ ∞ γ :=
    contDiff_axisCircle hφ contDiff_const contDiff_const contDiff_id fun t => hball (hmem t)
  have hγ0 : γ 0 = x := by
    have : c + a • axisDir 0 = φ x := by simp [axisDir, hc]
    simp only [hγ, axisCircle]
    rw [this, φ.left_inv hxV.1]
  have hγ2 : γ (2 * Real.pi) = x := by
    rw [hγ, (periodic_axisCircle φ c a).eq, ← hγ, hγ0]
  have hγF : ∀ t ∈ Ioo 0 (2 * Real.pi), γ t ∉ F := fun t ht h => by
    obtain ⟨h0, h1⟩ := (hiff _ (hγV t).1).1.1 h
    rw [hγφ] at h0 h1
    obtain ⟨d0, d1, -⟩ := axisDir_apply t
    simp [hc0, hc1, d0, d1, ha.ne'] at h0 h1
    rcases lt_trichotomy t Real.pi with h' | rfl | h'
    · exact (Real.sin_pos_of_pos_of_lt_pi ht.1 h').ne' h0
    · simp [ha.not_ge] at h1
    · have := Real.sin_pos_of_pos_of_lt_pi (x := t - Real.pi) (by linarith) (by linarith [ht.2])
      rw [Real.sin_sub_pi, h0, neg_zero] at this
      exact lt_irrefl _ this
  -- the half angle along the circle
  set χ : ℝ → AddCircle (4 * Real.pi) := fun t =>
    if γ t ∈ interior W then g (γ t) else ψ (γ t) with hχ
  have hxW : x ∈ interior W := mem_interior_iff_mem_nhds.2 hW
  have hin : ∀ t ∈ Icc 0 (2 * Real.pi), γ t ∈ interior W ∨ t ∈ Ioo 0 (2 * Real.pi) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · exact .inl (hγ0 ▸ hxW)
    rcases ht.2.eq_or_lt with rfl | h2
    · exact .inl (hγ2 ▸ hxW)
    exact .inr ⟨h0, h2⟩
  have hχψ : ∀ t ∈ Ioo 0 (2 * Real.pi), χ t = ψ (γ t) := fun t ht => by
    simp only [hχ]
    split_ifs with h
    · exact hno _ ⟨interior_subset h, hγF t ht⟩
    · rfl
  have hχc : ContinuousOn χ (Icc 0 (2 * Real.pi)) := fun t ht => by
    by_cases htW : γ t ∈ interior W
    · refine ((hg.continuousAt (mem_interior_iff_mem_nhds.1 htW)).comp
        hγs.continuous.continuousAt).continuousWithinAt.congr_of_eventuallyEq ?_ (if_pos htW)
      filter_upwards [nhdsWithin_le_nhds
        (hγs.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds htW))] with s hs
      exact if_pos hs
    · have ht' := (hin t ht).resolve_left htW
      have hat : ContinuousAt ψ (γ t) :=
        hψc.continuousAt ((hVo.sdiff hFc).mem_nhds ⟨hγV t, hγF t ht'⟩)
      refine (hat.comp hγs.continuous.continuousAt).continuousWithinAt.congr_of_eventuallyEq ?_
        (hχψ t ht')
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht')] with s hs
      exact hχψ s hs
  have hΦc : Continuous fun t => linkSolidAngle L (γ t) :=
    (continuousOn_linkSolidAngle L).comp_continuous hγs.continuous fun t h => by
      obtain ⟨e0, e1⟩ := (hiff _ (hγV t).1).2.1 h
      rw [hγφ] at e0 e1
      obtain ⟨d0, d1, -⟩ := axisDir_apply t
      simp [hc0, d0, ha.ne'] at e0
      simp [hc1, d1, ha.ne'] at e1
      simpa [e0, e1] using Real.sin_sq_add_cos_sq t
  have hdouble : EqOn (fun t => χ t + χ t) (fun t => linkSolidAngle L (γ t))
      (Icc 0 (2 * Real.pi)) :=
    EqOn.of_subset_closure (s := Ioo 0 (2 * Real.pi))
      (fun t ht => by simp only [hχψ t ht]; exact hψ2 _ ⟨hγV t, hγF t ht⟩)
      (hχc.add hχc) hΦc.continuousOn Ioo_subset_Icc_self
      (closure_Ioo (by positivity)).superset
  obtain ⟨ξ, hξ, hξe⟩ := AddCircle.exists_continuousOn_lift_convex (convex_Icc 0 (2 * Real.pi))
    ⟨0, left_mem_Icc.2 (by positivity)⟩ hχc
  have hI : uIcc 0 (2 * Real.pi) = Icc 0 (2 * Real.pi) := uIcc_of_le (by positivity)
  have h1 := AddCircle.liftIncrease_eq (Φ := fun t => linkSolidAngle L (γ t)) (c := 0)
    (θ := fun t => ξ t + ξ t) (hI ▸ hξ.add hξ) fun t ht => by
      rw [hI] at ht
      rw [AddCircle.coe_add, hξe t ht, add_zero]
      exact hdouble ht
  have hends : ((ξ (2 * Real.pi) - ξ 0 : ℝ) : AddCircle (4 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, hξe _ (right_mem_Icc.2 (by positivity)),
      hξe _ (left_mem_Icc.2 (by positivity)), sub_eq_zero, hχ]
    simp only [hγ0, hγ2]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 hends
  rw [zsmul_eq_mul] at hk
  have hoff : ∀ t, γ t ∉ curveSupport fun i => L i := fun t h => by
    obtain ⟨e0, e1⟩ := (hiff _ (hγV t).1).2.1 h
    rw [hγφ] at e0 e1
    obtain ⟨d0, d1, -⟩ := axisDir_apply t
    simp [hc0, d0, ha.ne'] at e0
    simp [hc1, d1, ha.ne'] at e1
    simpa [e0, e1] using Real.sin_sq_add_cos_sq t
  have h2 := liftIncrease_angleSum (w := fun _ : Fin n => (1 : ℤ)) (a := fun i => L i)
    (fun i => (L.contDiff i).of_le ENat.LEInfty.out) L.periodic
    (hγs.of_le ENat.LEInfty.out) hoff
  simp only [Int.cast_one, one_mul] at h2
  have h3 := hmer c a hc0 hc1 ha hmem
  rw [← hγ, ← h2] at h3
  simp only [linkSolidAngle] at h1
  rw [h1, show ξ (2 * Real.pi) + ξ (2 * Real.pi) - (ξ 0 + ξ 0) = ((2 * k : ℤ) : ℝ) * (4 * Real.pi)
    by push_cast; linarith, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi),
    mul_left_eq_self₀, or_iff_left (by positivity), ← Int.cast_abs] at h3
  have h4 : |2 * k| = 1 := by exact_mod_cast h3
  rw [abs_eq zero_le_one] at h4
  omega

/-- A half angle near a point of the interior. -/
theorem exists_halfAngle_interior {p : E3} (hp : p ∈ F \ L.carrier) :
    ∃ V ∈ 𝓝 p, ∃ ψ, IsHalfAngle L F V ψ := by
  classical
  obtain ⟨φ, r, θ, hr, hps, hp0, hball, hiff, -, hθ, hθe⟩ :=
    exists_planeChart hF hp univ_mem
  set V := φ.source ∩ φ ⁻¹' ball (φ p) r with hV
  have hVo : IsOpen V := φ.isOpen_inter_preimage isOpen_ball
  set h : E3 → AddCircle (4 * Real.pi) := fun y => ((θ y / 2 : ℝ) : AddCircle (4 * Real.pi))
  have hc : ContinuousOn h V := (AddCircle.continuous_mk' _).comp_continuousOn (hθ.div_const 2)
  set π₂ : AddCircle (4 * Real.pi) := ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi))
  refine ⟨V, hVo.mem_nhds ⟨hps, mem_preimage.2 (mem_ball_self hr)⟩,
    fun y => h y + if φ y 0 < 0 then π₂ else 0, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · have hat : ContinuousAt h y := hc.continuousAt (hVo.mem_nhds hy.1)
    have hφ0 : ContinuousAt (fun y => φ y 0) y :=
      (PiLp.continuous_apply 2 _ 0).continuousAt.comp (φ.continuousAt hy.1.1)
    rcases lt_or_gt_of_ne (fun e => hy.2 ((hiff y hy.1.1).2 e)) with hlt | hgt
    · refine ((hat.add (continuousAt_const (y := π₂))).congr ?_).continuousWithinAt
      filter_upwards [hφ0.eventually (eventually_lt_nhds hlt)] with z hz
      simp [hz]
    · refine (hat.congr ?_).continuousWithinAt
      filter_upwards [hφ0.eventually (eventually_gt_nhds hgt)] with z hz
      simp [not_lt_of_ge hz.le]
  · have h2 : h y + h y = linkSolidAngle L y := by
      rw [← AddCircle.coe_add, add_halves, hθe y hy.1]
    split_ifs
    · rw [add_add_add_comm, h2, mem_halfTurns.1 two_pi_mem_halfTurns, add_zero]
    · rw [add_zero, h2]
  rintro x ⟨⟨hxV, hxF⟩, -⟩ W hW g hg
  by_contra hno
  push Not at hno
  have hx0 := (hiff x hxV.1).1 hxF
  set e := fun y => g y - h y with he
  have hec : Tendsto e (𝓝 x) (𝓝 (e x)) :=
    (hg.continuousAt hW).sub (hc.continuousAt (hVo.mem_nhds hxV))
  have side : ∀ (s : ℝ) (b : AddCircle (4 * Real.pi)),
      s ≠ 0 → (∀ y, 0 < s * φ y 0 → (if φ y 0 < 0 then π₂ else 0) = b) → e x = b := by
    intro s b hs hb
    refine tendsto_nhds_unique_of_frequently_eq hec tendsto_const_nhds ?_
    have hcl : x ∈ closure {y | y ∈ W ∧ y ∈ φ.source ∧ 0 < s * φ y 0} := by
      have : x ∈ closure {y | y ∈ φ.source ∧ 0 < s * φ y 0} := by
        refine mem_closure_of_chart hxV.1 (T := {w | 0 < s * w 0}) (fun y hy h => ⟨hy, h⟩)
          (mem_closure_of_segment (v := s • EuclideanSpace.single 0 1) ?_)
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [hx0]
        nlinarith [mul_pos (mem_Ioi.1 ht) (mul_self_pos.2 hs)]
      rw [mem_closure_iff_nhds] at this ⊢
      intro u hu
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := this _ (inter_mem hu hW)
      exact ⟨y, hy1, hy2, hy3⟩
    refine (mem_closure_iff_frequently.1 hcl).mono fun y ⟨hyW, hys, hy⟩ => ?_
    have hyF : y ∉ F := fun hF' => by
      rw [(hiff y hys).1 hF', mul_zero] at hy
      exact lt_irrefl 0 hy
    simp only [he, hno y ⟨hyW, hyF⟩, add_sub_cancel_left, hb y hy]
  refine two_pi_ne_zero' ((side (-1) π₂ (by norm_num) fun y hy => if_pos (by linarith)).symm.trans
    (side 1 0 one_ne_zero fun y hy => if_neg (by linarith)))

/-- Every point has a half angle near it. -/
theorem exists_halfAngle_nhd (p : E3) :
    ∃ r, 0 < r ∧ ∃ ψ, IsHalfAngle L F (ball p r) ψ := by
  by_cases hp : p ∈ F
  · obtain ⟨V, hV, ψ, hψ⟩ : ∃ V ∈ 𝓝 p, ∃ ψ, IsHalfAngle L F V ψ := by
      by_cases hpL : p ∈ L.carrier
      · exact exists_halfAngle_edge hF hpL
      · exact exists_halfAngle_interior hF ⟨hp, hpL⟩
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    exact ⟨r, hr, ψ, hψ.mono hrV⟩
  · obtain ⟨r, hr, hrF⟩ := Metric.mem_nhds_iff.1 (hF.1.isClosed.isOpen_compl.mem_nhds hp)
    obtain ⟨θ, hθ, hθe⟩ := AddCircle.exists_continuousOn_lift_convex (convex_ball p r)
      ⟨p, mem_ball_self hr⟩ ((continuousOn_linkSolidAngle L).mono fun y hy h =>
        hrF hy (carrier_subset hF h))
    refine ⟨r, hr, fun y => ((θ y / 2 : ℝ) : AddCircle (4 * Real.pi)),
      ((AddCircle.continuous_mk' _).comp_continuousOn (hθ.div_const 2)).mono sdiff_subset,
      fun y hy => by rw [← AddCircle.coe_add, add_halves, hθe y hy.1],
      fun x hx => absurd hx.1.2 (hrF hx.1.1)⟩

/-- Near every point two half angles differ by one half turn. -/
theorem exists_eventually_sub_eq {x : E3} {V : Set E3} (hV : V ∈ 𝓝 x)
    {ψ ψ' : E3 → AddCircle (4 * Real.pi)} (h : IsHalfAngle L F V ψ)
    (h' : IsHalfAngle L F V ψ') :
    ∃ d : halfTurns, ∀ᶠ y in 𝓝 x, y ∉ F → ψ y - ψ' y = d := by
  have hcV : ContinuousOn (fun y => ψ y - ψ' y) (V \ F) := h.continuousOn.sub h'.continuousOn
  by_cases hxF : x ∈ F
  swap
  · have hmem : x ∈ V \ F := ⟨mem_of_mem_nhds hV, hxF⟩
    refine ⟨⟨_, h.sub_mem h' hmem⟩, ?_⟩
    have hn : V \ F ∈ 𝓝 x := inter_mem hV (hF.1.isClosed.isOpen_compl.mem_nhds hxF)
    set S : Set (AddCircle (4 * Real.pi)) := (halfTurns : Set _) \ {ψ x - ψ' x}
    have hS : ψ x - ψ' x ∈ Sᶜ := fun hx => hx.2 rfl
    have hne : ∀ᶠ y in 𝓝 x, ψ y - ψ' y ∈ Sᶜ :=
      (hcV.continuousAt hn).eventually_mem
        ((finite_halfTurns.sdiff : S.Finite).isClosed.isOpen_compl.mem_nhds hS)
    filter_upwards [hne, hn] with y hy hyn _
    by_contra hne'
    exact hy ⟨h.sub_mem h' hyn, hne'⟩
  by_cases hxL : x ∈ L.carrier
  · obtain ⟨φ, r, θ, -, hr, hxs, -, -, -, -, hback, -, hconn, -, -⟩ := exists_edgeBall hF hxL hV
    set N := φ.source ∩ φ ⁻¹' ball (φ x) r with hN
    have hNn : N ∈ 𝓝 x :=
      (φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxs, mem_preimage.2 (mem_ball_self hr)⟩
    obtain ⟨y₀, hy₀, hy₀F⟩ := mem_closure_iff_nhds.1 (mem_closure_compl_surface hF x) _ hNn
    have hsub : N \ F ⊆ V \ F := fun y hy => ⟨hback y hy.1.1 hy.1.2, hy.2⟩
    refine ⟨⟨_, h.sub_mem h' (hsub ⟨hy₀, hy₀F⟩)⟩, mem_of_superset hNn fun y hy hyF => ?_⟩
    exact eq_of_mapsTo_halfTurns hconn (hcV.mono hsub)
      (fun z hz => h.sub_mem h' (hsub hz)) ⟨hy, hyF⟩ ⟨hy₀, hy₀F⟩
  obtain ⟨φ, r, θ, hr, hxs, hx0, hball, hiff, hback, hθ, hθe⟩ :=
    exists_planeChart hF ⟨hxF, hxL⟩ hV
  set N := φ.source ∩ φ ⁻¹' ball (φ x) r with hN
  have hNo : IsOpen N := φ.isOpen_inter_preimage isOpen_ball
  have hxN : x ∈ N := ⟨hxs, mem_preimage.2 (mem_ball_self hr)⟩
  set g : E3 → AddCircle (4 * Real.pi) := fun y => ((θ y / 2 : ℝ) : AddCircle (4 * Real.pi))
  have hgc : ContinuousOn g N := (AddCircle.continuous_mk' _).comp_continuousOn (hθ.div_const 2)
  -- the two sides
  set P : ℝ → Set E3 := fun s => φ.symm '' (ball (φ x) r ∩ {w | 0 < s * w 0}) with hP
  have hPconn : ∀ s, IsPreconnected (P s) := fun s => by
    refine IsPreconnected.image ?_ _ (φ.continuousOn_symm.mono fun w hw => hball hw.1)
    exact ((convex_ball _ _).inter (convex_halfSpace_gt
      (s • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).toLinearMap).isLinear 0)).isPreconnected
  have hPsub : ∀ s, P s ⊆ N \ F := fun s => by
    rintro _ ⟨w, ⟨hw, hws⟩, rfl⟩
    refine ⟨⟨φ.map_target (hball hw), ?_⟩, fun hF' => ?_⟩
    · rw [mem_preimage, φ.right_inv (hball hw)]
      exact hw
    · have := (hiff _ (φ.map_target (hball hw))).1 hF'
      rw [φ.right_inv (hball hw)] at this
      simp [this] at hws
  have hPne : ∀ s : ℝ, |s| = 1 → (P s).Nonempty := fun s hs => by
    refine ⟨_, mem_image_of_mem _ (x := φ x + (s * (r / 2)) • EuclideanSpace.single 0 1)
      ⟨?_, ?_⟩⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      simp [hs, abs_of_pos hr]
      linarith
    · have h2 : s * s = 1 := by rw [← abs_mul_abs_self s, hs, one_mul]
      simp [hx0]
      rw [← mul_assoc, h2, one_mul]
      linarith
  have hcover : ∀ y ∈ N, y ∉ F → y ∈ P 1 ∨ y ∈ P (-1) := fun y hy hyF => by
    rcases lt_or_gt_of_ne (fun e => hyF ((hiff y hy.1).2 e)) with hlt | hgt
    · exact .inr ⟨φ y, ⟨hy.2, by simp [hlt]⟩, φ.left_inv hy.1⟩
    · exact .inl ⟨φ y, ⟨hy.2, by simp [hgt]⟩, φ.left_inv hy.1⟩
  obtain ⟨p₁, hp₁⟩ := hPne 1 abs_one
  obtain ⟨p₂, hp₂⟩ := hPne (-1) (by norm_num)
  have hside : ∀ f, IsHalfAngle L F V f →
      (∀ y ∈ P 1, f y - g y = f p₁ - g p₁) ∧ (∀ y ∈ P (-1), f y - g y = f p₂ - g p₂) ∧
        f p₁ - g p₁ ∈ halfTurns ∧ f p₂ - g p₂ ∈ halfTurns ∧ f p₁ - g p₁ ≠ f p₂ - g p₂ := by
    intro f hf
    have hsub : N \ F ⊆ V \ F := fun y hy => ⟨(hback y hy.1.1 hy.1.2).1, hy.2⟩
    have hm : ∀ y ∈ N \ F, f y - g y ∈ halfTurns := fun y hy => by
      rw [mem_halfTurns, sub_add_sub_comm, hf.add_self y (hsub hy), ← AddCircle.coe_add,
        add_halves, hθe y hy.1, sub_self]
    have hc : ContinuousOn (fun y => f y - g y) (N \ F) :=
      (hf.continuousOn.mono hsub).sub (hgc.mono sdiff_subset)
    have hk : ∀ s, ∀ y ∈ P s, ∀ z ∈ P s, f y - g y = f z - g z := fun s y hy z hz =>
      eq_of_mapsTo_halfTurns (hPconn s) (hc.mono (hPsub s)) (fun w hw => hm w (hPsub s hw)) hy hz
    refine ⟨fun y hy => hk 1 y hy p₁ hp₁, fun y hy => hk (-1) y hy p₂ hp₂, hm _ (hPsub _ hp₁),
      hm _ (hPsub _ hp₂), fun heq => ?_⟩
    obtain ⟨y, hy, hne⟩ := hf.not_extends x ⟨⟨mem_of_mem_nhds hV, hxF⟩, hxL⟩ N
      (hNo.mem_nhds hxN) (fun y => g y + (f p₁ - g p₁)) (hgc.add continuousOn_const)
    refine hne ?_
    rcases hcover y hy.1 hy.2 with hp | hp
    · rw [← hk 1 y hp p₁ hp₁, add_sub_cancel]
    · rw [heq, ← hk (-1) y hp p₂ hp₂, add_sub_cancel]
  obtain ⟨hA, hB, hA', hB', hAB⟩ := hside ψ h
  obtain ⟨hC, hD, hC', hD', hCD⟩ := hside ψ' h'
  have htwo : (ψ p₁ - g p₁) - (ψ p₂ - g p₂) = (ψ' p₁ - g p₁) - (ψ' p₂ - g p₂) := by
    rcases eq_zero_or_eq_two_pi (sub_mem hA' hB') with e | e
    · exact absurd (sub_eq_zero.1 e) hAB
    rcases eq_zero_or_eq_two_pi (sub_mem hC' hD') with e' | e'
    · exact absurd (sub_eq_zero.1 e') hCD
    rw [e, e']
  refine ⟨⟨(ψ p₁ - g p₁) - (ψ' p₁ - g p₁), sub_mem hA' hC'⟩,
    mem_of_superset (hNo.mem_nhds hxN) fun y hy hyF => ?_⟩
  show ψ y - ψ' y = (ψ p₁ - g p₁) - (ψ' p₁ - g p₁)
  rcases hcover y hy hyF with hp | hp
  · rw [← hA y hp, ← hC y hp, sub_sub_sub_cancel_right]
  · rw [sub_eq_sub_iff_sub_eq_sub.1 htwo, ← hB y hp, ← hD y hp, sub_sub_sub_cancel_right]

/-- **Half the solid angle.**  Off a spanning surface the solid angle of the link has a continuous
half. -/
theorem exists_halfAngle :
    ∃ ψ : E3 → AddCircle (4 * Real.pi), ContinuousOn ψ Fᶜ ∧
      ∀ y ∉ F, ψ y + ψ y = linkSolidAngle L y := by
  classical
  choose r hr e he using exists_halfAngle_nhd hF
  have hdiff : ∀ i j : E3, ∀ x ∈ ball i (r i) ∩ ball j (r j),
      ∃ d : halfTurns, ∀ᶠ y in 𝓝 x, y ∉ F → e j y - e i y = d := fun i j x hx =>
    exists_eventually_sub_eq hF ((isOpen_ball.inter isOpen_ball).mem_nhds hx)
      ((he j).mono inter_subset_right) ((he i).mono inter_subset_left)
  choose! D hD using hdiff
  have hDc : ∀ i j, ∀ x ∈ ball i (r i) ∩ ball j (r j), ∀ y ∈ ball i (r i) ∩ ball j (r j),
      D i j x = D i j y := by
    intro i j x hx y hy
    refine Subtype.ext (eq_of_mapsTo_halfTurns
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (f := fun w => (D i j w : AddCircle (4 * Real.pi))) (fun w hw => ?_)
      (fun w _ => (D i j w).2) hx hy)
    have hn := (isOpen_ball.inter isOpen_ball).mem_nhds hw
    refine ((continuousAt_const (y := (D i j w : AddCircle (4 * Real.pi)))).congr ?_
      ).continuousWithinAt
    filter_upwards [eventually_eventually_nhds.2 (hD i j w hw), hn] with w' hw' hw'A
    obtain ⟨z, ⟨h1, h2⟩, hz⟩ := mem_closure_iff_nhds.1 (mem_closure_compl_surface hF w') _
      ((hD i j w' hw'A).and hw')
    exact (h2 hz).symm.trans (h1 hz)
  let c : E3 → E3 → halfTurns := fun i j =>
    if hne : (ball i (r i) ∩ ball j (r j)).Nonempty then D i j hne.some else 0
  have hc : ∀ i j, ∀ x ∈ ball i (r i) ∩ ball j (r j), c i j = D i j x := fun i j x hx => by
    have hne : (ball i (r i) ∩ ball j (r j)).Nonempty := ⟨x, hx⟩
    show dite _ _ _ = _
    rw [dif_pos hne]
    exact hDc i j _ hne.some_mem x hx
  obtain ⟨u, hu, hsub⟩ := exists_locallyConstant_sub_eq_of_cocycle (fun i => ball i (r i))
    (fun i => isOpen_ball) (fun q => ⟨q, mem_ball_self (hr q)⟩) c (by
      rintro i j k q ⟨⟨hi, hj⟩, hk⟩
      obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, hz⟩ := mem_closure_iff_nhds.1 (mem_closure_compl_surface hF q) _
        (((hD i j q ⟨hi, hj⟩).and (hD j k q ⟨hj, hk⟩)).and (hD i k q ⟨hi, hk⟩))
      rw [hc i j q ⟨hi, hj⟩, hc j k q ⟨hj, hk⟩, hc i k q ⟨hi, hk⟩]
      apply Subtype.ext
      rw [AddSubgroup.coe_add, ← h1 hz, ← h2 hz, ← h3 hz]
      abel)
  set ψ : E3 → AddCircle (4 * Real.pi) :=
    fun y => e y y - (u y y : AddCircle (4 * Real.pi)) with hψ
  have hψi : ∀ i, ∀ y ∈ ball i (r i), y ∉ F → ψ y = e i y - u i y := by
    intro i y hy hyF
    have hyy : y ∈ ball i (r i) ∩ ball y (r y) := ⟨hy, mem_ball_self (hr y)⟩
    have h1 := (hD i y y hyy).self_of_nhds hyF
    rw [← hc i y y hyy, sub_eq_iff_eq_add] at h1
    simp only [hψ]
    rw [← hsub i y y hyy, AddSubgroup.coe_add, h1]
    abel
  refine ⟨ψ, fun x hx => ?_, fun y hy => ?_⟩
  · have hn : ball x (r x) \ F ∈ 𝓝 x :=
      (isOpen_ball.sdiff hF.1.isClosed).mem_nhds ⟨mem_ball_self (hr x), hx⟩
    refine ((((he x).continuousOn.continuousAt hn).sub
      (continuousAt_const (y := (u x x : AddCircle (4 * Real.pi))))).congr ?_).continuousWithinAt
    filter_upwards [hn, hu x x (mem_ball_self (hr x))] with y hy h2
    simp only [Pi.sub_apply]
    rw [hψi x y hy.1 hy.2, h2]
  · simp only [hψ]
    rw [sub_add_sub_comm, (he y).add_self y ⟨mem_ball_self (hr y), hy⟩,
      mem_halfTurns.1 (u y y).2, sub_zero]

end Knot.GordonLitherland

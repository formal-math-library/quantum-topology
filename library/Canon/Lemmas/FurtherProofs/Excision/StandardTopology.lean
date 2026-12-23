/-
The topology of the standard cobordism of an excision.
-/
import Canon.Lemmas.Supplements.Excision.ProductChart
import Canon.Lemmas.FurtherProofs.Excision.CutBoxes
import Canon.Lemmas.FurtherProofs.Excision.EndCurves
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.NeckChart
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FlatCurve
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SlightLocus

/-!
# The topology of the standard cobordism

The singular surface of the standard cobordism of an excision and the surface dual to `w₂` are
closed and have codimension two, and each point can be moved out along the ends, within its stratum.
So bundles over the cobordism with given markings are unique.

## Main results

* `Supplements.Excision.exists_chart_curve`, `Supplements.Excision.exists_chart_surfaces`:
  charts in which the surface dual to `w₂` is a plane, and a half plane with its edge in the
  singular surface.
* `FarTopology.Excision.TorusExcision.StandardCobordism.isCodimTwoAt_curve`: the surface dual to
  `w₂` is a submanifold off the singular surface.
* `FarTopology.Excision.TorusExcision.StandardCobordism.isFlatAt_curve`: the surface dual to `w₂`
  is flat.
* `FarTopology.Excision.TorusExcision.StandardCobordism.isSlight_surfaces`: the two surfaces have
  codimension two.
* `FarTopology.Excision.TorusExcision.StandardCobordism.exists_isPreconnected`: no part is closed.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis.ProductField
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FarTopology.Excision.TorusExcision.StandardCobordism

open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official Supplements.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)

theorem continuousOn_left : ContinuousOn S.left (Iio 0 ×ˢ univ) := fun q hq =>
  (isLocalDiffeomorphAt_left S hq.1 q.2).contMDiffAt.continuousAt.continuousWithinAt

theorem continuousOn_right : ContinuousOn S.right (Ioi 0 ×ˢ univ) := fun q hq =>
  (isLocalDiffeomorphAt_right S hq.1 q.2).contMDiffAt.continuousAt.continuousWithinAt

instance : SigmaCompactSpace S.W := isSigmaCompact_univ_iff.1 <| by
  have h1 : IsSigmaCompact (S.left '' (Iic (-1) ×ˢ univ)) :=
    (isSigmaCompact_univ.of_isClosed_subset (isClosed_Iic.prod isClosed_univ)
      (subset_univ _)).image_of_continuousOn
        ((continuousOn_left S).mono (prod_mono_left (Iic_subset_Iio.2 (by norm_num))))
  have h2 : IsSigmaCompact (S.right '' (Ici 1 ×ˢ univ)) :=
    (isSigmaCompact_univ.of_isClosed_subset (isClosed_Ici.prod isClosed_univ)
      (subset_univ _)).image_of_continuousOn
        ((continuousOn_right S).mono (prod_mono_left (Ici_subset_Ioi.2 (by norm_num))))
  have h3 {A B : Set S.W} (hA : IsSigmaCompact A) (hB : IsSigmaCompact B) :
      IsSigmaCompact (A ∪ B) := by
    rw [union_eq_iUnion]
    exact isSigmaCompact_iUnion _ (Bool.forall_bool.2 ⟨hB, hA⟩)
  refine (h3 (isCompact_standardMiddle S).isSigmaCompact (h3 h1 h2)).of_isClosed_subset
    isClosed_univ fun m _ => ?_
  by_cases hm : m ∈ S.left '' (Iio (-1) ×ˢ univ) ∪ S.right '' (Ioi 1 ×ˢ univ)
  · exact .inr (hm.imp (fun h => image_mono (prod_mono_left Iio_subset_Iic_self) h)
      fun h => image_mono (prod_mono_left Ioi_subset_Ici_self) h)
  · exact .inl hm

/-- A set is closed if it is closed in both pieces. -/
private theorem isClosed_of_pieces {A : Set S.W}
    (h : ∀ t, ∀ y ∉ D.tori, S.body (t, y) ∉ A → ∀ᶠ q in 𝓝 (t, y), S.body q ∉ A)
    (h' : ∀ q, S.neck q ∉ A → ∀ᶠ p in 𝓝 q, S.neck p ∉ A) : IsClosed A := by
  refine ⟨isOpen_iff_mem_nhds.2 fun m hm => ?_⟩
  rcases S.cover.superset (mem_univ m) with ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ | ⟨q, rfl⟩
  · rw [← S.isLocalDiffeomorphOn_body.isLocalHomeomorphOn.map_nhds_eq
      (show (t, y) ∈ univ ×ˢ D.toriᶜ from ⟨trivial, hy⟩)]
    exact h t y hy hm
  · rw [← S.isLocalDiffeomorph_neck.isLocalHomeomorph.map_nhds_eq]
    exact h' q hm

/-- The points of the first piece near a given one. -/
private theorem eventually_notMem_tori (t : ℝ) {y : X.Y} (hy : y ∉ D.tori) {A : Set X.Y}
    (hA : IsClosed A) (hyA : y ∉ A) : ∀ᶠ q : ℝ × X.Y in 𝓝 (t, y), q.2 ∉ D.tori ∧ q.2 ∉ A :=
  (continuous_snd.tendsto (t, y)).eventually
    (((isClosed_tori D).isOpen_compl.eventually_mem hy).and (hA.isOpen_compl.eventually_mem hyA))

theorem isClosed_surface : IsClosed S.surface := by
  refine S.isClosed_of_pieces (fun t y hy h => ?_) fun q _ => .of_forall fun p =>
    neck_notMem_surface S p
  filter_upwards [eventually_notMem_tori t hy X.isClosed_link
    ((body_mem_surface_iff S hy).not.1 h)] with q hq using (body_mem_surface_iff S hq.1).not.2 hq.2

/-- The surface dual to `w₂` in the neck. -/
private theorem neck_mem_curve (θ : Circle × Circle) (z : ℂ) :
    S.neck (θ, z) ∈ S.curve ↔ θ ∈ D.feet := by
  by_cases hz : (z ^ 2).im = 0
  · exact S.neck_mem_curve_iff θ hz
  · rw [S.neck_eq θ z hz, S.body_mem_curve_iff _ (D.isCollarPair.notMem_coreTori _ θ hz),
      D.isCollarPair.mem_curve_iff]

theorem isClosed_curve : IsClosed S.curve := by
  refine S.isClosed_of_pieces (fun t y hy h => ?_) fun q h => ?_
  · filter_upwards [eventually_notMem_tori t hy X.isLinkLocus.1
      ((S.body_mem_curve_iff t hy).not.1 h)] with q hq using
        (S.body_mem_curve_iff q.1 hq.1).not.2 hq.2
  · have h1 : ∀ᶠ p : (Circle × Circle) × ℂ in 𝓝 q, p.1 ∉ D.feet :=
      continuous_fst.continuousAt.eventually (D.feet.finite_toSet.isClosed.isOpen_compl.mem_nhds
        ((S.neck_mem_curve q.1 q.2).not.1 h))
    filter_upwards [h1] with p hp using (S.neck_mem_curve p.1 p.2).not.2 hp

/-- A chart of the three-manifold at a point off the tori gives one of the cobordism that reads off
the time and the coordinates of the point. -/
private theorem exists_bodyChart (t : ℝ) {y : X.Y} (hy : y ∉ D.tori)
    {φ : OpenPartialHomeomorph X.Y (Coord 3)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.Y)
    (hyφ : y ∈ φ.source) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ S.W, S.body (t, y) ∈ ψ.source ∧
      ∀ m ∈ ψ.source, ∃ s, ∃ x ∈ φ.source, x ∉ D.tori ∧ S.body (s, x) = m ∧
        ψ m = joinTime s (φ x) := by
  obtain ⟨ψ, hψ, hmem, h⟩ := exists_productChart
    (S.isLocalDiffeomorphOn_body ⟨(t, y), trivial, hy⟩) hφ hyφ (O := univ ×ˢ D.toriᶜ)
    (prod_mem_nhds univ_mem ((isClosed_tori D).isOpen_compl.mem_nhds hy))
  refine ⟨ψ, hψ, hmem, fun m hm => ?_⟩
  obtain ⟨q, hq, hqφ, hm, he⟩ := h m hm
  exact ⟨q.1, q.2, hqφ, hq.2, hm, he⟩

/-- Off the singular surface the surface of the marking is a plane in some chart. -/
theorem _root_.Supplements.Excision.exists_chart_curve {m : S.W} (hm : m ∈ S.curve \ S.surface) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ S.W, m ∈ ψ.source ∧
      ∀ y ∈ ψ.source, y ∈ S.curve ↔ ψ y 2 = 0 ∧ ψ y 3 = 0 := by
  rcases S.cover.superset (mem_univ m) with ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ | ⟨⟨⟨a, b⟩, z⟩, rfl⟩
  · rw [Set.mem_sdiff, S.body_mem_curve_iff t hy, body_mem_surface_iff S hy] at hm
    obtain ⟨φ, hφ, hyφ, hφC⟩ := X.isLinkLocus.2.1 y hm
    obtain ⟨ψ, hψ, hmem, h⟩ := S.exists_bodyChart t hy hφ hyφ
    refine ⟨ψ, hψ, hmem, fun m hm => ?_⟩
    obtain ⟨s, x, hx, hxT, rfl, he⟩ := h m hm
    rw [S.body_mem_curve_iff s hxT, hφC x hx, he]
    rfl
  · have hθ := (S.neck_mem_curve _ z).1 hm.1
    obtain ⟨α, rfl⟩ := Circle.exp_surjective a
    obtain ⟨β, rfl⟩ := Circle.exp_surjective b
    have h1 {s t : ℝ} (h : |s - t| < 1) : Circle.exp s = Circle.exp t ↔ s = t := by
      refine ⟨fun e => ?_, congrArg _⟩
      have h2 := Circle.arg_exp (x := s - t) (by linarith [neg_lt_of_abs_lt h, Real.two_le_pi])
        (by linarith [lt_of_abs_lt h, Real.two_le_pi])
      rw [Circle.exp_sub, e, div_self', Circle.coe_one, Complex.arg_one] at h2
      linarith
    let O : Set (Coord 4) := {v | |v 2 - α| < 1 ∧ |v 3 - β| < 1 ∧ (neckParam v).1 ∉
      (D.feet : Set (Circle × Circle)) \ {(Circle.exp α, Circle.exp β)}}
    have hO : IsOpen O :=
      (isOpen_lt (f := fun v : Coord 4 => |v 2 - α|) (by fun_prop) continuous_const).inter
        ((isOpen_lt (f := fun v : Coord 4 => |v 3 - β|) (by fun_prop) continuous_const).inter
          (((D.feet.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).preimage
            (continuous_fst.comp contMDiff_neckParam.continuous)))
    have hx : (neckChart S).chart (WithLp.toLp 2 ![z.re, z.im, α, β]) =
        S.neck ((Circle.exp α, Circle.exp β), z) :=
      congrArg S.neck (Prod.ext rfl (Complex.ext (by simp [neckParam]) (by simp [neckParam])))
    obtain ⟨ψ, hψ, hmem, h⟩ := exists_mem_maximalAtlas_of_isLocalDiffeomorphAt
      (isLocalDiffeomorph_neckChart S (WithLp.toLp 2 ![z.re, z.im, α, β]))
      (hO.mem_nhds (by simp [O, neckParam])) (WithLp.toLp 2 ![0, 0, α, β])
    refine ⟨ψ, hψ, hx ▸ hmem, fun y hy => ?_⟩
    obtain ⟨⟨h2, h3, h4⟩, he⟩ := h y hy
    have h5 : y ∈ S.curve ↔ (neckParam (ψ y + WithLp.toLp 2 ![0, 0, α, β])).1 ∈ D.feet := by
      refine Iff.trans ?_ (S.neck_mem_curve _ (planePart (ψ y + WithLp.toLp 2 ![0, 0, α, β])))
      exact (congrArg (· ∈ S.curve) he.symm).to_iff
    have h6 : (neckParam (ψ y + WithLp.toLp 2 ![0, 0, α, β])).1 ∈ D.feet ↔ _ =
        (Circle.exp α, Circle.exp β) :=
      ⟨fun h => by_contra fun h' => h4 ⟨h, h'⟩, fun h => h ▸ hθ⟩
    rw [h5, h6, Prod.ext_iff]
    refine (and_congr (h1 h2) (h1 h3)).trans ?_
    show ψ y 2 + α = α ∧ ψ y 3 + β = β ↔ _
    rw [add_eq_right, add_eq_right]

/-- At a point of the singular surface some chart shows this surface as a plane and the surface of
the marking as a half plane whose edge lies in the plane. -/
theorem _root_.Supplements.Excision.exists_chart_surfaces {m : S.W}
    (hm : m ∈ S.curve ∩ S.surface) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ S.W, m ∈ ψ.source ∧
      ∀ y ∈ ψ.source, (y ∈ S.surface ↔ ψ y 2 = 0 ∧ ψ y 3 = 0) ∧
        (y ∈ S.curve ↔ ψ y 1 = 0 ∧ ψ y 3 = 0 ∧ 0 ≤ ψ y 2) := by
  obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hm.2
  have hyT := D.isCollarPair.notMem_coreTori_of_mem_link hy
  obtain ⟨φ, hφ, hyφ, hφC⟩ := X.isLinkLocus.2.2 y ⟨(S.body_mem_curve_iff t hyT).1 hm.1, hy⟩
  obtain ⟨ψ, hψ, hmem, h⟩ := S.exists_bodyChart t hyT hφ hyφ
  refine ⟨ψ, hψ, hmem, fun m hm => ?_⟩
  obtain ⟨s, x, hx, hxT, rfl, he⟩ := h m hm
  rw [S.body_mem_curve_iff s hxT, body_mem_surface_iff S hxT, (hφC x hx).1, (hφC x hx).2, he]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Off the singular surface the surface of the marking is a plane in some coordinates. -/
private theorem exists_coordinates {m : S.W} (hm : m ∈ S.curve \ S.surface) :
    ∃ φ : OpenPartialHomeomorph (Coord 4) S.W, ∃ x ∈ φ.source, φ x = m ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ φ.source ∧
        ∀ v ∈ φ.source, φ v ∈ S.curve ↔ v 2 = x 2 ∧ v 3 = x 3 := by
  obtain ⟨ψ, hψ, hmψ, h⟩ := exists_chart_curve S hm
  have h0 := (h m hmψ).1 hm.1
  refine ⟨ψ.symm, ψ m, ψ.map_source hmψ, ψ.left_inv hmψ,
    contMDiffOn_symm_of_mem_maximalAtlas hψ, fun v hv => ?_⟩
  rw [h _ (ψ.map_target hv), ψ.right_inv hv, h0.1, h0.2]

/-- **The surface of the marking** has codimension two off the singular surface. -/
theorem isCodimTwoAt_curve {m : S.W} (hm : m ∈ S.curve \ S.surface) :
    IsCodimTwoAt 4 (univ \ S.surface) S.curve m := by
  have h1 : univ \ S.surface ∈ 𝓝 m :=
    compl_eq_univ_sdiff S.surface ▸ S.isClosed_surface.isOpen_compl.mem_nhds hm.2
  obtain ⟨φ, x, hx, rfl, -, h⟩ := S.exists_coordinates hm
  exact GaugeAnalysis.Marking.isCodimTwoAt_of_parametrisation φ hx (i := 2) (j := 3) (by decide)
    (eventually_of_mem (φ.open_source.mem_nhds hx) h) h1

theorem isFlatAt_curve {m : S.W} (hm : m ∈ S.curve \ S.surface) : IsFlatAt S.curve m := by
  obtain ⟨φ, x, hx, rfl, -, h⟩ := S.exists_coordinates hm
  let e : Coord 4 ≃ₜ ℂ × EuclideanSpace ℝ (Fin 2) :=
    { toFun v := (⟨v 2 - x 2, v 3 - x 3⟩, !₂[v 0, v 1])
      invFun p := !₂[p.2 0, p.2 1, p.1.re + x 2, p.1.im + x 3]
      left_inv v := by
        ext k
        fin_cases k <;> simp
      right_inv p := by
        refine Prod.ext (Complex.ext (by simp) (by simp)) (PiLp.ext fun k => ?_)
        fin_cases k <;> rfl
      continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun v : Coord 4 => (v 2 - x 2, v 3 - x 3)) (by fun_prop)).prodMk (by fun_prop)
      continuous_invFun := by fun_prop }
  refine ⟨2, φ.symm.trans e.toOpenPartialHomeomorph, ⟨φ.map_source hx, trivial⟩, fun y hy => ?_⟩
  have h1 := h _ (φ.map_target hy.1)
  rw [φ.right_inv hy.1] at h1
  rw [h1, ← sub_eq_zero, ← sub_eq_zero (b := x 3)]
  exact (Complex.ext_iff (z := ⟨φ.symm y 2 - x 2, φ.symm y 3 - x 3⟩) (w := 0)).symm

/-- **The two surfaces** have codimension two. -/
theorem isSlight_surfaces (A : BifoldAtlas 4 (𝓡 4) S.W S.surface) :
    IsSlight 𝓘(ℝ, Coord 4) (proj ⁻¹' ((S.surface ∪ S.curve)ᶜ : Set (Bifold A)) :
      Set (Cover 𝓘(ℝ, Coord 4) (Bifold A)))ᶜ := by
  refine isSlight_of_forall_exists A (by norm_num) S.isClosed_curve fun m hm => ?_
  obtain ⟨φ, x, hx, rfl, hφ, h⟩ := S.exists_coordinates hm
  refine ⟨φ.target, φ.open_target.mem_nhds (φ.map_source hx), φ.source,
    φ.source ∩ {v | v 2 = x 2 ∧ v 3 = x 3}, φ, φ.open_source, inter_subset_left, hφ,
      fun y hy => ⟨φ.symm y, ⟨φ.map_target hy.1, (h _ (φ.map_target hy.1)).1 ?_⟩,
        φ.right_inv hy.1⟩, ?_⟩
  · rw [φ.right_inv hy.1]
    exact hy.2
  · have h1 : {v : Coord 4 | v 2 = x 2 ∧ v 3 = x 3} ⊆
        range fun p : ℝ × ℝ => (!₂[p.1, p.2, x 2, x 3] : Coord 4) := fun v hv => by
      refine ⟨(v 0, v 1), PiLp.ext fun k => ?_⟩
      fin_cases k
      exacts [rfl, rfl, hv.1.symm, hv.2.symm]
    have h2 : ContDiff ℝ 1 fun p : ℝ × ℝ => (!₂[p.1, p.2, x 2, x 3] : Coord 4) :=
      contDiff_piLp' 2 fun k => by fin_cases k <;> simp <;> fun_prop
    refine (add_le_add_left ((dimH_mono (inter_subset_right.trans h1)).trans h2.dimH_range_le)
      2).trans ?_
    simp
    norm_num

/-- **No part is closed**: each point is joined to the ends within its stratum. -/
theorem exists_isPreconnected (m : S.W) : ∃ C : Set S.W, IsPreconnected C ∧ m ∈ C ∧
    (C ∩ (S.left '' (Iio (-1) ×ˢ univ) ∪ S.right '' (Ioi 1 ×ˢ univ))).Nonempty ∧
      ∀ y ∈ C, y ∈ S.surface ↔ m ∈ S.surface := by
  rcases S.cover.superset (mem_univ m) with ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ | ⟨⟨θ, z⟩, rfl⟩
  · refine ⟨S.body '' (univ ×ˢ {y}), (isPreconnected_univ.prod isPreconnected_singleton).image _
      (S.isLocalDiffeomorphOn_body.contMDiffOn.continuousOn.mono
        (prod_mono_right (singleton_subset_iff.2 hy))), ⟨(t, y), ⟨trivial, rfl⟩, rfl⟩,
      ⟨S.body (-2, y), ⟨(-2, y), ⟨trivial, rfl⟩, rfl⟩, .inl ⟨(-2, y), ⟨?_, trivial⟩, ?_⟩⟩, ?_⟩
    · norm_num
    · exact left_of_off S _ hy
    · rintro _ ⟨⟨s, y'⟩, ⟨-, rfl⟩, rfl⟩
      rw [body_mem_surface_iff S hy, body_mem_surface_iff S hy]
  · refine ⟨range S.neck, isPreconnected_range S.isLocalDiffeomorph_neck.contMDiff.continuous,
      mem_range_self _, ⟨_, mem_range_self _, .inl ⟨(-2, D.collar 0 (θ, 0)), ⟨?_, trivial⟩,
        left_of_core S _ 0 θ⟩⟩, ?_⟩
    · norm_num
    · rintro _ ⟨q, rfl⟩
      exact iff_of_false (neck_notMem_surface S _) (neck_notMem_surface S _)

end FarTopology.Excision.TorusExcision.StandardCobordism

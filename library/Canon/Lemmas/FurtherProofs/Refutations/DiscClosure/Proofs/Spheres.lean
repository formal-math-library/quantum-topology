/-
Spheres in the piece of the flip manifold bound balls.
-/
import Canon.Bridge.Proofs.CassonGordon.CutAndPaste
import Canon.Bridge.Proofs.Export.Waldhausen.IrreducibleBalls
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.Links3.Proofs.Manifold.SmoothIrreducible
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.Piece
import Canon.Lemmas.Surface.DiscFillingSurjective
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Manifold3.ThurstonNorm.Proofs.CleanLevels.BoundaryLevels
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.Irreducible

/-!
# Spheres in the piece of the flip manifold

The annulus `b = 1 / 2` cuts the piece in two parts.  Each lies in the product of an open surface
and a circle, where spheres bound balls.  Loops of the annulus that are null-homotopic in a part are
null-homotopic in the annulus.  So a sphere in the piece bounds a ball in the flip manifold.  The
rest of the flip manifold does not fit in a ball, so the ball lies in the piece.

## Main results

* `FurtherProofs.DiscClosure.Hole.spheresBoundBalls_piece`
-/

open Set Metric Function Filter Topology Published3.Links.SmoothIrreducible
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DiscClosure

/-- Spheres bound balls in open sets that are products of an open surface and a circle. -/
theorem ballsIn_of_homeomorph {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) {O : Set N} (hO : IsOpen O) {S : Type} [TopologicalSpace S]
    [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [NoncompactSpace S]
    (hS : ∀ x : S, Surface.IsPlanarAt x) (e : S × Circle ≃ₜ O) : CassonGordon.BallsIn O := by
  choose c hc using hS
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range c, chartAt := c, mem_chart_source := hc, chart_mem_atlas := mem_range_self }
  have h1 : Manifold3.IsIrreducible (⟨O, hO⟩ : TopologicalSpace.Opens N) :=
    Manifold3.forall_bicollar_exists_ball_of_homeomorph e fun _ h =>
      Manifold3.exists_ball_of_bicollar_of_isPresentation
        (MappingTorusB.isPresentation_prod_circle S) Manifold3.isIrreducible_prod_real_of_noncompact
        h
  exact CassonGordon.ballsIn_of_spheresBoundBalls (spheresBoundBalls_iff.2 fun _ hZO hZ =>
    Export.exists_smoothBall_of_isIrreducible o h1 hZO hZ.1 hZ.2)

/-- **Balls in a part.**  Let each point outside of an open set lie in a connected set outside of it
that does not fit in a chart.  Then a ball whose boundary lies in the open set lies there too. -/
theorem spheresBoundBalls_of_ballsIn {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {O : Set N} (hb : CassonGordon.BallsIn O)
    (hO : ∀ y ∉ O, ∃ K : Set N, IsPreconnected K ∧ y ∈ K ∧ Disjoint K O ∧
      ∀ Φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), Φ.target = univ → ¬ K ⊆ Φ.source) :
    Canon.Chartwise.SpheresBoundBalls O := by
  intro U f hU hf hr hZO hs
  obtain ⟨Φ, h1, h2, h3, h4, -⟩ := hb _ ⟨hs, U, f, hU, hf, hr, rfl⟩ hZO
  refine ⟨Φ, h1, h2, h3, h4, fun y hy => by_contra fun hyO => ?_⟩
  obtain ⟨K, hK, hyK, hKO, hKΦ⟩ := hO y hyO
  have hB : IsClosed (Φ.symm '' closedBall 0 1) := ((isCompact_closedBall _ _).image_of_continuousOn
    (Φ.continuousOn_symm.mono (h3 ▸ subset_univ _))).isClosed
  have hi : Φ.symm '' ball 0 1 ⊆ interior (Φ.symm '' closedBall 0 1) :=
    interior_maximal (image_mono ball_subset_closedBall)
      (Φ.symm.isOpen_image_of_subset_source isOpen_ball ((subset_univ _).trans_eq h3.symm))
  -- the connected set does not meet the boundary of the ball
  have hKB : K ∩ Φ.symm '' closedBall 0 1 ⊆ interior (Φ.symm '' closedBall 0 1) := by
    rintro _ ⟨hw, w, hwB, rfl⟩
    refine hi ⟨w, mem_ball.2 ((mem_closedBall.1 hwB).lt_of_ne fun h => ?_), rfl⟩
    exact disjoint_left.1 hKO hw (hZO (h4.superset ⟨w, mem_sphere.2 h, rfl⟩))
  have hKi := hK.subset_left_of_subset_union isOpen_interior hB.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
    (fun w hw => or_iff_not_imp_right.2 fun h => hKB ⟨hw, not_not.1 h⟩) ⟨y, hyK, hKB ⟨hyK, hy⟩⟩
  refine hKΦ Φ h3 ((hKi.trans interior_subset).trans ?_)
  rintro _ ⟨w, -, rfl⟩
  exact Φ.map_target (h3 ▸ mem_univ w)

/-- A part where a function is less than a limit of its values is not compact. -/
theorem noncompactSpace_setOf_lt {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {u v : ℝ} (huv : u < v) (h : Ico u v ⊆ range f) : NoncompactSpace {x | f x < v} := by
  refine not_compactSpace_iff.1 fun hc => ?_
  obtain ⟨x₀, hx₀⟩ := h (left_mem_Ico.2 huv)
  obtain ⟨x, hx, hmax⟩ := (isCompact_iff_compactSpace.2 hc).exists_isMaxOn
    ⟨x₀, (hx₀.trans_lt huv : f x₀ < v)⟩ hf.continuousOn
  obtain ⟨w, h1, h2⟩ := exists_between (max_lt (show f x < v from hx) huv)
  obtain ⟨y, rfl⟩ := h ⟨((le_max_right _ _).trans_lt h1).le, h2⟩
  exact (hmax (show f y < v from h2)).not_gt ((le_max_left _ _).trans_lt h1)

namespace Hole

variable {g : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]

/-- The part of the flip manifold where the function is small. -/
def lowHomeomorph (h : Hole g A) {v : ℝ} (hv : v ≤ 3) :
    {x | h.depth x < v} × Circle ≃ₜ {p : h.flip | bowl p.1.2 < v} :=
  have hb (q : {x | h.depth x < v} × Circle) : bowl (oval (h.depth q.1, q.2)) = h.depth q.1 :=
    bowl_oval ⟨by linarith [h.depth_nonneg q.1], (show h.depth q.1 < v from q.1.2).le.trans hv⟩ _
  { toFun := fun q => ⟨⟨(q.1, oval (h.depth q.1, q.2)), mem_flip_iff.2 (hb q).symm⟩,
      (hb q).trans_lt q.1.2⟩
    invFun := fun p => (⟨p.1.1.1, (mem_flip_iff.1 p.1.2).trans_lt p.2⟩, ovalAngle p.1.1.2)
    left_inv := fun q => Prod.ext rfl (ovalAngle_oval ⟨by linarith [h.depth_nonneg q.1],
      (show h.depth q.1 < v from q.1.2).trans_le hv⟩ _)
    right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (by
      change oval (h.depth p.1.1.1, _) = _
      rw [mem_flip_iff.1 p.1.2, oval_ovalAngle])))
    continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_oval.comp
        ((h.contMDiff_depth.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd))) _) _
    continuous_invFun := Continuous.prodMk (Continuous.subtype_mk (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val)) _)
        (continuousOn_ovalAngle.comp_continuous (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val)) fun p =>
            ⟨by linarith [h.depth_nonneg p.1.1.1, mem_flip_iff.1 p.1.2],
              (show bowl p.1.1.2 < v from p.2).trans_le hv⟩) }

/-- The part of the flip manifold where the function is large. -/
def highHomeomorph (h : Hole g A) {v : ℝ} (hv : 0 ≤ v) :
    {y | v < bowl y} × Circle ≃ₜ {p : h.flip | v < bowl p.1.2} :=
  { toFun := fun q => ⟨h.spot (q.2, q.1) (hv.trans_lt q.1.2), q.1.2⟩
    invFun := fun p => (⟨p.1.1.2, p.2⟩, h.angle p.1.1.1)
    left_inv := fun q => Prod.ext rfl (h.angle_point _ _
      ⟨hv.trans_lt q.1.2, by linarith [bowl_le q.1]⟩)
    right_inv := fun p => by
      have h1 := hv.trans_lt p.2
      refine Subtype.ext ((Subtype.ext (coe_spotAt h1).symm).trans (spotAt_angle h1))
    continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
      ((h.contMDiffOn_point.continuousOn.comp_continuous (continuous_snd.prodMk
        (contMDiff_bowl.continuous.comp (continuous_subtype_val.comp continuous_fst)))
          fun q => ⟨hv.trans_lt q.1.2, (bowl_le q.1).trans_lt (by norm_num)⟩).prodMk
            (continuous_subtype_val.comp continuous_fst)) _) _
    continuous_invFun := Continuous.prodMk (Continuous.subtype_mk (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)) _)
        (h.contMDiffOn_angle.continuousOn.comp_continuous (continuous_fst.comp
          (continuous_subtype_val.comp continuous_subtype_val)) fun p => by
            change h.depth p.1.1.1 ∈ Ioo 0 8
            rw [mem_flip_iff.1 p.1.2]
            exact ⟨hv.trans_lt p.2, by linarith [bowl_le p.1.1.2]⟩) }

/-- Spheres bound balls where the function is small. -/
theorem ballsIn_low [IsManifold (𝓡 2) ∞ A] [T2Space A] [CompactSpace A] (h : Hole g A)
    (o : Manifold.Orientation (𝓡 3) h.flip) {v : ℝ} (hv : v ∈ Ioc 0 3) :
    CassonGordon.BallsIn {p : h.flip | bowl p.1.2 < v} := by
  have ho : IsOpen {x | h.depth x < v} := isOpen_lt h.contMDiff_depth.continuous continuous_const
  have : ConnectedSpace {x | h.depth x < v} := by
    have h1 : h.depth (h.point (1, v / 2)) = v / 2 :=
      h.depth_point _ _ ⟨half_pos hv.1, by linarith [hv.1, hv.2]⟩
    refine isConnected_iff_connectedSpace.1 ⟨⟨_, h1.trans_lt (half_lt_self hv.1)⟩,
      isPreconnected_of_forall (h.point (1, v / 2)) fun x (hx : h.depth x < v) => ?_⟩
    have h2 := (h.isOfType (max (h.depth x) (v / 2)) ⟨lt_max_of_lt_right (half_pos hv.1),
      max_lt (by linarith [hv.2]) (by linarith [hv.1, hv.2])⟩).connectedSpace
    exact ⟨_, fun y hy => (show h.depth y ≤ _ from hy).trans_lt (max_lt hx (half_lt_self hv.1)),
      h1.trans_le (le_max_right _ _), le_max_left (h.depth x) _,
      (isConnected_iff_connectedSpace.2 h2).isPreconnected⟩
  have := noncompactSpace_setOf_lt h.contMDiff_depth.continuous (half_lt_self hv.1) fun u hu =>
    ⟨h.point (1, u), h.depth_point _ _ ⟨(half_pos hv.1).trans_le hu.1, by linarith [hu.2, hv.2]⟩⟩
  have : SecondCountableTopology A :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) A
  exact ballsIn_of_homeomorph o (isOpen_lt
    (contMDiff_bowl.continuous.comp (continuous_snd.comp continuous_subtype_val)) continuous_const)
      (fun x => (Surface.isPlanarAt_subtype_iff ho).1
        ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x.1, mem_chart_source _ x.1⟩) (h.lowHomeomorph hv.2)

/-- Spheres bound balls where the function is large. -/
theorem ballsIn_high [IsManifold (𝓡 2) ∞ A] [T2Space A] [CompactSpace A] (h : Hole g A)
    (o : Manifold.Orientation (𝓡 3) h.flip) {v : ℝ} (hv : v ∈ Ico 0 3) :
    CassonGordon.BallsIn {p : h.flip | v < bowl p.1.2} := by
  have ho : IsOpen {y | v < bowl y} := isOpen_lt continuous_const contMDiff_bowl.continuous
  have : ConnectedSpace {y | v < bowl y} := by
    have h1 (w : Circle) : v < bowl (w, Circle.exp Real.pi) := by
      have := (Complex.re_le_norm w).trans_eq (Circle.norm_coe w)
      simp only [bowl, re_circleExp, Real.cos_pi]
      linarith [hv.2]
    refine isConnected_iff_connectedSpace.1 ⟨⟨(1, Circle.exp Real.pi), h1 1⟩,
      isPreconnected_of_forall (1, Circle.exp Real.pi) fun y (hy : v < bowl y) => ?_⟩
    let s : Set (Circle × Circle) := univ ×ˢ {Circle.exp Real.pi}
    let t : Set (Circle × Circle) := {y.1} ×ˢ {w : Circle | (w : ℂ).re ≤ (y.2 : ℂ).re}
    refine ⟨s ∪ t, union_subset ?_ ?_, .inl ⟨trivial, rfl⟩, .inr ⟨rfl, le_refl (y.2 : ℂ).re⟩,
      (isPreconnected_univ.prod isPreconnected_singleton).union (y.1, Circle.exp Real.pi)
        ⟨trivial, rfl⟩ ⟨rfl, ?_⟩ (isPreconnected_singleton.prod (isPreconnected_re_le _))⟩
    · rintro ⟨w, w'⟩ ⟨-, rfl⟩
      exact h1 w
    · rintro ⟨w, w'⟩ ⟨rfl, h2⟩
      refine hy.trans_le ?_
      have h2 : (w' : ℂ).re ≤ (y.2 : ℂ).re := h2
      simp only [bowl]
      linarith
    · change (Circle.exp Real.pi : ℂ).re ≤ _
      rw [re_circleExp, Real.cos_pi]
      exact (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe y.2))).1
  have : NoncompactSpace {y | v < bowl y} := by
    have h1 := noncompactSpace_setOf_lt contMDiff_bowl.continuous.neg (u := -3) (v := -v)
      (neg_lt_neg hv.2) fun u hu => ⟨oval (-u, 1), by
        rw [Pi.neg_apply, bowl_oval, neg_neg]
        exact ⟨by linarith [hu.2, hv.1], by linarith [hu.1]⟩⟩
    rwa [show {x | (-bowl) x < -v} = {y | v < bowl y} from
      ext fun y => neg_lt_neg_iff (a := bowl y)] at h1
  exact ballsIn_of_homeomorph o (isOpen_lt continuous_const
    (contMDiff_bowl.continuous.comp (continuous_snd.comp continuous_subtype_val)))
      (fun x => (Surface.isPlanarAt_subtype_iff ho).1 (Surface.isPlanarAt_circle_prod_circle _))
        (h.highHomeomorph hv.1)

/-- A disc in the surface with a hole whose boundary lies in the boundary can be replaced by one
that lies in the boundary. -/
theorem exists_extension_rim (h : Hole g A) (hg : 1 ≤ g) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 8)
    {d : closedBall (0 : ℂ) 1 → A} (hd : Continuous d) (h1 : ∀ z, h.depth (d z) ≤ v)
    (h2 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → h.depth (d z) = v) :
    ∃ k : closedBall (0 : ℂ) 1 → A, Continuous k ∧ (∀ z, h.depth (k z) = v) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = d z := by
  let γ : C(Circle, {x | h.depth x ≤ v}) := ⟨fun z => ⟨h.point (z, v), (h.depth_point z v hv).le⟩,
    (h.contMDiffOn_point.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => hv).subtype_mk _⟩
  obtain ⟨_, -, hγ⟩ := Manifold3.CleanLevels.injective_map_cylinder (h.isOfType v hv) (by omega)
    (γ := γ) (LeftInverse.injective (g := fun x : {x | h.depth x ≤ v} => h.angle x)
      fun z => h.angle_point z v hv)
    fun z => not_isPlanarAt hv (h.depth_point z v hv)
  have hP : Manifold3.IsPi1Injective {a : ℝ × {x | h.depth x ≤ v} | a.2 ∈ range γ} :=
    fun a => (hγ a).2
  obtain ⟨k, hk, hkr, hkd⟩ := hP.exists_extension (fun z => (0, ⟨d z, h1 z⟩))
    (continuous_const.prodMk (hd.subtype_mk _)) fun z hz => ⟨h.angle (d z), Subtype.ext (by
      have h3 := h.point_angle (d z) (h2 z hz ▸ hv)
      rwa [h2 z hz] at h3)⟩
  refine ⟨fun z => (k z).2, continuous_subtype_val.comp (continuous_snd.comp hk), fun z => ?_,
    fun z hz => congrArg (fun a => (a.2 : A)) (hkd z hz)⟩
  obtain ⟨w, hw⟩ := hkr (mem_range_self z)
  change h.depth (k z).2 = v
  rw [← hw]
  exact h.depth_point w v hv

/-- The projection to the torus is continuous. -/
theorem continuous_torus (h : Hole g A) : Continuous fun p : h.flip => p.1.2 :=
  continuous_snd.comp continuous_subtype_val

/-- Loops of the wall that are null-homotopic below it are null-homotopic in it. -/
theorem fillable_low [IsManifold (𝓡 2) ∞ A] (h : Hole g A) (hg : 1 ≤ g) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    WaldhausenSphere.Fillable {p : h.flip | 0 < h.height p ∧ bowl p.1.2 ≤ v}
      {p | 0 < h.height p ∧ bowl p.1.2 = v} {p | 0 < h.height p ∧ bowl p.1.2 = v} := by
  classical
  intro F hF hFA hFW
  obtain ⟨k, hk, hkF⟩ := exists_extension_arc ⟨hv.1.le, hv.2⟩ (f := fun z => (F z).1.2)
    (h.continuous_torus.comp_continuousOn (hF.mono sphere_subset_closedBall))
    fun z hz => ⟨(hFW hz).2, (hFW hz).1⟩
  obtain ⟨x, hx, hxv, hxF⟩ := h.exists_extension_rim hg ⟨hv.1, by linarith [hv.2]⟩
    (d := fun z => (F z).1.1)
    ((continuous_fst.comp continuous_subtype_val).comp
      (continuousOn_iff_continuous_domRestrict.1 hF))
    (fun z => (mem_flip_iff.1 (F z).2).trans_le (hFA z.2).2)
    fun z hz => (mem_flip_iff.1 (F z).2).trans (hFW (mem_sphere_zero_iff_norm.2 hz)).2
  let f (z : closedBall (0 : ℂ) 1) : h.flip :=
    ⟨(x z, k z), mem_flip_iff.2 ((hxv z).trans (hk z).1.symm)⟩
  have hf (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      (if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else F z) = f ⟨z, hz⟩ := dif_pos hz
  refine ⟨fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else F z,
    continuousOn_iff_continuous_domRestrict.2 ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact (Continuous.subtype_mk (hx.prodMk (k.continuous.comp continuous_subtype_val)) _).congr
      fun z => (hf z z.2).symm
  · simp only [hf z hz]
    exact ⟨(hk z).2, (hk z).1⟩
  · simp only [hf z (sphere_subset_closedBall hz)]
    exact Subtype.ext (Prod.ext (hxF _ (mem_sphere_zero_iff_norm.1 hz)) (hkF hz))

/-- Loops of the wall that are null-homotopic above it are null-homotopic in it. -/
theorem fillable_high [IsManifold (𝓡 2) ∞ A] (h : Hole g A) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    WaldhausenSphere.Fillable {p : h.flip | 0 < h.height p ∧ v ≤ bowl p.1.2}
      {p | 0 < h.height p ∧ bowl p.1.2 = v} {p | 0 < h.height p ∧ bowl p.1.2 = v} := by
  intro F hF hFA hFW
  obtain ⟨k, hk, hkF⟩ := exists_extension_arc ⟨hv.1.le, hv.2⟩ (f := fun z => (F z).1.2)
    (h.continuous_torus.comp_continuousOn (hF.mono sphere_subset_closedBall))
    fun z hz => ⟨(hFW hz).2, (hFW hz).1⟩
  have h0 (z) : 0 < bowl (k z) := (hk z).1.ge.trans_lt' hv.1
  refine ⟨fun z => h.spotAt (h.angle (F z).1.1, k z), h.contMDiffOn_spotAt.continuousOn.comp
    ((h.contMDiffOn_angle.continuousOn.comp
      ((continuous_fst.comp continuous_subtype_val).comp_continuousOn hF)
        fun z hz => ?_).prodMk k.continuous.continuousOn)
    fun z _ => h0 z, fun z _ => ?_, fun z hz => ?_⟩
  · change h.depth (F z).1.1 ∈ Ioo 0 8
    rw [mem_flip_iff.1 (F z).2]
    exact ⟨hv.1.trans_le (hFA hz).2, (bowl_le _).trans_lt (by norm_num)⟩
  · have h1 := coe_spotAt (h := h) (q := (h.angle (F z).1.1, k z)) (h0 z)
    simp only [mem_ofPred_eq, height, h1]
    exact ⟨(hk z).2, (hk z).1⟩
  · have h1 : k z = (F z).1.2 := hkF hz
    have h2 := h0 z
    rw [h1] at h2
    simp only [h1]
    exact spotAt_angle h2

/-- Spheres in the piece bound balls in the flip manifold. -/
theorem ballsIn_piece [IsManifold (𝓡 2) ∞ A] [T2Space A] [CompactSpace A] (h : Hole g A)
    (hg : 1 ≤ g) (o : Manifold.Orientation (𝓡 3) h.flip) :
    CassonGordon.BallsIn {p : h.flip | 0 < h.height p} := fun Z hZ hZU => by
  have hv : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hb : Continuous fun p : h.flip => bowl p.1.2 :=
    contMDiff_bowl.continuous.comp h.continuous_torus
  have hU : IsOpen {p | 0 < h.height p} := isOpen_lt continuous_const contMDiff_height.continuous
  have hS : {p | p ∈ {p | 0 < h.height p} ∧ bowl p.1.2 - 2⁻¹ = 0} =
      {p | 0 < h.height p ∧ bowl p.1.2 = 2⁻¹} := ext fun p => and_congr_right' sub_eq_zero
  refine CassonGordon.boundsSmoothBallIn_of_cut (φ := fun p => bowl p.1.2 - 2⁻¹)
    (A := {p | 0 < h.height p ∧ 2⁻¹ < bowl p.1.2}) (B := {p | 0 < h.height p ∧ bowl p.1.2 < 2⁻¹})
    (V := {p | 0 < h.height p}) (W := univ) hU (hU.inter (isOpen_lt continuous_const hb))
    (hU.inter (isOpen_lt hb continuous_const)) hU
    (disjoint_left.2 fun p h1 h2 => lt_asymm h1.2 h2.2) ?_ ?_ ?_ (fun p hp => ?_) (fun p hp => ?_)
    isOpen_univ ?_ ?_ ((h.ballsIn_high o ⟨by norm_num, by norm_num⟩).mono fun p hp => hp.2)
    ((h.ballsIn_low o ⟨by norm_num, by norm_num⟩).mono fun p hp => hp.2) hZ hZU (subset_univ _)
  · exact (((contMDiff_bowl.sub contMDiff_const).comp contMDiff_snd).comp
      contMDiff_val).contMDiffOn
  · intro p _ h0
    have h1 : bowl p.1.2 = 2⁻¹ := sub_eq_zero.1 h0
    refine mfderiv_ne_zero_of_pos (k := fun y => bowl y - 2⁻¹) (contMDiff_bowl.sub contMDiff_const)
      (h1.ge.trans_lt' hv.1) fun q hq h2 => ?_
    rw [((hasFDerivAt_bowl q).sub_const _).fderiv] at h2
    have h3 : Real.sin q.1 = 0 := by simpa using DFunLike.congr_fun h2 (1, 0)
    have h4 : Real.sin q.2 = 0 := by simpa using DFunLike.congr_fun h2 (0, 1)
    rw [← hq, bowl_torusPoint] at h1
    rcases Real.sin_eq_zero_iff_cos_eq.1 h3 with h3 | h3 <;>
      rcases Real.sin_eq_zero_iff_cos_eq.1 h4 with h4 | h4 <;> rw [h3, h4] at h1 <;> norm_num at h1
  · rw [hS]
    ext p
    constructor
    · intro hp
      rcases lt_trichotomy (bowl p.1.2) 2⁻¹ with h1 | h1 | h1
      exacts [.inl (.inr ⟨hp, h1⟩), .inr ⟨hp, h1⟩, .inl (.inl ⟨hp, h1⟩)]
    · rintro ((hp | hp) | hp) <;> exact hp.1
  · exact (and_iff_right hp).trans sub_pos.symm
  · exact (and_iff_right hp).trans sub_neg.symm
  · rw [hS, inter_univ]
    convert h.fillable_high hv using 1
    ext p
    rw [mem_union, mem_ofPred, mem_ofPred, mem_ofPred, ← and_or_left, le_iff_lt_or_eq, eq_comm]
  · rw [hS, inter_univ]
    convert h.fillable_low hg hv using 1
    ext p
    rw [mem_union, mem_ofPred, mem_ofPred, mem_ofPred, ← and_or_left, le_iff_lt_or_eq]

/-- The surface with a hole does not fit in a ball of the flip manifold. -/
theorem not_subset_ball [T2Space A] [PathConnectedSpace A] (h : Hole g A) {c : C(Circle, A)}
    (hc : ¬ c.Nullhomotopic) {d : {x | h.depth x ≤ 1} → h.flip} (hd : Continuous d)
    (hd1 : ∀ x, (d x).1.1 = x) {Φ : OpenPartialHomeomorph h.flip (EuclideanSpace ℝ (Fin 3))}
    (hΦ : Φ.target = univ) : ¬ range d ⊆ Φ.source := by
  intro hs
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 8 := by norm_num
  have := (h.isOfType 1 h1).pathConnectedSpace
  obtain ⟨D, hD, hDe⟩ := h.exists_disc 1 h1
  let x₀ : {x | h.depth x ≤ 1} := ⟨h.point (1, 1), (h.depth_point _ _ h1).le⟩
  let r : C({x | h.depth x ≤ 1}, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x => Φ (d x), Φ.continuousOn.comp_continuous hd fun x => hs (mem_range_self x)⟩
  let q : C(EuclideanSpace ℝ (Fin 3), A) := ⟨fun v => (Φ.symm v).1.1,
    (continuous_fst.comp continuous_subtype_val).comp
      (continuousOn_univ.1 (hΦ ▸ Φ.continuousOn_symm))⟩
  have h2 (x) : q (r x) = x := by
    change (Φ.symm (Φ (d x))).1.1 = _
    rw [Φ.left_inv (hs (mem_range_self x)), hd1]
  have h3 := Surface.map_surjective_of_compl_disc D hD (q.comp r) (by
    rw [show ⇑(q.comp r) = Subtype.val from funext h2]
    exact IsEmbedding.subtypeVal) (by
    rw [show ⇑(q.comp r) = Subtype.val from funext h2, Subtype.range_val, hDe]) x₀
  have h4 := (FundamentalGroup.representsLoop_mulEquivOfPath_iff
    (PathConnectedSpace.somePath (c 1) ((q.comp r) x₀))).2
      (FundamentalGroup.representsLoop_circleClass c)
  refine hc (h4.eq_one_iff_nullhomotopic.1 ?_)
  obtain ⟨γ, hγ⟩ := h3 (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (c 1) ((q.comp r) x₀)) (FundamentalGroup.circleClass c))
  rw [← hγ]
  exact FundamentalGroup.map_eq_one_of_nullhomotopic _
    (((id_nullhomotopic _).comp_left r).comp_right q) _ _

/-- **Spheres in the piece of the flip manifold bound balls there.** -/
theorem spheresBoundBalls_piece [IsManifold (𝓡 2) ∞ A] [T2Space A] [CompactSpace A]
    [PathConnectedSpace A] (h : Hole g A) (hg : 1 ≤ g) {c : C(Circle, A)} (hc : ¬ c.Nullhomotopic)
    (o : Manifold.Orientation (𝓡 3) h.flip) :
    Canon.Chartwise.SpheresBoundBalls {p : h.flip | 0 < h.height p} := by
  refine spheresBoundBalls_of_ballsIn (h.ballsIn_piece hg o) fun y hy => ?_
  have h1 : cut y.1.2 ≤ 0 := not_lt.1 hy
  have hy0 := mem_flip_iff.1 y.2
  have hu : bowl y.1.2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨hy0 ▸ h.depth_nonneg _, (sub_nonpos.1 h1).trans ?_⟩
    exact (abs_le.1 ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _))).2
  have hu3 : bowl y.1.2 ∈ Icc (-1 : ℝ) 3 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let T : Set Circle := {w | (ovalAngle y.1.2 : ℂ).re ≤ (w : ℂ).re}
  let e (w : Circle) : h.flip := ⟨(y.1.1, oval (bowl y.1.2, w)), mem_flip_iff.2 (by
    rw [bowl_oval hu3, hy0])⟩
  have hx3 (x : {x | h.depth x ≤ 1}) : h.depth x ∈ Icc (-1 : ℝ) 3 :=
    ⟨by linarith [h.depth_nonneg x], x.2.trans (by norm_num)⟩
  let d (x : {x | h.depth x ≤ 1}) : h.flip := ⟨(x, oval (h.depth x, 1)), mem_flip_iff.2
    (bowl_oval (hx3 x) _).symm⟩
  have hd : Continuous d := Continuous.subtype_mk (continuous_subtype_val.prodMk
    (continuous_oval.comp ((h.contMDiff_depth.continuous.comp continuous_subtype_val).prodMk
      continuous_const))) _
  have he : Continuous e := Continuous.subtype_mk (continuous_const.prodMk
    (continuous_oval.comp (continuous_const.prodMk continuous_id))) _
  have := (h.isOfType 1 (by norm_num)).connectedSpace
  have hey : e (ovalAngle y.1.2) = y := Subtype.ext (Prod.ext rfl (oval_ovalAngle _))
  refine ⟨e '' T ∪ range d, ((isPreconnected_le_re _).image _ he.continuousOn).union (e 1)
    ⟨1, (Complex.re_le_norm _).trans_eq (Circle.norm_coe _), rfl⟩ ⟨⟨y.1.1, hy0.trans_le hu.2⟩, ?_⟩
      (isPreconnected_range hd), .inl ⟨_, le_refl (ovalAngle y.1.2 : ℂ).re, hey⟩,
        disjoint_left.2 ?_, fun Φ hΦ hs => h.not_subset_ball hc hd (fun _ => rfl) hΦ
          (subset_union_right.trans hs)⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    change oval (h.depth y.1.1, 1) = _
    rw [hy0]
  · rintro _ (⟨w, hw, rfl⟩ | ⟨x, rfl⟩) (h2 : 0 < cut (oval _))
    · refine h2.not_ge (le_trans ?_ h1)
      rw [← oval_ovalAngle y.1.2, bowl_oval hu3, cut_oval hu3, cut_oval hu3]
      exact sub_le_sub_left (im_oval_le ⟨hu3.1, hu.2⟩ hw) _
    · exact h2.not_ge (cut_oval_one ⟨h.depth_nonneg _, x.2⟩)

end Hole

end FurtherProofs.DiscClosure

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

/-
The closed manifold of a knot and the fibre over one of its angle are connected.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Inclusions
import Canon.Lemmas.GaugeAnalysis.KnotClosure.TorusSlice
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.ClosureField

/-!
# Connectedness of the closed manifold and of the fibre

Both are the union of a part of the exterior and of a part of the torus outside the open square that
meet on the boundary of the tube.

## Main results

* `FurtherProofs.PropertyP.isConnected_fibre`
* `FurtherProofs.PropertyP.connectedSpace_closed`
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Sutured GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

/-- The part of the piece outside the open square over a connected set of first coordinates is
connected. -/
theorem isConnected_notMem_openSquare {S : Set Circle} (hS : IsConnected S) :
    IsConnected {y : piece | torusCoord 0 y.1 ∈ S ∧ y.1 ∉ openSquare} := by
  have h1 : IsConnected ((fun q : Circle × ℝ × Circle => torusPoint q.1 (Circle.exp q.2.1) q.2.2) ''
      (S ×ˢ (Icc (Real.pi / 2) (3 * Real.pi / 2) ×ˢ univ))) :=
    (hS.prod ((isConnected_Icc (by linarith [Real.pi_pos])).prod isConnected_univ)).image _
      (continuous_torusPoint.comp (f := fun q : Circle × ℝ × Circle =>
        (q.1, Circle.exp q.2.1, q.2.2)) (by fun_prop)).continuousOn
  have h2 : IsConnected ((fun q : Circle × Circle => torusPoint q.1 q.2 (Circle.exp Real.pi)) ''
      (S ×ˢ univ)) :=
    (hS.prod isConnected_univ).image _ (continuous_torusPoint.comp
      (f := fun q : Circle × Circle => (q.1, q.2, Circle.exp Real.pi)) (by fun_prop)).continuousOn
  have h : Subtype.val '' {y : piece | torusCoord 0 y.1 ∈ S ∧ y.1 ∉ openSquare} =
      (fun q : Circle × ℝ × Circle => torusPoint q.1 (Circle.exp q.2.1) q.2.2) ''
        (S ×ˢ (Icc (Real.pi / 2) (3 * Real.pi / 2) ×ˢ univ)) ∪
      (fun q : Circle × Circle => torusPoint q.1 q.2 (Circle.exp Real.pi)) '' (S ×ˢ univ) := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨y, ⟨hy, hn⟩, rfl⟩
      by_cases ha : 0 < (torusCoord 1 y.1 : ℂ).re
      · refine Or.inr ⟨(torusCoord 0 y.1, torusCoord 1 y.1), ⟨hy, mem_univ _⟩, ?_⟩
        have hb : Complex.arg (torusCoord 2 y.1 : ℂ) = Real.pi := by_contra fun h =>
          hn ⟨ha, Complex.mem_slitPlane_iff_arg.2 ⟨h, Circle.coe_ne_zero _⟩⟩
        conv_rhs => rw [← torusPoint_torusCoord y.1, ← Circle.exp_arg (torusCoord 2 y.1), hb]
      · set a : ℂ := (torusCoord 1 y.1 : ℂ)
        obtain ⟨h0, h3⟩ := abs_le.1 ((Complex.abs_arg_le_pi_div_two_iff (z := -a)).2 (by
          rw [Complex.neg_re]; linarith))
        have he : Circle.exp (Complex.arg (-a) + Real.pi) = torusCoord 1 y.1 := Circle.ext (by
          have h4 := Complex.norm_mul_exp_arg_mul_I (-a)
          rw [norm_neg, show ‖a‖ = 1 from Circle.norm_coe _, Complex.ofReal_one, one_mul] at h4
          rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp, h4,
            Complex.exp_pi_mul_I, mul_neg_one, neg_neg])
        refine Or.inl ⟨(torusCoord 0 y.1, Complex.arg (-a) + Real.pi, torusCoord 2 y.1),
          ⟨hy, ⟨by linarith, by linarith⟩, mem_univ _⟩, ?_⟩
        show torusPoint _ (Circle.exp (Complex.arg (-a) + Real.pi)) _ = _
        rw [he, torusPoint_torusCoord]
    · rintro _ ⟨⟨p, t, b⟩, ⟨hp, ⟨ht0, ht1⟩, -⟩, rfl⟩
      have hre : (torusCoord 1 (torusPoint p (Circle.exp t) b) : ℂ).re ≤ 0 := by
        rw [torusCoord_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht0 (by simp at ht1 ⊢; linarith)
      exact ⟨⟨_, mem_piece_of_re_nonpos hre⟩,
        ⟨by rwa [torusCoord_zero], fun h => h.1.not_ge hre⟩, rfl⟩
    · rintro _ ⟨⟨p, a⟩, ⟨hp, -⟩, rfl⟩
      refine ⟨⟨_, slice_subset_piece (torusCoord_two _ _ _)⟩,
        ⟨by rwa [torusCoord_zero], fun h => ?_⟩, rfl⟩
      have := h.2
      rw [torusCoord_two, Complex.mem_slitPlane_iff_arg, Circle.arg_exp (by linarith [Real.pi_pos])
        le_rfl] at this
      exact this.1 rfl
  obtain ⟨p, hp⟩ := hS.nonempty
  refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
  · exact ⟨⟨torusPoint p (Circle.exp Real.pi) (Circle.exp Real.pi),
      slice_subset_piece (torusCoord_two _ _ _)⟩, by rwa [torusCoord_zero], fun h => by
        have := h.1
        rw [torusCoord_one, Circle.coe_exp, Complex.exp_pi_mul_I] at this
        norm_num at this⟩
  · refine (congrArg IsPreconnected h).mpr (h1.union ?_ h2).isPreconnected
    exact ⟨torusPoint p (Circle.exp Real.pi) (Circle.exp Real.pi),
      ⟨(p, Real.pi, Circle.exp Real.pi),
        ⟨hp, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, mem_univ _⟩, rfl⟩,
      ⟨(p, Circle.exp Real.pi), ⟨hp, mem_univ _⟩, rfl⟩⟩

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

/-- The exterior of the open tube is the side. -/
theorem mem_exterior_iff_height (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (x : SphereThree) : x ∈ T.exterior ↔ 0 ≤ E.height x := by
  rw [show (0 ≤ E.height x) = (x ∈ E.side) from rfl, hX.side_eq]
  refine not_congr ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨(Circle.exp t, w), ⟨mem_univ _, hw⟩, (hT t w).symm.trans e⟩
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact mem_iUnion.2 ⟨0, (Complex.arg z, w), ⟨mem_univ _, hw⟩,
      (hT _ _).trans (by rw [Circle.exp_arg]; rfl)⟩

/-- The torus part outside the open square is the complement of the open exterior. -/
theorem inr_notMem_range_inl {y : piece} (hy : y.1 ∉ openSquare) :
    (gluing T).inr y ∉ range (gluing T).inl := by
  rintro ⟨x, e⟩
  obtain ⟨hU, rfl⟩ := (gluing T).inl_eq_inr_iff.1 e
  exact hy ((gluing T).σ_mem _ hU)

/-- The angle on the exterior. -/
theorem closedAngle_inclM (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (x : Shell T) : closedAngle T φ (inclM x) = φ x.val := by
  rcases mem_exteriorInterior_or x with h | ⟨t, w, hw, hx⟩
  · rw [inclM, dif_pos h]
    rfl
  · rw [inclM_of_norm_eq hw hx, closedAngle_inr T hX hT, hx, coe_toPiece_boundary hw,
      squareInTorus, torusCoord_zero, coe_phase (norm_pos_iff.1 (hw ▸ one_pos)),
      show T 0 (t, w) = _ from hT t w]
    exact (hX.angle_tube _ w (by linarith) (by linarith)).symm

/-- A connected part of the exterior is connected in it. -/
theorem isConnected_shell (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {A : Set SphereThree} (hA : IsConnected A) (h : ∀ x ∈ A, 0 ≤ E.height x) :
    IsConnected {x : Shell T | x.val ∈ A} := by
  have e : Shell.val '' {x : Shell T | x.val ∈ A} = A :=
    Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun x hx =>
      ⟨⟨x, (mem_exterior_iff_height T hX hT x).2 (h x hx)⟩, hx, rfl⟩
  refine ⟨image_nonempty.1 (e ▸ hA.nonempty),
    Shell.isEmbedding_val.isInducing.isPreconnected_image.1 ?_⟩
  exact (congrArg IsPreconnected e).mpr hA.isPreconnected

/-- A part of the closed manifold over a connected set of angles that contains the rest of the torus
part is connected when its part in the exterior is. -/
theorem isConnected_preimage_closedAngle (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {S : Set Circle} (hS : IsConnected S) {R : Set (Closed T)} (hR : (range (gluing T).inl)ᶜ ⊆ R)
    (hA : IsConnected {x : Shell T | inclM x ∈ R ∧ φ x.val ∈ (fun z : Circle => (z : ℂ)) '' S}) :
    IsConnected {p | p ∈ R ∧ closedAngle T φ p ∈ (fun z : Circle => (z : ℂ)) '' S} := by
  have h1 := hA.image _ (continuous_inclM (T := T)).continuousOn
  have h2 := (isConnected_notMem_openSquare hS).image _ (gluing T).continuous_inr.continuousOn
  have hout : ∀ y : piece, y.1 ∉ openSquare → (gluing T).inr y ∈ R := fun y hy =>
    hR (inr_notMem_range_inl T hy)
  have h : {p | p ∈ R ∧ closedAngle T φ p ∈ (fun z : Circle => (z : ℂ)) '' S} =
      inclM '' {x : Shell T | inclM x ∈ R ∧ φ x.val ∈ (fun z : Circle => (z : ℂ)) '' S} ∪
        (gluing T).inr '' {y : piece | torusCoord 0 y.1 ∈ S ∧ y.1 ∉ openSquare} := by
    have hl : ∀ x : exteriorInterior T, (gluing T).inl x ∈ R →
        φ x.1 ∈ (fun z : Circle => (z : ℂ)) '' S → (gluing T).inl x ∈
        inclM '' {x : Shell T | inclM x ∈ R ∧ φ x.val ∈ (fun z : Circle => (z : ℂ)) '' S} :=
      fun x hxR hx => by
        let x' : Shell T := (⟨x.1, (mem_exterior_iff T _).2 (le_of_lt x.2)⟩ : ↥T.exterior)
        have e : inclM x' = (gluing T).inl x := dif_pos x.2
        exact ⟨x', ⟨e ▸ hxR, hx⟩, e⟩
    refine Subset.antisymm (fun p ⟨hpR, hp⟩ => ?_) (union_subset ?_ ?_)
    · obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
      · exact Or.inl (hl x hpR hp)
      · by_cases hy : y.1 ∈ openSquare
        · have e : (gluing T).proj (Sum.inr y) = (gluing T).inl ((gluing T).τ y) :=
            (gluing T).inr_of_mem hy
          rw [e] at hpR hp ⊢
          exact Or.inl (hl _ hpR hp)
        · obtain ⟨s, hs, e⟩ := hp
          refine Or.inr ⟨y, ⟨?_, hy⟩, rfl⟩
          rwa [← Circle.ext (e.trans (closedAngle_inr T hX hT y))]
    · rintro _ ⟨x, ⟨hxR, hx⟩, rfl⟩
      exact ⟨hxR, by rwa [closedAngle_inclM T hX hT]⟩
    · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨hout y hy', _, hy, (closedAngle_inr T hX hT y).symm⟩
  rw [h]
  refine h1.union ?_ h2
  obtain ⟨s, hs⟩ := hS.nonempty
  have hn : ‖(s : ℂ)‖ = 1 := Circle.norm_coe s
  have hph : phase (s : ℂ) = s := Circle.exp_arg s
  set x₀ : Shell T := boundaryPoint T 0 (s : ℂ) hn
  have hx₀ : x₀.val = T 0 (0, (s : ℂ)) := rfl
  have hy₀ : toPiece T x₀.val ∉ (gluing T).V := hx₀ ▸ toPiece_boundary_notMem hn
  have e := inclM_of_norm_eq hn hx₀
  have hs₀ : torusCoord 0 (toPiece T x₀.val).1 = s := by
    rw [hx₀, coe_toPiece_boundary hn, squareInTorus, torusCoord_zero, hph]
  refine ⟨inclM x₀, ⟨x₀, ⟨e ▸ hout _ hy₀, s, hs, ?_⟩, rfl⟩,
    ⟨toPiece T x₀.val, ⟨hs₀.symm ▸ hs, hy₀⟩, e.symm⟩⟩
  rw [← closedAngle_inclM T hX hT, e, closedAngle_inr T hX hT, hs₀]

/-- The fibre over one is connected. -/
theorem isConnected_fibre (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w))) :
    IsConnected {p | closedAngle T φ p = 1} := by
  have h := isConnected_preimage_closedAngle T hX hT (S := {1}) (R := univ) isConnected_singleton
    (subset_univ _) (by
      have h1 := isConnected_shell T hX hT hX.isConnected_sheet fun x hx => hx.1
      refine (congrArg IsConnected (ext fun x => ?_)).mp h1
      simp only [image_singleton, mem_singleton_iff, Circle.coe_one, mem_univ, true_and]
      exact and_iff_right ((mem_exterior_iff_height T hX hT _).1 (x : ↥T.exterior).2))
  simpa only [image_singleton, mem_singleton_iff, Circle.coe_one, mem_univ, true_and] using h

/-- The closed manifold is connected. -/
theorem connectedSpace_closed (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w))) :
    ConnectedSpace (Closed T) := by
  have hc : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ (fun z : Circle => (z : ℂ)) '' univ := fun {z} hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, mem_univ _, rfl⟩
  have h := isConnected_preimage_closedAngle T hX hT (S := univ) (R := univ) isConnected_univ
    (subset_univ _) (by
      have h1 := isConnected_shell T hX hT E.isConnected fun x hx => hx
      refine (congrArg IsConnected (ext fun x => ?_)).mp h1
      have h2 := (mem_exterior_iff_height T hX hT _).1 (x : ↥T.exterior).2
      exact iff_of_true h2 ⟨mem_univ _, hc (hX.isSheet.norm_eq_one _ h2)⟩)
  have hu : {p | p ∈ univ ∧ closedAngle T φ p ∈ (fun z : Circle => (z : ℂ)) '' univ} = univ :=
    eq_univ_of_forall fun p => ⟨mem_univ _, hc (norm_closedAngle T hX hT p)⟩
  exact connectedSpace_iff_univ.2 (hu ▸ h)

end FurtherProofs.PropertyP

end

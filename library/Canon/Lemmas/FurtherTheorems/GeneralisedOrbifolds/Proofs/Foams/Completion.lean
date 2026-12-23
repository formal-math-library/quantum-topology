/-
A graph along some of the lines dual to a triangulation as a part of a graph along all of them.
-/
import Canon.Lemmas.DGGPR.Proofs.UprightCurve
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.CurvesGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.FilledGraph

/-!
# Graphs along some dual lines are parts of complete ones

A ribbon graph along some of the lines dual to a triangulated bordism becomes one along all of them
when ribbons of the unit colour are added along the other lines.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isFilledGraph_curvesGraph`: the complete graph.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold FieldTheoryResults.Orbifold.Dual RelationModel
open Supplements (surfaceWithPunctures)
open scoped Manifold ContDiff

attribute [local instance] RelationModel.braided RelationModel.rightRigid

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S S' : DecoratedSurface V} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {R : CobordismGraph (S := S) (S' := S') W}
  {line : Fin R.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k)}
  {A : (orbifoldSystem t).Arc → ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}
  {hA : ∀ a, IsDualRibbon Q a (A a)} {x : t.toTriangulation.Simplex 2 → Option V}
  {M₀ : τ.toTriangulation.Simplex 2 → V} {M₁ : τ'.toTriangulation.Simplex 2 → V}

/-- A point of a curve along a ribbon inside the bordism is no free end. -/
theorem ne_level_of_mem_interior {h : R.nhd.Nonempty} {ρ : Fin R.diagram.graph.ribbons} {θ : ℝ → ℝ}
    {B : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier} (hB : R.IsUprightCurve h ρ θ B) {u : ℝ}
    (hint : (B u).1 ∈ (𝓡∂ (2 + 1)).interior W.carrier) (e : Bool)
    (he : R.diagram.graph.IsFree (ρ, e)) : u ≠ level (e == R.diagram.graph.dir ρ) := by
  rintro rfl
  have hb : (B (level (e == R.diagram.graph.dir ρ))).1 ∈ range W.boundaryMap := by
    rcases hB.free e he with ⟨p, -, hp, -⟩ | ⟨p, -, hp, -⟩
    · exact ⟨Sum.inl p.pt, hp.symm⟩
    · exact ⟨Sum.inr p.pt, hp.symm⟩
  rw [W.range_boundaryMap] at hb
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hb

/-- The points of the figure of a ribbon, along a curve. -/
theorem exists_pushPoint_eq {h : R.nhd.Nonempty} {ρ : Fin R.diagram.graph.ribbons} {θ : ℝ → ℝ}
    {B : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier} (hB : R.IsUprightCurve h ρ θ B) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hfree : ∀ e, R.diagram.graph.IsFree (ρ, e) → u ≠ level (e == R.diagram.graph.dir ρ)) :
    ∃ k > (0 : ℝ), ∀ (a b e : ℝ) (X : V), pushPoint (R.chart h) (R.diagram.strand ρ (θ u),
        (k * a * outward (R.diagram.graph.dir ρ)) • deriv (R.diagram.strand ρ) (θ u),
        b • R.diagram.framing ρ (θ u) +
          (k * e * outward (R.diagram.graph.dir ρ)) • deriv (R.diagram.strand ρ) (θ u), X) =
      ⟨(B u).1, (a • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (B w).1) (Icc 0 1) u (1 : ℝ),
        b • (B u).2 + e • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (B w).1) (Icc 0 1) u (1 : ℝ),
          X)⟩ := by
  obtain ⟨-, hBu, k, hk, hvel⟩ := hB.inside u hu hfree
  refine ⟨k, hk, fun a b e X => ?_⟩
  set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (R.chart h) (R.diagram.strand ρ (θ u)) with hL
  have hs : ∀ a : ℝ, L ((k * a * outward (R.diagram.graph.dir ρ)) •
      deriv (R.diagram.strand ρ) (θ u)) =
        a • (k * outward (R.diagram.graph.dir ρ)) • L (deriv (R.diagram.strand ρ) (θ u)) :=
    fun a => by
      rw [map_smul, smul_smul]
      congr 1
      ring
  have key : ∀ (p : TangentBundle (𝓡∂ (2 + 1)) W.carrier) (v : TangentSpace (𝓡∂ (2 + 1)) p.1),
      p = R.framedRibbon h ρ (θ u) → @Eq (EuclideanSpace ℝ (Fin (2 + 1))) v
        ((k * outward (R.diagram.graph.dir ρ)) • L (deriv (R.diagram.strand ρ) (θ u))) →
      pushPoint (R.chart h) (R.diagram.strand ρ (θ u),
        (k * a * outward (R.diagram.graph.dir ρ)) • deriv (R.diagram.strand ρ) (θ u),
        b • R.diagram.framing ρ (θ u) +
          (k * e * outward (R.diagram.graph.dir ρ)) • deriv (R.diagram.strand ρ) (θ u), X) =
        (⟨p.1, (a • v, b • p.2 + e • v, X)⟩ :
          Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V) := by
    rintro _ _ rfl rfl
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (hs a) (Prod.ext ?_ rfl)))
    exact (L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul _ _) (hs e))
  exact key _ _ hBu hvel

open Classical in
/-- **A graph along some of the dual lines, completed by ribbons of the unit colour**, is a graph
along all of them. -/
theorem isFilledGraph_curvesGraph (h : R.nhd.Nonempty)
    (hlegs : ∀ c top, (R.diagram.graph.legs c top).map (fun b => line b.1) =
        ((legFaces (t.sign (point c)) top).map (point c).face).filter (· ∈ range line) ∧
      ∀ b ∈ R.diagram.graph.legs c top, R.diagram.graph.upward b (!top) = true)
    (hQ : ∀ c a, point c = orbifoldTet t a →
      EqOn (Q a).square (fun q => R.chart h (R.diagram.plaque c q)) unitSquare)
    (hd : ∀ a, IsDualCurve Q (arcFace t a.1) (A a))
    (hcurve : ∀ ρ a, arcFace t a.1 = line ρ → ∃ θ, R.IsUprightCurve h ρ θ (A a))
    (hx : ∀ ρ, x (line ρ) = some (R.diagram.colouring.ribbon ρ))
    (hx' : ∀ f ∉ range line, x f = none) (F : (dualRibbons pointDatum hA 0).Reading)
    (h₀ : ∀ f r, f.1 = r.1.image t.inVertex → (x f).getD (𝟙_ V) = M₀ r)
    (h₁ : ∀ f r, f.1 = r.1.image t.outVertex → (x f).getD (𝟙_ V) = M₁ r)
    (c : Coupons t fun f => (x f).getD (𝟙_ V))
    (hc : ∀ p a, point p = orbifoldTet t a → IsUnitFilling (t.sign (point p))
      (fun i => x ((point p).face i)) (Arrow.mk (R.diagram.colouring.coupon p)) (Arrow.mk (c a)))
    (hS : S.marks ⊆ (surfaceWithPunctures S.toExtendedSurface τ M₀).marks)
    (hS' : S'.marks ⊆ (surfaceWithPunctures S'.toExtendedSurface τ' M₁).marks) :
    IsFilledGraph (S := surfaceWithPunctures S.toExtendedSurface τ M₀)
      (S' := surfaceWithPunctures S'.toExtendedSurface τ' M₁) (hA := hS) (hA' := hS') R
      (curvesGraph F h₀ h₁ c) := by
  have hout : ∀ ρ, outward (R.diagram.graph.dir ρ) * outward (R.diagram.graph.dir ρ) = 1 :=
    fun ρ => by cases R.diagram.graph.dir ρ <;> norm_num [outward]
  refine ⟨fun z hz => ⟨fun hR => ?_, fun hG => ?_⟩, point.trans (orbifoldTet t).symm, fun p => ?_⟩
  · obtain ⟨-, _, ⟨ρ, v, hv, a, ha, b, hb, e, rfl⟩, hcube, rfl⟩ := (R.mem_figure_fst_iff z).1 hR
    obtain ⟨r, hr⟩ := (bijective_arcFace t).surjective (line ρ)
    obtain ⟨θ, hθ⟩ := hcurve ρ r hr
    obtain ⟨u, hu, hfree, rfl⟩ := hθ.surjective v ⟨hv, hcube⟩
    obtain ⟨k, hk, hz⟩ := exists_pushPoint_eq hθ hu hfree
    have hn := strand_mem_nhd R ρ hv hcube
    have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (R.chart h (R.diagram.strand ρ (θ u))) :=
      MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv (R.mdifferentiableAt_chart h hn)
        (R.bijective_mfderiv_chart h hn).surjective BoundarylessManifold.isInteriorPoint
    have hp : (A r u).1 = R.chart h (R.diagram.strand ρ (θ u)) :=
      congrArg Bundle.TotalSpace.proj (hθ.inside u hu hfree).2.1
    refine (mem_figure_curvesGraph_iff F h₀ h₁ c _).2 ⟨r, u, hu, hp ▸ hint, k⁻¹ * a,
      mul_pos (inv_pos.2 hk) ha, b, hb, k⁻¹ * (e * outward (R.diagram.graph.dir ρ)), ?_⟩
    have hcol : (x (arcFace t r.1)).getD (𝟙_ V) = R.diagram.colouring.ribbon ρ := by
      rw [show arcFace t r.1 = line ρ from hr, hx]
      rfl
    rw [hcol, ← hz, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul, one_mul,
      mul_assoc e, hout, mul_one]
  · obtain ⟨r, u, hu, hint, a, ha, b, hb, e, rfl⟩ := (mem_figure_curvesGraph_iff F h₀ h₁ c z).1 hG
    obtain ⟨ρ, hρ⟩ : arcFace t r.1 ∈ range line := by_contra fun hn => hz (by
      show (x (arcFace t r.1)).getD (𝟙_ V) = _
      rw [hx' _ hn]
      rfl)
    obtain ⟨θ, hθ⟩ := hcurve ρ r hρ.symm
    have hfree := ne_level_of_mem_interior hθ hint
    obtain ⟨k, hk, hz⟩ := exists_pushPoint_eq hθ hu hfree
    have hv := (hθ.inside u hu hfree).1
    refine (R.mem_figure_fst_iff _).2 ⟨h, _, ⟨ρ, θ u, hv.1, k * a, mul_pos hk ha, b, hb,
      k * e * outward (R.diagram.graph.dir ρ), rfl⟩, hv.2, (hz a b e _).trans ?_⟩
    rw [← hρ, hx]
    rfl
  · set a := (orbifoldTet t).symm (point p) with ha
    have hpa : point p = orbifoldTet t a := ((orbifoldTet t).apply_symm_apply _).symm
    have hG : (curvesGraph F h₀ h₁ c).nhd.Nonempty :=
      ⟨_, plaque_mem_nhd (curvesGraph F h₀ h₁ c) a (q := (0, 0)) ⟨by simp, by simp⟩⟩
    refine ⟨⟨h, hG, ?_⟩, fun top => (legFaces (t.sign (point p)) top).map fun i =>
      x ((point p).face i), (mk_coupon_curvesGraph F h₀ h₁ c a).symm ▸ (hc p a hpa).isFilled,
      fun top => ⟨(hlegs p top).2, ?_, ?_, ?_⟩⟩
    · have e : R.chart h ∘ unitSquare.domRestrict (R.diagram.plaque p) =
          (curvesGraph F h₀ h₁ c).chart hG ∘
            unitSquare.domRestrict ((curvesGraph F h₀ h₁ c).diagram.plaque a) := funext fun q =>
        (hQ p a hpa q.2).symm.trans (chart_plaque_curvesGraph F h₀ h₁ c hG a q.2).symm
      exact e ▸ IsSameCoupon.refl _
    · exact ((isDualShape_curvesGraph F h₀ h₁ c hd).legs a top).2
    · calc (R.diagram.graph.legs p top).map (R.diagram.colouring.ribbon ·.1)
        _ = (R.diagram.graph.legs p top).filterMap (x ∘ fun b => line b.1) := by
          rw [show (x ∘ fun b : Fin R.diagram.graph.ribbons × Bool => line b.1) =
            some ∘ fun b => R.diagram.colouring.ribbon b.1 from funext fun b => hx b.1,
            List.filterMap_eq_map]
        _ = ((legFaces (t.sign (point p)) top).map (point p).face).filterMap x := by
          rw [← List.filterMap_map, (hlegs p top).1, List.filterMap_filter]
          refine List.filterMap_congr fun f _ => ?_
          by_cases hf : f ∈ range line
          · simp [hf]
          · simp [hf, hx' f hf]
        _ = _ := by rw [List.reduceOption, List.filterMap_map, List.filterMap_map]; rfl
    · have h1 := congrArg (List.map fun f => (x f).getD (𝟙_ V)) (map_legs t a top)
      rw [← hpa, List.map_map, List.map_map] at h1
      refine h1.trans ?_
      rw [List.map_map]
      rfl

end FurtherTheorems.GeneralisedOrbifolds

end

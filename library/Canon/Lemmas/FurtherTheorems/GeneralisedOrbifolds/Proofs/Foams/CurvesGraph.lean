/-
The coloured graph of curves along the lines dual to a triangulation.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.ReadsGraphs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.LineEnd
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Exists

/-!
# The graph of curves along dual lines

Framed curves along the lines dual to the triangles of a triangulated bordism, attached to squares
across the tetrahedra, form a ribbon graph with any colours of the triangles and tetrahedra.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.curvesGraph`: the graph.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isDualShape_curvesGraph`: it has the shape of a dual graph.
* `FurtherTheorems.GeneralisedOrbifolds.mem_figure_curvesGraph_iff`: its points.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold FieldTheoryResults.Orbifold.Dual RelationModel
open Supplements (surfaceWithPunctures)
open scoped Manifold ContDiff

attribute [local instance] RelationModel.braided RelationModel.rightRigid

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k)}
  {A : (orbifoldSystem t).Arc → ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}
  {hA : ∀ a, IsDualRibbon Q a (A a)}

/-- The line dual to a triangle of the incoming end begins at its centre. -/
theorem isInPlace_inEnd {q : τ.toTriangulation.Simplex 2} {f : t.toTriangulation.Simplex 2}
    (hf : f.1 = q.1.image t.inVertex) :
    IsInPlace t f (W.inCollar (Manifold.halfLineMk 0, triangleLine q 0)) := by
  obtain ⟨a, -, ha⟩ := exists_free_face t (q := q.1.image t.inVertex) (Or.inl ⟨q.1, q.2.1, rfl⟩)
    ((Finset.card_image_of_injective _ t.strictMono_inVertex.injective).trans q.2.2)
  exact ⟨_, _, Subtype.ext (ha.trans hf.symm), Or.inl (collar_triangleLine_zero t
    t.strictMono_inVertex (fun y y' h => t.inVertex_apply y y' _
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h) ha)⟩

/-- The line dual to a triangle of the outgoing end ends at its centre. -/
theorem isInPlace_outEnd {q : τ'.toTriangulation.Simplex 2} {f : t.toTriangulation.Simplex 2}
    (hf : f.1 = q.1.image t.outVertex) :
    IsInPlace t f (W.outCollar (Manifold.halfLineMk 0, triangleLine q 0)) := by
  obtain ⟨a, -, ha⟩ := exists_free_face t (q := q.1.image t.outVertex) (Or.inr ⟨q.1, q.2.1, rfl⟩)
    ((Finset.card_image_of_injective _ t.strictMono_outVertex.injective).trans q.2.2)
  exact ⟨_, _, Subtype.ext (ha.trans hf.symm), Or.inl (collar_triangleLine_zero t
    t.strictMono_outVertex (fun y y' h => t.outVertex_apply y y' _
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h) ha)⟩

variable (F : (dualRibbons pointDatum hA 0).Reading)

/-- Only the curve along the line dual to a triangle ends at its centre. -/
theorem arcFace_eq_of_endsAt {ρ : Fin F.cobordismGraph.diagram.graph.ribbons}
    {X : BordismB.ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × X.carrier → W.carrier}
    (hc : Continuous c) (hinj : Function.Injective c) {top : Bool} {p : MarkedPoint _ X}
    (h : EndsAt F.cobordismGraph ρ c top p) {f : t.toTriangulation.Simplex 2}
    (hf : IsInPlace t f (c (Manifold.halfLineMk 0, p.pt))) :
    arcFace t ((orbifoldSystem t).arcEquiv.symm ρ).1 = f := by
  set r := (orbifoldSystem t).arcEquiv.symm ρ
  have hK : IsClosed ((fun u => (A r u).1) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (contMDiffOn_proj (hA r).smooth).continuousOn).isClosed
  obtain ⟨u, hu, e⟩ := h.mem_of_isClosed hc hinj hK fun h u hu hcube => ⟨u, hu, by
    have e := F.curve_eq ρ hu
    exact ((congrArg (F.inverse h) e).trans
      (F.inverse_map h (F.strand_mem_innerDom hu (e ▸ hcube)))).symm⟩
  exact ((hA r).place u hu).eq ((show (A r u).1 = _ from e) ▸ hf)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : t.toTriangulation.Simplex 2 → V} {M₀ : τ.toTriangulation.Simplex 2 → V}
  {M₁ : τ'.toTriangulation.Simplex 2 → V}
  (h₀ : ∀ f r, f.1 = r.1.image t.inVertex → M f = M₀ r)
  (h₁ : ∀ f r, f.1 = r.1.image t.outVertex → M f = M₁ r) (c : Coupons t M)

/-- **The graph of curves along dual lines**, with the colours `M` of the triangles and the coupons
`c` of the tetrahedra. -/
def curvesGraph : CobordismGraph (S := surfaceWithPunctures S τ M₀)
    (S' := surfaceWithPunctures S' τ' M₁) W :=
  partGraph F.cobordismGraph (Diagram.Restriction.whole F.cobordismGraph.diagram)
    (facesData t M c).colouring.ribbon (facesData t M c).colouring.coupon
    (hM₁ := (surfaceWithPunctures S τ M₀).finite_marks)
    (hM₁' := (surfaceWithPunctures S τ M₀).injOn_pt)
    (hN₁ := (surfaceWithPunctures S' τ' M₁).finite_marks)
    (hN₁' := (surfaceWithPunctures S' τ' M₁).injOn_pt)
    (by
      have key : ∀ {ρ q}, EndsAt F.cobordismGraph ρ W.inCollar false (pointDatum.dualMark τ q) →
          M (arcFace t ((orbifoldSystem t).arcEquiv.symm ρ).1) = M₀ q := fun {ρ q} h => by
        obtain ⟨a, -, ha⟩ := exists_free_face t (q := q.1.image t.inVertex)
          (Or.inl ⟨q.1, q.2.1, rfl⟩)
          ((Finset.card_image_of_injective _ t.strictMono_inVertex.injective).trans q.2.2)
        rw [arcFace_eq_of_endsAt F W.isLocalDiffeomorph_inCollar.contMDiff.continuous
          W.injective_inCollar h (isInPlace_inEnd ha)]
        exact h₀ _ _ ha
      refine fun _ => ⟨?_, ?_⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨ρ, hρ⟩ := exists_endsAt_in F.cobordismGraph (p := pointDatum.dualMark τ q) ⟨q, rfl⟩
        exact ⟨_, ⟨q, rfl⟩, ρ, hρ, congrArg (dualPuncture τ q) (key hρ).symm⟩
      · rintro ⟨_, ⟨q, rfl⟩, ρ, hρ, rfl⟩
        exact ⟨q, congrArg (dualPuncture τ q) (key hρ).symm⟩)
    (by
      have key : ∀ {ρ q}, EndsAt F.cobordismGraph ρ W.outCollar true (pointDatum.dualMark τ' q) →
          M (arcFace t ((orbifoldSystem t).arcEquiv.symm ρ).1) = M₁ q := fun {ρ q} h => by
        obtain ⟨a, -, ha⟩ := exists_free_face t (q := q.1.image t.outVertex)
          (Or.inr ⟨q.1, q.2.1, rfl⟩)
          ((Finset.card_image_of_injective _ t.strictMono_outVertex.injective).trans q.2.2)
        rw [arcFace_eq_of_endsAt F W.isLocalDiffeomorph_outCollar.contMDiff.continuous
          W.injective_outCollar h (isInPlace_outEnd ha)]
        exact h₁ _ _ ha
      refine fun _ => ⟨?_, ?_⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨ρ, hρ⟩ := exists_endsAt_out F.cobordismGraph (p := pointDatum.dualMark τ' q)
          ⟨q, rfl⟩
        exact ⟨_, ⟨q, rfl⟩, ρ, hρ, congrArg (dualPuncture τ' q) (key hρ).symm⟩
      · rintro ⟨_, ⟨q, rfl⟩, ρ, hρ, rfl⟩
        exact ⟨q, congrArg (dualPuncture τ' q) (key hρ).symm⟩)

variable (t) in
/-- The triangles of the ribbons. -/
def curveLine : Fin (orbifoldSystem t).dualGraph.ribbons ≃ t.toTriangulation.Simplex 2 :=
  (orbifoldSystem t).arcEquiv.symm.trans (Equiv.ofBijective _ (bijective_arcFace t))

/-- **It has the shape of a dual graph.** -/
theorem isDualShape_curvesGraph (hd : ∀ a, IsDualCurve Q (arcFace t a.1) (A a)) :
    IsDualShape t (pointGraph (curvesGraph F h₀ h₁ c)) (curveLine t) (orbifoldTet t) :=
  have h := isDualShape_cobordismGraph hd F
  ⟨fun _ => rfl, h.legs, h.across, h.inStar, h.strand⟩

/-- The coupons are those of the tetrahedra. -/
theorem mk_coupon_curvesGraph (a : Fin (orbifoldSystem t).card) :
    Arrow.mk ((curvesGraph F h₀ h₁ c).diagram.colouring.coupon a) = Arrow.mk (c a) := by
  have key : ∀ {A B A' B' : V} (h : A' = A) (h' : B = B') (f : A ⟶ B),
      Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
    rintro A B A' B' rfl rfl f
    simp
  exact key _ _ _

/-- The coupons are the given squares. -/
theorem chart_plaque_curvesGraph (h : (curvesGraph F h₀ h₁ c).nhd.Nonempty)
    (a : Fin (orbifoldSystem t).card) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (curvesGraph F h₀ h₁ c).chart h ((curvesGraph F h₀ h₁ c).diagram.plaque a q) =
      (Q a).square q :=
  (congrArg (F.inverse h) (F.square_eq a hq)).trans (F.inverse_map h (F.plaque_mem_innerDom a hq))

/-- **The points of the graph** are those of the curves inside the bordism. -/
theorem mem_figure_curvesGraph_iff
    (z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V) :
    z ∈ (curvesGraph F h₀ h₁ c).figure.1 ↔ ∃ r, ∃ u ∈ Icc (0 : ℝ) 1,
      (A r u).1 ∈ (𝓡∂ (2 + 1)).interior W.carrier ∧ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨(A r u).1,
          (a • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (A r w).1) (Icc 0 1) u (1 : ℝ),
            b • (A r u).2 +
              c • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (A r w).1) (Icc 0 1) u (1 : ℝ),
            M (arcFace t r.1))⟩ := by
  have key : ∀ {ρ} {u : ℝ} (_ : u ∈ Icc (0 : ℝ) 1)
      (_ : (dualRibbons pointDatum hA 0).strand ρ u ∈ F.innerDom) (h : F.spaceNhd.Nonempty)
      (a b e : ℝ), pushPoint (F.inverse h) (F.curve ρ u, (a * outward true) • deriv (F.curve ρ) u,
        b • F.normal ρ u + e • deriv (F.curve ρ) u,
          M (arcFace t ((orbifoldSystem t).arcEquiv.symm ρ).1)) =
        ⟨(A ((orbifoldSystem t).arcEquiv.symm ρ) u).1,
          (a • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
            (fun w => (A ((orbifoldSystem t).arcEquiv.symm ρ) w).1) (Icc 0 1) u (1 : ℝ),
          b • (A ((orbifoldSystem t).arcEquiv.symm ρ) u).2 + e • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
            (fun w => (A ((orbifoldSystem t).arcEquiv.symm ρ) w).1) (Icc 0 1) u (1 : ℝ),
          M (arcFace t ((orbifoldSystem t).arcEquiv.symm ρ).1))⟩ := by
    intro ρ u hu hx h a b e
    have h1 := congrArg (fun z => (⟨z.1, (z.2.1, z.2.2.1,
      M (arcFace t ((orbifoldSystem t).arcEquiv.symm ρ).1))⟩ :
        Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V))
          (F.image_strandFigure h hu hx a b e)
    exact h1.trans (Sigma.ext rfl (heq_of_eq (Prod.ext (congrArg (· • _) (mul_one a)) rfl)))
  refine (CobordismGraph.mem_figure_fst_iff (curvesGraph F h₀ h₁ c) z).trans ⟨?_, ?_⟩
  · rintro ⟨h, _, ⟨ρ, u, hu, a, ha, b, hb, e, rfl⟩, hcube, rfl⟩
    have hx := F.strand_mem_innerDom hu (r := ρ) (by
      have h1 : F.curve ρ u ∈ openCube := hcube
      rwa [F.curve_eq ρ hu] at h1)
    exact ⟨(orbifoldSystem t).arcEquiv.symm ρ, u, hu, hx.2, a, ha, b, hb, e, key hu hx h a b e⟩
  · rintro ⟨r, u, hu, hint, a, ha, b, hb, e, rfl⟩
    obtain ⟨ρ, rfl⟩ := (orbifoldSystem t).arcEquiv.symm.surjective r
    have hx : (dualRibbons pointDatum hA 0).strand ρ u ∈ F.innerDom :=
      ⟨F.strand_mem_dom ρ hu, hint⟩
    have h : F.spaceNhd.Nonempty := ⟨_, mem_image_of_mem F.map hx⟩
    refine ⟨h, _, ⟨ρ, u, hu, a, ha, b, hb, e, rfl⟩, ?_, key hu hx h a b e⟩
    show F.curve ρ u ∈ openCube
    rw [F.curve_eq ρ hu]
    exact F.mem_openCube _ ((dualRibbons pointDatum hA 0).strand_mem_points ρ hu) hint

end FurtherTheorems.GeneralisedOrbifolds

end

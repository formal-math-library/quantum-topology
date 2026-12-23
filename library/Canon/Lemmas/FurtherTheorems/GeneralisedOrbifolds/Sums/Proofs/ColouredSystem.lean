/-
The system of tetrahedra of a triangulated bordism with any colours at its triangles.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.TwoPointDatum
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismSystem

/-!
# Coloured systems of triangulated bordisms

The tetrahedra of a triangulated bordism form an oriented system.  Here its triangles have any
colours and its tetrahedra any morphisms between them.  The free legs of the system end at the
barycentres of the triangles of the two ends, so the system has smooth ends in surfaces whose
marked points are these barycentres, with the colours of the triangles.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.halfMarked S τ M`: the surface `S` with a marked point of
  colour `M r` at the barycentre of every triangle `r`.
* `FurtherTheorems.GeneralisedOrbifolds.Coupons t M`: the families of morphisms at the tetrahedra for
  the colours `M` of the triangles.
* `FurtherTheorems.GeneralisedOrbifolds.facesData t M c`: the system with these colours and morphisms.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.rev_port`: the faces at the two bases of a coupon.
* `FurtherTheorems.GeneralisedOrbifolds.hasSmoothEnds_halfMarked`: the ends are smooth and the marked
  points match.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR DefectTQFT FieldTheoryResults.Orbifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Surface

variable {C : Type u}

/-- The marked point of colour `M r` at the barycentre of a triangle `r`, with the sign and half
the vector of the marked point dual to it. -/
def halfMark {F : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation F)
    (M : τ.toTriangulation.Simplex 2 → C) (r : τ.toTriangulation.Simplex 2) : MarkedPoint C F where
  pt := triangleLine r 0
  positive := decide (τ.sign r = -1)
  vec := (2⁻¹ : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 1
  vec_ne_zero := smul_ne_zero (by norm_num) (mfderiv_triangleLine_ne_zero τ.isOfClass r)
  colour := M r

/-- The surface `S` with a marked point at the barycentre of every triangle, of the colours `M`. -/
def halfMarked (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (M : τ.toTriangulation.Simplex 2 → C) : DecoratedSurface C where
  toExtendedSurface := S
  marks := range (halfMark τ M)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
    rw [triangleLine_zero_injective h]

end Surface

section System

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The faces at the two bases of the coupon of a tetrahedron. -/
theorem rev_port (a : Fin (orbifoldSystem t).card) (top : Bool) (i : Fin 2) :
    ((orbifoldSystem t).port a top i).rev =
      if (t.sign (orbifoldTet t a) = 1 ↔ top) then ![1, 3] i else ![2, 0] i := by
  rw [TetraSystem.port, orbifoldSystem_positive]
  generalize t.sign (orbifoldTet t a) = x
  rcases Int.units_eq_one_or x with rfl | rfl <;> cases top <;> fin_cases i <;> decide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A **family of coupons**: a morphism at every tetrahedron, between the products of the colours
`M` of the two faces at its bases. -/
abbrev Coupons (M : t.toTriangulation.Simplex 2 → C) : Type v :=
  ∀ a, M ((orbifoldTet t a).face ((orbifoldSystem t).port a false 0).rev) ⊗
      M ((orbifoldTet t a).face ((orbifoldSystem t).port a false 1).rev) ⟶
    M ((orbifoldTet t a).face ((orbifoldSystem t).port a true 0).rev) ⊗
      M ((orbifoldTet t a).face ((orbifoldSystem t).port a true 1).rev)

/-- The system of a triangulated bordism with the colours `M` of the triangles and the coupons `c`
at the tetrahedra. -/
def facesData (M : t.toTriangulation.Simplex 2 → C) (c : Coupons t M) :
    (orbifoldSystem t).DualData C where
  obj a := M ((orbifoldTet t a.1).face a.2.rev)
  obj_mate a b h := congrArg M ((mate_orbifoldSystem t a b).1 h).2.symm
  coupon := c

end System

open RelationModel

attribute [local instance] RelationModel.braided RelationModel.rightRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S S' : BordismB.ExtendedSurface}
  {W : BordismB S.surface S'.surface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface} (t : BordismTriangulation W τ τ')

/-- **A coloured system of a triangulated bordism has smooth ends, and its free legs end at the
marked points of the triangles of the ends**, when these have the colours of their images. -/
theorem hasSmoothEnds_halfMarked {d : (orbifoldSystem t).DualData C}
    {M₀ : τ.toTriangulation.Simplex 2 → C} {M₁ : τ'.toTriangulation.Simplex 2 → C}
    (h₀ : ∀ a r, ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.inVertex → d.obj a = M₀ r)
    (h₁ : ∀ a r, ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.outVertex →
      d.obj a = M₁ r) :
    HasSmoothEnds (S := halfMarked S τ M₀) (S' := halfMarked S' τ' M₁) (V := W) d := by
  have hin : ∀ (y : τ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (t.inVertex v) =
        (y : Fin τ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' =
        W.inCollar (Manifold.halfLineMk 0, τ.toTriangulation.toHomeomorph y) :=
    fun y y' h => t.inVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  have hout : ∀ (y : τ'.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (t.outVertex v) =
        (y : Fin τ'.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' =
        W.outCollar (Manifold.halfLineMk 0, τ'.toTriangulation.toHomeomorph y) :=
    fun y y' h => t.outVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  -- the framings of the legs do not depend on the colours, so any datum gives them
  have hfin := fun {a r} => legFrame_eq_collarFlow (a := a) (r := r) t t.strictMono_inVertex
    pointDatum W.isLocalDiffeomorph_inCollar hin
  have hfout := fun {a r} => legFrame_eq_collarFlow (a := a) (r := r) t t.strictMono_outVertex
    pointDatum W.isLocalDiffeomorph_outCollar hout
  refine ⟨(hasSmoothEnds_datumData pointDatum t fun _ _ _ => 0).free_smooth,
    fun a ha => ?_, ?_, ?_⟩
  · rcases exists_end_triangle t ha with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨halfMark τ M₀ r, ⟨r, rfl⟩, (h₀ _ r hr).symm, outgoing_inVertex t hr, hfin hr⟩
    · exact Or.inr ⟨halfMark τ' M₁ r, ⟨r, rfl⟩, (h₁ _ r hr).symm, outgoing_outVertex t hr,
        hfout hr⟩
  · rintro p ⟨r, rfl⟩
    obtain ⟨a, ha, hr⟩ := exists_free_face t (q := r.1.image t.inVertex)
      (Or.inl ⟨r.1, r.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t.strictMono_inVertex.injective).trans r.2.2)
    exact ⟨a, ha, congrArg Bundle.TotalSpace.proj (hfin hr)⟩
  · rintro p ⟨r, rfl⟩
    obtain ⟨a, ha, hr⟩ := exists_free_face t (q := r.1.image t.outVertex)
      (Or.inr ⟨r.1, r.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t.strictMono_outVertex.injective).trans r.2.2)
    exact ⟨a, ha, congrArg Bundle.TotalSpace.proj (hfout hr)⟩

/-- The system with given colours of the triangles has smooth ends. -/
theorem hasSmoothEnds_facesData {M : t.toTriangulation.Simplex 2 → C}
    {M₀ : τ.toTriangulation.Simplex 2 → C} {M₁ : τ'.toTriangulation.Simplex 2 → C}
    (h₀ : ∀ f r, f.1 = r.1.image t.inVertex → M f = M₀ r)
    (h₁ : ∀ f r, f.1 = r.1.image t.outVertex → M f = M₁ r) (c : Coupons t M) :
    HasSmoothEnds (S := halfMarked S τ M₀) (S' := halfMarked S' τ' M₁) (V := W)
      (facesData t M c) :=
  hasSmoothEnds_halfMarked t (fun _ => h₀ _) fun _ => h₁ _

end FurtherTheorems.GeneralisedOrbifolds

end

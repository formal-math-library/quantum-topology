/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.CouponScalar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.TrackedMap

/-!
# Plexuses of graphs with coupons without arcs

A coupon without arcs contributes its scalar to the scalar of a colouring of the faces of a plexus.
The rest is the scalar for the graph without these coupons.

## Main definitions

* `FurtherTheory.GraphHQFT.PlexusPresentation.dropLone`: the presentation of the reduced graph.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.scalar_eq_dropLone`: the scalar of a colouring.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT RibbonGraphB
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.PlexusPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x}

/-- The map and the tracks of a presentation. -/
def trackedMap (Q : PlexusPresentation P) : TrackedMap P where
  boundary_eq := Q.boundary_eq
  vertices := range Q.T.vertex
  finite_vertices := finite_range _
  vertices_subset := range_subset_iff.2 Q.vertex_mem
  copy_mem e := ⟨(Q.edge e).vertex 1, Q.vertex_front e⟩
  map := Q.map
  map_vertex := by
    rintro ⟨w, hw⟩ ⟨v, rfl⟩
    exact Q.map_vertex v
  point := Q.point
  track := Q.track
  track_map := Q.track_map

variable {Q : PlexusPresentation P} {g : C(↥P.graph.dropLone.supportᶜ, X)}
  (h : Q.map.1.1.HomotopicRel (g.comp P.graph.offTied) Q.trackedMap.marked)
  {q : HQFT.BasedMap.HomotopyClass X x ↥P.graph.dropLone.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.tiedPoints))}
  (hq : .mk (TrackedMap.tiedMap (Q := Q.trackedMap) h) = q)

/-- The presentation of the reduced graph. -/
def dropLone : PlexusPresentation (P.dropLone q) where
  boundary_eq := Q.boundary_eq
  T := Q.T
  isOfClass := Q.isOfClass
  sign := Q.sign
  isFundamentalCycle := Q.isFundamentalCycle
  vertex_mem v hv := Q.vertex_mem v (P.graph.support_dropLone_subset hv)
  edge e := Q.edge (TrackedMap.tiedStratum e)
  vertex_back := by
    rintro (r | c)
    exacts [Q.vertex_back (.inl r), Q.vertex_back (.inr (P.graph.tied c))]
  vertex_front := by
    rintro (r | c)
    exacts [Q.vertex_front (.inl r), Q.vertex_front (.inr (P.graph.tied c))]
  coupon_pos c := Q.coupon_pos (P.graph.tied c)
  number l := Q.number (P.graph.tiedLeg l)
  strip l := Q.strip (P.graph.tiedLeg l)
  isRow l := Q.isRow (P.graph.tiedLeg l)
  strip_eq l := Q.strip_eq (P.graph.tiedLeg l)
  map := (TrackedMap.tied (Q := Q.trackedMap) h hq).map
  map_vertex v := (TrackedMap.tied (Q := Q.trackedMap) h hq).map_vertex _ ⟨v, rfl⟩
  point := (TrackedMap.tied (Q := Q.trackedMap) h hq).point
  track := (TrackedMap.tied (Q := Q.trackedMap) h hq).track
  track_map := (TrackedMap.tied (Q := Q.trackedMap) h hq).track_map

/-- The strips have the same triangles. -/
theorem switches_dropLone : (dropLone h hq).switches = Q.switches :=
  Set.ext fun _ => P.graph.tiedLeg.exists_congr fun _ => .rfl

/-- Both presentations have the same faces. -/
def faceEquivDropLone : (dropLone h hq).Face ≃ Q.Face :=
  Quot.congrRight fun a b => by
    unfold Meets
    rw [switches_dropLone]
    rfl

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The faces have the same labels. -/
theorem label_dropLone (r : (dropLone h hq).Face) :
    (dropLone h hq).label φ r = Q.label φ (faceEquivDropLone h hq r) := by
  refine (existsUnique_isLabel φ r).unique (existsUnique_isLabel φ r).choose_spec.1 ?_
  obtain ⟨s, i, j, hr, δ, hδ, p, hp, hφ⟩ :=
    (existsUnique_isLabel φ (faceEquivDropLone h hq r)).choose_spec.1
  obtain ⟨p', hp', hpp'⟩ := TrackedMap.exists_loop (Q := Q.trackedMap) h (.inr ⟨_, rfl⟩)
    (.inr ⟨_, rfl⟩) δ hp
  exact ⟨s, i, j, (faceEquivDropLone h hq).injective hr, δ.map P.graph.offTied.continuous, hδ, p',
    hp', (congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
      (Path.Homotopic.Quotient.eq.2 hpp')).trans hφ⟩

variable {φ} {C : Type u} [Category.{v} C] {n : G → ℕ} {I : ∀ a, Fin (n a) → C}

/-- The colourings of the faces are the same. -/
def colouringEquiv : Q.FaceColouring φ I ≃ (dropLone h hq).FaceColouring φ I :=
  ((faceEquivDropLone h hq).symm.arrowCongr (.refl C)).subtypeEquiv fun c => by
    refine ((faceEquivDropLone h hq).forall_congr fun r => ?_).symm
    rw [label_dropLone]
    rfl

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S)
  {U : P.graph.Leg → γ.GCentre} {V : Fin P.graph.arcs → γ.GCentre} (a : P.graph.Leg → G)
  (ψ : ∀ l, signed (l.tip.2 != false) (V l.tip.1) ⟶
    (S.action.F (a l)⁻¹).obj (signed (l.tip.2 != false) (U l)))

/-- **A coupon without arcs contributes its scalar to that of a colouring of the faces.** -/
theorem scalar_eq_dropLone (f : ∀ d : Fin P.graph.coupons,
    tensorObj (fun i => signed (((P.graph.legs d false).get i).2 != false) (U ⟨d, false, i⟩)) ⟶
      tensorObj fun i => signed (((P.graph.legs d true).get i).2 != true) (U ⟨d, true, i⟩))
    (c : Q.FaceColouring φ I) :
    scalar hS a ψ f c = (∏ᶠ d : {d // P.graph.IsLone d}, StateSum.sphericalTrace k (𝟙_ C)
      (ε (Grading.GCentre.forget γ) ≫ (Grading.GCentre.forget γ).map (eqToHom (tensorObj_eq_unit
        (congrArg List.length (d.2 false)) _).symm ≫ f d ≫ eqToHom (tensorObj_eq_unit
          (congrArg List.length (d.2 true)) _)) ≫ η (Grading.GCentre.forget γ))) *
      scalar (Q := dropLone h hq) hS (U := fun l => U (P.graph.tiedLeg l)) (V := V)
        (fun l => a (P.graph.tiedLeg l)) (fun l => ψ (P.graph.tiedLeg l))
        (fun d => f (P.graph.tied d)) (colouringEquiv h hq c) := by
  classical
  unfold scalar
  rw [← smul_eq_mul, smul_finsum]
  refine finsum_eq_of_bijective _ (Equiv.subtypeEquivRight fun s => ?_).bijective fun s => ?_
  · rw [switches_dropLone]
    rfl
  rw [smul_finsum]
  refine finsum_congr fun m => ?_
  rw [smul_finsum]
  refine finsum_eq_of_bijective (fun o l => o (P.graph.tiedLeg l))
    ⟨P.graph.tiedLeg.surjective.injective_comp_right,
      P.graph.tiedLeg.injective.surjective_comp_right⟩ fun o => ?_
  rw [smul_eq_mul, mul_left_comm]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Fintype.prod_equiv P.graph.tiedLeg _ _
    fun l => rfl).symm) ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun c => P.graph.IsLone c),
    finprod_eq_prod_of_fintype]
  have hc : ∀ d, P.graph.IsLone d → ∀ top, around c.1 d top 0 = 𝟙_ C := fun d hd top => by
    simp [around, hd false, hd true]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun d _ => couponWeight_eq_scalar _
    (congrArg List.length (d.2 false)) (congrArg List.length (d.2 true)) (f d) (hc d d.2 false)
      (hc d d.2 true) _ _) (Fintype.prod_equiv P.graph.tied _ _ fun d => rfl).symm

end FurtherTheory.GraphHQFT.PlexusPresentation

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherTheory.GraphHQFT.BoundaryDetours
import Canon.Lemmas.FurtherTheory.GraphHQFT.LoneCoupon
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainEnd

/-!
# The cylinder over the torus with a coupon

For every loop in `X` there is a coloured `G`-cobordism from the torus to itself, the cylinder with
one coupon and no arcs, whose map to `X` runs through the loop along the cylinder.

## Main definitions

* `FurtherTheory.GraphHQFT.couponCylinder`: this cobordism.

## Main results

* `FurtherTheory.GraphHQFT.elems_couponGraph`: the detours from the bottom to the top have the
  element of the loop.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT.SurfaceModel
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

instance : PathConnectedSpace (torusX PUnit.unit.{1}).M :=
  inferInstanceAs (PathConnectedSpace (UnitAddTorus (Fin 2)))

theorem exists_torusCoupon : ∃ f : ℝ × ℝ × ℝ → (torusX PUnit.unit.{1}).cylinderCobordism.W,
    ∃ hf : IsThick (torusX PUnit.unit.{1}).cylinderCobordism.toCobordism univ f,
      ∀ e : Icc (0 : ℝ) 1, e = ⊥ ∨ e = ⊤ → JoinedIn (loneCoupon hf).supportᶜ
        ((torusX PUnit.unit.{1}).slice e (0 : Manifold.FlatTorus 2))
          ((loneCoupon hf).copy (.inr (0 : Fin 1))) :=
  exists_loneCoupon (torusX PUnit.unit) (0 : Manifold.FlatTorus 2)

/-- One coupon in the cylinder over the torus. -/
def torusCoupon : RibbonGraph (torusX PUnit.unit.{1}).cylinderCobordism.toCobordism :=
  loneCoupon exists_torusCoupon.choose_spec.choose

/-- The height on the cylinder off the coupon. -/
def height : C(↥torusCoupon.supportᶜ, I) :=
  .comp ⟨fun w => (Manifold.ProdOverHalfSpace.toProd w).1,
      continuous_fst.comp (Manifold.ModelChange.homeomorph _ _ _).symm.continuous⟩
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥torusCoupon.supportᶜ, InstantonFloer.OrientedCylinder.Space 2 (torusX PUnit.unit.{1}).M))

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x)

/-- The map that runs through the loop `p` along the cylinder. -/
def alongLoop : BasedMap X x ↥torusCoupon.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints (torusX PUnit.unit.{1}).cylinderCobordism.toCobordism ∪ ∅)) :=
  ⟨p.toContinuousMap.comp height, by
    rintro ⟨_, _⟩ ((⟨m, -, rfl⟩ | ⟨m, -, rfl⟩) | h)
    exacts [p.source, p.target, h.elim]⟩

/-- The cylinder over the torus with a coupon and this map. -/
def couponGraph : GGraph X x where
  space := (torusX PUnit.unit.{1}).cylinderCobordism.toCobordism
  graph := torusCoupon
  points := ∅
  point_mem _ h := h.elim
  existsUnique_point w _ hd := by
    have : PreconnectedSpace (torusX PUnit.unit.{1}).cylinderCobordism.W :=
      inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1 × (torusX PUnit.unit.{1}).M))
    exact (disjoint_left.1 hd (PreconnectedSpace.connectedComponent_eq_univ w ▸ mem_univ _)
      ((torusX PUnit.unit.{1}).cylinderCobordism.range_union.subset
        (.inl ⟨(0 : Manifold.FlatTorus 2), rfl⟩))).elim
  mapClass := .mk (alongLoop p)

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

theorem elem_couponGraph {q q' : (couponGraph p).Point} (β : (couponGraph p).Detour q q')
    (hq : height q.1 = 0) (hq' : height q'.1 = 1) : GGraph.elem φ β = φ (.mk p) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  rw [GGraph.elem_eq (P := couponGraph p) (f := alongLoop p) rfl]
  have h := Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic
    ((b.map height.continuous).cast hq.symm hq'.symm) ⟨.id I, rfl, rfl⟩).map p.toContinuousMap)
  exact congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ)))
    (congrArg (fun γ => γ.cast p.source.symm p.target.symm) h)

/-- The detours from the bottom to the top have the element of the loop. -/
theorem elems_couponGraph : (couponGraph p).elems φ
    ((torusX PUnit.unit.{1}).slice ⊥ (0 : Manifold.FlatTorus 2))
    ((torusX PUnit.unit.{1}).slice ⊤ (0 : Manifold.FlatTorus 2)) = {φ (.mk p)} := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨⟨q, _⟩, _⟩, ⟨⟨q', _⟩, _⟩, β, hq, hq', rfl⟩
    obtain rfl : q = _ := hq
    obtain rfl : q' = _ := hq'
    exact elem_couponGraph p φ β rfl rfl
  · rintro _ rfl
    have h := exists_torusCoupon.choose_spec.choose_spec
    have h := (h ⊥ (.inl rfl)).trans (h ⊤ (.inr rfl)).symm
    let q : (couponGraph p).Point := ⟨⟨_, h.source_mem⟩, .inl (.inl ⟨_, rfl, rfl⟩)⟩
    let q' : (couponGraph p).Point := ⟨⟨_, h.target_mem⟩, .inl (.inr ⟨_, rfl, rfl⟩)⟩
    exact ⟨q, q', .mk ((joinedIn_iff_joined h.source_mem h.target_mem).1 h).some, rfl, rfl,
      elem_couponGraph p φ _ rfl rfl⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] (S : BraidedGCrossed k G C)

/-- The coupon with the identity of the unit object. -/
def colouredCoupon : ColouredXGraph S φ where
  toXGraph := couponGraph p
  colouring :=
    { colour := fun {_ r} _ => r.elim0
      colour_mem := fun {_ r} _ => r.elim0
      iso := fun {_ _ r} _ _ _ _ _ _ => r.elim0
      iso_refl := fun {_ r} _ => r.elim0
      iso_trans := fun {_ _ _ r} _ _ _ _ _ _ _ => r.elim0
      hom := fun _ => 𝟙 (𝟙_ C)
      hom_natural := fun _ _ _ _ _ _ => by
        exact (Category.id_comp _).trans ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans
          (Category.comp_id _)).symm }

/-- The coupon does not meet the boundary. -/
theorem disjoint_torusCoupon : Disjoint torusCoupon.support
    ((𝓡∂ (2 + 1)).boundary (torusX PUnit.unit.{1}).cylinderCobordism.W) := by
  refine disjoint_left.2 ?_
  rintro _ (h | h) hb
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
    obtain ⟨U, -, hU, -, -, H⟩ := torusCoupon.isThick_coupon c
    exact ((H q ⟨hU ⟨hq.1, hq.2.1, by rw [hq.2.2]; norm_num⟩, by simp [within]⟩).2.1.1 hb).elim
      fun _ h => h.1
  · exact (mem_iUnion.1 h).choose.elim0

theorem endIncl_notMem : ∀ (o : Bool) (m),
    endIncl (torusX PUnit.unit.{1}).cylinderCobordism.toCobordism o m ∈ torusCoupon.supportᶜ
  | false, m, h => disjoint_left.1 disjoint_torusCoupon h
    ((torusX _).cylinderCobordism.range_union.subset (.inl ⟨m, rfl⟩))
  | true, m, h => disjoint_left.1 disjoint_torusCoupon h
    ((torusX _).cylinderCobordism.range_union.subset (.inr ⟨m, rfl⟩))

/-- An end of the cylinder is the torus with the constant map. -/
def couponEnd : (o : Bool) →
    (ColouredSurface.ofXManifold S φ (torusX x)).EndIso (colouredCoupon p φ S) o
  | false => .plain _ _ _ (.refl (𝓡 2) _ ∞) (ManifoldOrientation.isPreserving_id _) (image_id _)
      (endIncl_notMem false) ⟨alongLoop p, rfl⟩ fun _ => p.source
  | true => .plain _ _ _ (.refl (𝓡 2) _ ∞) (ManifoldOrientation.isPreserving_id _) (image_id _)
      (endIncl_notMem true) ⟨alongLoop p, rfl⟩ fun _ => p.target

/-- The cylinder over the torus with a coupon, whose map to `X` runs through the loop `p`. -/
def couponCylinder : ColouredCobordism (.ofXManifold S φ (torusX x)) (.ofXManifold S φ (torusX x))
    where
  toColouredXGraph := colouredCoupon p φ S
  source := couponEnd p φ S false
  target := couponEnd p φ S true

end FurtherTheory.GraphHQFT

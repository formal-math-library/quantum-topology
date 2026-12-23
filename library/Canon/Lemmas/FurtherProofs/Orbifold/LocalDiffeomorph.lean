/-
Local diffeomorphisms of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Lift
import Canon.Lemmas.FurtherProofs.Orbifold.Product
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local diffeomorphisms of orbifolds

A map of orbifolds is a local diffeomorphism at a point if it is a partial homeomorphism near the
point which lifts to the manifolds over them.  If it is one at all points of an open set and
injective there, then it is a partial homeomorphism on this set.

## Main definition

* `FurtherProofs.Orbifold.OrbifoldSpace.IsLocalDiffeomorphAt`: local diffeomorphisms at a point.

## Main result

* `FurtherProofs.Orbifold.OrbifoldSpace.exists_openPartialHomeomorph_of_injOn`: injective local
  diffeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace J Y] {f g : X → Y} {x : X}
  {e : OpenPartialHomeomorph (Cover I X) (Cover J Y)}

/-- A lift of a part of `j` is one of `j`. -/
theorem IsLift.of_eqOn {i j : OpenPartialHomeomorph X Y} (h : IsLift i x e)
    (hs : i.source ⊆ j.source) (hi : EqOn i j i.source) : IsLift j x e where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  lift_mem_source := h.lift_mem_source
  apply_lift := h.apply_lift.trans (congrArg lift (hi h.mem_source))
  proj_mem_source hy := hs (h.proj_mem_source hy)
  proj_apply hy := (h.proj_apply hy).trans (hi (h.proj_mem_source hy))
  mem_regular_iff := h.mem_regular_iff

variable (I J) in
/-- Near `x` the map `f` is a partial homeomorphism which lifts to the manifolds. -/
def IsLocalDiffeomorphAt (f : X → Y) (x : X) : Prop :=
  ∃ j e, IsLift (I := J) (I' := I) j x e ∧ f =ᶠ[𝓝 x] j

theorem IsLift.isLocalDiffeomorphAt {j : OpenPartialHomeomorph X Y} (h : IsLift j x e) :
    IsLocalDiffeomorphAt I J j x := ⟨j, e, h, .rfl⟩

theorem isLocalDiffeomorphAt_id (x : X) : IsLocalDiffeomorphAt I I id x :=
  (isLift_ofSet isOpen_univ (mem_univ x)).isLocalDiffeomorphAt

namespace IsLocalDiffeomorphAt

variable (hf : IsLocalDiffeomorphAt I J f x)
include hf

theorem congr_of_eventuallyEq (h : g =ᶠ[𝓝 x] f) : IsLocalDiffeomorphAt I J g x := by
  obtain ⟨j, e, he, hj⟩ := hf
  exact ⟨j, e, he, h.trans hj⟩

theorem continuousAt : ContinuousAt f x := by
  obtain ⟨j, e, he, hj⟩ := hf
  exact (j.continuousAt he.mem_source).congr hj.symm

/-- Images of neighbourhoods are neighbourhoods. -/
theorem image_mem_nhds {s : Set X} (hs : s ∈ 𝓝 x) : f '' s ∈ 𝓝 (f x) := by
  obtain ⟨j, e, he, hj⟩ := hf
  rw [hj.self_of_nhds]
  refine mem_of_superset (j.image_mem_nhds he.mem_source (inter_mem hs hj)) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy.1, hy.2⟩

/-- Local diffeomorphisms compose. -/
theorem comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {Z : Type*}
    [TopologicalSpace Z] [OrbifoldSpace K Z] {h : Y → Z} (hh : IsLocalDiffeomorphAt J K h (f x)) :
    IsLocalDiffeomorphAt I K (h ∘ f) x := by
  have hc := hf.continuousAt
  obtain ⟨j, e, he, hj⟩ := hf
  obtain ⟨i, e', he', hi⟩ := hh
  refine ⟨j.trans i, e.trans e', he.trans (hj.self_of_nhds ▸ he'), ?_⟩
  filter_upwards [hj, hc.eventually hi] with y hy hy'
  exact hy'.trans (congrArg i hy)

/-- A local diffeomorphism of the line and one of an orbifold. -/
theorem prodMap {φ : ℝ → ℝ} {t : ℝ} (hφ : _root_.IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ t) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (Prod.map φ f) (t, x) := by
  obtain ⟨Φ, ht, hΦ⟩ := hφ
  obtain ⟨j, e, he, hj⟩ := hf
  refine ⟨Φ.toOpenPartialHomeomorph.prod j, Φ.toOpenPartialHomeomorph.prod e, ?_, ?_⟩
  · exact
    { contMDiffOn := Φ.contMDiffOn_toFun.prodMap he.contMDiffOn
      contMDiffOn_symm := Φ.contMDiffOn_invFun.prodMap he.contMDiffOn_symm
      lift_mem_source := ⟨ht, he.lift_mem_source⟩
      apply_lift := Prod.ext rfl he.apply_lift
      proj_mem_source hy := ⟨hy.1, he.proj_mem_source hy.2⟩
      proj_apply hy := Prod.ext rfl (he.proj_apply hy.2)
      mem_regular_iff hy := and_congr (by simp) (he.mem_regular_iff hy.2) }
  · have h1 : φ =ᶠ[𝓝 t] Φ := by
      filter_upwards [Φ.open_source.mem_nhds ht] with s hs using hΦ hs
    exact nhds_prod_eq.le (h1.prodMap hj)

end IsLocalDiffeomorphAt

/-- **Injective local diffeomorphisms** are partial homeomorphisms which lift. -/
theorem exists_openPartialHomeomorph_of_injOn [Nonempty X] {U : Set X} (hU : IsOpen U)
    (hinj : InjOn f U) (hf : ∀ x ∈ U, IsLocalDiffeomorphAt I J f x) :
    ∃ j : OpenPartialHomeomorph X Y, j.source = U ∧ j.target = f '' U ∧ ⇑j = f ∧
      ∀ x ∈ j.source, ∃ e, IsLift (I := J) (I' := I) j x e := by
  have hopen : IsOpenMap (U.domRestrict f) := by
    intro V hV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨x, hx⟩, hxV, rfl⟩
    have h := (hf x hx).image_mem_nhds ((hU.isOpenMap_subtype_val V hV).mem_nhds ⟨_, hxV, rfl⟩)
    rwa [image_image] at h
  refine ⟨.ofContinuousOpenRestrict hinj.toPartialEquiv
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) hopen hU, rfl, rfl, rfl, fun x hx => ?_⟩
  obtain ⟨j, e, he, hj⟩ := hf x hx
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hj (hU.mem_nhds hx))
  exact ⟨_, (he.restrOpen hWo hxW).of_eqOn (fun y hy => (hW hy.2).2) fun y hy => (hW hy.2).1.symm⟩

end FurtherProofs.Orbifold.OrbifoldSpace

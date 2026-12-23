/-
The cobordism back from a cut surface.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutMarks

/-!
# The cobordism back from a cut surface

The part of `SurfaceCut` that is about the cobordism, as a property of a cobordism and of the map
of the cylinder onto it, for the pieces of a cut surface.

## Main definitions

* `FurtherTheory.FRSGluing.CutPieces.IsCobordism K N proj`: `N` is the cylinder over the cut surface
  in which the hemispheres are identified in pairs on top.
* `FurtherTheory.FRSGluing.SurfaceCut.ofPieces`: with it the pieces are a cut surface.

## Main results

* `FurtherTheory.FRSGluing.SurfaceCut.isCobordism`: the cobordism of a cut surface is one.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (flipZ pole side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U : ι → C}

/-- `N` is, through `proj`, the cylinder over the cut surface `Γ` in which, on top, the two
hemispheres of each circle are identified, with vertical ribbons. -/
structure CutPieces.IsCobordism (K : CutPieces (M := E.surface) f ε Γ.surface)
    (N : DecoratedCobordism Γ E)
    (proj : Icc (0 : ℝ) 1 × Γ.surface.carrier → N.toBordismB.carrier) : Prop where
  continuous : Continuous proj
  surjective : Function.Surjective proj
  eq_iff : ∀ a b, proj a = proj b ↔ a = b ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧
    ∃ i u, 0 ≤ height u ∧ ((a.2 = K.cap i true u ∧ b.2 = K.cap i false (mirror u)) ∨
      (b.2 = K.cap i true u ∧ a.2 = K.cap i false (mirror u))))
  /-- Off the rims on top the map is smooth and preserves the product orientation. -/
  oriented : ∀ a, ((a.1 : ℝ) = 1 → ∀ i b u, height u = 0 → a.2 ≠ K.cap i b u) →
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ proj a ∧
      ((Orientation.icc 0 1).prod Γ.surface.orientation).PreservesAt
        N.toBordismB.orientation proj a
  /-- The two sides of an identified disc fit smoothly. -/
  across : ∀ i u, 0 < height u → ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
    (fun a : ℝ × S2 => proj (projIcc (0 : ℝ) 1 zero_le_one (1 - |a.1|),
      if a.1 < 0 then K.cap i false (mirror a.2) else K.cap i true a.2)) (0, u)
  bottom : ∀ p, proj (cylinderInCollar _ p) = N.toBordismB.inCollar p
  top : ∀ x ∉ equators f,
    proj (⟨1, right_mem_Icc.2 zero_le_one⟩, K.rest x) = N.toBordismB.outEnd x
  collar : ∀ m ∈ E.marks, ∀ᶠ p in 𝓝 (halfLineMk 0, m.pt),
    proj (cylinderOutCollar _ (p.1, K.rest p.2)) = N.toBordismB.outCollar p
  ribbons : {z ∈ N.graph.figure.1 |
      ∀ i, z.1 ≠ proj (⟨1, right_mem_Icc.2 zero_le_one⟩, K.cap i true (ofSpace (pole true)))} =
    (verticalFigure Γ fun t x => proj (projIcc (0 : ℝ) 1 zero_le_one t, x)).1
  coupons : N.graph.figure.2 = ∅
  weight : N.weight = 0

/-- The cobordism of a cut surface. -/
theorem SurfaceCut.isCobordism (K : SurfaceCut E f ε U Γ) :
    K.toPieces.IsCobordism K.cobordism K.proj where
  continuous := K.proj_continuous
  surjective := K.proj_surjective
  eq_iff := K.proj_eq_iff
  oriented := K.proj_oriented
  across := K.proj_across
  bottom := K.proj_bottom
  top := K.proj_top
  collar := K.proj_collar
  ribbons := K.ribbons
  coupons := K.coupons
  weight := K.weight

/-- The pieces of a surface with the right marked points, the cobordism back and the Lagrangian
subspace pulled back through it are a cut surface. -/
@[simps! rest cap cobordism proj]
def SurfaceCut.ofPieces (K : CutPieces (M := E.surface) f ε Γ.surface) (N : DecoratedCobordism Γ E)
    (proj : Icc (0 : ℝ) 1 × Γ.surface.carrier → N.toBordismB.carrier)
    (hm : K.IsMarked (! ·) fun i _ => U i) (h : K.IsCobordism N proj)
    (hL : Γ.lagrangian = N.toBordismB.pullLagrangian E.lagrangian) : SurfaceCut E f ε U Γ where
  __ := K
  marks_notMem := hm.notMem
  marks_old := hm.old
  marks_new := hm.new
  marks_only := hm.only
  cobordism := N
  proj := proj
  proj_continuous := h.continuous
  proj_surjective := h.surjective
  proj_eq_iff := h.eq_iff
  proj_oriented := h.oriented
  proj_across := h.across
  proj_bottom := h.bottom
  proj_top := h.top
  proj_collar := h.collar
  ribbons := h.ribbons
  coupons := h.coupons
  weight := h.weight
  lagrangian := hL

end FurtherTheory.FRSGluing

end

/-
Lemmas only: triples of the lower circles and the cores of a frame with a third family.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.MoveTriple
import Canon.Lemmas.FloerAnalysis.SURG.FrameTransport
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Bump

/-!
# A third family on the surface of a frame

A family of circles in general position with the lower circles and the cores of a frame makes a
triple diagram with them, with the basepoint after the last turn but one of the bump.

## Main definitions

* `FurtherProofs.ContactClass.IsThirdFamily F n V`: the family `V` is in general position.
* `FurtherProofs.ContactClass.IsThirdFamily.triple`: the triple.
* `FurtherProofs.ContactClass.LeadsOnlyTo`: the triangles of three families from some points lead
  to one point only.

## Main result

* `FurtherProofs.ContactClass.IsThirdFamily.transport`: the family is carried along.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper)
open FarFloer.Signs (moveTriple)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The circles `V` are in general position with the lower circles and the cores of the frame `F`,
do not disconnect the surface and miss the points before and after the last turn but one. -/
structure IsThirdFamily {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    (F : WindingFrame S d) (n : ℕ) (V : Fin d → Circle → S) : Prop where
  /-- The circles are smoothly embedded. -/
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V i)
  /-- They are disjoint. -/
  disjoint : Pairwise (Disjoint on (range ∘ V))
  /-- They do not disconnect the surface. -/
  isPreconnected : IsPreconnected (circleSet V)ᶜ
  /-- They miss the two points. -/
  notMem : ∀ j < 2, F.bumpPoint n j ∉ circleSet V
  /-- They cross the lower circles. -/
  crosses_lower : CurveFamily.Crosses F.lower V
  /-- They cross the cores. -/
  crosses_core : CurveFamily.Crosses V F.core
  /-- There are no triple points. -/
  inter_eq : circleSet F.lower ∩ circleSet V ∩ circleSet F.core = ∅

namespace IsThirdFamily

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ} {V : Fin d → Circle → S}

/-- The family is one of the upper circles of diagrams. -/
theorem isDiagramFamily [Nonempty S] (h : IsThirdFamily F n V)
    {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪
      circleSet F.core} : IsDiagramFamily ((F.bumpTriple n hw).pair 0 2 (by decide)) V where
  isSmoothEmbedding := h.isSmoothEmbedding
  disjoint := h.disjoint
  w_notMem _ := h.notMem 1 one_lt_two
  component _ hp := ⟨(0 : Fin 1), h.isPreconnected.subset_connectedComponentIn hp subset_rfl
    (h.notMem 1 one_lt_two), fun _ _ => Subsingleton.elim (α := Fin 1) _ _⟩

/-- The triple of the lower circles, the third family and the cores. -/
abbrev triple [Nonempty S] (h : IsThirdFamily F n V)
    (hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪
      circleSet F.core) : MultiDiagram 3 :=
  moveTriple (isDiagramFamily_lower ((F.bumpTriple n hw).pair 0 2 (by decide))) h.isDiagramFamily
    (isDiagramFamily_upper ((F.bumpTriple n hw).pair 0 2 (by decide))) h.crosses_lower
    h.crosses_core ((F.bumpTriple n hw).pair 0 2 (by decide)).crosses h.inter_eq

variable {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
  (hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det)

/-- The family is carried along. -/
theorem transport (h : IsThirdFamily F n V) :
    IsThirdFamily (F.transport φ hφ) n fun i => φ ∘ V i where
  isSmoothEmbedding i := (h.isSmoothEmbedding i).diffeomorph_comp φ
  disjoint i j hij := by
    simp only [onFun, comp_apply, range_comp]
    exact (disjoint_image_iff φ.injective).2 (h.disjoint hij)
  isPreconnected := by
    rw [HS.circleSet_diffeomorph_comp, ← image_compl_eq (f := ⇑φ) φ.bijective]
    exact h.isPreconnected.image _ φ.continuous.continuousOn
  notMem j hj hm := by
    rw [HS.circleSet_diffeomorph_comp] at hm
    exact h.notMem j hj ((Injective.mem_set_image (f := ⇑φ) φ.injective).1 hm)
  crosses_lower := MOV.crosses_comp φ (fun i => (F.lower_isSmoothEmbedding i).contMDiff)
    (fun i => (h.isSmoothEmbedding i).contMDiff) h.crosses_lower
  crosses_core := MOV.crosses_comp φ (fun i => (h.isSmoothEmbedding i).contMDiff)
    (fun i => (F.isSmoothEmbedding_core i).contMDiff) h.crosses_core
  inter_eq := by
    have e : circleSet (F.transport φ hφ).core = φ '' circleSet F.core :=
      HS.circleSet_diffeomorph_comp φ F.core
    have e' : circleSet (F.transport φ hφ).lower = φ '' circleSet F.lower :=
      HS.circleSet_diffeomorph_comp φ F.lower
    rw [e, e', HS.circleSet_diffeomorph_comp, ← image_inter (f := ⇑φ) φ.injective,
      ← image_inter (f := ⇑φ) φ.injective, h.inter_eq, image_empty]

end IsThirdFamily

/-- The triangles of the families `a`, `b`, `c` that miss `w` and have no negative multiplicities
lead from the points of `G` to the point `v₀` only. -/
def LeadsOnlyTo {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
    (a b c : Fin d → Circle → S) (w : S) (G : Set (SymmetricProductSpace S d))
    (v₀ : SymmetricProductSpace S d) : Prop :=
  ∀ (x y v : SymmetricProductSpace S d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v),
    x ∈ G → x ∈ torus (range ∘ a) ∩ torus (range ∘ b) → y ∈ torus (range ∘ b) ∩ torus (range ∘ c) →
    v ∈ torus (range ∘ a) ∩ torus (range ∘ c) → IsTriangleMultiplicity w ψ 0 →
    (∀ q ∉ circleSet a ∪ circleSet b ∪ circleSet c, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k) →
    v = v₀

end FurtherProofs.ContactClass

end

/-
The vertical lines of the proofs are the identity diagrams of the skein category of a surface.
-/
import Canon.Lemmas.Links2.Proofs.SkeinCategory.Match
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.HeightPath
import Canon.Published2.SkeinCategory.IdentityDiagram

/-!
# Vertical lines and identity diagrams

Over a family of framed, coloured and directed points of a surface the proofs draw the graph of the
vertical lines. It is the official identity diagram of the boundary with these points.

## Main definitions

* `Published2.Links.SkeinCategory.PointsMatch.equiv`: the points of a family are those of the
  boundary.
* `Published2.Links.SkeinCategory.linesMatch`: the diagram of vertical lines is the identity
  diagram.

## Main results

* `Published2.Links.SkeinCategory.exists_linesMatch`: the graphs of vertical lines.
-/

universe v u

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinCategory

open Canon (SkeinObject SkeinDiagram)
open Canon.Skein
open RibbonGraphB (SurfaceBoundary IsOrientedAtlas det3 dirParam)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}

section Points

variable {V : Type*} {X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U V}
  (h : PointsMatch X A)

/-- The points of a family are those of the boundary that it is. -/
def PointsMatch.equiv : Fin X.size ≃ A.pts :=
  Equiv.ofBijective (fun i => ⟨(h.exists_mem i).choose, (h.exists_mem i).choose_spec.1⟩)
    ⟨fun i j e => X.injective_proj (by
      have hi := (h.exists_mem i).choose_spec.2.proj_eq
      have hj := (h.exists_mem j).choose_spec.2.proj_eq
      exact hi.symm.trans ((congrArg (fun a : A.pts => a.1.1.proj) e).trans hj)),
    fun a => by
      obtain ⟨i, hi⟩ := h.exists_index a.1 a.2
      exact ⟨i, Subtype.ext (A.position_injective _ (h.exists_mem i).choose_spec.1 _ a.2
        ((h.exists_mem i).choose_spec.2.proj_eq.trans hi.proj_eq.symm))⟩⟩

/-- A point of a family is the point of the boundary that corresponds to it. -/
theorem PointsMatch.isSamePoint (i : Fin X.size) : IsSamePoint X i (h.equiv i).1 :=
  (h.exists_mem i).choose_spec.2

end Points

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- **The vertical lines of the proofs are the official identity diagram**: when the family `X` of
framed, coloured and directed points is the boundary `A`, the diagram of the vertical lines over the
points of `X` is the identity diagram of `A`. -/
def linesMatch {X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U V}
    (h : PointsMatch X A) :
    SurfaceMatch (SkeinDiagram.lines X) (Published2.SkeinCategory.identityDiagram A) where
  ribbon := (Equiv.emptySum (Fin 0) (Fin X.size)).trans (h.equiv.trans A.enum.symm)
  coupon := Equiv.refl (Fin 0)
  annular_eq e := by
    rcases e with i | i
    exacts [i.elim0, rfl]
  colour_eq e := by
    rcases e with i | i
    · exact i.elim0
    · exact (congrArg (fun a : A.pts => a.1.2.1) (A.enum.apply_symm_apply (h.equiv i))).trans
        (h.isSamePoint i).colour_eq
  strand_eq e t _ := by
    rcases e with i | i
    · exact i.elim0
    · change ((A.enum (A.enum.symm (h.equiv i))).1.1.proj,
          dirParam (A.enum (A.enum.symm (h.equiv i))).1.2.2 t) = ((X.point i).proj,
            (if X.upward i then (0 : ℝ) else 1) + (if X.upward i then (1 : ℝ) else -1) * t)
      rw [Equiv.apply_symm_apply, (h.isSamePoint i).proj_eq, (h.isSamePoint i).upward_eq]
      cases X.upward i <;> simp [dirParam, sub_eq_add_neg]
  framing_pos e t ht := by
    rcases e with i | i
    · exact i.elim0
    · have hv : (SkeinDiagram.lines X).graph.velocity (.inr i) t =
          ((0, if X.upward i then 1 else -1) : (ℝ × ℝ) × ℝ) :=
        VerticalSegment.segment_velocity (X.point i) _ _ ht
      rw [hv]
      change 0 < det3 _ _ (((A.enum (A.enum.symm (h.equiv i))).1.1.snd : ℝ × ℝ).1,
        ((A.enum (A.enum.symm (h.equiv i))).1.1.snd : ℝ × ℝ).2, 0)
      rw [Equiv.apply_symm_apply]
      exact (h.isSamePoint i).framing_pos
  arrow_eq c := Fin.elim0 c
  isSameCoupon c := Fin.elim0 c

/-- **The graphs of vertical lines of the proofs draw the official identity diagrams**: the graph of
the vertical lines over distinct framed, coloured and directed points of a surface is that of a
diagram which is the identity diagram of the boundary with these points. -/
theorem exists_linesMatch {n : ℕ} {p : Fin n → TangentBundle 𝓘(ℝ, ℝ × ℝ) M}
    {hp : Function.Injective fun i => (p i).proj} {hf : ∀ i, ((p i).2 : ℝ × ℝ) ≠ 0} {c : Fin n → V}
    {d : Fin n → Bool} {A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U V}
    (h : PointsMatch ⟨n, p, hp, hf, c, d⟩ A) :
    ∃ T : SkeinDiagram ⟨n, p, hp, hf, c, d⟩ ⟨n, p, hp, hf, c, d⟩,
      T.graph = VerticalSegment.lines p hp hf c d ∧
        Nonempty (SurfaceMatch T (Published2.SkeinCategory.identityDiagram A)) :=
  ⟨SkeinDiagram.lines _, rfl, ⟨linesMatch h⟩⟩

end Published2.Links.SkeinCategory

end

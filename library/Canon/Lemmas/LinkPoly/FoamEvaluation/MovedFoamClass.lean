/-
Moved foams have one class in the state space of their web.
-/
import Canon.LinkPoly.FoamEvaluation.StateSpace
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackAssoc
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRenamed
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading

/-!
# Moved foams have one class

A foam into a web may be given by other names of its triangles and other places of its vertices,
those in the plane of the web staying where they are, as happens under an ambient isotopy that
fixes the boundary.  Then it pairs with every foam out of the web as before, so its class in the
state space is the same: the state space sees only foams up to such moves.

* `GlFoam.FoamBetween.evaluation_stack_moved`: a moved lower foam gives stacks the same value.
* `GlFoam.StateSpace.foamClass_moved`: moved foams have the same class.
-/

namespace GlFoam

open Triangulation

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {F F' : FoamBetween Γ₀ Γ₁}

namespace FoamBetween

/-- The move of a stack by a move of its lower part. -/
noncomputable def lowerMove (φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if p.2 < 1 / 2 then lowerHalf (φ (p.1, 2 * p.2)) else p

/-- If a relabelling of the lower foam keeps the upper plane pointwise and sends nothing below it
into it, then stacks with a foam above have the same evaluation. -/
theorem evaluation_stack_moved (G : FoamBetween Γ₁ Γ₂) (e : F.toFoam.Relabelling F'.toFoam)
    (hfix : ∀ v ∈ points F.vertex, v.2 = 1 → e.point v = v)
    (hlow : ∀ v ∈ points F.vertex, v.2 < 1 → (e.point v).2 < 1) (N : ℕ)
    (hnum : ∀ c, F'.numerator (e.colouringEquiv N c) = F.numerator c) :
    (F'.stack G).evaluation N = (F.stack G).evaluation N := by
  have mem : ∀ t k, F.vertex t k ∈ points F.vertex := fun t k =>
    Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩
  have low : ∀ v ∈ points F.vertex, lowerMove e.point (lowerHalf v) = lowerHalf (e.point v) := by
    intro v hv
    by_cases h : v.2 < 1
    · have h' : (lowerHalf v).2 < 1 / 2 := by show v.2 / 2 < 1 / 2; linarith
      rw [lowerMove, if_pos h']
      congr 2
      show (v.1, 2 * (v.2 / 2)) = v
      exact Prod.ext rfl (by show 2 * (v.2 / 2) = v.2; ring)
    · have h' : ¬ (lowerHalf v).2 < 1 / 2 := by show ¬ v.2 / 2 < 1 / 2; linarith
      rw [lowerMove, if_neg h', hfix v hv (le_antisymm (F.mem_slab v hv).2 (not_lt.1 h))]
  have up : ∀ w ∈ points G.vertex, lowerMove e.point (upperHalf w) = upperHalf w := by
    intro w hw
    have h' : ¬ (upperHalf w).2 < 1 / 2 := by
      show ¬ (w.2 + 1) / 2 < 1 / 2
      linarith [(G.mem_slab w hw).1]
    exact if_neg h'
  have hmem' : ∀ v ∈ points F.vertex, e.point v ∈ points F'.vertex := by
    intro v hv
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image.2 ⟨(e.tri t, k + e.shift t), Finset.mem_univ _, e.vertex_eq t k⟩
  let R : (F.stack G).toFoam.Relabelling (F'.stack G).toFoam :=
    { tri := appendEquiv e.tri (Equiv.refl _)
      point := lowerMove e.point
      shift := Fin.append e.shift fun _ => 0
      injOn := by
        intro x hx y hy hxy
        have cls : ∀ x ∈ points (F.stackVertex G), (∃ v ∈ points F.vertex, x = lowerHalf v) ∨
            ∃ w ∈ points G.vertex, x = upperHalf w := by
          intro x hx
          obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hx
          induction t using Fin.addCases with
          | left t => exact Or.inl ⟨_, mem t k, by simp [stackVertex]⟩
          | right t =>
            exact Or.inr ⟨_, Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩,
              by simp [stackVertex]⟩
        have lu : ∀ v ∈ points F.vertex, ∀ w ∈ points G.vertex,
            lowerHalf (e.point v) = upperHalf w → lowerHalf v = upperHalf w := by
          intro v hv w hw h
          have h2 : (e.point v).2 / 2 = (w.2 + 1) / 2 := congrArg Prod.snd h
          have h1 := (F'.mem_slab _ (hmem' v hv)).2
          have h0 := (G.mem_slab w hw).1
          have hv1 : v.2 = 1 := by
            refine le_antisymm (F.mem_slab v hv).2 (not_lt.1 fun hlt => ?_)
            linarith [hlow v hv hlt]
          rwa [hfix v hv hv1] at h
        rcases cls x hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
          rcases cls y hy with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · rw [low v hv, low w hw] at hxy
          have h2 : (e.point v).2 / 2 = (e.point w).2 / 2 := congrArg Prod.snd hxy
          have h1 : (e.point v).1 = (e.point w).1 := (congrArg Prod.fst hxy :)
          rw [e.injOn hv hw (Prod.ext h1 (by linarith))]
        · rw [low v hv, up w hw] at hxy
          exact lu v hv w hw hxy
        · rw [up v hv, low w hw] at hxy
          exact (lu w hw v hv hxy.symm).symm
        · rwa [up v hv, up w hw] at hxy
      vertex_eq := fun t k => by
        show F'.stackVertex G _ _ = lowerMove e.point (F.stackVertex G t k)
        induction t using Fin.addCases with
        | left t =>
          erw [appendEquiv_castAdd]
          simp [stackVertex, e.vertex_eq, low _ (mem t k)]
        | right t =>
          erw [appendEquiv_natAdd]
          simp [stackVertex, up _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩)]
      next_eq := by
        rintro ⟨t, k⟩
        show F'.stackNext G _ = _
        rw [show (F.stack G).prev = F.stackNext G from rfl]
        induction t using Fin.addCases with
        | left t =>
          erw [appendEquiv_castAdd, F.stackNext_lowerSide G (t, k), appendEquiv_castAdd]
          simp [stackNext, e.next_eq (t, k)]
          rfl
        | right t =>
          erw [appendEquiv_natAdd, F.stackNext_upperSide G (t, k), appendEquiv_natAdd]
          simp [stackNext]
          rfl
      thickness_eq := fun t => by
        show F'.stackLabel G _ = F.stackLabel G t
        induction t using Fin.addCases with
        | left t =>
          erw [appendEquiv_castAdd]
          simpa [stackLabel] using e.thickness_eq t
        | right t =>
          erw [appendEquiv_natAdd]
          simp [stackLabel] }
  refine R.evaluation_eq_of_numerator N fun c => ?_
  have hl : F'.lowerColouring G (R.colouringEquiv N c) =
      e.colouringEquiv N (F.lowerColouring G c) := by
    refine Colouring.ext_pigments fun t => ?_
    obtain ⟨t, rfl⟩ := e.tri.surjective t
    rw [Foam.Relabelling.pigments_colouringEquiv]
    have h := R.pigments_colouringEquiv c (Fin.castAdd _ t)
    erw [appendEquiv_castAdd] at h
    exact h
  have hu : F'.upperColouring G (R.colouringEquiv N c) = F.upperColouring G c := by
    refine Colouring.ext_pigments fun t => ?_
    have h := R.pigments_colouringEquiv c (Fin.natAdd _ t)
    erw [appendEquiv_natAdd] at h
    exact h
  rw [numerator_stack, numerator_stack, hl, hu, hnum]

end FoamBetween

namespace StateSpace

variable {Γ : PlaneWeb} (N : ℕ) (k : Type) [CommRing k]

/-- **Moved foams have the same class**: if `F'` is `F` with other names of triangles and other
places of vertices, the plane of the web fixed and nothing else moved into it, the decorations
giving the same products, their classes in the state space agree. -/
theorem foamClass_moved {F F' : FoamBetween PlaneWeb.empty Γ}
    (e : F.toFoam.Relabelling F'.toFoam)
    (hfix : ∀ v ∈ points F.vertex, v.2 = 1 → e.point v = v)
    (hlow : ∀ v ∈ points F.vertex, v.2 < 1 → (e.point v).2 < 1)
    (hnum : ∀ c, F'.numerator (e.colouringEquiv N c) = F.numerator c) :
    foamClass N k F' = foamClass N k F := by
  refine sub_eq_zero.1 (eq_zero_of_pairingWith N k fun G => ?_)
  rw [map_sub, sub_eq_zero, pairingWith_foamClass, pairingWith_foamClass]
  refine ((F'.stack G).toDecoratedFoam.polynomialValue_eq_sum {()}
    (fun _ => (F.stack G).toDecoratedFoam) (F'.isClosed_stack G) (fun _ => F.isClosed_stack G)
    ?_ k).trans (Finset.sum_singleton _ _)
  rw [Finset.sum_singleton]
  exact FoamBetween.evaluation_stack_moved G e hfix hlow N hnum

end StateSpace

end GlFoam

/-
The product in the framed skein algebra of a link above another one.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.Skein.StackUnion
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# The product of a link above another one

## Main results

* `Goldman.mul_mk_of_above`: in the framed skein algebra of a thickened surface, the product of
  the classes of two links, the first of which lies above the second, is the class of their
  union.
-/

open Set Function Module Real
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

open Skein Homfly

section Above

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]
  {o : Manifold.Orientation J F} {R : Type*} [CommRing R] {a z δ : R}

open Skein.Height in
/-- The product of a link lying above another one is their union. -/
theorem mul_mk_of_above {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ} {b' : Fin n' → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b')
    (hd : ∀ p ∈ bandSet b, ∀ q ∈ bandSet b', p.1 = q.1 → q.2 < p.2)
    (hu : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (Fin.append b b')) :
    FramedSkein.mk (thickenedOrientation o) a z δ b hb *
        FramedSkein.mk (thickenedOrientation o) a z δ b' hb' =
      FramedSkein.mk (thickenedOrientation o) a z δ (Fin.append b b') hu := by
  refine (FramedSkeinAlgebra.mul_mk o a z δ b hb b' hb').trans (FramedSkein.mk_congr _ a z δ ?_)
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u => Fin.append (fun i p => ((b i p).1, unitUp u (b i p).2))
      fun i p => ((b' i p).1, unitDown u (b' i p).2), Equiv.refl _, fun _ => 1,
      contMDiff_append_family (G := fun u i p => ((b i p).1, unitUp u (b i p).2))
        (G' := fun u i p => ((b' i p).1, unitDown u (b' i p).2))
        (fun i => contMDiff_family_vector contDiff_unitUp (Skein.contMDiff_const_family (hb.1 i)))
        fun i => contMDiff_family_vector contDiff_unitDown
          (Skein.contMDiff_const_family (hb'.1 i)),
      fun u _ => (hb.prodMap_id (contDiff_mix_apply contDiff_up contDiff_id u)
        (deriv_unitUp_pos u)).append (hb'.prodMap_id
          (contDiff_mix_apply contDiff_down contDiff_id u) (deriv_unitDown_pos u)) ?_,
      fun _ => abs_one, ?_, fun i s t => ?_⟩)
  · rw [Set.disjoint_left]
    rintro x ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', he⟩
    exact (unitDown_lt_unitUp u (hd _ (mem_bandSet b i ht) _ (mem_bandSet b' j ht')
      (Prod.ext_iff.1 he).1.symm)).ne (Prod.ext_iff.1 he).2
  · funext i p
    induction i using Fin.addCases <;> simp [unitUp_zero, unitDown_zero]
  · induction i using Fin.addCases <;> simp [unitUp_one, unitDown_one]

end Above

end Goldman

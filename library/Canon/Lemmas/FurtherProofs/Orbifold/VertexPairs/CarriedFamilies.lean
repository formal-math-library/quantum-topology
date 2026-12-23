/-
Smooth families of sections over orbifolds which are carried along identifications.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.LineTerm
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CarriedSections

/-!
# Families of sections which are carried along identifications

A smooth family of sections with a parameter in a real vector space with coordinates is a smooth
family of sections over the cylinder with one parameter less.  So by induction smooth families are
carried along identifications to smooth families.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.isSmoothFamily_carrySection`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsIdentification

/-- **Smooth families** are carried to smooth families. -/
theorem isSmoothFamily_carrySection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
    [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
    {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    {i : OpenPartialHomeomorph X X'} {C : Set X} {d : ℕ} {f : (Fin d → ℝ) → X → V}
    (h : F.IsIdentification F' i) (hf : F.IsSmoothFamily univ f) (hC : IsClosed (i '' C))
    (hCi : C ⊆ i.source) (h0 : ∀ c, ∀ x ∉ C, f c x = 0) :
    F'.IsSmoothFamily univ fun c => carrySection i (f c) := by
  match d, f, hf, h0 with
  | 0, f, hf, h0 =>
    exact (h.isSmooth_carrySection (hf.isSmooth (mem_univ 0)) hC hCi (h0 0)).isSmoothFamily.congr
      fun c _ _ => by rw [Subsingleton.elim c 0]
  | d + 1, f, hf, h0 =>
    have h1 : ContDiff ℝ ∞ fun z : (Fin d → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (d + 1) → ℝ) :=
      contDiff_pi.2 (Fin.cases contDiff_snd fun k => (contDiff_apply ℝ ℝ k).comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun c : Fin (d + 1) → ℝ => ((Fin.tail c : Fin d → ℝ), c 0) :=
      (contDiff_pi.2 fun k : Fin d => contDiff_apply ℝ ℝ k.succ).prodMk (contDiff_apply ℝ ℝ 0)
    have h3 : (OpenPartialHomeomorph.refl ℝ).prod i '' univ ×ˢ C = univ ×ˢ (i '' C) :=
      (prodMap_image_prod id i univ C).trans (by rw [image_id])
    have h4 := h.cylinder.isSmoothFamily_carrySection (C := univ ×ˢ C)
      (f := fun (c : Fin d → ℝ) p => f (Fin.cons p.1 c) p.2)
      (isSmoothFamily_cylinder_iff.2 (hf.comp_param h1.contDiffOn (mapsTo_univ _ _)))
      (h3 ▸ isClosed_univ.prod hC) (prod_mono (subset_univ _) hCi)
      fun c p hp => h0 _ _ fun hp' => hp ⟨mem_univ _, hp'⟩
    refine ((isSmoothFamily_cylinder_iff.1 h4).comp_param h2.contDiffOn (mapsTo_univ _ _)).congr
      fun c _ y => ?_
    rw [carrySection_prod]
    exact congrArg (fun c => carrySection i (f c) y) (Fin.cons_self_tail c).symm

end FurtherProofs.Orbifold.MetricBundle.IsIdentification

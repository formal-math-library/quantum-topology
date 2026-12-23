/-
Families of sections over closed and open parts of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Part
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.LineTerm

/-!
# Families of sections over closed and open parts

A smooth family of sections with finitely many real parameters is a section over a cylinder whose
slices are cylinders.  So smooth families over a closed and open part of an orbifold are extended by
zero to smooth families, and smooth families over the orbifold restrict to smooth families.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmoothFamily_succ_iff`: one parameter is the time of a
  cylinder.
* `FurtherProofs.Orbifold.MetricBundle.IsClopenPart.isSmoothFamily_comp`,
  `FurtherProofs.Orbifold.MetricBundle.IsClopenPart.isSmoothFamily_extend`: restrictions and
  extensions of smooth families.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

/-- The first of the parameters of a smooth family may be the time of a cylinder. -/
theorem isSmoothFamily_succ_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {d : ℕ}
    {f : (Fin (d + 1) → ℝ) → X → V} : F.IsSmoothFamily univ f ↔
      F.cylinder.IsSmoothFamily univ fun (c : Fin d → ℝ) (p : ℝ × X) => f (Fin.cons p.1 c) p.2 := by
  have h1 : ContDiff ℝ ∞ fun z : (Fin d → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (d + 1) → ℝ) :=
    contDiff_pi.2 <| Fin.cases contDiff_snd fun i => (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun c : Fin (d + 1) → ℝ => ((fun i => c i.succ : Fin d → ℝ), c 0) :=
    (contDiff_pi.2 fun i : Fin d => contDiff_apply ℝ ℝ i.succ).prodMk
      (contDiff_apply ℝ ℝ (0 : Fin (d + 1)))
  refine ⟨fun hf => isSmoothFamily_cylinder_iff.2 (hf.comp_param h1.contDiffOn fun _ _ =>
    mem_univ _), fun hf => ?_⟩
  exact ((isSmoothFamily_cylinder_iff.1 hf).comp_param h2.contDiffOn fun _ _ => mem_univ _).congr
    fun c _ y => congrArg (fun c => f c y) (Fin.cons_self_tail c).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
  {j : OpenPartialHomeomorph X' X} {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {G : MetricBundle T' V} {d : ℕ}

/-- **The restriction of a smooth family.** -/
theorem IsClopenPart.isSmoothFamily_comp (h : F.IsClopenPart G j) {f : (Fin d → ℝ) → X → V}
    (hf : F.IsSmoothFamily univ f) : G.IsSmoothFamily univ fun c => f c ∘ j := by
  induction d generalizing E H X E' H' X' n with
  | zero =>
    exact (h.isSmooth_comp (hf.isSmooth (mem_univ 0))).isSmoothFamily.congr fun c _ _ => by
      rw [Subsingleton.elim c 0]
  | succ d ih => exact isSmoothFamily_succ_iff.2 (ih h.cylinder (isSmoothFamily_succ_iff.1 hf))

/-- **Extensions by zero** of smooth families are smooth. -/
theorem IsClopenPart.isSmoothFamily_extend (h : F.IsClopenPart G j) {f : (Fin d → ℝ) → X' → V}
    (hf : G.IsSmoothFamily univ f) :
    F.IsSmoothFamily univ fun c => Function.extend j (f c) 0 := by
  induction d generalizing E H X E' H' X' n with
  | zero =>
    exact (h.isSmooth_extend (hf.isSmooth (mem_univ 0))).isSmoothFamily.congr fun c _ _ => by
      rw [Subsingleton.elim c 0]
  | succ d ih =>
    refine isSmoothFamily_succ_iff.2 ((ih h.cylinder (isSmoothFamily_succ_iff.1 hf)).congr
      fun c _ p => ?_)
    exact (IsWindow.extend_prodMap h.injective (fun q : ℝ × X' => f (Fin.cons q.1 c) q.2) p).symm

end FurtherProofs.Orbifold.MetricBundle

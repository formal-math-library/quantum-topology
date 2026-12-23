/-
The index of a class of a stabilised triple from those of its parts.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.SumData

/-!
# The index of a sum

If the domain of a class of a stabilised triple is, on the two pieces of the sewn surface and up to
constants, that of a class of the triple and that of a class of the torus, at the same angles, then
its index is the sum of the two indices, with twice what the constants and the value at the neck
make.  The terms of the formula for the index live on the circles and at the zeros of a section.

## Main results

* `FurtherProofs.NeckTriangles.IsSumData.curveValue_model`: the terms on the circles.
* `FurtherProofs.NeckTriangles.IsSumData.index_eq`: the index.
-/

open Set Metric Manifold3 FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Stab FloerTheory.AbsoluteGrading HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.NeckTriangles

/-- Pushes of the marked points are off all circles. -/
theorem IsDiagramData.push_notMem {D : MultiDiagram 3} {m : Fin D.k} {I : IndexData D.Surface}
    (h : IsDiagramData D m I) {p : D.Surface} (hp : p ∈ crossingPoints D m) {t : ℝ}
    (ht : t = I.time ∨ t = -I.time) : I.push t p ∉ circleUnion D := fun hm => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  have h0 := h.index.ne_zero
  have ht0 : t ≠ 0 := by
    rcases ht with rfl | rfl
    exacts [h0, neg_ne_zero.2 h0]
  have hts : |t| ≤ |I.time| := by
    rcases ht with rfl | rfl
    exacts [le_rfl, (abs_neg _).le]
  exact (h.system i).points.symm.ne h.index.push.apply_zero ht0 hts hi hp rfl

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}
  {δ : Fin 3 → Circle → AngleTorus} {hδ : IsTorusSystem δ} {m : Fin D.k}
  {I : IndexData D.Surface} {J : IndexData AngleTorus} {I' : IndexData (ModelSurface c)}
  {i₀ i₁ i₂ : Fin 3} {O : TriangleAngles D.d} {H : TriangleAngles 1}

/-- **The terms on the circles** of the sum are those on the old circles and those on the circles
of the torus. -/
theorem IsSumData.curveValue_model (h : IsSumData hc hdis hδ m I J I')
    (hO : HasCornersIn (crossingPoints D m) (D.curve i₀) (D.curve i₁) (D.curve i₂) O)
    (hH : HasCornersIn (crossingPoints (torusMultiDiagram (by norm_num : 2 ≤ 3) hδ) 0)
      (fun _ => δ i₀) (fun _ => δ i₁) (fun _ => δ i₂) H) (g : ModelSurface c → ℤ) :
    curveValue I' ((modelMultiDiagram D c hc hdis hδ).curve i₀)
        ((modelMultiDiagram D c hc hdis hδ).curve i₁)
        ((modelMultiDiagram D c hc hdis hδ).curve i₂) g (O.snoc H) =
      curveValue I (D.curve i₀) (D.curve i₁) (D.curve i₂) (g ∘ oldMap c) O +
        curveValue J (fun _ : Fin 1 => δ i₀) (fun _ => δ i₁) (fun _ => δ i₂) (g ∘ newMap c) H := by
  have hold : ∀ i, circleSet (D.curve i) ⊆ circleUnion D := fun i =>
    subset_iUnion (fun i => ⋃ k, range (D.curve i k)) i
  have hnew : ∀ i, circleSet (fun _ : Fin 1 => δ i) ⊆ ⋃ i, range (δ i) := fun i =>
    iUnion_subset fun _ => subset_iUnion (fun i => range (δ i)) i
  rw [← h.embedOld.curveValue_comp h.old.index (h.old.system i₀) (h.old.system i₁)
      (h.old.system i₂) (hold i₀) (hold i₁) (hold i₂) hO g,
    ← h.embedNew.curveValue_comp h.torus.index (h.torus.system i₀) (h.torus.system i₁)
      (h.torus.system i₂) (hnew i₀) (hnew i₁) (hnew i₂) hH g]
  have hcold : ∀ i k, Continuous (oldMap c ∘ D.curve i k) := fun i k =>
    (oldMap c).continuousOn.comp_continuous ((D.isCurveFamily_curve i).continuous k)
      fun t => h.embedOld.subset (hold i (mem_iUnion.2 ⟨k, mem_range_self t⟩))
  have hcnew : ∀ i, Continuous (newMap c ∘ δ i) := fun i =>
    (newMap c).continuousOn.comp_continuous ((h.torus.system i).family.continuous 0)
      fun t => h.embedNew.subset (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have hp : circleSet (fun k => oldMap c ∘ D.curve i₀ k) ∪
      circleSet (fun k => oldMap c ∘ D.curve i₁ k) ∪ circleSet (fun k => oldMap c ∘ D.curve i₂ k) ⊆
        oldMap c '' circleUnion D := by
    refine union_subset (union_subset ?_ ?_) ?_ <;>
      exact iUnion_subset fun k => range_subset_iff.2 fun t =>
        ⟨_, hold _ (mem_iUnion.2 ⟨k, mem_range_self t⟩), rfl⟩
  have hq : range (newMap c ∘ δ i₀) ∪ range (newMap c ∘ δ i₁) ∪ range (newMap c ∘ δ i₂) ⊆
      newMap c '' ⋃ i, range (δ i) := by
    refine union_subset (union_subset ?_ ?_) ?_ <;>
      exact range_subset_iff.2 fun t => ⟨_, mem_iUnion.2 ⟨_, mem_range_self t⟩, rfl⟩
  have h0 := h.sum.index.push.apply_zero
  have hne := h.sum.index.ne_zero
  have hdisj : Disjoint (oldMap c '' circleUnion D) (newMap c '' ⋃ i, range (δ i)) :=
    disjoint_left.2 (forall_mem_image.2 fun p hp => oldMap_notMem_newMap_image c
      (h.embedOld.subset hp) (disjoint_right.2 fun y hy => by
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
        exact hδ.notMem i t) hc)
  have hφ : Continuous (I'.push I'.time) := h.sum.index.push.continuous.comp
    (Continuous.prodMk continuous_const continuous_id)
  exact curveValue_snoc (S := ModelSurface c) I' hφ (hcold i₀) (hcold i₁) (hcold i₂) (hcnew i₀)
    (hcnew i₁) (hcnew i₂) (hdisj.mono hp hq) (fun p hp' q hq' =>
      ⟨h.apart.ne h0 hne le_rfl (hp hp') (hq hq'), h.apart.symm.ne h0 hne le_rfl (hq hq') (hp hp')⟩)
    g O H

/-- **The index of a sum.** -/
theorem IsSumData.index_eq (h : IsSumData hc hdis hδ m I J I')
    (hO : HasCornersIn (crossingPoints D m) (D.curve i₀) (D.curve i₁) (D.curve i₂) O)
    (hH : HasCornersIn (crossingPoints (torusMultiDiagram (by norm_num : 2 ≤ 3) hδ) 0)
      (fun _ => δ i₀) (fun _ => δ i₁) (fun _ => δ i₂) H)
    {f : D.Surface → ℤ} {f₂ : AngleTorus → ℤ} {g : ModelSurface c → ℤ} {κ κ₂ μ μ₂ μ' : ℤ}
    (hfc : ∀ p ∈ (c.coord 0).source, f p = f (c.point 0))
    (hf : ∀ p ∈ (oldMap c).source, p ∉ circleUnion D → g (oldMap c p) = f p + κ)
    (hf₂ : ∀ y ∈ (newMap c).source, y ∉ ⋃ i, range (δ i) → g (newMap c y) = f₂ y + κ₂)
    (e : ((4 * μ : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((∑ q ∈ I.zeros, I.sign q * f q : ℤ) : ℂ) * (2 * π * Complex.I) +
        curveValue I (D.curve i₀) (D.curve i₁) (D.curve i₂) f O)
    (e₂ : ((4 * μ₂ : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((∑ q ∈ J.zeros, J.sign q * f₂ q : ℤ) : ℂ) * (2 * π * Complex.I) +
        curveValue J (fun _ : Fin 1 => δ i₀) (fun _ => δ i₁) (fun _ => δ i₂) f₂ H)
    (e' : ((4 * μ' : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((∑ q ∈ I'.zeros, I'.sign q * g q : ℤ) : ℂ) * (2 * π * Complex.I) +
        curveValue I' ((modelMultiDiagram D c hc hdis hδ).curve i₀)
          ((modelMultiDiagram D c hc hdis hδ).curve i₁)
          ((modelMultiDiagram D c hc hdis hδ).curve i₂) g (O.snoc H)) :
    μ' = μ + μ₂ + 2 * κ₂ - 2 * f (c.point 0) := by
  have hU : ∀ k, D.curve i₀ k (Circle.exp (O.startA k)) ∈ circleUnion D := fun k =>
    mem_iUnion₂.2 ⟨i₀, k, mem_range_self _⟩
  have hN : ∀ k, δ i₀ (Circle.exp (H.startA k)) ∈ ⋃ i, range (δ i) := fun k =>
    mem_iUnion.2 ⟨i₀, mem_range_self _⟩
  have habs : ∀ {t s : ℝ}, t = s ∨ t = -s → |t| = |s| := fun h => by
    rcases h with rfl | rfl
    exacts [rfl, abs_neg _]
  have v₁ := curveValue_add_const (I := I) (a := D.curve i₀) (b := D.curve i₁) (c := D.curve i₂)
    (f := g ∘ oldMap c) (g := f) (O := O) (κ := κ) fun k t ht =>
      hf _ (h.embedOld.push t (habs ht) _ (hU k)).1 (h.old.push_notMem (hO k).1.1 ht)
  have v₂ := curveValue_add_const (I := J) (a := fun _ : Fin 1 => δ i₀) (b := fun _ => δ i₁)
    (c := fun _ => δ i₂) (f := g ∘ newMap c) (g := f₂) (O := H) (κ := κ₂) fun k t ht =>
      hf₂ _ (h.embedNew.push t (habs ht) _ (hN k)).1 fun hm =>
        h.torus.push_notMem (hH k).1.1 ht (mem_iUnion.2 ((mem_iUnion.1 hm).imp fun i hi =>
          mem_iUnion.2 ⟨0, hi⟩))
  have eZ := h.sum_zeros (fun p => f p + κ) g (fun p hp => by rw [hfc p hp]) hf
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h.sum_sign] at eZ
  rw [h.curveValue_model hO hH, v₁, v₂, eZ] at e'
  rw [h.zeros_torus, Finset.sum_empty] at e₂
  have key : ((μ' : ℤ) : ℂ) * (4 * (2 * π * Complex.I)) =
      ((μ + μ₂ + 2 * κ₂ - 2 * f (c.point 0) : ℤ) : ℂ) * (4 * (2 * π * Complex.I)) := by
    push_cast at e e₂ e' ⊢
    linear_combination e' - e - e₂
  exact Int.cast_injective (α := ℂ)
    (mul_right_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) Complex.two_pi_I_ne_zero) key)

end FurtherProofs.NeckTriangles

end

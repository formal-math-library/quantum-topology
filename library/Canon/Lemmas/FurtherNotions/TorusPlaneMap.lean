/-
Embeddings of the surface of the torus circle, read on the plane.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.TorusParametrisation

/-!
# The surface of the torus circle and the plane

The surface of the torus circle is the plane modulo the lattice, so an embedding of it is read on
the plane.

## Main results

* `BorderedFloer.TorusSurface.exists_planeMap`: an embedding of the surface of the torus circle,
  read on the plane.
-/

open Set Topology BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness (torusCoord exists_torusCoord_eq)

namespace BorderedFloer.TorusSurface

/-- The surface of the torus circle is the torus. -/
theorem exists_homeomorph_torus :
    ∃ e : torusCircle.Surface ≃ₜ UnitAddCircle × UnitAddCircle,
      ∀ x : Metric.closedBall (0 : ℂ) 1, e (Surface.mk x) = torusMap x := by
  have hZ : ∀ p, torusCircle.partner p = p + 2 := by decide
  let f : torusCircle.Surface → UnitAddCircle × UnitAddCircle :=
    Quot.lift torusMap (torusMap_glued hZ)
  have hc : Continuous f := by
    have h := FloerTheory.BorderedUniqueness.continuous_torusCoord
    have h1 : Continuous fun z : ℂ => (squareCoord z).1 :=
      h.snd.neg.congr fun _ => neg_neg _
    have h2 : Continuous fun z : ℂ => (squareCoord z).2 :=
      h.fst.neg.congr fun _ => neg_neg _
    exact continuous_quot_lift _
      (((AddCircle.continuous_mk' 1).comp (h1.comp continuous_subtype_val)).prodMk
        ((AddCircle.continuous_mk' 1).comp (h2.comp continuous_subtype_val)))
  have hi : Function.Injective f := by
    intro a b
    induction a using Quot.ind with
    | mk x =>
      induction b using Quot.ind with
      | mk y => exact fun h => mk_eq_of_torusMap hZ h
  have hs : Function.Surjective f := by
    rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        obtain ⟨z, hz, i, j, h⟩ := exists_torusCoord_eq (-b, -a)
        refine ⟨Surface.mk ⟨z, mem_closedBall_zero_iff.2 hz⟩, ?_⟩
        simp only [torusCoord, Prod.mk_add_mk, Prod.mk.injEq] at h
        refine Prod.ext ?_ ?_
        · refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨j, ?_⟩
          simp only [zsmul_eq_mul, mul_one]
          linarith [h.2]
        · refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨i, ?_⟩
          simp only [zsmul_eq_mul, mul_one]
          linarith [h.1]
  have : CompactSpace torusCircle.Surface := Quot.compactSpace
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩), fun _ => rfl⟩

/-- **An embedding of the surface of the torus circle, read on the plane.**  It is a continuous map
of the plane with the same image, whose fibres are the translates of the lattice. -/
theorem exists_planeMap {Y : Type*} [TopologicalSpace Y] {ψ : torusCircle.Surface → Y}
    (hψ : IsEmbedding ψ) :
    ∃ φ : ℝ × ℝ → Y, Continuous φ ∧ range φ = range ψ ∧
      (∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))) ∧
      ∀ x : Metric.closedBall (0 : ℂ) 1, φ (torusCoord x) = ψ (Surface.mk x) := by
  obtain ⟨e, he⟩ := exists_homeomorph_torus
  refine ⟨fun p => ψ (e.symm (((-p.2 : ℝ) : UnitAddCircle), ((-p.1 : ℝ) : UnitAddCircle))),
    hψ.continuous.comp (e.symm.continuous.comp
      (((AddCircle.continuous_mk' 1).comp continuous_snd.neg).prodMk
        ((AddCircle.continuous_mk' 1).comp continuous_fst.neg))), ?_, fun x y => ?_, fun x => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => mem_range_self _)
      (range_subset_iff.2 fun a => ?_)
    obtain ⟨⟨u, v⟩, rfl⟩ := e.symm.surjective a
    induction u using QuotientAddGroup.induction_on with
    | H u =>
      induction v using QuotientAddGroup.induction_on with
      | H v => exact ⟨(-v, -u), by simp only [neg_neg]⟩
  · have key : ∀ a b : ℝ, ((-a : ℝ) : UnitAddCircle) = ((-b : ℝ) : UnitAddCircle) ↔
        ∃ m : ℤ, a = b + m := fun a b => by
      rw [QuotientAddGroup.eq_iff_sub_mem]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨-m, ?_⟩
        simp only [zsmul_eq_mul, mul_one] at hm
        push_cast
        linarith
      · rintro ⟨m, hm⟩
        refine ⟨-m, ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
        linarith
    rw [hψ.injective.eq_iff, e.symm.injective.eq_iff, Prod.mk.injEq, key, key]
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    exact ⟨fun ⟨⟨j, h⟩, ⟨i, h'⟩⟩ => ⟨i, j, h', h⟩, fun ⟨i, j, h', h⟩ => ⟨⟨j, h⟩, ⟨i, h'⟩⟩⟩
  · refine congrArg ψ (e.symm_apply_eq.2 ?_)
    rw [he, torusMap]
    simp only [torusCoord, neg_neg]

end BorderedFloer.TorusSurface

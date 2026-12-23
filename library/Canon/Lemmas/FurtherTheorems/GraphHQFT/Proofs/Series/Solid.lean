/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Cell
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.Roof
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.System

/-!
# The collar of the double of one slot is a solid torus

The pinched collar of the double of a segment with one slot has two annuli on its inner and two on
its outer end.  It is the solid torus over a triangle with these annuli on its boundary.

## Main results

* `FurtherTheorems.GraphHQFT.exists_collar_solid`: the collar is the solid torus over a triangle.
* `FurtherTheorems.GraphHQFT.IsSeries.exists_collar`: the collar in an embedded solid torus, for three
  annuli in place of one.
-/

open Set Function
open FieldTheoryResults.PinchCollar
open FieldTheoryResults.CutExterior (cellKind)
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {s : Segment n} (hs : s.size = 1) (j : Fin s.size)

theorem moved_cell (m : Fin 4) (e : Bool) (q : stdSimplex ℝ (Fin 3)) :
    (s.doublePattern w).moved (s.doubleTri w ((j, cellKind m), e) q) = ringHeight m q := by
  rw [s.moved_doubleTri]
  fin_cases m <;> simp [cellKind, Segment.cellCorner, ringHeight, ringWeight]

include hs in
theorem exists_cell_eq (x : s.DoublePoint) :
    ∃ e m q, s.doubleTri w ((j, cellKind m), e) q = x := by
  obtain ⟨i, q, rfl⟩ := (s.doublePattern w).surjective x
  obtain ⟨⟨⟨k, κ⟩, e⟩, rfl⟩ := s.doubleIndex.surjective i
  have : Subsingleton (Fin s.size) := by
    rw [hs]
    infer_instance
  obtain rfl := Subsingleton.elim k j
  exact ⟨e, cellKind.symm κ, q, by rw [cellKind.apply_symm_apply, s.doublePattern_tri]⟩

include hs in
/-- **The collar is the solid torus over a triangle.** -/
theorem exists_collar_solid : ∃ A : C((s.doublePattern w).Space, wedge × Circle), Bijective A ∧
    ∀ e m q,
      A ((s.doublePattern w).inner (s.doubleTri w ((j, cellKind m), e) q)) =
          wedgeBoundary (wedgeFace false e m q) ∧
        A ((s.doublePattern w).outer (s.doubleTri w ((j, cellKind m), e) q)) =
          wedgeBoundary (wedgeFace true e m q) := by
  obtain ⟨H, hH, h⟩ := exists_injective_of_faces (ι := Bool × Fin 4)
    (f := fun i => s.doubleTri w ((j, cellKind i.2), i.1))
    (g := fun i => wedgeFace false i.1 i.2) (fun x => by
      obtain ⟨e, m, q, hx⟩ := exists_cell_eq w hs j x
      exact ⟨(e, m), q, hx⟩) fun i i' q q' => by
        rw [doubleTri_eq_doubleTri_iff w s j hs, wedgeFace_eq_iff]
        simp
  have h : ∀ e m q, H (s.doubleTri w ((j, cellKind m), e) q) = wedgeFace false e m q :=
    fun e m q => h (e, m) q
  have him : ∀ x, ((H x).1 : ℂ).im = 0 := fun x => by
    obtain ⟨e, m, q, rfl⟩ := exists_cell_eq w hs j x
    rw [h]
    rfl
  have hre : ∀ x, 1 - |((H x).1 : ℂ).re| = (s.doublePattern w).moved x := fun x => by
    obtain ⟨e, m, q, rfl⟩ := exists_cell_eq w hs j x
    rw [h, moved_cell]
    exact (congrArg (1 - ·) (abs_wedgeSide_re false e (ring m q).2.2.2)).trans (sub_sub_cancel _ _)
  let A : C((s.doublePattern w).Space, wedge × Circle) :=
    { toFun z := (⟨⟨((H z.1.1).1 : ℂ).re, z.1.2⟩, z.2.1, (hre z.1.1).symm ▸ z.2.2⟩, (H z.1.1).2)
      continuous_toFun := by
        have hx : Continuous fun z : (s.doublePattern w).Space => H z.1.1 :=
          H.continuous.comp (continuous_fst.comp continuous_subtype_val)
        have hr := Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_fst.comp hx))
        exact (Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
          (hr.prodMk (continuous_snd.comp continuous_subtype_val))) _).prodMk
            (continuous_snd.comp hx) }
  refine ⟨A, ⟨fun z z' e => ?_, fun p => ?_⟩, fun e m q => ⟨?_, ?_⟩⟩
  · have e₁ : ((H z.1.1).1 : ℂ).re = ((H z'.1.1).1 : ℂ).re :=
      congrArg (fun p : wedge × Circle => (p.1 : ℂ).re) e
    have e₂ : (H z.1.1).2 = (H z'.1.1).2 := congrArg (fun p : wedge × Circle => p.2) e
    exact Subtype.ext (Prod.ext
      (hH (Prod.ext (Subtype.ext (Complex.ext e₁ ((him _).trans (him _).symm))) e₂))
      (congrArg (fun p : wedge × Circle => (p.1 : ℂ).im) e))
  · obtain ⟨⟨z, hz⟩, θ⟩ := p
    have hz₀ : 0 ≤ 1 - |z.re| := hz.1.trans hz.2
    obtain ⟨o, e, u, hu, hu'⟩ := exists_wedgeSide_eq (z := ⟨z.re, 0⟩)
      (mem_frontier_wedge.2 ⟨⟨le_rfl, hz₀⟩, .inl rfl⟩)
    obtain ⟨m, q, hq⟩ := exists_ring_eq (θ, ⟨u, hu⟩)
    have hx : H (s.doubleTri w ((j, cellKind m), e) q) =
        (⟨⟨z.re, 0⟩, mem_frontier_wedge.2 ⟨⟨le_rfl, hz₀⟩, .inl rfl⟩⟩, θ) := by
      rw [h]
      have hu' := congrArg Complex.re hu'
      exact Prod.ext (Subtype.ext (Complex.ext ((congrArg (fun p : Circle × I =>
        (wedgeSide false e p.2).re) hq).trans hu') rfl)) (congrArg Prod.fst hq)
    refine ⟨⟨(s.doubleTri w ((j, cellKind m), e) q, z.im), hz.1, ?_⟩, ?_⟩
    · rw [← hre, hx]
      exact hz.2
    · refine Prod.ext (Subtype.ext (Complex.ext ?_ rfl)) ?_
      · show ((H (s.doubleTri w ((j, cellKind m), e) q)).1 : ℂ).re = z.re
        rw [hx]
      · show (H (s.doubleTri w ((j, cellKind m), e) q)).2 = θ
        rw [hx]
  · refine Prod.ext (Subtype.ext (Complex.ext ?_ rfl)) ?_
    · show ((H (s.doubleTri w ((j, cellKind m), e) q)).1 : ℂ).re = _
      rw [h]
      rfl
    · show (H (s.doubleTri w ((j, cellKind m), e) q)).2 = _
      rw [h]
      rfl
  · refine Prod.ext (Subtype.ext (Complex.ext ?_ (moved_cell w j m e q))) ?_
    · show ((H (s.doubleTri w ((j, cellKind m), e) q)).1 : ℂ).re = _
      rw [h]
      rfl
    · show (H (s.doubleTri w ((j, cellKind m), e) q)).2 = _
      rw [h]
      rfl

include hs in
/-- **The collar in an embedded solid torus**: three annuli take the place of one, which is pushed
to the roof of the solid torus. -/
theorem IsSeries.exists_collar {W : Type*} [TopologicalSpace W] [T2Space W] {a : Bool}
    {G : Bool → Bool → Fin 4 → C(stdSimplex ℝ (Fin 3), W)} (h : IsSeries a G)
    {ν : C(wedge × Circle, W)} (hν : Injective ν)
    (hx : ∀ m q, ν (floorMap (ring m q)) = G false a m q) :
    ∃ Θ : C((s.doublePattern w).Space, W), Injective Θ ∧ range Θ = range ν ∧ ∀ e m q,
      Θ ((s.doublePattern w).inner (s.doubleTri w ((j, cellKind m), e) q)) =
          seriesFace a G ν false e m q ∧
        Θ ((s.doublePattern w).outer (s.doubleTri w ((j, cellKind m), e) q)) = G true e m q := by
  obtain ⟨Θ, h₁, h₂, h₃⟩ := exists_filling hν (h.seriesFace_eq_iff hν hx)
    (h.exists_seriesFace_eq_iff hx) (h.seriesFace_ne hν hx)
  obtain ⟨A, hA, h⟩ := exists_collar_solid w hs j
  refine ⟨Θ.comp A, h₁.comp hA.1, (hA.2.range_comp Θ).trans h₂, fun e m q => ⟨?_, ?_⟩⟩
  · exact (congrArg Θ (h e m q).1).trans (h₃ false e m q)
  · exact (congrArg Θ (h e m q).2).trans (h₃ true e m q)

end FurtherTheorems.GraphHQFT

end

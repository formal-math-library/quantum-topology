import Canon.Lemmas.FurtherNotions.HilbertAction.ChartCover
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.Skyscrapers
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Action

/-!
# A finite affine cover of the Hilbert scheme

The open sets where one of finitely many sets of `n` monomials is a basis of `ℂ[x, y] / I` cover the
Hilbert scheme of `n` points of the plane, and their intersections are the other charts.

## Main definitions and results

* `Supplements.HilbertKTheory.frameOpen`: the open sets; `iSup_frameOpen`: they cover.
* `Supplements.HilbertKTheory.inf_frameOpen`: the intersections.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GluedSpectra

namespace AlgebraicGeometry.GluedSpectra

/-- The points of a chart where the function that cuts out a smaller chart is not zero. -/
theorem incl_mem_chart {ι : Type*} [SemilatticeSup ι] (A : ι ⥤ CommRingCat) {s : ∀ i, ι → A.obj i}
    [IsAtlas A s] {i j : ι} (h : i ≤ j) {y : Spec (A.obj i)}
    (hy : s i j ∉ PrimeSpectrum.asIdeal y) : incl A i y ∈ chart A j := by
  obtain ⟨z, rfl⟩ := (mem_range_spectra A (homOfLE h).op y).2 hy
  refine (mem_chart A).2 ⟨z, ?_⟩
  rw [← incl_naturality A (homOfLE h)]
  rfl

end AlgebraicGeometry.GluedSpectra

namespace Supplements.HilbertKTheory

open Functions

attribute [local instance] semilatticeSupChartSet

variable {n : ℕ} {S : Finset (Frame n)}

/-- The chart where the members of `S` are bases. -/
abbrev frameChart (S : Finset (Frame n)) (hS : S.Nonempty) : ChartSet {n} :=
  ⟨S.image Subtype.val, image_card_frames hS⟩

/-- The open set of the Hilbert scheme where a set of monomials is a basis. -/
def frameOpen (k : Frame n) : (flagScheme {n}).Opens :=
  openChart (frameChart {k} (Finset.singleton_nonempty k))

theorem isAffineOpen_frameOpen (k : Frame n) : IsAffineOpen (frameOpen k) :=
  isAffineOpen_chart _ _

/-- **The intersections of the cover are charts.** -/
theorem inf_frameOpen (hS : S.Nonempty) : S.inf frameOpen = openChart (frameChart S hS) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton k => exact Finset.inf_singleton
  | cons k S hk hS ih =>
    rw [Finset.inf_cons, ih]
    refine (chart_sup (chartRings {n}) _ _).symm.trans (congrArg openChart (Subtype.ext ?_))
    show ({k} : Finset (Frame n)).image Subtype.val ∪ S.image Subtype.val =
      (Finset.cons k S hk).image Subtype.val
    rw [Finset.cons_eq_insert, Finset.insert_eq, Finset.image_union]

/-- **They cover the Hilbert scheme.** -/
theorem iSup_frameOpen : ⨆ k : Frame n, frameOpen k = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨M, y, rfl⟩ : ∃ (M : ChartSet {n}) (y : _), incl (chartRings {n}) M y = x := by
    obtain ⟨M, hM⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_chart (chartRings {n})).ge trivial)
    exact ⟨M, (mem_chart _).1 hM⟩
  by_contra hx
  have hM : n ∈ M.1.image Finset.card := M.2.ge (Finset.mem_singleton_self n)
  let N (μ : YoungDiagram) (hμ : μ.card = n) : ChartSet {n} := ⟨insert μ.cells M.1, by
    rw [Finset.image_insert, M.2]
    exact Finset.insert_eq_self.2 (Finset.mem_singleton.2 hμ)⟩
  let u (μ : YoungDiagram) : Functions M.1 := overlap M.1 (insert μ.cells M.1)
  have h1 : Ideal.span (u '' {μ | μ.card = n}) = ⊤ :=
    span_eq_top_of_isUnit_res hM fun μ hμ => by
      let _ := (res (Finset.subset_insert μ.cells M.1)).toRingHom.toAlgebra
      have := isLocalization_overlap (Finset.subset_insert μ.cells M.1) ((N μ hμ).2.trans M.2.symm)
      exact IsLocalization.Away.algebraMap_isUnit (overlap M.1 (insert μ.cells M.1))
  refine (PrimeSpectrum.isPrime y).ne_top (top_le_iff.1 (h1.ge.trans (Ideal.span_le.2 ?_)))
  rintro _ ⟨μ, hμ, rfl⟩
  by_contra hu
  have hN : M ≤ N μ hμ := Finset.subset_insert μ.cells M.1
  have h2 : frameChart {cellsFrame ⟨μ, YoungDiagram.mem_ofCard.2 hμ⟩}
      (Finset.singleton_nonempty _) ≤ N μ hμ :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self μ.cells M.1)
  exact hx (TopologicalSpace.Opens.mem_iSup.2 ⟨_, chart_mono (chartRings {n}) h2
    (incl_mem_chart (chartRings {n}) hN hu)⟩)

end Supplements.HilbertKTheory

end

import Canon.Lemmas.FurtherTheory.TStructure.Degrees
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.ChartBounds
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PerverseDegree
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.SheafTStructure
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.SpaceCharts

/-!
# The perverse t-structure on crystals on affine space

The degrees of the homology of the module of a crystal on affine `n`-space form a t-structure, with
any degree in the place of zero.  For `-n` its coconnective part is the one of the perverse
t-structure, so the perverse crystals are those whose module has homology in degree `-n` alone.

## Main results

* `LanglandsStatement.isTStructure_affineSpace`: the t-structures.
* `LanglandsStatement.isTStructure_perverseCoconnective`: the perverse t-structure.
* `LanglandsStatement.isPerverse_affineSpace_iff`: the perverse crystals.
* `LanglandsStatement.isPerverse_point_iff`: those on the point.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry Prestack SpacePoints

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

/-- **The t-structure on crystals on affine space** given by the degrees of their modules. -/
theorem isTStructure_affineSpace (a : ℤ) :
    IsTStructure (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1})
      {F | ∀ m < a, ValueVanishes _ F (affineSpaceChart k n) m}
      {F | ∀ m > a, ValueVanishes _ F (affineSpaceChart k n) m} := by
  have h := isTStructure_qcoh_of_detectsSections (detectsSections_flatPoints (k := k) (n := n))
    (affineSpaceChart_mem_flatPoints k n) (fun y _ => nonempty_edge_affineSpaceChart y)
    fun y hy => hy
  have key (p : ℤ → Prop) : {F : (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌ |
      ∃ G ∈ {G | ∀ m, p m → ValueVanishes _ G (affineSpaceChart k n) m},
        IsShift (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) a G F} =
      {F | ∀ m, p (m - a) → ValueVanishes _ F (affineSpaceChart k n) m} := by
    ext F
    refine ⟨fun ⟨G, hG, hs⟩ m hm =>
      (MainEquivalence.PerverseExamples.valueVanishes_iff_of_isShift hs _ m).2 (hG _ hm),
      fun hF => ?_⟩
    obtain ⟨G, hG⟩ := SatakeTheory.DerivedFoundations.exists_isShift h.isStableCategory (-a) F
    have hs := IsShift.neg h.isStableCategory ((hG G).2 ⟨Iso.refl _⟩)
    rw [neg_neg] at hs
    refine ⟨G, fun m hm => ?_, hs⟩
    have := (MainEquivalence.PerverseExamples.valueVanishes_iff_of_isShift hs _ (m + a)).1
      (hF _ (by rwa [add_sub_cancel_right]))
    rwa [add_sub_cancel_right] at this
  have := FurtherTheory.isTStructure_degree h a
  convert this using 1
  · refine Eq.trans ?_ (key (· < 0)).symm
    simp
  · refine Eq.trans ?_ (key (· > 0)).symm
    simp

variable [IsAlgClosed k]

/-- **The perverse t-structure on affine space.** -/
theorem isTStructure_perverseCoconnective :
    IsTStructure (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1})
      {F | ∀ m < -(n : ℤ), ValueVanishes _ F (affineSpaceChart k n) m}
      (perverseCoconnective (affineSpacePrestack k n)) := by
  convert isTStructure_affineSpace (k := k) (n := n) (-n) using 1
  exact Set.ext fun _ => mem_perverseCoconnective_affineSpace_iff

/-- **The perverse crystals on affine `n`-space** are those whose module has homology in degree `-n`
alone. -/
theorem isPerverse_affineSpace_iff
    {F : (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌} :
    IsPerverse (affineSpacePrestack k n) F ↔
      ∀ m ≠ -(n : ℤ), ValueVanishes _ F (affineSpaceChart k n) m := by
  have h := isTStructure_perverseCoconnective (k := k) (n := n)
  refine ⟨fun ⟨hF, hQ⟩ m hm => ?_, fun hF => ⟨fun y hy y' hs =>
    h.hom_subsingleton (fun m hm => hF m hm.ne) hy hs,
      mem_perverseCoconnective_affineSpace_iff.2 fun m hm => hF m hm.ne'⟩⟩
  rcases hm.lt_or_gt with hm | hm
  · obtain ⟨G, hG, ⟨e⟩⟩ := (FurtherTheory.mem_connectiveFrom_iff h (-1) F).2 (by
      rintro y ⟨q, hq, z, hz, ⟨e⟩⟩
      exact hF z (h.coconnective_of_iso ⟨e.symm⟩ hq) y hz)
    exact h.connective_of_iso ⟨e⟩ hG m hm
  · exact mem_perverseCoconnective_affineSpace_iff.1 hQ m hm

/-- In particular a crystal on the point is perverse exactly when its homology is in degree zero
alone. -/
theorem isPerverse_point_iff
    {F : (QCoh (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌}
    {y : (dgPoints (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart (affineSpacePrestack k 0) 0 y) :
    IsPerverse (affineSpacePrestack k 0) F ↔ ∀ n ≠ 0, ValueVanishes _ F y n :=
  isPerverse_affineSpace_iff.trans (forall₂_congr fun n _ =>
    valueVanishes_point_iff F (LanglandsTheory.isChart_affineSpaceChart 0) hy n)

end LanglandsStatement

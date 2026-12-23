/-
The slopes of the solid tori in a small Seifert manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FloerProperty
import Canon.Lemmas.FurtherProofs.GraphManifold.Longitude
import Canon.Lemmas.FurtherProofs.GraphManifold.SlopeMoves

/-!
# Slopes of small Seifert manifolds

A pair of pants times the circle with three solid tori depends only on the slopes of the meridians.
So it is a filling of the manifold with two solid tori along the third slope, and the families of
slopes that fit together are one family.  If the sum of the slopes is zero, the first homology is
infinite.

## Main results

* `GraphManifold.noSmallLSpace_iff`, `GraphManifold.coe_mem_fillingSlopes_iff`: the L-spaces.
* `GraphManifold.hasSlopes_iff_isCoherent`: the families of slopes.
* `GraphManifold.noSmallLSpace_of_sum_eq_zero`: **infinite homology**.
-/

open scoped OnePoint

namespace FurtherProofs.GraphManifold

variable {t : Fin 3 → ℚ} {A B C : Gluing}

/-- The slope of a solid torus is carried to the meridian. -/
theorem Gluing.hasSlope_iff {r : ℚ} :
    B.HasSlope r ↔ B.toGL • ((r : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  have h (i j : Fin 2) : B.toGL i j = B.1 j i := rfl
  have hd : (B.1 0 0 : ℝ) * B.1 1 1 - B.1 0 1 * B.1 1 0 = -1 := by
    have := B.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have hr : B.HasSlope r ↔ (B.1 0 0 : ℝ) * r + B.1 1 0 = 0 := by
    rw [Gluing.HasSlope, ← eq_neg_iff_add_eq_zero]
    exact_mod_cast Iff.rfl
  rw [OnePoint.smul_some_eq_ite, h, h, h, h, hr]
  split_ifs with h0
  · refine iff_of_false (fun h1 => ?_) (OnePoint.infty_ne_coe _)
    have : (-1 : ℝ) = 0 := by linear_combination -hd + (B.1 0 0 : ℝ) * h0 - (B.1 0 1 : ℝ) * h1
    norm_num at this
  · rw [OnePoint.coe_eq_coe, div_eq_zero_iff, or_iff_left h0]

/-- It is enough to look at one way to glue the three solid tori. -/
theorem noSmallLSpace_iff (hC : C.HasSlope (t 0)) (hA : A.HasSlope (t 1)) (hB : B.HasSlope (t 2)) :
    NoSmallLSpace t ↔ (⟨.node A .solid B .solid, C, .solid⟩ : ClosedCode).NoLSpace := by
  refine ⟨fun h Y _ _ hY => h Y ⟨C, A, B, hC, hA, hB, hY⟩, ?_⟩
  rintro h Y _ _ ⟨C', A', B', hC', hA', hB', hY⟩
  exact h Y ((((hY.of_hasSlope hC' hC).rotate.of_hasSlope hA' hA).rotate.of_hasSlope hB' hB).rotate)

/-- The tori of a small Seifert manifold have slopes which fit together exactly when the slopes of
the meridians do. -/
theorem hasSlopes_iff_isCoherent (hC : C.HasSlope (t 0)) (hA : A.HasSlope (t 1))
    (hB : B.HasSlope (t 2)) :
    (⟨.node A .solid B .solid, C, .solid⟩ : ClosedCode).HasSlopes ↔
      IsCoherent Set.univ fun j => ((t j : ℝ) : OnePoint ℝ) := by
  have key {B : Gluing} {r : ℚ} (h : B.HasSlope r) (x : OnePoint ℝ) :
      B.toGL • x ∈ ({((0 : ℝ) : OnePoint ℝ)} : Set (OnePoint ℝ)) ↔ x = ((r : ℝ) : OnePoint ℝ) := by
    rw [Set.mem_singleton_iff, ← Gluing.hasSlope_iff.1 h, smul_left_cancel_iff]
  have ht : (fun j => ((t j : ℝ) : OnePoint ℝ)) =
      ![((t 0 : ℝ) : OnePoint ℝ), (t 1 : ℝ), (t 2 : ℝ)] := by
    ext j
    fin_cases j <;> rfl
  have hu : {j : Fin 3 | j = 0 ∨ j = 1 ∨ j = 2} = Set.univ := by
    ext j
    fin_cases j <;> simp
  simp [ClosedCode.HasSlopes, Code.slopes, key hA, key hB, key hC, hu, ht]

/-- The slopes along which a pair of pants times the circle with two solid tori has to be filled. -/
theorem coe_mem_fillingSlopes_iff (hA : A.HasSlope (t 1)) (hB : B.HasSlope (t 2)) :
    ((t 0 : ℝ) : OnePoint ℝ) ∈ fillingSlopes ClosedCode.NoLSpace (.node A .solid B .solid) ↔
      NoSmallLSpace t := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact (noSmallLSpace_iff (Gluing.hasSlope_iff.2 hC) hA hB).2 h
  · intro h
    obtain ⟨C, hC⟩ := Gluing.exists_hasSlope (t 0)
    exact ⟨C, Gluing.hasSlope_iff.1 hC, (noSmallLSpace_iff hC hA hB).1 h⟩

/-- If the sum of the slopes is zero, the first homology is infinite. -/
theorem noSmallLSpace_of_sum_eq_zero (h : ∑ j, t j = 0) : NoSmallLSpace t := by
  rintro Y _ _ ⟨C, A, B, hC, hA, hB, hY⟩ hL
  refine hL.1.ne' (firstHomologyOrder_eq_zero_of_longitude ?_ hY)
  have key {B : Gluing} {r : ℚ} (h : B.HasSlope r) :
      B.toGL⁻¹ • Code.solid.longitude = ((r : ℝ) : OnePoint ℝ) :=
    inv_smul_eq_iff.2 (Gluing.hasSlope_iff.1 h).symm
  have h0 : (t 0 : ℝ) = -(t 1 + t 2) := by
    rw [Fin.sum_univ_three] at h
    exact_mod_cast eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans h)
  rw [Code.longitude, key hA, key hB, ← Gluing.hasSlope_iff.1 hC, h0]
  rfl

end FurtherProofs.GraphManifold

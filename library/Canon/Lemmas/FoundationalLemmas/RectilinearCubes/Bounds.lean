import Canon.AlgebraicTopology.Operad.LittleCubeMap
import Canon.AlgebraicTopology.Operad.RectilinearCubes
import Canon.Lemmas.FoundationalLemmas.RectilinearCubes.MapsTo

/-!
# Bounds that the definitions of little cubes do not need

The bounds on the corners of a little cube follow from its values lying in the closed cube, and a
rectilinear map sends the open cube into itself as soon as it sends it into the closed cube.
-/

namespace FoundationalLemmas.RectilinearCubes

open Operad

variable {n : ℕ}

/-- An affine function `t ↦ (v - u) t + u` that maps `(0, 1)` into `[0, 1]` has both end values
in `[0, 1]`. -/
theorem corners_mem_Icc {u v : ℝ}
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (v - u) * t + u ∈ Set.Icc (0 : ℝ) 1) :
    u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 := by
  have hcl := Set.MapsTo.closure (f := fun t : ℝ => (v - u) * t + u) h (by fun_prop)
  rw [closure_Ioo (by norm_num), closure_Icc] at hcl
  have h0 := hcl (Set.left_mem_Icc.2 zero_le_one)
  have h1 := hcl (Set.right_mem_Icc.2 zero_le_one)
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h0 h1
  exact ⟨h0, h1⟩

/-- In the definition of a little cube the bounds `0 ≤ xᵢ` and `yᵢ ≤ 1` follow from the values
lying in the closed cube: only `xᵢ < yᵢ` has to be asked. -/
theorem isLittleCube_iff_lt
    (f : (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) →
      (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :
    IsLittleCube f ↔ ∃ x y : Fin n → ℝ, (∀ i, x i < y i) ∧
      ∀ t i, (f t).1 i = (y i - x i) * t.1 i + x i := by
  refine ⟨fun ⟨x, y, h, hf⟩ => ⟨x, y, fun i => (h i).2.1, hf⟩, fun ⟨x, y, h, hf⟩ => ?_⟩
  refine ⟨x, y, fun i => ?_, hf⟩
  obtain ⟨⟨h0, -⟩, -, h1⟩ := corners_mem_Icc (u := x i) (v := y i) fun t ht => by
    have := Set.mem_univ_pi.1
      (f ⟨fun _ => t, Set.mem_univ_pi.2 fun _ => ht⟩).2 i
    rwa [hf] at this
  exact ⟨h0, h i, h1⟩

/-- A map `x ↦ a x + b` with all `aᵢ > 0` sends the open cube `(-1, 1)ᵏ` into itself as soon as it
sends it into the closed cube. -/
theorem mapsTo_openCube_iff_closed {k : ℕ} (c : (Fin k → ℝ) × (Fin k → ℝ)) (hc : ∀ i, 0 < c.1 i) :
    Set.MapsTo (rectilinearMap c) (openCube k) (openCube k) ↔
      Set.MapsTo (rectilinearMap c) (openCube k) (Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1) := by
  refine ⟨fun h x hx => Set.mem_univ_pi.2 fun i =>
    Set.Ioo_subset_Icc_self (Set.mem_univ_pi.1 (h hx) i), fun h x hx =>
    Set.mem_univ_pi.2 fun i => ?_⟩
  refine (mapsTo_Ioo_iff (hc i)).2 ?_ (x i) (Set.mem_univ_pi.1 hx i)
  have hcl := Set.MapsTo.closure (f := fun t : ℝ => c.1 i * t + c.2 i) (s := Set.Ioo (-1 : ℝ) 1)
    (t := Set.Icc (-1 : ℝ) 1) (fun t ht => by
      have := Set.mem_univ_pi.1 (h (x := fun j => if j = i then t else 0)
        (Set.mem_univ_pi.2 fun j => by
          split_ifs
          · exact ht
          · norm_num)) i
      simpa [rectilinearMap] using this) (by fun_prop)
  rw [closure_Ioo (by norm_num), closure_Icc] at hcl
  have h0 := hcl (show (-1 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
  have h1 := hcl (show (1 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
  simp only [mul_neg, mul_one, Set.mem_Icc] at h0 h1
  constructor <;> linarith

end FoundationalLemmas.RectilinearCubes

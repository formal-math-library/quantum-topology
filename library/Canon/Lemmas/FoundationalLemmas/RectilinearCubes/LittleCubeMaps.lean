import Canon.AlgebraicTopology.Operad.LittleCubeMap
import Canon.AlgebraicTopology.Operad.RectilinearCubes
import Canon.Lemmas.FoundationalLemmas.RectilinearCubes.MapsTo

/-!
# Little cubes as maps: composition and the two coordinate systems

A little cube in the sense of `Operad.IsLittleCube` has its values in the open cube, little
cubes compose, and the coordinate change `t = (x + 1) / 2` identifies them with the rectilinear
embeddings of one copy of `(-1, 1)ⁿ`.
-/

namespace FoundationalLemmas.RectilinearCubes

open Operad

variable {n : ℕ}

/-- The values of a little cube lie in the open cube. -/
theorem isLittleCube_apply_mem_Ioo
    {f : (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) →
      (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1)}
    (hf : IsLittleCube f) (t : Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) :
    (f t).1 ∈ Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨x, y, h, hf⟩ := hf
  refine Set.mem_univ_pi.2 fun i => ?_
  obtain ⟨t0, t1⟩ := Set.mem_univ_pi.1 t.2 i
  obtain ⟨h0, hxy, h1⟩ := h i
  rw [hf]
  constructor <;> nlinarith

/-- The composite of two little cubes is a little cube. -/
theorem isLittleCube_comp
    {f g : (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) →
      (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1)}
    (hf : IsLittleCube f) (hg : IsLittleCube g) :
    IsLittleCube fun t => f ⟨(g t).1, isLittleCube_apply_mem_Ioo hg t⟩ := by
  obtain ⟨x, y, h, hf⟩ := hf
  obtain ⟨x', y', h', hg⟩ := hg
  refine ⟨fun i => (y i - x i) * x' i + x i, fun i => (y i - x i) * y' i + x i, fun i => ?_,
    fun t i => ?_⟩
  · obtain ⟨a0, a1, a2⟩ := h i
    obtain ⟨b0, b1, b2⟩ := h' i
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rw [hf, hg]
    ring

/-- In the coordinates `x = 2 t - 1` the little cubes are exactly the rectilinear embeddings of
one copy of the cube `(-1, 1)ⁿ` in itself. -/
theorem isLittleCube_iff_exists_isRectEmbedding
    (f : (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) →
      (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :
    IsLittleCube f ↔ ∃ c : Fin 1 → (Fin n → ℝ) × (Fin n → ℝ), IsRectEmbedding c ∧
      ∀ t i, 2 * (f t).1 i - 1 = rectilinearMap (c 0) (fun j => 2 * t.1 j - 1) i := by
  constructor
  · rintro ⟨x, y, h, hf⟩
    refine ⟨fun _ => (fun i => y i - x i, fun i => y i + x i - 1),
      ⟨fun _ i => sub_pos.2 (h i).2.1, fun _ z hz => Set.mem_univ_pi.2 fun i => ?_,
        fun s t hst => (hst (Subsingleton.elim s t)).elim⟩, fun t i => ?_⟩
    · exact (mapsTo_Ioo_iff (sub_pos.2 (h i).2.1)).2
        ⟨by linarith [(h i).1], by linarith [(h i).2.2]⟩ _ (Set.mem_univ_pi.1 hz i)
    · rw [hf]
      simp only [rectilinearMap]
      ring
  · rintro ⟨c, ⟨hpos, hmaps, -⟩, hf⟩
    refine ⟨fun i => ((c 0).2 i - (c 0).1 i + 1) / 2, fun i => ((c 0).2 i + (c 0).1 i + 1) / 2,
      fun i => ?_, fun t i => ?_⟩
    · obtain ⟨h1, h2⟩ := (mapsTo_Ioo_iff (hpos 0 i)).1 fun u hu => by
        have hz : (fun j => if j = i then u else 0) ∈ openCube n :=
          Set.mem_univ_pi.2 fun j => by
            by_cases hj : j = i
            · simpa [hj] using hu
            · simp [hj]
        simpa [rectilinearMap] using Set.mem_univ_pi.1 (hmaps 0 hz) i
      exact ⟨by linarith, by linarith [hpos 0 i], by linarith⟩
    · have := hf t i
      simp only [rectilinearMap] at this
      linarith

end FoundationalLemmas.RectilinearCubes

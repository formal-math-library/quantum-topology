import Canon.Lemmas.LanglandsSatake.Graph.LoopClasses

/-!
# The laws of the graphs of loops

Read as relations between the windows, the graphs of bounded loops compose as the loops multiply,
and the graph of `g` carries the window of `h` to that of `g h`. These are the values on the
points of loops of the composition of graphs and of its action on the lattice ambients.

## Main results

* `LanglandsSatake.exists_graphWindow_comp_iff`: the composite of two graphs.
* `LanglandsSatake.exists_graphWindow_window_iff`: the image of a window.
* `LanglandsSatake.exists_graphWindow_window_one_iff`: the image of the trivial lattice.
-/

noncomputable section

open Matrix LaurentSeries
open AlgebraicGeometry (LoopGroup ArcGroup)
open LanglandsStatement

universe u

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {K : Type u} [Field K] [Algebra k K]

/-- Membership in the graph of a bounded loop, in the coordinates of the windows. -/
theorem elim_mem_graphWindow_iff {M L N : ℕ} (hL : L = M + N) {g : LoopGroup k H K}
    (hg : ρ.IsBounded N g) (j : Fin ρ.count) {v : ρ.Slots j M → K} {w : ρ.Slots j L → K} :
    Sum.elim v w ∈ graphWindow ρ M L g j ↔
      Sum.elim (fun p => v ⟨p⟩) (fun p => w ⟨p⟩) ∈ loopGraph M L (ρ.matrix g⁻¹ j) := by
  subst hL
  rw [graphWindow_eq_slotGraph ρ hg, slotGraph, Submodule.mem_comap]
  refine iff_of_eq (congrArg (· ∈ _) (funext fun p => ?_))
  rcases p with p | p <;> simp [LinearMap.funLeft_apply]

/-- A vector is in the window of a bounded loop exactly when it is in that of the translated
trivial lattice. -/
theorem mem_window_iff {N : ℕ} {g : LoopGroup k H K} (hg : ρ.IsBounded N g) (j : Fin ρ.count)
    {v : ρ.Slots j N → K} :
    v ∈ ρ.window N g j ↔
      (fun p => v ⟨p⟩) ∈ bandWindow N ((bound 0).map (mulVecLinear (ρ.matrix g j))) := by
  rw [← map_window_down ρ hg]
  refine ⟨fun h => Submodule.mem_map_of_mem h, ?_⟩
  rintro ⟨v', hv', he⟩
  rwa [show v = v' from funext fun p => congrFun he.symm p.down]

/-- **Graphs compose as loops multiply.** -/
theorem exists_graphWindow_comp_iff {M L R N N' : ℕ} (hL : L = M + N) (hR : R = L + N')
    {g h : LoopGroup k H K} (hh : ρ.IsBounded N h) (hg : ρ.IsBounded N' g) (j : Fin ρ.count)
    {u : ρ.Slots j M → K} {w : ρ.Slots j R → K} :
    (∃ v : ρ.Slots j L → K, Sum.elim u v ∈ graphWindow ρ M L h j ∧
        Sum.elim v w ∈ graphWindow ρ L R g j) ↔
      Sum.elim u w ∈ graphWindow ρ M R (g * h) j := by
  rw [elim_mem_graphWindow_iff ρ (show R = M + (N' + N) by omega) (isBounded_mul ρ hg hh),
    _root_.mul_inv_rev, ρ.matrix_mul,
    ← exists_loopGraph_comp_iff (d := N) hL.ge (matrix_mul_inv ρ h j).1
      (matrix_mem_degreeGE ρ hh j).1 (matrix_mem_degreeGE ρ hh j).2]
  simp only [elim_mem_graphWindow_iff ρ hL hh, elim_mem_graphWindow_iff ρ hR hg]
  exact ⟨fun ⟨v, h⟩ => ⟨fun p => v ⟨p⟩, h⟩, fun ⟨v, h⟩ => ⟨fun p => v p.down, h⟩⟩

/-- **The graph of `g` carries the window of `h` to that of `g h`.** -/
theorem exists_graphWindow_window_iff {M L N : ℕ} (hL : L = M + N) {g h : LoopGroup k H K}
    (hg : ρ.IsBounded N g) (hh : ρ.IsBounded M h) (j : Fin ρ.count) {w : ρ.Slots j L → K} :
    (∃ v ∈ ρ.window M h j, Sum.elim v w ∈ graphWindow ρ M L g j) ↔
      w ∈ ρ.window L (g * h) j := by
  have hgh : ρ.IsBounded L (g * h) := by
    rw [hL, add_comm]
    exact isBounded_mul ρ hg hh
  have hband : InBand M
      ((bound 0 : Submodule K (Fin (ρ.size j) → LaurentSeries K)).map
        (mulVecLinear (ρ.matrix h j))) :=
    inBand_map (N := 0) (d := M) (by omega) (matrix_mul_inv ρ h j).1
      (matrix_mem_degreeGE ρ hh j).1 (matrix_mem_degreeGE ρ hh j).2 ⟨le_refl _, le_refl _⟩
  have hmap : (bound 0 : Submodule K (Fin (ρ.size j) → LaurentSeries K)).map
      (mulVecLinear (ρ.matrix (g * h) j)) =
        ((bound 0).map (mulVecLinear (ρ.matrix h j))).map (mulVecLinear (ρ.matrix g j)) := by
    rw [← Submodule.map_comp]
    refine congrArg (Submodule.map · _) (LinearMap.ext fun v => ?_)
    rw [LinearMap.comp_apply, mulVecLinear_apply, mulVecLinear_apply, mulVecLinear_apply,
      Matrix.mulVec_mulVec, ρ.matrix_mul]
  rw [mem_window_iff ρ hgh, hmap,
    ← exists_loopGraph_image_iff (matrix_mul_inv ρ g j).1 (matrix_mul_inv ρ g j).2 hband]
  simp only [elim_mem_graphWindow_iff ρ hL hg, mem_window_iff ρ hh]
  exact ⟨fun ⟨v, h⟩ => ⟨fun p => v ⟨p⟩, h⟩, fun ⟨v, h⟩ => ⟨fun p => v p.down, h⟩⟩

/-- The trivial loop is bounded at every level. -/
theorem isBounded_one (N : ℕ) : ρ.IsBounded N (1 : LoopGroup k H K) := by
  have h0 : (1 : LaurentSeries K) ∈ degreeGE (0 : ℤ) := by
    simpa using algebraMap_mem_degreeGE (1 : K)
  have hone : ∀ (j : Fin ρ.count) (a b : Fin (ρ.size j)),
      ρ.matrix (1 : LoopGroup k H K) j a b ∈ degreeGE (-N : ℤ) := fun j a b => by
    rw [show ρ.matrix (1 : LoopGroup k H K) j = 1 from
      HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j), Matrix.one_apply]
    split_ifs
    · exact degreeGE_anti (by omega) h0
    · exact zero_mem _
  rw [ρ.isBounded_iff]
  exact fun j => ⟨hone j, by rw [inv_one]; exact hone j⟩

/-- **The graph of `g` carries the trivial lattice to that of `g`.** -/
theorem exists_graphWindow_window_one_iff {M L N : ℕ} (hL : L = M + N) {g : LoopGroup k H K}
    (hg : ρ.IsBounded N g) (j : Fin ρ.count) {w : ρ.Slots j L → K} :
    (∃ v ∈ ρ.window M (1 : LoopGroup k H K) j, Sum.elim v w ∈ graphWindow ρ M L g j) ↔
      w ∈ ρ.window L g j := by
  simpa using exists_graphWindow_window_iff ρ hL hg (isBounded_one ρ M) j

end LanglandsSatake

end

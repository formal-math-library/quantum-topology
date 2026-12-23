/-
The cube of the fused grid as a filtered cube with cyclic homology at its vertices.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.CubeEdges
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedVertex
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.UpperHomotopy

/-!
# The vertices and null homotopies of the fused cube

In the words of `Slice/CubeEdges`, the diagonal block of the resolution of the fused grid at a
vertex has cyclic homology, with annihilator the preimage of the squares of the free circles over
a through state and everything else over the others, and the slope of every block has on the
vertices above a null homotopy that lowers no other coordinate.

## Main results

* `Dowlin.Family.exists_nullHomotopy_total_upper`: the null homotopy, extended by zero.
* `Grid.BraidGrid.exists_cyclic_block_fused`: the vertices.
* `Grid.BraidGrid.exists_nullHomotopy_fused`: the null homotopy of the fused grid.
-/

open Finset Function Matrix MvPolynomial Dowlin FloerLinks.GrigsbyNi

namespace Dowlin.Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A null homotopy of the slope of a block on the vertices above**, on all slots of the
resolution. -/
theorem exists_nullHomotopy_total_upper (F : Family R m ι) (κ : R) (crossing : Fin m → Bool)
    (j : Fin m) :
    ∃ H : Matrix ((Fin m → Fin 3) × ι) ((Fin m → Fin 3) × ι) R,
      (∀ x y, H x y ≠ 0 →
        (∀ i, j < i → cubeVertex crossing m le_rfl x i = crossing i) ∧
          (∀ i, j < i → cubeVertex crossing m le_rfl y i = crossing i) ∧
          ∀ i, i ≠ j →
            cubeVertex crossing m le_rfl x i ≤ cubeVertex crossing m le_rfl y i) ∧
      ∀ x y, (∀ i, j < i → cubeVertex crossing m le_rfl x i = crossing i) →
        (∀ i, j < i → cubeVertex crossing m le_rfl y i = crossing i) →
        (F.total κ crossing * H + H * F.total κ crossing) x y =
          if x = y then F.slope j (crossing j) else 0 := by
  classical
  obtain ⟨H, hH, hkeep⟩ := F.exists_nullHomotopy_upper κ crossing j
  let P : (Fin m → Fin 3) × ι → Prop := OnUpper crossing j le_rfl
  let H' : Matrix ((Fin m → Fin 3) × ι) ((Fin m → Fin 3) × ι) R := fun x y =>
    if h : P x ∧ P y then H ⟨x, h.1⟩ ⟨y, h.2⟩ else 0
  refine ⟨H', fun x y hne => ?_, fun x y hx hy => ?_⟩
  · by_cases h : P x ∧ P y
    · refine ⟨h.1, h.2, fun i hi => ?_⟩
      rw [show H' x y = _ from dif_pos h] at hne
      cases hxi : cubeVertex crossing m le_rfl x i
      · exact Bool.false_le _
      · cases hyi : cubeVertex crossing m le_rfl y i
        · exact absurd (hkeep ⟨x, h.1⟩ ⟨y, h.2⟩ i hi hxi hyi) hne
        · exact le_rfl
    · exact absurd (dif_neg h : H' x y = 0) hne
  · have h1 : ∑ z, F.total κ crossing x z * H' z y =
        ∑ z : {z // P z}, F.total κ crossing x z.1 * H z ⟨y, hy⟩ := by
      rw [← Finset.sum_filter_of_ne (p := P) fun z _ hne => by
          by_contra hz
          exact hne (by rw [show H' z y = 0 from dif_neg fun h => hz h.1, mul_zero]),
        Finset.sum_subtype (p := P) (univ.filter P) (fun z => by simp)]
      exact sum_congr rfl fun z _ => by rw [show H' z.1 y = _ from dif_pos ⟨z.2, hy⟩]
    have h2 : ∑ z, H' x z * F.total κ crossing z y =
        ∑ z : {z // P z}, H ⟨x, hx⟩ z * F.total κ crossing z.1 y := by
      rw [← Finset.sum_filter_of_ne (p := P) fun z _ hne => by
          by_contra hz
          exact hne (by rw [show H' x z = 0 from dif_neg fun h => hz h.2, zero_mul]),
        Finset.sum_subtype (p := P) (univ.filter P) (fun z => by simp)]
      exact sum_congr rfl fun z _ => by rw [show H' x z.1 = _ from dif_pos ⟨hx, z.2⟩]
    have h := congrFun (congrFun hH ⟨x, hx⟩) ⟨y, hy⟩
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, h1, h2]
    refine h.trans ?_
    simp [Matrix.one_apply, Subtype.mk.injEq]

end Dowlin.Family

attribute [local instance] MvPolynomial.invertibleTwo

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
  (o : Equiv.Perm (Fin w.length)) (T : SignAssignment (size w - n + 1))

open scoped Classical in
/-- **The vertices of the fused cube**: cyclic homology at every diagonal block. -/
theorem exists_cyclic_block_fused (v : Fin w.length → Bool) :
    ∃ z, LinearMap.IsCyclicHomology
      (Cube.block (Family.cubeVertex (sgn w ∘ o) w.length le_rfl)
        (((fusedGrid w hn hnm o).family T).total ⅟2 (sgn w ∘ o)) v v).vecMulLinear ⊥
      (if IsThrough w n (turned w o v) then
        (variableSquaresIdeal ℚ (FreeCircle w (flipWord w) n (turnedState w o v))).comap
          (cutCircleHom w (flipWord w) n (turnedState w o v))
      else ⊤) z := by
  have hb : Cube.block (Family.cubeVertex (sgn w ∘ o) w.length le_rfl)
      (((fusedGrid w hn hnm o).family T).total ⅟2 (sgn w ∘ o)) v v =
      ((((fusedGrid w hn hnm o).family T).pieceFamily ⅟2 (sgn w ∘ o) w.length le_rfl v).mat
        (sgn w ∘ o)).map constantCoeff :=
    Family.total_submatrix_piece _ _ _ v
  rw [hb]
  split_ifs with hthrough
  · exact exists_cyclic_fused w hn hnm o T v hthrough _
  · exact ⟨0, LinearMap.isCyclicHomology_of_contractingHomotopy
      (exists_contractingHomotopy_fused w hn hnm o T v hthrough _)⟩

/-- **The slope of a block of the fused grid is null-homotopic above**, in the form that gives
the backward edges of the cube. -/
theorem exists_nullHomotopy_fused (j : Fin w.length) :
    ∃ H : Matrix ((Fin w.length → Fin 3) × Equiv.Perm (Fin (size w - n + 1)))
        ((Fin w.length → Fin 3) × Equiv.Perm (Fin (size w - n + 1)))
        (MvPolynomial (CutVar w n) ℚ),
      (∀ x y, H x y ≠ 0 →
        (∀ i, j < i → Family.cubeVertex (sgn w ∘ o) w.length le_rfl x i = (sgn w ∘ o) i) ∧
          (∀ i, j < i → Family.cubeVertex (sgn w ∘ o) w.length le_rfl y i = (sgn w ∘ o) i) ∧
          ∀ i, i ≠ j → Family.cubeVertex (sgn w ∘ o) w.length le_rfl x i ≤
            Family.cubeVertex (sgn w ∘ o) w.length le_rfl y i) ∧
      ∀ x y, (∀ i, j < i → Family.cubeVertex (sgn w ∘ o) w.length le_rfl x i = (sgn w ∘ o) i) →
        (∀ i, j < i → Family.cubeVertex (sgn w ∘ o) w.length le_rfl y i = (sgn w ∘ o) i) →
        (((fusedGrid w hn hnm o).family T).total ⅟2 (sgn w ∘ o) * H +
          H * ((fusedGrid w hn hnm o).family T).total ⅟2 (sgn w ∘ o)) x y =
          if x = y then (fusedGrid w hn hnm o).slope j ((sgn w ∘ o) j) else 0 :=
  ((fusedGrid w hn hnm o).family T).exists_nullHomotopy_total_upper ⅟2 (sgn w ∘ o) j

end Grid.BraidGrid

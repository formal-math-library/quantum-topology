import Canon.KLR.StendhalJuxtaposition
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Juxtaposition preserves degrees

The map `℘_ν` that places diagrams of Khovanov–Lauda–Rouquier algebras side by side between red
strands sends a pure tensor of elements of degree zero to an element of degree zero.

## Main results

* `KLR.StendhalAlgebra.blockHom_mem_grading`: drawing a diagram on a block keeps its degree.
* `KLR.StendhalAlgebra.ofTensorKLR_tprod_mem_grading`: the pure tensors of degree zero.
-/

universe u v

open scoped TensorProduct

namespace KLR

namespace StendhalAlgebra

open KLRAlgebra (Seq lo hi)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (c : I → I → ℤ) (d : I → ℤ)

/-- Drawing a diagram of `R(ν)` on a block of black strands keeps its degree, when a dot on a
strand with label `i` has degree `c i i = 2 * d i`. -/
theorem blockHom_mem_grading (hcd : ∀ i, c i i = 2 * d i) {N ν : Multiset I} {p : ℕ}
    {S : Finset (StendhalTriple lam N)} (h : IsBlock lam ν S p) {n : ℤ} {x : KLRAlgebra Q ν}
    (hx : x ∈ KLRAlgebra.grading c Q ν n) :
    blockHom Q h x ∈ grading c d Q lam N n := by
  have hgen : ∀ g : KLRAlgebra.Gen ν,
      blockHom Q h (KLRAlgebra.mk Q (FreeAlgebra.ι k g)) ∈
        grading c d Q lam N (KLRAlgebra.genDegree c g) := by
    rintro (i | ⟨a, i⟩ | ⟨a, i⟩)
    · exact (blockHom_idem Q h i).symm ▸ Submodule.sum_mem _ fun s _ => idem_mem_grading Q lam c d s
    · refine (blockHom_dot Q h a i).symm ▸ Submodule.sum_mem _ fun s hs => ?_
      have h1 := dot_mem_grading Q lam c d (blockPos p h.le a) s
      rw [(mem_blockTriples.1 hs).2 a, ← hcd] at h1
      exact h1
    · refine (blockHom_cross Q h a i).symm ▸ Submodule.sum_mem _ fun s _ => ?_
      have h1 := cross_mem_grading Q lam c d (blockPair p h.le a) s.1
        (h.adjacent s.1 (mem_of_mem_blockTriples s.2) a)
      rw [lo_blockPair, hi_blockPair, (mem_blockTriples.1 s.2).2, (mem_blockTriples.1 s.2).2] at h1
      exact h1
  refine Submodule.span_induction (p := fun x _ => blockHom Q h x ∈ grading c d Q lam N n)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl, rfl⟩
    clear hx
    induction w with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, blockHom_one]
      exact Submodule.sum_mem _ fun s _ => idem_mem_grading Q lam c d s
    | cons g w ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
      exact mul_mem_grading Q lam c d (hgen g) ih
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- A pure tensor of elements of degree zero goes to an element of degree zero. -/
theorem ofTensorKLR_tprod_mem_grading (hcd : ∀ i, c i i = 2 * d i) (ν : Fin (l + 1) → Multiset I)
    (x : ∀ j, KLRAlgebra Q (ν j)) (hx : ∀ j, x j ∈ KLRAlgebra.grading c Q (ν j) 0) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k x) ∈ grading c d Q lam (∑ j, ν j) 0 := by
  have e : ofTensorKLR Q lam ν (PiTensorProduct.tprod k x) =
      (List.ofFn fun j => ofTensorKLR.segmentHom Q lam ν j (x j)).prod :=
    PiTensorProduct.liftNonUnitalAlgHom_tprod _ _ _
  rw [e]
  refine List.prod_induction _ (fun a b ha hb => ?_) (one_mem_grading Q lam c d) ?_
  · simpa using mul_mem_grading Q lam c d ha hb
  · intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    exact blockHom_mem_grading Q lam c d hcd _ (hx j)

end StendhalAlgebra

end KLR

/-
The foams of a strand in `nFoam•` are the cohomology of a Grassmannian.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.DigonPartitions
import Canon.Lemmas.FurtherTheory.FoamCategories.NFoam.SheetSpan
import Canon.Lemmas.FurtherTheory.FoamCategories.NFoam.SheetedRelations
import Canon.Lemmas.FoamCategories.Comparison.BulletScalars

/-!
# The foams of a strand in `nFoam•`

The foams from a strand labelled `a` to itself have a basis over a field of characteristic zero: the
Schur functions of the partitions with at most `a` parts, each at most `n - a`. It is the basis of
Schubert classes of the cohomology of the Grassmannian of `a`-planes in `n`-space.

* `FurtherTheory.boxSheet`: a sheet with the Schur function of a partition of the box.
* `FurtherTheory.exists_sum_boxSheet`: these span the foams of the strand.
* `FurtherTheory.eq_zero_of_sum_boxSheet`: they are independent.
* `FurtherTheory.existsUnique_sum_boxSheet`: every foam is a unique combination of them.
-/

universe u

open PresentedBicategory FoamCat

noncomputable section

namespace FurtherTheory

variable {k : Type u} [CommRing k] {n a : ℕ}

variable (k n) in
/-- A sheet on a strand labelled `a` with the Schur function of a partition of the box of `a` rows
and `n - a` columns. -/
def boxSheet (a : ℕ) (α : Fin a → Fin (n - a + 1)) : FoamCell k :=
  facetDecor k [] a [] (columnSchur k a (colLengths (fun i => (α i : ℕ)) (n - a)))

/-- The Schur functions on a strand vanish outside the box. -/
theorem schurSheet_mem_box : ∀ {l : List ℕ}, l.Pairwise (· > ·) → 0 < l.length → l.length ≤ n →
    schurSheet k [] l [] ∈
      Submodule.span k (Set.range fun α : boxPartitions l.length (n - l.length) =>
          boxSheet k n l.length α) ⊔
        ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
          (some [l.length]) [] []
  | M :: l, h, _, hn => by
    have h0 : expPart (M :: l) 0 = M - l.length := by simp [expPart]
    have hlen := length_le_of_pairwise h
    have hle (i) : expPart (M :: l) i ≤ M - l.length := h0 ▸ expPart_antitone h (Fin.zero_le i)
    simp only [List.length_cons] at hn ⊢
    rcases Nat.lt_or_ge M n with hM | hM
    · have hbox (i) : expPart (M :: l) i ≤ n - (l.length + 1) := (hle i).trans (by omega)
      refine Submodule.mem_sup_left (Submodule.subset_span
        ⟨⟨fun i => ⟨expPart (M :: l) i, Nat.lt_succ_of_le (hbox i)⟩, Finset.mem_filter.2
          ⟨Finset.mem_univ _, fun i j hij => Fin.mk_le_mk.2 (expPart_antitone h hij)⟩⟩, ?_⟩)
      exact congrArg (facetDecor k [] (l.length + 1) [])
        (columnSchur_colLengths_congr (k := k) (l.length + 1) hbox (expPart_le h))
    · have e := schurSheet_mem_bulletIdeal (k := k) hn [] [] (expPart (M :: l)) (expPart_antitone h)
        (by rw [h0]; omega)
      rw [columnSchur_colLengths_congr _ (fun i => expPart_antitone h (Fin.zero_le i))
        (expPart_le h)] at e
      have ho : eraseZeros ([] ++ [l.length + 1] ++ []) = [l.length + 1] := by simp [eraseZeros]
      rw [ho] at e
      exact Submodule.mem_sup_right e

/-- **The foams of a strand in `nFoam•` are combinations of the Schur functions of a box.** -/
theorem exists_sum_boxSheet [IsDomain k] (ha : 0 < a) (hn : a ≤ n) {ρ : FoamCell k}
    (hρ : ρ ∈ foamCells k n (some [a]) [] []) :
    ∃ c : boxPartitions a (n - a) → k, ρ - ∑ α, c α • boxSheet k n a α ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
        (some [a]) [] [] := by
  obtain ⟨P, e⟩ := exists_decoration ha hn hρ
  have hP := facetDecor_mem_schurSpan (n := n) a [] [] P hn
  have ho : eraseZeros ([] ++ [a] ++ []) = [a] := by simp [eraseZeros, ha.ne']
  have hle : schurSpan k n [] a [] ≤
      Submodule.span k (Set.range fun α : boxPartitions a (n - a) => boxSheet k n a α) ⊔
        ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
          (some [a]) [] [] := by
    refine sup_le (Submodule.span_le.2 ?_) (le_sup_of_le_right ?_)
    · rintro _ ⟨l, hl, rfl, rfl⟩
      exact schurSheet_mem_box hl ha hn
    · rw [ho]
      exact ideal_le_of_rel_subset (fun _ _ _ => Set.subset_union_left) _ _ _
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hle hP)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hy
  refine ⟨c, ?_⟩
  have h := add_mem e.sub_mem_bulletIdeal hz
  rwa [← hyz, ← sub_sub, sub_add_cancel] at h

variable {K : Type u} [Field K] [CharZero K]

/-- **The Schur functions of the box are independent on a strand of `nFoam•`.** -/
theorem eq_zero_of_sum_boxSheet (ha : 0 < a) (hn : a ≤ n)
    (c : boxPartitions a (n - a) → K) (h : ∑ α, c α • boxSheet K n a α ∈
      ideal K (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel K n)
        (some [a]) [] []) :
    c = 0 := by
  classical
  funext β
  have hna : n - a + a ≤ n := by omega
  have ho : some (eraseZeros [n - a] ++ [a] ++ eraseZeros []) =
      some (eraseZeros ([] ++ [n - a, a] ++ [])) := by
    by_cases h : n - a = 0 <;> simp [eraseZeros, ha.ne', h]
  have h₁ := Sheeted.beside_mem_ideal [n - a] []
    (fun hx h => Sheeted.beside_mem_bulletFoamRel _ _ hx h) (x := []) (y := []) rfl h
  rw [ho, ← wordAct_splitWord (n := n) [] (n - a) a []] at h₁
  have h₂ := whisk_mem_ideal (mergeWord [] (n - a) a) (splitWord [] (n - a) a) h₁
  simp only [List.map_nil, List.append_nil] at h₂
  have h₃ := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' (schurCupCap_mem (k := K)
    (L := []) (R := []) hna fun i => (β.1 i : ℕ)).2 h₂) (pieceCell_cap_mem [] (n - a) a [] hna)
  have e : FoamEq K n (some (eraseZeros ([] ++ [n - a + a] ++ []))) [] []
      (∑ α : boxPartitions a (n - a), c α • (schurCup K [] (n - a) a [] (fun i => β.1 i) *
        schurCap K [] (n - a) a [] fun i => α.1 i)) (∑ α, c α • if α = β then 1 else 0) :=
    FoamEq.sum _ fun α _ => by
      have e := schurCup_mul_schurCap_eq (k := K) (L := []) (R := []) hna α.2 β.2
      exact (e.trans (.of_eq (if_congr Subtype.ext_iff.symm rfl rfl))).smul (c α)
  refine (hasScalarEnd_replicate (k := K) (n := n) (by omega) 1).eq_zero _ ?_
  have e₁ : schurCup K [] (n - a) a [] (fun i => (β.1 i : ℕ)) *
      whisk K (mergeWord [] (n - a) a) (splitWord [] (n - a) a)
        (Sheeted.beside K [n - a] [] (∑ α, c α • boxSheet K n a α)) *
          pieceCell K [] (.cap (n - a) a) [] =
      ∑ α : boxPartitions a (n - a), c α • (schurCup K [] (n - a) a [] (fun i => β.1 i) *
        schurCap K [] (n - a) a [] fun i => α.1 i) := by
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      boxSheet, Sheeted.beside_facetDecor, schurCap, mul_assoc]
    rfl
  have h₄ := sub_mem (e₁ ▸ h₃) e.sub_mem_bulletIdeal
  rw [sub_sub_cancel] at h₄
  have e₂ : eraseZeros ([] ++ [n - a + a] ++ []) = List.replicate 1 n := by
    simp [eraseZeros, Nat.sub_add_cancel hn]
    omega
  rw [e₂] at h₄
  simpa using h₄

/-- **The foams of a strand in `nFoam•` are the cohomology of a Grassmannian**: each is a unique
combination of the Schur functions of the box. -/
theorem existsUnique_sum_boxSheet (ha : 0 < a) (hn : a ≤ n) {ρ : FoamCell K}
    (hρ : ρ ∈ foamCells K n (some [a]) [] []) :
    ∃! c : boxPartitions a (n - a) → K, ρ - ∑ α, c α • boxSheet K n a α ∈
      ideal K (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel K n)
        (some [a]) [] [] := by
  obtain ⟨c, hc⟩ := exists_sum_boxSheet ha hn hρ
  refine ⟨c, hc, fun d hd => sub_eq_zero.1 (eq_zero_of_sum_boxSheet ha hn (d - c) ?_)⟩
  have h := sub_mem hc hd
  rw [sub_sub_sub_cancel_left] at h
  simpa [sub_smul] using h

end FurtherTheory

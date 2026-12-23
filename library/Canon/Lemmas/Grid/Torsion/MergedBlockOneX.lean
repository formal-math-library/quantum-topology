/-
The counts of rectangles with one `X` on the two copies inside a merged block.
-/
import Canon.Lemmas.Grid.Torsion.DegreePart
import Canon.Lemmas.Grid.Torsion.Induced
import Canon.Lemmas.Grid.Torsion.MergedBlock
import Canon.Lemmas.Grid.Torsion.OneX

/-!
# The counts with one `X` at a merged block

In the setting of `Canon.Lemmas.Grid.Torsion.MergedBlock`, let `D` be a union of components of
`G`.  The count of the rectangles with one mark, in a column of `D`, commutes with the
differential, and in the coordinates of the two copies it is the triangular matrix with the
count of `G` on the diagonal and, off it, the variable of the column `c` if `c` lies in `D`.

For `c` outside `D` the first diagonal entry is computed on the rectangles.  For the set of all
columns it is the part of degree one of the identity of the filtered complexes given by the map
of `Grid.Diagram.BlockTwo.exists_insertEmbed`.

## Main definitions

* `Grid.Diagram.blockOneX`: the count with one mark in the columns of `D`.

## Main results

* `Grid.Diagram.blockOneX_comm`: it is a chain map.
* `Grid.Diagram.stabProj_blockOneX_blockSnd`, `Grid.Diagram.stabProj_self_blockOneX`: the entries
  off the diagonal and the second diagonal entry.
* `Grid.Diagram.exists_homotopy_blockOneX_univ`, `Grid.Diagram.isInduced_blockOneX`: the first
  diagonal entry and the matrix on homology.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n l l' : ℕ}

/-- A map homotopic to an inducing one induces the same map. -/
theorem IsInduced.of_homotopic {n' : ℕ} {G : Diagram n} {m : Fin (l + 1) → Fin n}
    {G' : Diagram n'} {m' : Fin (l' + 1) → Fin n'} {φ ψ H : Gens n →ₗ[ZMod 2] Gens n'}
    {F : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    (h : IsInduced G m G' m' φ F) (hH : collapseRel m ≤ (collapseRel m').comap H)
    (hd : ∀ z, ψ z - φ z - (H (G.countOp (ZMod 2) ∅ 0 z) + G'.countOp (ZMod 2) ∅ 0 (H z)) ∈
      collapseRel m') :
    IsInduced G m G' m' ψ F := fun z hz => by
  obtain ⟨hφ, he⟩ := h z hz
  have hq : (Submodule.Quotient.mk (ψ z) : Gens n' ⧸ collapseRel m') =
      Submodule.Quotient.mk (φ z) + G'.collapsedBoundary m' (Submodule.Quotient.mk (H z)) := by
    rw [collapsedBoundary, Submodule.mapQ_apply, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    have hdz : G.countOp (ZMod 2) ∅ 0 z ∈ collapseRel m := (Submodule.Quotient.mk_eq_zero _).1 hz
    have h1 := add_mem (hd z) (Submodule.mem_comap.1 (hH hdz))
    convert h1 using 1
    abel
  refine ⟨?_, he.trans ((Submodule.Quotient.eq _).2
    ⟨Submodule.Quotient.mk (H z), ?_⟩)⟩
  · rw [hq, map_add, hφ, zero_add]
    generalize (Submodule.Quotient.mk (H z) : Gens n' ⧸ collapseRel m') = y
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      rw [collapsedBoundary, Submodule.mapQ_apply, Submodule.mapQ_apply,
        show G'.countOp (ZMod 2) ∅ 0 (G'.countOp (ZMod 2) ∅ 0 y) = 0 from
          LinearMap.congr_fun (G'.countOp_zero_comp_self ∅) y, Submodule.Quotient.mk_zero]
  · show _ = (Submodule.Quotient.mk (φ z) : Gens n' ⧸ collapseRel m') -
      Submodule.Quotient.mk (ψ z)
    rw [hq, sub_add_cancel_left]
    exact (ZModModule.neg_eq_self (G'.collapsedBoundary m' (Submodule.Quotient.mk (H z)))).symm

/-- Half of the second degree of a placement, as a multi-degree in one direction. -/
def halfLevel {N : ℕ} (O σ : Fin N → Fin N) (g : Equiv.Perm (Fin N) × (Fin N → ℕ)) :
    Unit → ℚ :=
  fun _ => ((placementDegree O σ g).2 : ℚ) / 2

/-- The marks in a rectangle measure the loss of the half level. -/
theorem halfLevel_tgt {N : ℕ} (H : Diagram N) (σ : Equiv.Perm (Fin N)) (r : EmptyRectB N)
    (μ : Fin N → ℕ) (u : Unit) :
    halfLevel H.O σ (r.src, μ) u =
      halfLevel H.O σ (r.tgt, μ + H.chainExponent r.rect.chain) u +
        ((∑ i, r.rect.chain (i, σ i) : ℤ) : ℚ) := by
  have h1 := maslovSum_src_sub_tgt H.O r
  have h2 := maslovSum_src_sub_tgt σ r
  have he : ∑ i, ((H.chainExponent r.rect.chain i : ℕ) : ℤ) =
      ∑ i, r.rect.chain (i, H.O i) :=
    Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (r.rect.chain_nonneg _)
  have h : (placementDegree H.O σ (r.src, μ)).2 =
      (placementDegree H.O σ (r.tgt, μ + H.chainExponent r.rect.chain)).2 +
        2 * ∑ i, r.rect.chain (i, σ i) := by
    simp only [placementDegree, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, he]
    linarith
  simp only [halfLevel, h]
  push_cast
  ring

/-- The count of all empty rectangles lowers the half level by integers. -/
theorem intLowers_halfLevel_rectOp {N : ℕ} (H : Diagram N) (σ : Equiv.Perm (Fin N)) :
    IntLowers (halfLevel H.O σ) (halfLevel H.O σ) (H.rectOp (ZMod 2) (fun _ => 1) ∅) := by
  rintro ⟨x, μ⟩ g' hg
  rw [H.rectOp_empty_single, Finsupp.finsetSum_apply] at hg
  obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  rw [Finsupp.single_apply] at hne
  split_ifs at hne with he
  · subst he
    refine ⟨fun _ => (∑ i, r.rect.chain (i, σ i)).toNat, fun u => ?_⟩
    rw [← (Finset.mem_filter.1 hr).2, H.halfLevel_tgt σ r μ u, ← Int.cast_natCast,
      Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => r.rect.chain_nonneg _)]
  · exact absurd rfl hne

/-- The parts of degree zero and one of the count of all empty rectangles for the half level. -/
theorem partMap_halfLevel_rectOp {N : ℕ} (H : Diagram N) (σ : Equiv.Perm (Fin N)) :
    partMap (halfLevel H.O σ) (halfLevel H.O σ) 0 (H.rectOp (ZMod 2) (fun _ => 1) ∅) =
        H.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
          (fun r => (fun i => r.chain (i, σ i)) = 0) RectB.chain ∧
      partMap (halfLevel H.O σ) (halfLevel H.O σ) (Pi.single () 1)
          (H.rectOp (ZMod 2) (fun _ => 1) ∅) =
        ∑ k, H.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
          (fun r => (fun i => r.chain (i, σ i)) = Pi.single k 1) RectB.chain := by
  classical
  have key : ∀ (v : ℤ) (δ : Unit → ℚ), δ () = v → ∀ (r : EmptyRectB N) (μ : Fin N → ℕ),
      (halfLevel H.O σ (r.tgt, μ + H.chainExponent r.rect.chain) + δ = halfLevel H.O σ (r.src, μ) ↔
        ∑ i, r.rect.chain (i, σ i) = v) := by
    intro v δ hδ r μ
    rw [funext_iff]
    refine ⟨fun h => ?_, fun h u => ?_⟩
    · have h' := h ()
      rw [Pi.add_apply, H.halfLevel_tgt σ r μ (), add_right_inj, hδ] at h'
      exact_mod_cast h'.symm
    · rw [Pi.add_apply, H.halfLevel_tgt σ r μ u, hδ, h]
  have hsrc : ∀ (v : ℤ) (δ : Unit → ℚ), δ () = v →
      ∀ (x : Equiv.Perm (Fin N)) (μ : Fin N → ℕ),
        partMap (halfLevel H.O σ) (halfLevel H.O σ) δ (H.rectOp (ZMod 2) (fun _ => 1) ∅)
            (Finsupp.single (x, μ) 1) =
          ∑ r ∈ univ.filter (fun r : EmptyRectB N => r.src = x),
            if ∑ i, r.rect.chain (i, σ i) = v then
              Finsupp.single (r.tgt, μ + H.chainExponent r.rect.chain) 1 else 0 := by
    intro v δ hδ x μ
    rw [partMap_single, H.rectOp_empty_single, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain rfl := (Finset.mem_filter.1 hr).2
    simp only [one_mul, Units.val_one, Int.cast_one]
    rw [keepMap_single]
    by_cases h : ∑ i, r.rect.chain (i, σ i) = v
    · rw [if_pos h, if_pos ((key v δ hδ r μ).2 h)]
    · rw [if_neg h, if_neg ((key v δ hδ r μ).not.2 h)]
  have hone : ∀ (r : EmptyRectB N) (μ : Fin N → ℕ), (1 : ZMod 2) •
      H.chainTermOn (ZMod 2) ∅ μ r.rect.chain r.tgt =
        Finsupp.single (r.tgt, μ + H.chainExponent r.rect.chain) 1 := fun r μ => by
    rw [one_smul, chainTermOn, if_pos fun c hc => absurd hc (Finset.notMem_empty c)]
  refine ⟨lhom_ext_single_one fun x μ => ?_, lhom_ext_single_one fun x μ => ?_⟩
  · rw [hsrc 0 0 (by simp), weightedChainOp_single]
    refine Finset.sum_congr rfl fun r _ => if_congr ?_ (hone r μ).symm rfl
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => r.rect.chain_nonneg _, funext_iff]
    simp
  · rw [hsrc 1 (Pi.single () 1) (by simp), LinearMap.sum_apply]
    simp only [weightedChainOp_single, hone]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hex : ∃ k, (fun i => r.rect.chain (i, σ i)) = Pi.single k 1
    · obtain ⟨k, hk⟩ := hex
      rw [Finset.sum_eq_single k (fun k' _ hk' => if_neg fun h => hk' ?_)
          (fun h => absurd (Finset.mem_univ k) h), if_pos hk, if_pos]
      · rw [Finset.sum_congr rfl fun i _ => congrFun hk i, Finset.sum_pi_single']
        simp
      · have h' := congrFun (h.symm.trans hk) k'
        rw [Pi.single_eq_same] at h'
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at h'
        exact one_ne_zero h'
    · rw [Finset.sum_eq_zero fun k _ => if_neg fun h => hex ⟨k, h⟩, if_neg fun h => hex ?_]
      obtain ⟨k, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ i, r.rect.chain (i, σ i) ≠ 0 by omega)
      have hk := (r.rect.chain_eq_zero_or_eq_one (k, σ k)).resolve_left hne
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk, add_eq_left,
        Finset.sum_eq_zero_iff_of_nonneg fun i _ => r.rect.chain_nonneg _] at h
      refine ⟨k, funext fun i => ?_⟩
      rcases eq_or_ne i k with rfl | hi
      · rw [Pi.single_eq_same, hk]
      · rw [Pi.single_eq_of_ne hi, h i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)]

variable (G : Diagram n) (H : Diagram (n + 1)) (c : Fin n)

/-- The count of the rectangles with one mark, in a column of `D`. -/
noncomputable def blockOneX (D : Finset (Fin n)) : Gens (n + 1) →ₗ[ZMod 2] Gens (n + 1) :=
  ∑ i ∈ D, G.blockPart H c (Pi.single (c.succ.succAbove i) 1)

/-- The count with one mark commutes with the variables. -/
theorem blockOneX_mulVar (D : Finset (Fin n)) (i : Fin (n + 1)) (z : Gens (n + 1)) :
    G.blockOneX H c D (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ i (G.blockOneX H c D z) := by
  simp only [blockOneX, LinearMap.sum_apply, G.blockPart_mulVar, map_sum]

/-- The values of a single mark of an old column on the old columns. -/
theorem single_succAbove_apply (i k : Fin n) :
    (Pi.single (c.succ.succAbove i) (1 : ℤ) : Fin (n + 1) → ℤ) (c.succ.succAbove k) =
      (Pi.single i (1 : ℤ) : Fin n → ℤ) k := by
  rw [Pi.single_apply, Pi.single_apply]
  exact if_congr Fin.succAbove_right_inj rfl rfl

variable {H c} (hO : H.O = insertPoint c.succ (G.X c).castSucc G.O)

include hO in
/-- The projection and a count with one mark outside the column `c`. -/
theorem stabProj_blockOneX {D : Finset (Fin n)} (hc : c ∉ D) (q : Fin n) (z : Gens (n + 1)) :
    stabProj (ZMod 2) c.succ c (G.X c) q (G.blockOneX H c D z) =
      G.oneXOp D (stabProj (ZMod 2) c.succ c (G.X c) q z) := by
  simp only [blockOneX, oneXOp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact G.stabProj_blockPart c hO _ _ (single_succAbove_apply c i)
    (Pi.single_eq_of_ne (Fin.succAbove_ne _ _).symm _)
    (Pi.single_eq_of_ne (fun h : c = i => hc (h ▸ hi)) _) q z

include hO in
/-- The relations of one mark and the differential. -/
theorem blockPart_single_comm (i : Fin n) (z : Gens (n + 1)) :
    (G.blockPart H c (Pi.single (c.succ.succAbove i) 1) (G.blockPart H c 0 z) +
        G.blockPart H c 0 (G.blockPart H c (Pi.single (c.succ.succAbove i) 1) z) =
      mulVar (ZMod 2) _ (c.succ.succAbove (G.O.symm (G.X i))) z +
        mulVar (ZMod 2) _ (c.succ.succAbove i) z) ∧
    G.blockPart H c (Pi.single (c.succ.succAbove i) 1) (G.blockOp H c (0, 1) z) +
        G.blockOp H c (0, 1) (G.blockPart H c (Pi.single (c.succ.succAbove i) 1) z) +
      (G.blockOp H c (Pi.single (c.succ.succAbove i) 1, 1) (G.blockPart H c 0 z) +
        G.blockPart H c 0 (G.blockOp H c (Pi.single (c.succ.succAbove i) 1, 1) z)) =
      if i = c then mulVar (ZMod 2) _ (c.succ.succAbove c) z else 0 := by
  have hn : 2 ≤ n + 1 := by have := c.isLt; omega
  have hσ : G.blockMarks c (c.succ.succAbove i) = (G.X c).castSucc.succAbove (G.X i) :=
    insertPoint_apply_succAbove _ _ _ _
  have hz2 : (G.X c).castSucc ≠ G.blockMarks c (c.succ.succAbove i) :=
    hσ ▸ (Fin.succAbove_ne _ _).symm
  have hO' : H.O.symm (G.blockMarks c (c.succ.succAbove i)) =
      c.succ.succAbove (G.O.symm (G.X i)) := by
    rw [Equiv.symm_apply_eq, hO, insertPoint_apply_succAbove, Equiv.apply_symm_apply, hσ]
  have hz1 : c.castSucc = c.succ.succAbove i ↔ i = c :=
    ⟨fun h => Fin.succAbove_right_injective (h.symm.trans (Fin.succAbove_succ_self c).symm),
      fun h => h ▸ (Fin.succAbove_succ_self i).symm⟩
  obtain ⟨h0, h1, h2⟩ := H.markedOp_comp_single (G.blockMarks c)
    (c.castSucc, (G.X c).castSucc) c.succ hn (c.succ.succAbove i)
  rw [if_neg hz2, hO', dropVar_of_ne (Fin.succAbove_ne _ _),
    dropVar_of_ne (Fin.succAbove_ne _ _)] at h0
  rw [if_neg hz2, dropVar_of_ne (Fin.succAbove_ne _ _), zero_add] at h1
  have e0 := LinearMap.congr_fun h0 z
  have e1 := LinearMap.congr_fun h1 z
  have e2 := LinearMap.congr_fun h2 z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, ite_apply,
    apply_ite (DFunLike.coe), hz1] at e0 e1 e2
  unfold blockPart blockOp
  simp only [LinearMap.add_apply, map_add]
  revert e0 e1 e2
  generalize H.markedOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ (0, 0) = A₀,
    H.markedOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ (0, 1) = A₁,
    H.markedOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ
      (Pi.single (c.succ.succAbove i) 1, 0) = B₀,
    H.markedOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ
      (Pi.single (c.succ.succAbove i) 1, 1) = B₁
  intro e2 e0 e1
  refine ⟨?_, ?_⟩
  · calc _ = (B₀ (A₀ z) + A₀ (B₀ z)) + ((B₁ (A₀ z) + B₀ (A₁ z)) + (A₁ (B₀ z) + A₀ (B₁ z))) +
          (B₁ (A₁ z) + A₁ (B₁ z)) := by abel
      _ = _ := by
        rw [e0, e1, e2, add_zero]
        by_cases hi : i = c
        · subst hi
          simp
        · simp [hi]
  · calc _ = ((B₁ (A₀ z) + B₀ (A₁ z)) + (A₁ (B₀ z) + A₀ (B₁ z))) +
          ((B₁ (A₁ z) + A₁ (B₁ z)) + (B₁ (A₁ z) + A₁ (B₁ z))) := by abel
      _ = _ := by
        rw [e1, e2, add_zero, add_zero]
        split_ifs with hi
        · subst hi
          rfl
        · rfl

/-- The count with the marks of the blocked square and of one old column: the homotopy between
the composites of the two counts. -/
theorem blockPart_self_single (i : Fin n) (z : Gens (n + 1)) :
    G.blockPart H c (Pi.single (c.succ.succAbove i) 1) (G.blockPart H c (Pi.single c.succ 1) z) +
        G.blockPart H c (Pi.single c.succ 1)
          (G.blockPart H c (Pi.single (c.succ.succAbove i) 1) z) +
      (G.blockPart H c (Pi.single c.succ 1 + Pi.single (c.succ.succAbove i) 1)
          (G.blockPart H c 0 z) +
        G.blockPart H c 0
          (G.blockPart H c (Pi.single c.succ 1 + Pi.single (c.succ.succAbove i) 1) z)) = 0 := by
  have hn : 2 ≤ n + 1 := by have := c.isLt; omega
  have h := fun o S hS => LinearMap.congr_fun (H.markedOp_comp_pair (G.blockMarks c)
    (c.castSucc, (G.X c).castSucc) c.succ hn (Fin.succAbove_ne c.succ i).symm o S hS) z
  have a := h 0 {0} (fun a ha hb => by simp at ha hb ⊢; omega)
  have b := h 1 {0, 1} (fun a ha _ => ha)
  have d := h 2 {1} (fun a ha hb => by simp at ha hb ⊢; omega)
  simp only [Finset.sum_singleton, Finset.sum_pair (show (0 : ℤ) ≠ 1 from zero_ne_one), sub_zero,
    sub_self, show (2 : ℤ) - 1 = 1 from rfl, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] at a b d
  simp only [blockPart, blockOp, LinearMap.add_apply, map_add]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) (congrArg₂ (· + ·) a b) d).trans (by simp))
  abel

include hO in
/-- **The count with one mark in a union of components is a chain map.** -/
theorem blockOneX_comm {D : Finset (Fin n)} (hD : ∀ i, i ∈ D ↔ G.next i ∈ D)
    (z : Gens (n + 1)) :
    G.blockOneX H c D (G.blockPart H c 0 z) = G.blockPart H c 0 (G.blockOneX H c D z) := by
  have hperm : ∑ i ∈ D, mulVar (ZMod 2) _ (c.succ.succAbove (G.O.symm (G.X i))) z =
      ∑ i ∈ D, mulVar (ZMod 2) _ (c.succ.succAbove i) z :=
    Finset.sum_equiv G.next.symm (fun i => by simpa using (hD (G.next.symm i)).symm) fun _ _ => rfl
  rw [← sub_eq_zero, ZModModule.sub_eq_add]
  simp only [blockOneX, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => (G.blockPart_single_comm hO i z).1, Finset.sum_add_distrib,
    hperm, gens_add_self]

include hO in
/-- The count with one mark on the second copy, in the first coordinate. -/
theorem stabProj_blockOneX_blockSnd (D : Finset (Fin n)) (q : Fin n) (u : Gens n) :
    stabProj (ZMod 2) c.succ c (G.X c) q (G.blockOneX H c D (G.blockSnd H c u)) =
      if c ∈ D then mulVar (ZMod 2) _ c u else 0 := by
  simp only [blockOneX, LinearMap.sum_apply, map_sum, blockSnd, LinearMap.comp_apply]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Finset.sum_ite_eq' D c fun _ => mulVar (ZMod 2) _ c u)
  have h := congrArg (stabProj (ZMod 2) c.succ c (G.X c) q)
    (G.blockPart_single_comm hO i (stabEmbed (ZMod 2) c.succ c (G.X c) u)).2
  simp only [map_add, G.stabProj_blockOp_one, G.stabProj_blockPart_zero c hO, map_zero,
    add_zero] at h
  rw [h, apply_ite (stabProj (ZMod 2) c.succ c (G.X c) q), stabProj_mulVar_succAbove,
    stabProj_stabEmbed, map_zero]

include hO in
/-- The second coordinate of the count with one mark, up to a homotopy. -/
theorem stabProj_self_blockOneX (D : Finset (Fin n)) (q : Fin n) (z : Gens (n + 1)) :
    stabProj (ZMod 2) c.succ c (G.X c) q
        (G.blockPart H c (Pi.single c.succ 1) (G.blockOneX H c D z)) =
      stabProj (ZMod 2) c.succ c (G.X c) q
          (G.blockOneX H c D (G.blockPart H c (Pi.single c.succ 1) z)) +
        (stabProj (ZMod 2) c.succ c (G.X c) q
            (∑ i ∈ D, G.blockPart H c (Pi.single c.succ 1 + Pi.single (c.succ.succAbove i) 1)
              (G.blockPart H c 0 z)) +
          G.countOp (ZMod 2) ∅ 0 (stabProj (ZMod 2) c.succ c (G.X c) q
            (∑ i ∈ D, G.blockPart H c (Pi.single c.succ 1 + Pi.single (c.succ.succAbove i) 1)
              z))) := by
  rw [← G.stabProj_blockPart_zero c hO, ← sub_eq_zero, ZModModule.sub_eq_add, ← map_add,
    ← map_add, ← map_add]
  simp only [blockOneX, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
  rw [← map_zero (stabProj (ZMod 2) c.succ c (G.X c) q),
    ← Finset.sum_eq_zero fun i (_ : i ∈ D) => G.blockPart_self_single (H := H) i z]
  simp only [map_sum, map_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

variable (c) in
/-- The count of the marks with all the variables recorded, for marks that avoid the blocked
square or contain it once. -/
theorem weightedChainOp_blockMarks_eq (hO : H.O = insertPoint c.succ (G.X c).castSucc G.O)
    (v : Fin (n + 1) → ℤ) :
    (v c.succ = 0 → H.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
        (fun r => (fun i => r.chain (i, G.blockMarks c i)) = v) RectB.chain =
      G.blockPart H c v) ∧
    (v c.succ = 1 → H.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
        (fun r => (fun i => r.chain (i, G.blockMarks c i)) = v) RectB.chain =
      mulVar (ZMod 2) _ c.succ ∘ₗ G.blockPart H c v) := by
  have hOp : H.O c.succ = G.blockMarks c c.succ := by
    rw [hO, blockMarks, insertPoint_apply_self, insertPoint_apply_self]
  refine ⟨fun hv => lhom_ext_single_one fun x μ => ?_, fun hv => lhom_ext_single_one fun x μ => ?_⟩
  · rw [blockPart_eq, weightedChainOp_single, weightedChainOp_single]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [Function.update_eq_self_iff.2 (by rw [hOp, congrFun h c.succ, hv])]
    · rfl
  · rw [LinearMap.comp_apply, blockPart_eq, weightedChainOp_single, weightedChainOp_single,
      map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · have h1 : r.rect.chain (c.succ, H.O c.succ) = 1 := by rw [hOp, congrFun h c.succ, hv]
      simp only [chainTermOn, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, if_true,
        one_smul, mulVar_single]
      rw [add_assoc, H.chainExponent_update_add_single c.succ h1]
    · rw [map_zero]

include hO in
/-- The parts of degree zero and one of the count of all empty rectangles at the block. -/
theorem partMap_blockMarks_rectOp :
    partMap (halfLevel H.O (G.blockMarks c)) (halfLevel H.O (G.blockMarks c)) 0
        (H.rectOp (ZMod 2) (fun _ => 1) ∅) = G.blockPart H c 0 ∧
      partMap (halfLevel H.O (G.blockMarks c)) (halfLevel H.O (G.blockMarks c)) (Pi.single () 1)
          (H.rectOp (ZMod 2) (fun _ => 1) ∅) =
        mulVar (ZMod 2) _ c.succ ∘ₗ G.blockPart H c (Pi.single c.succ 1) +
          G.blockOneX H c Finset.univ := by
  rw [(H.partMap_halfLevel_rectOp _).1, (H.partMap_halfLevel_rectOp _).2,
    Fin.sum_univ_succAbove _ c.succ, (G.weightedChainOp_blockMarks_eq c hO 0).1 rfl,
    (G.weightedChainOp_blockMarks_eq c hO _).2 (Pi.single_eq_same _ _)]
  refine ⟨rfl, congrArg _ (Finset.sum_congr rfl fun i _ => ?_)⟩
  exact (G.weightedChainOp_blockMarks_eq c hO _).1
    (Pi.single_eq_of_ne (Fin.succAbove_ne _ _).symm _)

/-- The projection keeps the half level. -/
theorem stabProj_halfLevel {g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)}
    {g' : Equiv.Perm (Fin n) × (Fin n → ℕ)} {q : Fin n}
    (hO : H.O = insertPoint c.succ (G.X c).castSucc G.O)
    (h : stabProj (ZMod 2) c.succ c (G.X c) q (Finsupp.single g 1) g' ≠ 0) :
    halfLevel G.O G.X g' = halfLevel H.O (G.blockMarks c) g := by
  classical
  obtain ⟨y, μ⟩ := g
  by_cases hy : y c.succ = (G.X c).succ
  · rw [stabProj_single_of_eq _ _ _ _ _ hy, Finsupp.single_apply] at h
    split_ifs at h with he
    · subst he
      have hd := placementDegree_insertPoint G.O G.X c (G.X c) (Or.inl rfl) (Or.inl rfl)
        (removePoint c.succ (G.X c).succ y) (fun i => μ (c.succ.succAbove i)) (μ c.succ)
      rw [insertPoint_removePoint _ _ _ hy, show (Fin.insertNth c.succ (μ c.succ)
        fun i => μ (c.succ.succAbove i) : Fin (n + 1) → ℕ) = μ from
          Fin.insertNth_self_removeNth c.succ μ] at hd
      have hsum : ∑ i, (((μ (c.succ.succAbove i) + if i = q then μ c.succ else 0) : ℕ) : ℤ) =
          ∑ i, (μ (c.succ.succAbove i) : ℤ) + μ c.succ := by
        simp [Finset.sum_add_distrib]
      refine funext fun _ => ?_
      simp only [halfLevel, hO, blockMarks, hd]
      simp only [placementDegree, hsum, Prod.snd_sub, if_neg Fin.castSucc_lt_succ.ne, zero_sub,
        neg_zero, zero_add]
      push_cast
      ring
    · exact absurd rfl h
  · rw [stabProj_single_of_ne _ _ _ _ _ hy] at h
    exact absurd rfl h

variable {m : Fin (l + 1) → Fin n} {m₁ : Fin (l' + 1) → Fin (n + 1)}
  (hm₁ : Set.range m₁ = insert c.succ (c.succ.succAbove '' Set.range m))
  (hB : H.BlockTwo c.succ c (G.X c))

include hO hm₁ hB in
/-- **The first diagonal entry for all the columns**, up to homotopy and to the difference of the
variables of the column `c` and of the first mark. -/
theorem exists_homotopy_blockOneX_univ :
    ∃ ψ L : Gens n →ₗ[ZMod 2] Gens n, collapseRel m ≤ (collapseRel m).comap ψ ∧
      collapseRel m ≤ (collapseRel m).comap L ∧
      (∀ x, ψ (G.countOp (ZMod 2) ∅ 0 x) = G.countOp (ZMod 2) ∅ 0 (ψ x)) ∧
      ∀ x, stabProj (ZMod 2) c.succ c (G.X c) (m 0)
            (G.blockOneX H c Finset.univ (G.blockFst H c x)) + G.oneXOp Finset.univ x +
          (mulVar (ZMod 2) _ c (ψ x) + mulVar (ZMod 2) _ (m 0) (ψ x)) +
        (L (G.countOp (ZMod 2) ∅ 0 x) + G.countOp (ZMod 2) ∅ 0 (L x)) ∈ collapseRel m := by
  obtain ⟨f, hfd, hfV, hfs, hfπ, -⟩ :=
    hB.exists_insertEmbed hO (X := G.X) rfl (t := (G.X c).castSucc) (Or.inl rfl)
  set π := stabProj (ZMod 2) c.succ c (G.X c) (m 0) with hπ
  set A := halfLevel G.O G.X with hA
  set A' := halfLevel H.O (G.blockMarks c) with hA'
  have hf : Lowers A A' f := fun g g' hg u => by
    have h := ((Finsupp.mem_supported _ _).1 (hfs g) (Finsupp.mem_support_iff.2 hg)).2
    rw [if_neg Fin.castSucc_lt_succ.ne, add_zero] at h
    simp only [hA, hA', halfLevel]
    have h' : ((placementDegree H.O (insertPoint c.succ (G.X c).castSucc G.X) g').2 : ℚ) ≤
        ((placementDegree G.O G.X g).2 : ℚ) := by exact_mod_cast h
    exact div_le_div_of_nonneg_right h' (by norm_num)
  have hπd : ∀ g g', π (Finsupp.single g 1) g' ≠ 0 → A g' = A' g := fun g g' h =>
    G.stabProj_halfLevel hO h
  have hπi : IntLowers A' A π := fun g g' h => ⟨0, fun u => by simp [hπd g g' h]⟩
  have hπ1 : partMap A' A (Pi.single () 1) π = 0 :=
    Finsupp.lhom_ext' fun g => LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, partMap_single, LinearMap.zero_apply]
      exact keepMap_eq_zero fun g' h h' => by
        rw [hπd g g' h] at h'
        simpa using congrFun h' ()
  have hcomp : π ∘ₗ f = LinearMap.id := LinearMap.ext fun z => hfπ (m 0) z
  have hπ0 : partMap A' A 0 π = π := partMap_zero_of_degree_eq hπd
  have hf0 : π ∘ₗ partMap A A' 0 f = LinearMap.id := by
    rw [← hπ0, ← partMap_zero_comp hf hπi.lowers, hcomp, partMap_zero_id]
  have hf1 : π ∘ₗ partMap A A' (Pi.single () 1) f = 0 := by
    have h := partMap_comp hf hπi.lowers (Or.inr hπi) ()
    rw [hcomp, hπ1, LinearMap.zero_comp, zero_add, hπ0] at h
    rw [← h]
    refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, partMap_single, LinearMap.zero_apply,
      LinearMap.id_apply]
    refine keepMap_eq_zero fun g' h h' => ?_
    rw [Finsupp.single_apply] at h
    split_ifs at h with he
    · subst he
      simpa using congrFun h' ()
    · exact h rfl
  have hshift : ∀ i : Fin n, ∀ g, A (g.1, g.2 + Pi.single i 1) = A g + fun _ => -1 := fun i g => by
    funext u
    simp only [hA, halfLevel, placementDegree, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib,
      Pi.single_apply]
    simp
    ring
  have hshift' : ∀ i : Fin (n + 1), ∀ g, A' (g.1, g.2 + Pi.single i 1) = A' g + fun _ => -1 :=
    fun i g => by
      funext u
      simp only [hA', halfLevel, placementDegree, Pi.add_apply, Nat.cast_add,
        Finset.sum_add_distrib, Pi.single_apply]
      simp
      ring
  have hV : ∀ (δ : Unit → ℚ) (i : Fin n) (z : Gens n), partMap A A' δ f (mulVar (ZMod 2) _ i z) =
      mulVar (ZMod 2) _ (c.succ.succAbove i) (partMap A A' δ f z) := fun δ i z => by
    have hU : f ∘ₗ mulVar (ZMod 2) _ i = mulVar (ZMod 2) _ (c.succ.succAbove i) ∘ₗ f :=
      LinearMap.ext fun z => hfV i z
    exact LinearMap.congr_fun
      (partMap_comp_lmapDomain (s := fun g => (g.1, g.2 + Pi.single i 1))
        (s' := fun g => (g.1, g.2 + Pi.single (c.succ.succAbove i) 1)) (c := fun _ => (-1 : ℚ))
        (hshift i) (hshift' _) hU δ) z
  set F₀ := partMap A A' 0 f with hF₀
  set F₁ := partMap A A' (Pi.single () 1) f with hF₁
  have hR : ∀ δ, collapseRel m ≤ (collapseRel m₁).comap (partMap A A' δ f) := fun δ =>
    collapseRel_le_comap_of_exists _ fun t => by
      obtain ⟨a, ha⟩ : c.succ.succAbove (m t) ∈ Set.range m₁ :=
        hm₁ ▸ Set.mem_insert_of_mem _ ⟨m t, ⟨t, rfl⟩, rfl⟩
      exact ⟨a, fun z => ha ▸ hV δ (m t) z⟩
  have hcomm : H.rectOp (ZMod 2) (fun _ => 1) ∅ ∘ₗ f =
      f ∘ₗ G.rectOp (ZMod 2) (fun _ => 1) ∅ := LinearMap.ext hfd
  have hH := G.partMap_blockMarks_rectOp hO
  rw [← hA'] at hH
  have hG := G.partMap_halfLevel_rectOp G.X
  simp only [G.weightedChainOp_eq_countOp, ← hA] at hG
  have hi := H.intLowers_halfLevel_rectOp (G.blockMarks c)
  have hi' := G.intLowers_halfLevel_rectOp G.X
  have p0 : ∀ x, G.blockPart H c 0 (F₀ x) = F₀ (G.countOp (ZMod 2) ∅ 0 x) := fun x => by
    have h := congrArg (partMap A A' 0) hcomm
    rw [partMap_zero_comp hf hi.lowers, partMap_zero_comp hi'.lowers hf, hH.1, hG.1] at h
    exact LinearMap.congr_fun h x
  have p1 : ∀ x, mulVar (ZMod 2) _ c.succ (G.blockPart H c (Pi.single c.succ 1) (F₀ x)) +
      G.blockOneX H c Finset.univ (F₀ x) + G.blockPart H c 0 (F₁ x) =
      F₁ (G.countOp (ZMod 2) ∅ 0 x) + F₀ (G.oneXOp Finset.univ x) := fun x => by
    have h := congrArg (partMap A A' (Pi.single () 1)) hcomm
    rw [partMap_comp hf hi.lowers (Or.inr hi), partMap_comp hi'.lowers hf (Or.inl hi'), hH.1,
      hH.2, hG.1, hG.2] at h
    exact LinearMap.congr_fun h x
  have hπ0' : ∀ x, π (F₀ x) = x := LinearMap.congr_fun hf0
  have hπ1' : ∀ x, π (F₁ x) = 0 := LinearMap.congr_fun hf1
  refine ⟨π ∘ₗ G.blockPart H c (Pi.single c.succ 1) ∘ₗ F₀,
    π ∘ₗ G.blockOneX H c Finset.univ ∘ₗ G.blockOp H c (Pi.single c.succ 1, 1) ∘ₗ F₀,
    fun x hx => G.collapseRel_le_comap_stabProj_block hm₁
      (G.collapseRel_le_comap_blockPart (H := H) _ (hR 0 hx)),
    fun x hx => G.collapseRel_le_comap_stabProj_block hm₁
      (collapseRel_le_comap_of_exists _ (fun t => ⟨t, G.blockOneX_mulVar H c _ _⟩)
        (G.collapseRel_le_comap_blockOp (H := H) _ (hR 0 hx))), fun x => ?_, fun x => ?_⟩
  · simp only [LinearMap.comp_apply, hπ, ← p0, G.blockPart_self_comm_apply hO,
      G.stabProj_blockPart_zero c hO]
  have hzero : π (mulVar (ZMod 2) _ c.succ (G.blockPart H c (Pi.single c.succ 1) (F₀ x))) +
      π (G.blockOneX H c Finset.univ (F₀ x)) = G.oneXOp Finset.univ x := by
    have h := congrArg π (p1 x)
    rwa [map_add, map_add, map_add, hπ1', hπ0', hπ, G.stabProj_blockPart_zero c hO, ← hπ,
      hπ1', map_zero, add_zero, zero_add] at h
  have hb : π (G.blockOneX H c Finset.univ
      (G.blockFst H c (π (F₀ x)) + G.blockSnd H c (π (G.blockPart H c (Pi.single c.succ 1) (F₀ x)))
          - F₀ x -
        (G.blockOp H c (Pi.single c.succ 1, 1) (G.blockPart H c 0 (F₀ x)) +
          G.blockPart H c 0 (G.blockOp H c (Pi.single c.succ 1, 1) (F₀ x))))) ∈ collapseRel m :=
    G.collapseRel_le_comap_stabProj_block hm₁
      (collapseRel_le_comap_of_exists _ (fun t => ⟨t, G.blockOneX_mulVar H c _ _⟩)
        (G.block_homotopy hO hm₁ (F₀ x)))
  simp only [map_add, ZModModule.sub_eq_add, hπ0', p0,
    G.blockOneX_comm hO (D := Finset.univ) (fun i => by simp)] at hb
  simp only [hπ, G.stabProj_blockOneX_blockSnd hO, G.stabProj_blockPart_zero c hO,
    Finset.mem_univ, if_true] at hb hzero
  simp only [LinearMap.comp_apply]
  refine (congrArg (· ∈ collapseRel m) ?_).mp hb
  rw [← hzero, stabProj_mulVar_new]
  simp only [hπ]
  generalize mulVar (ZMod 2) _ c (stabProj (ZMod 2) c.succ c (G.X c) (m 0)
      (G.blockPart H c (Pi.single c.succ 1) (F₀ x))) = a,
    mulVar (ZMod 2) _ (m 0) (stabProj (ZMod 2) c.succ c (G.X c) (m 0)
      (G.blockPart H c (Pi.single c.succ 1) (F₀ x))) = b,
    stabProj (ZMod 2) c.succ c (G.X c) (m 0)
      (G.blockOneX H c Finset.univ (G.blockFst H c x)) = p,
    stabProj (ZMod 2) c.succ c (G.X c) (m 0) (G.blockOneX H c Finset.univ (F₀ x)) = r
  generalize stabProj (ZMod 2) c.succ c (G.X c) (m 0) (G.blockOneX H c Finset.univ
      (G.blockOp H c (Pi.single c.succ 1, 1) (F₀ (G.countOp (ZMod 2) ∅ 0 x)))) = s,
    G.countOp (ZMod 2) ∅ 0 (stabProj (ZMod 2) c.succ c (G.X c) (m 0) (G.blockOneX H c Finset.univ
      (G.blockOp H c (Pi.single c.succ 1, 1) (F₀ x)))) = t
  calc p + a + r + (s + t) = p + a + r + (s + t) + (b + b) := by rw [gens_add_self, add_zero]
    _ = p + (b + r) + (a + b) + (s + t) := by abel

include hO hm₁ hB in
/-- **The matrix of a count with one mark on homology.**  In the coordinates of the two copies it
has the count of `G` on the diagonal, zero below it and, above it, the common variable if `c`
lies in `D`. -/
theorem isInduced_blockOneX {D : Finset (Fin n)}
    {f : Module.End (ZMod 2) (G.collapsedHomology m)} (hf : IsInduced G m G m (G.oneXOp D) f)
    (hc : IsInduced G m G m (mulVar (ZMod 2) _ c) (G.collapsedVar m)) :
    IsInduced G m G m (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ G.blockOneX H c D ∘ₗ
        G.blockFst H c) f ∧
      IsInduced G m G m (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ G.blockOneX H c D ∘ₗ
        G.blockSnd H c) (if c ∈ D then G.collapsedVar m else 0) ∧
      IsInduced G m G m (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ
        G.blockPart H c (Pi.single c.succ 1) ∘ₗ G.blockOneX H c D ∘ₗ G.blockFst H c) 0 ∧
      IsInduced G m G m (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ
        G.blockPart H c (Pi.single c.succ 1) ∘ₗ G.blockOneX H c D ∘ₗ G.blockSnd H c) f := by
  have h1 : IsInduced G m G m (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ G.blockOneX H c D ∘ₗ
      G.blockFst H c) f := by
    by_cases hcD : c ∈ D
    swap
    · refine (congrArg (IsInduced G m G m · f) (LinearMap.ext fun x => ?_)).mpr hf
      simp only [LinearMap.comp_apply, G.stabProj_blockOneX hO hcD, G.stabProj_blockFst hO]
    obtain ⟨ψ, L, hψR, hLR, hψd, hL⟩ := G.exists_homotopy_blockOneX_univ hO hm₁ hB
    obtain ⟨Ψ, hΨ, -⟩ := G.existsUnique_isInduced m G m ψ hψR fun z => by
      rw [hψd, sub_self]
      exact zero_mem _
    have hz := (hc.comp hΨ).add ((G.isInduced_collapsedVar m).comp hΨ)
    rw [show G.collapsedVar m ∘ₗ Ψ + G.collapsedVar m ∘ₗ Ψ = 0 from
      LinearMap.ext fun x => ZModModule.add_self _] at hz
    have hφ := hf.add hz
    rw [add_zero] at hφ
    refine hφ.of_homotopic hLR fun x => ?_
    have hu : G.blockOneX H c Finset.univ = G.blockOneX H c D + G.blockOneX H c Dᶜ :=
      (Finset.sum_add_sum_compl D _).symm
    have hu' : G.oneXOp Finset.univ = G.oneXOp D + G.oneXOp Dᶜ :=
      (Finset.sum_add_sum_compl D _).symm
    have h := hL x
    rw [hu, hu', LinearMap.add_apply, LinearMap.add_apply, map_add,
      G.stabProj_blockOneX hO (D := Dᶜ) (by simpa using hcD), G.stabProj_blockFst hO] at h
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ZModModule.sub_eq_add]
    refine (congrArg (· ∈ collapseRel m) ?_).mp h
    generalize stabProj (ZMod 2) c.succ c (G.X c) (m 0)
      (G.blockOneX H c D (G.blockFst H c x)) = p, G.oneXOp D x = a, G.oneXOp Dᶜ x = b,
      mulVar (ZMod 2) _ c (ψ x) + mulVar (ZMod 2) _ (m 0) (ψ x) = e,
      L (G.countOp (ZMod 2) ∅ 0 x) + G.countOp (ZMod 2) ∅ 0 (L x) = t
    calc p + b + (a + b) + e + t = p + (a + e) + t + (b + b) := by abel
      _ = p + (a + e) + t := by rw [gens_add_self, add_zero]
  set FK := ∑ i ∈ D, G.blockPart H c (Pi.single c.succ 1 + Pi.single (c.succ.succAbove i) 1)
  have hFK : collapseRel m₁ ≤ (collapseRel m₁).comap FK :=
    collapseRel_le_comap_of_exists _ fun t => ⟨t, fun z => by
      simp only [FK, LinearMap.sum_apply, G.blockPart_mulVar, map_sum]⟩
  refine ⟨h1, ?_, isInduced_zero.of_homotopic
    (H := stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ FK ∘ₗ G.blockFst H c)
    (fun x hx => G.collapseRel_le_comap_stabProj_block hm₁
      (hFK (G.collapseRel_le_comap_blockFst (H := H) hm₁ hx))) fun x => ?_,
    h1.of_homotopic
    (H := stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ FK ∘ₗ G.blockSnd H c)
    (fun x hx => G.collapseRel_le_comap_stabProj_block hm₁
      (hFK (G.collapseRel_le_comap_blockSnd (H := H) hm₁ hx))) fun x => ?_⟩
  · split_ifs with hcD
    · refine (congrArg (IsInduced G m G m · _) (LinearMap.ext fun x => ?_)).mpr hc
      simp only [LinearMap.comp_apply, G.stabProj_blockOneX_blockSnd hO, if_pos hcD]
    · refine (congrArg (IsInduced G m G m · _) (LinearMap.ext fun x => ?_)).mpr isInduced_zero
      simp only [LinearMap.comp_apply, G.stabProj_blockOneX_blockSnd hO, if_neg hcD,
        LinearMap.zero_apply]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, FK, LinearMap.sum_apply,
      G.stabProj_self_blockOneX hO, G.blockPart_self_blockFst, G.blockPart_zero_blockFst hO,
      map_zero, zero_add, sub_zero, sub_self, zero_mem]
  · have hJ : G.blockPart H c (Pi.single c.succ 1) (G.blockSnd H c x) = G.blockFst H c x := rfl
    simp only [LinearMap.comp_apply, FK, LinearMap.sum_apply, G.stabProj_self_blockOneX hO, hJ,
      G.blockPart_zero_blockSnd hO, add_sub_cancel_left, sub_self, zero_mem]

end Diagram

end Grid

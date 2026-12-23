import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Coranks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Ranks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.CrossingCell
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Slots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocusExtensions

/-!
# The coranks of the square blocks of the letters

The square block of a letter of a coloured diagram has the size of the colour of its second strand.
It lies in an invertible matrix whose size is the sum of both colours. So its corank is at most the
smaller one of the colours. The block is invertible on the open cell of the letter.

## Main results

* `WebsterWilliamson.corank_letterCorner_le`: the bound for the corank.
* `WebsterWilliamson.residuePoint_mem_letterCell`: the points with corank zero.
* `WebsterWilliamson.exists_rank_lt_letterSize`: an open part with constant ranks off the cell.
-/

open Matrix WebsterWilliamson QuotientStack

noncomputable section

namespace Matrix

/-- A square matrix of full rank is invertible. -/
theorem isUnit_of_rank_eq {L : Type*} [Field L] {m : ℕ} {M : Matrix (Fin m) (Fin m) L}
    (h : M.rank = m) : IsUnit M :=
  mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun _).symm)))

/-- The rank of a square block of an invertible matrix. Let the other entries of its columns lie in
the rows `B`. -/
theorem le_rank_submatrix_add_card {L : Type*} [Field L] {N m : ℕ} {g : Matrix (Fin N) (Fin N) L}
    (hg : IsUnit g) (r c : Fin m ↪ Fin N) {B : Finset (Fin N)}
    (hB : ∀ p ∉ Set.range r, p ∉ B → ∀ j, g p (c j) = 0) :
    m ≤ (g.submatrix r c).rank + B.card := by
  let f := (g.submatrix r c).mulVecLin
  let φ : (Fin m → L) →ₗ[L] B → L := (g.submatrix Subtype.val c).mulVecLin
  have hφ : Function.Injective (φ.comp (LinearMap.ker f).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h₁ : g *ᵥ (Function.extend c v.1 0) = 0 := by
      funext p
      have h₂ : (g *ᵥ (Function.extend c v.1 0)) p = ∑ j, g p (c j) * v.1 j := by
        refine (Fintype.sum_of_injective c c.injective _ _ (fun q hq ↦ ?_) fun j ↦ ?_).symm
        · rw [Function.extend_apply' _ _ _ hq, Pi.zero_apply, mul_zero]
        · rw [c.injective.extend_apply]
      rw [h₂]
      by_cases hp : p ∈ Set.range r
      · obtain ⟨i, rfl⟩ := hp
        exact congrFun v.2 i
      by_cases hp' : p ∈ B
      · exact congrFun hv ⟨p, hp'⟩
      · exact Finset.sum_eq_zero fun j _ ↦ by rw [hB p hp hp', zero_mul]
    have h₂ := Matrix.mulVec_injective_of_isUnit hg (h₁.trans (mulVec_zero g).symm)
    refine Subtype.ext (funext fun j ↦ ?_)
    rw [← c.injective.extend_apply v.1 0 j, h₂]
    rfl
  have h₁ := LinearMap.finrank_le_finrank_of_injective hφ
  have h₂ := f.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h₂
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h₁
  exact h₂.symm.trans_le (Nat.add_le_add_left h₁ _)

end Matrix

namespace WebsterWilliamson

open Soergel Braid.BraidGroup

variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]

/-- The corank of a square block of a web is at most the number of the other rows of the block of
its vertex. -/
theorem Web.Corner.corank_map_le {N : ℕ} {W : Web N} {m : ℕ} (κ : W.Corner m) {B : Finset (Fin N)}
    (hB : ∀ q j, W.vertex κ.vertex q = W.vertex κ.vertex (κ.col j) → q ∈ Set.range κ.row ∨ q ∈ B)
    {p : Chart (W.stack k) F} (T : PrimeSpectrum p.ring) : corank (κ.map k) T ≤ B.card := by
  let g := W.points _ p.point κ.vertex
  let f := algebraMap p.ring T.asIdeal.ResidueField
  refine Nat.sub_le_iff_le_add'.2 (le_rank_submatrix_add_card (g.1.isUnit.map f.mapMatrix) κ.row
    κ.col fun q hq hq' j ↦ ?_)
  exact (congrArg f (g.2 q _ fun h ↦ (hB q j h).elim hq hq')).trans (map_zero f)

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The corank of the square block of a letter is at most the smaller one of the colours. -/
theorem corank_letterCorner_le (t : Fin w.length) {p : Chart ((colouredWeb μ w).stack k) F}
    (T : PrimeSpectrum p.ring) : corank ((letterCorner μ w t).map k) T ≤ maxLevel μ w t := by
  let ν := Singular.endColours (w.take t) μ
  let l := w[t].1
  have hN : ∑ r, ν r = ∑ r, μ r := Singular.sum_endColours μ rfl _
  refine le_min ?_ (Nat.sub_le _ _)
  refine ((letterCorner μ w t).corank_map_le (B := Finset.univ.map (strand ν (lo n l) rfl hN))
    (fun q j h ↦ ?_) T).trans_eq (by simp [ν, l])
  have h₀ : ∑ r ∈ Finset.Iio (lo n l), levelColours ν l 0 r = ∑ r ∈ Finset.Iio (lo n l), ν r :=
    sum_Iio_lo l fun _ ↦ levelColours_of_ne ν l 0
  have hl (q : ℕ) : InStrand (levelColours ν l 0) (hi n l) q ↔
      ∑ r ∈ Finset.Iio (lo n l), ν r ≤ q ∧
        q < ∑ r ∈ Finset.Iio (lo n l), ν r + (ν (lo n l) + ν (hi n l)) := by
    rw [InStrand, sum_Iic, sum_Iio_hi, h₀, levelColours_lo, levelColours_hi, add_zero, Nat.sub_zero]
  have hc : ((letterCorner μ w t).col j : ℕ) = ∑ r ∈ Finset.Iio (lo n l), ν r + j :=
    congrArg (· + (j : ℕ)) (sum_Iio_lo l fun _ hr hr' ↦
      congrArg ν (Singular.adjSwap_apply_of_ne l hr hr'))
  have h₁ : wordColours μ w 0 (letterMiddle w t) = levelColours ν l 0 :=
    wordColours_letterMiddle μ w 0 t
  change intervals (colourStarts (wordColours μ w 0 (letterMiddle w t))) q =
    intervals (colourStarts (wordColours μ w 0 (letterMiddle w t))) _ at h
  rw [h₁] at h
  have h₂ := (hl q).1 (.of_intervals_eq subset_rfl (sum_univ_levelColours hN (Nat.zero_le _))
    ((hl _).2 (by have := j.isLt; lia)) h.symm)
  by_cases hq : (q : ℕ) < ∑ r ∈ Finset.Iio (lo n l), ν r + ν (lo n l)
  · right
    obtain ⟨i, hi⟩ := (inStrand_iff (s := lo n l) rfl hN q).1
      ⟨h₂.1, by rw [sum_Iic]; exact hq⟩
    exact Finset.mem_map.2 ⟨i, Finset.mem_univ i, hi⟩
  · left
    refine (inStrand_iff (s := hi n l) rfl hN q).1 ⟨?_, ?_⟩
    · rw [sum_Iio_hi]
      lia
    · rw [sum_Iic, sum_Iio_hi]
      lia

/-- The square block of a letter is invertible where its corank is zero. -/
theorem residuePoint_mem_letterCell {t : Fin w.length} {p : Chart ((colouredWeb μ w).stack k) F}
    {T : PrimeSpectrum p.ring} (h : corank ((letterCorner μ w t).map k) T = 0) :
    p.residuePoint T ∈ (letterCell μ w t k).1 _ := by
  let M := matrixStack.points _ (((letterCorner μ w t).map k).onPoints p.point)
  let f := algebraMap p.ring T.asIdeal.ResidueField
  have h₁ : (M.map f).rank = letterSize μ w t :=
    le_antisymm (rank_le_width _) (Nat.sub_eq_zero_iff_le.1 h)
  have h₂ := (isUnit_iff_isUnit_det _).1 (isUnit_of_rank_eq h₁)
  have h₃ := ((matrixStack.determinant _ k).pullback ((letterCorner μ w t).map k)).map_value
    (IsScalarTower.toAlgHom k p.ring T.asIdeal.ResidueField) p.point
  exact (h₃ ▸ (f.map_det M).symm ▸ h₂ :)

/-- Off an open substack that contains the cell of a letter, there is an open part where all square
blocks have constant ranks. The block of this letter is not invertible there. -/
theorem exists_rank_lt_letterSize {t : Fin w.length} {U : OpenPart ((colouredWeb μ w).stack k)}
    (hU : (letterCell μ w t k).1 ≤ U.1) (hU' : U.1 ≠ ⊤) :
    ∃ (V : OpenPart ((colouredWeb μ w).stack k)) (a : Fin w.length → ℕ), ¬ V.1 ≤ U.1 ∧
      (∀ (L : Type) [Field L] [Algebra k L] (x : ((colouredWeb μ w).stack k).Points L),
        x ∈ V.1 L → x ∉ U.1 L → ∀ s, (matrixStack.points L
          (((letterCorner μ w s).map k).onPoints x)).rank = a s) ∧ a t < letterSize μ w t := by
  obtain ⟨V, a, hV, ha⟩ := exists_rank_eq (fun s ↦ (letterCorner μ w s).map k) hU'
  refine ⟨V, a, hV, ha, ?_⟩
  by_contra h
  refine hV fun A _ _ x hx ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ ?_
  by_contra hx'
  have h₁ := ha L _ (V.map f hx) hx' t
  exact hx' (hU L _ _ ((isUnit_iff_isUnit_det _).1
    (isUnit_of_rank_eq (le_antisymm (rank_le_width _) (by omega)))))

end WebsterWilliamson

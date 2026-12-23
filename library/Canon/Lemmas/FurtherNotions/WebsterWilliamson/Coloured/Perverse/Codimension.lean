import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Ranks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Ranks

/-!
# The codimension of the strata of given ranks

On an irreducible closed substack, square matrices have their largest ranks on an open part. If the
square blocks of a web have the ranks `a t` there, then the codimension is at least the sum of the
squares of the numbers `m t - a t`.

## Main results

* `WebsterWilliamson.rank_le_of_isIrreducibleComplement`: the largest ranks.
* `WebsterWilliamson.Web.add_sum_sq_le_natCard`: the codimension.
-/

open Matrix FurtherNotions.WebsterWilliamson

namespace WebsterWilliamson

open QuotientStack

/-- The rank of a square matrix at a point of an irreducible closed substack is at most the rank on
an open part. -/
theorem rank_le_of_isIrreducibleComplement {k : Type} [CommRing k] {S : QuotientStack k} {m a : ℕ}
    (φ : Map S (matrixStack m k)) {U V : OpenPart S} (hU : Adic.IsIrreducibleComplement U)
    (hV : ¬ V.1 ≤ U.1) (ha : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ V.1 L →
      x ∉ U.1 L → (matrixStack.points L (φ.onPoints x)).rank ≤ a) {L : Type} [Field L] [Algebra k L]
    {x : S.Points L} (hx : x ∉ U.1 L) : (matrixStack.points L (φ.onPoints x)).rank ≤ a := by
  by_contra! h
  let W := openPreimage φ (matrixStack.rankPart m k (a + 1))
  refine (hU.2 V W fun A _ _ y hy ↦ OpenPart.mem_of_forall_field fun L' _ _ f ↦ ?_).elim hV fun h' ↦
    hx (h' _ _ _ (matrixStack.mem_rankPart_iff.2 h))
  by_contra hf
  exact (ha L' _ (OpenPart.map f hy.1) hf).not_gt
    (matrixStack.mem_rankPart_iff.1 (OpenPart.map (U := W) f hy.2))

namespace Web

variable {N : ℕ} {W : Web N} [Fintype W.Vertex] {k : Type} [Field k] {ι : Type} [Fintype ι]
  {m a : ι → ℕ} {κ : ∀ t, W.Corner (m t)}

/-- **The codimension of an irreducible closed substack** where square blocks of sizes `m t` have
the ranks `a t` is at least the sum of the squares of the numbers `m t - a t`. -/
theorem add_sum_sq_le_natCard (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
    {U V : OpenPart (W.stack k)} {d : ℕ} (hd : Adic.IsComplementDim U d)
    (hU : Adic.IsIrreducibleComplement U) (hV : ¬ V.1 ≤ U.1)
    (ha : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
      ∀ t, (matrixStack.points L (((κ t).map k).onPoints x)).rank = a t) :
    d + ∑ t, (m t - a t) ^ 2 ≤ Nat.card (blockSubgroup.Place W.vertex) := by
  let c (x : Σ t, Fin (m t) × Fin (m t)) : blockSubgroup.Place W.vertex :=
    ⟨((κ x.1).vertex, (κ x.1).row x.2.1, (κ x.1).col x.2.2), (κ x.1).vertex_eq _ _⟩
  have hc : Function.Injective c := by
    rintro ⟨t, i, j⟩ ⟨t', i', j'⟩ h
    obtain rfl : t = t' := hκ (congrArg W.right congr($(h).1.1))
    obtain rfl := (κ t).row.injective congr($(h).1.2.1)
    obtain rfl := (κ t).col.injective congr($(h).1.2.2)
    rfl
  obtain ⟨L, _, _, f, hf, hf'⟩ := exists_le_trdeg_range (fun _ _ _ ↦ W.existsUnique_mapPoint) hd
  have h₁ := blockSubgroup.trdeg_range_add_le hc f fun t ↦ rfl
  suffices ∑ t, (m t - a t) ^ 2 ≤ ∑ t, (m t - (Matrix.of fun i j ↦
      f (blockSubgroup.coordinate k (c ⟨t, i, j⟩))).rank) ^ 2 by
    exact_mod_cast (add_le_add hf' (Nat.cast_le.2 this)).trans h₁
  refine Finset.sum_le_sum fun t _ ↦ Nat.pow_le_pow_left (Nat.sub_le_sub_left ?_ _) 2
  refine le_of_eq_of_le (congrArg rank (ext fun i j ↦ ?_)) (rank_le_of_isIrreducibleComplement
    ((κ t).map k) hU hV (fun L _ _ x hx hx' ↦ (ha L x hx hx' t).le) hf)
  exact (blockSubgroup.map_universal_eq_iff _ f _).1 rfl (c ⟨t, i, j⟩)

end Web

end WebsterWilliamson

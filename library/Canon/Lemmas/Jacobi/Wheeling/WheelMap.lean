import Canon.Lemmas.Jacobi.Wheeling.PathDiagram
import Canon.Lemmas.Jacobi.Wheeling.WheelBridge
import Canon.Lemmas.Jacobi.Wheeling.WheelGraft

/-!
# The wheels of two colours form a map of wheels

For two plain colours of the variables and three further plain colours, all distinct, the map
`Jacobi.TangleSpace.whPoly`, which sends a word in two letters to the wheel with legs of the
colours of its letters, is a map of wheels in the sense of `Jacobi.TangleSpace.IsWheelMap`.

The colours of the variables, the three spare colours and the root colour of the diagrams with a
root form a palette (`Jacobi.TangleSpace.rootPalette`). In its calculus the comb of a nonempty
word realizes the iterated commutator of its letters (`Jacobi.TangleSpace.realizes_comb`), and a
wheel is closed from the rim of a word (`Jacobi.TangleSpace.whPoly_mul_ι_eq_neg_wheelOfRim`), so
the graft of a comb into a wheel and the mergings of the root of a comb into its own legs are
the two results of the calculus of grafts.

## Main statements

* `Jacobi.TangleSpace.isWheelMap_whPoly_of_rims`: `whPoly` is a map of wheels, given the wheels
  closed from the rims of the words.
* `Jacobi.TangleSpace.isWheelMap_whPoly_of_nodup`: `whPoly` is a map of wheels.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram KV

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ : S → SiteKind}
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The palette of the diagrams with a root colour: the two colours of the variables, three spare
plain colours, and the root colour. -/
def rootPalette {col : Fin 2 → S} (hcol : ∀ i, κ (col i) = SiteKind.asterisk) {e ρ t : S}
    (he : κ e = SiteKind.asterisk) (hρ : κ ρ = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk)
    (hnd : [col 0, col 1, e, ρ, t].Nodup) : Palette (rootKinds κ) where
  a j := some (col j)
  e := some e
  ρ := some ρ
  t := some t
  r := none
  ha j := (rootKinds_some κ (col j)).trans (hcol j)
  he := (rootKinds_some κ e).trans he
  hρ := (rootKinds_some κ ρ).trans hρ
  ht := (rootKinds_some κ t).trans ht
  hr := rootKinds_none κ
  nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hnd ⊢
    obtain ⟨⟨h01, h0e, h0ρ, h0t⟩, ⟨h1e, h1ρ, h1t⟩, ⟨heρ, het⟩, hρt⟩ := hnd
    simp [h01, h0e, h0ρ, h0t, h1e, h1ρ, h1t, heρ, het, hρt]

section

variable {col : Fin 2 → S} (hcol : ∀ i, κ (col i) = SiteKind.asterisk) {e ρ t : S}
  (he : κ e = SiteKind.asterisk) (hρ : κ ρ = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk)
  (hnd : [col 0, col 1, e, ρ, t].Nodup)

omit [DecidableEq S] in
include hnd in
/-- Each spare colour differs from the colours of the variables. -/
theorem spare_ne_col (i : Fin 2) : t ≠ col i := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨h01, h0e, h0ρ, h0t⟩, ⟨h1e, h1ρ, h1t⟩, ⟨heρ, het⟩, hρt⟩ := hnd
  fin_cases i
  · exact fun h => h0t h.symm
  · exact fun h => h1t h.symm

omit [CharZero k] in
/-- The comb of a nonempty word realizes the iterated commutator of its letters. -/
theorem realizes_comb (v : List (Fin 2)) (hv : v ≠ []) :
    Realizes (k := k) (rootPalette hcol he hρ ht hnd) (comb κ col v)
      (commWord (FreeAlgebra.ι k) v) := by
  induction v using List.reverseRecOn with
  | nil => exact absurd rfl hv
  | append_singleton w j ih =>
    by_cases hw : w = []
    · subst hw
      exact realizes_rootStrut (rootPalette hcol he hρ ht hnd) j
    · have h := realizes_next (rootPalette hcol he hρ ht hnd) (ih hw) j
      obtain ⟨y, w', rfl⟩ := List.exists_cons_of_ne_nil hw
      rw [List.cons_append, LieSuper.Duflo.commWord_concat, ← List.cons_append,
        comb_append_singleton κ col ht (spare_ne_col hnd) hw j]
      exact h


omit [CharZero k] in
/-- The rim of a word: the teeth of its letters attached in turn to the seed, with the sign of
the length of the word. -/
theorem rim_prod_map_ι (p : Palette κ) (w : List (Fin 2)) :
    rim (k := k) p (w.map (FreeAlgebra.ι k)).prod
      = (-1 : k) ^ w.length • w.foldr (fun i Y => app p i Y) (seed p) := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, rim_one, List.length_nil, pow_zero, one_smul,
      List.foldr_nil]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, rim_ι_mul, ih, map_smul, List.length_cons, pow_succ,
      List.foldr_cons, ← neg_smul, mul_neg_one]

omit [CharZero k] in
/-- The map of wheels on a polynomial that ends with a letter is minus the wheel closed from the
rim of the polynomial, given the wheels closed from the rims of the words. -/
theorem whPoly_mul_ι_eq_neg_wheelOfRim (p : Palette κ)
    (hH9 : ∀ (w : List (Fin 2)) (j : Fin 2),
      recolourAll κ p.e (p.a j) p.he (p.ha j) (p.a_ne_e j).symm
          (fuseSum κ p.e p.ρ p.he p.hρ (w.foldr (fun i Y => app p i Y) (seed p)))
        = of k κ (colouredWheel fun i : Fin (w ++ [j]).length => p.a ((w ++ [j]).get i)))
    (a : FreeAlgebra k (Fin 2)) (j : Fin 2) :
    whPoly k κ p.a (a * FreeAlgebra.ι k j) = - wheelOfRim p j a := by
  have key : whPoly k κ p.a ∘ₗ LinearMap.mulRight k (FreeAlgebra.ι k j) = - wheelOfRim p j := by
    apply (FreeAlgebra.basisFreeMonoid k (Fin 2)).ext
    intro u
    have hu : FreeAlgebra.basisFreeMonoid k (Fin 2) u
        = ((FreeMonoid.toList u).map (FreeAlgebra.ι k)).prod := by
      rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply]
    have hlen : (-1 : k) ^ (FreeMonoid.toList u ++ [j]).length
        = - (-1 : k) ^ (FreeMonoid.toList u).length := by
      rw [List.length_append, List.length_singleton, pow_succ, mul_neg_one]
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.neg_apply, hu,
      whPoly_prod_map_ι_mul_ι, wheelOfRim_apply, rim_prod_map_ι, map_smul, map_smul, hH9,
      wheelList, if_neg (by simp), hlen, neg_smul]
  exact LinearMap.congr_fun key a


/-- **The map of wheels, from the wheels closed from rims.** For two plain colours and three
spare plain colours, all distinct, `whPoly` is a map of wheels. -/
theorem isWheelMap_whPoly_of_rims
    (hH9 : ∀ (w : List (Fin 2)) (j : Fin 2),
      recolourAll (rootKinds κ) (some e) (some (col j)) ((rootKinds_some κ e).trans he)
          ((rootKinds_some κ (col j)).trans (hcol j))
          ((rootPalette hcol he hρ ht hnd).a_ne_e j).symm
          (fuseSum (rootKinds κ) (some e) (some ρ) ((rootKinds_some κ e).trans he)
            ((rootKinds_some κ ρ).trans hρ)
            (w.foldr (fun i Y => app (rootPalette hcol he hρ ht hnd) i Y)
              (seed (rootPalette hcol he hρ ht hnd))))
        = of k (rootKinds κ)
          (colouredWheel fun i : Fin (w ++ [j]).length => some (col ((w ++ [j]).get i)))) :
    IsWheelMap k κ col hcol (whPoly k κ col) := by
  have h01 : col 0 ≠ col 1 := fun h =>
    (rootPalette hcol he hρ ht hnd).ne_all.1 (congrArg some h)
  have hW : ∀ (a : FreeAlgebra k (Fin 2)) (j : Fin 2),
      whPoly k (rootKinds κ) (fun j => some (col j)) (a * FreeAlgebra.ι k j)
        = - wheelOfRim (rootPalette hcol he hρ ht hnd) j a :=
    whPoly_mul_ι_eq_neg_wheelOfRim (rootPalette hcol he hρ ht hnd) hH9
  have hW1 : whPoly k (rootKinds κ) (fun j => some (col j)) 1 = 0 := whPoly_one k _ _
  have hWc : ∀ a b : FreeAlgebra k (Fin 2),
      whPoly k (rootKinds κ) (fun j => some (col j)) (a * b)
        = whPoly k (rootKinds κ) (fun j => some (col j)) (b * a) :=
    whPoly_mul_comm k (rootKinds κ) (rootPalette hcol he hρ ht hnd).ha
  refine isWheelMap_whPoly hcol h01 (fun i v hv a => ?_) (fun i v hv => ?_)
  · exact graftAt_a_wheel (rootPalette hcol he hρ ht hnd) (realizes_comb hcol he hρ ht hnd v hv) i
      (whPoly k (rootKinds κ) fun j => some (col j)) hW hW1 hWc
      (polyTupleDer (Pi.single i (commWord (FreeAlgebra.ι k) v))) (polyTupleDer_mul _)
      (fun i' => by
        rw [polyTupleDer_ι, Pi.single_apply]
        split_ifs with h
        · rw [h]
        · rw [mul_zero, zero_mul, sub_zero]) a
  · obtain ⟨q, hq, hm⟩ := fuseSum_a_of_realizes (rootPalette hcol he hρ ht hnd)
      (realizes_comb hcol he hρ ht hnd v hv) (whPoly k (rootKinds κ) fun j => some (col j)) hW hWc
    have hqi : polyPartialDeriv k i (commWord (FreeAlgebra.ι k) v) = q i := by
      rw [hq, map_sum]
      simp only [polyPartialDeriv_mul_ι]
      exact Fintype.sum_ite_eq' i q
    rw [hqi]
    exact hm i

include he hρ ht hnd in
/-- **The map of wheels.** For two plain colours and three spare plain colours, all distinct,
`whPoly` is a map of wheels: it is cyclic, it carries the degrees of the words to the degrees of
the diagrams, and the grafts and the root mergings of the combs act on it as the tangential
derivations and their divergences. -/
theorem isWheelMap_whPoly_of_nodup : IsWheelMap k κ col hcol (whPoly k κ col) :=
  isWheelMap_whPoly_of_rims hcol he hρ ht hnd fun w j =>
    recolourAll_fuseSum_foldr_app (rootPalette hcol he hρ ht hnd) w j

end

end TangleSpace

end Jacobi

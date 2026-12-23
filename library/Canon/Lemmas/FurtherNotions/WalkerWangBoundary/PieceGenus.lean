/-
The genus of the pieces of the surface cut along plaquette curves.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.CutRegions
import Canon.Lemmas.Perm.CycleCount

/-!
# The genus of the pieces

Each piece of the boundary surface of the thickened graph, cut along the plaquette curves, is a
closed surface once its boundary circles are filled in by discs. Its genus is zero for the pieces
round the three-cells; for a manifold with boundary the other pieces are its boundary components,
and their genus is that of the boundary.

## Main definitions

* `FurtherNotions.WalkerWang.pieceGenus`: the genus of a piece.

## Main results

* `FurtherNotions.WalkerWang.card_piece_euler`: the Euler characteristic of a piece.
* `FurtherNotions.WalkerWang.card_add_sum_pieceGenus`: the sum of the genera.
* `FurtherNotions.WalkerWang.prod_regions_faces_sq`: the product formula.
-/

namespace FurtherNotions.WalkerWang

open CombinatorialMapB LatticeConjectures Equiv

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The turn of the cut surface stays in a piece. -/
theorem piece_cutTurn (c : Quot L.AreAdjacent) (g : L.Gap) :
    Quot.mk L.AreAdjacent (cutTurn L g) = c ↔ Quot.mk L.AreAdjacent g = c := by
  rw [(sup_sameCycle_iff L (cutTurn L g) g).1
    ((le_sup_left : Perm.SameCycle.setoid (cutTurn L) ≤ _)
      (Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩))]

/-- Crossing a gap stays in a piece. -/
theorem piece_joinGapPerm (c : Quot L.AreAdjacent) (g : L.Gap) :
    Quot.mk L.AreAdjacent (joinGapPerm L g) = c ↔ Quot.mk L.AreAdjacent g = c := by
  rw [(sup_sameCycle_iff L (joinGapPerm L g) g).1
    ((le_sup_right : Perm.SameCycle.setoid (joinGapPerm L) ≤ _)
      (Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩))]

/-- The genus of the closed surface that a piece of the cut surface becomes when discs fill in its
boundary circles. -/
noncomputable def pieceGenus (c : Quot L.AreAdjacent) : ℕ :=
  (Perm.exists_genus
    ((cutTurn L).subtypePerm (p := fun g => Quot.mk L.AreAdjacent g = c) (piece_cutTurn L c))
    ((joinGapPerm L).subtypePerm (p := fun g => Quot.mk L.AreAdjacent g = c)
      (piece_joinGapPerm L c))).choose

/-- The Euler characteristic of a piece: twice its regions and faces, and four times its genus,
make four more than its gaps. -/
theorem card_piece_euler [Finite V] (base : V → Bool → L.Gap)
    (hbase : ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t) (c : Quot L.AreAdjacent) :
    2 * (Nat.card {k // Quot.mk L.AreAdjacent (regionGap L base k) = c} +
        Nat.card {k // Quot.mk L.AreAdjacent (faceGap L k) = c}) + 4 * pieceGenus L c =
      Nat.card {g // Quot.mk L.AreAdjacent g = c} + 4 := by
  classical
  let Q : L.Gap → Prop := fun g => Quot.mk L.AreAdjacent g = c
  have hσ : ∀ g, Q (cutTurn L g) ↔ Q g := piece_cutTurn L c
  have hα : ∀ g, Q (joinGapPerm L g) ↔ Q g := piece_joinGapPerm L c
  have hσα : ∀ g, Q ((cutTurn L * joinGapPerm L) g) ↔ Q g := fun g => (hσ _).trans (hα g)
  have h0 := (Perm.exists_genus ((cutTurn L).subtypePerm hσ)
    ((joinGapPerm L).subtypePerm hα)).choose_spec
  rw [show Exists.choose _ = pieceGenus L c from rfl] at h0
  rw [show (cutTurn L).subtypePerm hσ * (joinGapPerm L).subtypePerm hα =
      (cutTurn L * joinGapPerm L).subtypePerm hσα from Equiv.ext fun _ => rfl] at h0
  have hC : Nat.card (Quotient (Perm.SameCycle.setoid ((cutTurn L).subtypePerm hσ) ⊔
      Perm.SameCycle.setoid ((joinGapPerm L).subtypePerm hα))) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ?_⟩
    · induction p using Quotient.inductionOn with
      | h a =>
        induction q using Quotient.inductionOn with
        | h b =>
          exact Quotient.sound ((sup_subtypePerm_iff hσ hα a b).2
            ((sup_sameCycle_iff L a.1 b.1).2 (a.2.trans b.2.symm)))
    · obtain ⟨g, hg⟩ := Quot.exists_rep c
      exact ⟨Quotient.mk _ ⟨g, hg⟩⟩
  have hW : 2 * Nat.card (Quotient (Perm.SameCycle.setoid ((joinGapPerm L).subtypePerm hα))) =
      Nat.card {g // Q g} := by
    rw [← numOrbits_singleton, Nat.card_eq_fintype_card]
    exact two_mul_numOrbits_involution _ (fun g => Subtype.ext (joinGap_joinGap L g.1))
      fun g h => joinGap_ne L g.1 (congrArg Subtype.val h)
  rw [hC, card_cycles_closed _ hσ _ (bijective_regionGap L base hbase),
    card_cycles_closed _ hσα _ (bijective_faceGap L)] at h0
  change 2 * (Nat.card {k // Q (regionGap L base k)} + Nat.card {k // Q (faceGap L k)}) + _ =
    Nat.card {g // Q g} + 4
  omega

/-- The fibres of a map add up to its source. -/
theorem sum_card_fibres {K C : Type*} [Finite K] [Fintype C] (f : K → C) :
    ∑ c, Nat.card {k // f k = c} = Nat.card K := by
  cases nonempty_fintype K
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]

/-- **The sum of the genera**: with `V` vertices, `E` edges, `P` curves and `C` pieces it is
`E + C - V - P`. For a cellulation of a closed manifold it vanishes. -/
theorem card_add_sum_pieceGenus [Finite V] [Fintype E] [Finite P] [Fintype (Quot L.AreAdjacent)] :
    Nat.card V + Nat.card P + ∑ c, pieceGenus L c =
      Nat.card E + Nat.card (Quot L.AreAdjacent) := by
  classical
  have hr := Function.surjInv_eq Γ.vert_surjective
  let base : V → Bool → L.Gap := fun v t => ⟨Function.surjInv Γ.vert_surjective v, false, t, 0⟩
  have hbase : ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t := fun v t => ⟨hr v, rfl⟩
  have h := Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) => card_piece_euler L base hbase c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, sum_card_fibres fun k => Quot.mk L.AreAdjacent (regionGap L base k),
    sum_card_fibres fun k => Quot.mk L.AreAdjacent (faceGap L k),
    sum_card_fibres fun g => Quot.mk L.AreAdjacent g, Finset.sum_const, Finset.card_univ,
    Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod, card_gap_eq,
    card_darts_eq_two_mul_edges Γ, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  have h2 := two_mul_card_innerEnd L base hbase
  rw [Nat.card_eq_fintype_card (α := Quot L.AreAdjacent)]
  simp only [smul_eq_mul] at h
  omega

open Classical in
/-- The product over all regions and faces of weights that depend on the piece alone, squared, and
the power of the weights to four times the genera, are the product over all gaps times the fourth
power of the product over the pieces. -/
theorem prod_regions_faces_sq [Fintype V] [Fintype P] (base : V → Bool → L.Gap)
    (hbase : ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t)
    [Fintype {x // IsInnerEnd L base x}] [Fintype L.Gap]
    [Fintype (Quot L.AreAdjacent)] {R : Type*} [CommMonoid R] (f : Quot L.AreAdjacent → R) :
    ((∏ k, f (Quot.mk _ (regionGap L base k))) * ∏ k, f (Quot.mk _ (faceGap L k))) ^ 2 *
        ∏ c, f c ^ (4 * pieceGenus L c) =
      (∏ g, f (Quot.mk _ g)) * (∏ c, f c) ^ 4 := by
  rw [prod_comp_eq_prod_pow (regionGap L base) _ f, prod_comp_eq_prod_pow (faceGap L) _ f,
    prod_comp_eq_prod_pow (fun g : L.Gap => g) _ f, ← Finset.prod_mul_distrib,
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add, ← pow_add, mul_comm (_ + _) 2,
    card_piece_euler L base hbase c]

end FurtherNotions.WalkerWang

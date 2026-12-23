import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification
import Canon.Published2.Seifert.FundamentalGroup

/-!
# Presentations of the fundamental group of a manifold with Seifert blocks

A manifold with Seifert blocks is fibred over the sphere with three exceptional fibres.  The proofs
present its fundamental group by the class of a fibre and by those of the circles round the
exceptional fibres.  This is the official presentation of the fundamental group of a Seifert
fibration, for these classes.

## Main results

* `Published2.Links.Seifert.satisfiesRelations_iff`: the relations agree in every group.
* `Published2.Links.Seifert.isPresentation_iff`: the presentations agree.
-/

open scoped Manifold ContDiff commutatorElement
open Manifold3 (SeifertBlocks)
open Published2.Seifert (SatisfiesRelations)

noncomputable section

namespace Published2.Links.Seifert

/-- The invariants of the fibration: the pairs `(β i, α i)`, with the sign for which the first entry
is not negative. -/
def blockInvariants (α β : Fin 3 → ℤ) (i : Fin 3) : ℕ × ℤ :=
  ((β i).natAbs, if 0 ≤ β i then α i else -α i)

/-- A relation does not change when the signs of both exponents do. -/
theorem zpow_mul_zpow_eq_one_iff {G : Type*} [Group G] {h x : G} (hx : Commute h x) (a b : ℤ) :
    x ^ b * h ^ a = 1 ↔ x ^ b.natAbs * h ^ (if 0 ≤ b then a else -a) = 1 := by
  split_ifs with hb
  · rw [← zpow_natCast, Int.natAbs_of_nonneg hb]
  · rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos (by omega), ← inv_eq_one, mul_inv_rev,
      ← zpow_neg, ← zpow_neg, ((hx.zpow_zpow (-a) (-b))).eq]

/-- **The relations agree** in every group: those of the proofs are the official ones for three
exceptional fibres over the sphere. -/
theorem satisfiesRelations_iff {G : Type*} [Group G] (α β : Fin 3 → ℤ) (h : G) (x : Fin 3 → G)
    (u v : Fin 0 → G) :
    SatisfiesRelations 0 (blockInvariants α β) x u v h ↔
      (∀ i, Commute h (x i) ∧ x i ^ β i * h ^ α i = 1) ∧ x 0 * x 1 * x 2 = 1 := by
  have hprod : (List.ofFn x).prod * (List.ofFn fun j => ⁅u j, v j⁆).prod = x 0 * x 1 * x 2 := by
    simp [List.ofFn_succ, mul_assoc]
  constructor
  · intro H
    refine ⟨fun i => ⟨H.commute_a i, ?_⟩, ?_⟩
    · exact (zpow_mul_zpow_eq_one_iff (H.commute_a i) _ _).2 (H.pow_mul_zpow i)
    · rw [← hprod, H.prod_mul_prod, zpow_zero]
  · rintro ⟨h1, h2⟩
    exact
      { commute_a := fun i => (h1 i).1
        commute_u := fun j => j.elim0
        commute_v := fun j => j.elim0
        pow_mul_zpow := fun i => (zpow_mul_zpow_eq_one_iff (h1 i).1 _ _).1 (h1 i).2
        prod_mul_prod := by rw [hprod, h2, zpow_zero] }

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- **The presentations agree.**  Let a manifold have Seifert blocks.  The element `h` and the three
elements `x i` present its fundamental group in the sense of the proofs exactly when they present
it in the official sense, over the sphere and without handles, `h` is the class of every fibre in
the pants, and `x i` is the class of the circle round the `i`-th end. -/
theorem isPresentation_iff (B : SeifertBlocks o α β a b) (x₀ : M) (h : FundamentalGroup M x₀)
    (x : Fin 3 → FundamentalGroup M x₀) (u v : Fin 0 → FundamentalGroup M x₀) :
    B.IsPresentation x₀ h x ↔
      Published2.Seifert.IsPresentation 0 (blockInvariants α β) x u v h ∧
        (∀ (z : ℂ) (hz : z ∈ SeifertBlocks.domain), ∃ c : Path (B.pants (0, z)) x₀,
          FundamentalGroup.fundamentalGroupMulEquivOfPath c
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (B.fibreLoop hz))) = h) ∧
        ∀ i, ∃ c : Path (B.pants (0, SeifertBlocks.ring i 0 0)) x₀,
          FundamentalGroup.fundamentalGroupMulEquivOfPath c
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (B.ringLoop i))) = x i := by
  have hgen : {h} ∪ Set.range x ∪ Set.range u ∪ Set.range v = insert h (Set.range x) := by
    simp [Set.range_eq_empty]
  constructor
  · intro P
    refine ⟨⟨(satisfiesRelations_iff α β h x u v).2 ⟨P.relation, P.prod_eq_one⟩, ?_, ?_⟩, P.fibre,
      P.ring⟩
    · rw [hgen, P.closure_eq_top]
    · intro K _ a' u' v' h' H
      obtain ⟨H1, H2⟩ := (satisfiesRelations_iff α β h' a' u' v').1 H
      obtain ⟨f, hf, hx⟩ := P.lift K h' a' H1 H2
      exact ⟨f, hf, hx, fun j => j.elim0, fun j => j.elim0⟩
  · rintro ⟨P, hfib, hring⟩
    obtain ⟨h1, h2⟩ := (satisfiesRelations_iff α β h x u v).1 P.toSatisfiesRelations
    refine ⟨h1, h2, hgen ▸ P.closure_eq_top, hfib, hring, fun G _ H X H1 H2 => ?_⟩
    obtain ⟨f, hf, hx, -⟩ := P.exists_hom
      ((satisfiesRelations_iff α β H X (fun j => j.elim0) fun j => j.elim0).2 ⟨H1, H2⟩)
    exact ⟨f, hf, hx⟩

end Published2.Links.Seifert

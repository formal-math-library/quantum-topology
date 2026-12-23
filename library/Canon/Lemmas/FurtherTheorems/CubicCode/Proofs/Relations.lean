/-
The relations between the generators of Haah's cubic code.
-/
import Canon.Lemmas.FurtherTheorems.CubicCode.Proofs.Tunnel

/-!
# The relations between the generators of the cubic code

On the torus of side `L` the combinations of the generators that are the identity form a space of
twice the dimension of the quotient `R_L / I_L`. The sum of all generators of either type is one of
them.

## Main results

* `FurtherTheorems.CubicCode.finrank_ker_linearCombination`: the dimension of the space of relations.
* `FurtherTheorems.CubicCode.sum_pattern_eq_zero`: the relation given by all generators of one type.
* `FurtherTheorems.CubicCode.ncard_tunnel`: the number of sites of a straight tunnel.
-/

namespace FurtherTheorems.CubicCode

open Quantum.CubicCode Module

/-- The dimension of a product of subspaces. -/
theorem finrank_submodule_prod {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K V] [Module.Finite K W] (p : Submodule K V)
    (q : Submodule K W) : finrank K (p.prod q) = finrank K p + finrank K q := by
  have h : p.prod q = LinearMap.range (p.subtype.prodMap q.subtype) := by
    rw [LinearMap.range_prodMap, p.range_subtype, q.range_subtype]
  rw [h, LinearMap.finrank_range_of_inj, finrank_prod]
  exact p.injective_subtype.prodMap q.injective_subtype

variable {L : ℕ} [NeZero L]

/-- The patterns based at all the sites of the torus, with four offsets for each label, cancel: each
qubit occurs four times. -/
theorem sum_pattern_eq_zero (D : Fin 2 → List (Fin 3 → ZMod L)) (hD : ∀ j, (D j).length = 4) :
    ∑ v, ∑ j, ((D j).map fun o => Finsupp.single (v + o, j) (1 : ZMod 2)).sum = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : ∀ l : List (Fin 3 → ZMod L),
      ∑ v, (l.map fun o => Finsupp.single (v + o, j) (1 : ZMod 2)).sum =
        l.length • ∑ v, Finsupp.single (v, j) 1 := by
    intro l
    induction l with
    | nil => simp
    | cons o l ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, List.length_cons,
        succ_nsmul']
      exact congrArg (· + _) (Equiv.sum_comp (Equiv.addRight o)
        fun v : Fin 3 → ZMod L => Finsupp.single (v, j) (1 : ZMod 2))
  rw [this, hD, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
  exact zero_smul (ZMod 2) _

/-- The space of the relations between the generators has twice the dimension of `R_L / I_L`. -/
theorem finrank_ker_linearCombination :
    finrank (ZMod 2) (LinearMap.ker (Fintype.linearCombination (ZMod 2)
        (Sum.elim (fun v => (xPattern v, 0)) (fun v => (0, zPattern v)) :
          (Fin 3 → ZMod L) ⊕ (Fin 3 → ZMod L) →
            (Qubit (ZMod L) →₀ ZMod 2) × (Qubit (ZMod L) →₀ ZMod 2)))) =
      2 * finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L) := by
  have hspan : ∀ f : (Fin 3 → ZMod L) → Qubit (ZMod L) →₀ ZMod 2,
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun v => ⇑(f v))) =
        finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) := fun f => by
    rw [← LinearEquiv.finrank_map_eq (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2)
      (Qubit (ZMod L))) (Submodule.span (ZMod 2) (Set.range f)), Submodule.map_span,
      ← Set.range_comp]
    rfl
  have ha := _root_.CubicCode.finrank_span_xOffsets_add L
    (fun v => ⇑(xPattern (R := ZMod L) v)) fun v w j => finsetSum_single_apply _ v w j
  have hb := finrank_span_zPattern_add (L := L)
  rw [← _root_.CubicCode.periodIdeal, ← finrank_torusRing_quotient, hspan] at ha
  rw [hspan] at hb
  have h := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination (ZMod 2)
    (Sum.elim (fun v => (xPattern v, 0)) (fun v => (0, zPattern v)) :
      (Fin 3 → ZMod L) ⊕ (Fin 3 → ZMod L) →
        (Qubit (ZMod L) →₀ ZMod 2) × (Qubit (ZMod L) →₀ ZMod 2)))
  have hc : Fintype.card ((Fin 3 → ZMod L) ⊕ (Fin 3 → ZMod L)) = L ^ 3 + L ^ 3 := by simp
  have hx := Set.range_comp (LinearMap.inl (ZMod 2) (Qubit (ZMod L) →₀ ZMod 2)
    (Qubit (ZMod L) →₀ ZMod 2)) xPattern
  have hz := Set.range_comp (LinearMap.inr (ZMod 2) (Qubit (ZMod L) →₀ ZMod 2)
    (Qubit (ZMod L) →₀ ZMod 2)) zPattern
  simp only [Function.comp_def, LinearMap.inl_apply, LinearMap.inr_apply] at hx hz
  rw [Fintype.range_linearCombination, Set.Sum.elim_range, hx, hz, LinearMap.span_inl_union_inr,
    finrank_submodule_prod, finrank_fintype_fun_eq_card, hc] at h
  omega

/-- On a torus of side at least two a straight tunnel of length `L` and cross-section `1 × 2` holds
`2 L` sites. -/
theorem ncard_tunnel (hL : 2 ≤ L) (p : Fin 3 → ZMod L) {d e : Fin 3} (hde : d ≠ e) :
    {v | ∃ t, v = p + Pi.single d t ∨ v = p + Pi.single d t + Pi.single e 1}.ncard = 2 * L := by
  have : Fact (1 < L) := ⟨hL⟩
  have h : {v | ∃ t, v = p + Pi.single d t ∨ v = p + Pi.single d t + Pi.single e 1} =
      Set.range fun x : ZMod L × Fin 2 => p + Pi.single d x.1 + Pi.single e (x.2.1 : ZMod L) := by
    ext v
    simp [Prod.exists, Fin.exists_fin_two, eq_comm]
  have hinj : Function.Injective
      fun x : ZMod L × Fin 2 => p + Pi.single d x.1 + Pi.single e (x.2.1 : ZMod L) := by
    rintro ⟨t, a⟩ ⟨t', a'⟩ h
    have h₁ := congrFun h d
    have h₂ := congrFun h e
    simp [hde, hde.symm] at h₁ h₂
    refine Prod.ext h₁ ?_
    fin_cases a <;> fin_cases a' <;> simp_all
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  simp [mul_comm]

end FurtherTheorems.CubicCode

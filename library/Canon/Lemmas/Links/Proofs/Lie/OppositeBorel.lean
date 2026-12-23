import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.SolvableLie
import Canon.Lemmas.Lie.ClassicalRMatrix.OppositePair
import Canon.Published.Lie.OppositeBorel
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# Opposite Borel subalgebras: the two definitions agree

`Published.Lie.IsOppositeBorelPair` asks of two maximal solvable subalgebras of a Lie algebra that
they meet in a Cartan subalgebra. `LieAlgebra.OppositePair` asks that they span the Lie algebra and
that each contains its orthogonal for the Killing form. For semisimple Lie algebras over an
algebraically closed field of characteristic zero these are the same pairs. The condition on the
orthogonals holds there for every Borel subalgebra.

## Main results

* `Published.Links.OppositeBorel.killingOrth_le`: a Borel subalgebra contains its orthogonal.
* `Published.Links.OppositeBorel.oppositePair_iff`: the comparison.
* `Published.Links.OppositeBorel.oppositePair_top_and_not`: the two notions differ for solvable Lie
  algebras that are not nilpotent.
-/

open Module LieAlgebra

namespace Published.Links.OppositeBorel

section Semisimple

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {b b' : LieSubalgebra K L}

/-- A Borel subalgebra contains its orthogonal for the Killing form: an eigenvector of `b` in the
orthogonal modulo `b` would enlarge `b` to a solvable subalgebra, by Cartan's criterion. -/
theorem killingOrth_le (hb : Published.Lie.IsBorelSubalgebra b) :
    killingOrth b ≤ b.toSubmodule := by
  intro x hx
  have : IsSolvable b := hb.prop
  have hbb (p : L) (hp : p ∈ b) (q : L) (hq : q ∈ b) (r : L) (hr : r ∈ b) :
      killingForm K L p ⁅q, r⁆ = 0 := by
    have h := LieModule.isNilpotent_toEnd_lie_and_mul (K := K) (L := b) (M := L)
    have h' := (h ⁅(⟨q, hq⟩ : b), ⟨r, hr⟩⁆ ⟨p, hp⟩).2 (h ⟨q, hq⟩ ⟨r, hr⟩).1
    rw [LieModule.traceForm_comm]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent h').eq_zero
  let W : LieSubmodule K b L :=
    { killingOrth b with lie_mem := fun {a _} hw => lie_mem_killingOrth a.2 hw }
  by_contra hxb
  let P : LieSubmodule K b W := b.toLieSubmodule.comap W.incl
  have hne : (P : Submodule K W) ≠ ⊤ := fun e =>
    hxb (show (⟨x, hx⟩ : W) ∈ (P : Submodule K W) from e ▸ Submodule.mem_top)
  have : Nontrivial (W ⧸ P) := Submodule.Quotient.nontrivial_iff.2 hne
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K b (W ⧸ P)
  obtain ⟨⟨q, hq⟩, hq0⟩ := exists_ne (0 : LieModule.weightSpace (W ⧸ P) χ)
  rw [LieModule.mem_weightSpace] at hq
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hvb : (v : L) ∉ b := fun hv =>
    hq0 (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 hv))
  have hav (a : L) (ha : a ∈ b) : ⁅a, (v : L)⁆ - χ ⟨a, ha⟩ • (v : L) ∈ b := by
    have := hq ⟨a, ha⟩
    change LieSubmodule.Quotient.mk (N := P) ⁅(⟨a, ha⟩ : b), v⁆ = _ at this
    have hP : ⁅(⟨a, ha⟩ : b), v⁆ - χ ⟨a, ha⟩ • v ∈ P := (Submodule.Quotient.eq _).1 this
    exact hP
  obtain ⟨w, hw, hwb, hav⟩ : ∃ w ∈ killingOrth b, w ∉ b ∧
      ∀ a (ha : a ∈ b), ⁅a, w⁆ - χ ⟨a, ha⟩ • w ∈ b := ⟨v, v.2, hvb, hav⟩
  have hmem {z : L} : z ∈ b.toSubmodule ⊔ K ∙ w ↔ ∃ a ∈ b, ∃ c : K, a + c • w = z := by
    simp [Submodule.mem_sup, Submodule.mem_span_singleton]
  let S : LieSubalgebra K L :=
    { b.toSubmodule ⊔ K ∙ w with
      lie_mem' := fun {p q} hp hq => by
        obtain ⟨a, ha, c, rfl⟩ := hmem.1 hp
        obtain ⟨a', ha', c', rfl⟩ := hmem.1 hq
        refine hmem.2 ⟨⁅a, a'⁆ + c' • (⁅a, w⁆ - χ ⟨a, ha⟩ • w) - c • (⁅a', w⁆ - χ ⟨a', ha'⟩ • w),
          sub_mem (add_mem (b.lie_mem ha ha') (b.smul_mem c' (hav a ha)))
            (b.smul_mem c (hav a' ha')), c' * χ ⟨a, ha⟩ - c * χ ⟨a', ha'⟩, ?_⟩
        simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, smul_zero, add_zero]
        rw [← lie_skew w a']
        module }
  have h1 (y : L) (hy : y ∈ b) : killingForm K L w y = 0 := by
    rw [LieModule.traceForm_comm]
    exact hw y hy
  have h2 (p : L) (hp : p ∈ b) (q : L) (hq : q ∈ b) : killingForm K L p ⁅q, w⁆ = 0 := by
    rw [← LieModule.traceForm_apply_lie_apply, LieModule.traceForm_comm, h1 _ (b.lie_mem hp hq)]
  have h3 (q : L) : killingForm K L w ⁅w, q⁆ = 0 := by
    rw [← LieModule.traceForm_apply_lie_apply, lie_self, map_zero, LinearMap.zero_apply]
  have hS : IsSolvable S := by
    refine LieModule.isSolvable_of_forall_traceForm_lie (K := K) (M := L)
      (fun p q h => ?_) fun p q r => ?_
    · have hpq : ad K L (p.1 - q.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact h
      refine Subtype.ext (sub_eq_zero.1 ((IsKilling.killingForm_nondegenerate K L).1 _ fun y => ?_))
      rw [killingForm_apply_apply, hpq, LinearMap.zero_comp, map_zero]
    change killingForm K L p.1 ⁅q.1, r.1⁆ = 0
    obtain ⟨a, ha, c, hp⟩ := hmem.1 p.2
    obtain ⟨a₁, ha₁, c₁, hq'⟩ := hmem.1 q.2
    obtain ⟨a₂, ha₂, c₂, hr⟩ := hmem.1 r.2
    have h4 : killingForm K L a ⁅w, a₂⁆ = 0 := by rw [← lie_skew, map_neg, h2 a ha a₂ ha₂, neg_zero]
    have h5 : killingForm K L w ⁅a₁, w⁆ = 0 := by rw [← lie_skew, map_neg, h3, neg_zero]
    rw [← hp, ← hq', ← hr]
    simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, smul_zero, add_zero, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, hbb a ha a₁ ha₁ a₂ ha₂,
      h1 _ (b.lie_mem ha₁ ha₂), h2 a ha a₁ ha₁, h3, h4, h5]
  exact hwb (hb.le_of_ge hS (fun a ha => hmem.2 ⟨a, ha, 0, by simp⟩)
    (hmem.2 ⟨0, b.zero_mem, 1, by simp⟩))

/-- **The two notions of a pair of opposite Borel subalgebras agree** for a Lie algebra with
nondegenerate Killing form over an algebraically closed field of characteristic zero:
`LieAlgebra.OppositePair` and `Published.Lie.IsOppositeBorelPair` hold for the same subalgebras. -/
theorem oppositePair_iff :
    LieAlgebra.OppositePair b b' ↔ Published.Lie.IsOppositeBorelPair b b' := by
  refine ⟨fun h => ⟨h.maximal, h.maximal', h.isCartanSubalgebra⟩, fun h => ?_⟩
  have hb := killingOrth_le h.isBorelSubalgebra_left
  have hb' := killingOrth_le h.isBorelSubalgebra_right
  refine ⟨h.isBorelSubalgebra_left, h.isBorelSubalgebra_right, hb, hb', ?_⟩
  have := h.isCartanSubalgebra
  have hrefl : (killingForm K L).IsRefl := (LieModule.traceForm_isSymm K L L).isRefl
  have h0 : (killingForm K L).orthogonal (b.toSubmodule ⊔ b'.toSubmodule) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have hxb : x ∈ b := hb fun y hy => hx y (Submodule.mem_sup_left hy)
    have hxb' : x ∈ b' := hb' fun y hy => hx y (Submodule.mem_sup_right hy)
    have hker : (⟨x, hxb, hxb'⟩ : (b ⊓ b' : LieSubalgebra K L)) ∈
        LinearMap.ker (LieModule.traceForm K (b ⊓ b' : LieSubalgebra K L) L) :=
      LinearMap.ext fun y => (LieModule.traceForm_comm K L L x y).trans
        (hx y (Submodule.mem_sup_left y.2.1))
    rw [IsKilling.ker_traceForm_eq_bot_of_isCartanSubalgebra] at hker
    exact congrArg Subtype.val hker
  rw [← LinearMap.BilinForm.orthogonal_orthogonal (IsKilling.killingForm_nondegenerate K L) hrefl
    (b.toSubmodule ⊔ b'.toSubmodule), h0, LinearMap.BilinForm.orthogonal_bot]

end Semisimple

/-- If a solvable Lie algebra is not nilpotent, then it forms a pair with itself that satisfies
`LieAlgebra.OppositePair` and does not satisfy `Published.Lie.IsOppositeBorelPair`. -/
theorem oppositePair_top_and_not {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [IsSolvable L] (h : ¬LieRing.IsNilpotent L) :
    LieAlgebra.OppositePair (⊤ : LieSubalgebra K L) ⊤ ∧
      ¬Published.Lie.IsOppositeBorelPair (⊤ : LieSubalgebra K L) ⊤ := by
  have hS : IsSolvable (⊤ : LieSubalgebra K L) := inferInstance
  have hmax : Maximal (fun c : LieSubalgebra K L => IsSolvable c) ⊤ := ⟨hS, fun _ _ _ => le_top⟩
  refine ⟨⟨hmax, hmax, fun _ _ => trivial, fun _ _ => trivial, sup_idem _⟩, fun h' => h ?_⟩
  have := h'.isCartanSubalgebra.nilpotent
  rw [inf_idem] at this
  exact (LieEquiv.nilpotent_iff_equiv_nilpotent LieSubalgebra.topEquiv).1 this

end Published.Links.OppositeBorel

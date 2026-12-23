/-
Operators of spans of diagrams, projected onto the word where they start.
-/
import Canon.Lemmas.KacMoody.CalcCell

/-!
# Projected operators of spans of diagrams

The operators of `KacMoody.IsCellOp` are the operators of spans of diagrams that are
concentrated at the word where they start; this excludes the identity and the scalars, whose
operators act on every entry. This file treats the operators `P ∘ rep m` of arbitrary spans of
diagrams `m`, projected onto the entries at the word where they start
(`KacMoody.IsSpanOp`). They contain the operators of `KacMoody.IsCellOp`
(`KacMoody.IsCellOp.isSpanOp`) and the projections (`KacMoody.isSpanOp_P`), are closed under
composition (`KacMoody.IsSpanOp.comp`) and powers (`KacMoody.IsSpanOp.pow`), and satisfy the
interchange law (`KacMoody.IsSpanOp.exch`).
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- `IsSpanOp a T d c`: the operators `T ur v` are those of spans of diagrams from the word `d`
to the word `c`, one over each weight, with the words `ur.reverse` and `v` written around the
span over the weight `v · a`, followed by the projection onto the entries at the word
`ur.reverse ++ d ++ v` where they start. -/
structure IsSpanOp (a : X)
    (T : List (Letter I) → List (Letter I) →
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a))
    (d c : List (Letter I)) : Prop where
  /-- The words `d` and `c` have the same target. -/
  target : ∀ μ, wordAct (act α) d μ = wordAct (act α) c μ
  /-- The operators are the projected operators of spans of diagrams from `d` to `c`. -/
  exists_cell : ∃ m : X → PreCell k (Letter I) (Gen I X Ex),
    (∀ μ, m μ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) μ d c) ∧
      ∀ ur v, T ur v = P a ur (d ++ v) *
        rep k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a
          (whisk k ur.reverse v (m (wordAct (act α) v a)))

/-- The projected operator of a span of diagrams only sees the entries at the word where the
span ends. -/
theorem P_rep_whisk_P {a : X} {d c : List (Letter I)} (ur v : List (Letter I))
    {m : PreCell k (Letter I) (Gen I X Ex)}
    (hm : m ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx)
      (wordAct (act α) v a) d c)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur (d ++ v) (rep k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a
        (whisk k ur.reverse v m) (P a ur (c ++ v) f)) =
      P a ur (d ++ v) (rep k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a
        (whisk k ur.reverse v m) f) := by
  have hw := whisk_mem_cells (a := a) ur.reverse v hm
  rw [P, P, ← List.append_assoc, ← List.append_assoc]
  funext w z
  rw [wordProj_apply, wordProj_apply]
  split_ifs with h
  · subst h
    rw [rep_apply_of_mem_cells hw, rep_apply_of_mem_cells hw, wordProj_apply_self]
  · rfl

namespace IsSpanOp

variable {a : X}
  {T T' : List (Letter I) → List (Letter I) →
    Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)}
  {d c d' c' e : List (Letter I)}

/-- A projected operator of spans of diagrams is concentrated in the entries at the word where
it starts. -/
theorem proj (hT : IsSpanOp a T d c) (ur v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur (d ++ v) (T ur v f) = T ur v f := by
  obtain ⟨m, -, hTm⟩ := hT.exists_cell
  rw [hTm, Module.End.mul_apply, P_P]

/-- A projected operator of spans of diagrams only sees the entries at the word where it
ends. -/
theorem sees (hT : IsSpanOp a T d c) (ur v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    T ur v (P a ur (c ++ v) f) = T ur v f := by
  obtain ⟨m, hm, hTm⟩ := hT.exists_cell
  rw [hTm, Module.End.mul_apply, Module.End.mul_apply, P_rep_whisk_P ur v (hm _)]

/-- The interchange law for projected operators of spans of diagrams: a span and, on its right
behind the word `q`, another span can be applied in either order. -/
theorem exch (hT : IsSpanOp a T d c) (hT' : IsSpanOp a T' d' c') (ur q r : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    T ur (q ++ d' ++ r) (T' (q.reverse ++ c.reverse ++ ur) r f) =
      T' (q.reverse ++ d.reverse ++ ur) r (T ur (q ++ c' ++ r) f) := by
  obtain ⟨m, hm, hTm⟩ := hT.exists_cell
  obtain ⟨m', hm', hTm'⟩ := hT'.exists_cell
  have hreg : wordAct (act α) (q ++ d' ++ r) a = wordAct (act α) (q ++ c' ++ r) a := by
    rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append, hT'.target]
  have hn : m (wordAct (act α) (q ++ c' ++ r) a) ∈ cells k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) (wordAct (act α) (q ++ d') (wordAct (act α) r a)) d c := by
    rw [← wordAct_append, hreg]
    exact hm _
  have hm'' := whisk_left_mem_cells q (hm' (wordAct (act α) r a))
  have hex := exchange_mem_ideal (R := R) hm'' hn
  have h0 := wordProj_rep_whisk_eq_zero (R := R) ur.reverse r rfl hex f
  rw [map_sub, map_mul, map_mul, whisk_whisk, whisk_whisk, whisk_whisk, whisk_whisk, whisk_whisk,
    whisk_whisk] at h0
  simp only [List.append_nil, List.nil_append, List.append_assoc] at h0
  rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    map_sub, sub_eq_zero] at h0
  -- the two composites, with the inner projections removed
  have hn' : m (wordAct (act α) (q ++ d' ++ r) a) ∈ cells k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) (wordAct (act α) (q ++ d' ++ r) a) d c := hm _
  have hm3 : m' (wordAct (act α) r a) ∈ cells k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) (wordAct (act α) r a) d' c' := hm' _
  have e1 := P_rep_whisk_P (R := R) ur (q ++ d' ++ r) hn'
    (rep k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a
      (whisk k (q.reverse ++ c.reverse ++ ur).reverse r (m' (wordAct (act α) r a))) f)
  have e2 := P_rep_whisk_P (R := R) (q.reverse ++ d.reverse ++ ur) r hm3
    (rep k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a
      (whisk k ur.reverse (q ++ c' ++ r) (m (wordAct (act α) (q ++ c' ++ r) a))) f)
  have hreg' : wordAct (act α) (q ++ (d' ++ r)) a = wordAct (act α) (q ++ (c' ++ r)) a := by
    simpa only [List.append_assoc] using hreg
  simp only [hTm, hTm', Module.End.mul_apply]
  simp only [P, List.reverse_append, List.reverse_reverse, List.append_assoc] at e1 e2 ⊢
  rw [e1, e2, hreg']
  exact h0

/-- Projected operators of spans of diagrams compose. -/
theorem comp {T₁ T₂ : List (Letter I) → List (Letter I) →
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)}
    (h₁ : IsSpanOp a T₁ d e) (h₂ : IsSpanOp a T₂ e c) :
    IsSpanOp a (fun ur v => T₁ ur v * T₂ ur v) d c := by
  obtain ⟨m₁, hm₁, hT₁⟩ := h₁.exists_cell
  obtain ⟨m₂, hm₂, hT₂⟩ := h₂.exists_cell
  refine ⟨fun μ => (h₁.target μ).trans (h₂.target μ),
    ⟨fun μ => m₁ μ * m₂ μ, fun μ => mul_mem_cells (hm₁ μ) (hm₂ μ), fun ur v => ?_⟩⟩
  ext f : 1
  rw [hT₁, hT₂, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    P_rep_whisk_P ur v (hm₁ _)]

end IsSpanOp

/-- An operator of `KacMoody.IsCellOp` is a projected operator of spans of diagrams. -/
theorem IsCellOp.isSpanOp {a : X}
    {T : List (Letter I) → List (Letter I) →
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)}
    {d c : List (Letter I)} (hT : IsCellOp a T d c) : IsSpanOp a T d c := by
  obtain ⟨m, hm, hTm⟩ := hT.exists_cell
  refine ⟨hT.target, ⟨m, hm, fun ur v => ?_⟩⟩
  ext f : 1
  rw [Module.End.mul_apply, ← hTm, hT.proj]

/-- The projection onto the entries at a word is the projected operator of the identity. -/
theorem isSpanOp_P (a : X) (d : List (Letter I)) :
    IsSpanOp (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) a
      (fun ur v => P a ur (d ++ v)) d d := by
  refine ⟨fun μ => rfl, ⟨fun _ => 1, fun μ => one_mem_cells _ _, fun ur v => ?_⟩⟩
  rw [map_one, map_one, mul_one]

/-- Powers of a projected operator of spans of diagrams from a word to itself; the power zero
is the projection. -/
theorem IsSpanOp.pow {a : X}
    {T : List (Letter I) → List (Letter I) →
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)}
    {d : List (Letter I)} (hT : IsSpanOp a T d d) (n : ℕ) :
    IsSpanOp a (fun ur v => P a ur (d ++ v) * T ur v ^ n) d d := by
  induction n with
  | zero =>
    have h := isSpanOp_P (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) a d
    refine ⟨h.target, ?_⟩
    obtain ⟨m, hm, hTm⟩ := h.exists_cell
    exact ⟨m, hm, fun ur v => by rw [pow_zero, mul_one]; exact hTm ur v⟩
  | succ n ih =>
    have h := ih.comp hT
    refine ⟨h.target, ?_⟩
    obtain ⟨m, hm, hTm⟩ := h.exists_cell
    exact ⟨m, hm, fun ur v => by rw [pow_succ, ← mul_assoc]; exact hTm ur v⟩

end KacMoody

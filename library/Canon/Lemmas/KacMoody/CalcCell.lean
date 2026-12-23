/-
Operators of spans of diagrams of the Kac–Moody 2-categories and their interchange.
-/
import Canon.Lemmas.KacMoody.CalcInv

/-!
# Interchange for composite operators

In the operator calculus of `Canon.Lemmas.KacMoody.Calc` many operators are composites of
operators of generators: the sideways crossings, the dots and crossings on strands `F_i`, the
images of the cups and caps of a second duality. This file treats them uniformly.

* `KacMoody.IsCellOp a T d c`: the operators `T ur v` are the operators of spans of diagrams
  from the word `d` to the word `c`, one span over each weight, with the words `ur.reverse` and
  `v` written around the span over the weight `v · a`.
* `KacMoody.IsCellOp.exch`: the interchange law. Two such families, one on the left of the
  other behind a word `q`, can be applied in either order. It is the interchange law of the
  presented 2-category (`PresentedBicategory.exchange_mem_ideal`) read on the operators.
* `KacMoody.isCellOp_gen`, `KacMoody.IsCellOp.comp`, `KacMoody.IsCellOp.whisk`: families of
  generators are of this kind, and the kind is kept by composition and by writing words around.
  The lemmas after them are the instances for the dots, crossings, units, counits and sideways
  crossings, and for the further generators of Rouquier's 2-category.

An interchange of two named operators is then one line: for instance
`(isCellOp_sigma a i j).exch (isCellOp_dot a l) ur [] v f` moves a dot on the right of a sideways
crossing past it, and the statement in the form with explicit letters holds by unfolding.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- `IsCellOp a T d c`: the operators `T ur v` are those of spans of diagrams from the word `d`
to the word `c`, one over each weight, with the words `ur.reverse` and `v` written around the
span over the weight `v · a`; they are concentrated at the word where they start and only see
the entries at the word where they end. -/
structure IsCellOp (a : X)
    (T : List (Letter I) → List (Letter I) →
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a))
    (d c : List (Letter I)) : Prop where
  /-- The words `d` and `c` have the same target. -/
  target : ∀ μ, wordAct (act α) d μ = wordAct (act α) c μ
  /-- The operators are those of spans of diagrams from `d` to `c`, one over each weight. -/
  exists_cell : ∃ m : X → PreCell k (Letter I) (Gen I X Ex),
    (∀ μ, m μ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) μ d c) ∧
      ∀ ur v, T ur v = rep k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a
        (whisk k ur.reverse v (m (wordAct (act α) v a)))
  /-- The operators are concentrated in the entries at the word where they start. -/
  proj : ∀ ur v f, P a ur (d ++ v) (T ur v f) = T ur v f
  /-- The operators only see the entries at the word where they end. -/
  sees : ∀ ur v f, T ur v (P a ur (c ++ v) f) = T ur v f

/-- The interchange law for operators of spans of diagrams: a span and, on its right behind the
word `q`, another span can be applied in either order. -/
theorem IsCellOp.exch {a : X}
    {T T' : List (Letter I) → List (Letter I) →
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)}
    {d c d' c' : List (Letter I)} (hT : IsCellOp a T d c) (hT' : IsCellOp a T' d' c')
    (ur q r : List (Letter I))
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
  have e1 := hT.proj ur (q ++ d' ++ r) (T' (q.reverse ++ c.reverse ++ ur) r f)
  have e2 := hT'.proj (q.reverse ++ d.reverse ++ ur) r (T ur (q ++ c' ++ r) f)
  rw [← e1, ← e2]
  have hreg' : wordAct (act α) (q ++ (d' ++ r)) a = wordAct (act α) (q ++ (c' ++ r)) a := by
    simpa only [List.append_assoc] using hreg
  simp only [hTm, hTm', P, List.reverse_append, List.reverse_reverse, List.append_assoc]
  rw [hreg']
  exact h0

/-- The operators of a family of generators are operators of spans of diagrams. -/
theorem isCellOp_gen {γ : X → Option (Gen I X Ex)} {d c : List (Letter I)}
    (hγ : IsGenFam α regEx domEx codEx γ d c) (a : X) :
    IsCellOp (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) a
      (fun ur v => Zgen a ur γ v) d c := by
  refine ⟨hγ.target, ⟨fun μ => (γ μ).elim 0 fun g => FreeAlgebra.ι k ([], g, []), fun μ => ?_,
    fun ur v => ?_⟩, fun ur v f => P_Zgen hγ a ur ur v (d ++ v) (by simp) f,
    fun ur v f => Zgen_P hγ a ur ur v (c ++ v) (by simp) f⟩
  · beta_reduce
    cases hg : γ μ with
    | none => exact zero_mem _
    | some g =>
      refine ι_mem_cells ⟨?_, ?_, ?_, ?_⟩
      · simpa using hγ.reg _ _ hg
      · rw [hγ.dom _ _ hg, hγ.cod _ _ hg]
        exact hγ.target _
      · simp [hγ.dom _ _ hg]
      · rw [isDiag_nil_iff]
        simp [hγ.cod _ _ hg]
  · beta_reduce
    rw [Zgen]
    cases hg : γ (wordAct (act α) v a) with
    | none => simp
    | some g => simp [rep_ι]

/-- Operators of spans of diagrams compose. -/
theorem IsCellOp.comp {a : X}
    {T₁ T₂ : List (Letter I) → List (Letter I) →
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)}
    {d e c : List (Letter I)} (h₁ : IsCellOp a T₁ d e) (h₂ : IsCellOp a T₂ e c) :
    IsCellOp a (fun ur v => T₁ ur v * T₂ ur v) d c := by
  obtain ⟨m₁, hm₁, hT₁⟩ := h₁.exists_cell
  obtain ⟨m₂, hm₂, hT₂⟩ := h₂.exists_cell
  refine ⟨fun μ => (h₁.target μ).trans (h₂.target μ),
    ⟨fun μ => m₁ μ * m₂ μ, fun μ => mul_mem_cells (hm₁ μ) (hm₂ μ), fun ur v => ?_⟩,
    fun ur v f => h₁.proj ur v _, fun ur v f => congrArg (T₁ ur v) (h₂.sees ur v f)⟩
  rw [hT₁, hT₂, map_mul, map_mul]

/-- Operators of spans of diagrams can be written between two words. -/
theorem IsCellOp.whisk {a : X}
    {T : List (Letter I) → List (Letter I) →
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)}
    {d c : List (Letter I)} (hT : IsCellOp a T d c) (p q : List (Letter I)) :
    IsCellOp a (fun ur v => T (p.reverse ++ ur) (q ++ v)) (p ++ d ++ q) (p ++ c ++ q) := by
  obtain ⟨m, hm, hTm⟩ := hT.exists_cell
  refine ⟨fun μ => ?_, ⟨fun μ => PresentedBicategory.whisk k p q (m (wordAct (act α) q μ)),
    fun μ => whisk_mem_cells p q (hm _), fun ur v => ?_⟩, fun ur v f => ?_, fun ur v f => ?_⟩
  · rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append, hT.target]
  · rw [hTm, whisk_whisk, wordAct_append, List.reverse_append, List.reverse_reverse]
  · have e := hT.proj (p.reverse ++ ur) (q ++ v) f
    rw [P, List.reverse_append, List.reverse_reverse] at e
    rw [P]
    simpa only [List.append_assoc] using e
  · have e := hT.sees (p.reverse ++ ur) (q ++ v) f
    rw [P, List.reverse_append, List.reverse_reverse] at e
    rw [P]
    simpa only [List.append_assoc] using e

/-- The dots are operators of one-layer diagrams. -/
theorem isCellOp_dot (a : X) (i : I) :
    IsCellOp (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) a
      (fun ur v => Zdot a ur i v) [(1, i)] [(1, i)] :=
  isCellOp_gen (isGenFam_dot i) a

/-- The crossings are operators of one-layer diagrams. -/
theorem isCellOp_cross (a : X) (i j : I) :
    IsCellOp (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) a
      (fun ur v => Zcross a ur i j v) [(1, i), (1, j)] [(1, j), (1, i)] :=
  isCellOp_gen (isGenFam_cross i j) a

/-- The units are operators of one-layer diagrams. -/
theorem isCellOp_unit (a : X) (i : I) :
    IsCellOp (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) a
      (fun ur v => Zunit a ur i v) [] [(-1, i), (1, i)] :=
  isCellOp_gen (isGenFam_unit i) a

/-- The counits are operators of one-layer diagrams. -/
theorem isCellOp_counit (a : X) (i : I) :
    IsCellOp (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) a
      (fun ur v => Zcounit a ur i v) [(1, i), (-1, i)] [] :=
  isCellOp_gen (isGenFam_counit i) a

/-- The sideways crossings are operators of spans of diagrams. -/
theorem isCellOp_sigma (a : X) (i j : I) :
    IsCellOp (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R) a
      (fun ur v => Zsigma a ur i j v) [(1, i), (-1, j)] [(-1, j), (1, i)] :=
  (((isCellOp_unit a j).whisk [] [(1, i), (-1, j)]).comp
    ((isCellOp_cross a j i).whisk [(-1, j)] [(-1, j)])).comp
      ((isCellOp_counit a j).whisk [(-1, j), (1, i)] [])

section Inv

variable {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}

end Inv

end KacMoody

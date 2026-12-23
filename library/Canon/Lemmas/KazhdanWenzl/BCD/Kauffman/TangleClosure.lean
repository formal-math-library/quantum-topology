/-
Closures of framed tangles and traces of the morphisms that they give.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.FramedValue

/-!
# Closures of tangles and traces

A framed tangle with as many ends at the bottom as at the top is closed by arcs on its left.  The
morphism that its closure gives is the trace of the morphism that the tangle gives.

## Main definitions

* `FurtherNotions.UndirectedTangle.closure`: the closure of a framed tangle.
* `TubaWenzl.powTrace`: the trace of an endomorphism of a power of a self-dual object.

## Main results

* `TubaWenzl.framedValue_closure`: closures give traces.
* `TubaWenzl.eq_zero_of_powTrace`: traces detect morphisms.
-/

open BraidRep (tensorPow)
open CategoryTheory MonoidalCategory Diagram Diagram.Sliced
open FurtherNotions FurtherNotions.UndirectedTangle

noncomputable section

namespace FurtherNotions.UndirectedTangle

/-- The rows of `n` minima inside one another. -/
def minRows : ℕ → List (List Elementary)
  | 0 => []
  | n + 1 => pad n n [.min] :: minRows n

/-- The rows of `n` maxima inside one another. -/
def maxRows : ℕ → List (List Elementary)
  | 0 => []
  | n + 1 => maxRows n ++ [pad n n [.max]]

/-- The minima inside one another are a diagram. -/
theorem isSliced_minRows : ∀ n : ℕ, IsSliced (minRows n) 0 (n + n)
  | 0 => rfl
  | n + 1 => by
    have e : simpleEnds (pad n n [.min]) false = n + n := by
      simp [simpleEnds, pad, Elementary.ends]
    exact ⟨by simp [simpleEnds, pad, Elementary.ends]; omega, e ▸ isSliced_minRows n⟩

/-- The maxima inside one another are a diagram. -/
theorem isSliced_maxRows : ∀ n : ℕ, IsSliced (maxRows n) (n + n) 0
  | 0 => rfl
  | n + 1 => isSliced_stack (isSliced_maxRows n) (isSliced_row
      (by simp [simpleEnds, pad, Elementary.ends]; omega)
      (by simp [simpleEnds, pad, Elementary.ends]))

/-- The closure of a framed tangle with as many ends at the bottom as at the top: the ends at the
top are joined to those at the bottom by arcs on the left of the tangle, inside one another. -/
def closure {n : ℕ} (x : UndirectedTangle n n) : UndirectedTangle 0 0 :=
  comp (ofRows (minRows n) (isSliced_minRows n))
    (comp (tensor (strands n) x) (ofRows (maxRows n) (isSliced_maxRows n)))

end FurtherNotions.UndirectedTangle

namespace TubaWenzl

universe w v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] {V : D}
  {k : Type w} [Field k] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] (p : ExactPairing V V) {m n : ℕ}

variable (k) in
/-- The trace over the first factor. -/
def traceFirst (Y Z : D) : (V ⊗ Y ⟶ V ⊗ Z) →ₗ[k] (Y ⟶ Z) where
  toFun f := cupOn p.coevaluation' Y ≫ V ◁ f ≫ capOn p.evaluation' Z
  map_add' f g := by simp [MonoidalPreadditive.whiskerLeft_add]
  map_smul' c f := by simp [MonoidalLinear.whiskerLeft_smul]

variable (k) in
/-- The trace of an endomorphism of a power, over one factor after the other. -/
def powTrace :
    ∀ n : ℕ, (tensorPow V n ⟶ tensorPow V n) →ₗ[k] (tensorPow V 0 ⟶ tensorPow V 0)
  | 0 => LinearMap.id
  | n + 1 => powTrace n ∘ₗ traceFirst k p (tensorPow V n) (tensorPow V n)

variable {p} {Y Z : D}

omit [BraidedCategory D] [Preadditive D] [MonoidalPreadditive D] in
/-- A morphism whose first factor is bent up and down again. -/
theorem whiskerLeft_cupOn_comp_capOn (f : V ⊗ Y ⟶ Z) :
    V ◁ (cupOn p.coevaluation' Y ≫ V ◁ f) ≫ capOn p.evaluation' Z = f := by
  rw [whiskerLeft_comp, Category.assoc, ← capOn_comp, ← Category.assoc, whiskerLeft_cupOn_capOn,
    Category.id_comp]

omit [BraidedCategory D] in
/-- The trace over the first factor of a composite, with that factor bent. -/
theorem traceFirst_comp (f : V ⊗ Y ⟶ Z) (g : V ⊗ Z ⟶ Y) :
    traceFirst k p Y Y (f ≫ cupOn p.coevaluation' Z ≫ V ◁ g) =
      (cupOn p.coevaluation' Y ≫ V ◁ f) ≫ g :=
  calc cupOn p.coevaluation' Y ≫ V ◁ (f ≫ cupOn p.coevaluation' Z ≫ V ◁ g) ≫
          capOn p.evaluation' Y
    _ = cupOn p.coevaluation' Y ≫ V ◁ f ≫ V ◁ (cupOn p.coevaluation' Z ≫ V ◁ g) ≫
          capOn p.evaluation' Y := by rw [whiskerLeft_comp V f, Category.assoc (V ◁ f)]
    _ = cupOn p.coevaluation' Y ≫ V ◁ f ≫ g :=
      congrArg (fun t => cupOn p.coevaluation' Y ≫ V ◁ f ≫ t) (whiskerLeft_cupOn_comp_capOn g)
    _ = (cupOn p.coevaluation' Y ≫ V ◁ f) ≫ g := (Category.assoc _ _ _).symm

/-- The value of the closure of a diagram. -/
theorem isWordValue_closure : ∀ {n : ℕ} {w : List (List Elementary)}
    {f : tensorPow V n ⟶ tensorPow V n}, IsWordValue p w n n f →
      IsWordValue p ((maxRows n ++ w.map (pad n 0)) ++ minRows n) 0 0 (powTrace k p n f)
  | 0, w, f, h => by
    have e : (maxRows 0 ++ w.map (pad 0 0)) ++ minRows 0 = w := by
      simp [maxRows, minRows, show pad 0 0 = id from funext fun s => by simp [pad]]
    exact e.symm ▸ h
  | n + 1, w, f, h => by
    have hs : IsWordValue p (w.map (.id :: ·)) (n + 2) (n + 2) (V ◁ f) := by
      obtain ⟨h, rfl⟩ := h
      exact tangleValue_strand w _ _ h
    have hc := isWordValue_closure (((IsWordValue.row (.maxRow n)).append hs).append
      (.row (.minRow n)))
    have e : (maxRows (n + 1) ++ w.map (pad (n + 1) 0)) ++ minRows (n + 1) =
        (maxRows n ++ ([Elementary.max :: .replicate n .id] ++ w.map (Elementary.id :: ·) ++
          [Elementary.min :: .replicate n .id]).map (pad n 0)) ++ minRows n := by
      simp [maxRows, minRows, pad, List.replicate_succ']
    rw [e]
    exact hc

section Closure

variable {r : kˣ} (hk : p.coevaluation' ≫ (β_ V V).hom = (r⁻¹ : k) • p.coevaluation')

include hk

/-- The closure of a framed tangle gives the trace. -/
theorem framedValue_closure (x : UndirectedTangle n n) :
    framedValue p (closure x) = powTrace k p n (framedValue p x) := by
  obtain ⟨w, h, rfl⟩ := exists_ofRows x
  obtain ⟨H, e⟩ := strands_tensor_ofRows n h
  rw [UndirectedTangle.closure, e, comp_ofRows, comp_ofRows, framedValue_ofRows hk,
    framedValue_ofRows hk]
  exact (IsWordValue.self _).unique (isWordValue_closure (.self h))

end Closure

/-- **Traces detect morphisms.** If tangles span the morphisms between powers and no morphism out of
the unit is negligible, a morphism whose composites with tangles have the trace zero is zero. -/
theorem eq_zero_of_powTrace
    (hspan : ∀ n m : ℕ, Submodule.span k {f | IsTangleValue p n m f} = ⊤)
    (hnd : ∀ {Y : D} (f : 𝟙_ D ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ 𝟙_ D, f ≫ g ≠ 0) :
    ∀ {n m : ℕ} (f : tensorPow V n ⟶ tensorPow V m),
      (∀ g, IsTangleValue p m n g → powTrace k p n (f ≫ g) = 0) → f = 0
  | 0, m, f, h => by
    by_contra hf
    obtain ⟨g, hg⟩ := hnd f hf
    have hs : ∀ g : tensorPow V m ⟶ tensorPow V 0, f ≫ g = 0 := fun g => by
      have hg : g ∈ Submodule.span k {f | IsTangleValue p m 0 f} :=
        (hspan m 0).symm ▸ Submodule.mem_top
      induction hg using Submodule.span_induction with
      | mem g hg => exact h g hg
      | zero => exact Limits.comp_zero
      | add g g' _ _ h h' => rw [Preadditive.comp_add, h, h', add_zero]
      | smul c g _ h => rw [Linear.comp_smul, h, smul_zero]
    exact hg (hs g)
  | n + 1, m, f, h => by
    have h₀ : cupOn p.coevaluation' (tensorPow V n) ≫ V ◁ f = 0 := by
      refine eq_zero_of_powTrace hspan hnd (n := n) (m := m + 1) _ fun g hg => ?_
      exact (congrArg (powTrace k p n) (traceFirst_comp (k := k) f g).symm).trans
        (h _ ((IsTangleValue.cup m).comp hg.strand))
    refine (whiskerLeft_cupOn_comp_capOn (p := p) f).symm.trans ?_
    rw [h₀, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]
    rfl

end TubaWenzl

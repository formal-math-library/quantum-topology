/-
The nested caps of the normal forms as operators of spans of diagrams.
-/
import Canon.Lemmas.KacMoody.Spanning.PosOp

/-!
# The nested caps

* `KacMoody.Spanning.capsP a ur v br`: the nested caps `ε'` from `F_b E_(b.reverse)` to the
  empty word between the words `ur.reverse` and `v`, projected; they form a family of operators
  of spans of diagrams (`KacMoody.Spanning.isSpanOp_capsP`) and agree with
  `KacMoody.Spanning.capsOp` on the families concentrated at the empty word
  (`KacMoody.Spanning.capsOp_eq_capsP`).
* `KacMoody.Spanning.isCellOp_dotF`, `KacMoody.Spanning.isSpanOp_bubCW`,
  `KacMoody.Spanning.isSpanOp_bubCCW`: the dots on the letters `F` and the bubbles are
  operators of spans of diagrams.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- A family of operators of spans of diagrams, up to equalities of the operators and of the
two words. -/
theorem _root_.KacMoody.IsSpanOp.of_eq {a : X}
    {T T' : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d c d' c' : List (Letter I)} (hT : IsSpanOp a T d c) (h : ∀ ur v, T' ur v = T ur v)
    (hd : d' = d) (hc : c' = c) : IsSpanOp a T' d' c' := by
  subst hd hc
  obtain rfl : T' = T := funext fun ur => funext fun v => h ur v
  exact hT

/-- The dots of `U` are operators of one-layer diagrams. -/
theorem isCellOp_dotU (a : X) (i : I) :
    IsCellOp (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) a
      (fun ur v => Zdot a ur i v) [(1, i)] [(1, i)] :=
  isCellOp_dot a i

/-- The crossings of `U` are operators of one-layer diagrams. -/
theorem isCellOp_crossU (a : X) (i j : I) :
    IsCellOp (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) a
      (fun ur v => Zcross a ur i j v) [(1, i), (1, j)] [(1, j), (1, i)] :=
  isCellOp_cross a i j

/-- The cups `η` of `U` are operators of one-layer diagrams. -/
theorem isCellOp_unitU (a : X) (i : I) :
    IsCellOp (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) a
      (fun ur v => Zunit a ur i v) [] [(-1, i), (1, i)] :=
  isCellOp_unit a i

/-- The caps `ε` of `U` are operators of one-layer diagrams. -/
theorem isCellOp_counitU (a : X) (i : I) :
    IsCellOp (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) a
      (fun ur v => Zcounit a ur i v) [(1, i), (-1, i)] [] :=
  isCellOp_counit a i

/-- The sideways crossings of `U` are operators of spans of diagrams. -/
theorem isCellOp_sigmaU (a : X) (i j : I) :
    IsCellOp (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) a
      (fun ur v => Zsigma a ur i j v) [(1, i), (-1, j)] [(-1, j), (1, i)] :=
  isCellOp_sigma a i j

/-- The crossings of two strands `F` of `U` are operators of spans of diagrams. -/
theorem isCellOp_crossFU (a : X) (i j : I) :
    IsCellOp (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) a
      (fun ur v => ZcrossF a ur i j v) [(-1, i), (-1, j)] [(-1, j), (-1, i)] :=
  isCellOp_crossF a i j

/-- The dots on the letters `F_i` are operators of spans of diagrams. -/
theorem isCellOp_dotF (a : X) (i : I) :
    IsCellOp (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) a
      (fun ur v => ZdotF a ur i v) [(-1, i)] [(-1, i)] :=
  (((isCellOp_unit a i).whisk [] [(-1, i)]).comp
    ((isCellOp_dot a i).whisk [(-1, i)] [(-1, i)])).comp
      ((isCellOp_counit a i).whisk [(-1, i)] [])

/-- The clockwise bubbles with dots are operators of spans of diagrams from the empty word to
itself. -/
theorem isSpanOp_bubCW (a : X) (i : I) (m : ℕ) :
    IsSpanOp (α := α) (R := R) a (fun ur v => ZbubCW a ur i m v) [] [] := by
  have hl := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
  have hd := ((isCellOp_dotU (α := α) (R := R) a i).whisk [] [(-1, i)]).isSpanOp
  have hc := (isCellOp_counitU (α := α) (R := R) a i).isSpanOp
  refine ((hl.comp (hd.pow m)).comp hc).of_eq (fun ur v => ?_) rfl rfl
  ext f : 1
  simp only [ZbubCW, Module.End.mul_apply, List.nil_append, List.reverse_nil]
  exact (Zlunit_P a ur ur i v _ rfl _).symm

/-- The counterclockwise bubbles with dots are operators of spans of diagrams from the empty
word to itself. -/
theorem isSpanOp_bubCCW (a : X) (i : I) (m : ℕ) :
    IsSpanOp (α := α) (R := R) a (fun ur v => ZbubCCW a ur i m v) [] [] := by
  have hl := (isCellOp_unitU (α := α) (R := R) a i).isSpanOp
  have hd := ((isCellOp_dotU (α := α) (R := R) a i).whisk [(-1, i)] []).isSpanOp
  have hc := (isCellOp_lcounit (α := α) (R := R) a i).isSpanOp
  refine ((hl.comp (hd.pow m)).comp hc).of_eq (fun ur v => ?_) rfl rfl
  ext f : 1
  simp only [ZbubCCW, Module.End.mul_apply, List.nil_append, List.reverse_nil,
    List.reverse_cons, List.append_nil, List.cons_append]
  exact (Zunit_P a ur ur i v _ rfl _).symm

/-- The nested caps `ε'` from `F_b E_(b.reverse)` to the empty word between the words
`ur.reverse` and `v`, indexed by `br = b.reverse`, after the projection onto the entries at
`ur.reverse ++ v`. -/
noncomputable def capsP (a : X) (ur v : List (Letter I)) : List I → Module.End k (UFam k α R a)
  | [] => P a ur v
  | j :: br => Zlcounit a (Fword br ++ ur) j (Eword br ++ v) * capsP a ur v br

/-- The nested caps are operators of spans of diagrams. -/
theorem isSpanOp_capsP (a : X) (br : List I) :
    IsSpanOp (α := α) (R := R) a (fun ur v => capsP a ur v br)
      ((Fword br).reverse ++ Eword br) [] := by
  induction br with
  | nil => exact isSpanOp_P a []
  | cons j br ih =>
    have h1 := ((isCellOp_lcounit (α := α) (R := R) a j).whisk (Fword br).reverse
      (Eword br)).isSpanOp
    refine ((h1.of_eq (T' := fun ur v => Zlcounit a (Fword br ++ ur) j (Eword br ++ v))
      (d' := (Fword (j :: br)).reverse ++ Eword (j :: br))
      (c' := (Fword br).reverse ++ Eword br) (fun ur v => ?_) ?_ ?_).comp ih).of_eq
      (fun ur v => rfl) rfl rfl
    · rw [List.reverse_reverse]
    · simp
    · simp

/-- On a family concentrated at the empty word, the nested caps of the normal forms are the
projected nested caps. -/
theorem capsOp_eq_capsP (a : X) (br : List I) (g : UFam k α R a) (hg : P a [] [] g = g) :
    capsOp a br g = capsP a [] [] br g := by
  induction br with
  | nil => rw [capsOp_nil, capsP, hg, Module.End.one_apply]
  | cons j br ih =>
    rw [capsOp_cons, capsP, Module.End.mul_apply, Module.End.mul_apply, ih, List.append_nil,
      List.append_nil]

/-- A polynomial in the bubbles at the empty word keeps the families concentrated at the
empty word. -/
theorem P_adjoin_farBub (a : X) {B : Module.End k (UFam k α R a)}
    (hB : B ∈ Algebra.adjoin k (farBub k α R a)) (g : UFam k α R a) (hg : P a [] [] g = g) :
    P a [] [] (B g) = B g := by
  induction hB using Algebra.adjoin_induction generalizing g with
  | mem B hB =>
    obtain ⟨i, m, rfl | rfl⟩ := hB
    · exact (isSpanOp_bubCW a i m).proj [] [] g
    · exact (isSpanOp_bubCCW a i m).proj [] [] g
  | algebraMap r => rw [Module.algebraMap_end_apply, map_smul, hg]
  | add B B' _ _ ih ih' => rw [LinearMap.add_apply, map_add, ih g hg, ih' g hg]
  | mul B B' _ _ ih ih' => rw [Module.End.mul_apply, ih _ (ih' g hg)]

/-- The seed is concentrated at the empty word. -/
theorem P_seed (a : X) : P a [] [] (seed k α R a) = seed k α R a :=
  P_P a [] [] _

end Spanning

end KacMoody

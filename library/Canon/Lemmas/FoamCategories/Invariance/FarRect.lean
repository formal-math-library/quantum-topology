/-
Two blocks of strands of distant colours pass each other.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarSwap

/-!
# Two blocks of strands of distant colours pass each other

For words `W` and `V` whose colours are distant from each other (`FoamCat.IsFarWords`) the
complete crossing `FoamCat.farRect` from `W V` to `V W` has the complete crossing back as its
inverse (`FoamCat.farRect_mul_farRect`).  Operators that pass single strands pass it on the left
block (`FoamCat.PassesRightWord.of_passesRight`) and on the right block
(`FoamCat.PassesRightWord.left`), and passing is kept by composites, linear combinations and
words written around.
-/

universe u v w

open PresentedBicategory KacMoody KacMoody.Spanning

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The colours of the word `W` are distant from those of `V`. -/
def IsFarWords (Q : I → I → MvPolynomial (Fin 2) k) (W V : List (Letter I)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ V, IsFarPair Q x.2 y.2

/-- Far words stay far in the other order. -/
theorem IsFarWords.symm {W V : List (Letter I)} (hWV : IsFarWords Q W V) : IsFarWords Q V W :=
  fun x hx y hy => (hWV y hy x hx).symm

variable (a : X)

/-- The block `W` crosses the block `V` on its right. -/
noncomputable def farRect : List (Letter I) → List (Letter I) → List (Letter I) →
    List (Letter I) → Module.End k (UFam k α R a)
  | ur, W, [], v => P a ur (W ++ v)
  | ur, W, l :: V, v => passRow a ur W l (V ++ v) * farRect (l :: ur) W V v

/-- A crossing of two blocks is a span of diagrams. -/
theorem isSpanOp_farRect : ∀ W V : List (Letter I),
    IsSpanOp (α := α) (R := R) a (fun ur v => farRect a ur W V v) (W ++ V) (V ++ W)
  | W, [] => by simpa [farRect] using
      isSpanOp_P (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) a W
  | W, l :: V => by
    have h₁ := (isSpanOp_passRow (α := α) (R := R) a l W).whisk [] V
    have h₂ := (isSpanOp_farRect W V).whisk [l] []
    simp only [List.nil_append, List.append_nil, List.reverse_nil, List.cons_append,
      List.reverse_cons, List.append_assoc] at h₁ h₂
    simpa [farRect] using h₁.comp h₂

variable {a}

/-- The row of a concatenation is two rows. -/
theorem passRow_append : ∀ (W₁ W₂ : List (Letter I)) (ur : List (Letter I)) (l : Letter I)
    (v : List (Letter I)),
    (passRow a ur (W₁ ++ W₂) l v : Module.End k (UFam k α R a)) =
      passRow a (W₁.reverse ++ ur) W₂ l v * passRow a ur W₁ l (W₂ ++ v)
  | [], W₂, ur, l, v => by
    ext f : 1
    simpa [passRow] using ((isSpanOp_passRow (α := α) (R := R) a l W₂).sees ur v f).symm
  | x :: W₁, W₂, ur, l, v => by
    simp only [List.cons_append, passRow, passRow_append W₁, mul_assoc, List.reverse_cons,
      List.append_assoc, List.nil_append]

/-- The crossing of a concatenation of two blocks with a block is two crossings. -/
theorem farRect_append : ∀ (V W₁ W₂ ur : List (Letter I)) (v : List (Letter I)),
    (farRect a ur (W₁ ++ W₂) V v : Module.End k (UFam k α R a)) =
      farRect a (W₁.reverse ++ ur) W₂ V v * farRect a ur W₁ V (W₂ ++ v)
  | [], W₁, W₂, ur, v => by
    ext f : 1
    simp [farRect, P, List.append_assoc]
  | l :: V, W₁, W₂, ur, v => by
    ext f : 1
    have e := fun g => ((isSpanOp_passRow (α := α) (R := R) a l W₁).exch
      (isSpanOp_farRect (α := α) (R := R) a W₂ V) ur [] v g)
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_assoc, List.reverse_append] at e
    simp only [farRect, passRow_append W₁ W₂, farRect_append V W₁ W₂, Module.End.mul_apply]
    rw [e]

/-- A strand crossing a block and back is the identity when this holds for each strand of the
block. -/
theorem passRow_mul_farRect_of_swap :
    ∀ (W : List (Letter I)) (l : Letter I) (ur v : List (Letter I)),
    (∀ x ∈ W, ∀ ur v, (farSwap a ur x l v * farSwap a ur l x v : Module.End k (UFam k α R a)) =
      P a ur (x :: l :: v)) →
    (passRow a ur W l v * farRect a ur [l] W v : Module.End k (UFam k α R a)) =
      P a ur (W ++ l :: v)
  | [], l, ur, v, _ => by
    ext f : 1
    simp [farRect, passRow]
  | x :: W, l, ur, v, hW => by
    ext f : 1
    have hx : ∀ g, farSwap a ur x l (W ++ v) (farSwap a ur l x (W ++ v) g) =
        (P a ur (x :: l :: (W ++ v)) g : UFam k α R a) := fun g =>
      LinearMap.congr_fun (hW x (by simp) ur (W ++ v)) g
    have hs := (isSpanOp_passRow (α := α) (R := R) a l W).sees (x :: ur) v
    have ih := fun g => LinearMap.congr_fun (passRow_mul_farRect_of_swap W l (x :: ur) v
      (fun y hy => hW y (by simp [hy]))) g
    simp only [Module.End.mul_apply, List.cons_append] at ih hs
    have hp : ∀ g, P a (l :: ur) (x :: (W ++ v)) (farSwap a ur l x (W ++ v) g) =
        (farSwap a ur l x (W ++ v) g : UFam k α R a) := fun g => by
      simpa [P_cons] using
        (isCellOp_farSwap (α := α) (R := R) a l x).proj ur (W ++ v) g
    simp only [passRow, farRect, Module.End.mul_apply, List.cons_append, List.nil_append, hp, hx]
    simp only [← P_cons a x, hs, ih]

/-- A strand crossing a block and back is the identity. -/
theorem passRow_mul_farRect [HasCoreRel α Q R] [HasLeftRel α h Q c R] (W : List (Letter I))
    (l : Letter I) (ur v : List (Letter I)) (hW : IsFarWords Q W [l]) :
    (passRow a ur W l v * farRect a ur [l] W v : Module.End k (UFam k α R a)) =
      P a ur (W ++ l :: v) :=
  passRow_mul_farRect_of_swap W l ur v fun x hx ur v =>
    farSwap_mul_farSwap (h := h) (c := c) a (hW x hx l (by simp)) ur v

/-- Two blocks of distant colours crossing and back are the identity. -/
theorem farRect_mul_farRect [HasCoreRel α Q R] [HasLeftRel α h Q c R] :
    ∀ (V W : List (Letter I)) (ur v : List (Letter I)), IsFarWords Q W V →
    (farRect a ur W V v * farRect a ur V W v : Module.End k (UFam k α R a)) =
      P a ur (W ++ (V ++ v))
  | [], W, ur, v, _ => by
    ext f : 1
    have e : ∀ (W ur : List (Letter I)),
        (farRect a ur [] W v : Module.End k (UFam k α R a)) = P a ur (W ++ v) := by
      intro W
      induction W with
      | nil => intro ur; rfl
      | cons l W ih =>
        intro ur
        ext f : 1
        simp [farRect, passRow, ih, P_cons]
    simp [farRect, e]
  | l :: V, W, ur, v, hW => by
    ext f : 1
    have hs := (isSpanOp_passRow (α := α) (R := R) a l W).sees ur (V ++ v)
    have ih := fun g => LinearMap.congr_fun (farRect_mul_farRect V W (l :: ur) v
      (fun x hx y hy => hW x hx y (by simp [hy]))) g
    have hp := fun g => LinearMap.congr_fun (passRow_mul_farRect (α := α) (h := h)
      (c := c) (Q := Q) (R := R) (a := a) W l ur (V ++ v) (fun x hx y hy => hW x hx y (by
        rw [List.mem_singleton.1 hy]; simp))) g
    simp only [Module.End.mul_apply, List.cons_append] at ih hp hs
    have hd := farRect_append (α := α) (R := R) (a := a) W [l] V ur v
    simp only [List.singleton_append, List.reverse_singleton] at hd
    simp only [farRect, hd, Module.End.mul_apply, ih, P_cons, hs, hp, List.cons_append]

/-- The operators `T`, spans from `d` to `c`, pass the block `V` on their right. -/
def PassesRightWord (T : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a))
    (d e V : List (Letter I)) : Prop :=
  ∀ ur v, T ur (V ++ v) * farRect a ur e V v = farRect a ur d V v * T (V.reverse ++ ur) v

variable {T T' : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
  {d e e' V : List (Letter I)}

/-- What passes single strands passes blocks of them. -/
theorem PassesRightWord.of_passesRight (hT : IsSpanOp a T d e) : ∀ V : List (Letter I),
    (∀ l ∈ V, PassesRight a T d e l) → PassesRightWord T d e V
  | [], _, ur, v => by
    ext f : 1
    have e₁ := hT.sees ur v f
    have e₂ := hT.proj ur v f
    simp only [farRect, Module.End.mul_apply, List.nil_append, List.reverse_nil] at e₁ e₂ ⊢
    rw [e₁, e₂]
  | l :: V, hl, ur, v => by
    have h₁ := hl l (by simp) ur (V ++ v)
    have h₂ := of_passesRight hT V (fun x hx => hl x (by simp [hx])) (l :: ur) v
    simp only [farRect, List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append]
      at h₁ h₂ ⊢
    rw [← mul_assoc, h₁, mul_assoc, h₂, mul_assoc]

/-- What passes a block on its right passes it on its left. -/
theorem PassesRightWord.left [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hT : IsSpanOp a T d e)
    {W : List (Letter I)} (hW : PassesRightWord T d e W) (hd : IsFarWords Q W d)
    (he : IsFarWords Q e W) (ur v : List (Letter I)) :
    T (W.reverse ++ ur) v * farRect a ur W e v = farRect a ur W d v * T ur (W ++ v) := by
  ext f : 1
  have hdd := fun g => LinearMap.congr_fun (farRect_mul_farRect (R := R) (α := α) (h := h)
    (c := c) (Q := Q) (a := a) d W ur v hd) g
  have hee := fun g => LinearMap.congr_fun (farRect_mul_farRect (R := R) (α := α) (h := h)
    (c := c) (Q := Q) (a := a) W e ur v he) g
  have hwv := fun g => LinearMap.congr_fun (hW ur v) g
  have hsees := hT.sees ur (W ++ v) f
  have hproj := fun g => hT.proj (W.reverse ++ ur) v g
  simp only [Module.End.mul_apply] at hdd hee hwv
  rw [Module.End.mul_apply, Module.End.mul_apply]
  conv_rhs => rw [← hsees, ← hee, hwv, hdd]
  simpa [P, List.append_assoc] using (hproj (farRect a ur W e v f)).symm

/-- The projection passes everything. -/
theorem passesRight_P (d : List (Letter I)) (l : Letter I) :
    PassesRight (α := α) (R := R) a (fun ur v => P a ur (d ++ v)) d d l := by
  intro ur v
  ext f : 1
  have e₁ := (isSpanOp_passRow (α := α) (R := R) a l d).proj ur v f
  have e₂ := (isSpanOp_passRow (α := α) (R := R) a l d).sees ur v f
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂
  simp only [Module.End.mul_apply, e₁, P_cons, e₂]

end FoamCat

namespace FoamCat.PassesRight

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {a : X} {T T' : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
  {d e e' : List (Letter I)} {l : Letter I}

/-- Composites pass. -/
theorem comp (hT : PassesRight a T d e l) (hT' : PassesRight a T' e e' l) :
    PassesRight a (fun ur v => T ur v * T' ur v) d e' l := fun ur v => by
  simp only [mul_assoc]
  rw [hT', ← mul_assoc, hT, mul_assoc]

/-- Multiples pass. -/
theorem smul (r : k) (hT : PassesRight a T d e l) :
    PassesRight a (fun ur v => r • T ur v) d e l := fun ur v => by
  simp only [smul_mul_assoc, mul_smul_comm, hT ur v]

/-- Operators with words written around pass. -/
theorem whisk (hS : IsSpanOp a T d e) (hT : PassesRight a T d e l) (p q : List (Letter I)) :
    PassesRight a (fun ur v => T (p.reverse ++ ur) (q ++ v)) (p ++ d ++ q) (p ++ e ++ q) l := by
  intro ur v
  ext f : 1
  have e₁ := fun g => hS.exch (isSpanOp_passRow (α := α) (R := R) a l q) (p.reverse ++ ur) [] v g
  have e₂ := fun g => (isSpanOp_passRow (α := α) (R := R) a l p).exch hS ur [] (q ++ v) g
  have e₃ := fun g => LinearMap.congr_fun (hT (p.reverse ++ ur) (q ++ v)) g
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_assoc, List.reverse_append, Module.End.mul_apply] at e₁ e₂ e₃
  simp only [passRow_append, Module.End.mul_apply, List.append_assoc, e₁, e₂, e₃]

end FoamCat.PassesRight

/-
Strands of distant colours pass each other.
-/
import Canon.Lemmas.KacMoody.Brundan.Pitchfork
import Canon.Lemmas.KacMoody.Canonical.Span.DownLift
import Canon.Lemmas.KacMoody.Spanning.Base
import Canon.Lemmas.KacMoody.Spanning.ClosedCross
import Canon.Lemmas.KacMoody.Spanning.ClosedDot
import Canon.Lemmas.KacMoody.Spanning.HalfPitchfork

/-!
# Strands of distant colours pass each other

Two colours `i ≠ j` with `Q_ij = Q_ji = 1` are distant (`FoamCat.IsFarPair`). The crossings of two
strands of distant colours, of any directions, are inverse to each other
(`FoamCat.farSwap_mul_farSwap`), and the dots, crossings, cups and caps of the colour `i` pass
through them (`FoamCat.PassesRight`). So a block of strands of colours distant from those of a
second block crosses it by an invertible operator that the diagrams of either block pass.

## Main definitions

* `FoamCat.farSwap`: the crossing of two strands.
* `FoamCat.passRow`: the strands of a word cross one strand to their right.
-/

universe u v w

open PresentedBicategory KacMoody KacMoody.Spanning

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- Two colours are distant when they differ and their entries of `Q` are `1`. -/
structure IsFarPair (Q : I → I → MvPolynomial (Fin 2) k) (i j : I) : Prop where
  /-- The colours differ. -/
  ne : i ≠ j
  /-- The entry of the first colour and the second is `1`. -/
  eq_one : Q i j = 1
  /-- The entry of the second colour and the first is `1`. -/
  eq_one' : Q j i = 1

/-- A far pair stays far in the other order. -/
theorem IsFarPair.symm {i j : I} (hij : IsFarPair Q i j) : IsFarPair Q j i :=
  ⟨hij.ne.symm, hij.eq_one', hij.eq_one⟩

variable (a : X)

/-- The crossing of two strands, of any directions, from the word `l l'` to the word `l' l`. -/
noncomputable def farSwap (ur : List (Letter I)) (l l' : Letter I) (v : List (Letter I)) :
    Module.End k (UFam k α R a) :=
  if l.1 = 1 then
    if l'.1 = 1 then Zcross a ur l.2 l'.2 v else Zsigma a ur l.2 l'.2 v
  else
    if l'.1 = 1 then Zsigma' a ur l'.2 l.2 v else ZcrossF a ur l.2 l'.2 v

/-- The crossing of two strands is a span of diagrams. -/
theorem isCellOp_farSwap (l l' : Letter I) :
    IsCellOp (α := α) (R := R) a (fun ur v => farSwap a ur l l' v) [l, l'] [l', l] := by
  obtain ⟨s, i⟩ := l
  obtain ⟨t, j⟩ := l'
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  · exact isCellOp_crossU a i j
  · exact isCellOp_sigmaU a i j
  · exact isCellOp_sigma' a j i
  · exact isCellOp_crossFU a i j

/-- The crossings of two strands `E` of distant colours are inverse to each other. -/
theorem cross_mul_cross_far [HasCoreRel α Q R] {i j : I} (hij : IsFarPair Q i j)
    (ur v : List (Letter I)) :
    (Zcross a ur i j v * Zcross a ur j i v : Module.End k (UFam k α R a)) =
      P a ur ((1, i) :: (1, j) :: v) := by
  ext f : 1
  rw [Module.End.mul_apply, Zcross_Zcross (Q := Q), hij.eq_one']
  rcases subsingleton_or_nontrivial k with hk | hk
  · have := Module.subsingleton k (UFam k α R a)
    exact Subsingleton.elim _ _
  · simp [KLRAlgebra.evalTwo, MvPolynomial.coeff_one]

/-- The crossings of two strands `F` of distant colours are inverse to each other. -/
theorem crossF_mul_crossF_far [HasCoreRel α Q R] [HasLeftRel α h Q c R] {i j : I}
    (hij : IsFarPair Q i j) (ur v : List (Letter I)) :
    (ZcrossF a ur i j v * ZcrossF a ur j i v : Module.End k (UFam k α R a)) =
      P a ur ((-1, i) :: (-1, j) :: v) := by
  ext f : 1
  have hy := fun s t => (isCellOp_crossFU (α := α) (R := R) a s t).isSpanOp
  have hu := fun s => (isCellOp_lunit (α := α) (R := R) a s).isSpanOp
  have hl := fun s => (isCellOp_lcounit (α := α) (R := R) a s).isSpanOp
  have hx := (isCellOp_crossU (α := α) (R := R) a j i).isSpanOp
  -- the two cups that undo the nested caps
  have hzig : ∀ g : UFam k α R a, Zlunit a ((-1, j) :: (-1, i) :: ur) j v
      (Zlunit a ((1, j) :: (-1, j) :: (-1, i) :: ur) i ((-1, j) :: v)
        (Zlcounit a ((-1, i) :: ur) j ((1, i) :: (-1, i) :: (-1, j) :: v)
          (Zlcounit a ur i ((-1, i) :: (-1, j) :: v) g))) =
      P a ur ((-1, i) :: (-1, j) :: v) g := fun g => by
    have e₁ := fun g => (hl j).exch (hu i) ((-1, i) :: ur) [] ((-1, j) :: v) g
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_nil] at e₁
    rw [← e₁, Zlunit_Zlcounit', P_Zlunit a _ _ _ _ _ (by simp), Zlunit_Zlcounit']
  -- the composite of the crossings passes to the nested caps, where it is the identity
  have hcc : ∀ w g, Zcross a ((-1, j) :: (-1, i) :: ur) j i w
      (Zcross a ((-1, j) :: (-1, i) :: ur) i j w g) =
      (P a ((-1, j) :: (-1, i) :: ur) ((1, j) :: (1, i) :: w) g : UFam k α R a) :=
    fun w g => LinearMap.congr_fun (cross_mul_cross_far a hij.symm _ w) g
  have hcaps : ∀ g : UFam k α R a,
      ZcrossF a ur i j ((1, j) :: (1, i) :: (-1, i) :: (-1, j) :: v)
        (ZcrossF a ur j i ((1, j) :: (1, i) :: (-1, i) :: (-1, j) :: v)
          (Zlcounit a ((-1, i) :: ur) j ((1, i) :: (-1, i) :: (-1, j) :: v)
            (Zlcounit a ur i ((-1, i) :: (-1, j) :: v) g))) =
      Zlcounit a ((-1, i) :: ur) j ((1, i) :: (-1, i) :: (-1, j) :: v)
        (Zlcounit a ur i ((-1, i) :: (-1, j) :: v) g) := fun g => by
    have e₃ := fun g => (hy i j).exch hx ur [] ((-1, i) :: (-1, j) :: v) g
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at e₃
    rw [ZcrossF_Zlcounit_Zlcounit (h := h) (c := c) (Q := Q), e₃,
      ZcrossF_Zlcounit_Zlcounit (h := h) (c := c) (Q := Q), hcc]
    have e := (hl j).proj ((-1, i) :: ur) ((1, i) :: (-1, i) :: (-1, j) :: v)
      (Zlcounit a ur i ((-1, i) :: (-1, j) :: v) g)
    simpa [P_cons] using e
  have e₄ := fun g => (hy i j).exch (hu j) ur [] v g
  have e₅ := fun g => (hy j i).exch (hu j) ur [] v g
  have e₆ := fun g => (hy i j).exch (hu i) ur [(1, j)] ((-1, j) :: v) g
  have e₇ := fun g => (hy j i).exch (hu i) ur [(1, j)] ((-1, j) :: v) g
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_nil] at e₄ e₅ e₆ e₇
  rw [← hzig f, ← hcaps, ← e₆, ← e₄, ← e₇, ← e₅, hzig, Module.End.mul_apply]
  exact congrArg (ZcrossF a ur i j v) ((hy j i).sees ur v f).symm

/-- The crossings of two strands of distant colours are inverse to each other. -/
theorem farSwap_mul_farSwap [HasCoreRel α Q R] [HasLeftRel α h Q c R] {l l' : Letter I}
    (hl : IsFarPair Q l.2 l'.2) (ur v : List (Letter I)) :
    (farSwap a ur l l' v * farSwap a ur l' l v : Module.End k (UFam k α R a)) =
      P a ur (l :: l' :: v) := by
  obtain ⟨s, i⟩ := l
  obtain ⟨t, j⟩ := l'
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  · exact cross_mul_cross_far a hl ur v
  · exact LinearMap.ext fun f => Zsigma_Zsigma'_of_ne (h := h) (c := c) (Q := Q) a ur hl.ne v f
  · exact LinearMap.ext fun f =>
      Zsigma'_Zsigma_of_ne (h := h) (c := c) (Q := Q) a ur hl.ne.symm v f
  · exact crossF_mul_crossF_far (h := h) (c := c) a hl ur v

/-- The strands of the word `W` cross the strand `l` on their right. -/
noncomputable def passRow : List (Letter I) → List (Letter I) → Letter I → List (Letter I) →
    Module.End k (UFam k α R a)
  | ur, [], l, v => P a ur (l :: v)
  | ur, x :: W, l, v => passRow (x :: ur) W l v * farSwap a ur x l (W ++ v)

/-- A row is a span of diagrams. -/
theorem isSpanOp_passRow (l : Letter I) : ∀ W : List (Letter I),
    IsSpanOp (α := α) (R := R) a (fun ur v => passRow a ur W l v) (W ++ [l]) (l :: W)
  | [] => by simpa [passRow] using
      isSpanOp_P (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (R := R) a [l]
  | x :: W => by
    have h₁ := (isSpanOp_passRow l W).whisk [x] []
    have h₂ := ((isCellOp_farSwap (α := α) (R := R) a x l).isSpanOp).whisk [] W
    simp only [List.nil_append, List.append_nil, List.reverse_nil, List.cons_append,
      List.reverse_cons] at h₁ h₂
    simpa [passRow] using h₁.comp h₂

/-- The operators `T`, spans from `d` to `c`, pass a strand `l` on their right. -/
def PassesRight (T : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a))
    (d c : List (Letter I)) (l : Letter I) : Prop :=
  ∀ ur v, T ur (l :: v) * passRow a ur c l v = passRow a ur d l v * T (l :: ur) v

/-- The row of one strand is a crossing. -/
theorem passRow_one (ur : List (Letter I)) (x l : Letter I) (v : List (Letter I)) :
    (passRow a ur [x] l v : Module.End k (UFam k α R a)) = farSwap a ur x l v := by
  ext f : 1
  have e := (isCellOp_farSwap (α := α) (R := R) a x l).proj ur v f
  simpa [passRow, P_cons] using e

/-- The row of two strands is two crossings. -/
theorem passRow_two (ur : List (Letter I)) (x y l : Letter I) (v : List (Letter I)) :
    (passRow a ur [x, y] l v : Module.End k (UFam k α R a)) =
      farSwap a (x :: ur) y l v * farSwap a ur x l (y :: v) := by
  rw [passRow, passRow_one]
  rfl

/-- A row of no strands is a projection. -/
theorem passRow_nil (ur : List (Letter I)) (l : Letter I) (v : List (Letter I)) :
    (passRow a ur [] l v : Module.End k (UFam k α R a)) = P a ur (l :: v) :=
  rfl

section Generators

variable [hcore : HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R] {i : I} {l : Letter I}
  (hne : i ≠ l.2)

include hne hcore hleft

omit hleft in
/-- Dots pass strands of other colours. -/
theorem passesRight_dot :
    PassesRight (α := α) (R := R) a (fun ur v => Zdot a ur i v) [(1, i)] [(1, i)] l := by
  obtain ⟨t, j⟩ := l
  intro ur v
  ext f : 1
  simp only [passRow_one, Module.End.mul_apply]
  rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  · exact Zdot_Zcross_of_ne (Q := Q) a ur hne v f
  · exact Zdot_Zsigma_of_ne (Q := Q) a ur hne v f

omit hleft in
/-- Crossings of one colour pass strands of other colours. -/
theorem passesRight_cross :
    PassesRight (α := α) (R := R) a (fun ur v => Zcross a ur i i v)
      [(1, i), (1, i)] [(1, i), (1, i)] l := by
  obtain ⟨t, j⟩ := l
  intro ur v
  ext f : 1
  simp only [passRow_two, Module.End.mul_apply]
  rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  · exact Zcross_braid_of_ne (Q := Q) a ur hne i v f
  · exact Zcross_Zsigma_Zsigma_of_ne (Q := Q) a ur i hne.symm v f

variable (hl : l.1 = 1 ∨ IsFarPair Q i l.2)

include hl

/-- The cups of the first duality pass strands `E` of other colours and all strands of distant
colours. -/
theorem passesRight_unit :
    PassesRight (α := α) (R := R) a (fun ur v => Zunit a ur i v) [] [(-1, i), (1, i)] l := by
  obtain ⟨t, j⟩ := l
  intro ur v
  ext f : 1
  have hp : ∀ f : UFam k α R a, P a ur ((t, j) :: v) (Zunit a ((t, j) :: ur) i v f) =
      Zunit a ((t, j) :: ur) i v f := fun f => P_Zunit a _ _ _ _ _ (by simp) f
  simp only [passRow_two, passRow_nil, Module.End.mul_apply, hp]
  rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  · rw [← Zunit_Zsigma (Q := Q),
      Zsigma_Zsigma'_of_ne (h := h) (c := c) (Q := Q) a ur hne.symm,
      Zunit_P a _ _ _ _ _ (by simp)]
  · have hl := hl.resolve_left (by simp)
    have e : ∀ w g, ZcrossF a ur j i w (ZcrossF a ur i j w g) =
        (P a ur ((-1, j) :: (-1, i) :: w) g : UFam k α R a) := fun w g =>
      LinearMap.congr_fun (crossF_mul_crossF_far (h := h) (c := c) a hl.symm ur w) g
    rw [← Zunit_ZcrossF (Q := Q), e, Zunit_P a _ _ _ _ _ (by simp)]

/-- The caps of the first duality pass strands `E` of other colours and all strands of distant
colours. -/
theorem passesRight_counit :
    PassesRight (α := α) (R := R) a (fun ur v => Zcounit a ur i v) [(1, i), (-1, i)] [] l := by
  obtain ⟨t, j⟩ := l
  intro ur v
  ext f : 1
  simp only [passRow_two, passRow_nil, Module.End.mul_apply,
    Zcounit_P a ur ur i ((t, j) :: v) ((t, j) :: v) rfl]
  rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  · rw [← Zsigma_Zcounit (Q := Q),
      Zsigma'_Zsigma_of_ne (h := h) (c := c) (Q := Q) a ((1, i) :: ur) hne.symm,
      P_Zcounit a _ _ _ _ _ (by simp)]
  · have hl := hl.resolve_left (by simp)
    have e : ∀ g, ZcrossF a ((1, i) :: ur) i j v (ZcrossF a ((1, i) :: ur) j i v g) =
        (P a ((1, i) :: ur) ((-1, i) :: (-1, j) :: v) g : UFam k α R a) := fun g =>
      LinearMap.congr_fun (crossF_mul_crossF_far (h := h) (c := c) a hl _ v) g
    rw [Zsigma_Zcounit' (Q := Q), e, P_Zcounit a _ _ _ _ _ (by simp)]

end Generators

section Generators

variable [hcore : HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R] {i : I} {l : Letter I}
  (hl : IsFarPair Q i l.2)

include hl hcore hleft

/-- The cups of the second duality pass strands of distant colours. -/
theorem passesRight_lunit :
    PassesRight (α := α) (R := R) a (fun ur v => Zlunit a ur i v) [] [(1, i), (-1, i)] l := by
  obtain ⟨t, j⟩ := l
  intro ur v
  ext f : 1
  have hp : ∀ f : UFam k α R a, P a ur ((t, j) :: v) (Zlunit a ((t, j) :: ur) i v f) =
      Zlunit a ((t, j) :: ur) i v f := fun f => P_Zlunit a _ _ _ _ _ (by simp) f
  simp only [passRow_two, passRow_nil, Module.End.mul_apply, hp]
  rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  · have e : ∀ w g, Zcross a ur j i w (Zcross a ur i j w g) =
        (P a ur ((1, j) :: (1, i) :: w) g : UFam k α R a) := fun w g =>
      LinearMap.congr_fun (cross_mul_cross_far a hl.symm ur w) g
    rw [Zlunit_Zsigma' (h := h) (c := c) (Q := Q), e, Zlunit_P a _ _ _ _ _ (by simp)]
  · have hu := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
    have hs := (isCellOp_sigma' (α := α) (R := R) a i j).isSpanOp
    have e₁ := fun g => hu.exch hu ur [(-1, j)] v g
    have e₂ := fun g => hu.exch hs ur [] ((-1, i) :: v) g
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_nil] at e₁ e₂
    rw [ZcrossF_eq_Zlunit_Zsigma'_Zlcounit (h := h) (c := c) (Q := Q), e₁, e₂,
      Zlunit_Zlcounit, P_Zsigma a _ _ _ _ _ _ (by simp),
      Zsigma'_Zsigma_of_ne (h := h) (c := c) (Q := Q) a ur hl.ne,
      Zlunit_P a _ _ _ _ _ (by simp)]

/-- The caps of the second duality pass strands of distant colours. -/
theorem passesRight_lcounit :
    PassesRight (α := α) (R := R) a (fun ur v => Zlcounit a ur i v) [(-1, i), (1, i)] [] l := by
  obtain ⟨t, j⟩ := l
  intro ur v
  ext f : 1
  simp only [passRow_two, passRow_nil, Module.End.mul_apply,
    Zlcounit_P a ur ur i ((t, j) :: v) ((t, j) :: v) rfl]
  rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  · have e : ∀ g, Zcross a ((-1, i) :: ur) i j v (Zcross a ((-1, i) :: ur) j i v g) =
        (P a ((-1, i) :: ur) ((1, i) :: (1, j) :: v) g : UFam k α R a) := fun g =>
      LinearMap.congr_fun (cross_mul_cross_far a hl _ v) g
    rw [Zsigma'_Zlcounit (h := h) (c := c) (Q := Q), e, P_Zlcounit a _ _ _ _ _ (by simp)]
  · rw [← Zsigma'_Zlcounit' (h := h) (c := c) (Q := Q),
      Zsigma_Zsigma'_of_ne (h := h) (c := c) (Q := Q) a ((-1, i) :: ur) hl.ne,
      P_Zlcounit a _ _ _ _ _ (by simp)]

end Generators

end FoamCat

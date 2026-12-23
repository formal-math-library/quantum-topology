/-
Operators of the arrows of Rouquier's category `B` in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Spanning.Defs
import Canon.Lemmas.KacMoody.HalfLift
import Canon.Lemmas.KacMoody.HalfHead

/-!
# Operators of dots and crossings on upward strands

A span of diagrams `m` of Rouquier's category `B`, drawn on upward strands between the words
`ur.reverse` and `v`, acts on the families of 2-morphisms of a 2-category presented with the
generators of Khovanov and Lauda: `KacMoody.upCellOp a ur v x m` is its operator, projected
onto the entries at the word `ur.reverse ++ E_x ++ v` where it starts. When the relations
contain the common relations `KacMoody.coreRel`, the operator only depends on the class of `m`
among the arrows of `B`, which gives the linear maps `KacMoody.upOp` on these arrows.

* `KacMoody.upCellOp_halfDot_mul`, `KacMoody.upCellOp_halfCross_mul`: a first layer with a dot
  or a crossing is the operator `KacMoody.Zdot` or `KacMoody.Zcross`.
* `KacMoody.upOp_comp`: the operator of a composite is the composite of the operators.
* `KacMoody.IsSpanOp.exch_upOp`: the interchange law with an operator on the left.
* `KacMoody.Spanning.posOp_upOp`, `KacMoody.Spanning.PosOp.exists_upOp`: the positive operators
  `KacMoody.Spanning.PosOp` from `E_x` to `E_y` are the operators of the arrows of `B` from `x`
  to `y`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The two words of an arrow of `B`, as words of upward strands, carry every weight to the
same weight. -/
theorem wordAct_upWord_of_perm {x y : List I} (hxy : x.Perm y) (μ : X) :
    wordAct (act α) (upWord x) μ = wordAct (act α) (upWord y) μ := by
  induction hxy with
  | nil => rfl
  | cons i _ ih => simp only [upWord_cons, wordAct_cons, ih]
  | swap i j l =>
    simp only [upWord_cons, wordAct_cons, act, Units.val_one, one_smul]
    abel
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The operator of a span of diagrams `m` of `B` starting at the word `x`, drawn on upward
strands between the words `ur.reverse` and `v` over the base weight `a` and projected onto the
entries at the word `ur.reverse ++ E_x ++ v`. -/
noncomputable def upCellOp (a : X) (ur v : List (Letter I)) (x : List I) :
    PreCell k I (HalfGen I) →ₗ[k] Module.End k (UFam k α R a) :=
  LinearMap.mulLeft k (P a ur (upWord x ++ v)) ∘ₗ
    ((rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a).comp
      ((whisk k ur.reverse v).comp (halfUp k α (wordAct (act α) v a)))).toLinearMap

/-- The operator of a span of diagrams of `B` is the projected operator of its lift. -/
theorem upCellOp_apply (a : X) (ur v : List (Letter I)) (x : List I)
    (m : PreCell k I (HalfGen I)) :
    (upCellOp a ur v x m : Module.End k (UFam k α R a)) =
      P a ur (upWord x ++ v) *
        rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
          (whisk k ur.reverse v (halfUp k α (wordAct (act α) v a) m)) :=
  rfl

/-- The operator of the empty diagram is the projection onto the entries at its word. -/
theorem upCellOp_one (a : X) (ur v : List (Letter I)) (x : List I) :
    (upCellOp a ur v x 1 : Module.End k (UFam k α R a)) = P a ur (upWord x ++ v) := by
  rw [upCellOp_apply, map_one, map_one, map_one, mul_one]

/-- The projection onto the entries at a word is idempotent. -/
theorem P_mul_P (a : X) (ur w : List (Letter I)) :
    (P a ur w * P a ur w : Module.End k (UFam k α R a)) = P a ur w := by
  ext f : 1
  rw [Module.End.mul_apply, P_P]

/-- The operator of a span of diagrams of `B` is concentrated in the entries at the word where
it starts. -/
theorem P_mul_upCellOp (a : X) (ur v : List (Letter I)) (x : List I)
    (m : PreCell k I (HalfGen I)) :
    P a ur (upWord x ++ v) * upCellOp a ur v x m =
      (upCellOp a ur v x m : Module.End k (UFam k α R a)) := by
  rw [upCellOp_apply, ← mul_assoc, P_mul_P]

/-- The operator of a span of diagrams of `B` from `x` to `y` only sees the entries at the word
`ur.reverse ++ E_y ++ v` where it ends. -/
theorem upCellOp_mul_P (a : X) (ur v : List (Letter I)) {x y : List I}
    {m : PreCell k I (HalfGen I)} (hm : m ∈ halfCells k x y) :
    upCellOp a ur v x m * P a ur (upWord y ++ v) =
      (upCellOp a ur v x m : Module.End k (UFam k α R a)) := by
  ext f : 1
  rw [upCellOp_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply]
  exact P_rep_whisk_P ur v (halfUp_mem_cells _ hm) f

/-- The operator of a product of spans of diagrams of `B` is the product of the operators. -/
theorem upCellOp_mul (a : X) (ur v : List (Letter I)) {x y : List I}
    {m : PreCell k I (HalfGen I)} (hm : m ∈ halfCells k x y) (n : PreCell k I (HalfGen I)) :
    (upCellOp a ur v x (m * n) : Module.End k (UFam k α R a)) =
      upCellOp a ur v x m * upCellOp a ur v y n := by
  have h := upCellOp_mul_P (α := α) (R := R) a ur v hm
  rw [upCellOp_apply] at h
  rw [upCellOp_apply, upCellOp_apply, upCellOp_apply, map_mul, map_mul, map_mul]
  calc P a ur (upWord x ++ v) *
        (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
            (whisk k ur.reverse v (halfUp k α (wordAct (act α) v a) m)) *
          rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
            (whisk k ur.reverse v (halfUp k α (wordAct (act α) v a) n)))
      = P a ur (upWord x ++ v) *
          rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
            (whisk k ur.reverse v (halfUp k α (wordAct (act α) v a) m)) *
          P a ur (upWord y ++ v) *
          rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
            (whisk k ur.reverse v (halfUp k α (wordAct (act α) v a) n)) := by
        rw [h, mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- A first layer with a dot: the operator of `x ; m`, with the dot `x` on the strand `E_s`
between the words `u` and `v'`, is the operator of the dot followed by the operator of `m`. -/
theorem upCellOp_halfDot_mul (a : X) (ur v : List (Letter I)) (u : List I) (s : I)
    (v' : List I) (m : PreCell k I (HalfGen I)) :
    (upCellOp a ur v (u ++ s :: v') (halfDot k u s v' * m) : Module.End k (UFam k α R a)) =
      Zdot a ((upWord u).reverse ++ ur) s (upWord v' ++ v) * upCellOp a ur v (u ++ s :: v') m := by
  ext f : 1
  rw [upCellOp_apply, upCellOp_apply, map_mul, map_mul, map_mul, halfUp_halfDot,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, List.reverse_reverse, Zgen_dot,
    Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    P_Zdot a _ _ _ _ _ (by simp), Zdot_P a _ _ _ _ _ (by simp)]

/-- A first layer with a crossing: the operator of `τ ; m`, with the crossing `τ` on the
strands `E_s E_t` between the words `u` and `v'`, is the operator of the crossing followed by
the operator of `m`. -/
theorem upCellOp_halfCross_mul (a : X) (ur v : List (Letter I)) (u : List I) (s t : I)
    (v' : List I) (m : PreCell k I (HalfGen I)) :
    (upCellOp a ur v (u ++ s :: t :: v') (halfCross k u s t v' * m) :
        Module.End k (UFam k α R a)) =
      Zcross a ((upWord u).reverse ++ ur) s t (upWord v' ++ v) *
        upCellOp a ur v (u ++ t :: s :: v') m := by
  ext f : 1
  rw [upCellOp_apply, upCellOp_apply, map_mul, map_mul, map_mul, halfUp_halfCross,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, List.reverse_reverse, Zgen_cross,
    Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    P_Zcross a _ _ _ _ _ _ (by simp), Zcross_P a _ _ _ _ _ _ (by simp)]

/-- Dots on the first strand: the operator of `x^n ; m`, with the dot `x` on a first strand
`E_i`, is the `n`-th power of the operator of the dot followed by the operator of `m`. -/
theorem upCellOp_halfDot_pow_mul (a : X) (ur v : List (Letter I)) (i : I) (x : List I) (n : ℕ)
    (m : PreCell k I (HalfGen I)) :
    (upCellOp a ur v (i :: x) (halfDot k [] i x ^ n * m) : Module.End k (UFam k α R a)) =
      Zdot a ur i (upWord x ++ v) ^ n * upCellOp a ur v (i :: x) m := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih =>
    have h := upCellOp_halfDot_mul (α := α) (R := R) a ur v [] i x (halfDot k [] i x ^ n * m)
    simp only [List.nil_append, upWord_nil, List.reverse_nil] at h
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, h, ih]

/-- The operator of a span of diagrams of `B` with a strand `E_i` written on its left is the
operator of the span behind one more letter. -/
theorem upCellOp_whisk_cons (a : X) (ur v : List (Letter I)) (i : I) (x : List I)
    (p : PreCell k I (HalfGen I)) :
    (upCellOp a ur v (i :: x) (whisk k [i] [] p) : Module.End k (UFam k α R a)) =
      upCellOp a ((1, i) :: ur) v x p := by
  rw [upCellOp_apply, upCellOp_apply, halfUp_whisk, whisk_whisk, P_cons]
  simp only [upWord_cons, upWord_nil, List.cons_append, List.nil_append, wordAct_nil,
    List.reverse_cons]

/-- The operator of a crossing of the first two strands. -/
theorem upCellOp_halfCross_nil (a : X) (ur v : List (Letter I)) (i j : I) (w : List I) :
    (upCellOp a ur v (i :: j :: w) (halfCross k [] i j w) : Module.End k (UFam k α R a)) =
      Zcross a ur i j (upWord w ++ v) := by
  have h := upCellOp_halfCross_mul (α := α) (R := R) a ur v [] i j w 1
  simp only [List.nil_append, upWord_nil, List.reverse_nil, mul_one, upCellOp_one] at h
  rw [h]
  ext f : 1
  rw [Module.End.mul_apply, Zcross_P a _ _ _ _ _ _ (by simp)]

section Classes

variable [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

include hQ0 hQs in
/-- The operator of a relation of `B` is zero. -/
theorem upCellOp_eq_zero (a : X) (ur v : List (Letter I)) {x y : List I}
    {m : PreCell k I (HalfGen I)}
    (hm : m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod (fun _ x y => halfRel k Q x y) () x y) :
    (upCellOp a ur v x m : Module.End k (UFam k α R a)) = 0 := by
  ext f : 1
  have h := wordProj_rep_whisk_eq_zero (R := R) ur.reverse v rfl
    (halfUp_mem_ideal hQ0 hQs HasCoreRel.sub (wordAct (act α) v a) hm) f
  rw [upCellOp_apply, Module.End.mul_apply, P, LinearMap.zero_apply]
  simpa only [List.append_assoc] using h

/-- The operator of an arrow of Rouquier's category `B` from the word `x` to the word `y`, drawn
on upward strands between the words `ur.reverse` and `v` over the base weight `a`, on the
families of 2-morphisms of a 2-category presented with the generators of Khovanov and Lauda
whose relations contain the common relations, for a matrix `Q` with zero diagonal and
`Q_ts(u, v) = Q_st(v, u)`: the operator `KacMoody.upCellOp` of any span of diagrams in the
class. -/
noncomputable def upOp (a : X) (ur v : List (Letter I)) (x y : List I) :
    HalfHom Q x y →ₗ[k] Module.End k (UFam k α R a) :=
  Submodule.liftQ _ ((upCellOp a ur v x).comp (halfCells k x y).subtype) fun _ hm =>
    upCellOp_eq_zero hQ0 hQs a ur v hm

/-- The operator of the class of a span of diagrams. -/
theorem upOp_mk (a : X) (ur v : List (Letter I)) {x y : List I} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ halfCells k x y) :
    upOp hQ0 hQs a ur v x y (Hom₂.mk _ m hm) =
      (upCellOp a ur v x m : Module.End k (UFam k α R a)) :=
  rfl

/-- The operator of the identity of a word is the projection onto the entries at the word. -/
theorem upOp_one (a : X) (ur v : List (Letter I)) (x : List I) :
    upOp hQ0 hQs a ur v x x (Hom₂.one _ () x) =
      (P a ur (upWord x ++ v) : Module.End k (UFam k α R a)) :=
  upCellOp_one a ur v x

/-- The operator of a composite of arrows of `B` is the composite of the operators. -/
theorem upOp_comp (a : X) (ur v : List (Letter I)) {x y z : List I} (f : HalfHom Q x y)
    (g : HalfHom Q y z) :
    upOp hQ0 hQs a ur v x z (Hom₂.comp f g) =
      (upOp hQ0 hQs a ur v x y f * upOp hQ0 hQs a ur v y z g : Module.End k (UFam k α R a)) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
  rw [Hom₂.comp_mk, upOp_mk, upOp_mk, upOp_mk, upCellOp_mul a ur v hm]

/-- The operator of an arrow of `B` is concentrated in the entries at the word where it
starts. -/
theorem P_mul_upOp (a : X) (ur v : List (Letter I)) {x y : List I} (f : HalfHom Q x y) :
    P a ur (upWord x ++ v) * upOp hQ0 hQs a ur v x y f =
      (upOp hQ0 hQs a ur v x y f : Module.End k (UFam k α R a)) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  rw [upOp_mk, P_mul_upCellOp]

/-- The operator of an arrow of `B` only sees the entries at the word where it ends. -/
theorem upOp_mul_P (a : X) (ur v : List (Letter I)) {x y : List I} (f : HalfHom Q x y) :
    upOp hQ0 hQs a ur v x y f * P a ur (upWord y ++ v) =
      (upOp hQ0 hQs a ur v x y f : Module.End k (UFam k α R a)) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  rw [upOp_mk, upCellOp_mul_P a ur v hm]

/-- The operators of an arrow of `B` between two words with the same letters are projected
operators of spans of diagrams. -/
theorem isSpanOp_upOp (a : X) {x y : List I} (hxy : (y : Multiset I) = x) (f : HalfHom Q x y) :
    IsSpanOp (α := α) (R := R) a (fun ur v => upOp hQ0 hQs a ur v x y f) (upWord x)
      (upWord y) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  exact ⟨fun μ => wordAct_upWord_of_perm (Quotient.exact hxy).symm μ,
    ⟨fun μ => halfUp k α μ m, fun μ => halfUp_mem_cells μ hm, fun ur v => rfl⟩⟩

/-- The interchange law for an operator `T` of spans of diagrams and, on its right, the
operator of an arrow of `B`: they can be applied in either order. -/
theorem IsSpanOp.exch_upOp {a : X}
    {T : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d c : List (Letter I)} (hT : IsSpanOp a T d c) (ur r : List (Letter I)) {x y : List I}
    (f : HalfHom Q x y) (g : UFam k α R a) :
    T ur (upWord x ++ r) (upOp hQ0 hQs a (c.reverse ++ ur) r x y f g) =
      upOp hQ0 hQs a (d.reverse ++ ur) r x y f (T ur (upWord y ++ r) g) := by
  by_cases hxy : (y : Multiset I) = x
  · simpa using hT.exch (isSpanOp_upOp hQ0 hQs a hxy f) ur [] r g
  · rw [halfHom_eq_zero_of_ne hxy f]
    simp

end Classes

namespace Spanning

/-- The operator of a diagram of `B` from `x` to `y`, drawn on upward strands behind the word
`ul.reverse`, is a positive operator from `E_x` to `E_y`. -/
theorem posOp_upCellOp_prod (a : X) (ul : List (Letter I)) {x y : List I}
    {d : List (Layer I (HalfGen I))}
    (hd : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y d) :
    PosOp (α := α) (R := R) a ul x y (upCellOp a ul [] x (d.map (FreeAlgebra.ι k)).prod) := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    rw [List.map_nil, List.prod_nil, upCellOp_one, List.append_nil]
    exact PosOp.id x
  | cons l d ih =>
    obtain ⟨-, -, rfl, h4⟩ := hd
    obtain ⟨u, ⟨s, _ | t⟩, v'⟩ := l
    · have h5 := ih h4
      have e : u ++ HalfGen.dom ((s, none) : HalfGen I) ++ v' = u ++ s :: v' := by
        simp [HalfGen.dom]
      have e' : u ++ HalfGen.cod ((s, none) : HalfGen I) ++ v' = u ++ s :: v' := by
        simp [HalfGen.cod]
      simp only [e'] at h5
      simp only [e]
      rw [List.map_cons, List.prod_cons]
      change PosOp a ul _ y (upCellOp a ul [] _ (halfDot k u s v' * _))
      rw [upCellOp_halfDot_mul, List.append_nil]
      exact PosOp.dot u s v' y _ h5
    · have h5 := ih h4
      have e : u ++ HalfGen.dom ((s, some t) : HalfGen I) ++ v' = u ++ s :: t :: v' := by
        simp [HalfGen.dom]
      have e' : u ++ HalfGen.cod ((s, some t) : HalfGen I) ++ v' = u ++ t :: s :: v' := by
        simp [HalfGen.cod]
      simp only [e'] at h5
      simp only [e]
      rw [List.map_cons, List.prod_cons]
      change PosOp a ul _ y (upCellOp a ul [] _ (halfCross k u s t v' * _))
      rw [upCellOp_halfCross_mul, List.append_nil]
      exact PosOp.cross u s t v' y _ h5

/-- The operator of a span of diagrams of `B` from `x` to `y`, drawn on upward strands behind
the word `ul.reverse`, is a positive operator from `E_x` to `E_y`. -/
theorem posOp_upCellOp (a : X) (ul : List (Letter I)) {x y : List I}
    {m : PreCell k I (HalfGen I)} (hm : m ∈ halfCells k x y) :
    PosOp (α := α) (R := R) a ul x y (upCellOp a ul [] x m) := by
  refine Submodule.span_induction
    (p := fun m _ => PosOp (α := α) (R := R) a ul x y (upCellOp a ul [] x m)) ?_ ?_ ?_ ?_ hm
  · rintro m ⟨d, hd, rfl⟩
    exact posOp_upCellOp_prod a ul hd
  · rw [map_zero]
    exact PosOp.zero x y
  · intro m m' _ _ ih ih'
    rw [map_add]
    exact PosOp.add _ _ _ _ ih ih'
  · intro c m _ ih
    rw [map_smul]
    exact PosOp.smul _ _ c _ ih

/-- A positive operator from `E_x` to `E_y` behind the word `ul.reverse` is the operator of a
span of diagrams of `B` from `x` to `y`. -/
theorem PosOp.exists_upCellOp {a : X} {ul : List (Letter I)} {x y : List I}
    {T : Module.End k (UFam k α R a)} (hT : PosOp a ul x y T) :
    ∃ m ∈ halfCells k x y, T = upCellOp a ul [] x m := by
  induction hT with
  | id x => exact ⟨1, one_mem_cells () x, by rw [upCellOp_one, List.append_nil]; rfl⟩
  | dot x₁ i x₂ y T _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    exact ⟨halfDot k x₁ i x₂ * m, mul_mem_cells (halfDot_mem_halfCells x₁ i x₂) hm, by
      rw [upCellOp_halfDot_mul, List.append_nil]; rfl⟩
  | cross x₁ i j x₂ y T _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    exact ⟨halfCross k x₁ i j x₂ * m, mul_mem_cells (halfCross_mem_halfCells x₁ i j x₂) hm, by
      rw [upCellOp_halfCross_mul, List.append_nil]; rfl⟩
  | add x y T T' _ _ ih ih' =>
    obtain ⟨m, hm, rfl⟩ := ih
    obtain ⟨m', hm', rfl⟩ := ih'
    exact ⟨m + m', add_mem hm hm', (map_add _ _ _).symm⟩
  | smul x y r T _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    exact ⟨r • m, Submodule.smul_mem _ r hm, (map_smul _ _ _).symm⟩
  | zero x y => exact ⟨0, zero_mem _, (map_zero _).symm⟩

variable [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

/-- The operator of an arrow of `B` from `x` to `y`, drawn on upward strands behind the word
`ul.reverse`, is a positive operator from `E_x` to `E_y`. -/
theorem posOp_upOp (a : X) (ul : List (Letter I)) {x y : List I} (f : HalfHom Q x y) :
    PosOp (α := α) (R := R) a ul x y (upOp hQ0 hQs a ul [] x y f) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  exact posOp_upCellOp a ul hm

/-- A positive operator from `E_x` to `E_y` behind the word `ul.reverse` is the operator of an
arrow of `B` from `x` to `y`. -/
theorem PosOp.exists_upOp {a : X} {ul : List (Letter I)} {x y : List I}
    {T : Module.End k (UFam k α R a)} (hT : PosOp a ul x y T) :
    ∃ f : HalfHom Q x y, T = upOp hQ0 hQs a ul [] x y f := by
  obtain ⟨m, hm, rfl⟩ := hT.exists_upCellOp
  exact ⟨Hom₂.mk _ m hm, rfl⟩

end Spanning

end KacMoody

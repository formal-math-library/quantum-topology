/-
Rouquier's category `B` and the quiver Hecke algebras: the arrows of `B` are the corners
`1_j R(ν) 1_i`.
-/
import Canon.Lemmas.KacMoody.HalfKLR

/-!
# The arrows of `B` are the corners of the quiver Hecke algebras

The comparison `KacMoody.homKLR` of the arrows of Rouquier's category `B` between two words
with the letters of `ν` with the ring `R(ν) = KLRAlgebra Q ν` is injective, and its image is
the corner `1_z R(ν) 1_y`.

The proof lets `R(ν)` act on the arrows of `B`. For a word `x`, the arrows from `x` to all the
words with the letters of `ν` form a module `KacMoody.ArrowsFrom Q ν x`; the idempotent `1_i`
acts as the projection to the arrows to the word of `i`, and `x_{a,i}`, `τ_{a,i}` act by the
composition with the dot and the crossing at the position `a` of that word. The defining
relations of `R(ν)` hold for these operators because they hold in `B`
(`KacMoody.lift_genOp_rel`), which gives the action `KacMoody.arrowsRep`. The element of
`R(ν)` of an arrow `η` of `B` acts by the composition with `η` (`KacMoody.arrowsRep_homKLR`),
so `η` is recovered from it (`KacMoody.homKLR_injective`); and the sum of the comparison maps
turns the action into the multiplication of `R(ν)` (`KacMoody.sumKLR_arrowsRep`), so every
element of a corner is reached (`KacMoody.exists_homKLR_eq`).
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

open KLRAlgebra MulOpposite

section Operators

variable {I : Type u} {k : Type w} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (ν : Multiset I)

/-- The words with the letters of `ν`. -/
abbrev WordOf (ν : Multiset I) : Type u := {y : List I // (y : Multiset I) = ν}

/-- The arrows of `B` from the word `x` to the word `y`. -/
abbrev HalfHom (x y : List I) : Type (max u w) :=
  Hom₂ k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
    (fun _ x y => halfRel k Q x y) () x y

/-- The arrows of `B` from the word `x` to all the words with the letters of `ν`. -/
abbrev ArrowsFrom (x : List I) : Type (max u w) := ∀ y : WordOf ν, HalfHom Q x y.1

variable {Q}

/-- Composition with an arrow of `B`, as a linear map. -/
def postComp (x : List I) {y z : List I} (m : HalfHom Q y z) :
    HalfHom Q x y →ₗ[k] HalfHom Q x z where
  toFun f := Hom₂.comp f m
  map_add' f f' := Hom₂.add_comp f f' m
  map_smul' c f := Hom₂.smul_comp c f m

variable {ν}

open Classical in
/-- The operator on the arrows from `x` which sends the arrow to the word `y` to its composite
with `m`, an arrow to the word `z`, and the arrows to the other words to zero. -/
noncomputable def unitOp (x : List I) (y z : WordOf ν) (m : HalfHom Q y.1 z.1) :
    Module.End k (ArrowsFrom Q ν x) :=
  LinearMap.single k (fun z : WordOf ν => HalfHom Q x z.1) z ∘ₗ postComp x m ∘ₗ LinearMap.proj y

open Classical in
/-- The operator `unitOp x y z m` sends a family `f` of arrows from `x` to the family that has the
composite of `f y` with `m` at the word `z` and zero at the other words. -/
theorem unitOp_apply (x : List I) (y z : WordOf ν) (m : HalfHom Q y.1 z.1)
    (f : ArrowsFrom Q ν x) : unitOp x y z m f = Pi.single z (Hom₂.comp (f y) m) :=
  rfl

/-- The product `unitOp x z t n * unitOp x y z m` is the operator `unitOp x y t` of the composite of
`m` with `n`. -/
theorem unitOp_mul (x : List I) {y z t : WordOf ν} (m : HalfHom Q y.1 z.1)
    (n : HalfHom Q z.1 t.1) : unitOp x z t n * unitOp x y z m = unitOp x y t (Hom₂.comp m n) := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, unitOp_apply, unitOp_apply, unitOp_apply, Pi.single_eq_same,
    Hom₂.comp_assoc]

/-- The product `unitOp x z' t n * unitOp x y z m` is zero when the words `z` and `z'` differ. -/
theorem unitOp_mul_of_ne (x : List I) {y z z' t : WordOf ν} (h : z ≠ z') (m : HalfHom Q y.1 z.1)
    (n : HalfHom Q z'.1 t.1) : unitOp x z' t n * unitOp x y z m = 0 := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, unitOp_apply, unitOp_apply, Pi.single_eq_of_ne (Ne.symm h),
    show Hom₂.comp (0 : HalfHom Q x z'.1) n = 0 from (postComp x n).map_zero, Pi.single_zero]
  rfl

/-- The projection of the arrows from `x` to the arrows to the word `y`. -/
noncomputable def wordProj (x : List I) (y : WordOf ν) : Module.End k (ArrowsFrom Q ν x) :=
  unitOp x y y (Hom₂.one _ () y.1)

/-- The operator `unitOp x y z m` is unchanged by the product with the projection `wordProj x y` on
the right. -/
theorem unitOp_mul_wordProj (x : List I) {y z : WordOf ν} (m : HalfHom Q y.1 z.1) :
    unitOp x y z m * wordProj x y = unitOp x y z m := by
  rw [wordProj, unitOp_mul, Hom₂.one_comp]

/-- The operator `unitOp x y z m` is unchanged by the product with the projection `wordProj x z` on
the left. -/
theorem wordProj_mul_unitOp (x : List I) {y z : WordOf ν} (m : HalfHom Q y.1 z.1) :
    wordProj x z * unitOp x y z m = unitOp x y z m := by
  rw [wordProj, unitOp_mul, Hom₂.comp_one]

/-- The projection `wordProj x y` is idempotent. -/
theorem wordProj_mul_self (x : List I) (y : WordOf ν) :
    wordProj (Q := Q) x y * wordProj x y = wordProj x y :=
  unitOp_mul_wordProj x _

/-- The product of the projections `wordProj x y` and `wordProj x z` to two different words is zero.
-/
theorem wordProj_mul_of_ne (x : List I) {y z : WordOf ν} (h : y ≠ z) :
    wordProj (Q := Q) x y * wordProj x z = 0 :=
  unitOp_mul_of_ne x (Ne.symm h) _ _

/-- The projections to the arrows to the words with the letters of `ν` add up to the
identity. -/
theorem sum_wordProj [Fintype (WordOf ν)] (x : List I) :
    ∑ y : WordOf ν, wordProj (Q := Q) x y = 1 := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.sum_apply, Module.End.one_apply]
  conv_rhs => rw [← Finset.univ_sum_single f]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [wordProj, unitOp_apply, Hom₂.comp_one]

end Operators

section Layers

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I}

/-- The operator `unitOp x y z m` is additive in the arrow `m`. -/
theorem unitOp_add (x : List I) (y z : WordOf ν) (m m' : HalfHom Q y.1 z.1) :
    unitOp x y z (m + m') = unitOp x y z m + unitOp x y z m' := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.add_apply, unitOp_apply, unitOp_apply, unitOp_apply, Hom₂.comp_add,
    Pi.single_add]

/-- The operator `unitOp x y z (c • m)` is `c` times the operator `unitOp x y z m`. -/
theorem unitOp_smul (x : List I) (y z : WordOf ν) (c : k) (m : HalfHom Q y.1 z.1) :
    unitOp x y z (c • m) = c • unitOp x y z m := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.smul_apply, unitOp_apply, unitOp_apply, Hom₂.comp_smul, Pi.single_smul]

/-- The operator `unitOp x y z` of the zero arrow is zero. -/
theorem unitOp_zero (x : List I) (y z : WordOf ν) :
    unitOp (Q := Q) x y z 0 = 0 := by
  have h := unitOp_smul (Q := Q) x y z 0 0
  rwa [zero_smul, zero_smul] at h

/-- The two words of a layer have the same letters. -/
theorem coe_cod_eq (l : Layer I (HalfGen I)) :
    ((l.1 ++ HalfGen.cod l.2.1 ++ l.2.2 : List I) : Multiset I) =
      ((l.1 ++ HalfGen.dom l.2.1 ++ l.2.2 : List I) : Multiset I) := by
  obtain ⟨u, ⟨s, (_ | t)⟩, v⟩ := l
  · rfl
  · exact Multiset.coe_eq_coe.2
      ((List.Perm.append_left u (List.Perm.swap s t [])).append_right v)

open Classical in
/-- The operator of a layer on the arrows from `x`: composition with the layer, from the
arrows to its source word to the arrows to its target word; it is zero if these words do not
have the letters of `ν`. -/
noncomputable def layerOp (x : List I) (l : Layer I (HalfGen I)) :
    Module.End k (ArrowsFrom Q ν x) :=
  if h : ((l.1 ++ HalfGen.dom l.2.1 ++ l.2.2 : List I) : Multiset I) = ν then
    unitOp x ⟨_, h⟩ ⟨l.1 ++ HalfGen.cod l.2.1 ++ l.2.2, (coe_cod_eq l).trans h⟩
      (Hom₂.mk _ (FreeAlgebra.ι k l) (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩))
  else 0

variable (Q ν) in
/-- The algebra map from the free algebra on the layers to the opposite of the algebra of
operators on the arrows from `x`, given by `KacMoody.layerOp`. -/
noncomputable def preOp (x : List I) :
    PreCell k I (HalfGen I) →ₐ[k] (Module.End k (ArrowsFrom Q ν x))ᵐᵒᵖ :=
  FreeAlgebra.lift k fun l => op (layerOp x l)

variable (Q ν) in
/-- The operator of a span of diagrams on the arrows from `x`: the product of the operators of
its layers, the first layer on the right. -/
noncomputable def diagOp (x : List I) (m : PreCell k I (HalfGen I)) :
    Module.End k (ArrowsFrom Q ν x) :=
  unop (preOp Q ν x m)

variable (x : List I)

/-- The operator `diagOp Q ν x` of the unit of the free algebra on the layers is the identity. -/
@[simp]
theorem diagOp_one : diagOp Q ν x (1 : PreCell k I (HalfGen I)) = 1 := by
  simp [diagOp]

/-- The operator `diagOp Q ν x` of zero is zero. -/
@[simp]
theorem diagOp_zero : diagOp Q ν x (0 : PreCell k I (HalfGen I)) = 0 := by
  simp [diagOp]

/-- The operator `diagOp Q ν x` of a product `m * n` is the product of the operator of `n` and the
operator of `m`, in this order. -/
theorem diagOp_mul (m n : PreCell k I (HalfGen I)) :
    diagOp Q ν x (m * n) = diagOp Q ν x n * diagOp Q ν x m := by
  simp [diagOp]

/-- The operator `diagOp Q ν x` of a sum is the sum of the operators. -/
theorem diagOp_add (m n : PreCell k I (HalfGen I)) :
    diagOp Q ν x (m + n) = diagOp Q ν x m + diagOp Q ν x n := by
  simp [diagOp]

/-- The operator `diagOp Q ν x` of a difference is the difference of the operators. -/
theorem diagOp_sub (m n : PreCell k I (HalfGen I)) :
    diagOp Q ν x (m - n) = diagOp Q ν x m - diagOp Q ν x n := by
  simp [diagOp]

/-- The operator `diagOp Q ν x` of `c • m` is `c` times the operator of `m`. -/
theorem diagOp_smul (c : k) (m : PreCell k I (HalfGen I)) :
    diagOp Q ν x (c • m) = c • diagOp Q ν x m := by
  simp [diagOp]

/-- The operator `diagOp Q ν x` of a single layer `l` is `layerOp x l`. -/
theorem diagOp_ι (l : Layer I (HalfGen I)) :
    diagOp Q ν x (FreeAlgebra.ι k l) = layerOp x l := by
  simp [diagOp, preOp]

/-- If the operators `diagOp Q ν x a` and `diagOp Q ν x b` commute, then the operator of `evalTwo p
1 a b` is the value `evalTwo p 1` of `p` at these two operators. -/
theorem diagOp_evalTwo (p : MvPolynomial (Fin 2) k) (a b : PreCell k I (HalfGen I))
    (hab : Commute (diagOp Q ν x a) (diagOp Q ν x b)) :
    diagOp Q ν x (evalTwo p 1 a b) = evalTwo p 1 (diagOp Q ν x a) (diagOp Q ν x b) := by
  have e : preOp Q ν x (evalTwo p 1 a b) =
      op (evalTwo p 1 (unop (preOp Q ν x a)) (unop (preOp Q ν x b))) := by
    rw [map_evalTwo, map_one]
    exact evalTwo_op p (Commute.one_left _) (Commute.one_left _) hab
  exact congrArg unop e

/-- If the operators `diagOp Q ν x` of `a`, `b` and `c` commute pairwise, then the operator of
`divDiff p 1 a b c` is the value `divDiff p 1` of `p` at these three operators. -/
theorem diagOp_divDiff (p : MvPolynomial (Fin 2) k) (a b c : PreCell k I (HalfGen I))
    (hab : Commute (diagOp Q ν x a) (diagOp Q ν x b))
    (hac : Commute (diagOp Q ν x a) (diagOp Q ν x c))
    (hcb : Commute (diagOp Q ν x c) (diagOp Q ν x b)) :
    diagOp Q ν x (divDiff p 1 a b c) =
      divDiff p 1 (diagOp Q ν x a) (diagOp Q ν x b) (diagOp Q ν x c) := by
  have e : preOp Q ν x (divDiff p 1 a b c) =
      op (divDiff p 1 (unop (preOp Q ν x a)) (unop (preOp Q ν x b)) (unop (preOp Q ν x c))) := by
    rw [map_divDiff, map_one]
    exact divDiff_op p (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) hab hac hcb
  exact congrArg unop e

/-- The operator of a layer whose source word has the letters of `ν`. -/
theorem layerOp_of_eq (l : Layer I (HalfGen I))
    (h : ((l.1 ++ HalfGen.dom l.2.1 ++ l.2.2 : List I) : Multiset I) = ν) :
    layerOp (Q := Q) x l = unitOp x ⟨_, h⟩ ⟨l.1 ++ HalfGen.cod l.2.1 ++ l.2.2,
      (coe_cod_eq l).trans h⟩ (Hom₂.mk _ (FreeAlgebra.ι k l) (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)) :=
  dif_pos h

/-- The operator of a diagram from the word `y` to the word `z`, on the arrows to `y`, is the
composition with its class. -/
theorem diagOp_prod_mul_wordProj (d : List (Layer I (HalfGen I))) {y z : List I}
    (hd : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () y z d) (hy : (y : Multiset I) = ν) (hz : (z : Multiset I) = ν) :
    ∀ (q : PreCell k I (HalfGen I)) (_ : q = (d.map (FreeAlgebra.ι k)).prod)
      (hq : q ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
        HalfGen.cod () y z),
      diagOp Q ν x q * wordProj x ⟨y, hy⟩ = unitOp x ⟨y, hy⟩ ⟨z, hz⟩ (Hom₂.mk _ q hq) := by
  induction d generalizing y with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    intro q e hq
    obtain rfl : q = 1 := by rw [e, List.map_nil, List.prod_nil]
    rw [diagOp_one, one_mul]
    rfl
  | cons l d ih =>
    obtain ⟨-, -, rfl, h4⟩ := hd
    intro q e hq
    obtain rfl : q = FreeAlgebra.ι k l * (d.map (FreeAlgebra.ι k)).prod := by
      rw [e, List.map_cons, List.prod_cons]
    have hc := (coe_cod_eq l).trans hy
    rw [diagOp_mul, mul_assoc, diagOp_ι, layerOp_of_eq x l hy,
      unitOp_mul_wordProj, ← wordProj_mul_unitOp, ← mul_assoc, ih h4 hc _ rfl (prod_mem_cells h4),
      unitOp_mul]
    rfl

/-- The operator of a span of diagrams from the word `y` to the word `z`, on the arrows to
`y`, is the composition with its class. -/
theorem diagOp_mul_wordProj {y z : List I} {p : PreCell k I (HalfGen I)}
    (hp : p ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () y z) (hy : (y : Multiset I) = ν) (hz : (z : Multiset I) = ν) :
    ∀ hp' : p ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () y z,
      diagOp Q ν x p * wordProj x ⟨y, hy⟩ = unitOp x ⟨y, hy⟩ ⟨z, hz⟩ (Hom₂.mk _ p hp') := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨d, hd, rfl⟩ := hp
    exact diagOp_prod_mul_wordProj x d hd hy hz _ rfl
  | zero =>
    intro hp'
    rw [diagOp_zero, zero_mul]
    exact (unitOp_zero x _ _).symm
  | add p q hp hq ihp ihq =>
    intro hp'
    rw [diagOp_add, add_mul, ihp hp, ihq hq, ← unitOp_add]
    rfl
  | smul c p hp ih =>
    intro hp'
    rw [diagOp_smul, smul_mul_assoc, ih hp, ← unitOp_smul]
    rfl

/-- The operator of a span of diagrams from the word `y` to the word `z` sends the arrows to
`y` to arrows to `z`. -/
theorem wordProj_mul_diagOp {y z : List I} {p : PreCell k I (HalfGen I)}
    (hp : p ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () y z) (hy : (y : Multiset I) = ν) (hz : (z : Multiset I) = ν) :
    wordProj x ⟨z, hz⟩ * diagOp Q ν x p = diagOp Q ν x p * wordProj x ⟨y, hy⟩ := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨d, hd, rfl⟩ := hp
    induction d generalizing y with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      rw [List.map_nil, List.prod_nil, diagOp_one, one_mul, mul_one]
    | cons l d ih =>
      obtain ⟨-, -, rfl, h4⟩ := hd
      have hc := (coe_cod_eq l).trans hy
      rw [List.map_cons, List.prod_cons, diagOp_mul, ← mul_assoc, ih hc h4, diagOp_ι,
        layerOp_of_eq x l hy, mul_assoc, mul_assoc, wordProj_mul_unitOp, unitOp_mul_wordProj]
  | zero => rw [diagOp_zero, zero_mul, mul_zero]
  | add p q _ _ ihp ihq => rw [diagOp_add, mul_add, add_mul, ihp, ihq]
  | smul c p _ ih => rw [diagOp_smul, mul_smul_comm, smul_mul_assoc, ih]

end Layers

section Tools

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I} (x : List I)

/-- The operator of a layer starts from the arrows to its source word. -/
theorem layerOp_mul_wordProj (u : List I) (g : HalfGen I) (v : List I) {y : List I}
    (hy : u ++ HalfGen.dom g ++ v = y) (h : (y : Multiset I) = ν) :
    layerOp (Q := Q) x (u, g, v) * wordProj x ⟨y, h⟩ = layerOp x (u, g, v) := by
  subst hy
  rw [layerOp_of_eq x (u, g, v) h, unitOp_mul_wordProj]

/-- A layer between the words `y` and `z` is a diagram from `y` to `z`. -/
theorem ι_mem_cells_of_eq (u : List I) (g : HalfGen I) (v : List I) {y z : List I}
    (hy : u ++ HalfGen.dom g ++ v = y) (hz : u ++ HalfGen.cod g ++ v = z) :
    FreeAlgebra.ι k (u, g, v) ∈ cells k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod () y z := by
  subst hy hz
  exact ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩

/-- A relation of `B` between diagrams from the word `y` acts by zero on the arrows to
`y`. -/
theorem diagOp_mul_wordProj_eq_zero {y z y' : List I} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod (fun _ x y => halfRel k Q x y) () y z) (e : y = y')
    (hy : (y' : Multiset I) = ν) (hz : (z : Multiset I) = ν) :
    diagOp Q ν x m * wordProj x ⟨y', hy⟩ = 0 := by
  subst e
  have hc := ideal_le_cells (k := k) (R := fun (_ : Unit) x y => halfRel k Q x y) () y z hm
  rw [diagOp_mul_wordProj x hc hy hz hc, Hom₂.mk_eq_zero_iff.2 hm, unitOp_zero]

/-- The target word of a generating arrow of `B` has the letters of its source word. -/
theorem coe_halfGen_cod (g : HalfGen I) :
    ((HalfGen.cod g : List I) : Multiset I) = (HalfGen.dom g : List I) := by
  obtain ⟨s, (_ | t)⟩ := g
  · rfl
  · exact Multiset.coe_eq_coe.2 (List.Perm.swap s t [])

end Tools

section HalfRelations

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I} (x : List I)

/-- Operators of generators on disjoint strands commute. -/
theorem layerOp_exch (p q r : List I) (g g' : HalfGen I) {y : List I}
    (hy : p ++ HalfGen.dom g ++ (q ++ HalfGen.dom g' ++ r) = y) (h : (y : Multiset I) = ν) :
    layerOp (Q := Q) x (p ++ HalfGen.cod g ++ q, g', r) *
        layerOp x (p, g, q ++ HalfGen.dom g' ++ r) =
      layerOp (ν := ν) x (p, g, q ++ HalfGen.cod g' ++ r) *
        layerOp x (p ++ HalfGen.dom g ++ q, g', r) := by
  subst hy
  have hi : FreeAlgebra.ι k (p, g, q ++ HalfGen.dom g' ++ r) *
        FreeAlgebra.ι k (p ++ HalfGen.cod g ++ q, g', r) -
      FreeAlgebra.ι k (p ++ HalfGen.dom g ++ q, g', r) *
        FreeAlgebra.ι k (p, g, q ++ HalfGen.cod g' ++ r) ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
        (fun _ x y => halfRel k Q x y) ()
        (p ++ HalfGen.dom g ++ (q ++ HalfGen.dom g' ++ r))
        (p ++ HalfGen.cod g ++ (q ++ HalfGen.cod g' ++ r)) := by
    apply mem_ideal_of_mem_exch
    refine ⟨p, g, q, g', r, ?_, ?_, rfl⟩
    · simp [IsDiag, List.append_assoc]
    · simp [IsDiag, List.append_assoc]
  have hz : ((p ++ HalfGen.cod g ++ (q ++ HalfGen.cod g' ++ r) : List I) : Multiset I) = ν := by
    rw [← h]
    simp only [← Multiset.coe_add, coe_halfGen_cod]
  have key := diagOp_mul_wordProj_eq_zero x hi rfl h hz
  rw [diagOp_sub, diagOp_mul, diagOp_mul, diagOp_ι, diagOp_ι, diagOp_ι, diagOp_ι, sub_mul,
    mul_assoc, mul_assoc, layerOp_mul_wordProj x p g _ rfl h,
    layerOp_mul_wordProj x _ g' r (by simp only [List.append_assoc]) h, sub_eq_zero] at key
  exact key

/-- The dots on two strands commute. -/
theorem layerOp_dot_comm_far (p q r : List I) (s s' : I) {y : List I}
    (hy : p ++ s :: (q ++ s' :: r) = y) (h : (y : Multiset I) = ν) :
    Commute (layerOp (Q := Q) (ν := ν) x (p, (s, none), q ++ s' :: r))
      (layerOp x (p ++ s :: q, (s', none), r)) := by
  have e := layerOp_exch (Q := Q) x p q r (s, none) (s', none) (y := y)
    (by simp [HalfGen.dom, ← hy]) h
  simp only [HalfGen.dom, HalfGen.cod, List.append_assoc, List.nil_append,
    List.cons_append] at e
  exact e.symm

section TwoStrands

variable {u v : List I} {s t : I} (h : ((u ++ s :: t :: v : List I) : Multiset I) = ν)

include h in
/-- The dots on two neighbouring strands commute. -/
theorem layerOp_dot_comm :
    Commute (layerOp (Q := Q) (ν := ν) x (u, (s, none), t :: v))
      (layerOp x (u ++ [s], (t, none), v)) :=
  layerOp_dot_comm_far x u [] v s t rfl h

/-- The relation `τ_st ; τ_ts = Q_st(x₁, x₂)` of `B`, for the operators. -/
theorem layerOp_cross_cross (hst : s ≠ t) :
    layerOp (Q := Q) x (u, (t, some s), v) * layerOp x (u, (s, some t), v) =
      evalTwo (Q s t) (wordProj x ⟨_, h⟩) (layerOp x (u, (s, none), t :: v))
        (layerOp x (u ++ [s], (t, none), v)) := by
  have hi := whisk_mem_ideal (k := k) (a := ()) u v (halfRel_mem_ideal (Q := Q)
    (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Or.inl ⟨s, t, hst, rfl, rfl, rfl⟩))
  have key := diagOp_mul_wordProj_eq_zero x hi (y' := u ++ s :: t :: v) (by simp) h
    (by simpa using h)
  simp only [map_sub, map_mul, map_evalTwo, map_one, halfCross, halfDot, whisk_ι,
    List.append_nil, List.nil_append, List.cons_append] at key
  rw [diagOp_sub, diagOp_mul, sub_mul, diagOp_ι, diagOp_ι, mul_assoc,
    layerOp_mul_wordProj x u (s, some t) v (by simp [HalfGen.dom]) h, sub_eq_zero] at key
  rw [key, ← wordProj_mul_diagOp x (halfEvalTwo_mem_cells _
      (ι_mem_cells_of_eq u (s, none) (t :: v) (by simp [HalfGen.dom]) (by simp [HalfGen.cod]))
      (ι_mem_cells_of_eq (u ++ [s]) (t, none) v (by simp [HalfGen.dom])
        (by simp [HalfGen.cod]))) h h,
    diagOp_evalTwo _ _ _ _ (by rw [diagOp_ι, diagOp_ι]; exact layerOp_dot_comm x h),
    diagOp_ι, diagOp_ι, ← evalTwo_eq_mul]

/-- The relation `τ_ss ; τ_ss = 0` of `B`, for the operators. -/
theorem layerOp_cross_cross_self {u v : List I} {s : I}
    (h : ((u ++ s :: s :: v : List I) : Multiset I) = ν) :
    layerOp (Q := Q) (ν := ν) x (u, (s, some s), v) * layerOp x (u, (s, some s), v) = 0 := by
  have hi := whisk_mem_ideal (k := k) (a := ()) u v (halfRel_mem_ideal (Q := Q)
    (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Or.inr (Or.inl ⟨s, rfl, rfl, rfl⟩)))
  have key := diagOp_mul_wordProj_eq_zero x hi (y' := u ++ s :: s :: v) (by simp) h
    (by simpa using h)
  simp only [map_mul, halfCross, whisk_ι, List.append_nil, List.nil_append] at key
  rw [diagOp_mul, diagOp_ι, mul_assoc,
    layerOp_mul_wordProj x u (s, some s) v (by simp [HalfGen.dom]) h] at key
  exact key

include h in
/-- The relation `x₁ ; τ_st = τ_st ; x₂` of `B`, `s ≠ t`, for the operators. -/
theorem layerOp_dot_cross (hst : s ≠ t) :
    layerOp (Q := Q) (ν := ν) x (u, (s, some t), v) * layerOp x (u, (s, none), t :: v) =
      layerOp x (u ++ [t], (s, none), v) * layerOp x (u, (s, some t), v) := by
  have hi := whisk_mem_ideal (k := k) (a := ()) u v (halfRel_mem_ideal (Q := Q)
    (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Or.inr (Or.inr (Or.inl ⟨s, t, hst, rfl, rfl, rfl⟩))))
  have key := diagOp_mul_wordProj_eq_zero x hi (y' := u ++ s :: t :: v) (by simp) h
    (by simpa using coe_swap_mid (u := u) (v := v) rfl rfl h)
  simp only [map_sub, map_mul, halfCross, halfDot, whisk_ι, List.append_nil, List.nil_append,
    List.cons_append] at key
  rw [diagOp_sub, diagOp_mul, diagOp_mul, diagOp_ι, diagOp_ι, diagOp_ι, sub_mul, mul_assoc,
    mul_assoc, layerOp_mul_wordProj x u (s, none) (t :: v) (by simp [HalfGen.dom]) h,
    layerOp_mul_wordProj x u (s, some t) v (by simp [HalfGen.dom]) h, sub_eq_zero] at key
  exact key

include h in
/-- The relation `x₂ ; τ_st = τ_st ; x₁` of `B`, `s ≠ t`, for the operators. -/
theorem layerOp_dot_cross' (hst : s ≠ t) :
    layerOp (Q := Q) (ν := ν) x (u, (s, some t), v) * layerOp x (u ++ [s], (t, none), v) =
      layerOp x (u, (t, none), s :: v) * layerOp x (u, (s, some t), v) := by
  have hi := whisk_mem_ideal (k := k) (a := ()) u v (halfRel_mem_ideal (Q := Q)
    (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, t, hst, rfl, rfl, rfl⟩)))))
  have key := diagOp_mul_wordProj_eq_zero x hi (y' := u ++ s :: t :: v) (by simp) h
    (by simpa using coe_swap_mid (u := u) (v := v) rfl rfl h)
  simp only [map_sub, map_mul, halfCross, halfDot, whisk_ι, List.append_nil, List.nil_append,
    List.cons_append] at key
  rw [diagOp_sub, diagOp_mul, diagOp_mul, diagOp_ι, diagOp_ι, diagOp_ι, sub_mul, mul_assoc,
    mul_assoc, layerOp_mul_wordProj x (u ++ [s]) (t, none) v (by simp [HalfGen.dom]) h,
    layerOp_mul_wordProj x u (s, some t) v (by simp [HalfGen.dom]) h, sub_eq_zero] at key
  exact key

/-- The relation `x₁ ; τ_ss - τ_ss ; x₂ = 1` of `B`, for the operators. -/
theorem layerOp_nil {u v : List I} {s : I}
    (h : ((u ++ s :: s :: v : List I) : Multiset I) = ν) :
    layerOp (Q := Q) x (u, (s, some s), v) * layerOp x (u, (s, none), s :: v) =
      layerOp x (u ++ [s], (s, none), v) * layerOp x (u, (s, some s), v) +
        wordProj x ⟨_, h⟩ := by
  have hi := whisk_mem_ideal (k := k) (a := ()) u v (halfRel_mem_ideal (Q := Q)
    (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl, rfl, rfl⟩))))))
  have key := diagOp_mul_wordProj_eq_zero x hi (y' := u ++ s :: s :: v) (by simp) h
    (by simpa using h)
  simp only [map_sub, map_mul, map_one, halfCross, halfDot, whisk_ι, List.append_nil,
    List.nil_append, List.cons_append] at key
  rw [diagOp_sub, diagOp_sub, diagOp_mul, diagOp_mul, diagOp_one, diagOp_ι, diagOp_ι,
    diagOp_ι, sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc,
    layerOp_mul_wordProj x u (s, none) (s :: v) (by simp [HalfGen.dom]) h,
    layerOp_mul_wordProj x u (s, some s) v (by simp [HalfGen.dom]) h, sub_eq_zero,
    sub_eq_iff_eq_add'] at key
  exact key

/-- The relation `x₂ ; τ_ss - τ_ss ; x₁ = -1` of `B`, for the operators. -/
theorem layerOp_nil' {u v : List I} {s : I}
    (h : ((u ++ s :: s :: v : List I) : Multiset I) = ν) :
    layerOp (Q := Q) x (u, (s, some s), v) * layerOp x (u ++ [s], (s, none), v) +
        wordProj x ⟨_, h⟩ =
      layerOp x (u, (s, none), s :: v) * layerOp x (u, (s, some s), v) := by
  have hi := whisk_mem_ideal (k := k) (a := ()) u v (halfRel_mem_ideal (Q := Q)
    (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl, rfl, rfl⟩)))))))
  have key := diagOp_mul_wordProj_eq_zero x hi (y' := u ++ s :: s :: v) (by simp) h
    (by simpa using h)
  simp only [map_sub, map_add, map_mul, map_one, halfCross, halfDot, whisk_ι, List.append_nil,
    List.nil_append, List.cons_append] at key
  rw [diagOp_add, diagOp_sub, diagOp_mul, diagOp_mul, diagOp_one, diagOp_ι, diagOp_ι,
    diagOp_ι, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc,
    layerOp_mul_wordProj x (u ++ [s]) (s, none) v (by simp [HalfGen.dom]) h,
    layerOp_mul_wordProj x u (s, some s) v (by simp [HalfGen.dom]) h] at key
  rw [← sub_eq_zero, ← key]
  abel

end TwoStrands

section ThreeStrands

variable {u v : List I} {s t r : I}
  (h : ((u ++ s :: t :: r :: v : List I) : Multiset I) = ν)

include h in
/-- The braid relation of `B` without a correction term, for the operators. -/
theorem layerOp_braid (hstr : s ≠ r ∨ (s = t ∧ t = r)) :
    layerOp (Q := Q) (ν := ν) x (u, (t, some r), s :: v) *
        (layerOp x (u ++ [t], (s, some r), v) * layerOp x (u, (s, some t), r :: v)) =
      layerOp x (u ++ [r], (s, some t), v) *
        (layerOp x (u, (s, some r), t :: v) * layerOp x (u ++ [s], (t, some r), v)) := by
  have hi := whisk_mem_ideal (k := k) (a := ()) u v (halfRel_mem_ideal (Q := Q)
    (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨s, t, r, hstr, rfl, rfl, rfl⟩))))))))
  have h1 := coe_swap_mid (u := u) (v := r :: v) rfl rfl h
  have h2 := coe_swap_mid (u := u ++ [t]) (v := v) (s := s) (t := r)
    (w' := u ++ t :: r :: s :: v) (by simp) (by simp) h1
  have h3 := coe_swap_mid (u := u) (v := s :: v) rfl rfl h2
  have key := diagOp_mul_wordProj_eq_zero x hi (y' := u ++ s :: t :: r :: v) (by simp) h
    (by simpa using h3)
  simp only [map_sub, map_mul, halfCross, whisk_ι, List.append_nil, List.nil_append,
    List.cons_append] at key
  rw [diagOp_sub, sub_mul, diagOp_mul, diagOp_mul, diagOp_mul, diagOp_mul] at key
  simp only [diagOp_ι, mul_assoc] at key
  rw [layerOp_mul_wordProj x u (s, some t) (r :: v) (by simp [HalfGen.dom]) h,
    layerOp_mul_wordProj x (u ++ [s]) (t, some r) v (by simp [HalfGen.dom]) h,
    sub_eq_zero] at key
  exact key

end ThreeStrands

/-- The braid relation of `B` with its correction term, for the operators. -/
theorem layerOp_braid_of_ne {u v : List I} {s t : I} (hst : s ≠ t)
    (h : ((u ++ s :: t :: s :: v : List I) : Multiset I) = ν) :
    layerOp (Q := Q) x (u, (t, some s), s :: v) *
        (layerOp x (u ++ [t], (s, some s), v) * layerOp x (u, (s, some t), s :: v)) =
      layerOp x (u ++ [s], (s, some t), v) *
        (layerOp x (u, (s, some s), t :: v) * layerOp x (u ++ [s], (t, some s), v)) +
      divDiff (Q s t) (wordProj x ⟨_, h⟩) (layerOp x (u, (s, none), t :: s :: v))
        (layerOp x (u ++ [s], (t, none), s :: v)) (layerOp x (u ++ [s, t], (s, none), v)) := by
  have hi := whisk_mem_ideal (k := k) (a := ()) u v (halfRel_mem_ideal (Q := Q)
    (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨s, t, hst, rfl, rfl, rfl⟩))))))))
  have key := diagOp_mul_wordProj_eq_zero x hi (y' := u ++ s :: t :: s :: v) (by simp) h
    (by simpa using h)
  have hab : Commute (layerOp (Q := Q) (ν := ν) x (u, (s, none), t :: s :: v))
      (layerOp x (u ++ [s], (t, none), s :: v)) :=
    layerOp_dot_comm_far x u [] (s :: v) s t rfl h
  have hac : Commute (layerOp (Q := Q) (ν := ν) x (u, (s, none), t :: s :: v))
      (layerOp x (u ++ [s, t], (s, none), v)) :=
    layerOp_dot_comm_far x u [t] v s s rfl h
  have hcb : Commute (layerOp (Q := Q) (ν := ν) x (u ++ [s, t], (s, none), v))
      (layerOp x (u ++ [s], (t, none), s :: v)) := by
    have e := layerOp_dot_comm_far (Q := Q) (ν := ν) x (u ++ [s]) [] v t s
      (y := u ++ s :: t :: s :: v) (by simp) h
    simp only [List.append_assoc, List.nil_append, List.cons_append] at e
    exact e.symm
  simp only [map_sub, map_mul, map_divDiff, map_one, halfCross, halfDot, whisk_ι,
    List.append_nil, List.nil_append, List.cons_append] at key
  rw [diagOp_sub, diagOp_sub, sub_mul, sub_mul, diagOp_mul, diagOp_mul, diagOp_mul,
    diagOp_mul] at key
  simp only [diagOp_ι, mul_assoc] at key
  rw [layerOp_mul_wordProj x u (s, some t) (s :: v) (by simp [HalfGen.dom]) h,
    layerOp_mul_wordProj x (u ++ [s]) (t, some s) v (by simp [HalfGen.dom]) h,
    sub_eq_zero, sub_eq_iff_eq_add'] at key
  rw [key, ← wordProj_mul_diagOp x (halfDivDiff_mem_cells _
      (ι_mem_cells_of_eq u (s, none) (t :: s :: v) (by simp [HalfGen.dom])
        (by simp [HalfGen.cod]))
      (ι_mem_cells_of_eq (u ++ [s]) (t, none) (s :: v) (by simp [HalfGen.dom])
        (by simp [HalfGen.cod]))
      (ι_mem_cells_of_eq (u ++ [s, t]) (s, none) v (by simp [HalfGen.dom])
        (by simp [HalfGen.cod]))) h h,
    diagOp_divDiff _ _ _ _ _ (by rw [diagOp_ι, diagOp_ι]; exact hab)
      (by rw [diagOp_ι, diagOp_ι]; exact hac) (by rw [diagOp_ι, diagOp_ι]; exact hcb),
    diagOp_ι, diagOp_ι, diagOp_ι, ← divDiff_eq_mul]

end HalfRelations

section Words

variable {I : Type u} {ν : Multiset I}

/-- The word of the sequence of a word. -/
theorem ofFn_ofWord (y : List I) (h : (y : Multiset I) = ν) :
    List.ofFn (Seq.ofWord y h).1 = y := by
  subst h
  exact List.ofFn_getElem

/-- The sequences of `Seq ν` are the words with the letters of `ν`. -/
def seqEquivWord : Seq ν ≃ WordOf ν where
  toFun i := ⟨List.ofFn i.1, i.coe_ofFn⟩
  invFun y := Seq.ofWord y.1 y.2
  left_inv i := Seq.ofWord_ofFn i
  right_inv y := Subtype.ext (ofFn_ofWord y.1 y.2)

/-- A word `y` with more than `n` letters is `u ++ s :: v` for a word `u` of length `n`, a letter
`s` and a word `v`. -/
theorem exists_split_one (y : List I) (n : ℕ) (hn : n < y.length) :
    ∃ u s v, u ++ s :: v = y ∧ u.length = n :=
  ⟨y.take n, y[n], y.drop (n + 1), take_append_cons_drop y n hn, by
    rw [List.length_take, min_eq_left hn.le]⟩

/-- A word `y` with more than `n + 1` letters is `u ++ s :: t :: v` for a word `u` of length `n`,
letters `s`, `t` and a word `v`. -/
theorem exists_split_two (y : List I) (n : ℕ) (hn : n + 1 < y.length) :
    ∃ u s t v, u ++ s :: t :: v = y ∧ u.length = n :=
  ⟨y.take n, y[n], y[n + 1], y.drop (n + 2), take_append_cons_cons_drop y n hn, by
    rw [List.length_take, min_eq_left (by omega)]⟩

/-- A word `y` with more than `n + 2` letters is `u ++ s :: t :: r :: v` for a word `u` of length
`n`, letters `s`, `t`, `r` and a word `v`. -/
theorem exists_split_three (y : List I) (n : ℕ) (hn : n + 2 < y.length) :
    ∃ u s t r v, u ++ s :: t :: r :: v = y ∧ u.length = n := by
  obtain ⟨u, s, t, v, rfl, hu⟩ := exists_split_two y n (by omega)
  rcases v with _ | ⟨r, v⟩
  · simp at hn
    omega
  · exact ⟨u, s, t, r, v, rfl, hu⟩

end Words

section Generators

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I} (x : List I)

/-- Equal words `y` and `y'` with the letters of `ν` give equal projections `wordProj x`. -/
theorem wordProj_congr {y y' : List I} (e : y = y') (hy : (y : Multiset I) = ν)
    (hy' : (y' : Multiset I) = ν) : wordProj (Q := Q) x ⟨y, hy⟩ = wordProj x ⟨y', hy'⟩ := by
  subst e
  rfl

/-- The operator of a layer ends in the arrows to its target word. -/
theorem wordProj_mul_layerOp (u : List I) (g : HalfGen I) (v : List I) {y z : List I}
    (hy : u ++ HalfGen.dom g ++ v = y) (hz : u ++ HalfGen.cod g ++ v = z)
    (h : (y : Multiset I) = ν) (h' : (z : Multiset I) = ν) :
    wordProj x ⟨z, h'⟩ * layerOp (Q := Q) x (u, g, v) = layerOp x (u, g, v) := by
  subst hy hz
  rw [layerOp_of_eq x (u, g, v) h, wordProj_mul_unitOp]

/-- The operator `layerOp x l` of a layer whose source word does not have the letters of `ν` is
zero. -/
theorem layerOp_of_ne (l : Layer I (HalfGen I))
    (h : ((l.1 ++ HalfGen.dom l.2.1 ++ l.2.2 : List I) : Multiset I) ≠ ν) :
    layerOp (Q := Q) (ν := ν) x l = 0 :=
  dif_neg h

variable (Q ν) in
/-- The operators of the generators of `R(ν)` on the arrows of `B` from the word `x`: `1_i` is
the projection to the arrows to the word of `i`, and `x_{a,i}`, `τ_{a,i}` are the compositions
with the dot and the crossing at the position `a` of the word of `i`. -/
noncomputable def genOp : KLRAlgebra.Gen ν → Module.End k (ArrowsFrom Q ν x)
  | Sum.inl i => wordProj x (seqEquivWord i)
  | Sum.inr (Sum.inl (a, i)) =>
    layerOp x ((List.ofFn i.1).take a, (i a, none), (List.ofFn i.1).drop (a + 1))
  | Sum.inr (Sum.inr (a, i)) =>
    layerOp x ((List.ofFn i.1).take a, (i (lo a), some (i (hi a))), (List.ofFn i.1).drop (a + 2))

/-- The lift of `genOp Q ν x` to the free algebra sends the generator `idemF i` to the projection
`wordProj x` to the word of `i`. -/
theorem lift_genOp_idemF' (i : Seq ν) :
    FreeAlgebra.lift k (genOp Q ν x) (idemF i) = wordProj x (seqEquivWord i) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The lift of `genOp Q ν x` to the free algebra sends the generator `idemF` of the sequence of a
word `y` to the projection `wordProj x` to `y`. -/
theorem lift_genOp_idemF {y : List I} (h : (y : Multiset I) = ν) :
    FreeAlgebra.lift k (genOp Q ν x) (idemF (Seq.ofWord y h)) = wordProj x ⟨y, h⟩ :=
  (lift_genOp_idemF' x _).trans (wordProj_congr x (ofFn_ofWord y h) _ _)

/-- The lift of `genOp Q ν x` to the free algebra sends the generator `dotF b` of the sequence of
the word `u ++ s :: v`, with `b` the length of `u`, to the operator `layerOp x` of the dot on `s`
between `u` and `v`. -/
theorem lift_genOp_dotF {y : List I} (h : (y : Multiset I) = ν) {u v : List I} {s : I}
    (hy : u ++ s :: v = y) (b : Fin (Multiset.card ν)) (hb : b.1 = u.length) :
    FreeAlgebra.lift k (genOp Q ν x) (dotF b (Seq.ofWord y h)) =
      layerOp x (u, (s, none), v) := by
  refine (FreeAlgebra.lift_ι_apply _ _).trans ?_
  change layerOp x ((List.ofFn (Seq.ofWord y h).1).take b, (Seq.ofWord y h b, none),
    (List.ofFn (Seq.ofWord y h).1).drop (b + 1)) = _
  rw [ofFn_ofWord, Seq.ofWord_apply h hy b hb]
  subst hy
  rw [hb]
  simp

/-- The lift of `genOp Q ν x` to the free algebra sends the generator `crossF a` of the sequence of
the word `u ++ s :: t :: v`, with `a` the length of `u`, to the operator `layerOp x` of the crossing
of `s` and `t` between `u` and `v`. -/
theorem lift_genOp_crossF {y : List I} (h : (y : Multiset I) = ν) {u v : List I} {s t : I}
    (hy : u ++ s :: t :: v = y) (a : Fin (Multiset.card ν - 1)) (ha : a.1 = u.length) :
    FreeAlgebra.lift k (genOp Q ν x) (crossF a (Seq.ofWord y h)) =
      layerOp x (u, (s, some t), v) := by
  refine (FreeAlgebra.lift_ι_apply _ _).trans ?_
  change layerOp x ((List.ofFn (Seq.ofWord y h).1).take a,
    (Seq.ofWord y h (lo a), some (Seq.ofWord y h (hi a))),
    (List.ofFn (Seq.ofWord y h).1).drop (a + 2)) = _
  rw [ofFn_ofWord, Seq.ofWord_apply h hy (lo a) ha,
    Seq.ofWord_apply h (u := u ++ [s]) (v := v) (s := t) (by simp [← hy]) (hi a) (by simp [ha])]
  subst hy
  rw [ha]
  simp

end Generators

section KLRRelations

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I} (x : List I)

/-- Every sequence of `Seq ν` is `Seq.ofWord y h` for a word `y` with the letters of `ν`. -/
theorem exists_ofWord (i : Seq ν) :
    ∃ (y : List I) (h : (y : Multiset I) = ν), i = Seq.ofWord y h :=
  ⟨_, i.coe_ofFn, (Seq.ofWord_ofFn i).symm⟩

/-- The operators of two dots on different strands commute. -/
theorem lift_genOp_dot_dot_of_lt {y : List I} (h : (y : Multiset I) = ν)
    (a b : Fin (Multiset.card ν)) (hab : a.1 < b.1) :
    FreeAlgebra.lift k (genOp Q ν x) (dotF a (Seq.ofWord y h)) *
        FreeAlgebra.lift k (genOp Q ν x) (dotF b (Seq.ofWord y h)) =
      FreeAlgebra.lift k (genOp Q ν x) (dotF b (Seq.ofWord y h)) *
        FreeAlgebra.lift k (genOp Q ν x) (dotF a (Seq.ofWord y h)) := by
  have hc := card_of_word h
  obtain ⟨p, s, rest, rfl, hp⟩ := exists_split_one y a.1 (by have := a.2; omega)
  obtain ⟨q, s', r, rfl, hq⟩ := exists_split_one rest (b.1 - a.1 - 1) (by
    have := b.2
    simp only [List.length_append, List.length_cons] at hc
    omega)
  rw [lift_genOp_dotF x h (u := p) (v := q ++ s' :: r) rfl a hp.symm,
    lift_genOp_dotF x h (u := p ++ s :: q) (v := r) (s := s') (by simp) b (by
      simp only [List.length_append, List.length_cons]
      omega)]
  exact (layerOp_dot_comm_far x p q r s s' rfl h).eq

/-- The operators of two crossings on disjoint pairs of strands commute. -/
theorem lift_genOp_cross_cross_far {y : List I} (h : (y : Multiset I) = ν)
    (a b : Fin (Multiset.card ν - 1)) (hab : a.1 + 1 < b.1) :
    FreeAlgebra.lift k (genOp Q ν x) (crossF a ((Seq.ofWord y h).swap b)) *
        FreeAlgebra.lift k (genOp Q ν x) (crossF b (Seq.ofWord y h)) =
      FreeAlgebra.lift k (genOp Q ν x) (crossF b ((Seq.ofWord y h).swap a)) *
        FreeAlgebra.lift k (genOp Q ν x) (crossF a (Seq.ofWord y h)) := by
  have hc := card_of_word h
  obtain ⟨p, s, t, rest, rfl, hp⟩ := exists_split_two y a.1 (by have := a.2; omega)
  obtain ⟨q, s', t', r, rfl, hq⟩ := exists_split_two rest (b.1 - a.1 - 2) (by
    have := b.2
    simp only [List.length_append, List.length_cons] at hc
    omega)
  have hl : b.1 = (p ++ s :: t :: q).length := by
    simp only [List.length_append, List.length_cons]
    omega
  have hl' : b.1 = (p ++ t :: s :: q).length := by
    simp only [List.length_append, List.length_cons]
    omega
  have h1 := coe_swap_mid (u := p) (v := q ++ s' :: t' :: r) rfl rfl h
  have h2 := coe_swap_mid (u := p ++ s :: t :: q) (v := r) (s := s') (t := t')
    (w' := p ++ s :: t :: (q ++ t' :: s' :: r)) (by simp) (by simp) h
  rw [Seq.ofWord_swap h h1 rfl rfl a hp.symm,
    Seq.ofWord_swap h h2 (u := p ++ s :: t :: q) (v := r) (s := s') (t := t') (by simp)
      (by simp) b hl,
    lift_genOp_crossF x h2 (u := p) (v := q ++ t' :: s' :: r) rfl a hp.symm,
    lift_genOp_crossF x h (u := p ++ s :: t :: q) (v := r) (s := s') (t := t') (by simp) b hl,
    lift_genOp_crossF x h1 (u := p ++ t :: s :: q) (v := r) (s := s') (t := t') (by simp) b hl',
    lift_genOp_crossF x h (u := p) (v := q ++ s' :: t' :: r) rfl a hp.symm]
  have e := layerOp_exch (Q := Q) x p q r (s, some t) (s', some t')
    (y := p ++ s :: t :: (q ++ s' :: t' :: r)) (by simp [HalfGen.dom]) h
  simp only [HalfGen.dom, HalfGen.cod, List.append_assoc, List.nil_append,
    List.cons_append] at e
  exact e.symm

/-- The operators of a crossing and of a dot on a third strand commute. -/
theorem lift_genOp_cross_dot_far {y : List I} (h : (y : Multiset I) = ν)
    (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν)) (h1 : b ≠ lo a)
    (h2 : b ≠ hi a) :
    FreeAlgebra.lift k (genOp Q ν x) (crossF a (Seq.ofWord y h)) *
        FreeAlgebra.lift k (genOp Q ν x) (dotF b (Seq.ofWord y h)) =
      FreeAlgebra.lift k (genOp Q ν x) (dotF b ((Seq.ofWord y h).swap a)) *
        FreeAlgebra.lift k (genOp Q ν x) (crossF a (Seq.ofWord y h)) := by
  have hc := card_of_word h
  have hb1 : b.1 ≠ a.1 := fun e => h1 (Fin.ext (by rw [lo_val, e]))
  have hb2 : b.1 ≠ a.1 + 1 := fun e => h2 (Fin.ext (by rw [hi_val, e]))
  rcases lt_or_gt_of_ne hb1 with hlt | hgt
  · obtain ⟨p, s', rest, rfl, hp⟩ := exists_split_one y b.1 (by have := b.2; omega)
    obtain ⟨q, s, t, r, rfl, hq⟩ := exists_split_two rest (a.1 - b.1 - 1) (by
      have := a.2
      simp only [List.length_append, List.length_cons] at hc
      omega)
    have hl : a.1 = (p ++ s' :: q).length := by
      simp only [List.length_append, List.length_cons]
      omega
    have h' := coe_swap_mid (u := p ++ s' :: q) (v := r) (s := s) (t := t)
      (w' := p ++ s' :: (q ++ t :: s :: r)) (by simp) (by simp) h
    rw [Seq.ofWord_swap h h' (u := p ++ s' :: q) (v := r) (s := s) (t := t) (by simp)
        (by simp) a hl,
      lift_genOp_crossF x h (u := p ++ s' :: q) (v := r) (s := s) (t := t) (by simp) a hl,
      lift_genOp_dotF x h (u := p) (v := q ++ s :: t :: r) rfl b hp.symm,
      lift_genOp_dotF x h' (u := p) (v := q ++ t :: s :: r) rfl b hp.symm]
    have e := layerOp_exch (Q := Q) x p q r (s', none) (s, some t)
      (y := p ++ s' :: (q ++ s :: t :: r)) (by simp [HalfGen.dom]) h
    simp only [HalfGen.dom, HalfGen.cod, List.append_assoc, List.nil_append,
      List.cons_append] at e
    exact e
  · obtain ⟨p, s, t, rest, rfl, hp⟩ := exists_split_two y a.1 (by have := a.2; omega)
    obtain ⟨q, s', r, rfl, hq⟩ := exists_split_one rest (b.1 - a.1 - 2) (by
      have := b.2
      simp only [List.length_append, List.length_cons] at hc
      omega)
    have hl : b.1 = (p ++ s :: t :: q).length := by
      simp only [List.length_append, List.length_cons]
      omega
    have hl' : b.1 = (p ++ t :: s :: q).length := by
      simp only [List.length_append, List.length_cons]
      omega
    have h' := coe_swap_mid (u := p) (v := q ++ s' :: r) rfl rfl h
    rw [Seq.ofWord_swap h h' rfl rfl a hp.symm,
      lift_genOp_crossF x h (u := p) (v := q ++ s' :: r) rfl a hp.symm,
      lift_genOp_dotF x h (u := p ++ s :: t :: q) (v := r) (s := s') (by simp) b hl,
      lift_genOp_dotF x h' (u := p ++ t :: s :: q) (v := r) (s := s') (by simp) b hl']
    have e := layerOp_exch (Q := Q) x p q r (s, some t) (s', none)
      (y := p ++ s :: t :: (q ++ s' :: r)) (by simp [HalfGen.dom]) h
    simp only [HalfGen.dom, HalfGen.cod, List.append_assoc, List.nil_append,
      List.cons_append] at e
    exact e.symm

section ThreeStrands

variable {u v : List I} {s t r : I} (h : ((u ++ s :: t :: r :: v : List I) : Multiset I) = ν)
  (a b : Fin (Multiset.card ν - 1)) (ha : a.1 = u.length) (hb : b.1 = u.length + 1)

include ha hb

/-- The first way of crossing three strands, for the operators. -/
theorem lift_genOp_braid_left :
    FreeAlgebra.lift k (genOp Q ν x) (crossF a (((Seq.ofWord _ h).swap a).swap b) *
        crossF b ((Seq.ofWord _ h).swap a) * crossF a (Seq.ofWord _ h)) =
      layerOp x (u, (t, some r), s :: v) *
        (layerOp x (u ++ [t], (s, some r), v) * layerOp x (u, (s, some t), r :: v)) := by
  have h1 := coe_swap_mid (u := u) (v := r :: v) rfl rfl h
  have h2 := coe_swap_mid (u := u ++ [t]) (v := v) (s := s) (t := r)
    (w' := u ++ t :: r :: s :: v) (by simp) (by simp) h1
  rw [Seq.ofWord_swap h h1 rfl rfl a ha,
    Seq.ofWord_swap h1 h2 (u := u ++ [t]) (v := v) (s := s) (t := r) (by simp) (by simp) b
      (by simp [hb]),
    map_mul, map_mul, lift_genOp_crossF x h rfl a ha,
    lift_genOp_crossF x h1 (u := u ++ [t]) (v := v) (s := s) (t := r) (by simp) b
      (by simp [hb]),
    lift_genOp_crossF x h2 rfl a ha, mul_assoc]

/-- The second way of crossing three strands, for the operators. -/
theorem lift_genOp_braid_right :
    FreeAlgebra.lift k (genOp Q ν x) (crossF b (((Seq.ofWord _ h).swap b).swap a) *
        crossF a ((Seq.ofWord _ h).swap b) * crossF b (Seq.ofWord _ h)) =
      layerOp x (u ++ [r], (s, some t), v) *
        (layerOp x (u, (s, some r), t :: v) * layerOp x (u ++ [s], (t, some r), v)) := by
  have h1 := coe_swap_mid (u := u ++ [s]) (v := v) (s := t) (t := r)
    (w' := u ++ s :: r :: t :: v) (by simp) (by simp) h
  have h2 := coe_swap_mid (u := u) (v := t :: v) rfl rfl h1
  rw [Seq.ofWord_swap h h1 (u := u ++ [s]) (v := v) (s := t) (t := r) (by simp) (by simp) b
      (by simp [hb]),
    Seq.ofWord_swap h1 h2 rfl rfl a ha,
    map_mul, map_mul,
    lift_genOp_crossF x h (u := u ++ [s]) (v := v) (s := t) (t := r) (by simp) b
      (by simp [hb]),
    lift_genOp_crossF x h1 rfl a ha,
    lift_genOp_crossF x h2 (u := u ++ [r]) (v := v) (s := s) (t := t) (by simp) b
      (by simp [hb]), mul_assoc]

end ThreeStrands

/-- The defining relations of `R(ν)` hold for the operators `KacMoody.genOp` on the arrows of
`B` from the word `x`. -/
theorem lift_genOp_rel {p q : FreeAlgebra k (KLRAlgebra.Gen ν)} (hr : Rel Q ν p q) :
    FreeAlgebra.lift k (genOp Q ν x) p = FreeAlgebra.lift k (genOp Q ν x) q := by
  rcases hr with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ |
    ⟨a, i, rfl, rfl⟩ | ⟨a, b, i, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, hab, rfl, rfl⟩ | ⟨a, b, i, h1, h2, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, hab, h, rfl, rfl⟩ | ⟨a, b, i, hab, h1, h2, rfl, rfl⟩
  · rw [map_mul, lift_genOp_idemF', wordProj_mul_self]
  · rw [map_mul, lift_genOp_idemF', lift_genOp_idemF',
      wordProj_mul_of_ne x (fun e => hij (seqEquivWord.injective e)), map_zero]
  · classical
    have : Fintype (Seq ν) := Fintype.ofFinite _
    have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
    rw [finsum_eq_sum_of_fintype, map_sum, map_one, ← sum_wordProj x]
    exact Fintype.sum_equiv seqEquivWord _ _ fun i => lift_genOp_idemF' x i
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    have hc := card_of_word hy
    obtain ⟨u, s, v, rfl, ha⟩ := exists_split_one y a.1 (by have := a.2; omega)
    rw [map_mul, map_mul, lift_genOp_idemF, lift_genOp_dotF x hy rfl a ha.symm, mul_assoc,
      layerOp_mul_wordProj x u (s, none) v (by simp [HalfGen.dom]) hy,
      wordProj_mul_layerOp x u (s, none) v (by simp [HalfGen.dom]) (by simp [HalfGen.cod]) hy]
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    have hc := card_of_word hy
    obtain ⟨u, s, t, v, rfl, ha⟩ := exists_split_two y a.1 (by have := a.2; omega)
    have hy' := coe_swap_mid (u := u) (v := v) rfl rfl hy
    rw [map_mul, map_mul, Seq.ofWord_swap hy hy' rfl rfl a ha.symm, lift_genOp_idemF,
      lift_genOp_idemF, lift_genOp_crossF x hy rfl a ha.symm, mul_assoc,
      layerOp_mul_wordProj x u (s, some t) v (by simp [HalfGen.dom]) hy,
      wordProj_mul_layerOp x u (s, some t) v (by simp [HalfGen.dom]) (by simp [HalfGen.cod])
        hy]
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    rw [map_mul, map_mul]
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact lift_genOp_dot_dot_of_lt x hy a b hlt
    · rw [Fin.ext heq]
    · exact (lift_genOp_dot_dot_of_lt x hy b a hgt).symm
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    have hc := card_of_word hy
    obtain ⟨u, s, t, v, rfl, ha⟩ := exists_split_two y a.1 (by have := a.2; omega)
    rw [Seq.ofWord_lo hy a ha.symm, Seq.ofWord_hi hy a ha.symm] at h
    subst h
    rw [map_mul, Seq.ofWord_swap hy hy rfl rfl a ha.symm, lift_genOp_crossF x hy rfl a ha.symm,
      map_zero]
    exact layerOp_cross_cross_self x hy
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    have hc := card_of_word hy
    obtain ⟨u, s, t, v, rfl, ha⟩ := exists_split_two y a.1 (by have := a.2; omega)
    have hy' := coe_swap_mid (u := u) (v := v) rfl rfl hy
    rw [Seq.ofWord_lo hy a ha.symm, Seq.ofWord_hi hy a ha.symm] at h
    rw [map_mul, map_evalTwo, Seq.ofWord_lo hy a ha.symm, Seq.ofWord_hi hy a ha.symm,
      Seq.ofWord_swap hy hy' rfl rfl a ha.symm, lift_genOp_crossF x hy' rfl a ha.symm,
      lift_genOp_crossF x hy rfl a ha.symm, lift_genOp_idemF,
      lift_genOp_dotF x hy rfl (lo a) ha.symm,
      lift_genOp_dotF x hy (u := u ++ [s]) (v := v) (s := t) (by simp) (hi a) (by simp [← ha])]
    exact layerOp_cross_cross x hy h
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    rw [map_mul, map_mul]
    exact lift_genOp_cross_cross_far x hy a b hab
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    rw [map_mul, map_mul]
    exact lift_genOp_cross_dot_far x hy a b h1 h2
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    have hc := card_of_word hy
    obtain ⟨u, s, t, v, rfl, ha⟩ := exists_split_two y a.1 (by have := a.2; omega)
    have hy' := coe_swap_mid (u := u) (v := v) rfl rfl hy
    rw [Seq.ofWord_lo hy a ha.symm, Seq.ofWord_hi hy a ha.symm] at h
    rw [map_mul, map_mul, Seq.ofWord_swap hy hy' rfl rfl a ha.symm,
      lift_genOp_crossF x hy rfl a ha.symm, lift_genOp_dotF x hy rfl (lo a) ha.symm,
      lift_genOp_dotF x hy' (u := u ++ [t]) (v := v) (s := s) (by simp) (hi a)
        (by simp [← ha])]
    exact layerOp_dot_cross x hy h
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    have hc := card_of_word hy
    obtain ⟨u, s, t, v, rfl, ha⟩ := exists_split_two y a.1 (by have := a.2; omega)
    have hy' := coe_swap_mid (u := u) (v := v) rfl rfl hy
    rw [Seq.ofWord_lo hy a ha.symm, Seq.ofWord_hi hy a ha.symm] at h
    rw [map_mul, map_mul, Seq.ofWord_swap hy hy' rfl rfl a ha.symm,
      lift_genOp_crossF x hy rfl a ha.symm,
      lift_genOp_dotF x hy (u := u ++ [s]) (v := v) (s := t) (by simp) (hi a) (by simp [← ha]),
      lift_genOp_dotF x hy' rfl (lo a) ha.symm]
    exact layerOp_dot_cross' x hy h
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    have hc := card_of_word hy
    obtain ⟨u, s, t, v, rfl, ha⟩ := exists_split_two y a.1 (by have := a.2; omega)
    rw [Seq.ofWord_lo hy a ha.symm, Seq.ofWord_hi hy a ha.symm] at h
    subst h
    rw [map_add, map_mul, map_mul, lift_genOp_crossF x hy rfl a ha.symm,
      lift_genOp_dotF x hy rfl (lo a) ha.symm,
      lift_genOp_dotF x hy (u := u ++ [s]) (v := v) (s := s) (by simp) (hi a) (by simp [← ha]),
      lift_genOp_idemF]
    exact layerOp_nil x hy
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    have hc := card_of_word hy
    obtain ⟨u, s, t, v, rfl, ha⟩ := exists_split_two y a.1 (by have := a.2; omega)
    rw [Seq.ofWord_lo hy a ha.symm, Seq.ofWord_hi hy a ha.symm] at h
    subst h
    rw [map_add, map_mul, map_mul, lift_genOp_crossF x hy rfl a ha.symm,
      lift_genOp_dotF x hy rfl (lo a) ha.symm,
      lift_genOp_dotF x hy (u := u ++ [s]) (v := v) (s := s) (by simp) (hi a) (by simp [← ha]),
      lift_genOp_idemF]
    exact layerOp_nil' x hy
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    have hc := card_of_word hy
    obtain ⟨u, s, t, r, v, rfl, ha⟩ := exists_split_three y a.1 (by have := b.2; omega)
    have hb : b.1 = u.length + 1 := by omega
    rw [Seq.ofWord_lo hy a ha.symm, Seq.ofWord_hi hy a ha.symm,
      Seq.ofWord_hi_succ hy b hb] at h
    rw [lift_genOp_braid_left x hy a b ha.symm hb, lift_genOp_braid_right x hy a b ha.symm hb]
    refine layerOp_braid x hy ?_
    by_cases e : s = r
    · have e' : s = t := by_contra fun e' => h ⟨e, e'⟩
      exact Or.inr ⟨e', e'.symm.trans e⟩
    · exact Or.inl e
  · obtain ⟨y, hy, rfl⟩ := exists_ofWord i
    have hc := card_of_word hy
    obtain ⟨u, s, t, r, v, rfl, ha⟩ := exists_split_three y a.1 (by have := b.2; omega)
    have hb : b.1 = u.length + 1 := by omega
    rw [Seq.ofWord_lo hy a ha.symm, Seq.ofWord_hi_succ hy b hb] at h1
    rw [Seq.ofWord_lo hy a ha.symm, Seq.ofWord_hi hy a ha.symm] at h2
    subst h1
    rw [map_add, lift_genOp_braid_left x hy a b ha.symm hb,
      lift_genOp_braid_right x hy a b ha.symm hb, map_divDiff, Seq.ofWord_lo hy a ha.symm,
      Seq.ofWord_hi hy a ha.symm, lift_genOp_idemF, lift_genOp_dotF x hy rfl (lo a) ha.symm,
      lift_genOp_dotF x hy (u := u ++ [s]) (v := s :: v) (s := t) (by simp) (hi a)
        (by simp [← ha]),
      lift_genOp_dotF x hy (u := u ++ [s, t]) (v := v) (s := s) (by simp) (hi b)
        (by simp [hb])]
    exact layerOp_braid_of_ne x h2 hy

end KLRRelations

section Inverse

variable {I : Type u} {k : Type w} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (ν : Multiset I) (x : List I)

/-- The action of `R(ν)` on the arrows of `B` from the word `x` to the words with the letters
of `ν`: `1_i` projects to the arrows to the word of `i`, and `x_{a,i}`, `τ_{a,i}` compose with
the dot and the crossing at the position `a` of the word of `i`. -/
noncomputable def arrowsRep : KLRAlgebra Q ν →ₐ[k] Module.End k (ArrowsFrom Q ν x) :=
  KLRAlgebra.lift Q (genOp Q ν x) fun _ _ h => lift_genOp_rel x h

variable {Q ν}

/-- The idempotent `idem Q` of the sequence of a word `y` acts under `arrowsRep Q ν x` as the
projection `wordProj x` to `y`. -/
theorem arrowsRep_idem {y : List I} (h : (y : Multiset I) = ν) :
    arrowsRep Q ν x (idem Q (Seq.ofWord y h)) = wordProj x ⟨y, h⟩ := by
  rw [arrowsRep, idem, lift_mk]
  exact lift_genOp_idemF x h

/-- The element `layerKLR Q ν l` of a layer `l` acts under `arrowsRep Q ν x` as the operator
`layerOp x l`. -/
theorem arrowsRep_layerKLR (l : Layer I (HalfGen I)) :
    arrowsRep Q ν x (layerKLR Q ν l) = layerOp x l := by
  obtain ⟨u, ⟨s, (_ | t)⟩, v⟩ := l
  · by_cases h : ((u ++ s :: v : List I) : Multiset I) = ν
    · have hc := card_of_word h
      rw [layerKLR_dot h rfl ⟨u.length, by rw [hc]; simp⟩ rfl, arrowsRep, dot, lift_mk]
      exact lift_genOp_dotF x h rfl _ rfl
    · rw [layerKLR_dot_of_ne h, map_zero, layerOp_of_ne]
      simpa [HalfGen.dom] using h
  · by_cases h : ((u ++ s :: t :: v : List I) : Multiset I) = ν
    · have hc := card_of_word h
      rw [layerKLR_cross h rfl ⟨u.length, by rw [hc]; simp⟩ rfl, arrowsRep, cross, lift_mk]
      exact lift_genOp_crossF x h rfl _ rfl
    · rw [layerKLR_cross_of_ne h, map_zero, layerOp_of_ne]
      simpa [HalfGen.dom] using h

/-- The element `diagKLR Q ν m` of a span of diagrams `m` acts under `arrowsRep Q ν x` as the
operator `diagOp Q ν x m`. -/
theorem arrowsRep_diagKLR (m : PreCell k I (HalfGen I)) :
    arrowsRep Q ν x (diagKLR Q ν m) = diagOp Q ν x m := by
  induction m using FreeAlgebra.induction with
  | grade0 c =>
    rw [Algebra.algebraMap_eq_smul_one, diagKLR_smul, diagKLR_one, diagOp_smul, diagOp_one,
      map_smul, map_one]
  | grade1 l => rw [diagKLR_ι, diagOp_ι, arrowsRep_layerKLR]
  | mul m n hm hn => rw [diagKLR_mul, diagOp_mul, map_mul, hm, hn]
  | add m n hm hn => rw [diagKLR_add, diagOp_add, map_add, hm, hn]

/-- The comparison `homKLR Q ν y z` sends the class of a span of diagrams `m` from `y` to `z` to
`wordIdem Q ν z * diagKLR Q ν m`. -/
theorem homKLR_mk {y z : List I} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () y z) :
    homKLR Q ν y z (Hom₂.mk _ m hm) = wordIdem Q ν z * diagKLR Q ν m :=
  rfl

/-- The element of `R(ν)` of an arrow of `B` from the word `y` to the word `z` acts on the
arrows from `x` by the composition with it, from the arrows to `y` to the arrows to `z`. -/
theorem arrowsRep_homKLR {y z : List I} (hy : (y : Multiset I) = ν)
    (hz : (z : Multiset I) = ν) (η : HalfHom Q y z) :
    arrowsRep Q ν x (homKLR Q ν y z η) = unitOp x ⟨y, hy⟩ ⟨z, hz⟩ η := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  rw [homKLR_mk, map_mul, wordIdem_of_eq hz, arrowsRep_idem, arrowsRep_diagKLR,
    wordProj_mul_diagOp x hm hy hz, diagOp_mul_wordProj x hm hy hz hm]

/-- The comparison of the arrows of `B` between two words with the letters of `ν` with `R(ν)`
is injective. -/
theorem homKLR_injective {y z : List I} (hy : (y : Multiset I) = ν)
    (hz : (z : Multiset I) = ν) : Function.Injective (homKLR Q ν y z) := by
  classical
  intro η θ h
  have e := congrArg (fun r => arrowsRep Q ν y r
    (Pi.single (⟨y, hy⟩ : WordOf ν) (Hom₂.one _ () y) : ArrowsFrom Q ν y) ⟨z, hz⟩) h
  simp only [arrowsRep_homKLR y hy hz, unitOp_apply, Pi.single_eq_same, Hom₂.one_comp] at e
  exact e

end Inverse

section Surjective

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I}

/-- The element `homKLR Q ν y z η` is unchanged by the product with the idempotent `wordIdem Q ν z`
on the left. -/
theorem wordIdem_mul_homKLR {y z : List I} (η : HalfHom Q y z) :
    wordIdem Q ν z * homKLR Q ν y z η = homKLR Q ν y z η := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  rw [homKLR_mk, ← mul_assoc, wordIdem_mul_self]

/-- The product of the idempotents `wordIdem Q ν y` and `wordIdem Q ν z` of two different words is
zero. -/
theorem wordIdem_mul_wordIdem_of_ne {y z : List I} (h : y ≠ z) :
    wordIdem Q ν y * wordIdem Q ν z = 0 := by
  by_cases hy : (y : Multiset I) = ν
  · by_cases hz : (z : Multiset I) = ν
    · rw [wordIdem_of_eq hy, wordIdem_of_eq hz, idem_mul_idem_of_ne]
      intro e
      apply h
      have := congrArg (fun i : Seq ν => List.ofFn i.1) e
      simpa only [ofFn_ofWord] using this
    · rw [wordIdem_of_ne hz, mul_zero]
  · rw [wordIdem_of_ne hy, zero_mul]

/-- The comparison sends a composite of arrows of `B` to the product in `R(ν)`, the arrow
applied last on the left. -/
theorem homKLR_comp {y z t : List I} (η : HalfHom Q y z) (θ : HalfHom Q z t) :
    homKLR Q ν y t (Hom₂.comp η θ) = homKLR Q ν z t θ * homKLR Q ν y z η := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk θ
  have e := wordIdem_mul_diagKLR (Q := Q) (ν := ν) hn
  rw [Hom₂.comp_mk, homKLR_mk, homKLR_mk, homKLR_mk, diagKLR_mul]
  calc wordIdem Q ν t * (diagKLR Q ν n * diagKLR Q ν m) =
        wordIdem Q ν t * wordIdem Q ν t * diagKLR Q ν n * diagKLR Q ν m := by
        rw [wordIdem_mul_self, mul_assoc]
    _ = wordIdem Q ν t * (diagKLR Q ν n * wordIdem Q ν z) * diagKLR Q ν m := by
        rw [← e]
        simp only [mul_assoc]
    _ = wordIdem Q ν t * diagKLR Q ν n * (wordIdem Q ν z * diagKLR Q ν m) := by
        simp only [mul_assoc]

variable (x : List I) [Fintype (WordOf ν)]

variable (Q ν) in
/-- The sum of the comparison maps on the arrows of `B` from the word `x` to the words with
the letters of `ν`. -/
noncomputable def sumKLR : ArrowsFrom Q ν x →ₗ[k] KLRAlgebra Q ν :=
  ∑ y : WordOf ν, homKLR Q ν x y.1 ∘ₗ LinearMap.proj y

/-- The map `sumKLR Q ν x` sends a family `f` of arrows from `x` to the sum of the elements `homKLR
Q ν x y (f y)` over the words `y` with the letters of `ν`. -/
theorem sumKLR_apply (f : ArrowsFrom Q ν x) :
    sumKLR Q ν x f = ∑ y : WordOf ν, homKLR Q ν x y.1 (f y) := by
  simp [sumKLR]

/-- The product of the idempotent `wordIdem Q ν y` of a word `y` with the letters of `ν` and `sumKLR
Q ν x f` is the image under `homKLR Q ν x y` of the arrow of `f` to `y`. -/
theorem wordIdem_mul_sumKLR {y : List I} (hy : (y : Multiset I) = ν) (f : ArrowsFrom Q ν x) :
    wordIdem Q ν y * sumKLR Q ν x f = homKLR Q ν x y (f ⟨y, hy⟩) := by
  classical
  rw [sumKLR_apply, Finset.mul_sum, Finset.sum_eq_single (⟨y, hy⟩ : WordOf ν)]
  · exact wordIdem_mul_homKLR _
  · intro z _ hz
    rw [← wordIdem_mul_homKLR (f z), ← mul_assoc,
      wordIdem_mul_wordIdem_of_ne (fun e => hz (Subtype.ext e.symm)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The map `sumKLR Q ν x` sends the family that has the arrow `η` at the word `z` and zero at the
other words to `homKLR Q ν x z η`. -/
theorem sumKLR_single [DecidableEq (WordOf ν)] (z : WordOf ν) (η : HalfHom Q x z.1) :
    sumKLR Q ν x (Pi.single z η) = homKLR Q ν x z.1 η := by
  rw [sumKLR_apply, Finset.sum_eq_single z]
  · rw [Pi.single_eq_same]
  · intro y _ hy
    rw [Pi.single_eq_of_ne hy, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The map `sumKLR Q ν x` turns the operator `layerOp x l` of a layer into the multiplication by
`layerKLR Q ν l` on the left. -/
theorem sumKLR_layerOp (l : Layer I (HalfGen I)) (f : ArrowsFrom Q ν x) :
    sumKLR Q ν x (layerOp x l f) = layerKLR Q ν l * sumKLR Q ν x f := by
  classical
  by_cases h : ((l.1 ++ HalfGen.dom l.2.1 ++ l.2.2 : List I) : Multiset I) = ν
  · rw [layerOp_of_eq x l h, unitOp_apply, sumKLR_single, homKLR_comp, homKLR_mk, diagKLR_ι,
      (layerKLR_corner l).1, ← wordIdem_mul_sumKLR x h, ← mul_assoc, (layerKLR_corner l).2]
  · rw [layerOp_of_ne x l h, LinearMap.zero_apply, map_zero, ← (layerKLR_corner l).2,
      wordIdem_of_ne h, mul_zero, zero_mul]

/-- The sum of the comparison maps turns the action of `R(ν)` on the arrows of `B` into the
multiplication on the left. -/
theorem sumKLR_arrowsRep (r : KLRAlgebra Q ν) (f : ArrowsFrom Q ν x) :
    sumKLR Q ν x (arrowsRep Q ν x r f) = r * sumKLR Q ν x f := by
  classical
  obtain ⟨p, rfl⟩ := mk_surjective Q r
  induction p using FreeAlgebra.induction generalizing f with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  | grade1 g =>
    rw [arrowsRep, lift_mk, FreeAlgebra.lift_ι_apply]
    rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
    · change sumKLR Q ν x (wordProj x (seqEquivWord i) f) = idem Q i * _
      rw [wordProj, unitOp_apply, sumKLR_single, Hom₂.comp_one, ← wordIdem_ofFn i]
      exact (wordIdem_mul_sumKLR x i.coe_ofFn f).symm
    · change sumKLR Q ν x (layerOp x _ f) = dot Q a i * _
      rw [sumKLR_layerOp, layerKLR_ofFn_dot]
    · change sumKLR Q ν x (layerOp x _ f) = cross Q a i * _
      rw [sumKLR_layerOp, layerKLR_ofFn_cross]
  | mul p q hp hq => rw [map_mul, map_mul, Module.End.mul_apply, hp, hq, mul_assoc]
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, map_add, hp, hq, add_mul]

end Surjective

section Corner

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I}

/-- Every element of `1_z R(ν) 1_y` is the element of an arrow of `B` from the word `y` to the
word `z`. -/
theorem exists_homKLR_eq {y z : List I} (hy : (y : Multiset I) = ν)
    (hz : (z : Multiset I) = ν) (r : KLRAlgebra Q ν) :
    ∃ η : HalfHom Q y z, homKLR Q ν y z η = wordIdem Q ν z * r * wordIdem Q ν y := by
  classical
  have : Fintype (Seq ν) := Fintype.ofFinite _
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  refine ⟨arrowsRep Q ν y r (Pi.single (⟨y, hy⟩ : WordOf ν) (Hom₂.one _ () y)) ⟨z, hz⟩, ?_⟩
  rw [← wordIdem_mul_sumKLR y hz, sumKLR_arrowsRep, sumKLR_single, mul_assoc]
  congr 2
  exact (homKLR_mk _).trans (by rw [diagKLR_one, mul_one])

end Corner

end KacMoody

import Canon.Lemmas.FurtherTheory.InfinityCat.RationalModules
import Mathlib.Tactic.Module

/-!
# Pairs of modules over a commutative algebra over the rational numbers

Let `β : M × N ⟶ P` be a bilinear map of modules over a commutative algebra `R` over `ℚ`.  The sum
of `R`, `M`, `N` and `P` is a commutative ring in which the product of `M` and `N` is given by `β`.
Its products are the values of a functor from the pointed sets with two marked points to the
families of rational vector spaces: the value at a point is `M` if it is the first marked point
only, `N` if it is the second one only, `P` if it is both, and `R` otherwise.

So the functor restricts to the values of the modules `M`, `N` and `P` at the two points and at
their product.

## Main definitions and results

* `InfinityCat.FurtherTheory.RationalAlgebra.PairExt`: the ring.
* `InfinityCat.FurtherTheory.RationalAlgebra.pairValues`: the functor.
* `InfinityCat.FurtherTheory.RationalAlgebra.map_comp_pairValues`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FoundationalLemmas.TensorPresentable
open FoundationalLemmas.TensorPresentable.RatVect hiding index

noncomputable section

namespace InfinityCat.FurtherTheory.RationalAlgebra

/-! ### The sum of an algebra, two modules and the target of a bilinear map -/

section Ring

variable (R M N P : Type) [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] [AddCommGroup P] [Module ℚ P]

/-- The value at a point: the first module where only the first mark is, the second one where only
the second mark is, the target where both are, and the algebra at the other points. -/
def pairMember (l : Bool × Bool) : Vect :=
  match l with
  | (false, false) => ModuleCat.of ℚ R
  | (true, false) => ModuleCat.of ℚ M
  | (false, true) => ModuleCat.of ℚ N
  | (true, true) => ModuleCat.of ℚ P

variable {R M N P} [Module R M] [Module R N] [Module R P] (β : M →ₗ[R] N →ₗ[R] P)

/-- The sum of `R`, `M`, `N` and `P`, with the product given by `β : M × N ⟶ P`. -/
def PairExt (_ : M →ₗ[R] N →ₗ[R] P) : Type :=
  ∀ l, pairMember R M N P l

namespace PairExt

/-- The element with the given components. -/
def mk (r : R) (m : M) (n : N) (p : P) : PairExt β := fun l =>
  match l with
  | (false, false) => r
  | (true, false) => m
  | (false, true) => n
  | (true, true) => p

/-- Elements are given by their components. -/
theorem exists_mk (x : PairExt β) : ∃ r m n p, mk β r m n p = x :=
  ⟨x (false, false), x (true, false), x (false, true), x (true, true), funext fun l => by
    obtain ⟨_ | _, _ | _⟩ := l <;> rfl⟩

instance : AddCommGroup (PairExt β) :=
  inferInstanceAs (AddCommGroup (∀ l, pairMember R M N P l))

instance : Module ℚ (PairExt β) :=
  inferInstanceAs (Module ℚ (∀ l, pairMember R M N P l))

instance : Mul (PairExt β) :=
  ⟨fun x y =>
    let r : R := x (false, false)
    let m : M := x (true, false)
    let n : N := x (false, true)
    let p : P := x (true, true)
    let r' : R := y (false, false)
    let m' : M := y (true, false)
    let n' : N := y (false, true)
    let p' : P := y (true, true)
    mk β (r * r') (r • m' + r' • m) (r • n' + r' • n) (r • p' + r' • p + (β m n' + β m' n))⟩

instance : One (PairExt β) :=
  ⟨mk β 1 0 0 0⟩

/-- The sum of two elements. -/
theorem mk_add (r r' : R) (m m' : M) (n n' : N) (p p' : P) :
    mk β r m n p + mk β r' m' n' p' = mk β (r + r') (m + m') (n + n') (p + p') :=
  funext fun l => by obtain ⟨_ | _, _ | _⟩ := l <;> rfl

/-- The product of two elements. -/
theorem mk_mul (r r' : R) (m m' : M) (n n' : N) (p p' : P) :
    mk β r m n p * mk β r' m' n' p' = mk β (r * r') (r • m' + r' • m) (r • n' + r' • n)
      (r • p' + r' • p + (β m n' + β m' n)) :=
  rfl

/-- The product is commutative. -/
protected theorem mul_comm (x y : PairExt β) : x * y = y * x := by
  obtain ⟨r, m, n, p, rfl⟩ := exists_mk β x
  obtain ⟨r', m', n', p', rfl⟩ := exists_mk β y
  rw [mk_mul, mk_mul, mul_comm, add_comm (r • m'), add_comm (r • n'), add_comm (r • p'),
    add_comm (β m n')]

/-- The product is additive. -/
protected theorem mul_add (x y z : PairExt β) : x * (y + z) = x * y + x * z := by
  obtain ⟨r, m, n, p, rfl⟩ := exists_mk β x
  obtain ⟨r', m', n', p', rfl⟩ := exists_mk β y
  obtain ⟨r'', m'', n'', p'', rfl⟩ := exists_mk β z
  simp only [mk_mul, mk_add, map_add, LinearMap.add_apply]
  congr 1
  · exact mul_add _ _ _
  all_goals module

/-- The product is associative. -/
protected theorem mul_assoc (x y z : PairExt β) : x * y * z = x * (y * z) := by
  obtain ⟨r, m, n, p, rfl⟩ := exists_mk β x
  obtain ⟨r', m', n', p', rfl⟩ := exists_mk β y
  obtain ⟨r'', m'', n'', p'', rfl⟩ := exists_mk β z
  simp only [mk_mul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  congr 1
  · exact mul_assoc _ _ _
  all_goals module

/-- The unit of the algebra is the unit. -/
protected theorem one_mul (x : PairExt β) : 1 * x = x := by
  obtain ⟨r, m, n, p, rfl⟩ := exists_mk β x
  exact (mk_mul β _ _ _ _ _ _ _ _).trans (by simp)

instance : CommRing (PairExt β) :=
  { (inferInstance : AddCommGroup (PairExt β)) with
    mul_comm := PairExt.mul_comm β
    mul_assoc := PairExt.mul_assoc β
    one_mul := PairExt.one_mul β
    mul_one := fun x => (PairExt.mul_comm β x 1).trans (PairExt.one_mul β x)
    left_distrib := PairExt.mul_add β
    right_distrib := fun x y z => by
      rw [PairExt.mul_comm β, PairExt.mul_add, PairExt.mul_comm β z, PairExt.mul_comm β z]
    zero_mul := fun x => by
      have h := PairExt.mul_add β x 0 0
      rw [add_zero, left_eq_add] at h
      rw [PairExt.mul_comm, h]
    mul_zero := fun x => by
      have h := PairExt.mul_add β x 0 0
      rwa [add_zero, left_eq_add] at h }

section Algebra

variable [IsScalarTower ℚ R M] [IsScalarTower ℚ R N] [IsScalarTower ℚ R P]

/-- A multiple of an element is its product with the scalar in the algebra. -/
theorem smul_eq (c : ℚ) (x : PairExt β) : c • x = mk β (algebraMap ℚ R c) 0 0 0 * x := by
  obtain ⟨r, m, n, p, rfl⟩ := exists_mk β x
  refine Eq.trans (funext fun l => ?_) (mk_mul β _ _ _ _ _ _ _ _).symm
  obtain ⟨_ | _, _ | _⟩ := l
  · exact Algebra.smul_def c r
  · change c • n = algebraMap ℚ R c • n + r • (0 : N)
    rw [smul_zero, add_zero, algebraMap_smul]
  · change c • m = algebraMap ℚ R c • m + r • (0 : M)
    rw [smul_zero, add_zero, algebraMap_smul]
  · change c • p = algebraMap ℚ R c • p + r • (0 : P) + (β 0 n + β m 0)
    rw [smul_zero, add_zero, algebraMap_smul, map_zero, map_zero, LinearMap.zero_apply, add_zero,
      add_zero]

instance : Algebra ℚ (PairExt β) :=
  have h : ∀ (c : ℚ) (x y : PairExt β), c • x * y = c • (x * y) := fun c x y => by
    rw [smul_eq, smul_eq, mul_assoc]
  Algebra.ofModule h fun c x y => by rw [mul_comm x, h, mul_comm y]

end Algebra

/-- The components without the first mark. -/
def dropLeft : PairExt β →+* PairExt β where
  toFun x := mk β (x (false, false)) 0 (x (false, true)) 0
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨r, m, n, p, rfl⟩ := exists_mk β x
    obtain ⟨r', m', n', p', rfl⟩ := exists_mk β y
    exact Eq.trans (congrArg₂ (mk β (r * r') · (r • n' + r' • n) ·) (by simp) (by simp))
      (mk_mul β r r' 0 0 n n' 0 0).symm
  map_zero' := funext fun l => by obtain ⟨_ | _, _ | _⟩ := l <;> rfl
  map_add' x y := (congrArg₂ (mk β _ · _ ·) (add_zero _).symm (add_zero _).symm).trans
    (mk_add β _ _ _ _ _ _ _ _).symm

/-- The components without the second mark. -/
def dropRight : PairExt β →+* PairExt β where
  toFun x := mk β (x (false, false)) (x (true, false)) 0 0
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨r, m, n, p, rfl⟩ := exists_mk β x
    obtain ⟨r', m', n', p', rfl⟩ := exists_mk β y
    exact Eq.trans (congrArg₂ (mk β (r * r') (r • m' + r' • m) · ·) (by simp) (by simp))
      (mk_mul β r r' m m' 0 0 0 0).symm
  map_zero' := funext fun l => by obtain ⟨_ | _, _ | _⟩ := l <;> rfl
  map_add' x y := (congrArg₂ (mk β _ _ · ·) (add_zero _).symm (add_zero _).symm).trans
    (mk_add β _ _ _ _ _ _ _ _).symm

/-- The components of an element without the first mark. -/
theorem dropLeft_apply (x : PairExt β) (l : Bool × Bool) :
    dropLeft β x l = if l.1 then 0 else x l := by
  obtain ⟨_ | _, _ | _⟩ := l <;> rfl

/-- The components of an element without the second mark. -/
theorem dropRight_apply (x : PairExt β) (l : Bool × Bool) :
    dropRight β x l = if l.2 then 0 else x l := by
  obtain ⟨_ | _, _ | _⟩ := l <;> rfl

/-- The element with one component. -/
def incl (l : Bool × Bool) : pairMember R M N P l →ₗ[ℚ] PairExt β :=
  LinearMap.single ℚ (fun l => (pairMember R M N P l : Type)) l

/-- A component of an element. -/
def coeff (l : Bool × Bool) : PairExt β →ₗ[ℚ] pairMember R M N P l :=
  LinearMap.proj (φ := fun l => (pairMember R M N P l : Type)) l

/-- The component of an element with one component. -/
theorem coeff_incl (l : Bool × Bool) (v : pairMember R M N P l) : coeff β l (incl β l v) = v :=
  Pi.single_eq_same _ _

/-- A scalar in the ring. -/
theorem incl_scalar (r : R) : incl β (false, false) r = mk β r 0 0 0 :=
  funext fun l => by obtain ⟨_ | _, _ | _⟩ := l <;> rfl

/-- An element of the first module in the ring. -/
theorem incl_left (m : M) : incl β (true, false) m = mk β 0 m 0 0 :=
  funext fun l => by obtain ⟨_ | _, _ | _⟩ := l <;> rfl

/-- An element of the second module in the ring. -/
theorem incl_right (n : N) : incl β (false, true) n = mk β 0 0 n 0 :=
  funext fun l => by obtain ⟨_ | _, _ | _⟩ := l <;> rfl

/-- An element with one component, without the first mark. -/
theorem dropLeft_incl (l : Bool × Bool) (v : pairMember R M N P l) :
    dropLeft β (incl β l v) = if l.1 then 0 else incl β l v := by
  obtain ⟨_ | _, _ | _⟩ := l <;> (funext l'; obtain ⟨_ | _, _ | _⟩ := l' <;> rfl)

/-- An element with one component, without the second mark. -/
theorem dropRight_incl (l : Bool × Bool) (v : pairMember R M N P l) :
    dropRight β (incl β l v) = if l.2 then 0 else incl β l v := by
  obtain ⟨_ | _, _ | _⟩ := l <;> (funext l'; obtain ⟨_ | _, _ | _⟩ := l' <;> rfl)

/-- An element whose other components vanish. -/
theorem incl_coeff {l : Bool × Bool} {x : PairExt β} (h₁ : dropLeft β x = if l.1 then 0 else x)
    (h₂ : dropRight β x = if l.2 then 0 else x) : incl β l (coeff β l x) = x := by
  funext l'
  have h₁ := congrFun h₁ l'
  have h₂ := congrFun h₂ l'
  rw [dropLeft_apply] at h₁
  rw [dropRight_apply] at h₂
  by_cases h : l' = l
  · subst h
    exact Pi.single_eq_same _ _
  · refine (Pi.single_eq_of_ne h _).trans (Eq.symm ?_)
    obtain ⟨_ | _, _ | _⟩ := l <;> obtain ⟨_ | _, _ | _⟩ := l' <;>
      simp_all [show (0 : PairExt β) = fun _ => 0 from rfl]

end PairExt

/-! ### Points with two marks -/

/-- The marks of a point of a pointed set under a pair of points. -/
def pairMarks (x : Under (FinPtd.of.{1} 2)) (j : Fin x.right.card) : Bool × Bool :=
  (decide (x.hom (0 : Fin 2) = some j), decide (x.hom (1 : Fin 2) = some j))

/-- The images of the pair under a map. -/
theorem pair_hom {x y : Under (FinPtd.of.{1} 2)} (g : x ⟶ y) (i : Fin 2) :
    y.hom i = (x.hom i).bind g.right :=
  (congrFun (Under.w g) i).symm

/-- A product over a fibre has one component: it has a mark if and only if a factor has it. -/
theorem incl_coeff_prod_pair [IsScalarTower ℚ R M] [IsScalarTower ℚ R N] [IsScalarTower ℚ R P]
    {x y : Under (FinPtd.of.{1} 2)} (g : x ⟶ y) (k : Fin y.right.card)
    (v : ∀ i : Over g.right k, pairMember R M N P (pairMarks x i.1)) :
    PairExt.incl β (pairMarks y k) (PairExt.coeff β (pairMarks y k)
      (∏ i, PairExt.incl β (pairMarks x i.1) (v i))) =
        ∏ i, PairExt.incl β (pairMarks x i.1) (v i) := by
  have key : ∀ (d : PairExt β →+* PairExt β) (e : Bool × Bool → Bool) (a : Fin 2),
      (∀ l v, d (PairExt.incl β l v) = if e l then 0 else PairExt.incl β l v) →
      (∀ {z : Under (FinPtd.of.{1} 2)} (j : Fin z.right.card),
        e (pairMarks z j) = decide (z.hom a = some j)) →
      d (∏ i, PairExt.incl β (pairMarks x i.1) (v i)) = if e (pairMarks y k) then 0 else
        ∏ i, PairExt.incl β (pairMarks x i.1) (v i) := by
    intro d e a hd he
    rw [map_prod]
    split_ifs with h
    · obtain ⟨i, hi, hk⟩ := Option.bind_eq_some_iff.1
        ((pair_hom g a).symm.trans (of_decide_eq_true ((he k).symm.trans h)))
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hk⟩ : Over g.right k))
        ((hd _ _).trans (if_pos ((he i).trans (decide_eq_true hi))))
    · refine Finset.prod_congr rfl fun i _ => (hd _ _).trans (if_neg fun hi => h ?_)
      refine (he k).trans (decide_eq_true ?_)
      rw [pair_hom g, of_decide_eq_true ((he i.1).symm.trans hi)]
      exact i.2
  exact PairExt.incl_coeff β (key _ Prod.fst 0 (PairExt.dropLeft_incl β) fun _ => rfl)
    (key _ Prod.snd 1 (PairExt.dropRight_incl β) fun _ => rfl)

/-- The products over the fibres of a pointed map. -/
def pairProduct [IsScalarTower ℚ R M] [IsScalarTower ℚ R N] [IsScalarTower ℚ R P] {m n : ℕ}
    (α : Fin m → Option (Fin n)) (b : Fin m → Bool × Bool) (c : Fin n → Bool × Bool) (k : Fin n) :
    MultilinearMap ℚ (fun i : Over α k => pairMember R M N P (b i.1)) (pairMember R M N P (c k)) :=
  (PairExt.coeff β (c k)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebra ℚ (Over α k) (PairExt β)).compLinearMap
      fun i => PairExt.incl β (b i.1))

/-- The values of a pair of modules at the pointed sets under a pair of points. -/
def pairValues [IsScalarTower ℚ R M] [IsScalarTower ℚ R N] [IsScalarTower ℚ R P] :
    Under (FinPtd.of.{1} 2) ⥤ RatVect.Fam where
  obj x := ⟨x.right.card, fun j => pairMember R M N P (pairMarks x j)⟩
  map {x y} g := ⟨g.right, pairProduct β g.right (pairMarks x) (pairMarks y)⟩
  map_id x := RatVect.hom_ext rfl fun j _ =>
    (congrArg (PairExt.coeff β (pairMarks x j)) (Finset.prod_eq_single (⟨j, rfl⟩ : Over some j)
      (fun i _ h => absurd (Subtype.ext (Option.some.inj i.2)) h)
      fun h => absurd (Finset.mem_univ _) h)).trans (PairExt.coeff_incl β _ _)
  map_comp {x _ z} f g := RatVect.hom_ext rfl fun k v =>
    congrArg (PairExt.coeff β (pairMarks z k)) ((prod_comp f.right g.right k
      fun i => PairExt.incl β (pairMarks x i.1) (v i)).trans
        (Finset.prod_congr rfl fun j _ => (incl_coeff_prod_pair β f j.1 _).symm))

/-! ### The values at one point -/

attribute [local instance] opModule

/-- The opposite action is the action. -/
local instance (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] : IsCentralScalar R V :=
  ⟨fun _ _ => rfl⟩

/-- Maps of a module to the two modules and to the target, as a map of rings. -/
def PairExt.embed {V : Type} [AddCommGroup V] [Module R V] (m : V →ₗ[R] M) (n : V →ₗ[R] N)
    (p : V →ₗ[R] P) (h : ∀ v w, β (m v) (n w) = 0) : TrivSqZeroExt R V →+* PairExt β where
  toFun t := mk β t.fst (m t.snd) (n t.snd) (p t.snd)
  map_one' := by
    change mk β 1 (m 0) (n 0) (p 0) = mk β 1 0 0 0
    rw [map_zero, map_zero, map_zero]
  map_mul' s t := by
    change mk β (s.fst * t.fst) (m (s.fst • t.snd + t.fst • s.snd))
      (n (s.fst • t.snd + t.fst • s.snd)) (p (s.fst • t.snd + t.fst • s.snd)) = _
    rw [mk_mul, h, h, add_zero, add_zero]
    simp only [map_add, map_smul]
  map_zero' := by
    change mk β 0 (m 0) (n 0) (p 0) = 0
    rw [map_zero, map_zero, map_zero]
    exact funext fun l => by obtain ⟨_ | _, _ | _⟩ := l <;> rfl
  map_add' s t := by
    change mk β (s.fst + t.fst) (m (s.snd + t.snd)) (n (s.snd + t.snd)) (p (s.snd + t.snd)) = _
    rw [mk_add, map_add, map_add, map_add]

/-- Morphisms of families with equal members, the same map of index sets and the same values. -/
theorem heq_hom {a b : ℕ} {X X' : Fin a → Vect} {Y Y' : Fin b → Vect} (hX : X = X') (hY : Y = Y')
    {α : Fin a → Option (Fin b)} {f : ∀ k, MultilinearMap ℚ (fun i : Over α k => X i.1) (Y k)}
    {f' : ∀ k, MultilinearMap ℚ (fun i : Over α k => X' i.1) (Y' k)}
    (h : ∀ k v v', (∀ i, HEq (v i) (v' i)) → HEq (f k v) (f' k v')) :
    HEq (⟨α, f⟩ : (⟨a, X⟩ : RatVect.Fam) ⟶ ⟨b, Y⟩)
      (⟨α, f'⟩ : (⟨a, X'⟩ : RatVect.Fam) ⟶ ⟨b, Y'⟩) := by
  subst hX hY
  exact heq_of_eq (RatVect.hom_ext rfl fun k v => eq_of_heq (h k v v fun _ => HEq.rfl))

variable [IsScalarTower ℚ R M] [IsScalarTower ℚ R N] [IsScalarTower ℚ R P]

/-- **The values of a pair at one point.** -/
theorem map_comp_pairValues {V : Type} [AddCommGroup V] [Module ℚ V] [Module R V]
    [IsScalarTower ℚ R V] (f : FinPtd.of.{1} 2 ⟶ FinPtd.of 1) (φ : Bool → Bool × Bool)
    (e : TrivSqZeroExt R V →+* PairExt β)
    (hf : ∀ (x : MarkedPointed.{1}) (j : Fin x.right.card),
      pairMarks ((Under.map f).obj x) j = φ (marks x j))
    (hφ : ∀ b, pairMember R M N P (φ b) = member R V b)
    (he : ∀ b v v', HEq v v' → PairExt.incl β (φ b) v = e (incl R V b v'))
    (he' : ∀ b t, HEq (PairExt.coeff β (φ b) (e t)) (coeff R V b t)) :
    Under.map f ⋙ pairValues β = values R V := by
  have key : ∀ {a b : ℕ} (α : Fin a → Option (Fin b)) {l : Fin a → Bool × Bool}
      {l' : Fin b → Bool × Bool} (d : Fin a → Bool) (d' : Fin b → Bool), (l = fun i => φ (d i)) →
      (l' = fun i => φ (d' i)) → HEq
        (⟨α, pairProduct β α l l'⟩ : (⟨a, fun i => pairMember R M N P (l i)⟩ : RatVect.Fam) ⟶
          ⟨b, fun i => pairMember R M N P (l' i)⟩)
        (⟨α, product R V α d d'⟩ : (⟨a, fun i => member R V (d i)⟩ : RatVect.Fam) ⟶
          ⟨b, fun i => member R V (d' i)⟩) := by
    rintro a b α _ _ d d' rfl rfl
    refine heq_hom (funext fun i => hφ _) (funext fun i => hφ _) fun k v v' hv => ?_
    have h : ∏ i, PairExt.incl β (φ (d i.1)) (v i) = e (∏ i, incl R V (d i.1) (v' i)) :=
      (Finset.prod_congr rfl fun i _ => he _ _ _ (hv i)).trans (map_prod e _ _).symm
    exact (heq_of_eq (congrArg (PairExt.coeff β (φ (d' k))) h)).trans (he' _ _)
  exact CategoryTheory.Functor.hext
    (fun x => congrArg (fun X => (⟨x.right.card, X⟩ : RatVect.Fam))
      (funext fun j => (congrArg (pairMember R M N P) (hf x j)).trans (hφ _)))
    fun x y g => key g.right (marks x) (marks y) (funext (hf x)) (funext (hf y))

/-- The values at the first point are those of the first module. -/
theorem rho_zero_comp_pairValues :
    Under.map (FinPtd.rho.{1} 2 0) ⋙ pairValues β = values R M := by
  refine map_comp_pairValues β _ (fun b => (b, false))
    (PairExt.embed β LinearMap.id 0 0 fun _ _ => map_zero _)
    (fun x j => Prod.ext rfl rfl) (fun b => ?_) (fun b v v' h => ?_)
    fun b t => ?_
  · cases b <;> rfl
  · cases b <;> obtain rfl := eq_of_heq h <;> funext l <;> obtain ⟨_ | _, _ | _⟩ := l <;> rfl
  · cases b <;> rfl

/-- The values at the second point are those of the second module. -/
theorem rho_one_comp_pairValues :
    Under.map (FinPtd.rho.{1} 2 1) ⋙ pairValues β = values R N := by
  refine map_comp_pairValues β _ (fun b => (false, b))
    (PairExt.embed β 0 LinearMap.id 0 fun _ _ => LinearMap.congr_fun (map_zero β) _)
    (fun x j => Prod.ext rfl rfl) (fun b => ?_) (fun b v v' h => ?_)
    fun b t => ?_
  · cases b <;> rfl
  · cases b <;> obtain rfl := eq_of_heq h <;> funext l <;> obtain ⟨_ | _, _ | _⟩ := l <;> rfl
  · cases b <;> rfl

/-- The values at the product of the points are those of the target. -/
theorem fold_comp_pairValues :
    Under.map (FinPtd.fold.{1} 2) ⋙ pairValues β = values R P := by
  refine map_comp_pairValues β _ (fun b => (b, b))
    (PairExt.embed β 0 0 LinearMap.id fun _ _ => map_zero _)
    (fun x j => Prod.ext rfl rfl) (fun b => ?_) (fun b v v' h => ?_)
    fun b t => ?_
  · cases b <;> rfl
  · cases b <;> obtain rfl := eq_of_heq h <;> funext l <;> obtain ⟨_ | _, _ | _⟩ := l <;> rfl
  · cases b <;> rfl

/-- The only preimage of a point has the marks of the point. -/
theorem pairMarks_eq {x y : Under (FinPtd.of.{1} 2)} (g : x ⟶ y) {i : Fin x.right.card}
    {j : Fin y.right.card} (hi : g.right i = some j)
    (hu : ∀ i', g.right i' = some j → i' = i) : pairMarks x i = pairMarks y j :=
  have h (a : Fin 2) :=
    marks_eq ((Under.map (show FinPtd.of.{1} 1 ⟶ FinPtd.of 2 from fun _ => some a)).map g) hi hu
  Prod.ext (h 0) (h 1)

/-- The values of a pair carry inert maps to coCartesian edges. -/
theorem isCoCartesianEdge_pairValues (e : (nerve (Under (FinPtd.of.{1} 2))) _⦋1⦌)
    (he : NFin.IsInertEdge ((nerveMap (Under.forget _)).app _ e)) :
    IsCoCartesianEdge proj ((nerveMap (pairValues β)).app (op ⦋1⦌) e) := by
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge proj) (nerveMap_app_mk₁ _ g)).mpr
    (isCoCartesianEdge_of_universal _ fun (j : Fin y.right.card) => ?_)
  obtain ⟨i, hi, hu⟩ := he j
  have h : ∀ i' : Over g.right j, i' = ⟨i, hi⟩ := fun i' => Subtype.ext (hu _ i'.2)
  have e : ((pairValues β).map g).map j = ofUnique ⟨i, hi⟩ h
      ((PairExt.coeff β (pairMarks y j)).comp (PairExt.incl β (pairMarks x i))) :=
    MultilinearMap.ext fun v => congrArg (PairExt.coeff β (pairMarks y j))
      (Finset.prod_eq_single (M := PairExt β) (⟨i, hi⟩ : Over g.right j)
        (fun i' _ h' => absurd (h i') h') fun h => absurd (Finset.mem_univ _) h)
  have key : ∀ {b c}, b = c →
      Function.Bijective ((PairExt.coeff β c).comp (PairExt.incl β b)) := by
    rintro b _ rfl
    exact Function.bijective_iff_has_inverse.2
      ⟨id, PairExt.coeff_incl β b, PairExt.coeff_incl β b⟩
  exact e ▸ bijective_lift_ofUnique _ h (key (pairMarks_eq g hi hu))

/-- The values of a pair at null maps are those of the algebra. -/
theorem pairValues_null {d : SimplexCategoryᵒᵖ} (y : (nerve (Under (FinPtd.of.{1} 2))).obj d)
    (hy : ∀ i, FinPtd.IsNull ((y : ComposableArrows (Under (FinPtd.of.{1} 2)) _).obj i).hom) :
    (nerveMap (pairValues β)).app d y = (algebraSection proj (algebra R)).app d
      ((nerveMap (Under.forget _)).app d y) := by
  have hm : ∀ {x : Under (FinPtd.of.{1} 2)}, FinPtd.IsNull x.hom →
      pairMarks x = fun _ => (false, false) := fun h => funext fun _ =>
    Prod.ext (decide_eq_false fun e => Option.some_ne_none _ (e.symm.trans (h (0 : Fin 2))))
      (decide_eq_false fun e => Option.some_ne_none _ (e.symm.trans (h (1 : Fin 2))))
  have key : ∀ {m n : ℕ} (α : Fin m → Option (Fin n)) {b c}, b = (fun _ => (false, false)) →
      c = (fun _ => (false, false)) → HEq (⟨α, pairProduct β α b c⟩ :
        (⟨m, fun i => pairMember R M N P (b i)⟩ : RatVect.Fam) ⟶
          ⟨n, fun j => pairMember R M N P (c j)⟩)
        (⟨α, fun j => MultilinearMap.mkPiAlgebra ℚ (Over α j) R⟩ : power R m ⟶ power R n) := by
    rintro m n α _ _ rfl rfl
    refine heq_of_eq (RatVect.hom_ext rfl fun k v => ?_)
    let e : R →+* PairExt β := (PairExt.embed β (0 : M →ₗ[R] M) 0 0 fun _ _ => map_zero _).comp
      (TrivSqZeroExt.inlHom R M)
    have h : ∏ i, PairExt.incl β (false, false) (v i) = e (∏ i, (v i : R)) :=
      (Finset.prod_congr rfl fun i _ => by
        funext l
        obtain ⟨_ | _, _ | _⟩ := l <;> rfl).trans (map_prod e _ _).symm
    exact congrArg (PairExt.coeff β (false, false)) h
  rw [show algebraSection proj (algebra R) = nerveMap (powers R) from
    (homVertexEquiv _ _).symm_apply_apply _]
  exact CategoryTheory.Functor.hext
    (fun i => congrArg (fun b => (⟨_, fun j => pairMember R M N P (b j)⟩ : RatVect.Fam))
      (hm (hy i)))
    fun i j g => key _ (hm (hy i)) (hm (hy j))

end Ring

end InfinityCat.FurtherTheory.RationalAlgebra

import Canon.FieldTheory.BVBFV.OddSymplectic
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# Formal functions on a product of graded spaces

The formal functions on the product of two graded spaces are those on the graded space whose part in
degree `g` is the product of their parts in degree `g`.

## Main results

* `FurtherNotions.OddSymplectic.bijOn_map_ofFactor`: restriction to the vectors of the two factors is a
  bijection.
-/

noncomputable section

open BVBFV

universe u w

namespace FurtherNotions.OddSymplectic

variable {V V' : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)] {R : Type w} [CommRing R] [Algebra ℝ R]

variable (V V') in
/-- The vectors of the two factors as vectors with one component zero. -/
def ofFactors : GradedMap ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V'))
    (GradedSpace.ofDegrees fun g => V g × V' g) 0 where
  components
    | Sum.inl g => [⟨g, LinearMap.inl ℝ (V g.down) (V' g.down)⟩]
    | Sum.inr g => [⟨g, LinearMap.inr ℝ (V g.down) (V' g.down)⟩]
  degree_eq
    | Sum.inl _, _, hc => by obtain rfl := List.mem_singleton.1 hc; exact (add_zero _).symm
    | Sum.inr _, _, hc => by obtain rfl := List.mem_singleton.1 hc; exact (add_zero _).symm

variable (V V') in
/-- The two components of a vector. -/
def toFactors : GradedMap (GradedSpace.ofDegrees fun g => V g × V' g)
    ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V')) 0 where
  components g := [⟨Sum.inl g, LinearMap.fst ℝ (V g.down) (V' g.down)⟩,
    ⟨Sum.inr g, LinearMap.snd ℝ (V g.down) (V' g.down)⟩]
  degree_eq g c hc := by
    obtain rfl | hc := List.mem_cons.1 hc
    · exact (add_zero _).symm
    · obtain rfl := List.mem_singleton.1 hc; exact (add_zero _).symm

omit [Algebra ℝ R] in
/-- A vector of a factor goes to that vector with the other component zero. -/
theorem insertion_comap_ofFactors (f : List (GradedSpace.ofDegrees fun g => V g × V' g).Point → R)
    (x : ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V')).Point) :
    ∃ y, (ofFactors V V').apply x = [y] ∧
      insertion x (comap (ofFactors V V') f) = comap (ofFactors V V') (insertion y f) := by
  obtain ⟨y, hy⟩ : ∃ y, (ofFactors V V').apply x = [y] := by
    obtain ⟨g | g, v⟩ := x <;> exact ⟨_, rfl⟩
  refine ⟨y, hy, funext fun l => ?_⟩
  rw [insertion, comap_cons, hy, List.map_singleton, List.sum_singleton]

variable (V V') in
/-- A vector of a factor as a vector of the product in its degree. -/
def ofFactor : ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V')).Point →
    (GradedSpace.ofDegrees fun g => V g × V' g).Point
  | ⟨Sum.inl g, v⟩ => ⟨g, ((v, 0) : V g.down × V' g.down)⟩
  | ⟨Sum.inr g, v⟩ => ⟨g, ((0, v) : V g.down × V' g.down)⟩

omit [Algebra ℝ R] in
/-- Composition with the inclusions of the factors is restriction to their vectors. -/
theorem comap_ofFactors (f : List (GradedSpace.ofDegrees fun g => V g × V' g).Point → R) :
    comap (ofFactors V V') f = fun l => f (l.map (ofFactor V V')) := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    obtain ⟨g | g, v⟩ := x <;>
    · rw [comap_cons]
      simp only [ih]
      exact (List.sum_singleton).trans rfl

/-- Composition with the inclusions of the factors is a bijection on formal functions. -/
theorem bijOn_comap_ofFactors : Set.BijOn (comap (R := R) (ofFactors V V'))
    (formalFunctionals (GradedSpace.ofDegrees fun g => V g × V' g) R)
    (formalFunctionals ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V')) R) := by
  refine Set.InvOn.bijOn (f' := comap (toFactors V V')) ⟨fun f hf => ?_, fun f hf => ?_⟩
    (fun f hf => comap_mem _ hf) fun f hf => comap_mem _ hf
  · funext l
    induction l generalizing f with
    | nil => simp
    | cons x l ih =>
      obtain ⟨g, v, v'⟩ := x
      have h : ∀ y, comap (toFactors V V') (insertion y (comap (ofFactors V V') f)) l =
          (((ofFactors V V').apply y).map fun z => f (z :: l)).sum := fun y => by
        obtain ⟨z, hz, h⟩ := insertion_comap_ofFactors f y
        rw [h, ih _ (insertion_mem hf z), hz, List.map_singleton, List.sum_singleton, insertion]
      have e : ((v, 0) + (0, v') : V g.down × V' g.down) = (v, v') := by simp
      refine Eq.trans ?_ ((hf.1 [] l g (v, 0) (0, v')).symm.trans
        (congrArg (fun z : V g.down × V' g.down => f (⟨g, z⟩ :: l)) e))
      rw [comap_cons]
      simp only [h]
      simp only [toFactors, ofFactors, GradedMap.apply, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rfl
  · funext l
    induction l generalizing f with
    | nil => simp
    | cons x l ih =>
      have h0 : ∀ i, insertion ⟨i, 0⟩ f = 0 := fun i => funext fun l => by
        have := hf.2.1 [] l i 0 0
        rw [zero_smul, zero_smul] at this
        exact this
      obtain ⟨y, hy, -⟩ := insertion_comap_ofFactors (R := R) 0 x
      rw [comap_cons, hy, List.map_singleton, List.sum_singleton]
      have h : insertion y (comap (toFactors V V') f) = comap (toFactors V V') (insertion x f) := by
        funext l
        rw [insertion, comap_cons]
        have hz : ∀ i, comap (toFactors V V') (insertion ⟨i, 0⟩ f) l = 0 := fun i => by
          rw [h0, ← zero_smul R 0, comap_smul, zero_smul, Pi.zero_apply]
        obtain ⟨g | g, v⟩ := x
        · obtain rfl := List.singleton_injective hy
          refine Eq.trans ?_ (add_zero _)
          refine Eq.trans ?_ (congrArg (_ + ·) (hz (Sum.inr g)))
          simp only [toFactors, GradedMap.apply, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          rfl
        · obtain rfl := List.singleton_injective hy
          refine Eq.trans ?_ (zero_add _)
          refine Eq.trans ?_ (congrArg (· + _) (hz (Sum.inl g)))
          simp only [toFactors, GradedMap.apply, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          rfl
      rw [h, ih _ (insertion_mem hf x), insertion]

/-- **The product is the sum in every degree**: restriction to the vectors of the factors is a
bijection from the formal functions on the graded space with parts `V g × V' g` to those on the
product. -/
theorem bijOn_map_ofFactor : Set.BijOn
    (fun (f : List (GradedSpace.ofDegrees fun g => V g × V' g).Point → R)
      (l : List ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V')).Point) =>
      f (l.map (ofFactor V V')))
    (formalFunctionals (GradedSpace.ofDegrees fun g => V g × V' g) R)
    (formalFunctionals ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V')) R) :=
  (bijOn_comap_ofFactors (V := V) (V' := V') (R := R)).congr fun f _ => comap_ofFactors f

end FurtherNotions.OddSymplectic

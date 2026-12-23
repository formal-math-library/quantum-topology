import Canon.Lemmas.RingTheory.Nilpotent.ExpBijective
import Canon.Lemmas.RingTheory.Nilpotent.SemilinearLines
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The cocycle of the lifts of a line

Let a diagram of `ℚ`-algebras carry invertible modules and along every arrow a semilinear map
whose image generates, composing up to nilpotents: lifts of a line on the reduced algebras.  The
logarithms of the units comparing a composite with the map of the composite arrow are a two-cocycle
with values in the algebras.  Lifts of isomorphic lines give cohomologous cocycles and the tensor
product of lifts adds them.

## Main definitions

* `RankOne.SemilinearLines`, with `RankOne.SemilinearLines.IsLift`, `RankOne.SemilinearLines.comap`
  and `RankOne.SemilinearLines.tensor`;
* `RankOne.SemilinearLines.cocycle`.

## Main results

* `RankOne.SemilinearLines.cocycle_identity`: it is a cocycle;
* `RankOne.SemilinearLines.exists_coboundary`: isomorphic lines;
* `RankOne.SemilinearLines.cocycle_tensor`: tensor products.
-/

universe w v u

open CategoryTheory IsNilpotent TensorProduct

noncomputable section

namespace RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type w} [Category.{v} I]

/-- The rational structure of an algebra over a `ℚ`-algebra. -/
@[implicit_reducible]
def ratAlgebra (A : CommAlgCat.{u} k) : Algebra ℚ A :=
  Algebra.compHom A (algebraMap ℚ k)

attribute [local instance] ratAlgebra

variable (B : I ⥤ CommAlgCat.{u} k)

/-- Invertible modules on a diagram of algebras with generating semilinear maps. -/
structure SemilinearLines where
  /-- The module at an index. -/
  line : ∀ x, ModuleCat.{u} (B.obj x)
  /-- It is invertible. -/
  invertible : ∀ x, Module.Invertible (B.obj x) (line x)
  /-- The map along an arrow. -/
  map : ∀ {x y : I} (f : x ⟶ y), line x →ₛₗ[(B.map f).hom.toRingHom] line y
  /-- Its image generates. -/
  span_map : ∀ {x y : I} (f : x ⟶ y), Submodule.span (B.obj y) (Set.range (map f)) = ⊤

attribute [local instance] SemilinearLines.invertible

variable {B}

namespace SemilinearLines

/-- Congruence modulo nilpotents of elements of the line. -/
def Congr (L : SemilinearLines B) {x : I} (m m' : L.line x) : Prop :=
  m - m' ∈ nilradical (B.obj x) • (⊤ : Submodule (B.obj x) (L.line x))

/-- The maps compose up to nilpotents. -/
def IsLift (L : SemilinearLines B) : Prop :=
  ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z) (m : L.line x),
    L.Congr (L.map g (L.map f m)) (L.map (f ≫ g) m)

variable (L : SemilinearLines B)

omit [Algebra ℚ k] in
/-- The image of a composite generates. -/
theorem span_map_map {x y z : I} (f : x ⟶ y) (g : y ⟶ z) :
    Submodule.span (B.obj z) (Set.range fun m => L.map g (L.map f m)) = ⊤ := by
  refine eq_top_iff.2 ((L.span_map g).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨n, rfl⟩
  have hn : n ∈ Submodule.span (B.obj y) (Set.range (L.map f)) := L.span_map f ▸ Submodule.mem_top
  induction hn using Submodule.span_induction with
  | mem n hn =>
    obtain ⟨m, rfl⟩ := hn
    exact Submodule.subset_span ⟨m, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ hb

/-- An exponential scalar is unique. -/
theorem exp_smul_inj {x y : I} (f : x ⟶ y) {a b : B.obj y} (ha : IsNilpotent a)
    (hb : IsNilpotent b) (h : ∀ m, exp a • L.map f m = exp b • L.map f m) : a = b :=
  exp_injOn ha hb (Module.Invertible.eq_of_smul_eq (L.span_map f) h)

/-- Semilinear maps congruent modulo nilpotents differ by an exponential. -/
theorem exists_exp_smul {x y : I} (f : x ⟶ y) (g : L.line x →ₛₗ[(B.map f).hom.toRingHom] L.line y)
    (hg : Submodule.span (B.obj y) (Set.range g) = ⊤) (h : ∀ m, L.Congr (g m) (L.map f m)) :
    ∃ a : B.obj y, IsNilpotent a ∧ ∀ m, g m = exp a • L.map f m := by
  obtain ⟨u, hu⟩ := Module.Invertible.exists_unit_smul_eq (L.span_map f) hg
  have hn : IsNilpotent ((u : B.obj y) - 1) := mem_nilradical.1
    (Module.Invertible.sub_one_mem_of_smul_sub_mem (L.span_map f) fun m => hu m ▸ h m)
  obtain ⟨a, ha, he⟩ := exists_exp_eq hn
  exact ⟨a, ha, fun m => by rw [hu m, he]⟩

variable {L} (hL : L.IsLift)

include hL in
theorem exists_cocycle {x y z : I} (f : x ⟶ y) (g : y ⟶ z) :
    ∃ a : B.obj z, IsNilpotent a ∧ ∀ m, L.map g (L.map f m) = exp a • L.map (f ≫ g) m := by
  refine L.exists_exp_smul (f ≫ g)
    { toFun := fun m => L.map g (L.map f m)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a m => by
        rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
        exact congrArg (· • _) (ConcreteCategory.congr_hom (B.map_comp f g) a).symm }
    (L.span_map_map f g) fun m => hL f g m

/-- **The cocycle of the lifts of a line.** -/
def cocycle {x y z : I} (f : x ⟶ y) (g : y ⟶ z) : B.obj z :=
  (exists_cocycle hL f g).choose

theorem isNilpotent_cocycle {x y z : I} (f : x ⟶ y) (g : y ⟶ z) :
    IsNilpotent (cocycle hL f g) :=
  (exists_cocycle hL f g).choose_spec.1

/-- The composite of two maps. -/
theorem map_map {x y z : I} (f : x ⟶ y) (g : y ⟶ z) (m : L.line x) :
    L.map g (L.map f m) = exp (cocycle hL f g) • L.map (f ≫ g) m :=
  (exists_cocycle hL f g).choose_spec.2 m

/-- The cocycle is determined by the composites. -/
theorem cocycle_eq {x y z : I} (f : x ⟶ y) (g : y ⟶ z) {a : B.obj z} (ha : IsNilpotent a)
    (h : ∀ m, L.map g (L.map f m) = exp a • L.map (f ≫ g) m) : cocycle hL f g = a :=
  L.exp_smul_inj (f ≫ g) (isNilpotent_cocycle hL f g) ha fun m => (map_map hL f g m).symm.trans (h m)

/-- The exponential of a sum. -/
theorem exp_add_smul {x : I} {a b : B.obj x} (ha : IsNilpotent a) (hb : IsNilpotent b)
    (m : L.line x) : exp (a + b) • m = exp a • exp b • m := by
  rw [exp_add_of_commute (Commute.all a b) ha hb, mul_smul]

/-- Semilinear maps move exponentials. -/
theorem map_exp_smul {x y : I} (f : x ⟶ y) {a : B.obj x} (ha : IsNilpotent a) (m : L.line x) :
    L.map f (exp a • m) = exp ((B.map f).hom a) • L.map f m :=
  (LinearMap.map_smulₛₗ _ _ _).trans
    (congrArg (· • L.map f m) (IsNilpotent.map_exp ha (B.map f).hom.toRingHom))

/-- **The cocycle identity.** -/
theorem cocycle_identity {x y z w : I} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) :
    (B.map h).hom (cocycle hL f g) - cocycle hL f (g ≫ h) + cocycle hL (f ≫ g) h -
      cocycle hL g h = 0 := by
  have n := fun {a b c : I} (p : a ⟶ b) (q : b ⟶ c) => isNilpotent_cocycle hL p q
  have n₁ : IsNilpotent ((B.map h).hom (cocycle hL f g)) := (n f g).map (B.map h).hom
  have key : (B.map h).hom (cocycle hL f g) + cocycle hL (f ≫ g) h =
      cocycle hL g h + cocycle hL f (g ≫ h) := by
    refine L.exp_smul_inj ((f ≫ g) ≫ h) ((Commute.all _ _).isNilpotent_add n₁ (n _ h))
      ((Commute.all _ _).isNilpotent_add (n g h) (n f _)) fun m => ?_
    rw [exp_add_smul n₁ (n _ h), exp_add_smul (n g h) (n f _), ← map_map hL (f ≫ g) h m,
      ← map_exp_smul h (n f g), ← map_map hL f g m, map_map hL g h, Category.assoc f g h,
      ← map_map hL f (g ≫ h) m]
  linear_combination key

variable {L' : SemilinearLines B} (hL' : L'.IsLift)

include hL' in
/-- **Lifts of isomorphic lines give cohomologous cocycles**: isomorphisms at the indices that
commute with the maps up to nilpotents. -/
theorem exists_coboundary (φ : ∀ x, L.line x ≃ₗ[B.obj x] L'.line x)
    (hφ : ∀ {x y : I} (f : x ⟶ y) (m : L.line x),
      L'.Congr (φ y (L.map f m)) (L'.map f (φ x m))) :
    ∃ a : ∀ ⦃x y : I⦄, (x ⟶ y) → B.obj y, (∀ ⦃x y : I⦄ (f : x ⟶ y), IsNilpotent (a f)) ∧
      ∀ ⦃x y z : I⦄ (f : x ⟶ y) (g : y ⟶ z),
        cocycle hL f g = cocycle hL' f g + ((B.map g).hom (a f) - a (f ≫ g) + a g) := by
  have h : ∀ {x y : I} (f : x ⟶ y), ∃ a : B.obj y, IsNilpotent a ∧
      ∀ m, φ y (L.map f m) = exp a • L'.map f (φ x m) := by
    intro x y f
    obtain ⟨a, ha, he⟩ := L'.exists_exp_smul f
      { toFun := fun m => φ y (L.map f ((φ x).symm m))
        map_add' := fun a b => by rw [map_add, map_add, map_add]
        map_smul' := fun a m => by rw [map_smul, LinearMap.map_smulₛₗ, map_smul] }
      (by
        refine eq_top_iff.2 fun n _ => ?_
        have hn : (φ y).symm n ∈ Submodule.span (B.obj y) (Set.range (L.map f)) :=
          L.span_map f ▸ Submodule.mem_top
        have := Submodule.mem_map_of_mem (f := (φ y).toLinearMap) hn
        rw [Submodule.map_span, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
        refine Submodule.span_mono ?_ this
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
        exact ⟨φ x m, congrArg (fun p => φ y (L.map f p)) ((φ x).symm_apply_apply m)⟩)
      fun m => by
        change L'.Congr (φ y (L.map f ((φ x).symm m))) _
        simpa only [LinearEquiv.apply_symm_apply] using hφ f ((φ x).symm m)
    refine ⟨a, ha, fun m => ?_⟩
    have e : φ y (L.map f ((φ x).symm (φ x m))) = exp a • L'.map f (φ x m) := he (φ x m)
    rwa [LinearEquiv.symm_apply_apply] at e
  choose a ha he using @h
  refine ⟨fun _ _ f => a f, fun _ _ f => ha f, fun x y z f g => ?_⟩
  have n₁ : IsNilpotent ((B.map g).hom (a f)) := (ha f).map (B.map g).hom
  have nc := isNilpotent_cocycle hL f g
  have nc' := isNilpotent_cocycle hL' f g
  have key : cocycle hL f g + a (f ≫ g) = (B.map g).hom (a f) + a g + cocycle hL' f g := by
    have ns := (Commute.all _ _).isNilpotent_add n₁ (ha g)
    refine L'.exp_smul_inj (f ≫ g) ((Commute.all _ _).isNilpotent_add nc (ha _))
      ((Commute.all _ _).isNilpotent_add ns nc') fun n => ?_
    obtain ⟨m, rfl⟩ := (φ x).surjective n
    rw [exp_add_smul nc (ha _), exp_add_smul ns nc', ← he (f ≫ g) m,
      ← map_smul (φ z), ← map_map hL f g m, he g (L.map f m), he f m, map_exp_smul g (ha f),
      exp_add_smul n₁ (ha g), ← map_map hL' f g, smul_comm (exp ((B.map g).hom (a f)))]
  linear_combination key

/-- The lines pulled back along a functor. -/
def comap (L : SemilinearLines B) {J : Type*} [Category J] (F : J ⥤ I) :
    SemilinearLines (F ⋙ B) where
  line x := L.line (F.obj x)
  invertible x := L.invertible (F.obj x)
  map f := L.map (F.map f)
  span_map f := L.span_map (F.map f)

include hL in
omit [Algebra ℚ k] hL' in
/-- Lifts pull back to lifts. -/
theorem IsLift.comap {J : Type*} [Category J] (F : J ⥤ I) : (L.comap F).IsLift :=
  fun {x y z} f g m => by
    change L.Congr (L.map (F.map g) (L.map (F.map f) m)) (L.map (F.map (f ≫ g)) m)
    rw [F.map_comp]
    exact hL _ _ m

omit hL' in
/-- The cocycle pulls back. -/
theorem cocycle_comap {J : Type*} [Category J] (F : J ⥤ I) {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
    cocycle (IsLift.comap hL F) f g = cocycle hL (F.map f) (F.map g) :=
  cocycle_eq (IsLift.comap hL F) f g (isNilpotent_cocycle hL (F.map f) (F.map g)) fun m => by
    change L.map (F.map g) (L.map (F.map f) m) =
      exp (cocycle hL (F.map f) (F.map g)) • L.map (F.map (f ≫ g)) m
    rw [F.map_comp]
    exact map_map hL (F.map f) (F.map g) m

/-- The tensor product of lines. -/
def tensor (L L' : SemilinearLines B) : SemilinearLines B where
  line x := ModuleCat.of (B.obj x) (L.line x ⊗[B.obj x] L'.line x)
  invertible x := inferInstanceAs (Module.Invertible (B.obj x) (L.line x ⊗[B.obj x] L'.line x))
  map f := TensorProduct.map (L.map f) (L'.map f)
  span_map {x y} f := by
    refine eq_top_iff.2 ((TensorProduct.span_tmul_eq_top (B.obj y) _ _).ge.trans
      (Submodule.span_le.2 ?_))
    rintro _ ⟨a, b, rfl⟩
    have ha : a ∈ Submodule.span (B.obj y) (Set.range (L.map f)) := L.span_map f ▸ Submodule.mem_top
    have hb : b ∈ Submodule.span (B.obj y) (Set.range (L'.map f)) :=
      L'.span_map f ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add p q _ _ hp hq => rw [TensorProduct.add_tmul]; exact add_mem hp hq
    | smul r p _ hp => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ _ hp
    | mem p hp =>
      obtain ⟨m, rfl⟩ := hp
      induction hb using Submodule.span_induction with
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add p q _ _ hp hq => rw [TensorProduct.tmul_add]; exact add_mem hp hq
      | smul r p _ hp => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ _ hp
      | mem p hp =>
        obtain ⟨n, rfl⟩ := hp
        exact Submodule.subset_span ⟨m ⊗ₜ n, rfl⟩

include hL hL' in
omit [Algebra ℚ k] in
/-- Lifts multiply to lifts. -/
theorem IsLift.tensor : (L.tensor L').IsLift := fun {x y z} f g t => by
  suffices key : ∀ t : L.line x ⊗[B.obj x] L'.line x,
      TensorProduct.map (L.map g) (L'.map g) (TensorProduct.map (L.map f) (L'.map f) t) -
        TensorProduct.map (L.map (f ≫ g)) (L'.map (f ≫ g)) t ∈
      nilradical (B.obj z) • (⊤ : Submodule (B.obj z) (L.line z ⊗[B.obj z] L'.line z)) from key t
  intro t
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero, sub_self]
    exact zero_mem _
  | add p q hp hq =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact add_mem hp hq
  | tmul m n =>
    change L.map g (L.map f m) ⊗ₜ[B.obj z] L'.map g (L'.map f n) -
      L.map (f ≫ g) m ⊗ₜ[B.obj z] L'.map (f ≫ g) n ∈ _
    have e : L.map g (L.map f m) ⊗ₜ[B.obj z] L'.map g (L'.map f n) -
        L.map (f ≫ g) m ⊗ₜ[B.obj z] L'.map (f ≫ g) n =
      (TensorProduct.mk (B.obj z) _ _).flip (L'.map g (L'.map f n))
          (L.map g (L.map f m) - L.map (f ≫ g) m) +
        TensorProduct.mk (B.obj z) _ _ (L.map (f ≫ g) m)
          (L'.map g (L'.map f n) - L'.map (f ≫ g) n) := by
      simp [TensorProduct.tmul_sub]
    rw [e]
    refine add_mem ?_ ?_
    · have h := Submodule.mem_map_of_mem
        (f := (TensorProduct.mk (B.obj z) (L.line z) (L'.line z)).flip (L'.map g (L'.map f n)))
        (hL f g m)
      rw [Submodule.map_smul''] at h
      exact Submodule.smul_mono le_rfl le_top h
    · have h := Submodule.mem_map_of_mem
        (f := TensorProduct.mk (B.obj z) (L.line z) (L'.line z) (L.map (f ≫ g) m)) (hL' f g n)
      rw [Submodule.map_smul''] at h
      exact Submodule.smul_mono le_rfl le_top h

/-- **The cocycle of a tensor product is the sum.** -/
theorem cocycle_tensor {x y z : I} (f : x ⟶ y) (g : y ⟶ z) :
    cocycle (IsLift.tensor hL hL') f g = cocycle hL f g + cocycle hL' f g := by
  have n := isNilpotent_cocycle hL f g
  have n' := isNilpotent_cocycle hL' f g
  refine cocycle_eq _ f g ((Commute.all _ _).isNilpotent_add n n') fun t => ?_
  suffices key : ∀ t : L.line x ⊗[B.obj x] L'.line x,
      TensorProduct.map (L.map g) (L'.map g) (TensorProduct.map (L.map f) (L'.map f) t) =
        exp (cocycle hL f g + cocycle hL' f g) •
          TensorProduct.map (L.map (f ≫ g)) (L'.map (f ≫ g)) t from key t
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, smul_zero]
  | add p q hp hq => simp only [map_add, smul_add, hp, hq]
  | tmul m m' =>
    change L.map g (L.map f m) ⊗ₜ[B.obj z] L'.map g (L'.map f m') =
      exp (cocycle hL f g + cocycle hL' f g) •
        (L.map (f ≫ g) m ⊗ₜ[B.obj z] L'.map (f ≫ g) m')
    rw [map_map hL f g m, map_map hL' f g m',
      exp_add_of_commute (Commute.all _ _) n n', mul_smul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_comm]

end SemilinearLines

end RankOne

end

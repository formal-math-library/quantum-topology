/-
The bicategory of augmented objects is finite semisimple.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Characters
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.TransMonadLinear

/-!
# Finite semisimplicity of augmented objects

Over a finite semisimple 2-category the augmented objects of a pointwise monad again form one,
provided the pseudofunctor is additive and keeps objects with simple identity simple: separable
monads split in the base and augmentations descend, and a simple object has finitely many
algebra augmentations.

## Main results

* `HigherFusion.Reduction.TransMonad.separableMonadsSplit`: separable monads split.
* `HigherFusion.Reduction.TransMonad.finite_simpleClasses`: finitely many simple objects.
* `HigherFusion.Reduction.TransMonad.isFiniteSemisimpleTwoCategory`: finite semisimplicity.
-/

universe w₀ w w₁ v v₁ u u₁

open CategoryTheory Bicategory Limits

namespace HigherFusion.Reduction.TransMonad

variable {k : Type w₀} [Field k] {C : Type u} [Bicategory.{w, v} C]
  [∀ a b : C, Preadditive (a ⟶ b)] {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  {P : C ⥤ᵖ D} {T : TransMonad P} [∀ a b : C, (P.mapFunctor a b).Additive]

include k in
/-- Separable monads of augmented objects split. -/
theorem separableMonadsSplit (hC : SeparableMonadsSplit C) : SeparableMonadsSplit T.Alg := by
  intro a p _ hp
  let : MonObj (C := EndMonoidal a.obj) p.1 :=
    { one := monadUnit p
      mul := monadMul p
      one_mul := MonObj.one_mul (X := p)
      mul_one := MonObj.mul_one (X := p)
      mul_assoc := MonObj.mul_assoc (X := p) }
  obtain ⟨z, l, r, S, hS⟩ := hC a.obj p.1 hp
  have : IsSplitEpi S.adj.counit := hS
  have hid : section_ S.adj.counit ≫ S.adj.counit = 𝟙 _ := IsSplitEpi.id _
  let s₀ := section_ S.adj.counit
  have hsr : ∑ _i : Unit, section_ S.adj.counit ≫ S.adj.counit = 𝟙 (𝟙 z) := by simp
  have hc : ∀ _i _j : Unit, T.Mem a a (l ≫ r) := fun _ _ => mem_of_iso S.ψ p.2
  let b : T.Alg := ofFamily (k := k) (fun _ : Unit => a) (fun _ => l) (fun _ => r)
    (fun _ => section_ S.adj.counit) (fun _ => S.adj.counit) hsr hc
  let l' : a ⟶ b := ⟨l, mem_ofFamily_left (k := k) (fun _ : Unit => a) (fun _ => l) (fun _ => r)
    (fun _ => section_ S.adj.counit) (fun _ => S.adj.counit) hsr hc ()⟩
  let r' : b ⟶ a := ⟨r, mem_ofFamily_right (k := k) (fun _ : Unit => a) (fun _ => l) (fun _ => r)
    (fun _ => section_ S.adj.counit) (fun _ => S.adj.counit) hsr hc ()⟩
  refine ⟨b, l', r',
    { adj := adjunctionMk (f := l') (g := r') S.adj
      ψ := isoMk (f := l' ≫ r') S.ψ
      unit_ψ := S.unit_ψ
      mul_ψ := S.mul_ψ }, ?_⟩
  exact IsSplitEpi.mk' ⟨s₀, hid⟩

variable [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]
  (hC : IsFiniteSemisimpleTwoCategory C k)
  (hD : ∀ X : C, Linear.IsFiniteSemisimple k (P.obj X ⟶ P.obj X))
  (hPs : ∀ X : C, Simple (𝟙 X) → Simple (𝟙 (P.obj X)))

include hC hD hPs in
/-- Augmented objects have finitely many simple objects up to equivalence. -/
theorem finite_simpleClasses [IsAlgClosed k] :
    Finite (Quot fun X Y : {X : T.Alg // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  have := hC.finite_equivalenceClasses
  let R := fun X Y : {X : C // Simple (𝟙 X)} => Nonempty (Bicategory.Equivalence X.1 Y.1)
  let rep : Quot R → C := fun q => q.out.1
  have hrep : ∀ q, Simple (𝟙 (rep q)) := fun q => q.out.2
  have : ∀ q : Quot R, Finite {ε : T.t.app (rep q) ⟶ 𝟙 (P.obj (rep q)) //
      IsAlgebra (T.mul (rep q)) (T.one (rep q)) ε} := fun q =>
    haveI := hPs _ (hrep q)
    finite_isAlgebra k _ _ (hD (rep q))
  have hsimple : ∀ (a : T.Alg), Simple (𝟙 a) ↔ Simple (𝟙 a.obj) := fun a =>
    haveI := (hC.isFiniteSemisimple a.obj a.obj).1
    simple_id_iff a
  let g : (Σ q : Quot R, {ε : T.t.app (rep q) ⟶ 𝟙 (P.obj (rep q)) //
      IsAlgebra (T.mul (rep q)) (T.one (rep q)) ε}) →
      Quot fun X Y : {X : T.Alg // Simple (𝟙 X)} =>
        Nonempty (Bicategory.Equivalence X.1 Y.1) :=
    fun x => Quot.mk _ ⟨⟨rep x.1, x.2.1, x.2.2⟩, (hsimple _).2 (hrep x.1)⟩
  refine Finite.of_surjective g fun z => ?_
  induction z using Quot.ind with
  | mk X =>
    obtain ⟨X, hX⟩ := X
    let q : Quot R := Quot.mk R ⟨X.obj, (hsimple X).1 hX⟩
    have hq : Nonempty (Bicategory.Equivalence X.obj (rep q)) := by
      have h : Equivalence R := ⟨fun x => ⟨Bicategory.Equivalence.id _⟩,
        fun ⟨e⟩ => ⟨.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩,
        fun ⟨e⟩ ⟨e'⟩ => ⟨.mkOfAdjointifyCounit
          (e.unit ≪≫ whiskerLeftIso e.hom ((λ_ e.inv).symm ≪≫ whiskerRightIso e'.unit e.inv ≪≫
            α_ _ _ _) ≪≫ (α_ _ _ _).symm)
          (α_ _ _ _ ≪≫ whiskerLeftIso e'.inv ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit e'.hom
            ≪≫ λ_ e'.hom) ≪≫ e'.counit)⟩⟩
      exact h.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq q).symm)
    obtain ⟨e⟩ := hq
    have hsr : ∑ _i : Unit, e.counit.inv ≫ e.counit.hom = 𝟙 (𝟙 (rep q)) := by simp
    have hc : ∀ _i _j : Unit, T.Mem X X (e.hom ≫ e.inv) := fun _ _ =>
      mem_of_iso e.unit.symm (mem_id X)
    let b : T.Alg := ofFamily (k := k) (fun _ : Unit => X) (fun _ => e.hom) (fun _ => e.inv)
      (fun _ => e.counit.inv) (fun _ => e.counit.hom) hsr hc
    refine ⟨⟨q, b.aug, b.isAlgebra⟩, (Quot.sound ?_).symm⟩
    exact ⟨equivalenceMk (b := b) e
      (mem_ofFamily_left (k := k) (fun _ : Unit => X) (fun _ => e.hom) (fun _ => e.inv)
        (fun _ => e.counit.inv) (fun _ => e.counit.hom) hsr hc ())
      (mem_ofFamily_right (k := k) (fun _ : Unit => X) (fun _ => e.hom) (fun _ => e.inv)
        (fun _ => e.counit.inv) (fun _ => e.counit.hom) hsr hc ())⟩

include hC hD hPs in
/-- Augmented objects form a finite semisimple 2-category. -/
theorem isFiniteSemisimpleTwoCategory [IsAlgClosed k] :
    IsFiniteSemisimpleTwoCategory T.Alg k where
  isFiniteSemisimple a b := isFiniteSemisimple_hom a b (hC.isFiniteSemisimple a.obj b.obj)
  hasAdjoints {a b} f := by
    obtain ⟨⟨g, ⟨adj⟩⟩, h, ⟨adj'⟩⟩ := hC.hasAdjoints f.1
    exact ⟨⟨⟨g, mem_rightAdjoint adj f.2⟩, ⟨adjunctionMk adj⟩⟩,
      ⟨h, mem_leftAdjoint adj' f.2⟩, ⟨adjunctionMk (f := ⟨h, mem_leftAdjoint adj' f.2⟩) adj'⟩⟩
  hasFiniteDirectSums :=
    haveI := hC.hasFiniteDirectSums
    hasFiniteDirectSums (k := k)
  separableMonadsSplit := separableMonadsSplit (k := k) hC.separableMonadsSplit
  finite_equivalenceClasses := finite_simpleClasses hC hD hPs

end HigherFusion.Reduction.TransMonad

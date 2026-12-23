import Canon.Lemmas.LanglandsTheory.RootedMorphisms.Identity
import Canon.Lemmas.LanglandsStatement.RootedPointFixtures
import Canon.Lemmas.LanglandsStatement.RunDetTrivialGroup
import Canon.Lemmas.LanglandsStatement.ZeroSections

/-!
# Chains with twisted roots

For a group with no Lie algebra the unit lines with squares multiplied by a unit for every step are
roots.
Between these over one chain there is a morphism over the identity of the chain exactly for units
that differ by a square, and two steps have an automorphism of roots moving the first alone.

## Main results

* `LanglandsTheory.RootedMorphisms.exists_twist`: the morphism between twists by units that differ by
  a square.
* `LanglandsTheory.RootedMorphisms.not_exists_twist`: none when they differ by a non-square.
* `LanglandsTheory.RootedMorphisms.exists_sign_first`: a sign at the first of two steps only.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands TensorProduct

namespace LanglandsTheory.RootedMorphisms

open LanglandsStatement LanglandsStatement.RootedPointFixtures LanglandsStatement.DetRatioTrivialGroup

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] (A : ChainPoint.{u, w} X (hopfGroup k H))

/-- The identity of a chain pulls a relative determinant back to itself alone. -/
theorem isRigid : IsRigid A := fun D h ω ω' hω => by
  obtain ⟨x, rfl⟩ := (runMultiple A D).surjective ω
  obtain ⟨y, rfl⟩ := (runMultiple A D).surjective ω'
  exact congrArg (runMultiple A D) ((isRunPushed_runMultiple_iff _ h).1 hω).symm

/-- The unit line with its square multiplied by `c` for every step. -/
def twistSquare (c : A.algebraˣ) (D : RootSet A.operation) :
    A.SquareMap D (ModuleCat.of A.algebra A.algebra) :=
  ((TensorProduct.lid A.algebra A.algebra).trans
    ((LinearEquiv.smulOfUnit (c ^ D.carrier.ncard)).trans (runMultiple A D))).toLinearMap

/-- The twisted square of two scalars. -/
theorem twistSquare_tmul (c : A.algebraˣ) (D : RootSet A.operation) (x y : A.algebra) :
    twistSquare A c D (x ⊗ₜ y) = runMultiple A D ((c : A.algebra) ^ D.carrier.ncard * (x * y)) := by
  change runMultiple A D ((c ^ D.carrier.ncard : A.algebraˣ) • (x • y)) = _
  simp [Units.smul_def]

/-- The unit line with the twisted square is a square root. -/
theorem isRoot_twistSquare (c : A.algebraˣ) (D : RootSet A.operation) :
    ChainPoint.SquareMap.IsRoot (twistSquare A c D) :=
  ⟨inferInstanceAs (Module.Invertible A.algebra A.algebra),
    ((TensorProduct.lid A.algebra A.algebra).trans
      ((LinearEquiv.smulOfUnit (c ^ D.carrier.ncard)).trans (runMultiple A D))).bijective⟩

/-- The twisted unit lines are roots. -/
def twistRoots (c : A.algebraˣ) : RootedChainPoint.{u, w} k H X where
  chain := A
  root _ := ModuleCat.of A.algebra A.algebra
  invertible D := (isRoot_twistSquare A c D).1
  square := twistSquare A c
  square_bijective D := (isRoot_twistSquare A c D).2
  mul _ := (TensorProduct.lid A.algebra A.algebra).toLinearMap
  mul_bijective _ := (TensorProduct.lid A.algebra A.algebra).bijective
  square_mul {D₁ D₂ D₃} h (x₁ : A.algebra) (y₁ : A.algebra) (x₂ : A.algebra) (y₂ : A.algebra) := by
    have e := twistSquare_tmul A c
    refine (congrArg₂ (fun a b => A.IsRunComposite h a b (twistSquare A c D₃
      ((x₁ * x₂ : A.algebra) ⊗ₜ (y₁ * y₂ : A.algebra)))) (e D₁ x₁ y₁) (e D₂ x₂ y₂)).mpr
        ((congrArg (A.IsRunComposite h _ _) (e D₃ (x₁ * x₂) (y₁ * y₂))).mpr
          ((isRunComposite_runMultiple_iff h).2 ?_))
    rw [← h.union_eq, Set.ncard_union_eq h.disjoint, pow_add]
    ring
  mul_mul _ _ _ _ x y z := mul_assoc (x : A.algebra) y z
  mul_swap _ _ x y := mul_comm (y : A.algebra) x

/-- Scaling the unit line, over the identity of the chain. -/
def scaleLine (t : A.algebra) :
    A.algebra →ₛₗ[(ChainPoint.Hom.id A).map.hom.toRingHom] A.algebra where
  toFun x := t * x
  map_add' x y := mul_add t x y
  map_smul' r x := mul_left_comm t r x

/-- Scaling respects twisted squares exactly when it takes one twist to the other. -/
theorem isRootSquare_scaleLine_iff {c c' : A.algebraˣ} {t : A.algebra} {D : RootSet A.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) :
    ChainPoint.IsRootSquare (ChainPoint.Hom.id A) h (isRoot_twistSquare A c D)
      (isRoot_twistSquare A c' D) (scaleLine A t) ↔
      (c : A.algebra) ^ D.carrier.ncard = (c' : A.algebra) ^ D.carrier.ncard * (t * t) := by
  have e : ∀ x y : A.algebra, _ = _ := fun x y =>
    congrArg₂ (ChainPoint.IsRunPushed (ChainPoint.Hom.id A) h) (twistSquare_tmul A c D x y)
      (twistSquare_tmul A c' D (t * x) (t * y))
  refine ⟨fun hs => ?_, fun hc x y => (e x y).mpr ((isRunPushed_runMultiple_iff _ h).2 ?_)⟩
  · have key : _ = (c : A.algebra) ^ D.carrier.ncard * (1 * 1) :=
      (isRunPushed_runMultiple_iff _ h).1 ((e 1 1).mp (hs 1 1))
    simpa using key.symm
  · change _ = (c : A.algebra) ^ D.carrier.ncard * (x * y)
    rw [hc]
    ring

/-- Scaling each step by `s`, over the identity of the chain. -/
def twistHom (c s : A.algebraˣ) : twistRoots A (s ^ 2 * c) ⟶ twistRoots A c where
  chain := ChainPoint.Hom.id A
  root {_ D'} _ := scaleLine A ((s : A.algebra) ^ D'.carrier.ncard)
  span_root {_ D'} _ := top_unique fun (z : A.algebra) _ =>
    Submodule.subset_span ⟨(((s⁻¹ : A.algebraˣ) : A.algebra) ^ D'.carrier.ncard * z : A.algebra), by
      change (s : A.algebra) ^ D'.carrier.ncard * _ = z
      rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]⟩
  root_square {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    have key : ∀ n : ℕ, ((s ^ 2 * c : A.algebraˣ) : A.algebra) ^ n =
        (c : A.algebra) ^ n * ((s : A.algebra) ^ n * (s : A.algebra) ^ n) := fun n => by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
      ring
    exact (isRootSquare_scaleLine_iff A h).2 (key _)
  root_mul {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' (x : A.algebra) (y : A.algebra) := by
    change (s : A.algebra) ^ E₃.carrier.ncard * (x * y) =
      ((s : A.algebra) ^ E₁.carrier.ncard * x) * ((s : A.algebra) ^ E₂.carrier.ncard * y)
    rw [← h'.union_eq, Set.ncard_union_eq h'.disjoint, pow_add]
    ring

/-- Over the identity of the chain there is a morphism between twists by units that differ by a
square. -/
theorem exists_twist (c s : A.algebraˣ) :
    ∃ f : twistRoots A (s ^ 2 * c) ⟶ twistRoots A c, f.chain = ChainPoint.Hom.id A :=
  ⟨twistHom A c s, rfl⟩

/-- Over the identity of the chain, twists whose units differ at one step by a non-square are not
related. -/
theorem not_exists_twist (c c' : A.algebraˣ) {D : RootSet A.operation} (hD : D.carrier.ncard = 1)
    (hc : ¬ IsSquare ((c / c' : A.algebraˣ) : A.algebra)) :
    ¬ ∃ f : twistRoots A c ⟶ twistRoots A c', f.chain = ChainPoint.Hom.id A := by
  rintro ⟨⟨g, r, hspan, hsq, hmul⟩, hg⟩
  obtain rfl : g = ChainPoint.Hom.id A := hg
  have h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D := RootSet.isComap_id_iff.2 rfl
  let t : A.algebra := r h (1 : A.algebra)
  have key := (isRunPushed_runMultiple_iff (ChainPoint.Hom.id A) h).1
    ((twistSquare_tmul A c D 1 1) ▸ (twistSquare_tmul A c' D t t) ▸ hsq h (1 : A.algebra) (1 : A.algebra))
  rw [hD, pow_one, pow_one, one_mul, mul_one] at key
  refine hc ⟨t, ?_⟩
  have key : (c : A.algebra) = (c' : A.algebra) * (t * t) := key.symm
  rw [div_eq_mul_inv, Units.val_mul, key, mul_comm (c' : A.algebra), mul_assoc, Units.mul_inv,
    mul_one]

/-- A sign for each input gives a sign for each run: the product over its inputs. -/
theorem isSigns_prod {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    (B : RootedChainPoint.{u, w} k H X)
    (a : Fin B.chain.operation.src.index.card → B.chain.algebra) (ha : ∀ i, a i * a i = 1) :
    IsSigns B fun D => ∏ i ∈ D.carrier.toFinite.toFinset, a i := by
  refine ⟨fun D => ?_, fun {D₁ D₂ D₃} h => ?_⟩
  · rw [← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => ha i]
  · classical
    rw [← Finset.prod_union (by simpa using h.disjoint)]
    exact Finset.prod_congr (by
      ext i
      simp [← h.union_eq]) fun _ _ => rfl

/-- Over two steps at one point of the base there is a morphism of roots over the identity that
changes the sign of the root of the first step and keeps that of the second. -/
theorem exists_sign_first (k : Type u) [Field k] :
    ∃ f : twistRoots (baseChain.{u, w} k) 1 ⟶ twistRoots (baseChain k) 1,
      f.chain = ChainPoint.Hom.id (baseChain k) ∧
      ∀ (D : RootSet (baseChain.{u, w} k).operation)
        (h : RootSet.IsComap f.chain.operation D D),
        (D.carrier = ({(0 : Fin 2)} : Set (Fin 2)) → f.root h (1 : k) = (-1 : k)) ∧
          (D.carrier = ({(1 : Fin 2)} : Set (Fin 2)) → f.root h (1 : k) = (1 : k)) := by
  classical
  let a : Fin 2 → k := fun i => if i = 0 then -1 else 1
  have hε := isSigns_prod (twistRoots (baseChain.{u, w} k) 1) a fun i => by
    change a i * a i = (1 : k)
    unfold a
    split <;> simp
  refine ⟨signHom hε, rfl, fun D h => ⟨fun e => ?_, fun e => ?_⟩⟩
  · change (∏ i ∈ D.carrier.toFinite.toFinset, a i) * (1 : k) = -1
    have hs : D.carrier.toFinite.toFinset = ({(0 : Fin 2)} : Finset (Fin 2)) := by
      ext i
      exact (Set.Finite.mem_toFinset _).trans ((Set.ext_iff.1 e i).trans Finset.mem_singleton.symm)
    exact (congrArg (fun s : Finset (Fin 2) => (∏ i ∈ s, a i) * (1 : k)) hs).trans (by simp [a])
  · change (∏ i ∈ D.carrier.toFinite.toFinset, a i) * (1 : k) = 1
    have hs : D.carrier.toFinite.toFinset = ({(1 : Fin 2)} : Finset (Fin 2)) := by
      ext i
      exact (Set.Finite.mem_toFinset _).trans ((Set.ext_iff.1 e i).trans Finset.mem_singleton.symm)
    exact (congrArg (fun s : Finset (Fin 2) => (∏ i ∈ s, a i) * (1 : k)) hs).trans (by simp [a])

end LanglandsTheory.RootedMorphisms

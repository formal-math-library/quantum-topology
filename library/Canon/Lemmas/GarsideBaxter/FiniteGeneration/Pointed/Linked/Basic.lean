import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Basic
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Derivation
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.BigOperators.Pi

/-!
# Components joined by linking relations

A linking of a datum cuts the indices into components, gives relations inside the components that
both families of skew derivations kill, and a scalar for each pair of components.  An algebra
realises it up to a level when it has the group and generators with these relations, the generators
of the components from the level on being zero.

When a generator is moved past a word of another component the error is the combination
`linkPart` of the two derivations; it is the only map with the rule of Leibniz and the values of
the linking relations on generators.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.Linking`: the data.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.IsRealisation`: the relations.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.LinkedAlgebra`: the universal realisation.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.ComponentAlgebra`: the algebra of one component.
* `GarsideBaxter.FiniteGeneration.Pointed.linkPart`: the combination of derivations.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.eq_linkPart`: its characterisation.
-/

noncomputable section

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k]

/-- A map out of the free algebra after a scaling scales its values on the generators. -/
theorem lift_scaleHom {E : Type*} [Semiring E] [Algebra k E] (x : ι → E) (c : ι → k)
    (u : FreeAlgebra k ι) : lift k x (scaleHom c u) = lift k (fun i => c i • x i) u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 j => simp only [scaleHom_ι, map_smul, lift_ι_apply]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

section LinkPart

variable [Fintype ι] [DecidableEq ι] {E : Type*} [Ring E] [Algebra k E] (q : ι → ι → k)

/-- The combination of left and right derivations that moves a generator past a word, for the
group elements `K a`, the coefficients and the scalings of the two sides. -/
def linkPart (Φ : FreeAlgebra k ι →ₐ[k] E) (coef : ι → k) (K : ι → E) (d e : ι → k) :
    FreeAlgebra k ι →ₗ[k] E :=
  ∑ a, coef a • (Φ.toLinearMap ∘ₗ (scaleHom d).toLinearMap ∘ₗ leftD q a -
    LinearMap.mulRight k (K a) ∘ₗ Φ.toLinearMap ∘ₗ (scaleHom e).toLinearMap ∘ₗ rightD q a)

variable {q} {Φ : FreeAlgebra k ι →ₐ[k] E} {coef : ι → k} {K : ι → E} {d e : ι → k}

/-- The combination of derivations on an element. -/
theorem linkPart_apply (u : FreeAlgebra k ι) : linkPart q Φ coef K d e u =
    ∑ a, coef a • (Φ (scaleHom d (leftD q a u)) - Φ (scaleHom e (rightD q a u)) * K a) := by
  simp only [linkPart, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply]

/-- It vanishes where all the derivations do. -/
theorem linkPart_eq_zero {u : FreeAlgebra k ι}
    (h : ∀ a, coef a ≠ 0 → Φ (scaleHom d (leftD q a u)) = 0 ∧
      Φ (scaleHom e (rightD q a u)) = 0) : linkPart q Φ coef K d e u = 0 := by
  rw [linkPart_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : coef a = 0
  · rw [ha, zero_smul]
  · rw [(h a ha).1, (h a ha).2, zero_mul, sub_zero, smul_zero]

/-- On a generator it is the linking relation. -/
theorem linkPart_ι (m : ι) :
    linkPart q Φ coef K d e (FreeAlgebra.ι k m) = coef m • (1 - K m) := by
  rw [linkPart_apply, Finset.sum_eq_single m]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- The combination of derivations is the only skew derivation with the values of the linking
relations on the generators. -/
theorem eq_linkPart (f : FreeAlgebra k ι →ₗ[k] E)
    (hmul : ∀ u v, f (u * v) = Φ (scaleHom e u) * f v + f u * Φ (scaleHom d v))
    (hι : ∀ m, f (FreeAlgebra.ι k m) = coef m • (1 - K m))
    (hleft : ∀ a m, coef a ≠ 0 →
      (d m * q m a) • Φ (FreeAlgebra.ι k m) = e m • Φ (FreeAlgebra.ι k m))
    (hright : ∀ a m, coef a ≠ 0 → d m • (K a * Φ (FreeAlgebra.ι k m)) =
      (e m * q a m) • (Φ (FreeAlgebra.ι k m) * K a))
    (u : FreeAlgebra k ι) : f u = linkPart q Φ coef K d e u := by
  have hl : ∀ a, coef a ≠ 0 → ∀ u,
      Φ (scaleHom d (scaleHom (fun m => q m a) u)) = Φ (scaleHom e u) := by
    intro a ha u
    induction u using FreeAlgebra.induction with
    | grade0 r => simp only [AlgHom.commutes]
    | grade1 m =>
      simp only [scaleHom_ι, map_smul, smul_smul]
      rw [mul_comm, hleft a m ha]
    | mul x y hx hy => simp only [map_mul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hr : ∀ a, coef a ≠ 0 → ∀ u,
      K a * Φ (scaleHom d u) = Φ (scaleHom e (scaleHom (q a) u)) * K a := by
    intro a ha u
    induction u using FreeAlgebra.induction with
    | grade0 r => simp only [AlgHom.commutes, Algebra.commutes]
    | grade1 m =>
      simp only [scaleHom_ι, map_smul, smul_smul, mul_smul_comm, smul_mul_assoc]
      rw [mul_comm (q a m), hright a m ha]
    | mul x y hx hy =>
      simp only [map_mul]
      rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  have h1 : f 1 = 0 := by
    simpa using hmul 1 1
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, ← Algebra.algebraMap_eq_smul_one]
    exact (linkPart_eq_zero fun a _ => by simp).symm
  | grade1 m => rw [hι, linkPart_ι]
  | mul x y hx hy =>
    rw [hmul, hx, hy, linkPart_apply, linkPart_apply, linkPart_apply, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : coef a = 0
    · simp [ha]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    congr 1
    simp only [leftD_mul, rightD_mul, map_add, map_mul, hl a ha, add_mul, mul_sub, sub_mul,
      mul_assoc, hr a ha]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]

end LinkPart

variable {Γ : Type*} [CommGroup Γ]

/-- Components, relations inside them and linking scalars for a datum. -/
structure Linking (D : Datum k Γ ι) [DecidableEq ι] where
  /-- The component of an index. -/
  comp : ι → ℕ
  /-- The scalar of a linking relation. -/
  lam : ι → ι → k
  /-- The relations inside the components. -/
  rel : Set (FreeAlgebra k ι)
  /-- Different components commute up to inverse scalars. -/
  edge : ∀ a b, comp a ≠ comp b → D.braiding a b * D.braiding b a = 1
  /-- Linked indices have inverse characters. -/
  linked : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1
  /-- Each relation involves one component only. -/
  rel_comp : ∀ u ∈ rel, ∃ n, scaleHom (fun i => if comp i = n then 1 else 0) u = u
  /-- Each relation is an eigenvector of the scalings. -/
  rel_scale : ∀ u ∈ rel, ∀ c, ∃ r : k, scaleHom c u = r • u
  /-- The relations have no constant term. -/
  rel_zero : ∀ u ∈ rel, scaleHom (0 : ι → k) u = 0
  /-- The left derivations kill the relations. -/
  rel_leftD : ∀ u ∈ rel, ∀ i, leftD D.braiding i u = 0
  /-- The right derivations kill the relations. -/
  rel_rightD : ∀ u ∈ rel, ∀ i, rightD D.braiding i u = 0

namespace Linking

variable [DecidableEq ι] {D : Datum k Γ ι} (S : Linking D)

/-- The braiding of a degree with two linked indices. -/
theorem braiding_mul_of_linked {S : Linking D} {a b : ι} (h : S.lam a b ≠ 0) (c : ι) :
    D.braiding c a * D.braiding c b = 1 := by
  rw [Datum.braiding, Datum.braiding, ← Units.val_mul, ← MonoidHom.mul_apply, S.linked a b h,
    MonoidHom.one_apply, Units.val_one]

/-- The relations up to a level: the group commutes with the generators by the characters, the
relations of the components hold, different components are linked and the generators from the
level on are zero. -/
structure IsRealisation {A : Type*} [Ring A] [Algebra k A] (n : ℕ) (K : Γ →* A) (x : ι → A) :
    Prop where
  /-- The action of the group. -/
  K_mul : ∀ μ i, K μ * x i = (D.χ i μ : k) • (x i * K μ)
  /-- The relations of the components. -/
  rel : ∀ u ∈ S.rel, lift k x u = 0
  /-- The linking relations. -/
  link : ∀ i j, S.comp i < S.comp j → S.comp j < n →
    x i * x j - D.braiding i j • (x j * x i) = S.lam i j • (1 - K (D.g i * D.g j))
  /-- The generators from the level on. -/
  eq_zero : ∀ i, n ≤ S.comp i → x i = 0

variable (n : ℕ)

/-- The defining relations of the universal realisation. -/
inductive LinkedRel : FreeAlgebra k (Γ ⊕ ι) → FreeAlgebra k (Γ ⊕ ι) → Prop
  | one : LinkedRel (FreeAlgebra.ι k (Sum.inl 1)) 1
  | mul (μ ν : Γ) : LinkedRel (FreeAlgebra.ι k (Sum.inl (μ * ν)))
      (FreeAlgebra.ι k (Sum.inl μ) * FreeAlgebra.ι k (Sum.inl ν))
  | act (μ : Γ) (i : ι) : LinkedRel (FreeAlgebra.ι k (Sum.inl μ) * FreeAlgebra.ι k (Sum.inr i))
      ((D.χ i μ : k) • (FreeAlgebra.ι k (Sum.inr i) * FreeAlgebra.ι k (Sum.inl μ)))
  | rel {u : FreeAlgebra k ι} (hu : u ∈ S.rel) :
      LinkedRel (lift k (fun i => FreeAlgebra.ι k (Sum.inr i)) u) 0
  | link (i j : ι) (hij : S.comp i < S.comp j) (hj : S.comp j < n) :
      LinkedRel (FreeAlgebra.ι k (Sum.inr i) * FreeAlgebra.ι k (Sum.inr j) -
          D.braiding i j • (FreeAlgebra.ι k (Sum.inr j) * FreeAlgebra.ι k (Sum.inr i)))
        (S.lam i j • (1 - FreeAlgebra.ι k (Sum.inl (D.g i * D.g j))))
  | zero (i : ι) (hi : n ≤ S.comp i) : LinkedRel (FreeAlgebra.ι k (Sum.inr i)) 0

/-- The universal realisation up to a level. -/
def LinkedAlgebra := RingQuot (S.LinkedRel n)

instance : Ring (S.LinkedAlgebra n) := inferInstanceAs (Ring (RingQuot (S.LinkedRel n)))

instance : Algebra k (S.LinkedAlgebra n) :=
  inferInstanceAs (Algebra k (RingQuot (S.LinkedRel n)))

/-- The map onto the universal realisation. -/
def linkedMk : FreeAlgebra k (Γ ⊕ ι) →ₐ[k] S.LinkedAlgebra n :=
  RingQuot.mkAlgHom k (S.LinkedRel n)

/-- The defining relations hold in the universal realisation. -/
theorem linkedMk_rel {u v : FreeAlgebra k (Γ ⊕ ι)} (h : S.LinkedRel n u v) :
    S.linkedMk n u = S.linkedMk n v :=
  RingQuot.mkAlgHom_rel k h

/-- The group in the universal realisation. -/
def group : Γ →* S.LinkedAlgebra n where
  toFun μ := S.linkedMk n (FreeAlgebra.ι k (Sum.inl μ))
  map_one' := by rw [S.linkedMk_rel n LinkedRel.one, map_one]
  map_mul' μ ν := by rw [S.linkedMk_rel n (LinkedRel.mul μ ν), map_mul]

/-- The generators of the universal realisation. -/
def gen (i : ι) : S.LinkedAlgebra n :=
  S.linkedMk n (FreeAlgebra.ι k (Sum.inr i))

/-- The words in the generators of the universal realisation. -/
theorem lift_gen (u : FreeAlgebra k ι) : lift k (S.gen n) u =
    S.linkedMk n (lift k (fun i => FreeAlgebra.ι k (Sum.inr i)) u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 j => simp only [lift_ι_apply, gen]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The universal realisation is one. -/
theorem isRealisation : S.IsRealisation n (S.group n) (S.gen n) where
  K_mul μ i := by
    change S.linkedMk n _ * S.linkedMk n _ = _
    rw [← map_mul, S.linkedMk_rel n (LinkedRel.act μ i), map_smul, map_mul]
    rfl
  rel u hu := by rw [lift_gen, S.linkedMk_rel n (LinkedRel.rel hu), map_zero]
  link i j hij hj := by
    have h := S.linkedMk_rel n (LinkedRel.link i j hij hj)
    simp only [map_sub, map_smul, map_mul, map_one] at h
    exact h
  eq_zero i hi := (S.linkedMk_rel n (LinkedRel.zero i hi)).trans (map_zero _)

variable {A : Type*} [Ring A] [Algebra k A] {S n} {K : Γ →* A} {x : ι → A}

/-- The map out of the universal realisation. -/
def IsRealisation.toHom (h : S.IsRealisation n K x) : S.LinkedAlgebra n →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨lift k (Sum.elim K x), fun a b hab => by
    have hrel : ∀ u, lift k (Sum.elim K x) (lift k (fun i => FreeAlgebra.ι k (Sum.inr i)) u) =
        lift k x u := fun u => by
      induction u using FreeAlgebra.induction with
      | grade0 r => simp only [AlgHom.commutes]
      | grade1 j => simp only [lift_ι_apply, Sum.elim_inr]
      | mul a b ha hb => simp only [map_mul, ha, hb]
      | add a b ha hb => simp only [map_add, ha, hb]
    cases hab with
    | one => simp only [lift_ι_apply, Sum.elim_inl, map_one]
    | mul μ ν => simp only [map_mul, lift_ι_apply, Sum.elim_inl]
    | act μ i => simpa using h.K_mul μ i
    | rel hu => rw [hrel, h.rel _ hu, map_zero]
    | link i j hij hj => simpa using h.link i j hij hj
    | zero i hi => simpa using h.eq_zero i hi⟩

/-- The map on the group. -/
@[simp]
theorem IsRealisation.toHom_group (h : S.IsRealisation n K x) (μ : Γ) :
    h.toHom (S.group n μ) = K μ := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (lift_ι_apply _ _)

/-- The map on the generators. -/
@[simp]
theorem IsRealisation.toHom_gen (h : S.IsRealisation n K x) (i : ι) :
    h.toHom (S.gen n i) = x i := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (lift_ι_apply _ _)

/-- The map on polynomials in the generators. -/
theorem IsRealisation.toHom_lift_gen (h : S.IsRealisation n K x) (u : FreeAlgebra k ι) :
    h.toHom (lift k (S.gen n) u) = lift k x u := by
  rw [← AlgHom.comp_apply]
  congr 1
  exact FreeAlgebra.hom_ext (funext fun i => by simp)

/-- Induction on the elements of the universal realisation. -/
theorem induction_on {C : S.LinkedAlgebra n → Prop} (a : S.LinkedAlgebra n)
    (halg : ∀ r, C (algebraMap k _ r)) (hgroup : ∀ μ, C (S.group n μ))
    (hgen : ∀ i, C (S.gen n i)) (hmul : ∀ a b, C a → C b → C (a * b))
    (hadd : ∀ a b, C a → C b → C (a + b)) : C a := by
  obtain ⟨u, rfl⟩ : ∃ u, S.linkedMk n u = a := RingQuot.mkAlgHom_surjective k _ a
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact halg r
  | grade1 j => exact j.rec hgroup hgen
  | mul a b ha hb =>
    rw [map_mul]
    exact hmul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact hadd _ _ ha hb

variable (S n)

/-- The defining relations of the algebra of one component. -/
def ComponentRel (u v : FreeAlgebra k ι) : Prop :=
  v = 0 ∧ (u ∈ S.rel ∨ ∃ i, S.comp i ≠ n ∧ u = FreeAlgebra.ι k i)

/-- The algebra of the component `n`. -/
def ComponentAlgebra := RingQuot (S.ComponentRel n)

instance : Ring (S.ComponentAlgebra n) := inferInstanceAs (Ring (RingQuot (S.ComponentRel n)))

instance : Algebra k (S.ComponentAlgebra n) :=
  inferInstanceAs (Algebra k (RingQuot (S.ComponentRel n)))

/-- The map onto the algebra of a component. -/
def componentMk : FreeAlgebra k ι →ₐ[k] S.ComponentAlgebra n :=
  RingQuot.mkAlgHom k (S.ComponentRel n)

/-- The map onto the algebra of a component is onto. -/
theorem componentMk_surjective : Function.Surjective (S.componentMk n) :=
  RingQuot.mkAlgHom_surjective k _

/-- The relations hold in the algebra of a component. -/
theorem componentMk_rel {u : FreeAlgebra k ι} (hu : u ∈ S.rel) : S.componentMk n u = 0 :=
  (RingQuot.mkAlgHom_rel k (show S.ComponentRel n u 0 from ⟨rfl, Or.inl hu⟩)).trans (map_zero _)

/-- The generators of the other components vanish. -/
theorem componentMk_ι {i : ι} (hi : S.comp i ≠ n) :
    S.componentMk n (FreeAlgebra.ι k i) = 0 :=
  (RingQuot.mkAlgHom_rel k (show S.ComponentRel n _ 0 from ⟨rfl, Or.inr ⟨i, hi, rfl⟩⟩)).trans
    (map_zero _)

variable {S n} {B : Type*} [Ring B] [Algebra k B]

/-- The maps out of the algebra of a component. -/
def componentLift (f : FreeAlgebra k ι →ₐ[k] B) (hrel : ∀ u ∈ S.rel, f u = 0)
    (hι : ∀ i, S.comp i ≠ n → f (FreeAlgebra.ι k i) = 0) : S.ComponentAlgebra n →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨f, fun u v h => by
    obtain ⟨rfl, hu | ⟨i, hi, rfl⟩⟩ := h
    · rw [hrel u hu, map_zero]
    · rw [hι i hi, map_zero]⟩

/-- A map out of the algebra of a component on a class. -/
@[simp]
theorem componentLift_mk (f : FreeAlgebra k ι →ₐ[k] B) (hrel : ∀ u ∈ S.rel, f u = 0)
    (hι : ∀ i, S.comp i ≠ n → f (FreeAlgebra.ι k i) = 0) (u : FreeAlgebra k ι) :
    componentLift f hrel hι (S.componentMk n u) = f u :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ u

variable (S n)

/-- The scaling of the algebra of a component. -/
def scale (c : ι → k) : S.ComponentAlgebra n →ₐ[k] S.ComponentAlgebra n :=
  componentLift ((S.componentMk n).comp (scaleHom c))
    (fun u hu => by
      obtain ⟨r, hr⟩ := S.rel_scale u hu c
      simp [hr, S.componentMk_rel n hu])
    fun i hi => by simp [S.componentMk_ι n hi]

/-- The scaling of a class. -/
@[simp]
theorem scale_mk (c : ι → k) (u : FreeAlgebra k ι) :
    S.scale n c (S.componentMk n u) = S.componentMk n (scaleHom c u) :=
  componentLift_mk _ _ _ u

/-- The relations still hold after the generators are multiplied by scalars. -/
theorem lift_smul_rel {x : ι → A} (hrel : ∀ u ∈ S.rel, lift k x u = 0) (c : ι → k) {u}
    (hu : u ∈ S.rel) : lift k (fun i => c i • x i) u = 0 := by
  obtain ⟨r, hr⟩ := S.rel_scale u hu c
  rw [← lift_scaleHom, hr, map_smul, hrel u hu, smul_zero]

end Linking

end GarsideBaxter.FiniteGeneration.Pointed

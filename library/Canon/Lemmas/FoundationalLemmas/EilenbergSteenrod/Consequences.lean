import Canon.AlgebraicTopology.GeneralizedCohomology.EilenbergSteenrod
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Consequences of the axioms for an Eilenberg–Steenrod cohomology theory

From the axioms alone: invariance under homotopy equivalences, vanishing on pairs with equal
members, finite additivity over a clopen subset, and the two collapses of the long exact sequence
of a pair one of whose members is contractible.

* `restrict_prod_bijective_of_isClopen`: `H^q(X) = H^q(A) × H^q(X - A)` for `A` clopen.
* `subsingleton_H_zero_of_fst`, `nonempty_H_one_equiv_of_fst`, `delta_bijective_of_fst`: the pair
  `(X, A)` with `X` contractible.
* `jStar_injective_of_snd`, `jStar_bijective_of_snd`: the pair `(X, A)` with `A` contractible.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace FoundationalLemmas.EilenbergSteenrodValues

open TopPair

variable {R : Type u} [Ring R] (T : EilenbergSteenrodCohomology.{u} R)

/-- The one-point space. -/
abbrev point : TopCat.{u} := TopCat.of PUnit.{u + 1}

/-- The constant map to the point. -/
abbrev toPoint (X : TopCat.{u}) : X ⟶ point.{u} :=
  TopCat.ofHom (ContinuousMap.const X PUnit.unit)

/-- The absolute group `H^q(X) = H^q(X, ∅)` of a theory. -/
abbrev absolute (q : ℕ) (X : TopCat.{u}) : ModuleCat.{u} R :=
  (T.H q).obj (op (incl.obj X))

/-- The map `f^* : H^q(Y) → H^q(X)` of a continuous map `f : X → Y`. -/
def restrict (q : ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) : absolute T q Y →ₗ[R] absolute T q X :=
  ((T.H q).map (incl.map f).op).hom

/-- The map `j^* : H^q(X, A) → H^q(X)`. -/
def jStar (q : ℕ) (P : TopPair.{u}) : (T.H q).obj (op P) →ₗ[R] absolute T q P.fst :=
  ((T.H q).map (j P).op).hom

/-- The coboundary `H^q(A) → H^{q+1}(X, A)`. -/
def delta (q : ℕ) (P : TopPair.{u}) :
    absolute T q P.snd →ₗ[R] (T.H (q + 1)).obj (op P) :=
  (T.δ q P.map P.isEmbedding_map).hom

/-- `f^*` of a composite is the composite of the maps. -/
theorem restrict_comp_apply (q : ℕ) {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : absolute T q Z) : restrict T q (f ≫ g) z = restrict T q f (restrict T q g z) := by
  simp only [restrict, Functor.map_comp, op_comp]
  rfl

/-- The identity induces the identity. -/
theorem restrict_id_apply (q : ℕ) (X : TopCat.{u}) (x : absolute T q X) :
    restrict T q (𝟙 X) x = x := by
  simp only [restrict, CategoryTheory.Functor.map_id, op_id]
  rfl

/-- Homotopic maps of spaces induce the same map. -/
theorem restrict_eq_of_homotopic (q : ℕ) {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (F : TopCat.Homotopy f g) : restrict T q f = restrict T q g := by
  exact congrArg ModuleCat.Hom.hom
    (T.homotopy q (f := incl.map f) (g := incl.map g) F fun _ a => a.elim)

/-- A homotopy equivalence induces bijections. -/
theorem restrict_bijective_of_homotopyEquiv (q : ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (F : TopCat.Homotopy (f ≫ g) (𝟙 X)) (G : TopCat.Homotopy (g ≫ f) (𝟙 Y)) :
    Function.Bijective (restrict T q f) :=
  Function.bijective_iff_has_inverse.2 ⟨restrict T q g,
    fun y => by
      rw [← restrict_comp_apply, restrict_eq_of_homotopic T q G, restrict_id_apply],
    fun x => by
      rw [← restrict_comp_apply, restrict_eq_of_homotopic T q F, restrict_id_apply]⟩

/-- A space that contracts to a point has the cohomology of the point. -/
theorem restrict_toPoint_bijective (q : ℕ) {X : TopCat.{u}} (x₀ : X)
    (F : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀)) :
    Function.Bijective (restrict T q (toPoint X)) :=
  restrict_bijective_of_homotopyEquiv T q (toPoint X)
    (TopCat.ofHom (ContinuousMap.const _ x₀)) F.symm (ContinuousMap.Homotopy.refl _)

/-- The cohomology of the point is zero in positive degrees. -/
theorem subsingleton_point {q : ℕ} (hq : q ≠ 0) : Subsingleton (absolute T q point.{u}) :=
  ModuleCat.subsingleton_of_isZero (T.dimension q hq)

/-- The map to the point splits on a nonempty space. -/
theorem restrict_toPoint_injective (q : ℕ) {X : TopCat.{u}} (x₀ : X) :
    Function.Injective (restrict T q (toPoint X)) :=
  Function.LeftInverse.injective
    (g := restrict T q (TopCat.ofHom (ContinuousMap.const point.{u} x₀))) fun y => by
      rw [← restrict_comp_apply]
      exact restrict_id_apply T q _ y

/-- The long exact sequence at `H^q(X)`. -/
theorem exact_jStar_restrict (q : ℕ) (P : TopPair.{u}) :
    Function.Exact (jStar T q P) (restrict T q P.map) :=
  T.exact_left q P.map P.isEmbedding_map

/-- The long exact sequence at `H^q(A)`. -/
theorem exact_restrict_delta (q : ℕ) (P : TopPair.{u}) :
    Function.Exact (restrict T q P.map) (delta T q P) :=
  T.exact_mid q P.map P.isEmbedding_map

/-- The long exact sequence at `H^{q+1}(X, A)`. -/
theorem exact_delta_jStar (q : ℕ) (P : TopPair.{u}) :
    Function.Exact (delta T q P) (jStar T (q + 1) P) :=
  T.exact_right q P.map P.isEmbedding_map

/-- If `H^q(X) → H^q(A)` is surjective in every degree, `j^*` is injective in every degree. -/
theorem jStar_injective_of_surjective (P : TopPair.{u})
    (h : ∀ q, Function.Surjective (restrict T q P.map)) (q : ℕ) :
    Function.Injective (jStar T q P) := by
  cases q with
  | zero => exact T.exact_zero P.map P.isEmbedding_map
  | succ n =>
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨a, rfl⟩ := (exact_delta_jStar T n P y).1 hy
    obtain ⟨x, rfl⟩ := h n a
    exact (exact_restrict_delta T n P).apply_apply_eq_zero x

section Clopen

variable {X : TopCat.{u}} (A : Set X)

/-- The inclusion of a subset. -/
abbrev subsetIncl : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The map `H^q(X, A) → H^q(X)` for a subset `A` of `X`. -/
abbrev subsetJ (q : ℕ) : (T.H q).obj (op (ofSubset A)) →ₗ[R] absolute T q X :=
  jStar T q (ofSubset A)

/-- For a clopen `A` the composite `H^q(X, A) → H^q(X) → H^q(X - A)` is bijective: excision. -/
theorem restrict_subsetJ_bijective_of_isClopen (hA : IsClopen A) (q : ℕ) :
    Function.Bijective fun y : (T.H q).obj (op (ofSubset A)) =>
      restrict T q (subsetIncl Aᶜ) (subsetJ T A q y) := by
  let E : TopPair.{u} := ofSubset (X := TopCat.of ↥Aᶜ) (Subtype.val ⁻¹' A)
  have hE : IsEmpty ↥(Subtype.val ⁻¹' A : Set ↥Aᶜ) := ⟨fun x => x.1.2 x.2⟩
  have hj : IsIso (j E) := by
    refine ⟨TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x => hE.false x |>.elim,
      continuous_iff_continuousAt.2 fun x => (hE.false x).elim⟩) ?_, ?_, ?_⟩
    · ext x; exact (hE.false x).elim
    · ext x
      · exact x.elim
      · rfl
    · ext x
      · exact (hE.false x).elim
      · rfl
  have : IsIso ((T.H q).map (GeneralizedCohomologyTheory.excisionMap X A A).op) :=
    T.excision q X A A (by rw [hA.isClosed.closure_eq, hA.isOpen.interior_eq])
  have hsq : j E ≫ GeneralizedCohomologyTheory.excisionMap X A A =
      incl.map (subsetIncl Aᶜ) ≫ j (ofSubset A) := by
    ext x
    · exact x.elim
    · rfl
  have : IsIso ((T.H q).map (j E).op) := inferInstance
  have hb := ConcreteCategory.bijective_of_isIso
    ((T.H q).map (GeneralizedCohomologyTheory.excisionMap X A A).op ≫ (T.H q).map (j E).op)
  have e : (T.H q).map (GeneralizedCohomologyTheory.excisionMap X A A).op ≫ (T.H q).map (j E).op =
      (T.H q).map (j (ofSubset A)).op ≫ (T.H q).map (incl.map (subsetIncl Aᶜ)).op :=
    (((T.H q).map_comp _ _).symm.trans (congrArg (fun m => (T.H q).map m.op) hsq)).trans
      ((T.H q).map_comp _ _)
  exact Eq.mp (congrArg (fun m => Function.Bijective (ConcreteCategory.hom m)) e) hb

/-- **Finite additivity.** For a clopen `A` the two restrictions identify `H^q(X)` with
`H^q(A) × H^q(X - A)`. -/
theorem restrict_prod_bijective_of_isClopen (hA : IsClopen A) (q : ℕ) :
    Function.Bijective
      ((restrict T q (subsetIncl A)).prod (restrict T q (subsetIncl Aᶜ))) := by
  have hsplit := fun p => restrict_subsetJ_bijective_of_isClopen T A hA p
  have hL : ∀ p, Function.Exact (subsetJ T A p) (restrict T p (subsetIncl A)) := fun p =>
    exact_jStar_restrict T p (ofSubset A)
  have hsurj : ∀ p, Function.Surjective (restrict T p (subsetIncl A)) := fun p a => by
    have hz : subsetJ T A (p + 1) (delta T p (ofSubset A) a) = 0 :=
      (exact_delta_jStar T p (ofSubset A)).apply_apply_eq_zero a
    have h0 : delta T p (ofSubset A) a = 0 :=
      (hsplit (p + 1)).1 ((congrArg _ hz).trans (congrArg _ (map_zero (subsetJ T A (p + 1))).symm))
    exact (exact_restrict_delta T p (ofSubset A) a).1 h0
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (hL q x).1 (congrArg Prod.fst hx)
    rw [(hsplit q).1 (a₁ := y) (a₂ := 0)
      ((congrArg Prod.snd hx).trans (by simp only [map_zero]; rfl)), map_zero]
  · rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hsurj q a
    obtain ⟨y, hy⟩ := (hsplit q).2 (b - restrict T q (subsetIncl Aᶜ) x)
    refine ⟨x + subsetJ T A q y, Prod.ext ?_ ?_⟩
    · exact (map_add (restrict T q (subsetIncl A)) x _).trans
        (by rw [hx, (hL q).apply_apply_eq_zero y, add_zero])
    · exact (map_add (restrict T q (subsetIncl Aᶜ)) x _).trans
        ((congrArg (_ + ·) hy).trans (add_sub_cancel _ b))

end Clopen

section ContractibleSpace

variable (P : TopPair.{u}) (x₀ : P.fst)
  (F : ContinuousMap.Homotopy (ContinuousMap.id P.fst) (ContinuousMap.const P.fst x₀))

include F

/-- If `X` contracts to a point and `A` is nonempty, `H^0(X, A) = 0`. -/
theorem subsingleton_H_zero_of_fst (a : P.snd) : Subsingleton ((T.H 0).obj (op P)) := by
  suffices h : ∀ y : (T.H 0).obj (op P), y = 0 from ⟨fun y z => (h y).trans (h z).symm⟩
  intro y
  refine T.exact_zero P.map P.isEmbedding_map ((?_ : jStar T 0 P y = 0).trans (map_zero _).symm)
  obtain ⟨m, hm⟩ := (restrict_toPoint_bijective T 0 x₀ F).2 (jStar T 0 P y)
  have h0 : restrict T 0 P.map (jStar T 0 P y) = 0 :=
    (exact_jStar_restrict T 0 P).apply_apply_eq_zero y
  rw [← hm, ← restrict_comp_apply] at h0
  rw [← hm, restrict_toPoint_injective T 0 a (h0.trans (map_zero _).symm), map_zero]

/-- If `X` contracts to a point, `δ : H^q(A) → H^{q+1}(X, A)` is bijective for `q ≥ 1`. -/
theorem delta_bijective_of_fst {q : ℕ} (hq : q ≠ 0) : Function.Bijective (delta T q P) := by
  have hX : ∀ p, p ≠ 0 → Subsingleton (absolute T p P.fst) := fun p hp =>
    have := subsingleton_point T hp
    (restrict_toPoint_bijective T p x₀ F).2.subsingleton
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨x, rfl⟩ := (exact_restrict_delta T q P a).1 ha
    have := hX q hq
    rw [Subsingleton.elim x 0, map_zero]
  · intro y
    have := hX (q + 1) q.succ_ne_zero
    exact (exact_delta_jStar T q P y).1 (Subsingleton.elim _ _)

/-- If `X` contracts to a point, `H^1(X, A)` is `H^0(A)` modulo the constants: it is isomorphic to
the target of every surjection from `H^0(A)` whose kernel is the image of `H^0(pt)`. -/
theorem nonempty_H_one_equiv_of_fst {N : Type u} [AddCommGroup N] [Module R N]
    (f : absolute T 0 P.snd →ₗ[R] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f = LinearMap.range (restrict T 0 (toPoint P.snd))) :
    Nonempty ((T.H 1).obj (op P) ≃ₗ[R] N) := by
  have hsurj : Function.Surjective (delta T 0 P) := fun y => by
    have := subsingleton_point T (q := 1) one_ne_zero
    have := (restrict_toPoint_bijective T 1 x₀ F).2.subsingleton
    exact (exact_delta_jStar T 0 P y).1 (Subsingleton.elim _ _)
  have hk : LinearMap.ker (delta T 0 P) = LinearMap.ker f := by
    rw [hker]
    ext a
    rw [LinearMap.mem_ker, exact_restrict_delta T 0 P a]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨m, rfl⟩ := (restrict_toPoint_bijective T 0 x₀ F).2 x
      exact ⟨m, restrict_comp_apply T 0 P.map (toPoint P.fst) m⟩
    · rintro ⟨m, rfl⟩
      exact ⟨restrict T 0 (toPoint P.fst) m,
        (restrict_comp_apply T 0 P.map (toPoint P.fst) m).symm⟩
  exact ⟨((delta T 0 P).quotKerEquivOfSurjective hsurj).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf))⟩

end ContractibleSpace

section ContractibleSubspace

variable (P : TopPair.{u}) (a₀ : P.snd)
  (F : ContinuousMap.Homotopy (ContinuousMap.id P.snd) (ContinuousMap.const P.snd a₀))

include F

/-- If `A` contracts to a point, the restriction `H^q(X) → H^q(A)` is surjective. -/
theorem restrict_surjective_of_snd (q : ℕ) : Function.Surjective (restrict T q P.map) :=
  fun a => by
    obtain ⟨m, rfl⟩ := (restrict_toPoint_bijective T q a₀ F).2 a
    exact ⟨restrict T q (toPoint P.fst) m, (restrict_comp_apply T q P.map (toPoint P.fst) m).symm⟩

/-- If `A` contracts to a point, `H^q(X, A) → H^q(X)` is injective. -/
theorem jStar_injective_of_snd (q : ℕ) : Function.Injective (jStar T q P) :=
  jStar_injective_of_surjective T P (restrict_surjective_of_snd T P a₀ F) q

/-- If `A` contracts to a point, `H^q(X, A) → H^q(X)` is bijective for `q ≥ 1`. -/
theorem jStar_bijective_of_snd {q : ℕ} (hq : q ≠ 0) : Function.Bijective (jStar T q P) := by
  refine ⟨jStar_injective_of_snd T P a₀ F q, fun x => ?_⟩
  have := subsingleton_point T hq
  have := (restrict_toPoint_bijective T q a₀ F).2.subsingleton
  exact (exact_jStar_restrict T q P x).1 (Subsingleton.elim _ _)

/-- If `A` contracts to a point and `H^0(X, A) = 0`, then `H^0(X)` is that of the point. -/
theorem restrict_toPoint_bijective_of_snd (h : Subsingleton ((T.H 0).obj (op P))) :
    Function.Bijective (restrict T 0 (toPoint P.fst)) := by
  refine ⟨restrict_toPoint_injective T 0 (P.map a₀), fun x => ?_⟩
  obtain ⟨m, hm⟩ := (restrict_toPoint_bijective T 0 a₀ F).2 (restrict T 0 P.map x)
  have hsub : restrict T 0 P.map (x - restrict T 0 (toPoint P.fst) m) = 0 := by
    rw [map_sub, sub_eq_zero, ← hm, ← restrict_comp_apply]
    rfl
  obtain ⟨y, hy⟩ := (exact_jStar_restrict T 0 P _).1 hsub
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact ⟨m, (sub_eq_zero.1 hy.symm).symm⟩

end ContractibleSubspace

end FoundationalLemmas.EilenbergSteenrodValues

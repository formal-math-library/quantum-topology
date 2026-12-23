import Canon.LanglandsStatement.DetRatio
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Mathlib.RingTheory.PicardGroup

/-!
# Maps of roots over a map of chains of one step

Over a local algebra in which every unit is a square the roots of points of the Grassmannian
follow any map of their chains along which relative determinants have images: the roots are free
of rank one and the comparison of their squares is the square of a unit.

## Main results

* `LanglandsTheory.exists_scaled_rootMap`: free roots follow up to a unit.
* `LanglandsTheory.exists_rootedHom_of_free`: the morphism of chains with roots, from free roots.
* `LanglandsTheory.exists_rootedHom_of_chainHom`: the same over a local algebra.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory

open LanglandsStatement.FactorisationOperation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

/-- An invertible module over a local ring has a generator. -/
private theorem exists_equiv_self {R : Type u} [CommRing R] [IsLocalRing R] (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Invertible R M] : Nonempty (M ≃ₗ[R] R) :=
  Module.Invertible.free_iff_linearEquiv.1 inferInstance

/-- A unit multiple of a spanning map spans. -/
theorem span_range_smul {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {r : M →ₛₗ[σ] N}
    (hr : Submodule.span S (Set.range r) = ⊤) {d : S} (hd : IsUnit d) :
    Submodule.span S (Set.range (d • r)) = ⊤ := by
  refine top_unique (hr.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  obtain ⟨v, rfl⟩ := hd
  rw [← one_smul S (r x), ← v.inv_mul, mul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- Squares that differ by the square of a scalar agree after scaling the map of roots by it. -/
theorem isRootSquare_smul {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (f : ChainPoint.Hom A B) {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E) {M : ModuleCat.{u} A.algebra}
    {N : ModuleCat.{u} B.algebra} (sq : A.SquareMap D M) (sq' : B.SquareMap E N)
    (r : M →ₛₗ[f.map.hom.toRingHom] N) {d : B.algebra}
    (hr : ∀ x y, ChainPoint.IsRunPushed f h (sq (x ⊗ₜ y)) ((d * d) • sq' (r x ⊗ₜ r y))) :
    ∀ x y, ChainPoint.IsRunPushed f h (sq (x ⊗ₜ y)) (sq' ((d • r) x ⊗ₜ (d • r) y)) := fun x y => by
  show ChainPoint.IsRunPushed f h (sq (x ⊗ₜ y)) (sq' ((d • r x) ⊗ₜ (d • r y)))
  rw [TensorProduct.smul_tmul_smul, map_smul]
  exact hr x y

/-- **Free roots follow a map of chains up to a unit**: along a map of chains that pushes relative
determinants there is a map of two free roots whose squares differ from the pushed ones by a
unit. -/
theorem exists_scaled_rootMap {A B : RootedChainPoint.{u, u + 1} k H X}
    (f : ChainPoint.Hom A.chain B.chain) {D : RootSet A.chain.operation}
    {E : RootSet B.chain.operation} (h : RootSet.IsComap f.operation D E)
    (e : A.root D ≃ₗ[A.chain.algebra] A.chain.algebra)
    (e' : B.root E ≃ₗ[B.chain.algebra] B.chain.algebra)
    (hpush : ∃ p : A.chain.RunDet D →ₛₗ[f.map.hom.toRingHom] B.chain.RunDet E,
      Submodule.span B.chain.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a) :
    ∃ (c : B.chain.algebra) (r : A.root D →ₛₗ[f.map.hom.toRingHom] B.root E),
      IsUnit c ∧ Submodule.span B.chain.algebra (Set.range r) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h (A.square D (x ⊗ₜ y))
          (c • B.square E (r x ⊗ₜ r y)) := by
  obtain ⟨p, hspan, hp⟩ := hpush
  let u := e.symm 1
  let u' := e'.symm 1
  have hu : ∀ x, x = e x • u := fun x => by simp [u, ← map_smul]
  have hu' : ∀ x, x = e' x • u' := fun x => by simp [u', ← map_smul]
  let q := B.square E (u' ⊗ₜ u')
  have hq : ∀ z, ∃ c : B.chain.algebra, z = c • q := fun z => by
    obtain ⟨t, rfl⟩ := (B.square_bijective E).surjective z
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a b =>
      refine ⟨e' a * e' b, ?_⟩
      conv_lhs => rw [hu' a, hu' b, TensorProduct.smul_tmul_smul, map_smul]
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', hc'⟩ := hb
      exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩
  have hq₀ : ∀ c : B.chain.algebra, c • q = 0 → c = 0 := fun c hc => by
    rw [← map_smul, map_eq_zero_iff _ (B.square_bijective E).injective] at hc
    simpa [u', TensorProduct.smul_tmul'] using
      congrArg (fun t => TensorProduct.lid _ _ (TensorProduct.map e'.toLinearMap e'.toLinearMap t))
        hc
  obtain ⟨c, hc⟩ := hq (p (A.square D (u ⊗ₜ u)))
  have hcu : IsUnit c := by
    have hmem : q ∈ Submodule.span B.chain.algebra {c • q} := by
      refine (?_ : Submodule.span B.chain.algebra (Set.range p) ≤ _) (hspan ▸ trivial)
      rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := (A.square_bijective D).surjective z
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact zero_mem _
      | tmul a b =>
        rw [hu a, hu b, TensorProduct.smul_tmul_smul, map_smul, map_smulₛₗ, hc]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      | add a b ha hb =>
        rw [map_add, map_add]
        exact add_mem ha hb
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    refine IsUnit.of_mul_eq_one r (sub_eq_zero.1 (hq₀ _ ?_))
    rw [sub_smul, one_smul, mul_comm, mul_smul, hr, sub_self]
  let r : A.root D →ₛₗ[f.map.hom.toRingHom] B.root E :=
    (LinearMap.toSpanSingleton _ _ u').comp
      (f.map.hom.toRingHom.toSemilinearMap.comp e.toLinearMap)
  have hr : ∀ x, r x = f.map.hom.toRingHom (e x) • u' := fun x => rfl
  refine ⟨c, r, hcu, top_unique fun z _ => ?_, fun x y => (hp _ _).2 ?_⟩
  · have hz : z = e' z • r u := by
      rw [hr, show e u = 1 from e.apply_symm_apply 1, map_one, one_smul]
      exact hu' z
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  · conv_rhs => rw [hu x, hu y, TensorProduct.smul_tmul_smul, map_smul, map_smulₛₗ, hc, smul_smul]
    rw [hr, hr, TensorProduct.smul_tmul_smul, map_smul, smul_smul, map_mul]
    exact congrArg (· • q) (mul_comm c _)

/-- A point of the Grassmannian has one set of roots, so no split. -/
theorem not_isSplit {A : RootedGrassmannianPoint k H X n}
    {D₁ D₂ D₃ : RootSet A.point.chain.operation} : ¬ RootSet.IsSplit D₁ D₂ D₃ := fun h => by
  obtain ⟨a, ha⟩ := D₁.nonempty
  obtain ⟨b, hb⟩ := D₂.nonempty
  have e : Subsingleton (Fin A.point.chain.operation.src.index.card) := by
    rw [A.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  exact Set.disjoint_left.1 h.disjoint ha (Subsingleton.elim b a ▸ hb)

/-- **A map of chains of two points of the Grassmannian lifts to the roots**, when relative
determinants have images along it, the roots of the first are free, and the second algebra is
local with every unit a square. -/
theorem exists_rootedHom_of_free {A B : RootedGrassmannianPoint k H X n}
    (f : ChainPoint.Hom A.point.chain B.point.chain)
    (hfree : ∀ D, Nonempty (A.point.root D ≃ₗ[A.point.chain.algebra] A.point.chain.algebra))
    [IsLocalRing B.point.chain.algebra]
    (hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c)
    (hpush : ∀ {D : RootSet A.point.chain.operation} {E : RootSet B.point.chain.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : A.point.chain.RunDet D →ₛₗ[f.map.hom.toRingHom] B.point.chain.RunDet E,
        Submodule.span B.point.chain.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a) :
    ∃ φ : A.point ⟶ B.point, RootedChainPoint.Hom.chain φ = f := by
  have key : ∀ {D : RootSet A.point.chain.operation} {E : RootSet B.point.chain.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ r : A.point.root D →ₛₗ[f.map.hom.toRingHom] B.point.root E,
        Submodule.span B.point.chain.algebra (Set.range r) = ⊤ ∧
          ChainPoint.IsRootSquare f h (A.point.isRoot D) (B.point.isRoot E) r := by
    intro D E h
    have := B.point.invertible E
    obtain ⟨e⟩ := hfree D
    obtain ⟨e'⟩ := exists_equiv_self (R := B.point.chain.algebra) (B.point.root E)
    obtain ⟨c, r, hcu, hr, hr'⟩ := exists_scaled_rootMap f h e e' (hpush h)
    obtain ⟨d, rfl⟩ := hsq c hcu
    exact ⟨d • r, span_range_smul hr (isUnit_of_mul_isUnit_left hcu),
      isRootSquare_smul f h _ _ r hr'⟩
  choose r hr hr' using @key
  exact ⟨{ chain := f
           root := fun h => r h
           span_root := fun h => hr h
           root_square := fun h => hr' h
           root_mul := fun _ _ _ hs _ _ _ => (not_isSplit hs).elim }, rfl⟩

/-- **A map of chains of two points of the Grassmannian lifts to the roots**, when relative
determinants have images along it, the algebras are local and every unit of the second is a
square. -/
theorem exists_rootedHom_of_chainHom {A B : RootedGrassmannianPoint k H X n}
    (f : ChainPoint.Hom A.point.chain B.point.chain) [IsLocalRing A.point.chain.algebra]
    [IsLocalRing B.point.chain.algebra]
    (hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c)
    (hpush : ∀ {D : RootSet A.point.chain.operation} {E : RootSet B.point.chain.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : A.point.chain.RunDet D →ₛₗ[f.map.hom.toRingHom] B.point.chain.RunDet E,
        Submodule.span B.point.chain.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a) :
    ∃ φ : A.point ⟶ B.point, RootedChainPoint.Hom.chain φ = f :=
  exists_rootedHom_of_free f (fun D =>
    have := A.point.invertible D
    exists_equiv_self (A.point.root D)) hsq hpush

end LanglandsTheory

end

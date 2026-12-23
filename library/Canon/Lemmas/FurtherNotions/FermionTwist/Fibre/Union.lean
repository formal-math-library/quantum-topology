import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Product
import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Reduction

/-!
# Gluing of disjoint unions

## Main definitions

* `FurtherNotions.Reduction.prod f g`: gluing both parts of a disjoint union.
* `FurtherNotions.Reduction.ofEquiv`: an isomorphism of bordisms.

## Main results

* `FurtherNotions.Reduction.map_prod`: gluing both parts of a disjoint union.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (contractLeft involute)
open LinearMap (BilinForm)
open Module (Dual)

variable {K : Type*} [Field K] {V P V' P' W R W' R' : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] [AddCommGroup V'] [Module K V'] [AddCommGroup P'] [Module K P']
  [AddCommGroup W] [Module K W] [AddCommGroup R] [Module K R] [AddCommGroup W'] [Module K W']
  [AddCommGroup R'] [Module K R'] {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}
  {q : QuadraticForm K W} {q' : QuadraticForm K W'}

namespace Reduction

section Prod

variable {D : Filling Q P} {D' : Filling Q' P'} {C : Filling q R} {C' : Filling q' R'}
  (f : Reduction D D') (g : Reduction C C')

/-- Gluing both parts of a disjoint union. -/
def prod : Reduction (D.prod C) (D'.prod C') where
  restrict := f.restrict.prodMap g.restrict
  rel := f.rel.comap ((LinearMap.fst K V W).prodMap (LinearMap.fst K V' W')) ⊓
    g.rel.comap ((LinearMap.snd K V W).prodMap (LinearMap.snd K V' W'))
  surjective := f.surjective.prodMap g.surjective
  quadratic x hx := congrArg₂ (· + ·) (f.quadratic _ hx.1) (g.quadratic _ hx.2)
  restrict_pair x hx := Prod.ext (f.restrict_pair _ hx.1) (g.restrict_pair _ hx.2)
  exists_mem_rel v := by
    obtain ⟨a, ha⟩ := f.exists_mem_rel v.1
    obtain ⟨b, hb⟩ := g.exists_mem_rel v.2
    exact ⟨(a, b), ha, hb⟩
  exists_pair_eq p hp := by
    obtain ⟨a, ha, hap⟩ := f.exists_pair_eq p.1 (congrArg Prod.fst hp)
    obtain ⟨b, hb, hbp⟩ := g.exists_pair_eq p.2 (congrArg Prod.snd hp)
    exact ⟨(a, b), ⟨ha, hb⟩, Prod.ext hap hbp⟩

/-- Gluing both parts of a disjoint union multiplies the results. -/
theorem map_prod [FiniteDimensional K P] [FiniteDimensional K R] (x : Fock D) (y : Fock C) :
    (f.prod g).map (Fock.wedge D C x y) = Fock.wedge D' C' (f.map x) (g.map y) := by
  obtain ⟨x, rfl⟩ := Fock.mk_surjective D x
  obtain ⟨y, rfl⟩ := Fock.mk_surjective C y
  obtain ⟨A, hA, hA'⟩ := f.exists_isPropagator
  obtain ⟨B, hB, hB'⟩ := g.exists_isPropagator
  have hp : (f.prod g).IsPropagator
      (A.compl₁₂ (.fst K P R) (.fst K P R) + B.compl₁₂ (.snd K P R) (.snd K P R)) :=
    fun x hx y hy =>
      (congrArg₂ (· + ·) (hA' _ hx.1 _ hy.1) (hB' _ hx.2 _ hy.2)).trans (sub_add_sub_comm _ _ _ _)
  have h1 : ∀ x, wick _ (isAlt_add (isAlt_comp hA (.fst K P R)) (isAlt_comp hB (.snd K P R)))
      (ExteriorAlgebra.map (.inl K P R) x) = ExteriorAlgebra.map (.inl K P R) (wick A hA x) :=
    fun x => (wick_map _ _ _).trans (congrArg _ (wick_congr _ _ (LinearMap.ext₂ fun p p' => by
      simp) x))
  have h2 : ∀ y, wick _ (isAlt_add (isAlt_comp hA (.fst K P R)) (isAlt_comp hB (.snd K P R)))
      (ExteriorAlgebra.map (.inr K P R) y) = ExteriorAlgebra.map (.inr K P R) (wick B hB y) :=
    fun y => (wick_map _ _ _).trans (congrArg _ (wick_congr _ _ (LinearMap.ext₂ fun p p' => by
      simp) y))
  have h3 : (f.prod g).restrict ∘ₗ .inl K P R = .inl K P' R' ∘ₗ f.restrict :=
    LinearMap.ext fun p => Prod.ext rfl (map_zero g.restrict)
  have h4 : (f.prod g).restrict ∘ₗ .inr K P R = .inr K P' R' ∘ₗ g.restrict :=
    LinearMap.ext fun p => Prod.ext (map_zero f.restrict) rfl
  rw [map_mk hA hA', map_mk hB hB', Fock.wedge_mk, Fock.wedge_mk,
    map_mk (isAlt_add (isAlt_comp hA _) (isAlt_comp hB _)) hp, wick_mul _ (fun _ _ => by simp), h1,
    h2, map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, h3, h4]

end Prod

section Equiv

variable {D : Filling Q P} {D' : Filling Q' P'} (e : V ≃ₗ[K] V') (ε : P ≃ₗ[K] P')
  (hQ : ∀ v, Q v = Q' (e v)) (h : ∀ v, ε (D.pair v) = D'.pair (e v))

/-- An isomorphism of bordisms. -/
def ofEquiv : Reduction D D' where
  restrict := ε
  rel := e.toLinearMap.graph
  surjective := ε.surjective
  quadratic x hx := (hQ x.1).trans (congrArg Q' hx.symm)
  restrict_pair x hx := (h x.1).trans (congrArg D'.pair hx.symm)
  exists_mem_rel v' := ⟨e.symm v', (e.apply_symm_apply v').symm⟩
  exists_pair_eq _ hp := ⟨0, zero_mem _,
    (map_zero _).trans ((map_eq_zero_iff ε ε.injective).1 hp).symm⟩

theorem mem_rel_ofEquiv {v : V} {v' : V'} : (v, v') ∈ (ofEquiv e ε hQ h).rel ↔ v' = e v :=
  Iff.rfl

theorem map_ofEquiv [FiniteDimensional K P]
    (he : ∀ v w, D.extend v (D.pair w) = D'.extend (e v) (D'.pair (e w)))
    (x : ExteriorAlgebra K P) : (ofEquiv e ε hQ h).map (Fock.mk D x) =
      Fock.mk D' (ExteriorAlgebra.map ε.toLinearMap x) := by
  have hp : (ofEquiv e ε hQ h).IsPropagator 0 := fun x hx y hy => by
    rw [show x.2 = e x.1 from hx, show y.2 = e y.1 from hy]
    exact (sub_eq_zero.2 (he _ _)).symm
  rw [map_mk (fun _ => rfl) hp, wick_zero]
  rfl

variable (D) in
/-- The identity. -/
def refl : Reduction D D :=
  ofEquiv (.refl K V) (.refl K P) (fun _ => rfl) fun _ => rfl

theorem mem_rel_refl {v v' : V} : (v, v') ∈ (refl D).rel ↔ v' = v :=
  Iff.rfl

theorem map_refl [FiniteDimensional K P] (x : Fock D) : (refl D).map x = x := by
  obtain ⟨x, rfl⟩ := Fock.mk_surjective D x
  refine (map_ofEquiv _ _ _ _ (fun _ _ => rfl) x).trans ?_
  rw [LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id]
  rfl

end Equiv

end Reduction

end FurtherNotions

end

/-
Fixed morphisms of a linear category in both directions.
-/
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Morphisms commuting with automorphisms go both ways

In a linear category over a field of characteristic zero with finite-dimensional spaces of
morphisms, let a non-zero morphism `θ : x ⟶ y` commute with isomorphisms `A x ≅ B x` and
`A y ≅ B y` for fully faithful linear functors `A` and `B`, as with automorphisms of `x` and `y`,
and have a partner `η` with `θ η θ = θ`. Then a non-zero morphism back commutes with them too: the
trace of composition with `θ η` is a non-zero invariant functional of `η`.

## Main results

* `FusionFieldTheory.exists_fixed_reverse`: **the morphism back.**
* `FusionFieldTheory.exists_two_twisted_symm`: two commuting morphisms go both ways in equivalent
  categories.
* `FusionFieldTheory.exists_two_commuting_symm`: so for commuting with automorphisms.
-/

open CategoryTheory

namespace FusionFieldTheory

universe w v v' u u'

variable {k : Type w} [Field k]

/-- An endomorphism of a finite-dimensional space with a non-zero invariant functional has a
non-zero fixed vector. -/
theorem exists_fixed_of_dual_fixed {V : Type v} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (T : V →ₗ[k] V) {φ : Module.Dual k V} (hφ : φ ≠ 0) (h : φ ∘ₗ T = φ) :
    ∃ a, a ≠ 0 ∧ T a = a := by
  by_contra hne
  have hinj : Function.Injective (T - LinearMap.id : V →ₗ[k] V) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun h0 => hne ⟨a, h0, ?_⟩
    exact sub_eq_zero.1 (by simpa using ha)
  refine hφ (LinearMap.ext fun b => ?_)
  obtain ⟨a, rfl⟩ := (LinearMap.injective_iff_surjective.1 hinj) b
  simpa [sub_eq_zero] using LinearMap.congr_fun h a

variable [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [∀ a b : C, Module.Finite k (a ⟶ b)]

/-- The trace of composition with an idempotent which is not zero is not zero. -/
theorem trace_leftComp_ne_zero {x : C} {e : x ⟶ x} (he : e ≫ e = e) (h₀ : e ≠ 0) :
    LinearMap.trace k (x ⟶ x) (Linear.leftComp k x e) ≠ 0 := by
  have hp : IsIdempotentElem (Linear.leftComp k x e) :=
    LinearMap.ext fun z => by simp [← Category.assoc, he]
  rw [LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _ hp), Nat.cast_ne_zero]
  intro h
  have hb : Linear.leftComp k x e e ∈ (⊥ : Submodule k (x ⟶ x)) :=
    Submodule.finrank_eq_zero.1 h ▸ LinearMap.mem_range_self _ e
  exact h₀ (he ▸ (Submodule.mem_bot k).1 hb)

variable {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] (A B : C ⥤ C')
  [A.Additive] [A.Linear k] [A.Full] [A.Faithful]
  [B.Additive] [B.Linear k] [B.Full] [B.Faithful]

include k in
/-- **A fixed morphism back.** A non-zero regular morphism commuting with isomorphisms between
the images of its ends gives a non-zero morphism back commuting with them. -/
theorem exists_fixed_reverse {x y : C} (α : A.obj x ≅ B.obj x) (β : A.obj y ≅ B.obj y)
    {θ : x ⟶ y} (hθ : θ ≠ 0) (hreg : ∃ η : y ⟶ x, θ ≫ η ≫ θ = θ)
    (hfix : A.map θ ≫ β.hom = α.hom ≫ B.map θ) :
    ∃ η : y ⟶ x, η ≠ 0 ∧ A.map η ≫ α.hom = β.hom ≫ B.map η := by
  let eA : ∀ a b : C, (a ⟶ b) ≃ₗ[k] (A.obj a ⟶ A.obj b) := fun a b =>
    LinearEquiv.ofBijective (A.mapLinearMap k) ⟨A.map_injective, A.map_surjective⟩
  let eB : ∀ a b : C, (a ⟶ b) ≃ₗ[k] (B.obj a ⟶ B.obj b) := fun a b =>
    LinearEquiv.ofBijective (B.mapLinearMap k) ⟨B.map_injective, B.map_surjective⟩
  let T : (y ⟶ x) →ₗ[k] (y ⟶ x) := ((eB y x).symm.toLinearMap ∘ₗ
    Linear.leftComp k (B.obj x) β.inv ∘ₗ Linear.rightComp k (A.obj y) α.hom) ∘ₗ
      (eA y x).toLinearMap
  let U : (x ⟶ x) ≃ₗ[k] (x ⟶ x) :=
    (eA x x).trans ((Linear.homCongr k α α).trans (eB x x).symm)
  have hT : ∀ η, B.map (T η) = β.inv ≫ A.map η ≫ α.hom :=
    fun η => (eB y x).apply_symm_apply _
  have hU : ∀ z, B.map (U z) = α.inv ≫ A.map z ≫ α.hom := fun z =>
    ((eB x x).apply_symm_apply _).trans
      ((Linear.homCongr_apply k α α _).trans (Category.assoc _ _ _))
  let φ : Module.Dual k (y ⟶ x) :=
    LinearMap.trace k (x ⟶ x) ∘ₗ (Linear.comp x x x) ∘ₗ Linear.leftComp k x θ
  have hφ : ∀ η : y ⟶ x, φ η = LinearMap.trace k (x ⟶ x) (Linear.leftComp k x (θ ≫ η)) :=
    fun η => congrArg (LinearMap.trace k (x ⟶ x)) (LinearMap.ext fun z => rfl)
  obtain ⟨η₀, hη₀⟩ := hreg
  have h₀ : φ ≠ 0 := fun c => by
    refine trace_leftComp_ne_zero (k := k) (e := θ ≫ η₀) ?_ (fun e => hθ ?_) ?_
    · rw [← Category.assoc, Category.assoc θ η₀ θ, hη₀]
    · rw [← hη₀, ← Category.assoc, e, Limits.zero_comp]
    · rw [← hφ, c, LinearMap.zero_apply]
  have hmul : ∀ η, θ ≫ T η = U (θ ≫ η) := fun η => B.map_injective (by
    rw [B.map_comp, hT, hU, A.map_comp, (Iso.eq_inv_comp α).2 hfix.symm]
    simp)
  have hφT : φ ∘ₗ T = φ := LinearMap.ext fun η => by
    rw [LinearMap.comp_apply, hφ, hφ, ← LinearMap.trace_conj' (Linear.leftComp k x (θ ≫ η)) U,
      hmul]
    refine congrArg _ (LinearMap.ext fun z => B.map_injective ?_)
    have hz := hU (U.symm z)
    rw [LinearEquiv.apply_symm_apply] at hz
    rw [LinearEquiv.conj_apply]
    simp [hU, hz]
  obtain ⟨η, hη, hfixη⟩ := exists_fixed_of_dual_fixed T h₀ hφT
  exact ⟨η, hη, (Iso.inv_comp_eq β).1 ((hT η).symm.trans (congrArg B.map hfixη))⟩

include k in
/-- **Two commuting morphisms go both ways.** In categories equivalent to linear ones, with
functors equivalent to fully faithful linear ones, two different morphisms commuting with
isomorphisms between the images of their ends give two back, when the morphisms are regular. -/
theorem exists_two_twisted_symm {H K : Type*} [Category H] [Category K] (T : C ⥤ H)
    [T.IsEquivalence] (T' : C' ⥤ K) [T'.IsEquivalence] (A' B' : H ⥤ K) (eA : A ⋙ T' ≅ T ⋙ A')
    (eB : B ⋙ T' ≅ T ⋙ B') (hreg : ∀ {x y : C} (θ : x ⟶ y), ∃ η : y ⟶ x, θ ≫ η ≫ θ = θ)
    {P Q : H} (μ : A'.obj P ≅ B'.obj P) (ν : A'.obj Q ≅ B'.obj Q)
    (h : ∃ θ θ' : P ⟶ Q, θ ≠ θ' ∧ A'.map θ ≫ ν.hom = μ.hom ≫ B'.map θ ∧
      A'.map θ' ≫ ν.hom = μ.hom ≫ B'.map θ') :
    ∃ θ θ' : Q ⟶ P, θ ≠ θ' ∧ A'.map θ ≫ μ.hom = ν.hom ≫ B'.map θ ∧
      A'.map θ' ≫ μ.hom = ν.hom ≫ B'.map θ' := by
  let p := T.objObjPreimageIso P
  let q := T.objObjPreimageIso Q
  let α := T'.preimageIso (eA.app _ ≪≫ A'.mapIso p ≪≫ μ ≪≫ B'.mapIso p.symm ≪≫ (eB.app _).symm)
  let β := T'.preimageIso (eA.app _ ≪≫ A'.mapIso q ≪≫ ν ≪≫ B'.mapIso q.symm ≪≫ (eB.app _).symm)
  obtain ⟨θ, θ', hne, e, e'⟩ := h
  have natA : ∀ {a b : C} (f : a ⟶ b),
      T'.map (A.map f) ≫ eA.hom.app b = eA.hom.app a ≫ A'.map (T.map f) :=
    fun f => eA.hom.naturality f
  have natB : ∀ {a b : C} (f : a ⟶ b),
      T'.map (B.map f) ≫ eB.hom.app b = eB.hom.app a ≫ B'.map (T.map f) :=
    fun f => eB.hom.naturality f
  let E := fun t : P ⟶ Q => T.preimage (p.hom ≫ t ≫ q.inv)
  have hE : ∀ t, A'.map t ≫ ν.hom = μ.hom ≫ B'.map t →
      A.map (E t) ≫ β.hom = α.hom ≫ B.map (E t) := fun t ht => T'.map_injective <| by
    rw [← cancel_mono (eB.hom.app _), T'.map_comp, T'.map_comp, Category.assoc (T'.map α.hom),
      natB]
    simp [E, α, β, reassoc_of% natA (E t), reassoc_of% ht]
  have hinj : Function.Injective E := fun s t he => by
    simpa [E] using congrArg T.map he
  obtain ⟨x, hx, hfix⟩ : ∃ x, x ≠ 0 ∧ A.map x ≫ β.hom = α.hom ≫ B.map x := by
    by_cases h₀ : E θ = 0
    · exact ⟨E θ', fun c => hne (hinj (h₀.trans c.symm)), hE _ e'⟩
    · exact ⟨E θ, h₀, hE _ e⟩
  obtain ⟨η, hη, hfix'⟩ := exists_fixed_reverse (k := k) A B α β hx (hreg x) hfix
  have back : ∀ z, A.map z ≫ α.hom = β.hom ≫ B.map z →
      A'.map (q.inv ≫ T.map z ≫ p.hom) ≫ μ.hom = ν.hom ≫ B'.map (q.inv ≫ T.map z ≫ p.hom) :=
    fun z hz => by
      have e := congrArg T'.map hz
      rw [← cancel_mono (eB.hom.app _), T'.map_comp, T'.map_comp, Category.assoc (T'.map β.hom),
        natB] at e
      simp [α, β, reassoc_of% natA z] at e
      have e' := congrArg (fun t => A'.map q.inv ≫ t ≫ B'.map p.hom) e
      simpa using e'
  refine ⟨_, _, fun c => hη (T.map_injective ((cancel_mono p.hom).1 ((cancel_epi q.inv).1 c))),
    back η hfix', back 0 ?_⟩
  rw [A.map_zero, B.map_zero, Limits.comp_zero, Limits.zero_comp]

include k in
/-- **Two commuting morphisms go both ways.** In a category equivalent to a linear one with
regular morphisms, two different morphisms commuting with automorphisms of their ends give two
back. -/
theorem exists_two_commuting_symm {H : Type*} [Category H] (T : C ⥤ H) [T.IsEquivalence]
    (hreg : ∀ {x y : C} (θ : x ⟶ y), ∃ η : y ⟶ x, θ ≫ η ≫ θ = θ) {P Q : H} (μ : P ≅ P)
    (ν : Q ≅ Q)
    (h : ∃ θ θ' : P ⟶ Q, θ ≠ θ' ∧ μ.hom ≫ θ = θ ≫ ν.hom ∧ μ.hom ≫ θ' = θ' ≫ ν.hom) :
    ∃ θ θ' : Q ⟶ P, θ ≠ θ' ∧ ν.hom ≫ θ = θ ≫ μ.hom ∧ ν.hom ≫ θ' = θ' ≫ μ.hom := by
  obtain ⟨θ, θ', hne, e, e'⟩ := h
  obtain ⟨η, η', hne', f, f'⟩ := exists_two_twisted_symm (k := k) (𝟭 C) (𝟭 C) T T (𝟭 H) (𝟭 H)
    T.leftUnitor T.leftUnitor hreg μ ν ⟨θ, θ', hne, e.symm, e'.symm⟩
  exact ⟨η, η', hne', f.symm, f'.symm⟩

end FusionFieldTheory

import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Components of coproducts

Let `c` be the coproduct of two copies of a point `w` of a prestack. If two points of a field with
values in `w` are joined to a pair of points that is given by a map from `c` to `w`, then these maps
meet all components of `c`. We show this over a closed subset of the second copy.

## Main result

* `DerivedGeometry.ClassicalPrestack.exists_ker_sup_ne_top`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w c : X.obj} {m n : w ⟶ c}

/-- Let `c` be the coproduct of two copies of `w`. If all pairs of maps from `w` to a point over an
algebraically closed field, the second of them in a closed subset, are joined, within the subset, to
pairs that factor through one of the maps `e : c ⟶ w`, then these meet all components of the inverse
image of the subset. -/
theorem exists_ker_sup_ne_top
    (hc : ∀ {y : X.obj} (f g : w ⟶ y), ∃! h : c ⟶ y, m ≫ h = f ∧ n ≫ h = g)
    {I : Ideal (X.p.obj w)} {E : Set (c ⟶ w)}
    (hE : ∀ {y : X.obj} (_ : IsField (X.p.obj y)) (_ : ∀ p : Polynomial (X.p.obj y),
      p.natDegree ≠ 0 → ∃ a, p.eval a = 0) (f g : w ⟶ y), I ≤ RingHom.ker (X.p.map g).hom →
      ∃ (t : X.obj) (_ : IsDomain (X.p.obj t)) (f' g' : w ⟶ t) (r₁ r₀ : t ⟶ y),
        I ≤ RingHom.ker (X.p.map g').hom ∧ f' ≫ r₁ = f ∧ g' ≫ r₁ = g ∧
          ∃ e ∈ E, ∃ h : w ⟶ y, f' ≫ r₀ = m ≫ e ≫ h ∧ g' ≫ r₀ = n ≫ e ≫ h)
    {q : Ideal (X.p.obj c)} (hq : q ∈ (I.map (X.p.map n).hom).minimalPrimes) :
    ∃ e ∈ E, q ⊔ RingHom.ker (X.p.map e).hom ≠ ⊤ := by
  have := hq.1.1
  let K := AlgebraicClosure (FractionRing (X.p.obj c ⧸ q))
  obtain ⟨y, h₁, e, hh₁⟩ := X.exists_lift_iso c (S := .of k K) (CommAlgCat.ofHom
    ((IsScalarTower.toAlgHom k (X.p.obj c ⧸ q) K).comp (Ideal.Quotient.mkₐ k q)))
  let ε : K ≃ₐ[k] X.p.obj y := CommAlgCat.algEquivOfIso e
  have hinj : Function.Injective (algebraMap (X.p.obj c ⧸ q) K) := by
    rw [IsScalarTower.algebraMap_eq _ (FractionRing (X.p.obj c ⧸ q)) K]
    exact (algebraMap (FractionRing (X.p.obj c ⧸ q)) K).injective.comp
      (IsFractionRing.injective _ _)
  have hker (a) : (X.p.map h₁).hom a = 0 ↔ a ∈ q := by
    have h1 : (X.p.map h₁).hom a = ε (algebraMap (X.p.obj c ⧸ q) K (Ideal.Quotient.mk q a)) := by
      rw [hh₁]
      rfl
    rw [h1, map_eq_zero_iff _ ε.injective, map_eq_zero_iff _ hinj, Ideal.Quotient.eq_zero_iff_mem]
  have hroot (p : Polynomial (X.p.obj y)) (hp : p.natDegree ≠ 0) : ∃ a, p.eval a = 0 := by
    let P : Polynomial K := p.map ε.symm.toRingEquiv.toRingHom
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P fun h => hp (by
      rw [← Polynomial.natDegree_map_eq_of_injective ε.symm.injective p]
      exact Polynomial.natDegree_eq_of_degree_eq_some h)
    refine ⟨ε a, ?_⟩
    have h1 : P.map ε.toRingEquiv.toRingHom = p := by
      rw [Polynomial.map_map]
      convert Polynomial.map_id
      ext x
      exact ε.apply_symm_apply x
    rw [← h1]
    exact (Polynomial.eval_map_apply _ _).trans ((congrArg ε ha).trans (map_zero ε))
  have hIg : I ≤ RingHom.ker (X.p.map (n ≫ h₁)).hom := fun a ha => by
    rw [Functor.map_comp]
    exact (hker _).2 (hq.1.2 (Ideal.mem_map_of_mem _ ha))
  obtain ⟨t, _, f', g', r₁, r₀, hI, hf, hg, e', he', h, hf₀, hg₀⟩ := hE (y := y)
    (ε.toMulEquiv.symm.isField (Field.toIsField K)) hroot (m ≫ h₁) (n ≫ h₁) hIg
  obtain ⟨v, ⟨hmv, hnv⟩, -⟩ := hc f' g'
  have h1 : v ≫ r₁ = h₁ := (hc (m ≫ h₁) (n ≫ h₁)).unique
    ⟨by rw [← Category.assoc, hmv, hf], by rw [← Category.assoc, hnv, hg]⟩ ⟨rfl, rfl⟩
  have h0 : v ≫ r₀ = e' ≫ h := (hc (f' ≫ r₀) (g' ≫ r₀)).unique
    ⟨by rw [← Category.assoc, hmv], by rw [← Category.assoc, hnv]⟩ ⟨hf₀.symm, hg₀.symm⟩
  have hqv : q ≤ RingHom.ker (X.p.map v).hom := by
    refine hq.2 ⟨RingHom.ker_isPrime _, Ideal.map_le_iff_le_comap.2 fun a ha => ?_⟩ fun a ha => ?_
    · have h2 := hI ha
      rw [← hnv, Functor.map_comp] at h2
      exact h2
    · rw [← hker, ← h1, Functor.map_comp]
      exact (congrArg (X.p.map r₁).hom ha).trans (map_zero _)
  refine ⟨e', he', fun htop => ?_⟩
  have h2 : q ⊔ RingHom.ker (X.p.map e').hom ≤ RingHom.ker (X.p.map (v ≫ r₀)).hom := by
    refine sup_le (fun a ha => ?_) fun a ha => ?_
    · rw [Functor.map_comp]
      exact (congrArg (X.p.map r₀).hom (hqv ha)).trans (map_zero _)
    · rw [h0, Functor.map_comp]
      exact (congrArg (X.p.map h).hom ha).trans (map_zero _)
  have h3 : ε 1 = 0 := by
    rw [map_one, ← map_one (X.p.map (v ≫ r₀)).hom]
    exact h2 (htop ▸ Submodule.mem_top)
  exact one_ne_zero ((map_eq_zero_iff _ ε.injective).1 h3)

end DerivedGeometry.ClassicalPrestack

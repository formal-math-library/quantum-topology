import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Charts that are connected along a closed subset

Two maps from a chart of a prestack to a rational point of one class can be joined to a pair of
equal maps. If the chart has a coproduct with itself, this says that the diagonal meets its
components.

## Main definition

* `DerivedGeometry.ClassicalPrestack.IsConnectedAlong`

## Main result

* `DerivedGeometry.ClassicalPrestack.IsConnectedAlong.ker_sup_ne_top`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w : X.obj}

/-- Pairs of maps from `w` to a rational point, the second of them in the closed subset `I`, are
joined, in the subset, to pairs of equal maps. -/
def IsConnectedAlong (w : X.obj) (I : Ideal (X.p.obj w)) : Prop :=
  ∀ ⦃y : X.obj⦄, Function.Bijective (algebraMap k (X.p.obj y)) → ∀ f g : w ⟶ y,
    I ≤ RingHom.ker (X.p.map g).hom → ∃ (t : X.obj) (f' g' : w ⟶ t) (r₁ r₀ : t ⟶ y),
      IsDomain (X.p.obj t) ∧ I ≤ RingHom.ker (X.p.map g').hom ∧ f' ≫ r₁ = f ∧ g' ≫ r₁ = g ∧
        f' ≫ r₀ = g' ≫ r₀

/-- A minimal prime over an ideal in an algebra of finite type is the only one in some maximal
ideal. -/
private theorem exists_isMaximal_forall_eq {A : Type*} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {J q : Ideal A} (hq : q ∈ J.minimalPrimes) :
    ∃ M : Ideal A, M.IsMaximal ∧ q ≤ M ∧ ∀ p ∈ J.minimalPrimes, p ≤ M → p = q := by
  classical
  have := hq.1.1
  have := Algebra.FiniteType.isNoetherianRing k A
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  let s := (J.finite_minimalPrimes_of_isNoetherianRing A).toFinset.erase q
  obtain ⟨x, hx, hxq⟩ : ∃ x ∈ s.inf id, x ∉ q := by
    refine SetLike.not_le_iff_exists.1 fun h => ?_
    obtain ⟨p, hp, hpq⟩ := (Ideal.IsPrime.inf_le' ‹_›).1 h
    simp only [s, Finset.mem_erase, Set.Finite.mem_toFinset] at hp
    exact hp.1 (hpq.antisymm (hq.2 hp.2.1 hpq))
  have h1 : q.jacobson = q := IsJacobsonRing.out ‹_› (Ideal.IsPrime.isRadical ‹_›)
  rw [← h1, Ideal.jacobson, Submodule.mem_sInf] at hxq
  push Not at hxq
  obtain ⟨M, ⟨hqM, hM⟩, hxM⟩ := hxq
  exact ⟨M, hM, hqM, fun p hp hpM => by_contra fun hpq => hxM (hpM
    (Finset.inf_le (s := s) (f := id) (b := p) (by simp [s, hpq, hp]) hx))⟩

/-- **The diagonal meets all components** of the inverse image of the subset. -/
theorem IsConnectedAlong.ker_sup_ne_top [IsAlgClosed k] {c : X.obj}
    [Algebra.FiniteType k (X.p.obj c)] {m n : w ⟶ c}
    (hc : ∀ {y : X.obj} (f g : w ⟶ y), ∃! h : c ⟶ y, m ≫ h = f ∧ n ≫ h = g)
    {I : Ideal (X.p.obj w)} (h : IsConnectedAlong w I) {e : c ⟶ w} (hm : m ≫ e = 𝟙 w)
    (hn : n ≫ e = 𝟙 w) {q : Ideal (X.p.obj c)}
    (hq : q ∈ (I.map (X.p.map n).hom).minimalPrimes) : q ⊔ RingHom.ker (X.p.map e).hom ≠ ⊤ := by
  obtain ⟨M, hM, hqM, hM'⟩ := exists_isMaximal_forall_eq (k := k) hq
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType k (X.p.obj c ⧸ M) :=
    (inferInstance : Algebra.FiniteType k (X.p.obj c)).of_surjective (Ideal.Quotient.mkₐ k M)
      (Ideal.Quotient.mkₐ_surjective k M)
  have : Module.Finite k (X.p.obj c ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  obtain ⟨y, h₁, i, hh₁⟩ := X.exists_lift_iso c (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k M))
  let ε : (X.p.obj c ⧸ M) ≃ₐ[k] X.p.obj y := CommAlgCat.algEquivOfIso i
  have hker (a) : (X.p.map h₁).hom a = 0 ↔ a ∈ M := by
    have h1 : (X.p.map h₁).hom a = ε (Ideal.Quotient.mk M a) := by
      rw [hh₁]
      rfl
    rw [h1, map_eq_zero_iff _ ε.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hy : Function.Bijective (algebraMap k (X.p.obj y)) := by
    have h1 := ε.bijective.comp (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
      (K := X.p.obj c ⧸ M))
    exact (funext fun a => ε.commutes a : ε ∘ algebraMap k _ = algebraMap k (X.p.obj y)) ▸ h1
  obtain ⟨t, f', g', r₁, r₀, _, hI, hf, hg, h0⟩ := h hy (m ≫ h₁) (n ≫ h₁) fun a ha => by
    rw [Functor.map_comp]
    exact (hker _).2 (hqM (hq.1.2 (Ideal.mem_map_of_mem _ ha)))
  obtain ⟨v, ⟨hmv, hnv⟩, -⟩ := hc f' g'
  have h1 : v ≫ r₁ = h₁ := (hc (m ≫ h₁) (n ≫ h₁)).unique
    ⟨by rw [← Category.assoc, hmv, hf], by rw [← Category.assoc, hnv, hg]⟩ ⟨rfl, rfl⟩
  have h2 : v ≫ r₀ = e ≫ f' ≫ r₀ := (hc (f' ≫ r₀) (g' ≫ r₀)).unique
    ⟨by rw [← Category.assoc, hmv], by rw [← Category.assoc, hnv]⟩
    ⟨by rw [← Category.assoc, hm, Category.id_comp],
      by rw [← Category.assoc, hn, Category.id_comp, h0]⟩
  have := RingHom.ker_isPrime (X.p.map v).hom
  obtain ⟨p, hp, hpv⟩ := Ideal.exists_minimalPrimes_le (I := I.map (X.p.map n).hom)
    (J := RingHom.ker (X.p.map v).hom) (Ideal.map_le_iff_le_comap.2 fun a ha => by
      have h3 := hI ha
      rw [← hnv, Functor.map_comp] at h3
      exact h3)
  obtain rfl : p = q := hM' p hp fun a ha => by
    rw [← hker, ← h1, Functor.map_comp]
    exact (congrArg (X.p.map r₁).hom (hpv ha)).trans (map_zero _)
  intro htop
  have h3 : p ⊔ RingHom.ker (X.p.map e).hom ≤ RingHom.ker (X.p.map (v ≫ r₀)).hom := by
    refine sup_le (fun a ha => ?_) fun a ha => ?_
    · rw [Functor.map_comp]
      exact (congrArg (X.p.map r₀).hom (hpv ha)).trans (map_zero _)
    · rw [h2, Functor.map_comp]
      exact (congrArg (X.p.map (f' ≫ r₀)).hom ha).trans (map_zero _)
  have h4 : ε 1 = 0 := by
    rw [map_one, ← map_one (X.p.map (v ≫ r₀)).hom]
    exact h3 (htop ▸ Submodule.mem_top)
  exact one_ne_zero ((map_eq_zero_iff _ ε.injective).1 h4)

end DerivedGeometry.ClassicalPrestack

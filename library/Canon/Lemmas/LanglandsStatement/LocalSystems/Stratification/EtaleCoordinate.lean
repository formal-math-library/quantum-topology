import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.Leibniz
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Infinitesimally close points in an étale coordinate

Let `B` be formally étale over `k[X]` with coordinate `t`, over a ring `k` of characteristic
zero. It has exactly one derivation `∂` with `∂ t = 1`, and two homomorphisms `B → A` that differ
by nilpotents are equal as soon as they agree at `t`; so the point near `f` with coordinate
`f t + e` is the Taylor transport of `∂` by `e` along `f`. The formal groupoid of the de Rham space
of an affine curve is thereby the additive formal group acting through `∂`.

## Main results

* `DerivedGeometry.DeRhamLine.existsUnique_derivation_coordinate`: the vector field `∂`.
* `DerivedGeometry.DeRhamLine.algHom_ext_of_isNilpotent_sub`: rigidity of close points.
* `DerivedGeometry.DeRhamLine.eq_taylor_of_isNilpotent_sub`: a close point is a Taylor transport.
-/

open Polynomial

namespace DerivedGeometry.DeRhamLine

universe u v w

variable {k : Type u} [CommRing k] {B : Type v} [CommRing B] [Algebra k B] [Algebra k[X] B]
  [IsScalarTower k k[X] B] [Algebra.FormallyEtale k[X] B]

/-- An étale coordinate has exactly one dual vector field. -/
theorem existsUnique_derivation_coordinate :
    ∃! D : Derivation k B B, D (algebraMap k[X] B X) = 1 := by
  let φ : Ω[B⁄k] →ₗ[B] B :=
    (((Algebra.linearMap k[X] B).comp (KaehlerDifferential.polynomialEquiv k).toLinearMap
      ).liftBaseChange B).comp
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] B).symm.toLinearMap
  refine ⟨φ.compDer (KaehlerDifferential.D k B), ?_, fun D hD => ?_⟩
  · simp [φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      KaehlerDifferential.polynomialEquiv_D]
  · obtain ⟨h₁, h₂⟩ :
        D.liftKaehlerDifferential (KaehlerDifferential.D k B (algebraMap k[X] B X)) = 1 ∧
          φ (KaehlerDifferential.D k B (algebraMap k[X] B X)) = 1 :=
      ⟨(D.liftKaehlerDifferential_comp_D _).trans hD, by
        simp [φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
          KaehlerDifferential.polynomialEquiv_D]⟩
    have hlift : D.liftKaehlerDifferential = φ := by
      apply LinearMap.ext
      intro w
      obtain ⟨z, rfl⟩ :=
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] B).surjective w
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b z =>
        obtain ⟨p, rfl⟩ := (KaehlerDifferential.polynomialEquiv k).symm.surjective z
        rw [KaehlerDifferential.polynomialEquiv_symm]
        simp only [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
          KaehlerDifferential.mapBaseChange_tmul, map_smul, LinearMap.map_smul_of_tower,
          KaehlerDifferential.map_D, h₁, h₂]
    ext b
    change D b = φ (KaehlerDifferential.D k B b)
    rw [← hlift, Derivation.liftKaehlerDifferential_comp_D]

variable {A : Type w} [CommRing A] [Algebra k A]

/-- Two homomorphisms congruent modulo a nilpotent ideal that agree at the coordinate are equal. -/
theorem algHom_ext_of_nilpotent_ideal {f g : B →ₐ[k] A} {I : Ideal A} (hI : IsNilpotent I)
    (hclose : ∀ b, f b - g b ∈ I) (ht : f (algebraMap k[X] B X) = g (algebraMap k[X] B X)) :
    f = g := by
  let : Algebra k[X] A := (f.toRingHom.comp (algebraMap k[X] B)).toAlgebra
  have hfg : f.comp (IsScalarTower.toAlgHom k k[X] B) = g.comp (IsScalarTower.toAlgHom k k[X] B) :=
    Polynomial.algHom_ext ht
  let f' : B →ₐ[k[X]] A := { f.toRingHom with commutes' := fun _ => rfl }
  let g' : B →ₐ[k[X]] A :=
    { g.toRingHom with commutes' := fun p => (DFunLike.congr_fun hfg p).symm }
  have h : f' = g' := Algebra.FormallyUnramified.lift_unique I hI f' g'
    (AlgHom.ext fun b => (Ideal.Quotient.eq).2 (hclose b))
  exact AlgHom.ext fun b => DFunLike.congr_fun h b

omit [Algebra k[X] B] [IsScalarTower k k[X] B] [Algebra.FormallyEtale k[X] B] in
/-- For an algebra of finite type, differences by nilpotents lie in one nilpotent ideal. -/
theorem exists_nilpotent_ideal_of_isNilpotent_sub [Algebra.FiniteType k B] (f g : B →ₐ[k] A)
    (h : ∀ b, IsNilpotent (f b - g b)) :
    ∃ I : Ideal A, IsNilpotent I ∧ ∀ b, f b - g b ∈ I := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k B›.out
  let I : Ideal A := Ideal.span ((fun b => f b - g b) '' s)
  refine ⟨I, (Ideal.FG.isNilpotent_iff_le_nilradical
    (Submodule.fg_span ((s : Set B).toFinite.image _))).2 ?_, fun b => ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨b, -, rfl⟩
    exact h b
  · have hb : b ∈ Algebra.adjoin k (s : Set B) := by rw [hs]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact Ideal.subset_span ⟨x, hx, rfl⟩
    | algebraMap r => simp
    | add x y _ _ hx hy => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact I.mul_sub_mul_mem hx hy

/-- Two homomorphisms out of an algebra of finite type that differ by nilpotents and agree at the
coordinate are equal. -/
theorem algHom_ext_of_isNilpotent_sub [Algebra.FiniteType k B] {f g : B →ₐ[k] A}
    (h : ∀ b, IsNilpotent (f b - g b))
    (ht : f (algebraMap k[X] B X) = g (algebraMap k[X] B X)) : f = g := by
  obtain ⟨I, hI, hclose⟩ := exists_nilpotent_ideal_of_isNilpotent_sub f g h
  exact algHom_ext_of_nilpotent_ideal hI hclose ht

/-- A point infinitesimally close to `f` is the Taylor transport along `f` of the coordinate
vector field by the difference of the coordinates. -/
theorem eq_taylor_of_isNilpotent_sub [Algebra ℚ A] [Algebra.FiniteType k B]
    {D : Derivation k B B} (hD : D (algebraMap k[X] B X) = 1) {f g : B →ₐ[k] A}
    (h : ∀ b, IsNilpotent (f b - g b)) (b : B) :
    g b = taylor (D : B →ₗ[k] B) (g (algebraMap k[X] B X) - f (algebraMap k[X] B X))
      f.toLinearMap b := by
  set e := g (algebraMap k[X] B X) - f (algebraMap k[X] B X) with he_def
  have he : IsNilpotent e := by
    rw [he_def, ← neg_sub]
    exact (h _).neg
  obtain ⟨τ, hτ⟩ := exists_algHom_eq_taylor D f he
  obtain ⟨p, hp⟩ := he
  have hp' : e ^ (p + 2) = 0 := pow_eq_zero_of_le (by omega) hp
  have hclose : ∀ b, IsNilpotent (τ b - f b) := fun b => by
    rw [hτ, taylor_apply _ (pow_eq_zero_of_le p.le_succ hp), Finset.sum_range_succ']
    simp only [pow_zero, Module.End.one_apply, dividedPow_zero, one_smul, AlgHom.toLinearMap_apply,
      add_sub_cancel_right]
    refine (mem_nilradical.1 (Ideal.sum_mem _ fun i _ => ?_))
    refine Ideal.mul_mem_right _ _ ?_
    rw [dividedPow, pow_succ, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (mem_nilradical.2 ⟨p, hp⟩)
  have ht : τ (algebraMap k[X] B X) = g (algebraMap k[X] B X) := by
    rw [hτ, taylor_apply _ hp', Finset.sum_range_succ', Finset.sum_range_succ']
    simp [dividedPow, pow_succ, hD, he_def]
  have := algHom_ext_of_isNilpotent_sub (fun b => ?_) ht.symm
  · rw [this, hτ]
  · have hsub : g b - τ b = (f b - τ b) - (f b - g b) := by ring
    rw [hsub]
    exact (Commute.all _ _).isNilpotent_sub (neg_sub (τ b) (f b) ▸ (hclose b).neg) (h b)

end DerivedGeometry.DeRhamLine

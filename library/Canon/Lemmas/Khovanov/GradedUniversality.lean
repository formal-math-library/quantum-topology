/-
Universality of Khovanov's graded rank two Frobenius system.
-/
import Canon.Frobenius.BaseChange
import Canon.Khovanov.UniversalSystem
import Canon.Lemmas.Frobenius.QuadraticBaseChange
import Canon.Lemmas.Frobenius.RankTwoExistence

/-!
# Graded rank two systems are base changes of `F₅`

A graded Frobenius system with a splitting element `x` of degree two and trace one, and with trace
zero at `1`, is a base change of Khovanov's universal system in exactly one way that takes `X` to
`x`, and this base change respects the degrees.

## Main results

* `KhovanovB.existsUnique_gradedBaseChange`: the universal property of the graded system `F₅`.
-/

open CategoryTheory Coalgebra
open scoped TensorProduct QuadraticAlgebra

namespace KhovanovB

universe u

variable {R : Type u} [CommRing R]

/-- A homomorphism that takes `h` and `t` to elements of degrees `2` and `4` respects the degrees.
-/
theorem map_mem_of_mem_universalGrading {𝒜 : ℤ → AddSubgroup R} [SetLike.GradedMonoid 𝒜]
    {ψ : UniversalRing →+* R} (hh : ψ universalH ∈ 𝒜 2) (ht : ψ universalT ∈ 𝒜 4) {n : ℤ}
    {p : UniversalRing} (hp : p ∈ universalGrading n) : ψ p ∈ 𝒜 n := by
  rw [p.as_sum, map_sum]
  refine sum_mem fun m hm => ?_
  have hw := hp (MvPolynomial.mem_support_iff.1 hm)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, map_mul, map_pow, map_pow]
  have hc : ψ (MvPolynomial.C (p.coeff m)) = p.coeff m • (1 : R) := by
    rw [zsmul_one]
    exact map_intCast (ψ.comp MvPolynomial.C) _
  rw [hc, smul_mul_assoc, one_mul]
  refine zsmul_mem ?_ _
  have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded (m 0) hh)
    (SetLike.pow_mem_graded (m 1) ht)
  convert h using 2
  rw [← hw, Finsupp.weight_apply,
    Finsupp.sum_fintype m (fun i c => c • ![(2 : ℤ), 4] i) fun _ => zero_smul _ _, Fin.sum_univ_two]
  rfl

/-- **Universal property of the graded system `F₅`.**  Let `F` be a graded Frobenius system of
degree two over `R`, free on `1` and an element `x` of degree two, with `ε 1 = 0` and `ε x = 1`.
There is exactly one homomorphism `φ` from the algebra of `F₅` to that of `F` with `φ X = x` that
realises `F` as the base change of `F₅` along a homomorphism `ψ` from `ℤ[h, t]` to `R`, and both
homomorphisms respect the degrees. -/
theorem existsUnique_gradedBaseChange (F : GradedFrobeniusSystem.{u, u} R 2)
    {x : F.toSystem.carrier} (hx : x ∈ F.grading 2)
    (hb : Function.Bijective fun p : R × R => p.1 • (1 : F.toSystem.carrier) + p.2 • x)
    (h₁ : (counit (1 : F.toSystem.carrier) : R) = 0) (h₂ : (counit x : R) = 1) :
    ∃! φ : universalRankTwo.toSystem.carrier →+* F.toSystem.carrier,
      φ (ω : QuadraticAlgebra UniversalRing universalT universalH) = x ∧
      (∀ n, ∀ a ∈ universalRankTwo.grading n, φ a ∈ F.grading n) ∧
      ∃ ψ : UniversalRing →+* R,
        (∀ r, φ (algebraMap _ _ r) = algebraMap _ _ (ψ r)) ∧
        (∀ a, (counit (φ a) : R) = ψ (counit a)) ∧
        (∀ n, ∀ r ∈ universalRankTwo.ringGrading n, ψ r ∈ F.ringGrading n) ∧
        Nonempty (universalRankTwo.toSystem.baseChange ψ ≅ F.toSystem) := by
  have := F.graded
  have := F.ringGraded
  -- the relation of the splitting element
  obtain ⟨⟨r, s⟩, hrs⟩ := hb.2 (x * x)
  have hrs' : x * x = r • (1 : F.toSystem.carrier) + s • x := hrs.symm
  have hs : counit (R := R) (x * x) = s := by
    rw [hrs', map_add, map_smul, map_smul, h₁, h₂, smul_zero, zero_add, smul_eq_mul, mul_one]
  have hr : counit (R := R) (x * x * x) = r + s * s := by
    rw [hrs', add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_add, map_smul, map_smul, h₂, hs,
      smul_eq_mul, smul_eq_mul, mul_one]
  have hx₂ : x * x ∈ F.grading 4 := SetLike.mul_mem_graded hx hx
  have hs₂ : s ∈ F.ringGrading 2 := hs ▸ F.counit_mem 4 _ hx₂
  have hr₄ : r ∈ F.ringGrading 4 := by
    have h : r + s * s ∈ F.ringGrading 4 := hr ▸ F.counit_mem 6 _ (SetLike.mul_mem_graded hx₂ hx)
    simpa using sub_mem h (SetLike.mul_mem_graded hs₂ hs₂)
  -- the homomorphism of the ground rings
  let ψ : UniversalRing →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![s, r]
  have hψh : ψ universalH = s := by simp [ψ]
  have hψt : ψ universalT = r := by simp [ψ]
  let := ψ.toAlgebra
  -- the quadratic algebra of the two parameters
  let g : QuadraticAlgebra R (ψ universalT) (ψ universalH) ≃ₐ[R] F.toSystem.carrier :=
    AlgEquiv.ofBijective (QuadraticAlgebra.lift ⟨x, by rw [hψt, hψh, hrs']⟩)
      ⟨fun a b h => by
        have := hb.1 (a₁ := (a.re, a.im)) (a₂ := (b.re, b.im)) h
        exact QuadraticAlgebra.ext (congrArg Prod.fst this) (congrArg Prod.snd this),
      fun a => by
        obtain ⟨p, hp⟩ := hb.2 a
        exact ⟨⟨p.1, p.2⟩, hp⟩⟩
  have hg : ∀ z, g z = z.re • (1 : F.toSystem.carrier) + z.im • x := fun _ => rfl
  obtain ⟨b, hb₁, hb₂⟩ := RankTwoFrobenius.exists_baseChangeEquiv (R := R) universalT universalH
  let e : (universalRankTwo.toSystem.baseChange ψ).carrier ≃ₐ[R] F.toSystem.carrier := b.trans g
  have he : ∀ a, (counit (e a) : R) = counit a := by
    intro (a : R ⊗[UniversalRing] QuadraticAlgebra UniversalRing universalT universalH)
    have hc : ∀ z, (counit (g z) : R) = z.im := fun z => by
      rw [hg, map_add, map_smul, map_smul, h₁, h₂, smul_zero, zero_add, smul_eq_mul, mul_one]
    refine (hc (b a)).trans ((hb₂ a).trans ?_)
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
    | tmul s z => rfl
    | add y z hy hz => rw [map_add, map_add, hy, hz]; exact (map_add _ y z).symm
  obtain ⟨f, -⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv e he
  obtain ⟨f', hf, hf'⟩ := FrobeniusAlgebra.exists_bialgHom_inverse f
  -- the homomorphism of the algebras
  let φ : QuadraticAlgebra UniversalRing universalT universalH →+* F.toSystem.carrier :=
    (g.toRingHom.comp b.toRingHom).comp Algebra.TensorProduct.includeRight.toRingHom
  have hφ : ∀ a, φ a = ψ a.re • (1 : F.toSystem.carrier) + ψ a.im • x := fun a => by
    change g (b (1 ⊗ₜ a)) = _
    rw [hb₁, hg, one_mul, one_mul]
    rfl
  refine ⟨φ, ⟨?_, ?_, ψ, ?_, ?_, ?_,
    ⟨{ hom := f, inv := f', hom_inv_id := hf, inv_hom_id := hf' }⟩⟩, ?_⟩
  · exact (hφ ω).trans (by simp)
  · intro n a ha
    refine (hφ a).symm ▸ add_mem ?_ ?_
    · simpa using F.smul_mem (map_mem_of_mem_universalGrading (hψh ▸ hs₂) (hψt ▸ hr₄) ha.1)
        F.graded.one_mem
    · simpa using F.smul_mem (map_mem_of_mem_universalGrading (hψh ▸ hs₂) (hψt ▸ hr₄) ha.2) hx
  · intro p
    refine (hφ _).trans ?_
    change ψ p • (1 : F.toSystem.carrier) + ψ 0 • x = _
    rw [map_zero, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]
  · intro a
    refine (congrArg _ (hφ a)).trans ?_
    rw [map_add, map_smul, map_smul, h₁, h₂, smul_zero, zero_add, smul_eq_mul, mul_one]
    rfl
  · exact fun n p hp => map_mem_of_mem_universalGrading (hψh ▸ hs₂) (hψt ▸ hr₄) hp
  · rintro φ' ⟨hω, -, ψ', hψ', -⟩
    have hφ' : ∀ a : QuadraticAlgebra UniversalRing universalT universalH,
        φ' a = ψ' a.re • (1 : F.toSystem.carrier) + ψ' a.im • x := fun a => by
      have ha : a = algebraMap _ _ a.re + algebraMap _ _ a.im * ω :=
        QuadraticAlgebra.ext (by simp) (by simp)
      rw [Algebra.smul_def, Algebra.smul_def, mul_one, ← hψ', ← hψ', ← hω]
      exact (congrArg φ' ha).trans ((map_add φ' _ _).trans (congrArg _ (map_mul φ' _ _)))
    have hψ : ψ' = ψ := by
      have h : ψ' universalT • (1 : F.toSystem.carrier) + ψ' universalH • x =
          r • (1 : F.toSystem.carrier) + s • x := by
        rw [← hrs', ← hω]
        refine Eq.trans ?_ (map_mul φ' _ _)
        rw [hω]
        exact (hφ' ⟨universalT, universalH⟩).symm.trans
          (congrArg φ' QuadraticAlgebra.omega_mul_omega_eq_mk.symm)
      have h' := hb.1 (a₁ := (ψ' universalT, ψ' universalH)) (a₂ := (r, s)) h
      refine MvPolynomial.ringHom_ext (fun k => ?_) fun i => ?_
      · exact (map_intCast (ψ'.comp MvPolynomial.C) k).trans
          (map_intCast (ψ.comp MvPolynomial.C) k).symm
      · fin_cases i
        exacts [(congrArg Prod.snd h').trans hψh.symm, (congrArg Prod.fst h').trans hψt.symm]
    exact RingHom.ext fun a => (hφ' a).trans (hψ ▸ (hφ a).symm)

end KhovanovB

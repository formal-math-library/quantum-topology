/-
The characters of the tangent spaces of the nested Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.CoverRows
import Canon.Lemmas.FurtherNotions.HilbertAction.TangentCharacters
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The tangent spaces of the nested Hilbert schemes

At a pair `I ⊃ J` of ideals with one point between them a homomorphism `I → ℂ[x, y] / J` gives a
tangent vector of the nested Hilbert scheme.  The two translations of the plane are further ones,
and there are no others.

## Main results

* `FurtherNotions.HilbertAction.translation_mem`: the translations are tangent vectors.
* `FurtherNotions.HilbertAction.finrank_nestedPart`: the degrees of the tangent vectors.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open MvPolynomial

/-! ### Pairs of tangent vectors -/

section Ideals

variable {I J : Ideal (MvPolynomial (Fin 2) ℂ)} (h : J ≤ I) {w : ℤ × ℤ}

/-- The condition on the two tangent vectors, for `J ⊂ I`. -/
theorem mem_nestedPart {p : (I →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ I) ×
      (J →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ J)} :
    p ∈ nestedPart I J w ↔ p.1 ∈ homPart I I w ∧ p.2 ∈ homPart J J w ∧
      ∀ f : J, p.1 (Submodule.inclusion h f) = Submodule.factor h (p.2 f) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h' f => ?_, fun h' f hI hJ => ?_⟩
  · obtain ⟨g, e, e'⟩ := h' f (h f.2) f.2
    exact e.trans (congrArg (Submodule.factor h) e').symm
  · obtain ⟨g, e⟩ := Ideal.Quotient.mk_surjective (p.2 ⟨f, hJ⟩)
    exact ⟨g, (h' ⟨f, hJ⟩).trans (congrArg (Submodule.factor h) e.symm), e.symm⟩

/-- The pair of tangent vectors that a homomorphism `I → ℂ[x, y] / J` gives. -/
def nestedOfHom : (I →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ J) →ₗ[ℂ]
    (I →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ I) ×
      (J →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ J) where
  toFun θ := (Submodule.factor h ∘ₗ θ, θ ∘ₗ Submodule.inclusion h)
  map_add' _ _ := Prod.ext (LinearMap.comp_add _ _ _) rfl
  map_smul' c θ := Prod.ext (LinearMap.ext fun f =>
    LinearMap.map_smul_of_tower (Submodule.factor h) c (θ f)) rfl

/-- Every function of a degree modulo `I` is one modulo `J`. -/
theorem map_quotientPart : (quotientPart ⊤ J w).map ((Submodule.factor h).restrictScalars ℂ) =
    quotientPart ⊤ I w :=
  (Submodule.map_comp _ _ _).symm

theorem nestedOfHom_mem {θ : I →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ J}
    (hθ : θ ∈ homPart I J w) : nestedOfHom h θ ∈ nestedPart I J w := by
  refine (mem_nestedPart h).2 ⟨fun v f hf => ?_, fun v f => hθ v ⟨f, h f.2⟩, fun f => rfl⟩
  rw [← map_quotientPart h]
  exact Submodule.mem_map_of_mem (hθ v f hf)

variable (I J)

/-- The translation of the plane along an axis: the derivative of a function. -/
def translation (n : Fin 2) : I →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ I where
  toFun f := Ideal.Quotient.mk I (pderiv n (f : MvPolynomial (Fin 2) ℂ))
  map_add' f g := by rw [Submodule.coe_add, map_add, map_add]
  map_smul' r f := by
    rw [RingHom.id_apply, Submodule.coe_smul, smul_eq_mul, Derivation.leibniz, map_add, smul_eq_mul,
      smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right _ f.2), add_zero]
    rfl

theorem mk_pderiv_mem {v : ℤ × ℤ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : IsWeightedHomogeneous axisDegree f v) (n : Fin 2) :
    Ideal.Quotient.mk J (pderiv n f) ∈ quotientPart ⊤ J (v + -axisDegree n) :=
  ⟨pderiv n f, ⟨trivial, hf.pderiv (neg_add_cancel_right _ _)⟩, rfl⟩

/-- The translations are tangent vectors of the nested Hilbert scheme. -/
theorem translation_mem (n : Fin 2) :
    (translation I n, translation J n) ∈ nestedPart I J (-axisDegree n) :=
  ⟨fun _ _ hf => mk_pderiv_mem I hf n, fun _ _ hf => mk_pderiv_mem J hf n, fun f _ _ =>
    ⟨pderiv n f, rfl, rfl⟩⟩

/-- The rule of Leibniz. -/
theorem translation_X_mul (n : Fin 2) {f : MvPolynomial (Fin 2) ℂ} (hf : X n * f ∈ J) :
    translation J n ⟨X n * f, hf⟩ =
      Ideal.Quotient.mk J f +
        (X n : MvPolynomial (Fin 2) ℂ) • Ideal.Quotient.mk J (pderiv n f) := by
  show Ideal.Quotient.mk J (pderiv n (X n * f)) = Ideal.Quotient.mk J (f + X n * pderiv n f)
  rw [Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one, add_comm]

end Ideals

/-! ### One point more -/

section Cover

variable {ν μ : YoungDiagram} {r : ℕ}
  (hr : μ.rowLen = Function.update ν.rowLen r (ν.rowLen r + 1))
  (h : fixedIdeal μ ≤ fixedIdeal ν) {w : ℤ × ℤ}

include hr

/-- The two ideals differ by the monomial of the new box. -/
theorem eq_zero_of_factor (hw : w ≠ 0) {f : MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ}
    (hf : f ∈ quotientPart ⊤ (fixedIdeal μ) (((ν.rowLen r : ℤ), (r : ℤ)) + w))
    (h0 : Submodule.factor h f = 0) : f = 0 := by
  replace hw : ((ν.rowLen r : ℤ), (r : ℤ)) + w ≠ ((ν.rowLen r : ℤ), (r : ℤ)) := fun e =>
    hw (add_eq_left.1 e)
  generalize ((ν.rowLen r : ℤ), (r : ℤ)) + w = v at *
  by_cases hv : v.1 < 0 ∨ v.2 < 0
  · rwa [quotientPart_eq_bot _ _ hv, Submodule.mem_bot] at hf
  obtain ⟨i, j, rfl⟩ := exists_natCast hv
  rw [quotientPart_natCast, Submodule.mem_span_singleton] at hf
  obtain ⟨c, rfl⟩ := hf
  rw [LinearMap.map_smul_of_tower] at h0
  rcases smul_eq_zero.1 h0 with rfl | h1
  · exact zero_smul _ _
  have h2 := monomial_mem_fixedIdeal.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  rw [mk_monomial_eq_zero, smul_zero]
  rw [hr]
  by_cases hj : j = r
  · subst hj
    rw [Function.update_self]
    exact Nat.lt_of_le_of_ne h2 fun e => hw (by rw [e])
  · rwa [Function.update_of_ne hj]

theorem corner_notMem : X 0 ^ ν.rowLen r * X 1 ^ r ∉ fixedIdeal μ := fun h1 => by
  have := monomial_mem_fixedIdeal.1 h1
  rw [hr, Function.update_self] at this
  omega

theorem X_mul_corner_mem (n : Fin 2) : X n * (X 0 ^ ν.rowLen r * X 1 ^ r) ∈ fixedIdeal μ := by
  fin_cases n
  · rw [Fin.zero_eta, ← mul_assoc, ← pow_succ', monomial_mem_fixedIdeal, hr, Function.update_self]
  · rw [Fin.mk_one, mul_left_comm, ← pow_succ', monomial_mem_fixedIdeal, hr,
      Function.update_of_ne r.succ_ne_self]
    exact ν.rowLen_anti _ _ r.le_succ

theorem inclusion_rowGenerator {j : ℕ} (hj : j ≠ r) :
    Submodule.inclusion h (rowGenerator μ j) = rowGenerator ν j := Subtype.ext (by
  simp only [rowGenerator, Submodule.coe_inclusion]
  rw [hr, Function.update_of_ne hj])

/-- Only homomorphisms of degree `0` give no tangent vector. -/
theorem eq_zero_of_nestedOfHom (hw : w ≠ 0)
    {θ : fixedIdeal ν →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ}
    (hθ : θ ∈ homPart (fixedIdeal ν) (fixedIdeal μ) w) (h0 : nestedOfHom h θ = 0) : θ = 0 := by
  refine hom_ext_rows fun j => ?_
  by_cases hj : j = r
  · subst hj
    exact eq_zero_of_factor hr h hw (mem_homPart.1 hθ j)
      (LinearMap.congr_fun (congrArg Prod.fst h0) (rowGenerator ν j))
  · rw [← inclusion_rowGenerator hr h hj]
    exact LinearMap.congr_fun (congrArg Prod.snd h0) (rowGenerator μ j)

section Pairs

variable {p : (fixedIdeal ν →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal ν) ×
    (fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ)}
  (hp : p ∈ nestedPart (fixedIdeal ν) (fixedIdeal μ) w)
  {T : MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ}
  (hT : T ∈ quotientPart ⊤ (fixedIdeal μ) (((ν.rowLen r : ℤ), (r : ℤ)) + w))
  (hT' : Submodule.factor h T = p.1 (rowGenerator ν r))

include hp hT'

/-- A pair of tangent vectors comes from a homomorphism that takes the monomial of the new box to
`T`, if `T` is compatible with the second of them. -/
theorem exists_nestedOfHom_eq (hr' : r = 0 ∨ ν.rowLen r < ν.rowLen (r - 1))
    (hT : T ∈ quotientPart ⊤ (fixedIdeal μ) (((ν.rowLen r : ℤ), (r : ℤ)) + w))
    (hX : ∀ n : Fin 2, (X n : MvPolynomial (Fin 2) ℂ) • T = p.2 ⟨_, X_mul_corner_mem hr n⟩) :
    ∃ θ ∈ homPart (fixedIdeal ν) (fixedIdeal μ) w, nestedOfHom h θ = p := by
  obtain ⟨-, h2, h3⟩ := (mem_nestedPart h).1 hp
  have hμ : ∀ j, j ≠ r → μ.rowLen j = ν.rowLen j := fun j hj => by rw [hr, Function.update_of_ne hj]
  have hμr : μ.rowLen r = ν.rowLen r + 1 := by rw [hr, Function.update_self]
  have e0 : (⟨_, X_mul_corner_mem hr 0⟩ : fixedIdeal μ) = rowGenerator μ r := Subtype.ext (by
    simp only [rowGenerator]
    rw [hμr]
    ring)
  have e1 : (⟨_, X_mul_corner_mem hr 1⟩ : fixedIdeal μ) =
      (X 0 ^ (ν.rowLen r - ν.rowLen (r + 1)) : MvPolynomial (Fin 2) ℂ) • rowGenerator μ (r + 1) :=
    Subtype.ext (by
      simp only [rowGenerator, SetLike.mk_smul_mk, smul_eq_mul]
      rw [hμ _ r.succ_ne_self, ← mul_assoc (X 0 ^ _), ← pow_add,
        Nat.sub_add_cancel (ν.rowLen_anti _ _ r.le_succ)]
      ring)
  have hX0 := hX 0
  have hX1 := hX 1
  rw [e0] at hX0
  rw [e1, map_smul] at hX1
  obtain ⟨θ, hθ⟩ := exists_rowMap ν (fun j =>
      if j = r then T else p.2 (rowGenerator μ j)) fun j => by
    have h4 := congrArg p.2 (X_one_smul_rowGenerator μ j)
    rw [map_smul, map_smul] at h4
    by_cases hj : j = r
    · subst hj
      rwa [if_pos rfl, if_neg j.succ_ne_self]
    · rw [if_neg hj, h4]
      by_cases hj' : j + 1 = r
      · subst hj'
        have h5 : ν.rowLen (j + 1) < ν.rowLen j := by simpa using hr'
        rw [if_pos rfl, ← hX0, ← mul_smul, ← pow_succ, hμr, hμ j hj]
        congr 2
        omega
      · rw [if_neg hj', hμ j hj, hμ _ hj']
  refine ⟨θ, mem_homPart.2 fun j => ?_, Prod.ext (hom_ext_rows fun j => ?_)
    (hom_ext_rows fun j => ?_)⟩
  · rw [hθ]
    split_ifs with hj
    · rwa [hj]
    · rw [← hμ j hj]
      exact mem_homPart.1 h2 j
  · show Submodule.factor h (θ _) = _
    rw [hθ]
    split_ifs with hj
    · rw [hT', hj]
    · rw [← h3, inclusion_rowGenerator hr h hj]
  · show θ _ = _
    by_cases hj : j = r
    · subst hj
      have e2 : Submodule.inclusion h (rowGenerator μ j) =
          (X 0 : MvPolynomial (Fin 2) ℂ) • rowGenerator ν j := Subtype.ext (by
        simp only [rowGenerator, Submodule.coe_inclusion, SetLike.mk_smul_mk, smul_eq_mul]
        rw [hμr]
        ring)
      rw [e2, map_smul, hθ, if_pos rfl, hX0]
    · rw [inclusion_rowGenerator hr h hj, hθ, if_neg hj]

omit hT' in
theorem apply_X_mul_corner_mem (n : Fin 2) : p.2 ⟨_, X_mul_corner_mem hr n⟩ ∈
    quotientPart ⊤ (fixedIdeal μ) (axisDegree n + (((ν.rowLen r : ℤ), (r : ℤ)) + w)) := by
  rw [← add_assoc]
  exact hp.2.1 _ _ ((isWeightedHomogeneous_X ℂ axisDegree n).mul
    (isWeightedHomogeneous_monomial_pow _ _))

include hT

/-- This holds in almost all degrees. -/
theorem X_smul_eq {n : Fin 2} (hw : axisDegree n + w ≠ 0) :
    (X n : MvPolynomial (Fin 2) ℂ) • T = p.2 ⟨_, X_mul_corner_mem hr n⟩ := by
  have h1 := sub_mem (apply_X_mul_corner_mem hr hp n)
    (smul_mem_quotientPart (isWeightedHomogeneous_X ℂ axisDegree n) hT)
  rw [add_left_comm] at h1
  refine (sub_eq_zero.1 (eq_zero_of_factor hr h hw h1 ?_)).symm
  rw [map_sub, ← ((mem_nestedPart h).1 hp).2.2, map_smul, hT', ← map_smul, sub_eq_zero]
  rfl

end Pairs

include h

/-- In the degree of no translation all tangent vectors come from homomorphisms. -/
theorem finrank_nestedPart_of_ne (hr' : r = 0 ∨ ν.rowLen r < ν.rowLen (r - 1)) (hw : w ≠ 0)
    (hw' : ∀ n, axisDegree n + w ≠ 0) :
    Module.finrank ℂ (nestedPart (fixedIdeal ν) (fixedIdeal μ) w) =
      Module.finrank ℂ (homPart (fixedIdeal ν) (fixedIdeal μ) w) := by
  refine (LinearEquiv.ofBijective ((nestedOfHom h).restrict fun θ hθ => nestedOfHom_mem h hθ)
    ⟨(injective_iff_map_eq_zero _).2 fun θ hθ => Subtype.ext
      (eq_zero_of_nestedOfHom hr h hw θ.2 (congrArg Subtype.val hθ)), fun p => ?_⟩).finrank_eq.symm
  obtain ⟨T, hT, hT'⟩ : p.1.1 (rowGenerator ν r) ∈ (quotientPart ⊤ (fixedIdeal μ) _).map
      ((Submodule.factor h).restrictScalars ℂ) := map_quotientPart h ▸ mem_homPart.1 p.2.1 r
  obtain ⟨θ, hθ, e⟩ := exists_nestedOfHom_eq hr h p.2 hT' hr' hT fun n =>
    X_smul_eq hr h p.2 hT hT' (hw' n)
  exact ⟨⟨θ, hθ⟩, Subtype.ext e⟩

/-- In the degree of a translation there is one tangent vector more. -/
theorem finrank_nestedPart_axis (hr' : r = 0 ∨ ν.rowLen r < ν.rowLen (r - 1)) (n : Fin 2) :
    Module.finrank ℂ (nestedPart (fixedIdeal ν) (fixedIdeal μ) (-axisDegree n)) =
      Module.finrank ℂ (homPart (fixedIdeal ν) (fixedIdeal μ) (-axisDegree n)) + 1 := by
  obtain ⟨S, ⟨e⟩⟩ : ∃ S : Finset ℕ, Nonempty
      (homPart (fixedIdeal ν) (fixedIdeal μ) (-axisDegree n) ≃ₗ[ℂ] (S → ℂ)) := by
    fin_cases n
    · exact ⟨_, nonempty_homPart_left_up ν μ 1 0⟩
    · exact ⟨_, nonempty_homPart_right_down ν μ 0 1⟩
  have hw : -axisDegree n ≠ 0 := by
    fin_cases n <;> decide
  let D : nestedPart (fixedIdeal ν) (fixedIdeal μ) (-axisDegree n) := ⟨_, translation_mem _ _ n⟩
  have hm := mk_pderiv_mem (fixedIdeal μ) (isWeightedHomogeneous_monomial_pow (ν.rowLen r) r) n
  let L : homPart (fixedIdeal ν) (fixedIdeal μ) (-axisDegree n) × ℂ →ₗ[ℂ]
      nestedPart (fixedIdeal ν) (fixedIdeal μ) (-axisDegree n) :=
    ((nestedOfHom h).restrict fun θ hθ => nestedOfHom_mem h hθ).coprod
      (LinearMap.toSpanSingleton ℂ _ D)
  suffices hL : Function.Bijective L by
    rw [← (LinearEquiv.ofBijective L hL).finrank_eq, e.finrank_eq,
      (e.prodCongr (LinearEquiv.refl ℂ ℂ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun p => ?_⟩
  · rintro ⟨θ, c⟩ h0
    have h1 : nestedOfHom h θ + c • D.1 = 0 := congrArg Subtype.val h0
    have h2 : θ.1 (rowGenerator ν r) + c • Ideal.Quotient.mk (fixedIdeal μ)
        (pderiv n (X 0 ^ ν.rowLen r * X 1 ^ r)) = 0 :=
      eq_zero_of_factor hr h hw (add_mem (mem_homPart.1 θ.2 r) (Submodule.smul_mem _ c hm)) (by
        rw [map_add, LinearMap.map_smul_of_tower]
        exact LinearMap.congr_fun (congrArg Prod.fst h1) (rowGenerator ν r))
    have h3 : (X n : MvPolynomial (Fin 2) ℂ) • θ.1 (rowGenerator ν r) +
        c • translation (fixedIdeal μ) n ⟨_, X_mul_corner_mem hr n⟩ = 0 := by
      rw [← map_smul]
      exact LinearMap.congr_fun (congrArg Prod.snd h1) ⟨_, X_mul_corner_mem hr n⟩
    rw [translation_X_mul, smul_add, add_left_comm, smul_comm c (X n : MvPolynomial (Fin 2) ℂ),
      ← smul_add, h2, smul_zero, add_zero] at h3
    obtain rfl : c = 0 := (smul_eq_zero.1 h3).resolve_right fun h4 =>
      corner_notMem hr (Ideal.Quotient.eq_zero_iff_mem.1 h4)
    rw [zero_smul, add_zero] at h1
    exact Prod.ext (Subtype.ext (eq_zero_of_nestedOfHom hr h hw θ.2 h1)) rfl
  · obtain ⟨T, hT, hT'⟩ : p.1.1 (rowGenerator ν r) ∈ (quotientPart ⊤ (fixedIdeal μ) _).map
        ((Submodule.factor h).restrictScalars ℂ) := map_quotientPart h ▸ mem_homPart.1 p.2.1 r
    have h1 := sub_mem (apply_X_mul_corner_mem hr p.2 n)
      (smul_mem_quotientPart (isWeightedHomogeneous_X ℂ axisDegree n) hT)
    rw [add_left_comm, add_neg_cancel, add_zero, quotientPart_natCast,
      Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    have hT₁ : Submodule.factor h (T - c • Ideal.Quotient.mk (fixedIdeal μ)
        (pderiv n (X 0 ^ ν.rowLen r * X 1 ^ r))) = (p - c • D).1.1 (rowGenerator ν r) := by
      rw [map_sub, LinearMap.map_smul_of_tower]
      exact congrArg (· - _) hT'
    have hT₂ := sub_mem hT (Submodule.smul_mem _ c hm)
    obtain ⟨θ, hθ, e'⟩ := exists_nestedOfHom_eq hr h (p - c • D).2 hT₁ hr' hT₂ fun k => by
      by_cases hk : k = n
      · subst hk
        have h2 : (p - c • D).1.2 ⟨_, X_mul_corner_mem hr k⟩ = p.1.2 ⟨_, X_mul_corner_mem hr k⟩ -
          c • translation (fixedIdeal μ) k ⟨_, X_mul_corner_mem hr k⟩ := rfl
        rw [h2, translation_X_mul, smul_add, hc, smul_sub,
          smul_comm c (X k : MvPolynomial (Fin 2) ℂ)]
        abel
      · refine X_smul_eq hr h (p - c • D).2 hT₂ hT₁ fun e => hk ?_
        have : Function.Injective axisDegree := by decide
        exact this (add_neg_eq_zero.1 e)
    refine ⟨(⟨θ, hθ⟩, c), Subtype.ext ?_⟩
    show nestedOfHom h θ + c • D.1 = p.1
    rw [e']
    exact sub_add_cancel p.1 _

end Cover

theorem count_homDegrees_of_nonneg {ν μ : YoungDiagram} {w : ℤ × ℤ} (h1 : 0 ≤ w.1) (h2 : 0 ≤ w.2) :
    (homDegrees ν μ).count w = 0 := by
  rw [count_homDegrees, Finset.filter_eq_empty_iff.2, Finset.filter_eq_empty_iff.2,
    Finset.card_empty]
  all_goals
    rintro c hc rfl
    have := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hc)
    have := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hc)
    simp only at h1 h2
    omega

/-- **The degrees of the tangent vectors** of the nested Hilbert scheme: the two translations, and
two for each box of the smaller diagram. -/
theorem finrank_nestedPart {ν μ : YoungDiagram} (h : ν ⋖ μ) (w : ℤ × ℤ) :
    Module.finrank ℂ (nestedPart (fixedIdeal ν) (fixedIdeal μ) w) =
      ({(-1, 0), (0, -1)} + homDegrees ν μ).count w := by
  obtain ⟨r, -, -, hcol, hr, -⟩ := exists_row_of_covBy h
  have hr' : r = 0 ∨ ν.rowLen r < ν.rowLen (r - 1) := (Nat.eq_zero_or_pos r).imp id fun h0 =>
    YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
  have hle := fixedIdeal_anti h.le
  rw [Multiset.count_add]
  by_cases h0 : w.1 < 0 ∨ w.2 < 0
  · have hw : w ≠ 0 := by
      rintro rfl
      simp at h0
    have hhom := finrank_homPart h.le (w := w) fun a b e => by
      subst e
      simp only at h0
      omega
    by_cases hn : ∃ n, w = -axisDegree n
    · obtain ⟨n, rfl⟩ := hn
      rw [finrank_nestedPart_axis hr hle hr' n, hhom, add_comm]
      refine congrArg (· + _) ?_
      fin_cases n <;> decide
    · rw [finrank_nestedPart_of_ne hr hle hr' hw fun n e => hn ⟨n, eq_neg_of_add_eq_zero_right e⟩,
        hhom, Multiset.count_eq_zero_of_notMem (s := {(-1, 0), (0, -1)}), zero_add]
      intro hm
      rcases Multiset.mem_cons.1 hm with rfl | hm
      · exact hn ⟨0, rfl⟩
      · exact hn ⟨1, Multiset.mem_singleton.1 hm⟩
  · obtain ⟨a, b, rfl⟩ := exists_natCast h0
    have hb : ∀ κ : YoungDiagram, homPart (fixedIdeal κ) (fixedIdeal κ) ((a : ℤ), (b : ℤ)) = ⊥ :=
      fun κ => homPart_eq_bot_of_le fun j => (κ.rowLen_anti _ _ (Nat.le_add_right j b)).trans
        (Nat.le_add_right _ _)
    have h1 : nestedPart (fixedIdeal ν) (fixedIdeal μ) ((a : ℤ), (b : ℤ)) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun p hp => by
        have h2 := hp.1
        have h3 := hp.2.1
        rw [hb, Submodule.mem_bot] at h2 h3
        exact Prod.ext h2 h3
    rw [h1, finrank_bot, count_homDegrees_of_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)]
    simp

end FurtherNotions.HilbertAction

end

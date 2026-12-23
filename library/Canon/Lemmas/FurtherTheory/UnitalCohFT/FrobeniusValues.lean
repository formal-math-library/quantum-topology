/-
The underlying topological field theory of a cohomological field theory, by its Frobenius algebra.
-/
import Canon.Lemmas.FurtherTheory.UnitalCohFT.DegreeZero
import Canon.Lemmas.FurtherTheory.UnitalCohFT.FrobeniusAlgebra

/-!
# The values of the underlying topological field theory

The vectors of a cohomological field theory with flat unit form a commutative Frobenius algebra with
the quantum product and the pairing `η`.  The classes of degree zero are the numbers of the
two-dimensional topological field theory of this algebra: a surface of genus `g` with the vectors
`v₁, …, v_n` at its marked points has the value `η(v₁ ⋯ v_n α ^ g, 1)`, where `α` is the Euler class
`∑ b_i b^i` of the algebra, for a basis `b_i` and the dual basis `b^i`.

## Main results

* `FurtherTheory.CohFT.degreeZero_omega_eq_pairing`: this formula.
-/

open AlgebraicTopology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherTheory.CohFT

open DeligneMumford

section Ring

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {η : LinearMap.BilinForm ℂ A} {m : ℕ} (b b' : Fin m → A)

/-- The value `η(v₁ ⋯ v_n α ^ g, 1)` is compatible with separating gluing. -/
theorem sum_pairing_sep (hη : ∀ x y z, η (x * y) z = η x (y * z))
    (hb : ∀ x y, ∑ i, η x (b i) * η y (b' i) = η x y) (α : A) {g g₁ g₂ n n₁ n₂ : ℕ}
    (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (v : Fin n → A) :
    ∑ i, η ((∏ a, (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i) : _ → A) a) *
        α ^ g₁) 1 *
      η ((∏ a, (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a))) (b' i) : _ → A) a) *
        α ^ g₂) 1 = η ((∏ a, v a) * α ^ g) 1 := by
  subst h h'
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.prod_univ_add,
    Fin.cast_refl, id_eq, pow_add]
  have h1 (x y z : A) : η (x * y * z) 1 = η (x * z) y := by
    rw [mul_right_comm, hη, mul_one]
  have h2 (x y : A) : η x y = η (x * y) 1 := by rw [hη, mul_one]
  simp only [h1, hb]
  rw [h2, h2 (_ * (α ^ g₁ * α ^ g₂))]
  exact congrArg (fun x => η x 1) (by ring)

/-- The value `η(v₁ ⋯ v_n α ^ g, 1)` is compatible with non-separating gluing. -/
theorem sum_pairing_nonsep {g g' n : ℕ} (h : g' + 1 = g) (v : Fin n → A) :
    ∑ i, η ((∏ a, (Fin.snoc (Fin.snoc v (b i) : _ → A) (b' i) : _ → A) a) *
        (∑ i, b i * b' i) ^ g') 1 = η ((∏ a, v a) * (∑ i, b i * b' i) ^ g) 1 := by
  subst h
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [pow_succ', ← _root_.mul_assoc, Finset.mul_sum, Finset.sum_mul, map_sum, LinearMap.sum_apply]
  simp only [_root_.mul_assoc]

end Ring

variable {M : ModuliIntersectionData.{1}}

/-- The value of a class at a point, for a theory whose product is that of a ring. -/
theorem valueAt_omega_eq_pairing {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (F : UnitalCohFT M A) (hmul : ∀ u w, F.mul u w = u * w) {m : ℕ} (b : Module.Basis (Fin m) ℂ A)
    {g n : ℕ} (v : Fin n → A) (p : M.space g n) :
    ComplexCohomology.valueAt p (F.omega g n v) = F.pairing ((∏ a, v a) *
      (∑ i, b i * F.pairing.dualBasis F.pairing_nondegenerate b i) ^ g) 1 := by
  have hM := F.isDeligneMumford
  have H := intersectionFacts_of_isDeligneMumford hM
  have hη (x y z : A) : F.pairing (x * y) z = F.pairing x (y * z) := by
    rw [← hmul, ← hmul, pairing_mul_left hM]
  have hb (x y : A) : ∑ i, F.pairing x (b i) *
      F.pairing y (F.pairing.dualBasis F.pairing_nondegenerate b i) = F.pairing x y := by
    conv_rhs => rw [← (F.pairing.dualBasis F.pairing_nondegenerate b).sum_repr x]
    simp only [LinearMap.BilinForm.dualBasis_repr_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (F.pairing_isSymm.eq _ _)
  induction hN : 3 * g + n using Nat.strong_induction_on generalizing g n with
  | _ N ih =>
    subst hN
    have hs : 2 < 2 * g + n := H.stable_of_nonempty g n ⟨p⟩
    rcases (show 3 ≤ 3 * g + n by omega).eq_or_lt with h3 | h3
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
      rw [show v = ![v 0, v 1, v 2] from funext fun i => by fin_cases i <;> rfl, omega_three_eq hM,
        hmul, map_smul, valueAt_unit, smul_eq_mul, mul_one, pow_zero, mul_one]
      simp [Fin.prod_univ_three, hη]
    · obtain ⟨y, hy, hyp⟩ := H.exists_boundary_joined g n h3 p
      refine (valueAt_congr hyp _).symm.trans ?_
      simp only [ModularGluingData.boundary, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hy
      rcases hy with ⟨g₁, n₁, g₂, n₂, h₁, h₂, σ, ⟨x, y⟩, rfl⟩ | ⟨g', h', σ, x, rfl⟩
      · have hs₁ := H.stable_of_nonempty g₁ (n₁ + 1) ⟨x⟩
        have hs₂ := H.stable_of_nonempty g₂ (n₂ + 1) ⟨y⟩
        refine ((valueAt_pullback (M.relabel σ).hom _ _).symm.trans
          ((congrArg _ (F.omega_relabel hs σ v)).trans ((valueAt_pullback (M.glueSep h₁ h₂).hom
            (x, y) _).symm.trans (congrArg _ (F.omega_glueSep h₁ h₂ hs₁ hs₂ b (v ∘ σ)))))).trans ?_
        rw [← Equiv.prod_comp σ v]
        refine Eq.trans ?_ (sum_pairing_sep b _ hη hb _ h₁ h₂ (v ∘ σ))
        simp only [map_sum, valueAt_mul, valueAt_pullback]
        exact Finset.sum_congr rfl fun i _ => congrArg₂ _ (ih _ (by omega) _ x rfl)
          (ih _ (by omega) _ y rfl)
      · have hs' := H.stable_of_nonempty g' (n + 2) ⟨x⟩
        refine ((valueAt_pullback (M.relabel σ).hom _ _).symm.trans
          ((congrArg _ (F.omega_relabel hs σ v)).trans ((valueAt_pullback (M.glueNonsep h').hom
            x _).symm.trans (congrArg _ (F.omega_glueNonsep h' hs' b (v ∘ σ)))))).trans ?_
        rw [← Equiv.prod_comp σ v]
        refine Eq.trans ?_ (sum_pairing_nonsep b _ h' (v ∘ σ))
        simp only [map_sum]
        exact Finset.sum_congr rfl fun i _ => ih _ (by omega) _ x rfl

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **The underlying topological field theory is that of the Frobenius algebra**: a surface of genus
`g` with the vectors `v₁, …, v_n` has the value `η(v₁ ⋯ v_n α ^ g, 1)`, where the product is the
quantum product and `α = ∑ b_i b^i` is the Euler class of the algebra. -/
theorem degreeZero_omega_eq_pairing (F : UnitalCohFT M V) {r : ℕ} (b : Module.Basis (Fin r) ℂ V)
    {g n : ℕ} (v : Fin n → V) :
    F.degreeZero.omega g n v = F.pairing ((List.ofFn v).foldr F.mul
      ((F.mul (∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i)))^[g] F.unit))
      F.unit • 1 := by
  have hM := F.isDeligneMumford
  refine eq_of_valueAt_eq ((ComplexCohomology.degreeZero_of 0 _).trans (if_pos rfl))
    (by rw [map_smul, ComplexCohomology.degreeZero_one]) fun p => ?_
  refine (valueAt_degreeZero p _).trans ?_
  rw [map_smul, valueAt_unit, smul_eq_mul, mul_one]
  have h1 := mul_assoc hM F
  have h2 := mul_comm' hM F
  have h3 := mul_unit hM F
  have h4 := add_mul' F
  have h5 (c : ℂ) (u v : V) : F.mul (c • u) v = c • F.mul u v := by
    rw [← mulRight_apply, map_smul, mulRight_apply]
  have h6 := zero_mul' F
  obtain ⟨m, hm⟩ : ∃ m, F.mul = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, F.unit = e := ⟨_, rfl⟩
  rw [hm] at h1 h2 h3 h4 h5 h6 ⊢
  rw [he] at h3 ⊢
  let _ : CommRing V :=
    { ‹AddCommGroup V› with
      mul := m
      one := e
      mul_assoc := h1
      mul_comm := h2
      one_mul := fun u => (h2 _ _).trans (h3 u)
      mul_one := h3
      right_distrib := h4
      left_distrib := fun u v w => by
        show m u (v + w) = m u v + m u w
        rw [h2, h4, h2 v, h2 w]
      zero_mul := h6
      mul_zero := fun u => (h2 _ _).trans (h6 u) }
  let _ : Algebra ℂ V := Algebra.ofModule h5 fun c u v => by
    show m u (c • v) = c • m u v
    rw [h2, h5, h2 v]
  refine (valueAt_omega_eq_pairing F (fun u w => congrFun (congrFun hm u) w) b v p).trans ?_
  have hl (l : List V) (x : V) : l.foldr m x = l.prod * x := by
    induction l with
    | nil => rw [List.foldr_nil, List.prod_nil, one_mul]
    | cons a l ih => rw [List.foldr_cons, ih, List.prod_cons, _root_.mul_assoc]; rfl
  rw [hl, List.prod_ofFn]
  exact congrArg (fun x => F.pairing (_ * x) 1)
    ((congrFun (mul_left_iterate _ g) 1).trans (mul_one _)).symm

end FurtherTheory.CohFT

end

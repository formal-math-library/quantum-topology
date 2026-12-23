import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.BraidRep.Anyon
import Canon.Lemmas.BraidRep.UnitaryRep
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Published3.Category.HomTensorPowRep

/-!
# Braid group representations on the states of anyons

The braid group acts on the space `Hom(X^{⊗n}, t)` of the states of `n` anyons `X` with total charge
`t`.  Neighbouring generators commute there only if they act alike; for the Fibonacci anyon they do
not, and for an object whose braiding with itself is a scalar all braids act by scalars.  In a
unitary braided fusion category the braids act by isometries of the form of the dagger.
-/

namespace Published3.Anyon

open CategoryTheory MonoidalCategory BraidRep TensorCat DaggerCategory

universe w v u

/-- Two commuting elements of a group that satisfy the braid relation are equal. -/
theorem eq_of_commute_of_braid {G : Type*} [Group G] {s t : G} (h : Commute s t)
    (hb : s * t * s = t * s * t) : s = t := by
  have h1 : t * s * s = t * s * t := by rw [← h.eq, hb, h.eq]
  exact mul_left_cancel h1

section Linear

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- Neighbouring generators that commute on `Hom(X^{⊗n}, t)` act alike. -/
theorem homTensorPowRep_σ_eq_of_commute {X t : C} {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j)
    (h : Commute (homTensorPowRep k X t n (Braid.BraidGroup.σ i))
      (homTensorPowRep k X t n (Braid.BraidGroup.σ j))) :
    homTensorPowRep k X t n (Braid.BraidGroup.σ i) =
      homTensorPowRep k X t n (Braid.BraidGroup.σ j) := by
  let ρ := (homTensorPowRep k X t n).toHomUnits
  have h1 : Commute (ρ (Braid.BraidGroup.σ i)) (ρ (Braid.BraidGroup.σ j)) := Units.ext h
  have h2 := congrArg ρ (Braid.BraidGroup.σ_braid hij)
  simp only [map_mul] at h2
  exact congrArg Units.val (eq_of_commute_of_braid h1 h2)

/-- If the generators of the braid group act on `Hom(X^{⊗n}, t)` by commuting maps, so do all
braids. -/
theorem commute_homTensorPowRep {X t : C} {n : ℕ}
    (h : ∀ i j : Fin (n - 1), Commute (homTensorPowRep k X t n (Braid.BraidGroup.σ i))
      (homTensorPowRep k X t n (Braid.BraidGroup.σ j))) (b b' : Braid.BraidGroup n) :
    Commute (homTensorPowRep k X t n b) (homTensorPowRep k X t n b') := by
  let ρ := (homTensorPowRep k X t n).toHomUnits
  have hmem (b : Braid.BraidGroup n) :
      b ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top b
  have h1 (b : Braid.BraidGroup n) (j : Fin (n - 1)) :
      Commute (ρ b) (ρ (Braid.BraidGroup.σ j)) := by
    induction hmem b using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Units.ext (h i j)
    | one => rw [map_one]; exact Commute.one_left _
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_left hy
    | inv x _ hx => rw [map_inv]; exact hx.inv_left
  have h2 : Commute (ρ b) (ρ b') := by
    induction hmem b' using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact h1 b j
    | one => rw [map_one]; exact Commute.one_right _
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_right hy
    | inv x _ hx => rw [map_inv]; exact hx.inv_right
  exact congrArg Units.val h2.eq

/-- If neighbouring generators act alike on `Hom(X^{⊗n}, t)`, all braids act by commuting maps. -/
theorem commute_homTensorPowRep_of_forall_eq {X t : C} {n : ℕ}
    (h : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j →
      homTensorPowRep k X t n (Braid.BraidGroup.σ i) =
        homTensorPowRep k X t n (Braid.BraidGroup.σ j)) (b b' : Braid.BraidGroup n) :
    Commute (homTensorPowRep k X t n b) (homTensorPowRep k X t n b') := by
  refine commute_homTensorPowRep (fun i j => ?_) b b'
  obtain hij | hij | hij | hij | hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨ (i : ℕ) = j ∨
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
  · rw [h i j hij]
  · rw [h j i hij]
  · rw [Fin.ext hij]
  · exact (Commute.map (Braid.BraidGroup.σ_comm hij) (homTensorPowRep k X t n))
  · exact (Commute.map (Braid.BraidGroup.σ_comm' hij) (homTensorPowRep k X t n))

end Linear

section Scalar

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- If the braiding of `X` with itself is a scalar, all braids act on `Hom(X^{⊗n}, t)` by commuting
maps. -/
theorem commute_homTensorPowRep_of_braiding_eq_smul {X : C} {q : ℂ}
    (h : (β_ X X).hom = q • 𝟙 (X ⊗ X)) (t : C) (n : ℕ) (b b' : Braid.BraidGroup n) :
    Commute (homTensorPowRep ℂ X t n b) (homTensorPowRep ℂ X t n b') := by
  refine commute_homTensorPowRep_of_forall_eq (fun i j _ => ?_) b b'
  obtain _ | n := n
  · exact i.elim0
  · have e : rep X (n + 1) (Braid.BraidGroup.σ i) = rep X (n + 1) (Braid.BraidGroup.σ j) := by
      rw [rep_σ, rep_σ]
      exact Iso.ext ((gen_hom_of_braiding_eq_smul h n i).trans
        (gen_hom_of_braiding_eq_smul h n j).symm)
    exact congrArg (fun u : Aut (tensorPow X (n + 1)) => Linear.leftComp ℂ t u.inv) e

end Scalar

section Fibonacci

open FSymbol FSymbol.Fibonacci BraidRep.Fibonacci

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- **The exchanges of three Fibonacci anyons do not commute.**  For a realisation of the Fibonacci
fusion rules `τ ⊗ τ = 1 ⊕ τ` with the F-matrix `[[a, b], [b, -a]]`, the two generators of `B_3` do
not act on `Hom(τ^{⊗3}, τ)` by commuting maps, whatever the braiding. -/
theorem not_commute_homTensorPowRep (R : Realization k C fusion) {a b : k} (ha : a * a + a = 1)
    (hb : b * b = a) (hF : R.fSymbol = fSymbol a b) :
    ¬ Commute (homTensorPowRep k (R.X 1) (R.X 1) 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2)))
      (homTensorPowRep k (R.X 1) (R.X 1) 3 (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))) := by
  intro h
  have h1 := homTensorPowRep_σ_eq_of_commute (n := 3) rfl h
  have h₁ := v_braiding R 1 1 0
  have h₂ := v_braiding R 1 1 1
  generalize R.coeff 0 (R.v 1 1 0 ≫ (β_ (R.X 1) (R.X 1)).hom ≫ R.w 1 1 0) = p at h₁
  generalize R.coeff 1 (R.v 1 1 1 ≫ (β_ (R.X 1) (R.X 1)).hom ≫ R.w 1 1 1) = q at h₂
  have hp := braiding_scalar_ne_zero R (by decide) h₁
  have hq := braiding_scalar_ne_zero R (by decide) h₂
  let φ := tensorPowThreeIso (R.X 1)
  let u : tensorPow (R.X 1) 3 ≅ tensorPow (R.X 1) 3 := rep _ 3
    (Braid.BraidGroup.σ (n := 3) (0 : Fin 2))
  let v : tensorPow (R.X 1) 3 ≅ tensorPow (R.X 1) 3 := rep _ 3
    (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))
  let f := φ.inv ≫ R.w 1 1 1 ▷ R.X 1 ≫ R.w 1 1 1
  have hf : u.inv ≫ f = v.inv ≫ f := LinearMap.congr_fun h1 f
  have h0 : (leftTree R 0 ≫ φ.hom) ≫ u.hom = p • (leftTree R 0 ≫ φ.hom) :=
    homRep_σ_zero_leftTree R 0 h₁
  have h1' : (leftTree R 1 ≫ φ.hom) ≫ u.hom = q • (leftTree R 1 ≫ φ.hom) :=
    homRep_σ_zero_leftTree R 1 h₂
  have h2 : (leftTree R 0 ≫ φ.hom) ≫ v.hom = (a * a * p + a * q) • (leftTree R 0 ≫ φ.hom) +
      (a * b * (p - q)) • (leftTree R 1 ≫ φ.hom) := homRep_σ_one_leftTree_zero R ha hb hF h₁ h₂
  have e0 : (leftTree R 0 ≫ φ.hom) ≫ f = 0 := by
    simp only [f, Category.assoc, Iso.hom_inv_id_assoc, leftTree_comp_w]
    simp
  have e1 : (leftTree R 1 ≫ φ.hom) ≫ f = 𝟙 _ := by
    simp only [f, Category.assoc, Iso.hom_inv_id_assoc, leftTree_comp_w]
    simp
  have g0 : (leftTree R 0 ≫ φ.hom) ≫ u.inv = p⁻¹ • (leftTree R 0 ≫ φ.hom) := by
    rw [Iso.comp_inv_eq, Linear.smul_comp, h0, smul_smul, inv_mul_cancel₀ hp, one_smul]
  have g1 : (leftTree R 1 ≫ φ.hom) ≫ u.inv = q⁻¹ • (leftTree R 1 ≫ φ.hom) := by
    rw [Iso.comp_inv_eq, Linear.smul_comp, h1', smul_smul, inv_mul_cancel₀ hq, one_smul]
  have k0 : (leftTree R 0 ≫ φ.hom) ≫ u.inv ≫ f = 0 := by
    rw [← Category.assoc, g0, Linear.smul_comp, e0, smul_zero]
  have k1 : (leftTree R 1 ≫ φ.hom) ≫ u.inv ≫ f = q⁻¹ • 𝟙 (R.X 1) := by
    rw [← Category.assoc, g1, Linear.smul_comp, e1]
  have h3 : (0 : R.X 1 ⟶ R.X 1) = (a * b * (p - q) * q⁻¹) • 𝟙 (R.X 1) := by
    have h : (leftTree R 0 ≫ φ.hom) ≫ v.hom ≫ v.inv ≫ f = 0 := by
      rw [Iso.hom_inv_id_assoc, e0]
    rw [← h, ← hf, ← Category.assoc, h2, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp,
      k0, k1, smul_zero, zero_add, smul_smul]
  have h4 := congrArg (R.coeff 1) h3
  rw [R.coeff_smul, R.coeff_id, R.coeff_zero, mul_one] at h4
  replace h4 := h4.symm
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha0 (by simpa using hb.symm)
  have h5 : p = q := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (mul_ne_zero ha0 hb0))
    · exact absurd h (inv_ne_zero hq)
  have h6 := braiding_sq_add_sq R ha hb hF h₁ h₂
  rw [h5] at h6
  have h7 : a = -2 := by
    refine mul_right_cancel₀ (mul_ne_zero hq hq) ?_
    linear_combination h6
  rw [h7] at ha
  exact one_ne_zero (α := k) (by linear_combination ha)

end Fibonacci

end Published3.Anyon

/-
The multiplicity of the word of a rung conjugated by the passage of an extremal label.
-/
import Canon.Lemmas.FoamCategories.Invariance.WordMultiplicity
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# The word of a rung and a passage

For two colours `P ≠ Q` the word
`E_{εQ}^b E_{εP}^(a+r) E_{εQ}^r E_{-εP}^a E_{-εQ}^(b+r) 1_λ` is the conjugate of a rung by the
passage of a label `0` or `n`.  Where the weights beyond the extremal ones are killed, it is a
multiple of the rung `E_{εP}^(r) 1_λ` by the factorials of its exponents.

The rung need not survive; then the word vanishes as well.  This follows from the same count
through `FoamCat.id_eq_zero_of_forall_triangular`: an object vanishes if it is killed in all
multiplicity counts by non-zero triangular families.

## Main results

* `FoamCat.id_eq_zero_of_forall_triangular`: the reduction to non-zero families.
* `FoamCat.wordMultiplicity_slide`: the multiplicity of the word, given one of the rung.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup
  LaurentPolynomial

universe u v w u' v'

namespace FoamCat

section Zero

variable {k : Type w} [Field k] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]

/-- To see that an object is zero it is enough to map it, by every additive functor to families of
modules, to zero, given there a triangular family without zero members. -/
theorem id_eq_zero_of_forall_triangular (W : D)
    (H : ∀ (J : D ⥤ Discrete ℤ ⥤ ModuleCat.{max v' w} k) [J.Additive]
      (Y : ℤ → Discrete ℤ ⥤ ModuleCat.{max v' w} k),
      IsTriangular k Y → (∀ t, 𝟙 (Y t) ≠ 0) → 𝟙 (J.obj W) = 0) :
    𝟙 W = 0 := by
  let J : D ⥤ Discrete ℤ ⥤ ModuleCat.{max v' w} k :=
    (linearCoyoneda k D).obj (Opposite.op W) ⋙ ModuleCat.uliftFunctor.{w, v'} k ⋙
      Functor.const (Discrete ℤ)
  have : J.Additive := ⟨fun {_ _ f g} => by
    ext t : 2
    exact ((linearCoyoneda k D).obj (Opposite.op W) ⋙
      ModuleCat.uliftFunctor.{w, v'} k).map_add⟩
  let Y : ℤ → Discrete ℤ ⥤ ModuleCat.{max v' w} k := fun t =>
    Discrete.functor fun j => if j = t then ModuleCat.of k (ULift.{max v' w} k) else
      ModuleCat.of k PUnit
  have hsub : ∀ {t j : ℤ}, j ≠ t → Subsingleton ((Y t).obj ⟨j⟩) := fun {t j} hj => by
    simp only [Y, Discrete.functor_obj_eq_as, if_neg hj]
    infer_instance
  have tri : IsTriangular k Y := by
    refine ⟨fun s t hst f => ?_, fun t f => ?_⟩
    · ext ⟨j⟩ : 2
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      rcases eq_or_ne j s with rfl | hj
      · exact @Subsingleton.elim _ (hsub hst.ne) _ _
      · rw [@Subsingleton.elim _ (hsub hj) x 0, map_zero, map_zero]
    · have e : (Y t).obj ⟨t⟩ = ModuleCat.of k (ULift.{max v' w} k) := by simp [Y]
      let g : ModuleCat.of k (ULift.{max v' w} k) ⟶ ModuleCat.of k (ULift.{max v' w} k) :=
        eqToHom e.symm ≫ f.app ⟨t⟩ ≫ eqToHom e
      refine ⟨(g ⟨1⟩).down, ?_⟩
      have hg : g = (g ⟨1⟩).down • 𝟙 _ := by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        have hx : x = x.down • (⟨1⟩ : ULift.{max v' w} k) := ULift.ext _ _ (mul_one _).symm
        conv_lhs => rw [hx, map_smul]
        exact ULift.ext _ _ (mul_comm _ _)
      ext ⟨j⟩ : 2
      rcases eq_or_ne j t with rfl | hj
      · calc f.app ⟨j⟩ = eqToHom e ≫ g ≫ eqToHom e.symm := by simp [g]
          _ = eqToHom e ≫ ((g ⟨1⟩).down • 𝟙 _) ≫ eqToHom e.symm := by rw [← hg]
          _ = _ := by simp
      · exact ModuleCat.hom_ext (LinearMap.ext fun x => @Subsingleton.elim _ (hsub hj) _ _)
  have hY : ∀ t, 𝟙 (Y t) ≠ 0 := fun t h => by
    have e : (Y t).obj ⟨t⟩ = ModuleCat.of k (ULift.{max v' w} k) := by simp [Y]
    have h1 : 𝟙 (ModuleCat.of k (ULift.{max v' w} k)) = 0 := by
      have h0 : 𝟙 ((Y t).obj ⟨t⟩) = 0 := congrArg (fun φ => φ.app ⟨t⟩) h
      calc _ = eqToHom e.symm ≫ 𝟙 _ ≫ eqToHom e := by simp
        _ = 0 := by rw [h0]; simp
    have h2 := congrArg (fun φ => (φ.hom ⟨1⟩).down) h1
    exact one_ne_zero h2
  have h1 := congrArg (fun φ => (φ.app ⟨0⟩).hom ⟨𝟙 W⟩) (H J Y tri hY)
  exact congrArg ULift.down h1

omit [Linear k D] in
/-- An object of multiplicity zero is zero. -/
theorem HasMultiplicity.id_eq_zero {Y : ℤ → D} {X : D} (h : HasMultiplicity Y X 0) :
    𝟙 X = 0 := by
  obtain ⟨M, _, _, d, ⟨Δ⟩, hd⟩ := h
  have hM : IsEmpty M := ⟨fun j => by
    have := congrArg (fun P : LaurentPolynomial ℤ => P.coeff (d j)) hd
    rw [sum_T_apply] at this
    simp [Finset.filter_eq_empty_iff] at this
    exact this rfl⟩
  exact Δ.sum_proj_incl.symm.trans (Fintype.sum_empty _)

end Zero

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {C : QuantumGroup.CartanDatum I}
  {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] {lam mu : X}
  (G : letI := U.grading k α h Q c C hα hQ0 hQ
    ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c mu)) ⥤ D)
  [G.Additive] {Y : ℤ → D}

/-- The product `∏ j < a, [K + j + 1] [a - j]` times `[K]!` is `[K + a]! [a]!`. -/
theorem prod_qInt_add_mul_qFactorial {R : Type*} [CommRing R] (x : Rˣ) (K a : ℕ) :
    (∏ j ∈ Finset.range a, qInt x ((K : ℤ) + j + 1) * qInt x ((a : ℤ) - j)) * qFactorial x K =
      qFactorial x (K + a) * qFactorial x a := by
  have e : qFactorial x (K + a) =
      qFactorial x K * ∏ j ∈ Finset.range a, qInt x ((K : ℤ) + j + 1) := by
    rw [qFactorial, qFactorial, Finset.prod_range_add]
    simp
  have hrev : ∏ j ∈ Finset.range a, qInt x ((a : ℤ) - j) = qFactorial x a := by
    rw [← Finset.prod_range_reflect, qFactorial]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact congrArg (qInt x) (by omega)
  rw [Finset.prod_mul_distrib, hrev, e]
  ring

variable {e : ℤˣ} {i₁ i₂ : I} (a b r : ℕ)

/-- **A rung conjugated by a passage.**  Write `P = i₁`, `Q = i₂`.  If `E_{εQ}` is killed at `λ`
and at `λ + r ε α_P`, and `E_{εP}^(r+1)` at `λ - b ε α_Q`, the word
`E_{εQ}^b E_{εP}^(a+r) E_{εQ}^r E_{-εP}^a E_{-εQ}^(b+r)` has the multiplicity of the factorials
of its exponents, divided by `[r]!`, times that of `E_{εP}^r`. -/
theorem wordMultiplicity_slide (hne : i₁ ≠ i₂) (tri : IsTriangular k Y) (h0 : ∀ t, 𝟙 (Y t) ≠ 0)
    (hk₂ : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ u : List (Letter I), WordMultiplicityIn G Y (u ++ [(e, i₂)]) 0)
    (hk₂' : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ u : List (Letter I),
        WordMultiplicityIn G Y (u ++ (e, i₂) :: List.replicate r (e, i₁)) 0)
    (hk₁ : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ u : List (Letter I), WordMultiplicityIn G Y
        (u ++ (List.replicate (r + 1) (e, i₁) ++ List.replicate b (-e, i₂))) 0)
    (hh₂ : (e : ℤ) * h i₂ lam = (b : ℤ) + r)
    (hh₂' : (e : ℤ) * h i₂ (wordAct (act α) (List.replicate r (e, i₁)) lam) = b)
    (hh₁ : (e : ℤ) * h i₁ (wordAct (act α) (List.replicate b (-e, i₂)) lam) = (a : ℤ) - r)
    {R : LaurentPolynomial ℤ}
    (hR : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicityIn G Y (List.replicate r (e, i₁)) (qFactorial (colourVar C i₁) r * R)) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicityIn G Y
      (plainWord [(e, i₂, b), (e, i₁, a + r), (e, i₂, r), (-e, i₁, a), (-e, i₂, b + r)])
      (([(e, i₂, b), (e, i₁, a + r), (e, i₂, r), (-e, i₁, a), (-e, i₂, b + r)].map
        fun l => qFactorial (colourVar C l.2.1) l.2.2).prod * R) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  -- the outer pair past the rung
  have h1 := wordMultiplicity_block G tri h0 e i₂ (List.replicate r (e, i₁)) hk₂' []
    (by simpa using hR) b
  rw [hh₂', prod_qInt_mul_qInt_sub] at h1
  have h2 := WordMultiplicity.commute_blocks G hne e r b (List.replicate b (e, i₂)) []
    (by simpa using h1)
  -- the middle pair
  have h3 := wordMultiplicity_lower G tri h0 e i₁ (List.replicate b (-e, i₂)) r a
    (fun u => by simpa using hk₁ u) (List.replicate b (e, i₂)) (by simpa using h2)
  rw [hh₁] at h3
  -- the inner pair
  have h4 := wordMultiplicity_raise G tri h0 e i₂ [] (by simpa using hk₂) b
    (List.replicate b (e, i₂) ++ (List.replicate (r + a) (e, i₁) ++ List.replicate a (-e, i₁)))
    (by simpa [List.append_assoc] using h3) r
  rw [wordAct_nil, hh₂] at h4
  have h5 := WordMultiplicity.commute_blocks G hne.symm e r a
    (List.replicate b (e, i₂) ++ List.replicate (r + a) (e, i₁))
    (List.replicate (b + r) (-e, i₂))
    (by simpa [List.append_assoc] using h4)
  have e₁ := prod_qInt_add_mul_qFactorial (colourVar C i₁) r a
  have e₂ := prod_qInt_add_mul_qFactorial (colourVar C i₂) b r
  rw [show r + a = a + r from add_comm r a] at h5 e₁
  convert h5 using 1
  · simp [plainWord, List.append_assoc]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linear_combination
      (-(qFactorial (colourVar C i₂) b *
        (∏ j ∈ Finset.range r,
          qInt (colourVar C i₂) ((b : ℤ) + j + 1) * qInt (colourVar C i₂) ((r : ℤ) - j)) *
        qFactorial (colourVar C i₂) b * R)) * e₁ -
      (qFactorial (colourVar C i₂) b * qFactorial (colourVar C i₁) (a + r) *
        qFactorial (colourVar C i₁) a * R) * e₂

end FoamCat

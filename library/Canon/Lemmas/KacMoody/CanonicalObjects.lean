/-
The composites of divided powers of `sl₂` and their shifts, compared with the candidates.
-/
import Canon.KacMoody.DividedPower.Letter
import Canon.KacMoody.IdempotentCompletion
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.Lauda.Triangular
import Canon.Lemmas.KacMoody.SameColour

/-!
# The composites `E^(a) F^(b) 1_n` and the candidates of Corollary 9.12

* `KacMoody.Sl2.nonempty_karComp_dividedPower`: a horizontal composite of two divided powers is
  the divided-power object of the sequence with the two letters.
* `KacMoody.Sl2.nonempty_shift_divObj`: the shift by `t` of such an object with shift `s` is
  the one with shift `s + t`.
* `KacMoody.Sl2.not_indecomposable_candEF_one`: `E F 1_1` is not indecomposable.
* `KacMoody.Sl2.indecomposable_candEF`, `KacMoody.Sl2.indecomposable_candFE`,
  `KacMoody.Sl2.nonempty_candEF_iso_candFE`: the candidates over the integers are indecomposable,
  and those of the two orders are isomorphic for `n = b - a`.
-/

universe w

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace CategoryTheory.Bicategory.Shifted

/-- The composite of two images of idempotents in the completed categories of shifted
1-morphisms is the image of the product idempotent, with the sum of the shifts. -/
theorem nonempty_karComp_idem_iso {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b c : B} {f : a ⟶ b} {g : b ⟶ c} {fg : a ⟶ c}
    (hfg : fg = f ≫ g) {s t st : ℤ} (hst : st = s + t) {e : f ⟶ f} {e' : g ⟶ g}
    {ee : fg ⟶ fg} (hee : ee = eqToHom hfg ≫ (e ▷ g ≫ f ◁ e') ≫ eqToHom hfg.symm)
    (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) (he' : e' ≫ e' = e')
    (hdeg' : e' ∈ Grading.deg g g 0) (hee2 : ee ≫ ee = ee) (hdeg2 : ee ∈ Grading.deg fg fg 0) :
    Nonempty (karComp (Shifted.idemObj f s e he hdeg) (Shifted.idemObj g t e' he' hdeg') ≅
      Shifted.idemObj fg st ee hee2 hdeg2) := by
  subst hfg hst
  obtain rfl : ee = e ▷ g ≫ f ◁ e' := by simpa using hee
  exact ⟨karOfIdemComp _ _ _ _ _ _⟩

end CategoryTheory.Bicategory.Shifted

namespace CategoryTheory.Bicategory

/-- A 2-endomorphism `x` of `f` with `e ≫ x ≫ e = x` as an endomorphism of the image of the
idempotent `e`. -/
def karOfIdemEnd {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] {a b : B}
    {f : a ⟶ b} {e : f ⟶ f} (he : e ≫ e = e) (x : f ⟶ f) (h : e ≫ x ≫ e = x) :
    karOfIdem f e he ⟶ karOfIdem f e he where
  f := matOfMap x
  comm := by
    show matOfMap e ≫ matOfMap x ≫ matOfMap e = matOfMap x
    rw [matOfMap_comp, matOfMap_comp, h]

/-- A 2-endomorphism `x` of degree zero of `f` is the entry of an endomorphism of `f{t}` in the
completed category. -/
theorem Shifted.exists_idemObj_end {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} {f : a ⟶ b} (t : ℤ) {e : f ⟶ f} (he : e ≫ e = e)
    (hd : e ∈ Grading.deg f f 0) (he1 : e = 𝟙 f) (x : f ⟶ f) (hx : x ∈ Grading.deg f f 0) :
    ∃ φ : Shifted.idemObj f t e he hd ⟶ Shifted.idemObj f t e he hd,
      (φ.f PUnit.unit PUnit.unit).1 = x := by
  subst he1
  exact ⟨karOfIdemEnd (B := Shifted B) _ ⟨x, Grading.mem_of_eq (sub_self t).symm hx⟩
    (Subtype.ext ((Category.id_comp _).trans (Category.comp_id _))), rfl⟩

end CategoryTheory.Bicategory

namespace KacMoody.Sl2

attribute [local instance] grading hasBinaryBiproducts homLinear

variable {k : Type w} [CommRing k]

/-- The grading shift of a single divided power. -/
theorem shift_single (ε : ℤˣ) (a : ℕ) :
    ([(ε, (0 : Fin 1), a)].map fun t : ℤˣ × Fin 1 × ℕ =>
      (cartan.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum =
      divShift cartan [(ε, (0 : Fin 1), a)] := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, divShift, add_zero]
  rcases a with _ | a
  · simp
  · have h2 : ((a + 1).choose 2 : ℤ) * 2 = ((a : ℤ) + 1) * a := by
      exact_mod_cast (by rw [Nat.choose_two_right, Nat.add_sub_cancel,
        Nat.div_mul_cancel (Nat.even_mul_succ_self a |>.two_dvd |> fun h => by rwa [mul_comm])] :
        (a + 1).choose 2 * 2 = (a + 1) * a)
    have h3 : ((a + 1 : ℕ) : ℤ) * (1 - ((a + 1 : ℕ) : ℤ)) = -(((a + 1).choose 2 : ℤ) * 2) := by
      rw [h2]; push_cast; ring
    show (cartan.d 0 : ℤ) * (((a + 1 : ℕ) : ℤ) * (1 - ((a + 1 : ℕ) : ℤ)) / 2) =
      -((cartan.d 0 : ℤ) * ((a + 1).choose 2 : ℤ))
    rw [h3, Int.neg_ediv_of_dvd ⟨((a + 1).choose 2 : ℤ), mul_comm _ _⟩,
      Int.mul_ediv_cancel _ (by norm_num : (2 : ℤ) ≠ 0), mul_neg]

/-- The composite of two divided powers, the second of the sequence acting first, is the object
of the sequence. -/
theorem nonempty_karComp_dividedPower (ε ε' : ℤˣ) (a b : ℕ) (n l m : ℤ)
    (h1 : n + QuantumGroup.Udot.wtDiv root [(ε', (0 : Fin 1), b)] = l)
    (h2 : l + QuantumGroup.Udot.wtDiv root [(ε, (0 : Fin 1), a)] = m)
    (h : n + QuantumGroup.Udot.wtDiv root [(ε, (0 : Fin 1), a), (ε', 0, b)] = m) :
    Nonempty (karComp
        (U.dividedPower k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous
          [(ε', 0, b)] n l h1)
        (U.dividedPower k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous
          [(ε, 0, a)] l m h2) ≅
      U.divPowObj k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous
        [(ε, 0, a), (ε', 0, b)] n m h 0) :=
  Shifted.nonempty_karComp_idem_iso (B := U k root coroot qmat bubble)
    (divHom_append [(ε, (0 : Fin 1), a)] [(ε', 0, b)] n l m h1 h2 h)
    (by rw [shift_single, shift_single, add_zero]; simp [divShift]; ring)
    (divIdem_append [(ε, (0 : Fin 1), a)] [(ε', 0, b)] n l m h1 h2 h)
    (U.divIdem_comp_self k _ _ _ _ qmat_self [(ε', 0, b)] n l h1)
    (U.divIdem_mem_deg k _ _ _ _ cartan coroot_root qmat_self qmat_homogeneous
      [(ε', 0, b)] n l h1)
    (U.divIdem_comp_self k _ _ _ _ qmat_self [(ε, 0, a)] l m h2)
    (U.divIdem_mem_deg k _ _ _ _ cartan coroot_root qmat_self qmat_homogeneous
      [(ε, 0, a)] l m h2)
    (U.divIdem_comp_self k _ _ _ _ qmat_self [(ε, 0, a), (ε', 0, b)] n m h)
    (U.divIdem_mem_deg k _ _ _ _ cartan coroot_root qmat_self qmat_homogeneous
      [(ε, 0, a), (ε', 0, b)] n m h)

/-- The grading shift by `t` of the completed category of 1-morphisms from `n` to `m`. -/
def completedShift (n m t : ℤ) : Cat k n m ⥤ Cat k n m :=
  (U.idempotentCompletion k root coroot qmat bubble cartan coroot_root qmat_self
    qmat_homogeneous).2.1 (FormalSums.of (obj n)) (FormalSums.of (obj m)) t

/-- The shift by `t` of `E_w 1_n {s}` is `E_w 1_n {s + t}`. -/
theorem nonempty_shift_divObj (w : List (ℤˣ × Fin 1 × ℕ)) (n m : ℤ)
    (h : n + QuantumGroup.Udot.wtDiv root w = m) (s t : ℤ) :
    Nonempty ((completedShift n m t).obj
          (U.divPowObj k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous
            w n m h s) ≅
      U.divPowObj k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous
        w n m h (s + t)) := by
  have H : ∀ (u : ℤ), u = divShift cartan w + s + t →
      Nonempty ((completedShift n m t).obj
          (U.divPowObj k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous
            w n m h s) ≅
        Shifted.idemObj (U.word k root coroot qmat bubble w n m h) u
          (U.divIdem k root coroot qmat bubble w n m h)
          (U.divIdem_comp_self k _ _ _ _ qmat_self w n m h)
          (U.divIdem_mem_deg k _ _ _ _ cartan coroot_root qmat_self qmat_homogeneous w n m h)) := by
    rintro u rfl
    exact ⟨Iso.refl _⟩
  exact H _ (add_assoc _ _ _).symm

/-- The 1-morphism `E F 1_1` is not indecomposable: it splits off `1_1`. -/
theorem not_indecomposable_candEF_one [IsDomain k] [IsPrincipalIdealRing k] :
    ¬ Indecomposable (candEF 1 1 ⟨(1, 1, 0), rfl⟩ : Cat k 1 1) := by
  intro hX
  obtain ⟨p₀, ⟨e⟩⟩ := exists_iso_candFE (by norm_num) _ hX
  have h1 : (1 : ℤ) + QuantumGroup.Udot.wtDiv root [(1, 0, 1), (-1, 0, 1)] = 1 := wtDiv_EF 1 1 1
  have h2 : (1 : ℤ) + QuantumGroup.Udot.wtDiv root [(-1, 0, 1), (1, 0, 1)] = 1 := wtDiv_FE 1 1 1
  have h0 : (1 : ℤ) + QuantumGroup.Udot.wtDiv root [] = 1 := by
    simp [QuantumGroup.Udot.wtDiv]
  obtain ⟨σ, ψ, p, q, hσ, hψ, hp, hq, hsum, hψσ, hqp⟩ :=
    U.exists_retracts_E_F k root coroot bubble qmat cartan coroot_root
      qmat_self qmat_homogeneous 0 1 1 rfl h1 h2 h0
  have hid : U.divIdem k root coroot qmat bubble [(1, 0, 1), (-1, 0, 1)] 1 1 h1 = 𝟙 _ :=
    divIdem_eq_id_of_le_one [(1, (0 : Fin 1), 1), (-1, 0, 1)] (by simp) 1 1 h1
  have hdeg : p 0 ≫ q 0 ∈ Grading.deg _ _ 0 :=
    Grading.mem_of_eq (by simp) (Grading.comp_mem (hp 0) (hq 0))
  obtain ⟨φ, hφ⟩ : ∃ φ : (candEF 1 1 ⟨(1, 1, 0), rfl⟩ : Cat k 1 1) ⟶ candEF 1 1 ⟨(1, 1, 0), rfl⟩,
      (φ.f PUnit.unit PUnit.unit).1 = p 0 ≫ q 0 :=
    Shifted.exists_idemObj_end (B := U k root coroot qmat bubble)
    (divShift cartan [(1, (0 : Fin 1), 1), (-1, 0, 1)] + 0)
    (U.divIdem_comp_self k _ _ _ _ qmat_self _ _ _ h1)
    (U.divIdem_mem_deg k _ _ _ _ cartan coroot_root qmat_self qmat_homogeneous _ _ _ h1)
    hid (p 0 ≫ q 0) hdeg
  obtain ⟨r, hr⟩ := candFE_end_eq_smul_id (by norm_num) p₀ (e.inv ≫ φ ≫ e.hom)
  have hφr : φ = r • 𝟙 (candEF 1 1 ⟨(1, 1, 0), rfl⟩ : Cat k 1 1) := by
    calc φ = e.hom ≫ (e.inv ≫ φ ≫ e.hom) ≫ e.inv := by simp
      _ = r • 𝟙 _ := by rw [hr]; simp
  have hf : p 0 ≫ q 0 = r • 𝟙 _ := by
    rw [← hφ, hφr, ← hid]
    rfl
  have hpq : p 0 ≫ q 0 = 𝟙 _ := by
    have h10 : q 0 ≫ p 0 = 𝟙 _ := by simpa using hqp 0 0
    have hq' : q 0 = r • q 0 := by
      calc q 0 = (q 0 ≫ p 0) ≫ q 0 := by rw [h10, Category.id_comp]
        _ = q 0 ≫ (r • 𝟙 _) := by rw [Category.assoc, hf]
        _ = r • q 0 := by rw [Linear.comp_smul, Category.comp_id]
    by_contra hne
    have hr1 : r - 1 ≠ 0 := fun h => hne (by rw [hf, sub_eq_zero.mp h, one_smul])
    refine U.sl2_smul_id_ne_zero (U.word k root coroot qmat bubble [] 1 1
      (by simp [QuantumGroup.Udot.wtDiv])) hr1 ?_
    rw [← h10, ← Linear.smul_comp, sub_smul, one_smul, ← hq', sub_self, Limits.zero_comp]
  have hσψ : σ ≫ ψ = 0 := by
    have := hsum
    rw [Fin.sum_univ_one, hpq] at this
    simpa using this
  refine U.sl2_smul_id_ne_zero (U.word k root coroot qmat bubble
    [(-1, 0, 1), (1, 0, 1)] 1 1 h2) one_ne_zero ?_
  rw [one_smul, ← hψσ]
  calc ψ ≫ σ = (ψ ≫ σ) ≫ (ψ ≫ σ) := by rw [hψσ, Category.id_comp]
    _ = ψ ≫ (σ ≫ ψ) ≫ σ := by simp only [Category.assoc]
    _ = 0 := by rw [hσψ]; simp

/-- Over the integers the 1-morphisms `E^(a) F^(b) 1_n {s}` with `n ≤ b - a` are
indecomposable. -/
theorem indecomposable_candEF {n m : ℤ} (hnm : n + m ≤ 0) (p : Idx n m) :
    Indecomposable (candEF n m p : Cat ℤ n m) :=
  indecomposable_candEF_of_isDomain hnm p

/-- Over the integers the 1-morphisms `F^(b) E^(a) 1_n {s}` with `b - a ≤ n` are
indecomposable. -/
theorem indecomposable_candFE {n m : ℤ} (hnm : 0 ≤ n + m) (p : Idx n m) :
    Indecomposable (candFE n m p : Cat ℤ n m) :=
  indecomposable_candFE_of_isDomain hnm p

/-- Over the integers the 1-morphisms `E^(a) F^(b) 1_n {s}` and `F^(b) E^(a) 1_n {s}` with
`n = b - a` are isomorphic. -/
theorem nonempty_candEF_iso_candFE {n m : ℤ} (hnm : n + m = 0) (p : Idx n m) :
    Nonempty ((candEF n m p : Cat ℤ n m) ≅ candFE n m p) :=
  nonempty_candEF_iso hnm p

end KacMoody.Sl2

end

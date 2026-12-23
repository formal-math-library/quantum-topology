/-
Recognising the polynomial representation.
-/
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.OneColour
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.PolDots
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PolFaithful

/-!
# Recognising the polynomial representation

A functor of one colour with the dimensions of the polynomial representation in some degree is
isomorphic to it if dots on all strands do not vanish under it.

## Main results

* `FoamCat.KirbyColour.nonempty_iso_unknotFunctor_eval`
-/

open CategoryTheory Module

noncomputable section

namespace FoamCat.KirbyColour

open DottedTL

variable {k : Type} [Field k]

/-- A vector is in a degree when its monomials are. -/
theorem mem_unknotPart {t q : ℤ} {n : ℕ} {F : (pol k).obj (DottedTL.obj k n)} :
    F ∈ unknotPart (ShiftedDottedTL.obj k t n) (0, q) ↔
      ∀ x, flat n F x ≠ 0 → monomialDegree t x = q := by
  rw [unknotPart, if_pos rfl, mem_polPart_obj]

/-- The number of strands of a subset. -/
theorem weight_eq_card {n : ℕ} (x : Fin n → Bool) :
    Kirby.Pol.weight x = (Finset.univ.filter fun i => x i = true).card := by
  rw [Kirby.Pol.weight, Finset.card_filter]

/-- Every monomial comes from the empty one by dots. -/
theorem exists_map_lowest {n : ℕ} {F : (pol k).obj (DottedTL.obj k n)}
    (hF : flat n F = Pi.single (fun _ => false) 1) {t q : ℤ} {x : Fin n → Bool}
    (hx : monomialDegree t x = q) :
    ∃ f : ShiftedDottedTL.obj k (q + n) n ⟶ ShiftedDottedTL.obj k t n,
      flat n ((pol k).map f.1 F) = Pi.single x 1 := by
  obtain ⟨f, hf⟩ := ShiftedDottedTL.exists_dots (k := k) (Finset.univ.filter fun i => x i = true)
    (t := q + n) (u := t) (by
      rw [← weight_eq_card, ← hx, monomialDegree]
      ring)
  refine ⟨f, funext fun y => (hf F y).trans ?_⟩
  rw [hF]
  simp only [Pi.single_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : y = x
  · subst h
    rw [if_pos fun i hi => hi, if_pos (funext fun i => by cases y i <;> simp), if_pos rfl]
  · rw [if_neg h, ite_eq_right_iff]
    intro h₁
    refine if_neg fun h₂ => h (funext fun i => ?_)
    have h₃ := h₁ i
    have h₄ := congrFun h₂ i
    cases hx : x i <;> cases hy : y i <;> simp_all

/-- Dots take a monomial to the full one. -/
theorem exists_map_ne_zero {n : ℕ} {F : (pol k).obj (DottedTL.obj k n)} {x : Fin n → Bool}
    (hF : flat n F x ≠ 0) {t q : ℤ} (hx : monomialDegree t x = q) :
    ∃ d : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k (q - n) n, (pol k).map d.1 F ≠ 0 := by
  obtain ⟨d, hd⟩ := ShiftedDottedTL.exists_dots (k := k) (Finset.univ.filter fun i => ¬ x i = true)
    (t := t) (u := q - n) (by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i : Fin n => x i = true
      rw [← weight_eq_card, Finset.card_univ, Fintype.card_fin] at this
      rw [← hx, monomialDegree]
      omega)
  refine ⟨d, fun h => hF ?_⟩
  have h₁ := hd F fun _ => true
  rw [h, map_zero, if_pos fun _ _ => rfl] at h₁
  refine (congrArg (flat n F) (funext fun i => ?_)).trans h₁.symm
  simp

/-- Only the full monomial has the highest degree. -/
theorem eq_true_of_monomialDegree {q : ℤ} {n : ℕ} {x : Fin n → Bool}
    (hx : monomialDegree (q - n) x = q) : x = fun _ => true := by
  have h : (Finset.univ.filter fun i => x i = true) = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).1 (by
      rw [← weight_eq_card, Fintype.card_fin]
      rw [monomialDegree] at hx
      omega)
  funext i
  have hi : i ∈ Finset.univ.filter fun i => x i = true := h.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.1 hi).2

/-- A morphism from the lowest to the highest degree that kills the empty monomial is zero. -/
theorem eq_zero_of_map_lowest [CharZero k] {n m : ℕ} {F : (pol k).obj (DottedTL.obj k n)}
    (hF : flat n F = Pi.single (fun _ => false) 1) {q : ℤ}
    (f : ShiftedDottedTL.obj k (q + n) n ⟶ ShiftedDottedTL.obj k (q - m) m)
    (h : (pol k).map f.1 F = 0) : f = 0 := by
  refine Subtype.ext (FurtherNotions.AnnularCob.eq_zero_of_pol_map_eq_zero f.1 ?_)
  let E := LinearEquiv.ofBijective (flat n) (flat_bijective (k := k) n)
  have h₁ : ∀ x c, (pol k).map f.1 (E.symm (Pi.single x c)) = 0 := fun x c => by
    have hE : flat n (E.symm (Pi.single x c)) = Pi.single x c := E.apply_symm_apply _
    refine (flat_bijective m).1 ((funext fun y => ?_).trans (map_zero (flat m)).symm)
    by_contra hy
    have hw := ShiftedDottedTL.weight_of_flat_ne_zero f (E.symm (Pi.single x c))
      (2 * (Kirby.Pol.weight x : ℤ) - n) (fun z hz => by
        rw [hE] at hz
        rw [show z = x by
          by_contra hzx
          exact hz (Pi.single_eq_of_ne hzx _)]) y hy
    have hm : Kirby.Pol.weight y ≤ m := by
      rw [weight_eq_card]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have hx : Kirby.Pol.weight x = 0 := by omega
    rw [weight_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx
    obtain rfl : x = fun _ => false := funext fun i => by simpa using hx (Finset.mem_univ i)
    have e : E.symm (Pi.single (fun _ => false) c) = c • F := (flat_bijective n).1 (by
      rw [hE, map_smul, hF, ← Pi.single_smul, smul_eq_mul, mul_one])
    refine hy ?_
    have h₂ : (pol k).map f.1 (E.symm (Pi.single (fun _ => false) c)) = 0 := by
      rw [e, map_smul, h, smul_zero]
    exact (congrArg (flat m · y) h₂).trans (congrFun (map_zero (flat m)) y)
  refine ModuleCat.hom_ext (LinearMap.ext fun G => ?_)
  have h₂ : ((pol k).map f.1).hom ∘ₗ E.symm.toLinearMap = 0 := LinearMap.pi_ext h₁
  have h₃ := LinearMap.congr_fun h₂ (E G)
  rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, E.symm_apply_apply] at h₃

/-- A multilinear functor is linear in each place, in each bidegree. -/
theorem MultilinearFunctor.linearInEach_eval {r : ℕ} (Φ : MultilinearFunctor k r) (p : ℤ × ℤ) :
    LinearInEach (Φ.toFunctor ⋙ GradedObject.eval p) := fun i X => by
  have h0 : ∀ A B : ShiftedDottedTL k,
      (Prod.sectR X _ ⋙ colourInsert i ⋙ Φ.toFunctor).map (0 : A ⟶ B) p = 0 := fun A B => by
    have h := Φ.map_smul_add i X (1 : k) (0 : A ⟶ B) 0 p
    rw [one_smul, one_smul, add_zero] at h
    exact left_eq_add.1 h
  constructor
  · exact ⟨fun {A B f g} => by
      have h := Φ.map_smul_add i X (1 : k) f g p
      rw [one_smul, one_smul] at h
      exact h⟩
  · exact ⟨fun {A B} f c => by
      have h := Φ.map_smul_add i X c f 0 p
      rw [add_zero, h0, add_zero] at h
      exact h⟩

/-- **Recognition of the polynomial representation** in one degree. -/
theorem nonempty_iso_unknotFunctor_eval [CharZero k]
    {Φ : (Fin 1 → ShiftedDottedTL k) ⥤ ModuleCat.{0} k} (hΦ : LinearInEach Φ) (q : ℤ)
    (hrank : ∀ t m, Nonempty (Φ.obj (powerTuple k t m) ≃ₗ[k]
      ({x : Fin (m 0) → Bool // monomialDegree (t 0) x = q} → k)))
    {b : ∀ n, Φ.obj (lowTuple k q n)} {φ : ∀ n, lowTuple k q n ⟶ highTuple k q n}
    (hφ : ∀ n, Φ.map (φ n) (b n) ≠ 0) :
    Nonempty (Φ ≅ (unknotFunctor (k := k)).toFunctor ⋙ GradedObject.eval (0, q)) := by
  choose F hF using fun n => (flat_bijective (k := k) n).2 (Pi.single (fun _ => false) 1)
  let P := (unknotFunctor (k := k)).toFunctor ⋙ GradedObject.eval (0, q)
  have hsingle : ∀ {n : ℕ} {x : Fin n → Bool}, flat n (F n) x ≠ 0 → x = fun _ => false :=
    fun {n x} hx => by
      by_contra h
      exact hx (by rw [hF, Pi.single_eq_of_ne h])
  let v : ∀ n, P.obj (lowTuple k q n) := fun n => ⟨F n, mem_unknotPart.2 fun x hx => by
    rw [hsingle hx, monomialDegree, Kirby.Pol.weight]
    simp⟩
  have hP := (unknotFunctor (k := k)).linearInEach_eval (0, q)
  refine nonempty_iso_of_lowest hΦ hP (fun t m => ?_)
    (fun t m => ?_) (fun t m => ?_) (v := v) (fun t m w => ?_) (fun t m w hw => ?_)
    (fun n w w' hw => ?_) (fun n m f hf => ?_) hφ
  · obtain ⟨e⟩ := hrank t m
    exact Module.Finite.equiv e.symm
  · obtain ⟨e⟩ := nonempty_unknotPart_equiv (k := k) (t 0) (m 0) q
    exact Module.Finite.equiv e.symm
  · obtain ⟨e⟩ := hrank t m
    obtain ⟨e'⟩ := nonempty_unknotPart_equiv (k := k) (t 0) (m 0) q
    exact (e.trans e'.symm).finrank_eq
  · let C : P.obj (powerTuple k t m) →ₗ[k] (Fin (m 0) → Bool) → k :=
      flat (m 0) ∘ₗ (unknotPart (ShiftedDottedTL.obj k (t 0) (m 0)) (0, q)).subtype
    have hC : Function.Injective C := (flat_bijective (m 0)).1.comp Subtype.val_injective
    have hf : ∀ x, ∃ f : lowTuple k q (m 0) 0 ⟶ powerTuple k t m 0, C w x ≠ 0 →
        C (hP.evalAt (powerTuple k t m) (v (m 0)) f) = Pi.single x 1 := fun x => by
      by_cases hx : C w x = 0
      · exact ⟨0, fun h => absurd hx h⟩
      · obtain ⟨f, hf⟩ := exists_map_lowest (hF (m 0)) (mem_unknotPart.1 w.2 x hx)
        exact ⟨f, fun _ => hf⟩
    choose f hf using hf
    refine ⟨oneTuple (∑ x, C w x • f x), hC ?_⟩
    refine (congrArg C (map_sum (hP.evalAt _ (v (m 0))) _ _)).trans ?_
    rw [map_sum]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (Finset.univ_sum_single (C w))
    rw [map_smul, map_smul]
    by_cases hx : C w x = 0
    · rw [hx, zero_smul, Pi.single_zero]
    · rw [hf x hx, ← Pi.single_smul, smul_eq_mul, mul_one]
  · refine Subtype.ext ((flat_bijective (m 0)).1 (funext fun x => ?_))
    by_contra hx
    have hx' : flat (m 0) w.1 x ≠ 0 := fun h => hx (h.trans (congrFun (map_zero (flat _)) x).symm)
    obtain ⟨d, hd⟩ := exists_map_ne_zero hx' (mem_unknotPart.1 w.2 x hx')
    exact hd (congrArg Subtype.val (hw (oneTuple d)))
  · have key : ∀ w : P.obj (highTuple k q n), ∀ x, x ≠ (fun _ => true) → flat n w.1 x = 0 :=
      fun w x hx => by
        by_contra h
        exact hx (eq_true_of_monomialDegree (mem_unknotPart.1 w.2 x h))
    have h₁ : flat n w.1 (fun _ => true) ≠ 0 := fun h => hw (Subtype.ext ((flat_bijective n).1
      ((funext fun x => ?_).trans (map_zero (flat n)).symm)))
    · refine ⟨flat n w'.1 (fun _ => true) / flat n w.1 fun _ => true,
        Subtype.ext ((flat_bijective n).1 (funext fun x => ?_))⟩
      refine Eq.trans ?_ (congrFun (map_smul (flat n) _ w.1) x).symm
      by_cases hx : x = fun _ => true
      · rw [hx]
        exact (div_mul_cancel₀ _ h₁).symm
      · rw [key w' x hx, Pi.smul_apply, key w x hx, smul_zero]
    · by_cases hx : x = fun _ => true
      · rw [hx, h]
        rfl
      · exact key w x hx
  · exact eq_zero_of_map_lowest (hF n) (f 0) (congrArg Subtype.val hf)

end FoamCat.KirbyColour

end

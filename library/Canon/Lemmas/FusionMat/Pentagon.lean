/-
In the matrix model `Canon.FusionMat.Basic`: the associativity morphisms built from F-symbols
satisfy the pentagon identity when the F-symbols satisfy the pentagon equation.
-/
import Canon.Lemmas.FusionMat.Associator

universe u v

open CategoryTheory

namespace FusionMat

open scoped Classical

variable {k : Type v} [CommRing k] {S : Type u}

attribute [local instance] Obj.fintype

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]
variable {F : S → S → S → S → S → S → k}

omit [Fintype S] [DecidableEq S] in
/-- A summand of a tensor product that is not zero carries its own label. -/
theorem tensorLabel_eq_some {a b : Option S} {u : S} (h : tensorLabel N a b u ≠ none) :
    tensorLabel N a b u = some u := by
  rcases a with _ | s
  · exact absurd rfl h
  rcases b with _ | t
  · exact absurd rfl h
  simp only [tensorLabel] at h ⊢
  split_ifs at h ⊢ with hN
  · rfl
  · exact absurd rfl h

omit [DecidableEq S] in
/-- The pentagon equation for the F-symbols restricted to admissible labels, with zero summands
allowed. -/
theorem sum_adm_pentagon (hS : FSymbol.Supported N F) (hP : FSymbol.Pentagon F)
    (a b c d : Option S) (p q r s t : S) :
    ∑ u, adm N F a b c q p u * adm N F a (tensorLabel N b c u) d r q t * adm N F b c d t u s =
      adm N F (tensorLabel N a b p) c d r q s * adm N F a b (tensorLabel N c d s) r p t := by
  rcases a with _ | a
  · simp [adm_none_left, tensorLabel]
  rcases b with _ | b
  · simp [adm_none_mid, tensorLabel]
  rcases c with _ | c
  · simp [adm_none_right, tensorLabel]
  rcases d with _ | d
  · simp [adm_none_right, tensorLabel]
  have hL : ∀ u, adm N F (some a) (some b) (some c) q p u *
      adm N F (some a) (tensorLabel N (some b) (some c) u) (some d) r q t *
      adm N F (some b) (some c) (some d) t u s = F a b c q p u * F a u d r q t * F b c d t u s := by
    intro u
    rw [adm_some N hS, adm_some N hS]
    by_cases h : N b c u
    · rw [show tensorLabel N (some b) (some c) u = some u from if_pos h, adm_some N hS]
    · rw [hS.eq_zero (fun hh => h hh.2.2.1), zero_mul, zero_mul, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun u _ => hL u, ← hP a b c d r p q s t]
  by_cases h1 : N a b p
  · by_cases h2 : N c d s
    · rw [show tensorLabel N (some a) (some b) p = some p from if_pos h1,
        show tensorLabel N (some c) (some d) s = some s from if_pos h2, adm_some N hS,
        adm_some N hS]
    · rw [hS.eq_zero (s := p) (t := c) (u := d) (v := r) (x := q) (y := s)
          (fun hh => h2 hh.2.2.1), zero_mul,
        show tensorLabel N (some c) (some d) s = none from if_neg h2, adm_none_right, mul_zero]
  · rw [hS.eq_zero (s := a) (t := b) (u := s) (v := r) (x := p) (y := t) (fun hh => h1 hh.1),
      mul_zero, show tensorLabel N (some a) (some b) p = none from if_neg h1, adm_none_left,
      zero_mul]

/-- The entries of the composite `((W ⊗ X) ⊗ Y) ⊗ Z ⟶ (W ⊗ X) ⊗ (Y ⊗ Z) ⟶ W ⊗ (X ⊗ (Y ⊗ Z))` of two
associativity morphisms. -/
theorem assocHom_comp_assocHom_val (F : S → S → S → S → S → S → k) (W X Y Z : Obj k S) (w : W.1)
    (x : X.1) (p : S) (y : Y.1) (q : S) (z : Z.1) (r : S) (w' : W.1) (x' : X.1) (y' : Y.1)
    (z' : Z.1) (s t r' : S) :
    (assocHom N F (tensorObj N W X) Y Z ≫ assocHom N F W X (tensorObj N Y Z)).1
        (((w, x, p), y, q), z, r) (w', (x', (y', z', s), t), r') =
      if w = w' ∧ x = x' ∧ y = y' ∧ z = z' ∧ r = r' then
        adm N F (tensorLabel N (W.2.2 w) (X.2.2 x) p) (Y.2.2 y) (Z.2.2 z) r q s *
          adm N F (W.2.2 w) (X.2.2 x) (tensorLabel N (Y.2.2 y) (Z.2.2 z) s) r p t
      else 0 := by
  rw [comp_val, Fintype.sum_eq_single ((w, x, p), (y, z, s), r)]
  · rw [assocHom_val, assocHom_val, assocMat_apply, assocMat_apply, tensorObj_lbl, tensorObj_lbl]
    by_cases hc : w = w' ∧ x = x' ∧ y = y' ∧ z = z' ∧ r = r'
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
      simp
    · rw [if_neg hc, if_neg (c := w = w' ∧ _), mul_zero]
      rintro ⟨h1, h2, h3, h4⟩
      simp only [Prod.mk.injEq] at h3
      exact hc ⟨h1, h2, h3.1, h3.2.1, h4⟩
  · rintro ⟨⟨w3, x3, p3⟩, ⟨y3, z3, s3⟩, r3⟩ hm
    rw [assocHom_val, assocHom_val, assocMat_apply, assocMat_apply]
    by_cases h1 : (w, x, p) = (w3, x3, p3) ∧ y = y3 ∧ z = z3 ∧ r = r3
    · by_cases h2 : w3 = w' ∧ x3 = x' ∧ (y3, z3, s3) = (y', z', s) ∧ r3 = r'
      · simp only [Prod.mk.injEq] at h1 h2
        refine absurd ?_ hm
        simp [h1.1.1, h1.1.2.1, h1.1.2.2, h1.2.1, h1.2.2.1, h1.2.2.2, h2.2.2.1.2.2]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The entries of the composite `(W ⊗ (X ⊗ Y)) ⊗ Z ⟶ W ⊗ ((X ⊗ Y) ⊗ Z) ⟶ W ⊗ (X ⊗ (Y ⊗ Z))` of an
associativity morphism and a tensor product with an associativity morphism. -/
theorem assocHom_comp_tensorHom_val (F : S → S → S → S → S → S → k) (W X Y Z : Obj k S) (w : W.1)
    (x : X.1) (y : Y.1) (u q : S) (z : Z.1) (r : S) (w' : W.1) (x' : X.1) (y' : Y.1) (z' : Z.1)
    (s t r' : S) :
    (assocHom N F W (tensorObj N X Y) Z ≫ tensorHom N (𝟙 W) (assocHom N F X Y Z)).1
        ((w, (x, y, u), q), z, r) (w', (x', (y', z', s), t), r') =
      if w = w' ∧ x = x' ∧ y = y' ∧ z = z' ∧ r = r' then
        adm N F (W.2.2 w) (tensorLabel N (X.2.2 x) (Y.2.2 y) u) (Z.2.2 z) r q t *
          adm N F (X.2.2 x) (Y.2.2 y) (Z.2.2 z) t u s
      else 0 := by
  rw [comp_val, Fintype.sum_eq_single (w, ((x, y, u), z, t), r)]
  · rw [assocHom_val, tensorHom_val, assocMat_apply, tensorMat_apply, id_val, assocHom_val,
      assocMat_apply, tensorObj_lbl, tensorObj_lbl, tensorObj_lbl]
    by_cases hc : w = w' ∧ x = x' ∧ y = y' ∧ z = z' ∧ r = r'
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
      by_cases h2 : adm N F (W.2.2 w) (tensorLabel N (X.2.2 x) (Y.2.2 y) u) (Z.2.2 z) r q t = 0
      · simp [h2]
      · obtain ⟨a, -, -, ha, -⟩ := adm_ne_zero N h2
        have e4 := (adm_labels N h2).2.2.2
        rw [ha] at e4 ⊢
        simp [e4]
    · rw [if_neg hc]
      by_cases hr : r = r'
      swap
      · simp [hr]
      by_cases hw : w = w'
      swap
      · simp [hw]
      by_cases hx : x = x' ∧ y = y' ∧ z = z'
      · exact absurd ⟨hw, hx.1, hx.2.1, hx.2.2, hr⟩ hc
      · simp [hx]
  · rintro ⟨w2, ⟨⟨x2, y2, u2⟩, z2, t2⟩, r2⟩ hm
    rw [assocHom_val, tensorHom_val, assocMat_apply, tensorMat_apply, assocHom_val,
      assocMat_apply]
    by_cases h1 : w = w2 ∧ (x, y, u) = (x2, y2, u2) ∧ z = z2 ∧ r = r2
    · by_cases h2 : x2 = x' ∧ y2 = y' ∧ z2 = z' ∧ t2 = t
      · simp only [Prod.mk.injEq] at h1
        refine absurd ?_ hm
        simp [h1.1, h1.2.1.1, h1.2.1.2.1, h1.2.1.2.2, h1.2.2.1, h1.2.2.2, h2.2.2.2]
      · rw [if_neg h2]
        simp
    · rw [if_neg h1, zero_mul]

/-- The pentagon identity for the associativity morphisms of the matrix model. -/
theorem pentagon (hS : FSymbol.Supported N F) (hP : FSymbol.Pentagon F) (W X Y Z : Obj k S) :
    tensorHom N (assocHom N F W X Y) (𝟙 Z) ≫ assocHom N F W (tensorObj N X Y) Z ≫
        tensorHom N (𝟙 W) (assocHom N F X Y Z) =
      assocHom N F (tensorObj N W X) Y Z ≫ assocHom N F W X (tensorObj N Y Z) := by
  apply hom_ext
  rintro ⟨⟨⟨w, x, p⟩, y, q⟩, z, r⟩ ⟨w', ⟨x', ⟨y', z', s⟩, t⟩, r'⟩
  rw [assocHom_comp_assocHom_val, comp_val,
    ← Fintype.sum_of_injective
      (fun u : S => (((w, (x, y, u), q), z, r) : (W.1 × (X.1 × Y.1 × S) × S) × Z.1 × S))
      (fun u u' h => by simpa using h) _ _ ?_ (fun _ => rfl)]
  · simp only [assocHom_comp_tensorHom_val N F W X Y Z]
    by_cases hc : w = w' ∧ x = x' ∧ y = y' ∧ z = z' ∧ r = r'
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
      simp only [and_self, if_true]
      rw [← sum_adm_pentagon N hS hP]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [tensorHom_val, tensorMat_apply, assocHom_val, assocMat_apply, id_val, tensorObj_lbl,
        tensorObj_lbl]
      by_cases h1 : adm N F (W.2.2 w) (X.2.2 x) (Y.2.2 y) q p u = 0
      · simp [h1]
      by_cases h2 : adm N F (W.2.2 w) (tensorLabel N (X.2.2 x) (Y.2.2 y) u) (Z.2.2 z) r q t = 0
      · simp [h2]
      have e1 := tensorLabel_eq_some N (adm_labels N h1).2.1
      have e2 := tensorLabel_eq_some N (adm_labels N h2).1
      have e3 := (adm_labels N h2).2.1
      rw [e2] at e3
      obtain ⟨-, -, d, -, -, hd, -⟩ := adm_ne_zero N h2
      rw [e1]
      rw [hd] at e3 ⊢
      simp [e3, mul_assoc]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [if_neg hc, mul_zero]
  · rintro ⟨⟨w1, ⟨x1, y1, u1⟩, q1⟩, z1, r1⟩ hm
    rw [tensorHom_val, tensorMat_apply, assocHom_val, assocMat_apply, id_val]
    by_cases h1 : w = w1 ∧ x = x1 ∧ y = y1 ∧ q = q1
    · by_cases h2 : r = r1
      · by_cases h3 : z = z1
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
          subst h2 h3
          exact absurd ⟨u1, rfl⟩ hm
        · simp [h3]
      · simp [h2]
    · simp [h1]

end FusionMat

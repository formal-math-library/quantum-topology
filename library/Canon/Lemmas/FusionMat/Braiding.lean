/-
The braiding of the matrix model `Canon.FusionMat.Basic` built from R-symbols, and the braiding
of the Fibonacci category over the complex numbers.
-/
import Canon.FusionMat.Monoidal
import Canon.Lemmas.FusionMat.FibonacciComplex
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of the matrix model

For symmetric fusion rules `N` and R-symbols `R`, the braiding morphism `X ⊗ Y ⟶ Y ⊗ X` of the
matrix model sends the summand `u` over the indices `i`, `j` to the summand `u` over `j`, `i`,
multiplied by `R s t u` for the labels `s`, `t` of `i`, `j`.

* `FusionMat.braidHom hN R X Y`: the braiding morphisms; they are natural
  (`braidHom_naturality`) and inverted by the braiding morphisms of the inverse R-symbols
  (`braidHom_braidHom`).
* `FusionMat.hexagon_forward`, `FusionMat.hexagon_reverse`: the two hexagon identities, from
  the hexagon equation for the R-symbols and for their inverses.
* `FusionMat.braidedCategory`: the braided structure on the monoidal category
  `FusionMat.monoidalCategory`.
* `FusionMat.vec_braidHom`: the braiding acts on the basis vectors of the fusion channels by
  the R-symbols.
* `FSymbol.Fibonacci.Fib.braidedCategory`: the braiding of a Fibonacci category at a primitive
  tenth root of unity, and the instance for the Fibonacci category over the complex numbers.
-/

universe u v

open CategoryTheory

namespace FusionMat

open scoped Classical

variable {k : Type v} [CommRing k] {S : Type u}

attribute [local instance] Obj.fintype

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]

/-! ### Composition with a tensor product with an identity -/

omit [Fintype S] [DecidableEq S] in
/-- A summand of a tensor product is zero when the second factor is. -/
theorem tensorLabel_none_right (a : Option S) (u : S) : tensorLabel N a none u = none := by
  rcases a with _ | s <;> rfl

/-- The entries of a composite `(f ⊗ 𝟙) ≫ g`. -/
theorem tensorHom_id_comp_val {A A' W : Obj k S} (f : A ⟶ A') (Z : Obj k S)
    (g : tensorObj N A' Z ⟶ W) (a : A.1) (l : Z.1) (v : S) (c : W.1) :
    (tensorHom N f (𝟙 Z) ≫ g).1 (a, l, v) c = ∑ a', f.1 a a' * g.1 (a', l, v) c := by
  rw [comp_val, ← Fintype.sum_of_injective (fun a' : A'.1 => ((a', l, v) : A'.1 × Z.1 × S))
    (fun _ _ h => by simpa using h) _ _ ?_ (fun _ => rfl)]
  · refine Finset.sum_congr rfl fun a' _ => ?_
    rw [tensorHom_val, tensorMat_apply, id_val]
    by_cases hf : A.2.2 a = A'.2.2 a' ∧ A.2.2 a ≠ none
    swap
    · rw [val_eq_zero f hf, zero_mul, zero_mul, ite_self, zero_mul]
    by_cases hl : tensorLabel N (A.2.2 a) (Z.2.2 l) v ≠ none
    · have hZ : Z.2.2 l ≠ none := fun h => hl (by rw [h, tensorLabel_none_right])
      rw [if_pos ⟨rfl, hl⟩, if_pos ⟨rfl, hZ⟩, mul_one]
    · rw [if_neg (fun h => hl h.2), zero_mul, val_eq_zero g, mul_zero]
      rw [tensorObj_lbl, ← hf.1]
      exact fun h => hl (fun h' => h.2 h')
  · rintro ⟨a', l', v'⟩ hm
    rw [tensorHom_val, tensorMat_apply, id_val]
    by_cases hc : v = v' ∧ l = l'
    · obtain ⟨rfl, rfl⟩ := hc
      exact absurd ⟨a', rfl⟩ hm
    · refine mul_eq_zero_of_left ?_ _
      by_cases hv : v = v'
      · have hl : ¬ l = l' := fun hl => hc ⟨hv, hl⟩
        simp [hl]
      · simp [hv]

/-- The entries of a composite `(𝟙 ⊗ f) ≫ g`. -/
theorem id_tensorHom_comp_val {A A' W : Obj k S} (Z : Obj k S) (f : A ⟶ A')
    (g : tensorObj N Z A' ⟶ W) (l : Z.1) (a : A.1) (v : S) (c : W.1) :
    (tensorHom N (𝟙 Z) f ≫ g).1 (l, a, v) c = ∑ a', f.1 a a' * g.1 (l, a', v) c := by
  rw [comp_val, ← Fintype.sum_of_injective (fun a' : A'.1 => ((l, a', v) : Z.1 × A'.1 × S))
    (fun _ _ h => by simpa using h) _ _ ?_ (fun _ => rfl)]
  · refine Finset.sum_congr rfl fun a' _ => ?_
    rw [tensorHom_val, tensorMat_apply, id_val]
    by_cases hf : A.2.2 a = A'.2.2 a' ∧ A.2.2 a ≠ none
    swap
    · rw [val_eq_zero f hf, mul_zero, zero_mul, ite_self, zero_mul]
    by_cases hl : tensorLabel N (Z.2.2 l) (A.2.2 a) v ≠ none
    · have hZ : Z.2.2 l ≠ none := fun h => hl (by rw [h]; rfl)
      rw [if_pos ⟨rfl, hl⟩, if_pos ⟨rfl, hZ⟩, one_mul]
    · rw [if_neg (fun h => hl h.2), zero_mul, val_eq_zero g, mul_zero]
      rw [tensorObj_lbl, ← hf.1]
      exact fun h => hl (fun h' => h.2 h')
  · rintro ⟨l', a', v'⟩ hm
    rw [tensorHom_val, tensorMat_apply, id_val]
    by_cases hc : v = v' ∧ l = l'
    · obtain ⟨rfl, rfl⟩ := hc
      exact absurd ⟨a', rfl⟩ hm
    · refine mul_eq_zero_of_left ?_ _
      by_cases hv : v = v'
      · have hl : ¬ l = l' := fun hl => hc ⟨hv, hl⟩
        simp [hl]
      · simp [hv]

/-- The entries of a composite `g ≫ (f ⊗ 𝟙)`. -/
theorem comp_tensorHom_id_val {A A' W : Obj k S} (Z : Obj k S) (g : W ⟶ tensorObj N A Z)
    (f : A ⟶ A') (c : W.1) (a' : A'.1) (l : Z.1) (v : S) :
    (g ≫ tensorHom N f (𝟙 Z)).1 c (a', l, v) = ∑ a, g.1 c (a, l, v) * f.1 a a' := by
  rw [comp_val, ← Fintype.sum_of_injective (fun a : A.1 => ((a, l, v) : A.1 × Z.1 × S))
    (fun _ _ h => by simpa using h) _ _ ?_ (fun _ => rfl)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [tensorHom_val, tensorMat_apply, id_val]
    by_cases hl : tensorLabel N (A.2.2 a) (Z.2.2 l) v ≠ none
    · have hZ : Z.2.2 l ≠ none := fun h => hl (by rw [h, tensorLabel_none_right])
      rw [if_pos ⟨rfl, hl⟩, if_pos ⟨rfl, hZ⟩, mul_one]
    · rw [val_eq_zero g, zero_mul, zero_mul]
      rw [tensorObj_lbl]
      exact fun h => h.2 (h.1.trans (not_not.1 hl))
  · rintro ⟨a, l', v'⟩ hm
    rw [tensorHom_val, tensorMat_apply, id_val]
    by_cases hc : v' = v ∧ l' = l
    · obtain ⟨rfl, rfl⟩ := hc
      exact absurd ⟨a, rfl⟩ hm
    · refine mul_eq_zero_of_right _ ?_
      by_cases hv : v' = v
      · have hl : ¬ l' = l := fun hl => hc ⟨hv, hl⟩
        simp [hl]
      · simp [hv]

/-- The entries of a composite `g ≫ (𝟙 ⊗ f)`. -/
theorem comp_id_tensorHom_val {A A' W : Obj k S} (Z : Obj k S) (g : W ⟶ tensorObj N Z A)
    (f : A ⟶ A') (c : W.1) (l : Z.1) (a' : A'.1) (v : S) :
    (g ≫ tensorHom N (𝟙 Z) f).1 c (l, a', v) = ∑ a, g.1 c (l, a, v) * f.1 a a' := by
  rw [comp_val, ← Fintype.sum_of_injective (fun a : A.1 => ((l, a, v) : Z.1 × A.1 × S))
    (fun _ _ h => by simpa using h) _ _ ?_ (fun _ => rfl)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [tensorHom_val, tensorMat_apply, id_val]
    by_cases hl : tensorLabel N (Z.2.2 l) (A.2.2 a) v ≠ none
    · have hZ : Z.2.2 l ≠ none := fun h => hl (by rw [h]; rfl)
      rw [if_pos ⟨rfl, hl⟩, if_pos ⟨rfl, hZ⟩, one_mul]
    · rw [val_eq_zero g, zero_mul, zero_mul]
      rw [tensorObj_lbl]
      exact fun h => h.2 (h.1.trans (not_not.1 hl))
  · rintro ⟨l', a, v'⟩ hm
    rw [tensorHom_val, tensorMat_apply, id_val]
    by_cases hc : v' = v ∧ l' = l
    · obtain ⟨rfl, rfl⟩ := hc
      exact absurd ⟨a, rfl⟩ hm
    · refine mul_eq_zero_of_right _ ?_
      by_cases hv : v' = v
      · have hl : ¬ l' = l := fun hl => hc ⟨hv, hl⟩
        simp [hl]
      · simp [hv]

/-! ### The braiding morphisms -/

/-- The R-symbol `R s t u` on admissible labels (`u` in `s ⊗ t`), and zero otherwise, in
particular when a label is `none`. -/
def admR (R : S → S → S → k) : Option S → Option S → S → k
  | some s, some t, u => if N s t u then R s t u else 0
  | _, _, _ => 0

omit [Fintype S] [DecidableEq S] in
/-- A restricted R-symbol on labels that are not `none`. -/
theorem admR_some (R : S → S → S → k) (s t u : S) :
    admR N R (some s) (some t) u = if N s t u then R s t u else 0 := rfl

omit [Fintype S] [DecidableEq S] in
/-- A restricted R-symbol vanishes when the first label is `none`. -/
theorem admR_none_left (R : S → S → S → k) (b : Option S) (u : S) : admR N R none b u = 0 := rfl

omit [Fintype S] [DecidableEq S] in
/-- A restricted R-symbol vanishes when the second label is `none`. -/
theorem admR_none_right (R : S → S → S → k) (a : Option S) (u : S) : admR N R a none u = 0 := by
  rcases a with _ | s <;> rfl

omit [Fintype S] [DecidableEq S] in
/-- Where a restricted R-symbol does not vanish, the labels are admissible. -/
theorem admR_ne_zero {R : S → S → S → k} {a b : Option S} {u : S} (h : admR N R a b u ≠ 0) :
    ∃ s t, a = some s ∧ b = some t ∧ N s t u := by
  rcases a with _ | s <;> rcases b with _ | t <;>
    simp only [admR, ne_eq, not_true_eq_false] at h
  by_cases hc : N s t u
  · exact ⟨s, t, rfl, rfl, hc⟩
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- The matrix of the braiding morphism `X ⊗ Y ⟶ Y ⊗ X`: the summand `u` over the indices
`i`, `j` is sent to the summand `u` over `j`, `i`, multiplied by the R-symbol `R s t u` for the
labels `s`, `t` of `i`, `j`. -/
noncomputable def braidMat (R : S → S → S → k) (X Y : Obj k S) :
    Matrix (X.1 × Y.1 × S) (Y.1 × X.1 × S) k :=
  fun (i, j, u) (j', i', u') =>
    if i = i' ∧ j = j' ∧ u = u' then admR N R (X.2.2 i) (Y.2.2 j) u else 0

omit [Fintype S] in
/-- The entries of the matrix of a braiding morphism. -/
theorem braidMat_apply (R : S → S → S → k) (X Y : Obj k S) (i : X.1) (j : Y.1) (u : S)
    (j' : Y.1) (i' : X.1) (u' : S) :
    braidMat N R X Y (i, j, u) (j', i', u') =
      if i = i' ∧ j = j' ∧ u = u' then admR N R (X.2.2 i) (Y.2.2 j) u else 0 := rfl

/-- A sum against a row of the matrix of a braiding morphism has a single term. -/
theorem sum_braidMat_mul (R : S → S → S → k) (X Y : Obj k S) (i : X.1) (j : Y.1) (u : S)
    (φ : Y.1 × X.1 × S → k) :
    ∑ p, braidMat N R X Y (i, j, u) p * φ p = admR N R (X.2.2 i) (Y.2.2 j) u * φ (j, i, u) := by
  rw [Fintype.sum_eq_single (j, i, u)]
  · rw [braidMat_apply, if_pos ⟨rfl, rfl, rfl⟩]
  · rintro ⟨j', i', u'⟩ hm
    rw [braidMat_apply, if_neg, zero_mul]
    rintro ⟨rfl, rfl, rfl⟩
    exact hm rfl

/-- A sum against a column of the matrix of a braiding morphism has a single term. -/
theorem sum_mul_braidMat (R : S → S → S → k) (X Y : Obj k S) (j : Y.1) (i : X.1) (u : S)
    (φ : X.1 × Y.1 × S → k) :
    ∑ p, φ p * braidMat N R X Y p (j, i, u) = φ (i, j, u) * admR N R (X.2.2 i) (Y.2.2 j) u := by
  rw [Fintype.sum_eq_single (i, j, u)]
  · rw [braidMat_apply, if_pos ⟨rfl, rfl, rfl⟩]
  · rintro ⟨i', j', u'⟩ hm
    rw [braidMat_apply, if_neg, mul_zero]
    rintro ⟨rfl, rfl, rfl⟩
    exact hm rfl

/-- The fusion rules are symmetric: `u` occurs in `s ⊗ t` exactly when it occurs in
`t ⊗ s`. -/
def SymmFusion : Prop := ∀ s t u, N s t u → N t s u

variable {N}

omit [Fintype S] [DecidableEq S] in
/-- For symmetric fusion rules the label of a summand of `X ⊗ Y` is the label of the
corresponding summand of `Y ⊗ X`. -/
theorem tensorLabel_comm (hN : SymmFusion N) (a b : Option S) (u : S) :
    tensorLabel N a b u = tensorLabel N b a u := by
  rcases a with _ | s <;> rcases b with _ | t <;> simp only [tensorLabel]
  by_cases h : N s t u
  · rw [if_pos h, if_pos (hN s t u h)]
  · rw [if_neg h, if_neg (fun h' => h (hN t s u h'))]

theorem braidMat_mem (hN : SymmFusion N) (R : S → S → S → k) (X Y : Obj k S) :
    braidMat N R X Y ∈ homSubmodule (tensorObj N X Y) (tensorObj N Y X) := by
  rintro ⟨i, j, u⟩ ⟨j', i', u'⟩ h
  rw [braidMat_apply]
  split_ifs with hc
  · obtain ⟨rfl, rfl, rfl⟩ := hc
    by_contra hne
    obtain ⟨s, t, hs, ht, hst⟩ := admR_ne_zero N hne
    refine h ?_
    simp [tensorLabel, hs, ht, hst, hN s t u hst]
  · rfl

/-- The braiding morphism `X ⊗ Y ⟶ Y ⊗ X` with the R-symbols `R`, for symmetric fusion
rules. -/
noncomputable def braidHom (hN : SymmFusion N) (R : S → S → S → k) (X Y : Obj k S) :
    tensorObj N X Y ⟶ tensorObj N Y X :=
  ⟨braidMat N R X Y, braidMat_mem hN R X Y⟩

/-- The entries of a braiding morphism. -/
theorem braidHom_apply (hN : SymmFusion N) (R : S → S → S → k) (X Y : Obj k S) (i : X.1)
    (j : Y.1) (u : S) (j' : Y.1) (i' : X.1) (u' : S) :
    (braidHom hN R X Y).1 (i, j, u) (j', i', u') =
      if i = i' ∧ j = j' ∧ u = u' then admR N R (X.2.2 i) (Y.2.2 j) u else 0 := rfl

/-- Composition with a braiding morphism on the right: only one summand contributes. -/
theorem comp_braidHom_val (hN : SymmFusion N) (R : S → S → S → k) {W : Obj k S} (X Y : Obj k S)
    (f : W ⟶ tensorObj N X Y) (a : W.1) (j : Y.1) (i : X.1) (u : S) :
    (f ≫ braidHom hN R X Y).1 a (j, i, u) =
      f.1 a (i, j, u) * admR N R (X.2.2 i) (Y.2.2 j) u := by
  rw [comp_val]
  exact sum_mul_braidMat N R X Y j i u _

/-- Composition with a braiding morphism on the left: only one summand contributes. -/
theorem braidHom_comp_val (hN : SymmFusion N) (R : S → S → S → k) {W : Obj k S} (X Y : Obj k S)
    (g : tensorObj N Y X ⟶ W) (i : X.1) (j : Y.1) (u : S) (c : W.1) :
    (braidHom hN R X Y ≫ g).1 (i, j, u) c =
      admR N R (X.2.2 i) (Y.2.2 j) u * g.1 (j, i, u) c := by
  rw [comp_val]
  exact sum_braidMat_mul N R X Y i j u _

/-- The braiding morphisms are natural. -/
theorem braidHom_naturality (hN : SymmFusion N) (R : S → S → S → k) {X X' Y Y' : Obj k S}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom N f g ≫ braidHom hN R X' Y' = braidHom hN R X Y ≫ tensorHom N g f := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨j', i', u'⟩
  rw [comp_braidHom_val, braidHom_comp_val, tensorHom_val, tensorHom_val, tensorMat_apply,
    tensorMat_apply]
  by_cases hu : u = u'
  swap
  · simp [hu]
  subst hu
  by_cases h1 : X.2.2 i = X'.2.2 i' ∧ X.2.2 i ≠ none
  swap
  · simp [val_eq_zero f h1]
  by_cases h2 : Y.2.2 j = Y'.2.2 j' ∧ Y.2.2 j ≠ none
  swap
  · simp [val_eq_zero g h2]
  rw [← h1.1, ← h2.1, tensorLabel_comm hN (Y.2.2 j) (X.2.2 i) u]
  by_cases hR : admR N R (X.2.2 i) (Y.2.2 j) u = 0
  · simp [hR]
  · obtain ⟨s, t, hs, ht, hst⟩ := admR_ne_zero N hR
    simp only [hs, ht, tensorLabel, hst, if_true, true_and, ne_eq, reduceCtorEq,
      not_false_eq_true]
    ring

/-- A braiding morphism followed by the braiding morphism of the inverse R-symbols is the
identity. -/
theorem braidHom_braidHom (hN : SymmFusion N) {R R' : S → S → S → k}
    (hR : FSymbol.IsInverseBraiding N R R') (X Y : Obj k S) :
    braidHom hN R X Y ≫ braidHom hN R' Y X = 𝟙 (tensorObj N X Y) := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩
  rw [braidHom_comp_val, braidHom_apply, id_val, tensorObj_lbl, Prod.mk.injEq, Prod.mk.injEq]
  by_cases hc : i = i' ∧ j = j' ∧ u = u'
  swap
  · rw [if_neg (fun h => hc ⟨h.2.1, h.1, h.2.2⟩), mul_zero, if_neg (fun h => hc h.1)]
  obtain ⟨rfl, rfl, rfl⟩ := hc
  rw [if_pos ⟨rfl, rfl, rfl⟩]
  rcases hX : X.2.2 i with _ | s
  · simp [admR_none_left, tensorLabel]
  rcases hY : Y.2.2 j with _ | t
  · simp [admR_none_right, tensorLabel]
  have h := hR s t u
  by_cases hst : N s t u
  · simp only [admR_some, if_pos hst, if_pos (hN s t u hst), tensorLabel, true_and, ne_eq,
      reduceCtorEq, not_false_eq_true, if_true]
    rw [h, if_pos hst]
  · simp [admR_some, tensorLabel, hst]

/-- The braiding morphisms act on the basis vectors of the fusion channels by the R-symbols:
the basis vector of the channel `u` of `s ⊗ t` is sent to `R s t u` times the basis vector of
the channel `u` of `t ⊗ s`. -/
theorem vec_braidHom (hN : SymmFusion N) (R : S → S → S → k) (s t u : S) :
    vec N s t u ≫ braidHom hN R (unitObj s) (unitObj t) = R s t u • vec N t s u := by
  apply hom_ext
  rintro i ⟨b, a, c⟩
  rw [comp_braidHom_val, smul_val, show (vec N s t u).1 i (a, b, c) = _ from vec_val N s t u i a b c,
    show (vec N t s u).1 i (b, a, c) = _ from vec_val N t s u i b a c, unitObj_lbl, unitObj_lbl,
    admR_some]
  by_cases hc : c = u ∧ N s t u
  · obtain ⟨rfl, hst⟩ := hc
    rw [if_pos ⟨rfl, hst⟩, if_pos hst, if_pos ⟨rfl, hN s t c hst⟩, one_mul, mul_one]
  · rw [if_neg hc, zero_mul, if_neg (fun h => hc ⟨h.1, hN t s u h.2⟩), mul_zero]

/-! ### The hexagon identities -/

variable {F G : S → S → S → S → S → S → k}

omit [DecidableEq S] in
/-- The hexagon equation on restricted symbols with labels that are not `none`. -/
theorem hexagonForward_some (hN : SymmFusion N) (hS : FSymbol.Supported N F)
    {R : S → S → S → k} (hH : FSymbol.HexagonForward F R) (s t u v x z : S) :
    ∑ y, adm N F (some s) (some t) (some u) v x y *
        (admR N R (some s) (tensorLabel N (some t) (some u) y) v *
          adm N F (some t) (some u) (some s) v y z) =
      admR N R (some s) (some t) x *
        (adm N F (some t) (some s) (some u) v x z * admR N R (some s) (some u) z) := by
  have key : ∀ y, adm N F (some s) (some t) (some u) v x y *
      (admR N R (some s) (tensorLabel N (some t) (some u) y) v *
        adm N F (some t) (some u) (some s) v y z) =
      F s t u v x y * R s y v * F t u s v y z := by
    intro y
    rw [adm_some N hS, adm_some N hS]
    by_cases h0 : F s t u v x y = 0
    · rw [h0, zero_mul, zero_mul, zero_mul]
    · obtain ⟨-, -, h3, h4⟩ := hS s t u v x y h0
      simp only [tensorLabel, if_pos h3, admR_some, if_pos h4]
      ring
  rw [Finset.sum_congr rfl fun y _ => key y, hH s t u v x z, adm_some N hS]
  by_cases h0 : F t s u v x z = 0
  · rw [h0, mul_zero, zero_mul, zero_mul, mul_zero]
  · obtain ⟨h1, -, h3, -⟩ := hS t s u v x z h0
    rw [admR_some, admR_some, if_pos (hN t s x h1), if_pos h3]
    ring

/-- The first hexagon identity: the two ways of moving `X` to the right of `Y ⊗ Z` agree. -/
theorem hexagon_forward (hN : SymmFusion N) (hS : FSymbol.Supported N F)
    {R : S → S → S → k} (hH : FSymbol.HexagonForward F R) (X Y Z : Obj k S) :
    assocHom N F X Y Z ≫ braidHom hN R X (tensorObj N Y Z) ≫ assocHom N F Y Z X =
      tensorHom N (braidHom hN R X Y) (𝟙 Z) ≫ assocHom N F Y X Z ≫
        tensorHom N (𝟙 Y) (braidHom hN R X Z) := by
  apply hom_ext
  rintro ⟨⟨i, j, x⟩, l, v⟩ ⟨j', ⟨l', i', z⟩, v'⟩
  -- the left-hand side: a sum over the channels `y` of `Y ⊗ Z`
  have hL : (assocHom N F X Y Z ≫ braidHom hN R X (tensorObj N Y Z) ≫ assocHom N F Y Z X).1
      ((i, j, x), l, v) (j', (l', i', z), v') =
      ∑ y, adm N F (X.2.2 i) (Y.2.2 j) (Z.2.2 l) v x y *
        (admR N R (X.2.2 i) (tensorLabel N (Y.2.2 j) (Z.2.2 l) y) v *
          (if j = j' ∧ l = l' ∧ i = i' ∧ v = v' then
            adm N F (Y.2.2 j) (Z.2.2 l) (X.2.2 i) v y z else 0)) := by
    rw [comp_val,
      ← Fintype.sum_of_injective (fun y : S => ((i, (j, l, y), v) : X.1 × (Y.1 × Z.1 × S) × S))
        (fun y y' h => by simpa using h) _ _ ?_ (fun _ => rfl)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [braidHom_comp_val, assocHom_val, assocHom_val, assocMat_apply, assocMat_apply,
        if_pos ⟨rfl, rfl, rfl, rfl⟩, tensorObj_lbl]
    · rintro ⟨a, ⟨b, c, y⟩, v1⟩ hm
      rw [assocHom_val, assocMat_apply]
      by_cases hα : i = a ∧ j = b ∧ l = c ∧ v = v1
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hα
        exact absurd ⟨y, rfl⟩ hm
      · rw [if_neg hα, zero_mul]
  -- the right-hand side: a single term
  have hR : (tensorHom N (braidHom hN R X Y) (𝟙 Z) ≫ assocHom N F Y X Z ≫
      tensorHom N (𝟙 Y) (braidHom hN R X Z)).1 ((i, j, x), l, v) (j', (l', i', z), v') =
      admR N R (X.2.2 i) (Y.2.2 j) x *
        ((if j = j' ∧ i = i' ∧ l = l' ∧ v = v' then
            adm N F (Y.2.2 j) (X.2.2 i) (Z.2.2 l) v x z else 0) *
          admR N R (X.2.2 i') (Z.2.2 l') z) := by
    rw [tensorHom_id_comp_val]
    erw [sum_braidMat_mul N R X Y i j x]
    rw [comp_id_tensorHom_val]
    erw [sum_mul_braidMat N R X Z l' i' z]
    rw [assocHom_val, assocMat_apply]
  rw [hL, hR]
  by_cases hc : j = j' ∧ l = l' ∧ i = i' ∧ v = v'
  swap
  · rw [Finset.sum_eq_zero fun y _ => by rw [if_neg hc, mul_zero, mul_zero],
      if_neg (fun h => hc ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩), zero_mul, mul_zero]
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
  simp only [and_self, if_true]
  rcases hX : X.2.2 i with _ | s
  · simp [adm_none_left, adm_none_mid, admR_none_left]
  rcases hY : Y.2.2 j with _ | t
  · simp [adm_none_left, adm_none_mid, admR_none_right]
  rcases hZ : Z.2.2 l with _ | u
  · simp [adm_none_right, adm_none_mid, admR_none_right]
  exact hexagonForward_some hN hS hH s t u v x z

/-- The second hexagon identity: the two ways of moving `Z` to the left of `X ⊗ Y` agree. It
is the first hexagon identity for the inverse braiding morphisms, inverted. -/
theorem hexagon_reverse (hN : SymmFusion N) (hS : FSymbol.Supported N F)
    (hI : FSymbol.IsInverse N F G) {R R' : S → S → S → k}
    (hR : FSymbol.IsInverseBraiding N R R') (hH : FSymbol.HexagonForward F R')
    (X Y Z : Obj k S) :
    assocInv N G X Y Z ≫ braidHom hN R (tensorObj N X Y) Z ≫ assocInv N G Z X Y =
      tensorHom N (𝟙 X) (braidHom hN R Y Z) ≫ assocInv N G X Z Y ≫
        tensorHom N (braidHom hN R X Z) (𝟙 Y) := by
  have hR' : FSymbol.IsInverseBraiding N R' R := hR.symm hN
  have h1 : (assocInv N G X Y Z ≫ braidHom hN R (tensorObj N X Y) Z ≫ assocInv N G Z X Y) ≫
      (assocHom N F Z X Y ≫ braidHom hN R' Z (tensorObj N X Y) ≫ assocHom N F X Y Z) =
      𝟙 _ := by
    rw [Category.assoc, Category.assoc, ← Category.assoc (assocInv N G Z X Y),
      assocInv_assocHom N hS hI, Category.id_comp, ← Category.assoc (braidHom hN R _ _),
      braidHom_braidHom hN hR, Category.id_comp, assocInv_assocHom N hS hI]
  have h2 : (tensorHom N (braidHom hN R' Z X) (𝟙 Y) ≫ assocHom N F X Z Y ≫
      tensorHom N (𝟙 X) (braidHom hN R' Z Y)) ≫
      (tensorHom N (𝟙 X) (braidHom hN R Y Z) ≫ assocInv N G X Z Y ≫
        tensorHom N (braidHom hN R X Z) (𝟙 Y)) = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, ← Category.assoc (tensorHom N (𝟙 X) _),
      ← tensorHom_comp, Category.id_comp, braidHom_braidHom hN hR', tensorHom_id,
      Category.id_comp, ← Category.assoc (assocHom N F X Z Y), assocHom_assocInv N hS hI,
      Category.id_comp, ← tensorHom_comp, Category.id_comp, braidHom_braidHom hN hR',
      tensorHom_id]
  rw [← Category.comp_id (assocInv N G X Y Z ≫ _), ← h2, ← hexagon_forward hN hS hH Z X Y,
    ← Category.assoc, h1, Category.id_comp]

/-! ### The braided structure -/

variable {e : S}

/-- The braided structure of the matrix model with symmetric fusion rules `N`: the braiding
`X ⊗ Y ≅ Y ⊗ X` has the entries `R s t u` on the summand `u` over indices with the labels `s`,
`t`, its inverse has the entries `R' t s u`, and the R-symbols `R` and `R'` both satisfy the
hexagon equation. -/
@[instance_reducible]
noncomputable def braidedCategory (h : Coherent N F G e) (hN : SymmFusion N)
    {R R' : S → S → S → k} (hR : FSymbol.IsInverseBraiding N R R')
    (hH : FSymbol.HexagonForward F R) (hH' : FSymbol.HexagonForward F R') :
    @BraidedCategory (Obj k S) _ (monoidalCategory N F G e h) :=
  letI := monoidalCategory N F G e h
  { braiding := fun X Y =>
      ⟨braidHom hN R X Y, braidHom hN R' Y X, braidHom_braidHom hN hR X Y,
        braidHom_braidHom hN (hR.symm hN) Y X⟩
    braiding_naturality_right := fun X _ _ f => braidHom_naturality hN R (𝟙 X) f
    braiding_naturality_left := fun f Z => braidHom_naturality hN R f (𝟙 Z)
    hexagon_forward := hexagon_forward hN h.1 hH
    hexagon_reverse := hexagon_reverse hN h.1 h.2.2.1 hR hH' }

end FusionMat

namespace FSymbol.Fibonacci

open CategoryTheory MonoidalCategory

/-! ### The braiding of the Fibonacci categories -/

/-- The Fibonacci fusion rules are symmetric. -/
theorem symmFusion : FusionMat.SymmFusion fusion :=
  fun _ _ _ => fusion_symm

namespace Fib

variable {k : Type v} [Field k]

/-- The braiding of a Fibonacci category whose parameter `a` is `z - z⁴ - 1` for a primitive
tenth root of unity `z`, with the R-symbols `R^{ττ}_1 = z⁶` and `R^{ττ}_τ = z³`; the inverse
braiding has the R-symbols `z⁴` and `z⁷`. -/
@[instance_reducible]
noncomputable def braidedCategory (d : Datum k) (z : k)
    (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0) (ha : d.a = z - z ^ 4 - 1) :
    BraidedCategory (Fib d) :=
  FusionMat.braidedCategory d.coherent symmFusion (isInverseBraiding z hz)
    (by rw [ha]; exact hexagonForward z d.b hz (ha ▸ d.b_mul_self))
    (by rw [ha]; exact hexagonForward_inv z d.b hz (ha ▸ d.b_mul_self))

/-- The braiding of a Fibonacci category acts on the basis vectors of the fusion channels of
its realisation by the R-symbols it was built from. -/
theorem realization_v_braiding (d : Datum k) (z : k) (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0)
    (ha : d.a = z - z ^ 4 - 1) (s t u : Fin 2) :
    letI := braidedCategory d z hz ha
    (realization d).v s t u ≫ (β_ ((realization d).X s) ((realization d).X t)).hom =
      rSymbol (z ^ 6) (z ^ 3) s t u • (realization d).v t s u :=
  FusionMat.vec_braidHom symmFusion _ s t u

/-- The braiding of the Fibonacci category over the complex numbers, at `ζ = e^{πi/5}`:
`R^{ττ}_1 = ζ⁶ = e^{-4πi/5}` and `R^{ττ}_τ = ζ³ = e^{3πi/5}`. -/
noncomputable instance complexBraidedCategory : BraidedCategory (Fib complexDatum) :=
  braidedCategory complexDatum zeta zeta_cyclotomic rfl

open scoped Classical in
/-- The entries of the braiding of the Fibonacci category over the complex numbers. -/
theorem braiding_hom_apply (X Y : Fib complexDatum) (i : X.1) (j : Y.1) (u : Fin 2) (j' : Y.1)
    (i' : X.1) (u' : Fin 2) :
    (β_ X Y).hom.1 (i, j, u) (j', i', u') =
      if i = i' ∧ j = j' ∧ u = u' then
        FusionMat.admR fusion (rSymbol (zeta ^ 6) (zeta ^ 3)) (X.2.2 i) (Y.2.2 j) u
      else 0 :=
  rfl

open scoped Classical in
/-- The entries of the inverse braiding of the Fibonacci category over the complex numbers. -/
theorem braiding_inv_apply (X Y : Fib complexDatum) (j : Y.1) (i : X.1) (u : Fin 2) (i' : X.1)
    (j' : Y.1) (u' : Fin 2) :
    (β_ X Y).inv.1 (j, i, u) (i', j', u') =
      if j = j' ∧ i = i' ∧ u = u' then
        FusionMat.admR fusion (rSymbol (zeta ^ 4) (zeta ^ 7)) (Y.2.2 j) (X.2.2 i) u
      else 0 :=
  rfl

end Fib

end FSymbol.Fibonacci

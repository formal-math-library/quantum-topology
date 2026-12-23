import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Functors out of the dotted Temperley–Lieb category with shifts

A linear functor on `ShiftedDottedTL` is given by an object for every shift and number of strands
and a morphism for every generator among parallel strands, subject to the interchange law and
the local relations with any strands on the two sides. In this form a satellite of a diagram,
given on dots, cups and caps, becomes a functor of the colour.

## Main definitions

* `FoamCat.DottedTLValues`: the values with their relations.
* `FoamCat.DottedTLValues.lift`: the functor.

## Main results

* `FoamCat.DottedTLValues.lift_map_gen`: its values on generators.
-/

noncomputable section

namespace FoamCat

open CategoryTheory CategoryTheory.Limits PresentedBicategory

/-- Values for the generators of the shifted dotted Temperley–Lieb category: the interchange law
and the seven local relations hold among any strands. -/
structure DottedTLValues (k : Type) [CommRing k] (C : Type*) [Category C] [Preadditive C]
    [Linear k C] where
  /-- The value at `q^t cⁿ`. -/
  obj : ℤ → ℕ → C
  /-- The value of a generator among parallel strands. -/
  gen (g : DottedTLGen) (t s : ℤ) (a b n m : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hd : t - s = g.degree) : obj t n ⟶ obj s m
  /-- Generators side by side commute. -/
  interchange (g g' : DottedTLGen) (p q r : ℕ) (t s s' u : ℤ) (n m m' l : ℕ)
    (hn : p + g.dom + (q + g'.dom + r) = n) (hm : p + g.cod + (q + g'.dom + r) = m)
    (hn' : p + g.dom + q + g'.dom + r = n) (hm' : p + g.dom + q + g'.cod + r = m')
    (hm₂ : p + g.cod + q + g'.dom + r = m) (hl : p + g.cod + q + g'.cod + r = l)
    (hm₃ : p + g.dom + (q + g'.cod + r) = m') (hl' : p + g.cod + (q + g'.cod + r) = l)
    (h₁ : t - s = g.degree) (h₂ : s - u = g'.degree) (h₃ : t - s' = g'.degree)
    (h₄ : s' - u = g.degree) :
    gen g t s p (q + g'.dom + r) n m hn hm h₁ ≫
        gen g' s u (p + g.cod + q) r m l hm₂ hl h₂ =
      gen g' t s' (p + g.dom + q) r n m' hn' hm' h₃ ≫
        gen g s' u p (q + g'.cod + r) m' l hm₃ hl' h₄
  /-- The first zigzag. -/
  zigzag (t : ℤ) (a b n m : ℕ) (h₁ : a + DottedTLGen.cup.dom + (1 + b) = n)
    (h₂ : a + DottedTLGen.cup.cod + (1 + b) = m) (h₃ : a + 1 + DottedTLGen.cap.dom + b = m)
    (h₄ : a + 1 + DottedTLGen.cap.cod + b = n) :
    gen .cup t t a (1 + b) n m h₁ h₂ (sub_self t) ≫
      gen .cap t t (a + 1) b m n h₃ h₄ (sub_self t) = 𝟙 _
  /-- The second zigzag. -/
  zigzag' (t : ℤ) (a b n m : ℕ) (h₁ : a + 1 + DottedTLGen.cup.dom + b = n)
    (h₂ : a + 1 + DottedTLGen.cup.cod + b = m) (h₃ : a + DottedTLGen.cap.dom + (1 + b) = m)
    (h₄ : a + DottedTLGen.cap.cod + (1 + b) = n) :
    gen .cup t t (a + 1) b n m h₁ h₂ (sub_self t) ≫
      gen .cap t t a (1 + b) m n h₃ h₄ (sub_self t) = 𝟙 _
  /-- A dot slides along a cap. -/
  dotCap (t s : ℤ) (a b n m : ℕ) (h₁ : a + DottedTLGen.dot.dom + (1 + b) = n)
    (h₁' : a + DottedTLGen.dot.cod + (1 + b) = n) (h₂ : a + 1 + DottedTLGen.dot.dom + b = n)
    (h₂' : a + 1 + DottedTLGen.dot.cod + b = n) (h₃ : a + DottedTLGen.cap.dom + b = n)
    (h₄ : a + DottedTLGen.cap.cod + b = m) (hd : t - s = 2) :
    gen .dot t s a (1 + b) n n h₁ h₁' hd ≫ gen .cap s s a b n m h₃ h₄ (sub_self s) =
      gen .dot t s (a + 1) b n n h₂ h₂' hd ≫ gen .cap s s a b n m h₃ h₄ (sub_self s)
  /-- A dot slides along a cup. -/
  dotCup (t s : ℤ) (a b n m : ℕ) (h₁ : a + DottedTLGen.dot.dom + (1 + b) = m)
    (h₁' : a + DottedTLGen.dot.cod + (1 + b) = m) (h₂ : a + 1 + DottedTLGen.dot.dom + b = m)
    (h₂' : a + 1 + DottedTLGen.dot.cod + b = m) (h₃ : a + DottedTLGen.cup.dom + b = n)
    (h₄ : a + DottedTLGen.cup.cod + b = m) (hd : t - s = 2) :
    gen .cup t t a b n m h₃ h₄ (sub_self t) ≫ gen .dot t s a (1 + b) m m h₁ h₁' hd =
      gen .cup t t a b n m h₃ h₄ (sub_self t) ≫ gen .dot t s (a + 1) b m m h₂ h₂' hd
  /-- A circle is `2`. -/
  circle (t : ℤ) (a b n m : ℕ) (h₁ : a + DottedTLGen.cup.dom + b = n)
    (h₂ : a + DottedTLGen.cup.cod + b = m) (h₃ : a + DottedTLGen.cap.dom + b = m)
    (h₄ : a + DottedTLGen.cap.cod + b = n) :
    gen .cup t t a b n m h₁ h₂ (sub_self t) ≫ gen .cap t t a b m n h₃ h₄ (sub_self t) =
      (2 : k) • 𝟙 _
  /-- Two dots on a strand vanish. -/
  dotSq (t s u : ℤ) (a b n : ℕ) (h₁ : a + DottedTLGen.dot.dom + b = n)
    (h₂ : a + DottedTLGen.dot.cod + b = n) (hd : t - s = 2) (hd' : s - u = 2) :
    gen .dot t s a b n n h₁ h₂ hd ≫ gen .dot s u a b n n h₁ h₂ hd' = 0
  /-- The dots on two neighbouring strands. -/
  neck (t s : ℤ) (a b n m : ℕ) (h₁ : a + DottedTLGen.dot.dom + (1 + b) = n)
    (h₁' : a + DottedTLGen.dot.cod + (1 + b) = n) (h₂ : a + 1 + DottedTLGen.dot.dom + b = n)
    (h₂' : a + 1 + DottedTLGen.dot.cod + b = n) (h₃ : a + DottedTLGen.cap.dom + b = n)
    (h₄ : a + DottedTLGen.cap.cod + b = m) (h₅ : a + DottedTLGen.cup.dom + b = m)
    (h₆ : a + DottedTLGen.cup.cod + b = n) (hd : t - s = 2) :
    gen .dot t s a (1 + b) n n h₁ h₁' hd + gen .dot t s (a + 1) b n n h₂ h₂' hd =
      gen .dot t s a (1 + b) n n h₁ h₁' hd ≫ gen .cap s s a b n m h₃ h₄ (sub_self s) ≫
          gen .cup s s a b m n h₅ h₆ (sub_self s) +
        gen .cap t t a b n m h₃ h₄ (sub_self t) ≫ gen .cup t t a b m n h₅ h₆ (sub_self t) ≫
          gen .dot t s a (1 + b) n n h₁ h₁' hd

namespace DottedTLValues

variable {k : Type} [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  (V : DottedTLValues k C)

/-- The number of strands below a layer. -/
abbrev below (l : Layer Unit DottedTLGen) : ℕ := l.1.length + l.2.1.dom + l.2.2.length

/-- The number of strands above a layer. -/
abbrev above (l : Layer Unit DottedTLGen) : ℕ := l.1.length + l.2.1.cod + l.2.2.length

/-- The value of a list of layers, zero unless numbers of strands and degrees fit. -/
def evalList (s : ℤ) (m : ℕ) : ∀ (t : ℤ) (n : ℕ), List (Layer Unit DottedTLGen) →
    (V.obj t n ⟶ V.obj s m)
  | t, n, [] => if h : t = s ∧ n = m then eqToHom (by rw [h.1, h.2]) else 0
  | t, n, l :: d => if h : below l = n then
      V.gen l.2.1 t (t - l.2.1.degree) l.1.length l.2.2.length n (above l) h rfl
          (sub_sub_cancel t _) ≫ evalList s m (t - l.2.1.degree) (above l) d
    else 0

/-- The empty list is the identity. -/
@[simp]
theorem evalList_nil (t : ℤ) (n : ℕ) : V.evalList t n t n [] = 𝟙 _ := by
  rw [evalList, dif_pos ⟨rfl, rfl⟩, eqToHom_refl]

/-- The value of a fitting first layer. -/
theorem evalList_cons (s t u : ℤ) (m n n' : ℕ) (l : Layer Unit DottedTLGen)
    (d : List (Layer Unit DottedTLGen)) (h : below l = n) (h' : above l = n')
    (hu : t - u = l.2.1.degree) :
    V.evalList s m t n (l :: d) =
      V.gen l.2.1 t u l.1.length l.2.2.length n n' h h' hu ≫ V.evalList s m u n' d := by
  obtain rfl : u = t - l.2.1.degree := by omega
  subst h'
  rw [evalList, dif_pos h]

/-- Lists of another degree have the value zero. -/
theorem evalList_eq_zero (s : ℤ) (m : ℕ) {t : ℤ} {n : ℕ} {d : List (Layer Unit DottedTLGen)}
    (h : t - s ≠ layersDeg DottedTLGen.degree d) : V.evalList s m t n d = 0 := by
  induction d generalizing t n with
  | nil => exact dif_neg fun e => h (by simp [e.1])
  | cons l d ih =>
    rw [evalList]
    split_ifs with hb
    · rw [ih (by simp only [layersDeg_cons] at h; omega), comp_zero]
    · rfl

/-- The value of stacked lists. -/
theorem evalList_append {s u : ℤ} {m n' : ℕ} {e : List (Layer Unit DottedTLGen)} {x y : List Unit}
    (he : IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
      DottedTL.target () x y e) (hx : x.length = n') (hy : y.length = m)
    {t : ℤ} {n : ℕ} (d : List (Layer Unit DottedTLGen))
    (hu : t - u = layersDeg DottedTLGen.degree d) :
    V.evalList s m t n (d ++ e) = V.evalList u n' t n d ≫ V.evalList s m u n' e := by
  induction d generalizing t n with
  | nil =>
    obtain rfl : t = u := by simp only [layersDeg_nil] at hu; omega
    by_cases hn : n = n'
    · subst hn
      rw [evalList_nil, Category.id_comp, List.nil_append]
    · rw [show V.evalList t n' t n [] = 0 from dif_neg fun e => hn e.2, zero_comp,
        List.nil_append]
      cases e with
      | nil =>
        refine dif_neg fun e => hn ?_
        rw [← hx, show x = y from he, hy, e.2]
      | cons l e =>
        rw [evalList, dif_neg fun e => hn ?_]
        rw [← hx, he.2.2.1, ← e]
        simp [below, DottedTL.source, DottedTL.word, Nat.add_assoc]
  | cons l d ih =>
    rw [List.cons_append, evalList, evalList]
    split_ifs with hb
    · rw [Category.assoc]
      exact congrArg _ (ih (by simp only [layersDeg_cons] at hu; omega))
    · rw [zero_comp]

/-- The value of a combination of diagrams. -/
def eval (s : ℤ) (m : ℕ) (t : ℤ) (n : ℕ) :
    PreCell k Unit DottedTLGen →ₗ[k] (V.obj t n ⟶ V.obj s m) :=
  Finsupp.linearCombination k (fun p => V.evalList s m t n (FreeMonoid.toList p)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k)
        (X := Layer Unit DottedTLGen)).toLinearMap

/-- The value of a product of layers. -/
theorem eval_prod (s : ℤ) (m : ℕ) (t : ℤ) (n : ℕ) (d : List (Layer Unit DottedTLGen)) :
    V.eval s m t n (d.map (FreeAlgebra.ι k)).prod = V.evalList s m t n d := by
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Layer Unit DottedTLGen)
      (d.map (FreeAlgebra.ι k)).prod = MonoidAlgebra.single (FreeMonoid.ofList d) 1 := by
    induction d with
    | nil => simp [MonoidAlgebra.one_def]
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih]
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.single_mul_single]
  simp [eval, h]

/-- The value of a product with a list below and a list above. -/
theorem eval_sandwich {y x₀ y₀ : List Unit} {t s : ℤ} {n : ℕ}
    (d e : List (Layer Unit DottedTLGen)) {w : PreCell k Unit DottedTLGen}
    (hw : w ∈ cells k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
      DottedTL.target () x₀ y₀)
    (he : IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
      DottedTL.target () y₀ y e) :
    V.eval s y.length t n ((d.map (FreeAlgebra.ι k)).prod * w * (e.map (FreeAlgebra.ι k)).prod) =
      V.evalList (t - layersDeg DottedTLGen.degree d) x₀.length t n d ≫
        V.eval (s + layersDeg DottedTLGen.degree e) y₀.length
            (t - layersDeg DottedTLGen.degree d) x₀.length w ≫
          V.evalList s y.length (s + layersDeg DottedTLGen.degree e) y₀.length e := by
  induction hw using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [mul_add, add_mul, ha, hb]
  | smul c a _ ha => simp [ha]
  | mem a ha =>
    obtain ⟨f, hf, rfl⟩ := ha
    rw [← List.prod_append, ← List.map_append, ← List.prod_append, ← List.map_append, eval_prod,
      eval_prod, List.append_assoc]
    rw [V.evalList_append (hf.append he) rfl rfl d (sub_sub_cancel t _)]
    by_cases hdeg : t - layersDeg DottedTLGen.degree d - (s + layersDeg DottedTLGen.degree e) =
        layersDeg DottedTLGen.degree f
    · rw [V.evalList_append he rfl rfl f hdeg]
    · rw [V.evalList_eq_zero _ _ hdeg, zero_comp, comp_zero]
      refine (congrArg _ (V.evalList_eq_zero _ _ ?_)).trans comp_zero
      rw [layersDeg_append]
      omega

/-- The value of one fitting layer. -/
theorem evalList_one {t s : ℤ} {n m a b : ℕ} (l : Layer Unit DottedTLGen) (ha : l.1.length = a)
    (hb : l.2.2.length = b) (hn : a + l.2.1.dom + b = n) (hm : a + l.2.1.cod + b = m)
    (hd : t - s = l.2.1.degree) :
    V.evalList s m t n [l] = V.gen l.2.1 t s a b n m hn hm hd := by
  subst ha hb
  rw [V.evalList_cons s t s m n m l [] hn hm hd, evalList_nil, Category.comp_id]

/-- The value of a fitting layer followed by others, with the numbers of strands named. -/
theorem evalList_step {t s u : ℤ} {n n' m a b : ℕ} (l : Layer Unit DottedTLGen)
    (d : List (Layer Unit DottedTLGen)) (ha : l.1.length = a) (hb : l.2.2.length = b)
    (hn : a + l.2.1.dom + b = n) (hn' : a + l.2.1.cod + b = n') (hu : t - u = l.2.1.degree) :
    V.evalList s m t n (l :: d) =
      V.gen l.2.1 t u a b n n' hn hn' hu ≫ V.evalList s m u n' d := by
  subst ha hb
  exact V.evalList_cons s t u m n n' l d hn hn' hu

/-- The value of the empty diagram. -/
theorem eval_one (s : ℤ) (m : ℕ) (t : ℤ) (n : ℕ) : V.eval s m t n 1 = V.evalList s m t n [] := by
  simpa using V.eval_prod s m t n []

open DottedTL DottedTLGen in
/-- The relations among any strands have the value zero. -/
theorem eval_whisk_relation {x y : List Unit} {ρ : PreCell k Unit DottedTLGen}
    (h : DottedTL.Relation k x y ρ) (u v : List Unit) (t s : ℤ) :
    V.eval s (u ++ y ++ v).length t (u ++ x ++ v).length (whisk k u v ρ) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, (u ++ x ++ v).length = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, (u ++ y ++ v).length = m := ⟨_, rfl⟩
  rw [hn, hm]
  cases h <;> simp only [List.length_append, word, List.length_replicate] at hn hm <;>
    subst hn hm <;>
    simp only [map_sub, map_add, map_smul, map_one, diagram, whisk_prod, eval_prod, eval_one] <;>
    simp only [List.map_cons, List.map_nil, layer, word, List.replicate]
  · by_cases hd : t - s = 0
    · obtain rfl : t = s := sub_eq_zero.1 hd
      rw [V.evalList_step (u := t) (n' := u.length + 3 + v.length) (a := u.length)
        (b := 1 + v.length) _ _ (by simp)
          (by simp; omega) (by simp [dom]; omega) (by simp [cod]; omega)
        (sub_self t), V.evalList_one (a := u.length + 1) (b := v.length) _ (by simp) (by simp)
        (by simp [dom]) (by simp [cod]) (sub_self t), evalList_nil, sub_eq_zero]
      exact V.zigzag t _ _ _ _ _ _ _ _
    · rw [evalList_eq_zero _ _ _ (by simpa [degree] using hd),
        evalList_eq_zero _ _ _ (by simpa using hd), sub_zero]
  · by_cases hd : t - s = 0
    · obtain rfl : t = s := sub_eq_zero.1 hd
      rw [V.evalList_step (u := t) (n' := u.length + 3 + v.length) (a := u.length + 1)
        (b := v.length) _ _ (by simp) (by simp) (by simp [dom]) (by simp [cod])
        (sub_self t), V.evalList_one (a := u.length) (b := 1 + v.length) _ (by simp)
          (by simp; omega)
        (by simp [dom]; omega) (by simp [cod]; omega) (sub_self t), evalList_nil, sub_eq_zero]
      exact V.zigzag' t _ _ _ _ _ _ _ _
    · rw [evalList_eq_zero _ _ _ (by simpa [degree] using hd),
        evalList_eq_zero _ _ _ (by simpa using hd), sub_zero]
  · by_cases hd : t - s = 2
    · rw [V.evalList_step (u := s) (n' := u.length + 2 + v.length) (a := u.length)
        (b := 1 + v.length) _ _ (by simp)
          (by simp; omega) (by simp [dom]; omega) (by simp [cod]; omega)
        hd, V.evalList_one (a := u.length) (b := v.length) _ (by simp) (by simp)
        (by simp [dom]) (by simp [cod]) (sub_self s),
        V.evalList_step (u := s) (n' := u.length + 2 + v.length) (a := u.length + 1)
        (b := v.length) _ _ (by simp) (by simp) (by simp [dom]) (by simp [cod]) hd,
        V.evalList_one (a := u.length) (b := v.length) _ (by simp) (by simp)
        (by simp [dom]) (by simp [cod]) (sub_self s), sub_eq_zero]
      exact V.dotCap t s _ _ _ _ _ _ _ _ _ _ hd
    · rw [evalList_eq_zero _ _ _ (by simpa [degree] using hd),
        evalList_eq_zero _ _ _ (by simpa [degree] using hd), sub_zero]
  · by_cases hd : t - s = 2
    · rw [V.evalList_step (u := t) (n' := u.length + 2 + v.length) (a := u.length)
        (b := v.length) _ _ (by simp) (by simp) (by simp [dom]) (by simp [cod]) (sub_self t),
        V.evalList_one (a := u.length) (b := 1 + v.length) _ (by simp)
          (by simp; omega)
        (by simp [dom]; omega) (by simp [cod]; omega) hd,
        V.evalList_step (u := t) (n' := u.length + 2 + v.length) (a := u.length)
        (b := v.length) _ _ (by simp) (by simp) (by simp [dom]) (by simp [cod]) (sub_self t),
        V.evalList_one (a := u.length + 1) (b := v.length) _ (by simp) (by simp)
        (by simp [dom]) (by simp [cod]) hd, sub_eq_zero]
      exact V.dotCup t s _ _ _ _ _ _ _ _ _ _ hd
    · rw [evalList_eq_zero _ _ _ (by simpa [degree] using hd),
        evalList_eq_zero _ _ _ (by simpa [degree] using hd), sub_zero]
  · by_cases hd : t - s = 0
    · obtain rfl : t = s := sub_eq_zero.1 hd
      rw [V.evalList_step (u := t) (n' := u.length + 2 + v.length) (a := u.length)
        (b := v.length) _ _ (by simp) (by simp) (by simp [dom]) (by simp [cod]) (sub_self t),
        V.evalList_one (a := u.length) (b := v.length) _ (by simp) (by simp)
        (by simp [dom]) (by simp [cod]) (sub_self t), evalList_nil, sub_eq_zero]
      exact V.circle t _ _ _ _ _ _ _ _
    · rw [evalList_eq_zero _ _ _ (by simpa [degree] using hd),
        evalList_eq_zero _ _ _ (by simpa using hd), smul_zero, sub_zero]
  · by_cases hd : t - s = 4
    · rw [V.evalList_step (u := t - 2) (n' := u.length + 1 + v.length) (a := u.length)
        (b := v.length) _ _ (by simp) (by simp) (by simp [dom]) (by simp [cod])
        (sub_sub_cancel t 2), V.evalList_one (a := u.length) (b := v.length) _ (by simp) (by simp)
        (by simp [dom]) (by simp [cod]) (by simp [degree]; omega)]
      exact V.dotSq t (t - 2) s _ _ _ _ _ _ _
    · rw [evalList_eq_zero _ _ _ (by simpa [degree] using hd)]
  · by_cases hd : t - s = 2
    · rw [V.evalList_one (a := u.length) (b := 1 + v.length) _ (by simp)
          (by simp; omega)
        (by simp [dom]; omega) (by simp [cod]; omega) hd,
        V.evalList_one (a := u.length + 1) (b := v.length) _ (by simp) (by simp)
        (by simp [dom]) (by simp [cod]) hd,
        V.evalList_step (u := s) (n' := u.length + 2 + v.length) (a := u.length)
        (b := 1 + v.length) _ _ (by simp)
          (by simp; omega) (by simp [dom]; omega) (by simp [cod]; omega)
        hd,
        V.evalList_step (u := s) (n' := u.length + v.length) (a := u.length) (b := v.length) _ _
        (by simp) (by simp) (by simp [dom]) (by simp [cod]) (sub_self s),
        V.evalList_one (a := u.length) (b := v.length) _ (by simp) (by simp)
        (by simp [dom]) (by simp [cod]) (sub_self s),
        V.evalList_step (u := t) (n' := u.length + v.length) (a := u.length) (b := v.length) _ _
        (by simp) (by simp) (by simp [dom]) (by simp [cod]) (sub_self t),
        V.evalList_step (u := t) (n' := u.length + 2 + v.length) (a := u.length) (b := v.length)
        _ _ (by simp) (by simp) (by simp [dom]) (by simp [cod]) (sub_self t),
        V.evalList_one (a := u.length) (b := 1 + v.length) _ (by simp)
          (by simp; omega)
        (by simp [dom]; omega) (by simp [cod]; omega) hd, sub_sub, sub_eq_zero]
      exact V.neck t s _ _ _ _ _ _ _ _ _ _ _ _ hd
    · rw [evalList_eq_zero _ _ _ (by simpa [degree] using hd),
        evalList_eq_zero _ _ _ (by simpa [degree] using hd),
        evalList_eq_zero _ _ _ (by simpa [degree] using hd),
        evalList_eq_zero _ _ _ (by simpa [degree] using hd), add_zero, sub_zero, sub_zero]

/-- The interchange law has the value zero. -/
theorem eval_whisk_exch {x y : List Unit} {ρ : PreCell k Unit DottedTLGen}
    (h : ρ ∈ exch k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
      DottedTL.target () x y) (u v : List Unit) (t s : ℤ) :
    V.eval s (u ++ y ++ v).length t (u ++ x ++ v).length (whisk k u v ρ) = 0 := by
  obtain ⟨p, g, q, g', r, ⟨-, -, hx, -, -, -, hy⟩, -, rfl⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, (u ++ x ++ v).length = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, (u ++ y ++ v).length = m := ⟨_, rfl⟩
  rw [hn, hm]
  have hx' := congrArg List.length hx
  have hy' := congrArg List.length hy
  simp only [List.length_append, DottedTL.source, DottedTL.target, DottedTL.word,
    List.length_replicate] at hn hm hx' hy'
  have pair (l l' : Layer Unit DottedTLGen) :
      FreeAlgebra.ι k l * FreeAlgebra.ι k l' = ([l, l'].map (FreeAlgebra.ι k)).prod := by simp
  rw [pair, pair, map_sub, whisk_prod, whisk_prod, map_sub, eval_prod, eval_prod]
  simp only [List.map_cons, List.map_nil]
  by_cases hd : t - s = g.degree + g'.degree
  · rw [V.evalList_step (u := t - g.degree)
        (n' := u.length + p.length + g.cod + (q.length + g'.dom + (r.length + v.length)))
        (a := u.length + p.length) (b := q.length + g'.dom + (r.length + v.length)) _ _
        (by simp) (by simp [DottedTL.source, DottedTL.word]; omega)
        (show _ + g.dom + _ = n by omega) rfl (sub_sub_cancel t _),
      V.evalList_one (t := t - g.degree) (a := u.length + p.length + g.cod + q.length)
        (b := r.length + v.length) _ (by simp [DottedTL.target, DottedTL.word]; omega) (by simp)
        (show _ + g'.dom + _ = _ by omega) (show _ + g'.cod + _ = m by omega)
        (show _ = g'.degree by omega),
      V.evalList_step (u := t - g'.degree)
        (n' := u.length + p.length + g.dom + (q.length + g'.cod + (r.length + v.length)))
        (a := u.length + p.length + g.dom + q.length) (b := r.length + v.length) _ _
        (by simp [DottedTL.source, DottedTL.word]; omega) (by simp)
        (show _ + g'.dom + _ = n by omega) (show _ + g'.cod + _ = _ by omega)
        (sub_sub_cancel t _),
      V.evalList_one (t := t - g'.degree) (a := u.length + p.length)
        (b := q.length + g'.cod + (r.length + v.length))
        (u ++ p, g, q ++ DottedTL.target g' ++ r ++ v) (by simp)
        (by simp [DottedTL.target, DottedTL.word]; omega) rfl
        (show _ + g.cod + _ = m by omega) (show _ = g.degree by omega),
      sub_eq_zero]
    exact V.interchange g g' _ _ _ t _ _ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rw [evalList_eq_zero _ _ _ (by simpa using hd),
      evalList_eq_zero _ _ _ (by simpa [add_comm] using hd), sub_zero]

/-- All relations have the value zero. -/
theorem eval_ideal {x y : List Unit} {m : PreCell k Unit DottedTLGen}
    (hm : m ∈ ideal k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
      DottedTL.target (DottedTL.relations k) () x y) (t s : ℤ) :
    V.eval s y.length t x.length m = 0 := by
  induction hm using Submodule.span_induction with
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    induction hα using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp [add_mul, ha, hb]
    | smul c a _ ha => simp [ha]
    | mem a ha =>
      obtain ⟨d, hd, rfl⟩ := ha
      induction hβ using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => simp [mul_add, ha, hb]
      | smul c a _ ha => simp [ha]
      | mem b hb =>
        obtain ⟨e, he, rfl⟩ := hb
        rw [V.eval_sandwich d e (whisk_mem_cells u v hρ) he]
        rcases hρR with hρR | hρR
        · rw [V.eval_whisk_relation hρR, zero_comp, comp_zero]
        · rw [V.eval_whisk_exch hρR, zero_comp, comp_zero]

/-- The value of a morphism between two words, with given shifts at the two ends. -/
def mapAux (t s : ℤ) (x y : List Unit) :
    Hom₂ k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source DottedTL.target
        (DottedTL.relations k) () x y →ₗ[k] (V.obj t x.length ⟶ V.obj s y.length) :=
  Submodule.liftQ _ ((V.eval s y.length t x.length).comp (Submodule.subtype _))
    fun m hm => V.eval_ideal (m := m.1) hm t s

/-- Values multiply on a homogeneous first factor. -/
theorem eval_mul {x y z : List Unit} {t u s : ℤ} {m p : PreCell k Unit DottedTLGen}
    (hm : m ∈ PreCell.homogeneousPart k DottedTLGen.degree (t - u))
    (hp : p ∈ cells k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
      DottedTL.target () y z) :
    V.eval s z.length t x.length (m * p) =
      V.eval u y.length t x.length m ≫ V.eval s z.length u y.length p := by
  induction hm using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [add_mul, ha, hb]
  | smul c a _ ha => simp [ha]
  | mem a ha =>
    obtain ⟨d, hd, rfl⟩ := ha
    induction hp using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp [mul_add, ha, hb]
    | smul c a _ ha => simp [ha]
    | mem b hb =>
      obtain ⟨e, he, rfl⟩ := hb
      rw [← List.prod_append, ← List.map_append, eval_prod, eval_prod, eval_prod,
        V.evalList_append he rfl rfl d hd.symm]

/-- The functor on the shifted dotted Temperley–Lieb category with the given values. -/
def lift : ShiftedDottedTL k ⥤ C where
  obj X := V.obj X.2 X.1.1.length
  map {X Y} η := V.mapAux X.2 Y.2 X.1.1 Y.1.1 η.1
  map_id X := (V.eval_one _ _ _ _).trans (V.evalList_nil _ _)
  map_comp {X Y Z} η θ := by
    obtain ⟨m, hm, hm', hη⟩ := (PresentedBicategory.mem_grading_deg_iff DottedTLGen.degree
      fun _ _ _ _ hρ _ => DottedTL.relation_homogeneous k hρ).1 η.2
    obtain ⟨p, hp, hθ⟩ := Hom₂.exists_mk θ.1
    change V.mapAux _ _ _ _ (η.1 ≫ θ.1) = V.mapAux _ _ _ _ η.1 ≫ V.mapAux _ _ _ _ θ.1
    rw [← hη, hθ]
    exact V.eval_mul hm' hp

instance : V.lift.Additive where
  map_add {X Y} f g := map_add (V.mapAux X.2 Y.2 X.1.1 Y.1.1) f.1 g.1

instance : V.lift.Linear k where
  map_smul {X Y} f c := map_smul (V.mapAux X.2 Y.2 X.1.1 Y.1.1) c f.1

/-- The functor at `q^t cⁿ`. -/
theorem lift_obj (t : ℤ) (n : ℕ) : V.lift.obj (ShiftedDottedTL.obj k t n) = V.obj t n :=
  congrArg (V.obj t) List.length_replicate

/-- The functor has the given values on generators. -/
theorem lift_map_gen {n m : ℕ} {t s : ℤ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hd : g.degree = t - s) :
    V.lift.map (ShiftedDottedTL.gen g a b hn hm hd) =
      eqToHom (V.lift_obj t n) ≫ V.gen g t s a b n m hn hm hd.symm ≫
        eqToHom (V.lift_obj s m).symm := by
  have key : ∀ (N M : ℕ) (hN : N = n) (hM : M = m),
      V.evalList s M t N [DottedTL.layer a g b] = eqToHom (congrArg (V.obj t) hN) ≫
        V.gen g t s a b n m hn hm hd.symm ≫ eqToHom (congrArg (V.obj s) hM).symm := by
    rintro N M rfl rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact V.evalList_one _ List.length_replicate List.length_replicate hn hm hd.symm
  exact (V.eval_prod s _ t _ [DottedTL.layer a g b]).trans
    (key _ _ List.length_replicate List.length_replicate)

end DottedTLValues

end FoamCat

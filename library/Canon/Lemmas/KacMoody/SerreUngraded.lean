/-
The quantum Serre relations among the classes of the products of divided powers in the
2-categories with weights, without grading.
-/
import Canon.Lemmas.KacMoody.SerreMate

/-!
# The quantum Serre relations in the 2-categories with weights, without grading

Let `s ≠ t` be two colours such that `Q_st(u, v)` is `c u^m`, with `c` invertible, plus terms
of lower degree in `u`, and let `Q_ts(u, v) = Q_st(v, u)` and `Q i i = 0`. No homogeneity of the
matrix `Q` is asked. The objects `E_s^{(i)} E_t E_s^{(m + 1 - i)}` of Rouquier's category `B`
are the terms of a contractible complex (`KacMoody.B.exists_isContraction_serre`), and so are
their lifts to every 2-category presented with the generators `KacMoody.Gen` whose relations
contain the common relations, and the mates of these lifts. Hence the alternating sums of their
classes in the split Grothendieck category vanish
(`CategoryTheory.Bicategory.IsContraction.sum_neg_one_pow_smul_classOfIdem`). The duality of
the lift of `E_s^a E_t E_s^b` with `F_s^b F_t F_s^a` is
`KacMoody.exists_adjunction_upHom_power_E_power`.

* `KacMoody.B.classOfIdem_upHom_power_E_power`: the class of the lift of
  `E_s^{(a)} E_t E_s^{(b)}` is the class of the image of the idempotent `KacMoody.divIdem` of the
  sequence `(s, a), (t, 1), (s, b)`.
* `KacMoody.sum_neg_one_pow_smul_classOfIdem_up`,
  `KacMoody.sum_neg_one_pow_smul_classOfIdem_down`: the alternating sums of the classes of the
  `E_s^{(m + 1 - l)} E_t E_s^{(l)} 1_λ` and of the `F_s^{(m + 1 - l)} F_t F_s^{(l)} 1_λ` vanish.
* `KacMoody.A.sum_neg_one_pow_smul_divClass`: the quantum Serre relations among the classes
  `KacMoody.A.divClass` of the products of divided powers of Rouquier's 2-category `A`, where
  `m = -a_st`.
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace CategoryTheory.Bicategory.SplitGrothendieck

/-- If a 1-morphism `fg` is equal to a composite `f ≫ g` and an idempotent `ee` of `fg` is the
horizontal composite of idempotents `e` of `f` and `e'` of `g`, carried along the equality, then
the class of the image of `ee` is the composite of the classes of the images of `e` and `e'`. -/
theorem classOfIdem_eq_comp_of_eqToHom {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    {fg : a ⟶ c} (hfg : fg = f ≫ g) {e : f ⟶ f} {e' : g ⟶ g} {ee : fg ⟶ fg}
    (hee : ee = eqToHom hfg ≫ (e ▷ g ≫ f ◁ e') ≫ eqToHom hfg.symm) (he : e ≫ e = e)
    (he' : e' ≫ e' = e') (hee2 : ee ≫ ee = ee) :
    classOfIdem fg ee hee2 = classOfIdem f e he ≫ classOfIdem g e' he' := by
  subst hfg
  obtain rfl : ee = e ▷ g ≫ f ◁ e' := by simpa using hee
  exact (classOfIdem_comp f e he g e' he').symm

end CategoryTheory.Bicategory.SplitGrothendieck

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

section Append

variable (hQ0 : ∀ i, Q i i = 0) (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

/-- The classes of the images of the idempotents of the signed sequences with divided powers
multiply: the class of a concatenation is the composite of the classes, the sequence on the
right acting first. -/
theorem classOfIdem_divHom_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    SplitGrothendieck.classOfIdem (divHom (regEx := regEx) (domEx := domEx) (codEx := codEx)
        (R := R) (w ++ w') lam nu hww') (divIdem (w ++ w') lam nu hww')
        (divIdem_comp_self Q hR hQ0 (w ++ w') lam nu hww') =
      SplitGrothendieck.classOfIdem (divHom w' lam mu hw') (divIdem w' lam mu hw')
          (divIdem_comp_self Q hR hQ0 w' lam mu hw') ≫
        SplitGrothendieck.classOfIdem (divHom w mu nu hw) (divIdem w mu nu hw)
          (divIdem_comp_self Q hR hQ0 w mu nu hw) :=
  SplitGrothendieck.classOfIdem_eq_comp_of_eqToHom (divHom_append w w' lam mu nu hw' hw hww')
    (divIdem_append w w' lam mu nu hw' hw hww') _ _ _

end Append

namespace B

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

/-- The class of the lift of a tensor product of two objects of `B` with idempotents is the
composite of the classes of the lifts, in the split Grothendieck category of a 2-category with
weights. -/
theorem classOfIdem_upHom_comp {f g : obj k Q ⟶ obj k Q} (e : f ⟶ f) (e' : g ⟶ g)
    (lam mu nu : X) (hf : wordAct (act α) (upWord f.1) lam = mu)
    (hg : wordAct (act α) (upWord g.1) mu = nu)
    (hfg : wordAct (act α) (upWord (f ≫ g).1) lam = nu)
    (he : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf e ≫
      up hQ0 hQs hR lam mu hf hf e = up hQ0 hQs hR lam mu hf hf e)
    (he' : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR mu nu hg hg e' ≫
      up hQ0 hQs hR mu nu hg hg e' = up hQ0 hQs hR mu nu hg hg e')
    (hee : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam nu hfg hfg
        (e ▷ g ≫ f ◁ e') ≫ up hQ0 hQs hR lam nu hfg hfg (e ▷ g ≫ f ◁ e') =
      up hQ0 hQs hR lam nu hfg hfg (e ▷ g ≫ f ◁ e')) :
    SplitGrothendieck.classOfIdem (upHom R (f ≫ g) lam nu hfg)
        (up hQ0 hQs hR lam nu hfg hfg (e ▷ g ≫ f ◁ e')) hee =
      SplitGrothendieck.classOfIdem (upHom R f lam mu hf) (up hQ0 hQs hR lam mu hf hf e) he ≫
        SplitGrothendieck.classOfIdem (upHom R g mu nu hg) (up hQ0 hQs hR mu nu hg hg e') he' :=
  SplitGrothendieck.classOfIdem_eq_comp_of_eqToHom (upHom_comp R f g lam mu nu hf hg hfg)
    (up_hcomp hQ0 hQs hR e e' lam mu nu hf hf hg hg hfg hfg) he he' hee

/-- The class of the lift of the divided power `E_s^{(n)}` of `B` is the class of the divided
power `E_s^{(n)} 1_λ` of a 2-category with weights: the image of `b_n`, a staircase of dots
followed by the crossing of all the strands, is isomorphic to the image of the crossing
followed by the staircase. -/
theorem classOfIdem_upHom_power (s : I) (n : ℕ) (lam mu : X)
    (hf : wordAct (act α) (upWord (power k Q s n).1) lam = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, n)] = mu)
    (he : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
        (divIdem k Q s n) ≫ up hQ0 hQs hR lam mu hf hf (divIdem k Q s n) =
      up hQ0 hQs hR lam mu hf hf (divIdem k Q s n)) :
    SplitGrothendieck.classOfIdem (upHom R (power k Q s n) lam mu hf)
        (up hQ0 hQs hR lam mu hf hf (divIdem k Q s n)) he =
      SplitGrothendieck.classOfIdem (divHom [(1, s, n)] lam mu hw)
        (KacMoody.divIdem [(1, s, n)] lam mu hw)
        (divIdem_comp_self Q hR hQ0 [(1, s, n)] lam mu hw) := by
  set F : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    upHom R (power k Q s n) lam mu hf with hF
  set G : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    divHom [(1, s, n)] lam mu hw with hG
  have hfW : F.1 = [] ++ List.replicate n (1, s) ++ [] := by
    change upWord (List.replicate n s) = _
    simp
  have hgW : G.1 = [] ++ List.replicate n (1, s) ++ [] := by
    change plainWord [(1, s, n)] = _
    simp [plainWord]
  have hS := stairDots_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam 1 s n [] []
  have hL := longCross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam 1 s n [] []
  have hSfg : stairDots k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam F.1 G.1 := by
    rw [hfW, hgW]; exact hS
  have hLgf : longCross k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam G.1 F.1 := by
    rw [hfW, hgW]; exact hL
  have hSff : stairDots k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam F.1 F.1 := by
    rw [hfW]; exact hS
  have hLff : longCross k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam F.1 F.1 := by
    rw [hfW]; exact hL
  refine SplitGrothendieck.classOfIdem_eq_of_factor he
    (divIdem_comp_self Q hR hQ0 [(1, s, n)] lam mu hw) (cell F G _ hSfg) (cell G F _ hLgf) ?_ ?_
  · have hst := halfUp_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (halfStair_mem_cells (k := k) s n)
    have hlg := halfUp_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (halfLong_mem_cells (k := k) s n)
    have h1 : cell F G _ hSfg ≫ cell G F _ hLgf =
        toEnd F (stairDots k α lam 1 s n [] [] * longCross k α lam 1 s n [] []) := by
      rw [toEnd_of_mem F (mul_mem_cells hSff hLff)]
      rfl
    have h2 : up hQ0 hQs hR lam mu hf hf (divIdem k Q s n) =
        toEnd F (halfUp k α lam (halfStair k s n * halfLong k s n)) := by
      rw [toEnd_of_mem F (halfUp_mem_cells lam
        (mul_mem_cells (halfStair_mem_cells s n) (halfLong_mem_cells s n)))]
      rfl
    refine (h1.trans ?_).trans h2.symm
    rw [map_mul, toEnd_mul F hSff hLff, toEnd_mul F hst hlg, halfUp_halfStair,
      toEnd_halfUp_halfLong hR F s (hQ0 s) n hfW]
  · refine cell_congr ?_
    simp [seqIdem, blockIdem, plainWord]

/-- The class of the lift of the generating object `E_t` of `B` is the class of the 1-morphism
`E_t 1_λ` of a 2-category with weights. -/
theorem classOfIdem_upHom_E (t : I) (lam mu : X)
    (hf : wordAct (act α) (upWord (E k Q t).1) lam = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1)] = mu)
    (he : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
        (𝟙 (E k Q t)) ≫ up hQ0 hQs hR lam mu hf hf (𝟙 (E k Q t)) =
      up hQ0 hQs hR lam mu hf hf (𝟙 (E k Q t))) :
    SplitGrothendieck.classOfIdem (upHom R (E k Q t) lam mu hf)
        (up hQ0 hQs hR lam mu hf hf (𝟙 (E k Q t))) he =
      SplitGrothendieck.classOfIdem (divHom [(1, t, 1)] lam mu hw)
        (KacMoody.divIdem [(1, t, 1)] lam mu hw)
        (divIdem_comp_self Q hR hQ0 [(1, t, 1)] lam mu hw) :=
  SplitGrothendieck.classOfIdem_congr (divHom [(1, t, 1)] lam mu hw)
    ((up_id hQ0 hQs hR (E k Q t) lam mu hf).trans
      (divIdem_eq_id_of_le_one [(1, t, 1)] (by simp) lam mu hw).symm) he _

/-- The class of the lift of the object `E_s^a E_t E_s^b` of `B`, with the idempotents `b_a`
and `b_b` on the two blocks of strands of colour `s`, is the class of the product of divided
powers `E_s^{(a)} E_t E_s^{(b)} 1_λ` of a 2-category with weights. -/
theorem classOfIdem_upHom_power_E_power (s t : I) (a b : ℕ) (lam mu : X)
    (hf : wordAct (act α) (upWord (power k Q s b ≫ E k Q t ≫ power k Q s a).1) lam = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, a), (1, t, 1), (1, s, b)] = mu)
    (he : up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
        (divIdem k Q s b ▷ (E k Q t ≫ power k Q s a) ≫
          power k Q s b ◁ E k Q t ◁ divIdem k Q s a) ≫
        up hQ0 hQs hR lam mu hf hf (divIdem k Q s b ▷ (E k Q t ≫ power k Q s a) ≫
          power k Q s b ◁ E k Q t ◁ divIdem k Q s a) =
      up hQ0 hQs hR lam mu hf hf (divIdem k Q s b ▷ (E k Q t ≫ power k Q s a) ≫
        power k Q s b ◁ E k Q t ◁ divIdem k Q s a)) :
    SplitGrothendieck.classOfIdem (upHom R (power k Q s b ≫ E k Q t ≫ power k Q s a) lam mu hf)
        (up hQ0 hQs hR lam mu hf hf (divIdem k Q s b ▷ (E k Q t ≫ power k Q s a) ≫
          power k Q s b ◁ E k Q t ◁ divIdem k Q s a)) he =
      SplitGrothendieck.classOfIdem (divHom [(1, s, a), (1, t, 1), (1, s, b)] lam mu hw)
        (KacMoody.divIdem [(1, s, a), (1, t, 1), (1, s, b)] lam mu hw)
        (divIdem_comp_self Q hR hQ0 [(1, s, a), (1, t, 1), (1, s, b)] lam mu hw) := by
  obtain ⟨mu₁, hw₁⟩ : ∃ mu₁, lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, b)] = mu₁ := ⟨_, rfl⟩
  obtain ⟨mu₂, hw₂⟩ : ∃ mu₂, mu₁ + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1)] = mu₂ := ⟨_, rfl⟩
  have hw₁₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, b)] = mu₂ := by
    rw [← hw₂, ← hw₁]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    abel
  have hw₃ : mu₂ + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, a)] = mu := by
    rw [← hw, ← hw₁₂]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    abel
  have h₁ : wordAct (act α) (upWord (power k Q s b).1) lam = mu₁ := by
    rw [upWord_power, wordAct_plainWord, hw₁]
  have h₂ : wordAct (act α) (upWord (E k Q t).1) mu₁ = mu₂ :=
    (wordAct_plainWord α [((1 : ℤˣ), t, 1)] mu₁).trans hw₂
  have h₃ : wordAct (act α) (upWord (power k Q s a).1) mu₂ = mu := by
    rw [upWord_power, wordAct_plainWord, hw₃]
  have h₂₃ : wordAct (act α) (upWord (E k Q t ≫ power k Q s a).1) mu₁ = mu := by
    change wordAct (act α) (upWord ((power k Q s a).1 ++ (E k Q t).1)) mu₁ = mu
    rw [upWord_append, wordAct_append, h₂, h₃]
  have hb := up_comp_self (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR
    (divIdem_comp_divIdem k Q s b) lam mu₁ h₁
  have ha := up_comp_self (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR
    (divIdem_comp_divIdem k Q s a) mu₂ mu h₃
  have ht := up_comp_self (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR
    (Category.id_comp (𝟙 (E k Q t))) mu₁ mu₂ h₂
  have hta : E k Q t ◁ divIdem k Q s a =
      𝟙 (E k Q t) ▷ power k Q s a ≫ E k Q t ◁ divIdem k Q s a := by
    rw [id_whiskerRight, Category.id_comp]
  have hta₁ : E k Q t ◁ divIdem k Q s a ≫ E k Q t ◁ divIdem k Q s a =
      E k Q t ◁ divIdem k Q s a := by
    rw [← whiskerLeft_comp, divIdem_comp_divIdem]
  have hta₂ := up_comp_self (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR
    hta₁ mu₁ mu h₂₃
  have e1 := classOfIdem_upHom_comp hQ0 hQs hR (divIdem k Q s b) (E k Q t ◁ divIdem k Q s a)
    lam mu₁ mu h₁ h₂₃ hf hb hta₂ he
  have e2 := classOfIdem_upHom_comp hQ0 hQs hR (𝟙 (E k Q t)) (divIdem k Q s a) mu₁ mu₂ mu h₂ h₃
    h₂₃ ht ha (hta ▸ hta₂)
  have e3 := SplitGrothendieck.classOfIdem_congr (upHom R (E k Q t ≫ power k Q s a) mu₁ mu h₂₃)
    (congrArg (up hQ0 hQs hR mu₁ mu h₂₃ h₂₃) hta) hta₂ (hta ▸ hta₂)
  have e4 : SplitGrothendieck.classOfIdem (divHom (regEx := regEx) (domEx := domEx)
        (codEx := codEx) (R := R) [(1, s, a), (1, t, 1), (1, s, b)] lam mu hw)
      (KacMoody.divIdem [(1, s, a), (1, t, 1), (1, s, b)] lam mu hw)
      (divIdem_comp_self Q hR hQ0 [(1, s, a), (1, t, 1), (1, s, b)] lam mu hw) = _ :=
    classOfIdem_divHom_append hQ0 hR [(1, s, a)] [(1, t, 1), (1, s, b)] lam mu₂ mu hw₁₂ hw₃ hw
  have e5 : SplitGrothendieck.classOfIdem (divHom (regEx := regEx) (domEx := domEx)
        (codEx := codEx) (R := R) [(1, t, 1), (1, s, b)] lam mu₂ hw₁₂)
      (KacMoody.divIdem [(1, t, 1), (1, s, b)] lam mu₂ hw₁₂)
      (divIdem_comp_self Q hR hQ0 [(1, t, 1), (1, s, b)] lam mu₂ hw₁₂) = _ :=
    classOfIdem_divHom_append hQ0 hR [(1, t, 1)] [(1, s, b)] lam mu₁ mu₂ hw₁ hw₂ hw₁₂
  rw [e1, e3, e2, classOfIdem_upHom_power hQ0 hQs hR s b lam mu₁ h₁ hw₁ hb,
    classOfIdem_upHom_E hQ0 hQs hR t mu₁ mu₂ h₂ hw₂ ht,
    classOfIdem_upHom_power hQ0 hQs hR s a mu₂ mu h₃ hw₃ ha, e4, e5, Category.assoc]

end B

section Sums

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

/-- The class of the image of the idempotent of a signed sequence with divided powers only
depends on the sequence. -/
theorem classOfIdem_divHom_congr {w w' : List (ℤˣ × I × ℕ)} (hww' : w = w') (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) :
    SplitGrothendieck.classOfIdem (divHom (regEx := regEx) (domEx := domEx) (codEx := codEx)
        (R := R) w lam mu hw) (divIdem w lam mu hw) (divIdem_comp_self Q hR hQ0 w lam mu hw) =
      SplitGrothendieck.classOfIdem (divHom w' lam mu hw') (divIdem w' lam mu hw')
        (divIdem_comp_self Q hR hQ0 w' lam mu hw') := by
  subst hww'
  rfl

include hQs in
/-- The quantum Serre relation among the classes of the divided powers of the `E_s` in a
2-category with weights whose relations contain the common ones, without grading: if the
diagonal of `Q` is zero, `Q_ts(u, v) = Q_st(v, u)`, `s ≠ t` and `Q_st(u, v)` is `c u^m`, with
`c` invertible, plus terms of lower degree in `u`, then
`∑_{l = 0}^{m + 1} (-1)^l [E_s^{(m + 1 - l)} E_t E_s^{(l)} 1_λ] = 0` in the split Grothendieck
category, at every weight `λ`. -/
theorem sum_neg_one_pow_smul_classOfIdem_up {s t : I} (hst : s ≠ t) (m : ℕ)
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 m)))
    (hm : ∀ mon ∈ (Q s t).support, mon = Finsupp.single 0 m ∨ mon 0 < m) (lam mu : X)
    (hw : ∀ l : Fin (m + 2), lam + QuantumGroup.Udot.wtDiv α
      [((1 : ℤˣ), s, m + 1 - l), (1, t, 1), (1, s, (l : ℕ))] = mu) :
    ∑ l : Fin (m + 2), (-1 : ℤ) ^ (l : ℕ) • SplitGrothendieck.classOfIdem
      (divHom (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
        [(1, s, m + 1 - l), (1, t, 1), (1, s, (l : ℕ))] lam mu (hw l))
      (divIdem [(1, s, m + 1 - l), (1, t, 1), (1, s, (l : ℕ))] lam mu (hw l))
      (divIdem_comp_self Q hR hQ0 [(1, s, m + 1 - l), (1, t, 1), (1, s, (l : ℕ))] lam mu
        (hw l)) = 0 := by
  obtain ⟨d, σ, hc, -⟩ := B.exists_isContraction_serre (k := k) (Q := Q) hst m (hQs s t) hu hm
  have hw' : ∀ i : ℕ, lam + QuantumGroup.Udot.wtDiv α
      [((1 : ℤˣ), s, min i (m + 1)), (1, t, 1), (1, s, m + 1 - i)] = mu := by
    intro i
    have h0 := hw 0
    rw [← h0]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have e : ((min i (m + 1) : ℕ) : ℤ) + ((m + 1 - i : ℕ) : ℤ) =
        ((m + 1 - ((0 : Fin (m + 2)) : ℕ) : ℕ) : ℤ) + (((0 : Fin (m + 2)) : ℕ) : ℤ) := by
      rw [← Nat.cast_add, ← Nat.cast_add]
      congr 1
      simp only [Fin.val_zero]
      omega
    linear_combination (norm := module) e • α s
  have hf : ∀ i, wordAct (act α) (upWord (B.serreWord k Q s t (m + 1) i).1) lam = mu := by
    intro i
    rw [show B.serreWord k Q s t (m + 1) i = B.power k Q s (m + 1 - i) ≫ B.E k Q t ≫
      B.power k Q s (min i (m + 1)) from rfl, B.upWord_power_E_power, wordAct_plainWord]
    exact hw' i
  have hc' := hc.map
    (fun i j => (B.up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu (hf i)
      (hf j)).toAddMonoidHom)
    (fun i j l η θ => B.up_comp hQ0 hQs hR η θ lam mu (hf i) (hf j) (hf l))
  have key := hc'.sum_neg_one_pow_smul_classOfIdem
    (fun i => B.up_comp_self hQ0 hQs hR (B.serreIdem_comp_self k Q s t (m + 1) i) lam mu (hf i))
  rw [Finset.sum_range, ← Equiv.sum_comp Fin.revPerm] at key
  refine (Finset.sum_congr rfl fun l _ => ?_).trans ((Finset.smul_sum ..).symm.trans
    ((congrArg ((-1 : ℤ) ^ (m + 1) • ·) key).trans (smul_zero _)))
  have hl : min ((Fin.revPerm l : Fin (m + 2)) : ℕ) (m + 1) = m + 1 - l := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hl' : m + 1 - ((Fin.revPerm l : Fin (m + 2)) : ℕ) = l := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hsign : (-1 : ℤ) ^ (l : ℕ) =
      (-1) ^ (m + 1) * (-1) ^ ((Fin.revPerm l : Fin (m + 2)) : ℕ) := by
    rw [Fin.revPerm_apply, Fin.val_rev, ← pow_add,
      show m + 1 + (m + 2 - ((l : ℕ) + 1)) = 2 * (m + 1 - l) + l by omega, pow_add, pow_mul]
    simp
  rw [smul_smul, ← hsign]
  exact congrArg _ ((classOfIdem_divHom_congr hQ0 hR (by rw [hl, hl']) lam mu (hw l)
    (hw' ((Fin.revPerm l : Fin (m + 2)) : ℕ))).trans
    (B.classOfIdem_upHom_power_E_power hQ0 hQs hR s t _ _ lam mu
      (hf ((Fin.revPerm l : Fin (m + 2)) : ℕ)) (hw' ((Fin.revPerm l : Fin (m + 2)) : ℕ)) _).symm)

include hQs in
/-- The quantum Serre relation among the classes of the divided powers of the `F_s` in a
2-category with weights whose relations contain the common ones, without grading: if the
diagonal of `Q` is zero, `Q_ts(u, v) = Q_st(v, u)`, `s ≠ t` and `Q_st(u, v)` is `c u^m`, with
`c` invertible, plus terms of lower degree in `u`, then
`∑_{l = 0}^{m + 1} (-1)^l [F_s^{(m + 1 - l)} F_t F_s^{(l)} 1_λ] = 0` in the split Grothendieck
category, at every weight `λ`. The 1-morphisms `F_s^{(m + 1 - l)} F_t F_s^{(l)}` are right
dual to the terms of the contractible complex of the `E_s^{(l)} E_t E_s^{(m + 1 - l)}`. -/
theorem sum_neg_one_pow_smul_classOfIdem_down {s t : I} (hst : s ≠ t) (m : ℕ)
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 m)))
    (hm : ∀ mon ∈ (Q s t).support, mon = Finsupp.single 0 m ∨ mon 0 < m) (lam mu : X)
    (hw : ∀ l : Fin (m + 2), lam + QuantumGroup.Udot.wtDiv α
      [((-1 : ℤˣ), s, m + 1 - l), (-1, t, 1), (-1, s, (l : ℕ))] = mu) :
    ∑ l : Fin (m + 2), (-1 : ℤ) ^ (l : ℕ) • SplitGrothendieck.classOfIdem
      (divHom (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
        [(-1, s, m + 1 - l), (-1, t, 1), (-1, s, (l : ℕ))] lam mu (hw l))
      (divIdem [(-1, s, m + 1 - l), (-1, t, 1), (-1, s, (l : ℕ))] lam mu (hw l))
      (divIdem_comp_self Q hR hQ0 [(-1, s, m + 1 - l), (-1, t, 1), (-1, s, (l : ℕ))] lam mu
        (hw l)) = 0 := by
  obtain ⟨d, σ, hc, -⟩ := B.exists_isContraction_serre (k := k) (Q := Q) hst m (hQs s t) hu hm
  have hw' : ∀ i : ℕ, lam + QuantumGroup.Udot.wtDiv α
      [((-1 : ℤˣ), s, m + 1 - i), (-1, t, 1), (-1, s, min i (m + 1))] = mu := by
    intro i
    have h0 := hw 0
    rw [← h0]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have e : ((m + 1 - i : ℕ) : ℤ) + ((min i (m + 1) : ℕ) : ℤ) =
        ((m + 1 - ((0 : Fin (m + 2)) : ℕ) : ℕ) : ℤ) + (((0 : Fin (m + 2)) : ℕ) : ℤ) := by
      rw [← Nat.cast_add, ← Nat.cast_add]
      congr 1
      simp only [Fin.val_zero]
      omega
    linear_combination (norm := module) (-e) • α s
  have hf : ∀ i, wordAct (act α) (upWord (B.serreWord k Q s t (m + 1) i).1) mu = lam := by
    intro i
    have h0 := hw' i
    rw [show B.serreWord k Q s t (m + 1) i = B.power k Q s (m + 1 - i) ≫ B.E k Q t ≫
      B.power k Q s (min i (m + 1)) from rfl, B.upWord_power_E_power, wordAct_plainWord, ← h0]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    module
  have hadj := fun i => exists_adjunction_upHom_power_E_power (regEx := regEx) (domEx := domEx)
    (codEx := codEx) hQ0 hQs hR s t (min i (m + 1)) (m + 1 - i) mu lam (hf i) (hw' i)
  choose adj h₁ h₂ _ using hadj
  have hc' := (hc.map
    (fun i j => (B.up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR mu lam (hf i)
      (hf j)).toAddMonoidHom)
    (fun i j l η θ => B.up_comp hQ0 hQs hR η θ mu lam (hf i) (hf j) (hf l))).conjugate adj
  have key := hc'.sum_neg_one_pow_smul_classOfIdem fun i => conjugateEquiv_comp_self (adj i)
    (B.up_comp_self hQ0 hQs hR (B.serreIdem_comp_self k Q s t (m + 1) i) mu lam (hf i))
  rw [Finset.sum_range] at key
  rw [← key]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have hi : min (i : ℕ) (m + 1) = i := min_eq_left (by omega)
  exact (classOfIdem_divHom_congr hQ0 hR (by rw [hi]) lam mu (hw i) (hw' i)).trans
    (SplitGrothendieck.classOfIdem_eq_of_factor _ _ (divIdem _ lam mu (hw' i))
      (conjugateEquiv (adj i) (adj i) (B.up hQ0 hQs hR mu lam (hf i) (hf i)
        (B.serreIdem k Q s t (m + 1) i))) (h₂ i) (h₁ i)).symm

end Sums

namespace A

variable (k) (α) (h : I → X →+ ℤ) (Q)

/-- The quantum Serre relations among the classes of the products of divided powers of
Rouquier's 2-category `A`, without grading, for the `E_i` (`e = 1`) and for the `F_i`
(`e = -1`), for all `i ≠ j` and at every weight: if the diagonal of `Q` is zero,
`Q_ji(u, v) = Q_ij(v, u)`, and each `Q_ij(u, v)` with `i ≠ j` is `c u^{-a_ij}`, with `c`
invertible, plus terms of lower degree in `u`, then
`∑_{l = 0}^{1 - a_ij} (-1)^l [E_{e i}^{(1 - a_ij - l)} E_{e j} E_{e i}^{(l)} 1_λ] = 0` in the
split Grothendieck category of `A`. The matrix `Q` need not be homogeneous. -/
theorem sum_neg_one_pow_smul_divClass (C : QuantumGroup.CartanDatum I) (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hu : ∀ s t, s ≠ t → IsUnit ((Q s t).coeff (Finsupp.single 0 (-C.cartan s t).toNat)))
    (hm : ∀ s t, s ≠ t → ∀ mon ∈ (Q s t).support,
      mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat)
    (e : ℤˣ) (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu) :
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) • divClass k α h Q hQ0
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0 := by
  have hle := C.cartan_nonpos i j hij
  have hN : C.serreExp i j = (-C.cartan i j).toNat + 1 := by
    unfold QuantumGroup.CartanDatum.serreExp
    omega
  generalize C.serreExp i j = N at hN hw
  subst hN
  simp only [divClass_eq_classOfIdem]
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact sum_neg_one_pow_smul_classOfIdem_up hQ0 hQs (fun _ _ _ => Set.subset_union_left) hij
      (-C.cartan i j).toNat (hu i j hij) (hm i j hij) lam mu hw
  · exact sum_neg_one_pow_smul_classOfIdem_down hQ0 hQs (fun _ _ _ => Set.subset_union_left) hij
      (-C.cartan i j).toNat (hu i j hij) (hm i j hij) lam mu hw

end A

end KacMoody

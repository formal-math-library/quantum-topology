/-
The lowest degree of the 2-morphisms from a word of the 2-category of Khovanov and Lauda:
one swap of two adjacent letters `F_i E_i` or `E_i F_i`.
-/
import Canon.Lemmas.KacMoody.Lowest.Bend
import Canon.Lemmas.KacMoody.Spanning.EndoFDRec

/-!
# The lowest degree under a swap of two adjacent letters of the same colour

Let `u = (s, i)` and `v = (-s, i)` be the two letters of a colour `i` in the 2-category `U` of
Khovanov and Lauda, in either order (`s = 1`: `u = E_i`, `v = F_i`), and let `λ` be the weight
on the right of two adjacent letters `v u` of a word.  The relations of `U` write the identity
2-morphism of the word as the sum of a 2-morphism through the word with `u v` in their place,
by a sideways crossing of degree zero, and of `-s ⟨h_i, λ⟩` 2-morphisms through the word
without the two letters, by caps with `t` dots of degree `d_i (1 + s ⟨h_i, λ⟩) + 2 d_i t`
(`KacMoody.U.exists_comp_add_sum_comp_eq_id_swap`); there are none of the latter when
`s ⟨h_i, λ⟩ ≥ 0`.

So the lowest degree of the 2-morphisms from the word to a fixed 1-morphism is read off from
the two other words, for words written as lists of letters
(`KacMoody.U.WordLowest`, `KacMoody.U.WordVanish`):

* `KacMoody.U.wordLowest_swap_pass`: it is that of the word with `u v` when the word without
  the two letters starts higher;
* `KacMoody.U.wordLowest_swap_cap`: it is that of the word without the two letters, shifted by
  `d_i (1 + s ⟨h_i, λ⟩)`, when the word with `u v` starts higher and `s ⟨h_i, λ⟩ < 0`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- A relation of `U` that writes the identity of the word `x`, in the region on the left of
`q`, as `σ ; σ' + ∑ A t ; B t` with spans of diagrams `σ` from `x` to `y` and `A t` from `x` to
`z` that are homogeneous, gives 2-morphisms of `U` between the words `p x q`, `p y q` and
`p z q` with the same property. -/
theorem U.exists_comp_add_sum_comp_eq_id_of_rel {a b : U k α h Q c} (f g e : a ⟶ b)
    (p q : List (Letter I)) {x y z : List (Letter I)}
    (hf : f.1 = p ++ x ++ q) (hg : g.1 = p ++ y ++ q) (he : e.1 = p ++ z ++ q)
    {σ σ' : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hσ : σ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) q a.as) x y)
    (hσ' : σ' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) q a.as) y x)
    {d₀ : ℤ} (hσd : σ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) d₀)
    {ι : Type*} (T : Finset ι) {A B : ι → PreCell k (Letter I) (Gen I X (LeftGen I X))}
    {d : ι → ℤ}
    (hA : ∀ t, A t ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) q a.as) x z)
    (hB : ∀ t, B t ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) q a.as) z x)
    (hAd : ∀ t, A t ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) (d t))
    (hrel : σ * σ' + ∑ t ∈ T, A t * B t - 1 ∈ U.rel α h k Q c (wordAct (act α) q a.as) x x) :
    ∃ (S : f ⟶ g) (S' : g ⟶ f) (P : ι → (f ⟶ e)) (P' : ι → (e ⟶ f)),
      S ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g d₀ ∧
      (∀ t, P t ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f e (d t)) ∧
      S ≫ S' + ∑ t ∈ T, P t ≫ P' t = 𝟙 f := by
  obtain ⟨fw, hfw⟩ := f
  obtain ⟨gw, hgw⟩ := g
  obtain ⟨ew, hew⟩ := e
  obtain rfl : fw = p ++ x ++ q := hf
  obtain rfl : gw = p ++ y ++ q := hg
  obtain rfl : ew = p ++ z ++ q := he
  set f : a ⟶ b := ⟨p ++ x ++ q, hfw⟩
  set g : a ⟶ b := ⟨p ++ y ++ q, hgw⟩
  set e : a ⟶ b := ⟨p ++ z ++ q, hew⟩
  have hrel' : whisk k p q σ * whisk k p q σ' +
      ∑ t ∈ T, whisk k p q (A t) * whisk k p q (B t) - 1 ∈
      U.rel α h k Q c a.as (p ++ x ++ q) (p ++ x ++ q) := by
    have e1 := whisk_mem_ideal p q hrel
    simpa only [map_sub, map_add, map_mul, map_sum, map_one] using e1
  have hσσ' := mul_mem_cells (whisk_mem_cells p q hσ) (whisk_mem_cells p q hσ')
  have hAB : ∀ t, whisk k p q (A t) * whisk k p q (B t) ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a.as (p ++ x ++ q) (p ++ x ++ q) := fun t =>
    mul_mem_cells (whisk_mem_cells p q (hA t)) (whisk_mem_cells p q (hB t))
  have hsAB : ∑ t ∈ T, whisk k p q (A t) * whisk k p q (B t) ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as (p ++ x ++ q) (p ++ x ++ q) :=
    Submodule.sum_mem _ fun t _ => hAB t
  let S : f ⟶ g := cell f g (whisk k p q σ) (whisk_mem_cells p q hσ)
  let S' : g ⟶ f := cell g f (whisk k p q σ') (whisk_mem_cells p q hσ')
  let P : ι → (f ⟶ e) := fun t => cell f e (whisk k p q (A t)) (whisk_mem_cells p q (hA t))
  let P' : ι → (e ⟶ f) := fun t => cell e f (whisk k p q (B t)) (whisk_mem_cells p q (hB t))
  let SS : f ⟶ f := cell f f _ hσσ'
  let PP : ι → (f ⟶ f) := fun t => cell f f _ (hAB t)
  let sPP : f ⟶ f := cell f f _ hsAB
  have e2 : sPP = ∑ t ∈ T, PP t := cell_sum (f := f) (g := f) T _ hAB
  have e3 : (cell f f _ (add_mem hσσ' hsAB) : f ⟶ f) = 𝟙 f := cell_eq_cell_iff.2 hrel'
  have e4 : (cell f f _ (add_mem hσσ' hsAB) : f ⟶ f) = SS + sPP :=
    cell_add (f := f) (g := f) hσσ' hsAB
  have hsum : S ≫ S' + ∑ t ∈ T, P t ≫ P' t = 𝟙 f :=
    (congrArg (fun z : f ⟶ f => SS + z) e2.symm).trans (e4.symm.trans e3)
  exact ⟨S, S', P, P', mk_mem_grading_deg _ _ _ (whisk_mem_homogeneousPart p q hσd),
    fun t => mk_mem_grading_deg _ _ _ (whisk_mem_homogeneousPart p q (hAd t)), hsum⟩

/-- The swap of two adjacent letters `v u`, for the letters `u = (s, i)` and `v = (-s, i)` of a
colour `i`, with the weight `λ` on their right: the identity of the word `p v u q` is the sum
of a 2-morphism through the word `p u v q`, by a sideways crossing of degree zero, and of
`-s ⟨h_i, λ⟩` 2-morphisms through the word `p q`, by caps with `t` dots of degree
`d_i (1 + s ⟨h_i, λ⟩) + 2 d_i t`. -/
theorem U.exists_comp_add_sum_comp_eq_id_swap (s : ℤˣ) (i : I) {a b : U k α h Q c}
    (f g e : a ⟶ b) (p q : List (Letter I)) (hf : f.1 = p ++ [(-s, i), (s, i)] ++ q)
    (hg : g.1 = p ++ [(s, i), (-s, i)] ++ q) (he : e.1 = p ++ q) :
    ∃ (S : f ⟶ g) (S' : g ⟶ f) (P : ℕ → (f ⟶ e)) (P' : ℕ → (e ⟶ f)),
      S ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g 0 ∧
      (∀ t : ℕ, P t ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f e
        ((C.d i : ℤ) * (1 + ((s : ℤˣ) : ℤ) * h i (wordAct (act α) q a.as)) +
          2 * (C.d i : ℤ) * (t : ℤ))) ∧
      S ≫ S' + ∑ t ∈ Finset.range (-(((s : ℤˣ) : ℤ) * h i (wordAct (act α) q a.as))).toNat,
        P t ≫ P' t = 𝟙 f := by
  set lam : X := wordAct (act α) q a.as
  have he' : e.1 = p ++ [] ++ q := by rw [he, List.append_nil]
  rcases Int.units_eq_one_or s with rfl | rfl
  · have hmem : 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) ∈
        extendedRel k α h c lam [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩)))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    obtain ⟨S, S', P, P', hS, hP, hsum⟩ := U.exists_comp_add_sum_comp_eq_id_of_rel C hα hQ0 hQ
      f g e p q hf hg he' (sigma'_mem_cells lam i i) (neg_mem (sigma_mem_cells lam i i))
      (sigma'_mem_homogeneousPart hα lam i i) (Finset.range (-h i lam).toNat)
      (A := fun t => gen k α lam [(-1, i)] (Gen.dot i) [] ^ t *
        gen k α lam [] (Gen.lcounit i) [])
      (B := fun t => ∑ g₂ ∈ Finset.range ((-h i lam).toNat - t),
        cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - t - g₂))
      (fun t => mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) t)
        (gen_lcounit_mem_cells lam [] i []))
      (fun t => Submodule.sum_mem _ fun g₂ _ => mul_mem_cells (mul_mem_cells
        (cwBubble_mem_cells h c lam i g₂) (gen_unit_mem_cells lam [] i []))
        (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _))
      (fun t => mul_mem_homogeneousPart (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [(-1, i)] i []) t)
        (gen_lcounit_mem_homogeneousPart lam [] i [])) (by
        have e : sigma' k α lam i i * -sigma k α lam i i +
            ∑ t ∈ Finset.range (-h i lam).toNat,
              gen k α lam [(-1, i)] (Gen.dot i) [] ^ t * gen k α lam [] (Gen.lcounit i) [] *
                ∑ g₂ ∈ Finset.range ((-h i lam).toNat - t),
                  cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
                    gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - t - g₂) - 1 =
            -(1 + sigma' k α lam i i * sigma k α lam i i -
              ∑ g₁ ∈ Finset.range (-h i lam).toNat,
                ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
                  gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ *
                    gen k α lam [] (Gen.lcounit i) [] * cwBubble k α h c lam i g₂ *
                    gen k α lam [] (Gen.unit i) [] *
                    gen k α lam [(-1, i)] (Gen.dot i) [] ^
                      ((-h i lam).toNat - 1 - g₁ - g₂)) := by
          simp only [Finset.mul_sum, ← mul_assoc, mul_neg]
          abel
        rw [e]
        exact neg_mem h3)
    refine ⟨S, S', P, P', hS, fun t => ?_, ?_⟩
    · have e : (C.d i : ℤ) * (1 + (((1 : ℤˣ) : ℤˣ) : ℤ) * h i lam) + 2 * (C.d i : ℤ) * (t : ℤ) =
          (t : ℤ) * (2 * (C.d i : ℤ)) + (C.d i : ℤ) * (1 + h i (wordAct (act α) [] lam)) := by
        rw [wordAct_nil, Units.val_one]
        ring
      rw [e]
      exact hP t
    · rw [Units.val_one, one_mul]
      exact hsum
  · rw [neg_neg] at hf hg
    have hmem : 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) ∈
        extendedRel k α h c lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    obtain ⟨S, S', P, P', hS, hP, hsum⟩ := U.exists_comp_add_sum_comp_eq_id_of_rel C hα hQ0 hQ
      f g e p q hf hg he' (sigma_mem_cells lam i i) (neg_mem (sigma'_mem_cells lam i i))
      (sigma_mem_homogeneousPart (leftDeg C h) hα lam i i) (Finset.range (h i lam).toNat)
      (A := fun t => gen k α lam [] (Gen.dot i) [(-1, i)] ^ t *
        gen k α lam [] (Gen.counit i) [])
      (B := fun t => ∑ f₂ ∈ Finset.range ((h i lam).toNat - t),
        ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - t - f₂))
      (fun t => mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) t)
        (gen_counit_mem_cells lam [] i []))
      (fun t => Submodule.sum_mem _ fun f₂ _ => mul_mem_cells (mul_mem_cells
        (ccwBubble_mem_cells h c lam i f₂) (gen_lunit_mem_cells lam [] i []))
        (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _))
      (fun t => mul_mem_homogeneousPart (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [] i [(-1, i)]) t)
        (gen_counit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])) (by
        have e : sigma k α lam i i * -sigma' k α lam i i +
            ∑ t ∈ Finset.range (h i lam).toNat,
              gen k α lam [] (Gen.dot i) [(-1, i)] ^ t * gen k α lam [] (Gen.counit i) [] *
                ∑ f₂ ∈ Finset.range ((h i lam).toNat - t),
                  ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
                    gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - t - f₂) - 1 =
            -(1 + sigma k α lam i i * sigma' k α lam i i -
              ∑ f₁ ∈ Finset.range (h i lam).toNat,
                ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
                  gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ *
                    gen k α lam [] (Gen.counit i) [] * ccwBubble k α h c lam i f₂ *
                    gen k α lam [] (Gen.lunit i) [] *
                    gen k α lam [] (Gen.dot i) [(-1, i)] ^
                      ((h i lam).toNat - 1 - f₁ - f₂)) := by
          simp only [Finset.mul_sum, ← mul_assoc, mul_neg]
          abel
        rw [e]
        exact neg_mem h3)
    refine ⟨S, S', P, P', hS, fun t => ?_, ?_⟩
    · have e : (C.d i : ℤ) * (1 + (((-1 : ℤˣ) : ℤˣ) : ℤ) * h i lam) + 2 * (C.d i : ℤ) * (t : ℤ) =
          (t : ℤ) * (2 * (C.d i : ℤ)) + (C.d i : ℤ) * (1 - h i (wordAct (act α) [] lam)) := by
        rw [wordAct_nil, Units.val_neg, Units.val_one]
        ring
      rw [e]
      exact hP t
    · rw [Units.val_neg, Units.val_one, neg_one_mul, neg_neg]
      exact hsum

/-- `U.WordLowest C hα hQ0 hQ g w N`: the word `w` is parallel to the 1-morphism `g` of `U`,
and the 2-morphisms from `w` to `g` have the lowest degree `N` (`Grading.IsLowest`). -/
def U.WordLowest {a b : U k α h Q c} (g : a ⟶ b) (w : List (Letter I)) (N : ℤ) : Prop :=
  ∃ hw : wordAct (act α) w a.as = b.as, U.IsLowest C hα hQ0 hQ (homMk w hw : a ⟶ b) g N

/-- `U.WordVanish C hα hQ0 hQ g w N`: the 2-morphisms from the word `w` to the 1-morphism `g`
of `U` vanish in the degrees below `N` (`Grading.VanishBelow`), when `w` is parallel to `g`. -/
def U.WordVanish {a b : U k α h Q c} (g : a ⟶ b) (w : List (Letter I)) (N : ℤ) : Prop :=
  ∀ hw : wordAct (act α) w a.as = b.as, U.VanishBelow C hα hQ0 hQ (homMk w hw : a ⟶ b) g N

variable {C hα hQ0 hQ} in
/-- Vanishing below `N` gives vanishing below every `M ≤ N`. -/
theorem U.WordVanish.mono {a b : U k α h Q c} {g : a ⟶ b} {w : List (Letter I)} {N M : ℤ}
    (H : U.WordVanish C hα hQ0 hQ g w N) (hM : M ≤ N) : U.WordVanish C hα hQ0 hQ g w M := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact fun hw => Grading.VanishBelow.mono (B := U k α h Q c) (H hw) hM

variable {C hα hQ0 hQ} in
/-- The lowest degree bounds the degrees below. -/
theorem U.WordLowest.wordVanish {a b : U k α h Q c} {g : a ⟶ b} {w : List (Letter I)}
    {N M : ℤ} (H : U.WordLowest C hα hQ0 hQ g w N) (hM : M ≤ N) :
    U.WordVanish C hα hQ0 hQ g w M := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact fun _ => Grading.VanishBelow.mono (B := U k α h Q c) H.2.1 hM

/-- Two adjacent letters of opposite signs and the same colour do not change the weight. -/
theorem wordAct_append_cancel (l : Letter I) (p q : List (Letter I)) (lam : X) :
    wordAct (act α) (p ++ [(-l.1, l.2), l] ++ q) lam = wordAct (act α) (p ++ q) lam := by
  rw [wordAct_append, wordAct_append, wordAct_append]
  exact congrArg _ (act_neg_act l _)

/-- The lowest degree of the 2-morphisms from the word `p v u q`, for the letters `u = (s, i)`
and `v = (-s, i)`, is that of the word `p u v q` when the 2-morphisms from the word `p q`
vanish up to the degree of the lowest cap. -/
theorem U.wordLowest_swap_pass (s : ℤˣ) (i : I) {a b : U k α h Q c} (g : a ⟶ b)
    (p q : List (Letter I)) {N : ℤ}
    (H : U.WordLowest C hα hQ0 hQ g (p ++ [(s, i), (-s, i)] ++ q) N)
    (H' : U.WordVanish C hα hQ0 hQ g (p ++ q)
      (N - (C.d i : ℤ) * (1 + ((s : ℤˣ) : ℤ) * h i (wordAct (act α) q a.as)) + 1)) :
    U.WordLowest C hα hQ0 hQ g (p ++ [(-s, i), (s, i)] ++ q) N := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨hy, Hy⟩ := H
  have hz : wordAct (act α) (p ++ q) a.as = b.as := by
    have h1 := wordAct_append_cancel (α := α) ((-s, i) : Letter I) p q a.as
    rw [neg_neg] at h1
    rw [← h1, hy]
  have hx : wordAct (act α) (p ++ [(-s, i), (s, i)] ++ q) a.as = b.as := by
    rw [wordAct_append_cancel ((s, i) : Letter I) p q a.as, hz]
  obtain ⟨S, S', P, P', hS, hP, hsum⟩ := U.exists_comp_add_sum_comp_eq_id_swap C hα hQ0 hQ s i
    (homMk _ hx : a ⟶ b) (homMk _ hy) (homMk _ hz) p q rfl rfl rfl
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  refine ⟨hx, Grading.isLowest_of_comp_add_sum_comp_eq_id_left (B := U k α h Q c) S S' _ P P'
    hS hP hsum (by rwa [sub_zero]) fun t _ =>
      Grading.VanishBelow.mono (B := U k α h Q c) (H' hz) ?_⟩
  have ht : (0 : ℤ) ≤ 2 * (C.d i : ℤ) * (t : ℤ) := by positivity
  linarith

/-- The lowest degree of the 2-morphisms from the word `p v u q`, for the letters `u = (s, i)`
and `v = (-s, i)` with the weight `λ` on their right, is that of the word `p q` shifted by the
degree `d_i (1 + s ⟨h_i, λ⟩)` of the cap without dots, when the 2-morphisms from the word
`p u v q` vanish up to that degree. -/
theorem U.wordLowest_swap_cap (s : ℤˣ) (i : I) {a b : U k α h Q c} (g : a ⟶ b)
    (p q : List (Letter I)) {N : ℤ}
    (H : U.WordVanish C hα hQ0 hQ g (p ++ [(s, i), (-s, i)] ++ q) (N + 1))
    (H' : U.WordLowest C hα hQ0 hQ g (p ++ q)
      (N - (C.d i : ℤ) * (1 + ((s : ℤˣ) : ℤ) * h i (wordAct (act α) q a.as)))) :
    U.WordLowest C hα hQ0 hQ g (p ++ [(-s, i), (s, i)] ++ q) N := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨hz, Hz⟩ := H'
  have hx : wordAct (act α) (p ++ [(-s, i), (s, i)] ++ q) a.as = b.as := by
    rw [wordAct_append_cancel ((s, i) : Letter I) p q a.as, hz]
  have hy : wordAct (act α) (p ++ [(s, i), (-s, i)] ++ q) a.as = b.as := by
    have h1 := wordAct_append_cancel (α := α) ((-s, i) : Letter I) p q a.as
    rw [neg_neg] at h1
    rw [h1, hz]
  obtain ⟨S, S', P, P', hS, hP, hsum⟩ := U.exists_comp_add_sum_comp_eq_id_swap C hα hQ0 hQ s i
    (homMk _ hx : a ⟶ b) (homMk _ hy) (homMk _ hz) p q rfl rfl rfl
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  refine ⟨hx, Grading.isLowest_of_comp_add_sum_comp_eq_id_right (B := U k α h Q c) S S' _ P P'
    hS hP hsum (by rw [sub_zero]; exact H hy) 0 ?_ fun t _ ht0 =>
      Grading.VanishBelow.mono (B := U k α h Q c) Hz.1 ?_⟩
  · have e : N - ((C.d i : ℤ) * (1 + ((s : ℤˣ) : ℤ) * h i (wordAct (act α) q a.as)) +
        2 * (C.d i : ℤ) * ((0 : ℕ) : ℤ)) =
        N - (C.d i : ℤ) * (1 + ((s : ℤˣ) : ℤ) * h i (wordAct (act α) q a.as)) := by
      push_cast
      ring
    rw [e]
    exact Hz
  · have ht : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ht0
    have ht' : (2 : ℤ) ≤ 2 * (C.d i : ℤ) * (t : ℤ) := by nlinarith
    linarith

end KacMoody

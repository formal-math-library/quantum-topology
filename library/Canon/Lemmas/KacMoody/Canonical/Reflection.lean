/-
The reflection of the Kac–Moody 2-category in a horizontal axis.
-/
import Canon.Lemmas.Bicategory.PresentedReflect
import Canon.Lemmas.KacMoody.Brundan.USide
import Canon.Lemmas.KacMoody.DividedPower
import Canon.Lemmas.KacMoody.Canonical.HomCategory

/-!
# The reflection of `U`

Reading a diagram of `U` from top to bottom fixes dots and exchanges the crossing `τ_ij` with
`τ_ji`, the unit `η` with the counit `ε'` and the counit `ε` with the unit `η'`. It maps the
defining relations to relations, keeps degrees and gives a linear involution
`(f ⟶ g) →ₗ[k] (g ⟶ f)` that reverses vertical composition and commutes with whiskering.

* `KacMoody.Gen.reflect`, `KacMoody.isReflection_gen`: the generators and the relations.
* `KacMoody.U.reflect`: the symmetry of the 2-morphisms.
-/

universe u v w

open CategoryTheory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v}

/-- The image of a generator in the reflection in a horizontal axis. -/
def Gen.reflect : Gen I X (LeftGen I X) → Gen I X (LeftGen I X)
  | Sum.inl p => Sum.inl p
  | Sum.inr (Sum.inl (i, j, lam)) => Gen.cross j i lam
  | Sum.inr (Sum.inr (Sum.inl (i, lam))) => Gen.lcounit i lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))) => Gen.lunit i lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))) => Gen.counit i lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, lam))))) => Gen.unit i lam

theorem Gen.reflect_involutive : Function.Involutive (Gen.reflect (I := I) (X := X)) := by
  rintro (_ | _ | _ | _ | _ | _) <;> rfl

variable [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The reflection of spans of diagrams of `U`. -/
abbrev flipU : PreCell k (Letter I) (Gen I X (LeftGen I X)) →ₗ[k]
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  flipCell k Gen.reflect

@[simp]
theorem flipU_gen_dot (lam : X) (u v : List (Letter I)) (i : I) :
    flipU (gen k α lam u (Gen.dot i) v) = gen k α lam u (Gen.dot i) v :=
  flipCell_ι _

@[simp]
theorem flipU_gen_cross (lam : X) (u v : List (Letter I)) (i j : I) :
    flipU (gen k α lam u (Gen.cross i j) v) = gen k α lam u (Gen.cross j i) v :=
  flipCell_ι _

@[simp]
theorem flipU_gen_unit (lam : X) (u v : List (Letter I)) (i : I) :
    flipU (gen k α lam u (Gen.unit i) v) = gen k α lam u (Gen.lcounit i) v :=
  flipCell_ι _

@[simp]
theorem flipU_gen_counit (lam : X) (u v : List (Letter I)) (i : I) :
    flipU (gen k α lam u (Gen.counit i) v) = gen k α lam u (Gen.lunit i) v :=
  flipCell_ι _

@[simp]
theorem flipU_gen_lunit (lam : X) (u v : List (Letter I)) (i : I) :
    flipU (gen k α lam u (Gen.lunit i) v) = gen k α lam u (Gen.counit i) v :=
  flipCell_ι _

@[simp]
theorem flipU_gen_lcounit (lam : X) (u v : List (Letter I)) (i : I) :
    flipU (gen k α lam u (Gen.lcounit i) v) = gen k α lam u (Gen.unit i) v :=
  flipCell_ι _

theorem flipU_sigma (lam : X) (i j : I) :
    flipU (sigma k α lam i j) = sigma' k α lam i j := by
  simp [sigma, sigma', mul_assoc]

theorem flipU_sigma' (lam : X) (i j : I) :
    flipU (sigma' k α lam i j) = sigma k α lam i j := by
  simp [sigma, sigma', mul_assoc]

theorem flipU_bubbleCW (lam : X) (i : I) (m : ℕ) :
    flipU (bubbleCW k α lam i m) = bubbleCW k α lam i m := by
  simp [bubbleCW, mul_assoc]

theorem flipU_bubbleCCW (lam : X) (i : I) (m : ℕ) :
    flipU (bubbleCCW k α lam i m) = bubbleCCW k α lam i m := by
  simp [bubbleCCW, mul_assoc]

variable (α h Q c) in
/-- The relations of `U`. -/
abbrev relU : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
  fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y

variable (α h Q c) in
/-- The relations between spans of diagrams of `U`. -/
abbrev idealU (lam : X) (x y : List (Letter I)) :
    Submodule k (PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
  ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c) lam x y

variable (α h Q c) in
/-- Commutation up to the relations of `U`. -/
abbrev CommutesU (lam : X) (x : List (Letter I))
    (m n : PreCell k (Letter I) (Gen I X (LeftGen I X))) : Prop :=
  CommutesMod (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)
    lam x m n

theorem mem_idealU_of_core {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ coreRel k α Q lam x y) :
    ρ ∈ idealU α h Q c lam x y :=
  mem_ideal_of_mem (Or.inl hρ) (coreRel_subset_cells Q lam x y hρ)

theorem mem_idealU_of_ext {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ extendedRel k α h c lam x y) :
    ρ ∈ idealU α h Q c lam x y :=
  mem_ideal_of_mem (Or.inr hρ) (extendedRel_subset_cells h c lam x y hρ)

/-- Two dots on the two parts of a word commute. -/
theorem commutesU_dot_dot (lam : X) (u₁ v₁ u₂ v₂ : List (Letter I)) (i j : I) :
    CommutesU α h Q c lam (u₁ ++ [(1, i)] ++ v₁ ++ (u₂ ++ [(1, j)] ++ v₂))
      (gen k α lam u₁ (Gen.dot i) (v₁ ++ (u₂ ++ [(1, j)] ++ v₂)))
      (gen k α lam (u₁ ++ [(1, i)] ++ v₁ ++ u₂) (Gen.dot j) v₂) := by
  have := commutesMod_append (R := relU α h Q c) (a := lam)
    (gen_dot_mem_cells (k := k) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (wordAct (act α) (u₂ ++ [(1, j)] ++ v₂) lam) u₁ i v₁)
    (gen_dot_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) lam u₂ j v₂)
  rwa [whisk_gen, whisk_gen_of_eq _ _ _ _ _ (wordAct_nil lam), List.nil_append,
    List.append_nil] at this

/-- A fake or true bubble is fixed by the reflection up to relations. -/
theorem flipU_invSeries_sub_mem {lam : X} (r : k)
    {q : ℕ → PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hq : ∀ b, q b ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      lam [] [])
    (hf : ∀ b, flipU (q b) = q b) (n j : ℕ) :
    flipU (invSeries k r q n j) - invSeries k r q n j ∈ idealU α h Q c lam [] [] := by
  induction n generalizing j with
  | zero => simp [invSeries_zero]
  | succ n ih =>
    rw [invSeries_succ]
    by_cases hj : j = n
    · subst hj
      rw [Function.update_self]
      split_ifs with h0
      · simp
      · rw [map_neg, map_smul, map_sum, neg_sub_neg, ← smul_sub, ← Finset.sum_sub_distrib]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => ?_)
        have hp := invSeries_mem_cells r hq j b
        have e : ∀ p p' w : PreCell k (Letter I) (Gen I X (LeftGen I X)),
            p * w - w * p' = (p * w - w * p) - w * (p' - p) := fun p p' w => by noncomm_ring
        rw [flipCell_mul, hf, e]
        exact sub_mem (commutesMod_nil hp (hq _)) (mul_mem_ideal_of_mem_cells' (hq _) (ih b))
    · rw [Function.update_of_ne hj]
      exact ih j

theorem flipU_cwBubble_sub_mem (lam : X) (i : I) (a : ℕ) :
    flipU (cwBubble k α h c lam i a) - cwBubble k α h c lam i a ∈ idealU α h Q c lam [] [] := by
  rw [cwBubble]
  split_ifs
  · simp [flipU_bubbleCW]
  · exact flipU_invSeries_sub_mem _ (fun _ => bubbleCCW_mem_cells lam i _)
      (fun _ => flipU_bubbleCCW lam i _) _ _

theorem flipU_ccwBubble_sub_mem (lam : X) (i : I) (a : ℕ) :
    flipU (ccwBubble k α h c lam i a) - ccwBubble k α h c lam i a ∈ idealU α h Q c lam [] [] := by
  rw [ccwBubble]
  split_ifs
  · simp [flipU_bubbleCCW]
  · exact flipU_invSeries_sub_mem _ (fun _ => bubbleCW_mem_cells lam i _)
      (fun _ => flipU_bubbleCW lam i _) _ _

/-- A polynomial in two commuting spans of diagrams fixed by the reflection is fixed. -/
theorem flipU_evalTwo_sub_mem {lam : X} {x : List (Letter I)} (p : MvPolynomial (Fin 2) k)
    {m n : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (hn : n ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (hmn : CommutesU α h Q c lam x m n) (fm : flipU m = m) (fn : flipU n = n) :
    flipU (KLRAlgebra.evalTwo p 1 m n) - KLRAlgebra.evalTwo p 1 m n ∈ idealU α h Q c lam x x := by
  rw [KLRAlgebra.evalTwo, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [map_smul, ← smul_sub, one_mul, flipCell_mul, flipCell_pow, flipCell_pow, fm, fn]
  exact Submodule.smul_mem _ _ (hmn.pow_pow hm hn _ _).symm

/-- A divided difference at three commuting spans of diagrams fixed by the reflection is fixed. -/
theorem flipU_divDiff_sub_mem {lam : X} {x : List (Letter I)} (p : MvPolynomial (Fin 2) k)
    {m n o : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (hn : n ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (ho : o ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (hmn : CommutesU α h Q c lam x m n) (hmo : CommutesU α h Q c lam x m o)
    (hno : CommutesU α h Q c lam x n o)
    (fm : flipU m = m) (fn : flipU n = n) (fo : flipU o = o) :
    flipU (KLRAlgebra.divDiff p 1 m n o) - KLRAlgebra.divDiff p 1 m n o ∈
      idealU α h Q c lam x x := by
  rw [KLRAlgebra.divDiff, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [map_smul, ← smul_sub, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
  simp only [one_mul, flipCell_mul, flipCell_pow, fm, fn, fo]
  have hab := hmo.pow_pow hm ho j (d 0 - 1 - j)
  have hac := hmn.pow_pow hm hn j (d 1)
  have hbc := hno.pow_pow hn ho (d 1) (d 0 - 1 - j)
  generalize hA : m ^ j = A at *
  generalize hB : o ^ (d 0 - 1 - j) = B at *
  generalize hC : n ^ d 1 = C at *
  have hAc : A ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x :=
    hA ▸ pow_mem_cells hm _
  have hBc : B ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x :=
    hB ▸ pow_mem_cells ho _
  have hCc : C ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x :=
    hC ▸ pow_mem_cells hn _
  have e : C * (B * A) - A * B * C =
      (C * B - B * C) * A + B * (C * A - A * C) + (B * A - A * B) * C := by noncomm_ring
  rw [e]
  exact add_mem (add_mem (mul_mem_ideal_of_mem_cells hbc hAc)
    (mul_mem_ideal_of_mem_cells' hBc hac.symm)) (mul_mem_ideal_of_mem_cells hab.symm hCc)

/-- The reflection maps the quiver Hecke relations and the first duality to relations. -/
theorem flipU_mem_idealU_of_core (lam : X) (x y : List (Letter I))
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ coreRel k α Q lam x y) :
    flipU ρ ∈ idealU α h Q c lam y x := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · have h1 := mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inl ⟨i, j, rfl, rfl, rfl⟩)
    have hc := commutesU_dot_dot (h := h) (Q := Q) (c := c) (α := α) lam [] [] [] [] i j
    have h2 := flipU_evalTwo_sub_mem (h := h) (c := c) (Q := Q) (Q j i)
      (gen_dot_mem_cells lam [(1, i)] j []) (gen_dot_mem_cells lam [] i [(1, j)])
      (by simpa using hc.symm) (flipU_gen_dot ..) (flipU_gen_dot ..)
    convert sub_mem h1 h2 using 1
    simp only [map_sub, flipCell_mul, flipU_gen_cross]
    abel
  · refine neg_mem_iff.1 ?_
    convert mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inr (Or.inr (Or.inl ⟨j, i, Ne.symm hij, rfl, rfl, rfl⟩))) using 1
    simp
  · refine neg_mem_iff.1 ?_
    convert mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inr (Or.inl ⟨j, i, Ne.symm hij, rfl, rfl, rfl⟩)) using 1
    simp
  · refine neg_mem_iff.1 ?_
    convert mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))) using 1
    simp
    abel
  · refine neg_mem_iff.1 ?_
    convert mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))) using 1
    simp
    abel
  · convert mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨l, j, i, Ne.symm hil, rfl, rfl, rfl⟩)))))) using 1
    simp [mul_assoc]
  · have h1 := mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩)))))))
    have h2 := flipU_divDiff_sub_mem (h := h) (c := c) (Q := Q) (Q i j)
      (gen_dot_mem_cells lam [] i [(1, j), (1, i)]) (gen_dot_mem_cells lam [(1, i)] j [(1, i)])
      (gen_dot_mem_cells lam [(1, i), (1, j)] i [])
      (by simpa using commutesU_dot_dot (h := h) (Q := Q) (c := c) (α := α) lam
            [] [] [] [(1, i)] i j)
      (by simpa using commutesU_dot_dot (h := h) (Q := Q) (c := c) (α := α) lam
            [] [] [(1, j)] [] i i)
      (by simpa using commutesU_dot_dot (h := h) (Q := Q) (c := c) (α := α) lam
            [(1, i)] [] [] [] j i)
      (flipU_gen_dot ..) (flipU_gen_dot ..) (flipU_gen_dot ..)
    convert sub_mem h1 h2 using 1
    simp [mul_assoc]
  · convert mem_idealU_of_ext (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inl ⟨i, rfl, rfl, rfl⟩) using 1
    simp
  · convert mem_idealU_of_ext (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)) using 1
    simp

/-- Dots followed by a bubble on their right are fixed up to relations. -/
theorem flipU_dotPow_bubble_sub_mem (lam : X) (i : I) (f e : ℕ) :
    flipU (gen k α lam [] (Gen.dot i) [] ^ e * whisk k [(1, i)] [] (cwBubble k α h c lam i f)) -
        gen k α lam [] (Gen.dot i) [] ^ e * whisk k [(1, i)] [] (cwBubble k α h c lam i f) ∈
      idealU α h Q c lam [(1, i)] [(1, i)] := by
  have hd : gen k α lam [] (Gen.dot i) [] ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [(1, i)] [(1, i)] := gen_dot_mem_cells lam [] i []
  have hcomm : CommutesU α h Q c lam [(1, i)] (gen k α lam [] (Gen.dot i) [])
      (whisk k [(1, i)] [] (cwBubble k α h c lam i f)) := by
    simpa using commutesMod_append (R := relU α h Q c) (a := lam) (p := [(1, i)]) (q := [])
      hd (cwBubble_mem_cells h c lam i f)
  have hB : flipU (whisk k [(1, i)] [] (cwBubble k α h c lam i f)) -
      whisk k [(1, i)] [] (cwBubble k α h c lam i f) ∈ idealU α h Q c lam [(1, i)] [(1, i)] := by
    rw [flipCell_whisk, ← map_sub]
    simpa using whisk_mem_ideal (R := relU α h Q c) (a := lam) [(1, i)] []
      (flipU_cwBubble_sub_mem lam i f)
  have h1 := add_mem (mul_mem_ideal_of_mem_cells hB (pow_mem_cells hd e))
    (hcomm.pow_left hd e).symm
  rw [flipCell_mul, flipCell_pow, flipU_gen_dot]
  rwa [sub_mul, sub_add_sub_cancel] at h1

/-- Dots preceded by a bubble on their left are fixed up to relations. -/
theorem flipU_bubble_dotPow_sub_mem (lam : X) (i : I) (g e : ℕ) :
    flipU (whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) lam) i g) *
          gen k α lam [] (Gen.dot i) [] ^ e) -
        whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) lam) i g) *
          gen k α lam [] (Gen.dot i) [] ^ e ∈ idealU α h Q c lam [(1, i)] [(1, i)] := by
  have hd : gen k α lam [] (Gen.dot i) [] ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [(1, i)] [(1, i)] := gen_dot_mem_cells lam [] i []
  have hcomm : CommutesU α h Q c lam [(1, i)]
      (whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) lam) i g))
      (gen k α lam [] (Gen.dot i) []) := by
    simpa using commutesMod_append (R := relU α h Q c) (a := lam) (p := []) (q := [(1, i)])
      (ccwBubble_mem_cells h c (act α (1, i) lam) i g) hd
  have hB : flipU (whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) lam) i g)) -
      whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) lam) i g) ∈
        idealU α h Q c lam [(1, i)] [(1, i)] := by
    rw [flipCell_whisk, ← map_sub]
    simpa using whisk_mem_ideal (R := relU α h Q c) (a := lam) [] [(1, i)]
      (flipU_ccwBubble_sub_mem (act α (1, i) lam) i g)
  have h1 := add_mem (mul_mem_ideal_of_mem_cells' (pow_mem_cells hd e) hB)
    (hcomm.symm.pow_left hd e)
  rw [flipCell_mul, flipCell_pow, flipU_gen_dot]
  rwa [mul_sub, sub_add_sub_cancel] at h1

/-- The bubble terms of the relation on `E_i F_i` are fixed up to relations. -/
theorem flipU_triangleEF_sub_mem (lam : X) (i : I) :
    flipU (∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂)) -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) ∈
      idealU α h Q c lam [(1, i), (-1, i)] [(1, i), (-1, i)] := by
  simp only [map_sum, flipCell_mul, flipCell_pow, flipU_gen_dot, flipU_gen_counit,
    flipU_gen_lunit]
  rw [← sum_range_sum_range_sub_reflect (h i lam).toNat fun a g b =>
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ a * gen k α lam [] (Gen.counit i) [] *
          ccwBubble k α h c lam i g * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ b]
  simp only [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun g _ => ?_
  have h1 := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells'
    (mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)])
      ((h i lam).toNat - 1 - a - g)) (gen_counit_mem_cells lam [] i []))
    (flipU_ccwBubble_sub_mem (α := α) (Q := Q) (h := h) (c := c) lam i g))
    (mul_mem_cells (gen_lunit_mem_cells lam [] i [])
      (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) a))
  simp only [mul_sub, sub_mul, ← mul_assoc] at h1 ⊢
  exact h1

/-- The bubble terms of the relation on `F_i E_i` are fixed up to relations. -/
theorem flipU_triangleFE_sub_mem (lam : X) (i : I) :
    flipU (∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂)) -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) ∈
      idealU α h Q c lam [(-1, i), (1, i)] [(-1, i), (1, i)] := by
  simp only [map_sum, flipCell_mul, flipCell_pow, flipU_gen_dot, flipU_gen_lcounit,
    flipU_gen_unit]
  rw [← sum_range_sum_range_sub_reflect (-h i lam).toNat fun a g b =>
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ a * gen k α lam [] (Gen.lcounit i) [] *
          cwBubble k α h c lam i g * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ b]
  simp only [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun g _ => ?_
  have h1 := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells'
    (mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i [])
      ((-h i lam).toNat - 1 - a - g)) (gen_lcounit_mem_cells lam [] i []))
    (flipU_cwBubble_sub_mem (α := α) (Q := Q) (h := h) (c := c) lam i g))
    (mul_mem_cells (gen_unit_mem_cells lam [] i [])
      (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) a))
  simp only [mul_sub, sub_mul, ← mul_assoc] at h1 ⊢
  exact h1

/-- The reflection maps the further relations of `U` to relations. -/
theorem flipU_mem_idealU_of_ext (lam : X) (x y : List (Letter I))
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ extendedRel k α h c lam x y) :
    flipU ρ ∈ idealU α h Q c lam y x := by
  have hsame := hρ
  rcases hρ with ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, hy, rfl⟩ |
    ⟨i, j, hij, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ |
    ⟨i, rfl, hy, rfl⟩
  · subst hy
    convert mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, rfl, rfl, rfl⟩)))))))) using 1
    simp
  · subst hy
    convert mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, rfl, rfl, rfl⟩)))))))) using 1
    simp
  · subst hy
    refine neg_mem_iff.1 ?_
    convert mem_idealU_of_ext hsame using 1
    simp [mul_assoc]
  · refine neg_mem_iff.1 ?_
    convert mem_idealU_of_ext (h := h) (c := c) (Q := Q) (α := α) (lam := lam)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, rfl, rfl, rfl⟩)))) using 1
    simp [mul_assoc]
  · convert mem_idealU_of_ext hsame using 1
    exact flipU_bubbleCW lam i m
  · convert mem_idealU_of_ext hsame using 1
    simp [flipU_bubbleCW]
  · convert mem_idealU_of_ext hsame using 1
    exact flipU_bubbleCCW lam i m
  · convert mem_idealU_of_ext hsame using 1
    simp [flipU_bubbleCCW]
  · subst hy
    convert mem_idealU_of_ext hsame using 1
    simp [flipU_sigma, flipU_sigma']
  · subst hy
    convert mem_idealU_of_ext hsame using 1
    simp [flipU_sigma, flipU_sigma']
  · subst hy
    rw [← add_sub_cancel (_ : PreCell k (Letter I) (Gen I X (LeftGen I X))) (flipU _)]
    refine add_mem (mem_idealU_of_ext hsame) ?_
    rw [map_add, map_sum, flipCell_mul, flipCell_mul, flipU_gen_counit, flipU_gen_cross,
      flipU_gen_lunit, ← mul_assoc, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun f _ => flipU_dotPow_bubble_sub_mem lam i f _
  · subst hy
    rw [← add_sub_cancel (_ : PreCell k (Letter I) (Gen I X (LeftGen I X))) (flipU _)]
    refine add_mem (mem_idealU_of_ext hsame) ?_
    rw [map_sub, map_sum, flipCell_mul, flipCell_mul, flipU_gen_lcounit, flipU_gen_cross,
      flipU_gen_unit, ← mul_assoc, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun g _ => by
      rw [← neg_sub]; exact neg_mem (flipU_bubble_dotPow_sub_mem lam i g _)
  · subst hy
    rw [← add_sub_cancel (_ : PreCell k (Letter I) (Gen I X (LeftGen I X))) (flipU _)]
    refine add_mem (mem_idealU_of_ext hsame) ?_
    rw [map_sub, map_add, flipCell_one, flipCell_mul, flipU_sigma, flipU_sigma',
      sub_sub_sub_cancel_left]
    exact sub_mem_comm_iff.1 (flipU_triangleEF_sub_mem lam i)
  · subst hy
    rw [← add_sub_cancel (_ : PreCell k (Letter I) (Gen I X (LeftGen I X))) (flipU _)]
    refine add_mem (mem_idealU_of_ext hsame) ?_
    rw [map_sub, map_add, flipCell_one, flipCell_mul, flipU_sigma, flipU_sigma',
      sub_sub_sub_cancel_left]
    exact sub_mem_comm_iff.1 (flipU_triangleFE_sub_mem lam i)

variable (α h Q c) in
/-- The generators and relations of `U` are symmetric under the reflection. -/
theorem isReflection_gen : IsReflection k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) (relU α h Q c) Gen.reflect where
  reg_eq := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  dom_eq := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  cod_eq := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  rel lam x y _ hρ _ :=
    hρ.elim (flipU_mem_idealU_of_core lam x y) (flipU_mem_idealU_of_ext lam x y)

/-- The reflection keeps the degrees of the generators. -/
theorem Gen.deg_reflect (C : QuantumGroup.CartanDatum I) (g : Gen I X (LeftGen I X)) :
    Gen.deg C h (leftDeg C h) (Gen.reflect g) = Gen.deg C h (leftDeg C h) g := by
  rcases g with _ | ⟨i, j, lam⟩ | _ | _ | _ | _
  · rfl
  · exact congrArg Neg.neg (C.symm j i)
  all_goals rfl

section Sym

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The symmetry of the 2-morphisms of `U`: the reflection of diagrams in a horizontal axis. -/
def U.reflect {a b : U k α h Q c} {f g : a ⟶ b} : (f ⟶ g) →+ (g ⟶ f) :=
  (Hom₂.flipMap (isReflection_gen α h Q c) a.as f.1 g.1).toAddMonoidHom

variable {a b d : U k α h Q c} {f g f' : a ⟶ b}

@[simp]
theorem U.reflect_comp (x : f ⟶ g) (y : g ⟶ f') :
    U.reflect (x ≫ y) = U.reflect y ≫ U.reflect x :=
  Hom₂.flipMap_comp (isReflection_gen α h Q c) x y

@[simp]
theorem U.reflect_id (f : a ⟶ b) : U.reflect (𝟙 f) = 𝟙 f :=
  Hom₂.flipMap_one (isReflection_gen α h Q c) a.as f.1

@[simp]
theorem U.reflect_reflect (x : f ⟶ g) : U.reflect (U.reflect x) = x := by
  obtain ⟨m, hm, rfl⟩ := exists_cell x
  exact cell_congr (flipCell_flipCell Gen.reflect_involutive m)

open Bicategory in
theorem U.reflect_whiskerLeft (p : d ⟶ a) (x : f ⟶ g) :
    U.reflect (p ◁ x) = p ◁ U.reflect x := by
  obtain ⟨m, hm, rfl⟩ := exists_cell x
  exact cell_congr (flipCell_whisk _ _ m)

open Bicategory in
theorem U.reflect_whiskerRight (x : f ⟶ g) (p : b ⟶ d) :
    U.reflect (x ▷ p) = U.reflect x ▷ p := by
  obtain ⟨m, hm, rfl⟩ := exists_cell x
  exact cell_congr (flipCell_whisk _ _ m)

/-- The reflection has degree zero. -/
theorem U.reflect_mem_degreeSubmodule (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) {n : ℤ} {x : f ⟶ g}
    (hx : x ∈ U.degreeSubmodule C hα hQ0 hQ f g n) :
    U.reflect x ∈ U.degreeSubmodule C hα hQ0 hQ g f n := by
  obtain ⟨m, hm, hmn, rfl⟩ := Hom₂.mem_degree_iff.1 hx
  exact Hom₂.mem_degree_iff.2 ⟨flipU m, (isReflection_gen α h Q c).mem_cells hm,
    flipCell_mem_homogeneousPart (Gen.deg_reflect C) hmn, rfl⟩

end Sym

end KacMoody

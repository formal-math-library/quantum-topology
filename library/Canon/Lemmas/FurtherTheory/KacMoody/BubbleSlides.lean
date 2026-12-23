/-
Bubbles slide through upward strands in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Spanning.BubbleSlide

/-!
# Bubble slides

In a 2-category with the relations of `KacMoody.U` a dotted bubble of colour `i` beside a strand
`E_j` is a combination of dots on the strand and bubbles on its other side. The operators of
`Canon/Lemmas/KacMoody/Spanning` prove these identities; here they are stated for the diagrams.

* `FurtherTheory.BubbleSlides.cw_slide_self`, `ccw_slide_self`: the slides for `i = j`, towards the
  side where the weight has the larger value, and `cw_slide_self_right`, `ccw_slide_self_left`,
  back.
* `FurtherTheory.BubbleSlides.cw_slide_of_ne`, `ccw_slide_of_ne`: the slides for `i ≠ j` and any
  `Q`.
* `cw_slide_linear`, `ccw_slide_linear`, `cw_slide_linear_right`, `ccw_slide_linear_left`: the
  slides for neighbours `i` and `j`, both ways.
* `cw_slide_constant`, `ccw_slide_constant`: the slides for distant `i` and `j`.
-/

universe u v w

open PresentedBicategory KacMoody

namespace FurtherTheory.BubbleSlides

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} {h : I → X →+ ℤ} {c : X → I → kˣ}

/-- A combination of diagrams whose operator vanishes is zero. -/
theorem mem_ideal_of_rep {lam : X} {x y : List (Letter I)}
    {γ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hγ : γ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (h0 : ∀ f : UFam k α R lam, rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R lam γ f = 0) :
    γ ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam x y :=
  (mem_ideal_iff_wordProj_rep hγ).2 fun f => by rw [h0, map_zero]

section Strand

variable (lam : X) (j : I)

/-- The weight on the left of `E_j`. -/
theorem wordAct_E : wordAct (act α) [(1, j)] lam = lam + α j := by
  rw [wordAct_cons, wordAct_nil, act_one]

variable {lam j} {γ : PreCell k (Letter I) (Gen I X (LeftGen I X))}

/-- A closed diagram on the left of `E_j`. -/
theorem whisk_left_mem_cells (hγ : γ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) (lam + α j) [] []) : whisk k [] [(1, j)] γ ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, j)] [(1, j)] := by
  rw [← wordAct_E] at hγ
  have h2 := whisk_mem_cells [] [(1, j)] hγ
  simpa only [List.nil_append] using h2

/-- A closed diagram on the right of `E_j`. -/
theorem whisk_right_mem_cells (hγ : γ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) lam [] []) : whisk k [(1, j)] [] γ ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, j)] [(1, j)] := by
  have h2 := whisk_mem_cells [(1, j)] [] (a := lam) hγ
  simpa only [List.append_nil] using h2

end Strand

variable (k α) in
/-- The dot on a strand `E_j`. -/
abbrev dotOn (lam : X) (j : I) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  gen k α lam [] (Gen.dot j) []

/-- The dot on a strand `E_j`, as an operator. -/
theorem rep_dotOn (lam : X) (j : I) :
    rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam (dotOn k α lam j) =
      Zdot lam [] j [] := by
  have h := rep_whisk_gen (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) k α (R := R)
    lam lam [] [] [] [] (Gen.dot j) rfl
  rwa [whisk_nil] at h

section Slides

variable (lam : X) (i j : I) (n : ℕ)

/-- A clockwise bubble on the left of `E_j`, as an operator. -/
theorem rep_cwLeft : rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
    (whisk k [] [(1, j)] (bubbleCW k α (lam + α j) i n)) = ZbubCW lam [] i n [(1, j)] :=
  rep_whisk_bubbleCW k α lam (lam + α j) [] [(1, j)] i n (wordAct_E lam j)

/-- A clockwise bubble on the right of `E_j`, as an operator. -/
theorem rep_cwRight : rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
    (whisk k [(1, j)] [] (bubbleCW k α lam i n)) = ZbubCW lam [(1, j)] i n [] :=
  rep_whisk_bubbleCW k α lam lam [(1, j)] [] i n rfl

/-- A counterclockwise bubble on the left of `E_j`, as an operator. -/
theorem rep_ccwLeft : rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
    (whisk k [] [(1, j)] (bubbleCCW k α (lam + α j) i n)) = ZbubCCW lam [] i n [(1, j)] :=
  rep_whisk_bubbleCCW k α lam (lam + α j) [] [(1, j)] i n (wordAct_E lam j)

/-- A counterclockwise bubble on the right of `E_j`, as an operator. -/
theorem rep_ccwRight : rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
    (whisk k [(1, j)] [] (bubbleCCW k α lam i n)) = ZbubCCW lam [(1, j)] i n [] :=
  rep_whisk_bubbleCCW k α lam lam [(1, j)] [] i n rfl

variable {lam i j n}

/-- The two words of a strand `E_j` in a sum of multiples of diagrams. -/
theorem sum_smul_mem_cells {ι : Type*} (s : Finset ι) (r : ι → k)
    (γ : ι → PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hγ : ∀ m, γ m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      [(1, j)] [(1, j)]) :
    ∑ m ∈ s, r m • γ m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      [(1, j)] [(1, j)] :=
  sum_mem fun m _ => Submodule.smul_mem _ _ (hγ m)

/-- **Bubble slide** for different colours, clockwise: with `Q_ji = ∑ q_m u^(m 0) v^(m 1)` a bubble
of colour `i` with `n` dots on the left of `E_j` is the sum of `q_m` times `m 0` dots on the strand
and the bubble with `n + m 1` dots on its right. -/
theorem cw_slide_of_ne [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (hij : i ≠ j) :
    whisk k [] [(1, j)] (bubbleCW k α (lam + α j) i n) - ∑ m ∈ (Q j i).support, (Q j i).coeff m •
        (dotOn k α lam j ^ m 0 * whisk k [(1, j)] [] (bubbleCW k α lam i (n + m 1))) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, j)] [(1, j)] := by
  refine mem_ideal_of_rep (sub_mem (whisk_left_mem_cells (bubbleCW_mem_cells _ i n))
    (sum_smul_mem_cells _ _ _ fun m => mul_mem_cells
      (pow_mem_cells (gen_dot_mem_cells lam [] j []) _)
      (whisk_right_mem_cells (bubbleCW_mem_cells lam i _)))) fun f => ?_
  simp only [map_sub, map_sum, map_smul, map_mul, map_pow, rep_cwLeft, rep_cwRight, rep_dotOn,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
  exact sub_eq_zero.2 (ZbubCW_slide hQ lam [] hij n [] f)

/-- **Bubble slide** for different colours, counterclockwise: with `Q_ij = ∑ q_m u^(m 0) v^(m 1)` a
bubble of colour `i` with `n` dots on the right of `E_j` is the sum of `q_m` times the bubble with
`n + m 0` dots on its left and `m 1` dots on the strand. -/
theorem ccw_slide_of_ne [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (hij : i ≠ j) :
    whisk k [(1, j)] [] (bubbleCCW k α lam i n) - ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        (whisk k [] [(1, j)] (bubbleCCW k α (lam + α j) i (n + m 0)) * dotOn k α lam j ^ m 1) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, j)] [(1, j)] := by
  refine mem_ideal_of_rep (sub_mem (whisk_right_mem_cells (bubbleCCW_mem_cells _ i n))
    (sum_smul_mem_cells _ _ _ fun m => mul_mem_cells
      (whisk_left_mem_cells (bubbleCCW_mem_cells _ i _))
      (pow_mem_cells (gen_dot_mem_cells lam [] j []) _))) fun f => ?_
  simp only [map_sub, map_sum, map_smul, map_mul, map_pow, rep_ccwLeft, rep_ccwRight, rep_dotOn,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
  exact sub_eq_zero.2 (ZbubCCW_slide hQ lam [] hij n [] f)

/-- A sum over the two terms of a linear polynomial in two variables. -/
theorem sum_linear {M : Type*} [AddCommMonoid M] [Module k M] {p : MvPolynomial (Fin 2) k} {a b : k}
    (hp : p = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1)
    (F : (Fin 2 →₀ ℕ) → M) :
    ∑ m ∈ p.support, p.coeff m • F m =
      a • F (Finsupp.single 0 1) + b • F (Finsupp.single 1 1) := by
  have h1 := fun u r => MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := u) (r := r)
    (b := fun m a => a • F m) (zero_smul k _)
  rw [← MvPolynomial.sum_def (b := fun m r => r • F m), hp, MvPolynomial.C_mul_X_eq_monomial,
    MvPolynomial.C_mul_X_eq_monomial, ← h1, ← h1]
  exact Finsupp.sum_add_index' (fun _ => zero_smul k _) fun _ _ _ => add_smul _ _ _

/-- A sum over the term of a constant polynomial. -/
theorem sum_constant {M : Type*} [AddCommMonoid M] [Module k M] {p : MvPolynomial (Fin 2) k} {a : k}
    (hp : p = MvPolynomial.C a) (F : (Fin 2 →₀ ℕ) → M) :
    ∑ m ∈ p.support, p.coeff m • F m = a • F 0 := by
  rw [← MvPolynomial.sum_def (b := fun m r => r • F m), hp]
  exact MvPolynomial.sum_monomial_eq (R := k) (σ := Fin 2) (u := 0) (r := a)
    (b := fun m a => a • F m) (zero_smul k _)

variable {a b : k}

/-- A clockwise bubble slides through a strand of a colour with `Q_ji = a u + b v`. -/
theorem cw_slide_linear [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (hij : i ≠ j)
    (hp : Q j i = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) :
    whisk k [] [(1, j)] (bubbleCW k α (lam + α j) i n) -
        (a • (dotOn k α lam j * whisk k [(1, j)] [] (bubbleCW k α lam i n)) +
          b • whisk k [(1, j)] [] (bubbleCW k α lam i (n + 1))) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, j)] [(1, j)] := by
  have e := cw_slide_of_ne (α := α) (lam := lam) (n := n) (R := R) hQ hij
  rw [sum_linear hp] at e
  simpa using e

/-- A counterclockwise bubble slides through a strand of a colour with `Q_ij = b u + a v`. -/
theorem ccw_slide_linear [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (hij : i ≠ j)
    (hp : Q i j = MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1) :
    whisk k [(1, j)] [] (bubbleCCW k α lam i n) -
        (b • whisk k [] [(1, j)] (bubbleCCW k α (lam + α j) i (n + 1)) +
          a • (whisk k [] [(1, j)] (bubbleCCW k α (lam + α j) i n) * dotOn k α lam j)) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, j)] [(1, j)] := by
  have e := ccw_slide_of_ne (α := α) (lam := lam) (n := n) (R := R) hQ hij
  rw [sum_linear hp] at e
  simpa using e

/-- A clockwise bubble slides freely, up to a scalar, through a strand of a distant colour. -/
theorem cw_slide_constant [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (hij : i ≠ j)
    (hp : Q j i = MvPolynomial.C a) :
    whisk k [] [(1, j)] (bubbleCW k α (lam + α j) i n) -
        a • whisk k [(1, j)] [] (bubbleCW k α lam i n) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, j)] [(1, j)] := by
  have e := cw_slide_of_ne (α := α) (lam := lam) (n := n) (R := R) hQ hij
  rw [sum_constant hp] at e
  simpa using e

/-- A counterclockwise bubble slides freely, up to a scalar, through a strand of a distant colour.
-/
theorem ccw_slide_constant [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (hij : i ≠ j)
    (hp : Q i j = MvPolynomial.C a) :
    whisk k [(1, j)] [] (bubbleCCW k α lam i n) -
        a • whisk k [] [(1, j)] (bubbleCCW k α (lam + α j) i n) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, j)] [(1, j)] := by
  have e := ccw_slide_of_ne (α := α) (lam := lam) (n := n) (R := R) hQ hij
  rw [sum_constant hp] at e
  simpa using e

/-- **Bubble slide** for the same colour, clockwise: with `K = n - ⟨h_i, λ⟩`, a bubble with `n` dots
on the left of `E_i` is `∑_{g < K} (K - g)` times `K - 1 - g` dots on the strand and the bubble of
degree `g` on its right. -/
theorem cw_slide_self [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ₀ : Q i i = 0) {K : ℕ}
    (hK : ((n : ℤ) - h i lam).toNat = K) :
    whisk k [] [(1, i)] (bubbleCW k α (lam + α i) i n) - ∑ g ∈ Finset.range K, (K - g) •
        (dotOn k α lam i ^ (K - 1 - g) * whisk k [(1, i)] [] (cwBubble k α h c lam i g)) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, i)] [(1, i)] := by
  refine (mem_ideal_iff_wordProj_rep (sub_mem (whisk_left_mem_cells (bubbleCW_mem_cells _ i n))
    (sum_mem fun g _ => nsmul_mem (mul_mem_cells
      (pow_mem_cells (gen_dot_mem_cells lam [] i []) _)
      (whisk_right_mem_cells (cwBubble_mem_cells h c lam i _))) _))).2 fun f => ?_
  show P lam [] [(1, i)] _ = 0
  have e : ∀ g, P lam [] [(1, i)] (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R lam (whisk k [(1, i)] [] (cwBubble k α h c lam i g)) f) =
      ZcwBub h c lam [(1, i)] i g [] f := fun g =>
    P_rep_whisk_cwBubble lam [(1, i)] [] i g [(1, i)] [] [(1, i)] rfl rfl f
  simp only [map_sub, map_sum, map_nsmul, map_mul, map_pow, rep_cwLeft, rep_dotOn,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    P_Zdot_pow lam [] [] i [] [(1, i)] rfl, e]
  rw [ZbubCW_left_eq_sum hQ₀, wordAct_nil, hK]
  simp only [map_sum, map_nsmul, P_Zdot_pow lam [] [] i [] [(1, i)] rfl,
    P_ZcwBub lam [(1, i)] [] i _ [] [(1, i)] rfl, sub_self]

/-- **Bubble slide** for the same colour, counterclockwise: with `K = n + ⟨h_i, λ + α_i⟩`, a bubble
with `n` dots on the right of `E_i` is `∑_{g < K} (K - g)` times `K - 1 - g` dots on the strand and
the bubble of degree `g` on its left. -/
theorem ccw_slide_self [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ₀ : Q i i = 0) {K : ℕ}
    (hK : ((n : ℤ) + h i (lam + α i)).toNat = K) :
    whisk k [(1, i)] [] (bubbleCCW k α lam i n) - ∑ g ∈ Finset.range K, (K - g) •
        (dotOn k α lam i ^ (K - 1 - g) * whisk k [] [(1, i)] (ccwBubble k α h c (lam + α i) i g)) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, i)] [(1, i)] := by
  refine (mem_ideal_iff_wordProj_rep (sub_mem (whisk_right_mem_cells (bubbleCCW_mem_cells _ i n))
    (sum_mem fun g _ => nsmul_mem (mul_mem_cells
      (pow_mem_cells (gen_dot_mem_cells lam [] i []) _)
      (whisk_left_mem_cells (ccwBubble_mem_cells h c (lam + α i) i _))) _))).2 fun f => ?_
  show P lam [] [(1, i)] _ = 0
  have e : ∀ g, P lam [] [(1, i)] (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R lam (whisk k [] [(1, i)] (ccwBubble k α h c (lam + α i) i g)) f) =
      ZccwBub h c lam [] i g [(1, i)] f := fun g => by
    rw [← wordAct_E lam i]
    exact P_rep_whisk_ccwBubble lam [] [] i g [] [(1, i)] [(1, i)] rfl rfl f
  simp only [map_sub, map_sum, map_nsmul, map_mul, map_pow, rep_ccwRight, rep_dotOn,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    P_Zdot_pow lam [] [] i [] [(1, i)] rfl, e]
  rw [ZbubCCW_right_eq_sum hQ₀, wordAct_E, hK]
  simp only [map_sum, map_nsmul, P_Zdot_pow lam [] [] i [] [(1, i)] rfl,
    P_ZccwBub lam [] [] i _ [(1, i)] [(1, i)] rfl, sub_self]

/-- **Bubble slide** for the same colour from the right to the left, clockwise. -/
theorem cw_slide_self_right [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ₀ : Q i i = 0) :
    whisk k [(1, i)] [] (bubbleCW k α lam i n) -
        (whisk k [] [(1, i)] (bubbleCW k α (lam + α i) i (n + 2)) -
          2 • (dotOn k α lam i * whisk k [] [(1, i)] (bubbleCW k α (lam + α i) i (n + 1))) +
          dotOn k α lam i ^ 2 * whisk k [] [(1, i)] (bubbleCW k α (lam + α i) i n)) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, i)] [(1, i)] := by
  have hl : ∀ n, whisk k [] [(1, i)] (bubbleCW k α (lam + α i) i n) ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i)] [(1, i)] := fun n =>
    whisk_left_mem_cells (bubbleCW_mem_cells _ i n)
  have hd := gen_dot_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) lam [] i []
  refine mem_ideal_of_rep (sub_mem (whisk_right_mem_cells (bubbleCW_mem_cells _ i n))
    (add_mem (sub_mem (hl _) (nsmul_mem (mul_mem_cells hd (hl _)) _))
      (mul_mem_cells (pow_mem_cells hd _) (hl _)))) fun f => ?_
  simp only [map_sub, map_add, map_nsmul, map_mul, map_pow, rep_cwLeft, rep_cwRight, rep_dotOn,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
  exact sub_eq_zero.2 (ZbubCW_right_eq hQ₀ lam [] [] n f)

/-- **Bubble slide** for the same colour from the left to the right, counterclockwise. -/
theorem ccw_slide_self_left [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ₀ : Q i i = 0) :
    whisk k [] [(1, i)] (bubbleCCW k α (lam + α i) i n) -
        (whisk k [(1, i)] [] (bubbleCCW k α lam i (n + 2)) -
          2 • (dotOn k α lam i * whisk k [(1, i)] [] (bubbleCCW k α lam i (n + 1))) +
          dotOn k α lam i ^ 2 * whisk k [(1, i)] [] (bubbleCCW k α lam i n)) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, i)] [(1, i)] := by
  have hl : ∀ n, whisk k [(1, i)] [] (bubbleCCW k α lam i n) ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i)] [(1, i)] := fun n =>
    whisk_right_mem_cells (bubbleCCW_mem_cells _ i n)
  have hd := gen_dot_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) lam [] i []
  refine mem_ideal_of_rep (sub_mem (whisk_left_mem_cells (bubbleCCW_mem_cells _ i n))
    (add_mem (sub_mem (hl _) (nsmul_mem (mul_mem_cells hd (hl _)) _))
      (mul_mem_cells (pow_mem_cells hd _) (hl _)))) fun f => ?_
  simp only [map_sub, map_add, map_nsmul, map_mul, map_pow, rep_ccwLeft, rep_ccwRight, rep_dotOn,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
  exact sub_eq_zero.2 (ZbubCCW_left_eq hQ₀ lam [] [] n f)

open Finset in
/-- If `L n = a x (R n) + b R (n + 1)` with a unit `b` and `R d = 0`, then `R (d + 1 + e)` is the
sum of the `b⁻¹ (-b⁻¹ a)^g x^g (L (d + e - g))`. -/
theorem eq_sum_of_linear_recursion {M : Type*} [AddCommGroup M] [Module k M] {x : Module.End k M}
    {L R : ℕ → M} {a : k} {b : kˣ} {d : ℕ} (hL : ∀ n, L n = a • x (R n) + b.1 • R (n + 1))
    (h0 : R d = 0) (e : ℕ) :
    R (d + 1 + e) =
      ∑ g ∈ range (e + 1), ((b⁻¹ : kˣ).1 * (-(b⁻¹ : kˣ).1 * a) ^ g) • (x ^ g) (L (d + e - g)) := by
  have hR : ∀ n, R (n + 1) = (b⁻¹ : kˣ).1 • L n + (-(b⁻¹ : kˣ).1 * a) • x (R n) := fun n => by
    rw [hL, smul_add, smul_smul, smul_smul, Units.inv_mul, one_smul, neg_mul, neg_smul]
    abel
  induction e with
  | zero => simp [hR, h0]
  | succ e ih =>
    rw [show d + 1 + (e + 1) = d + 1 + e + 1 by omega, hR, ih, sum_range_succ' _ (e + 1), map_sum,
      smul_sum, add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun g _ => ?_) ?_
    · rw [map_smul, smul_smul, ← Module.End.mul_apply, ← pow_succ',
        show d + (e + 1) - (g + 1) = d + e - g by omega]
      congr 1
      ring
    · simp [show d + 1 + e = d + (e + 1) by omega]

/-- A clockwise bubble slides through a strand of a colour with `Q_ji = a u + b v` from the right to
the left, where all the bubbles are real. -/
theorem cw_slide_linear_right [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (hij : i ≠ j)
    {b : kˣ} {d : ℕ}
    (hp : Q j i = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b.1 * MvPolynomial.X 1)
    (hd : (d : ℤ) < h i lam - 1) (e : ℕ) :
    whisk k [(1, j)] [] (bubbleCW k α lam i (d + 1 + e)) - ∑ g ∈ Finset.range (e + 1),
        ((b⁻¹ : kˣ).1 * (-(b⁻¹ : kˣ).1 * a) ^ g) • (dotOn k α lam j ^ g *
          whisk k [] [(1, j)] (bubbleCW k α (lam + α j) i (d + e - g))) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, j)] [(1, j)] := by
  refine mem_ideal_of_rep (sub_mem (whisk_right_mem_cells (bubbleCW_mem_cells _ i _))
    (sum_smul_mem_cells _ _ _ fun m => mul_mem_cells
      (pow_mem_cells (gen_dot_mem_cells lam [] j []) _)
      (whisk_left_mem_cells (bubbleCW_mem_cells _ i _)))) fun f => ?_
  simp only [map_sub, map_sum, map_smul, map_mul, map_pow, rep_cwLeft, rep_cwRight, rep_dotOn,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
  refine sub_eq_zero.2 (eq_sum_of_linear_recursion (x := Zdot lam [] j [])
    (L := fun n => ZbubCW lam [] i n [(1, j)] f) (R := fun n => ZbubCW lam [(1, j)] i n [] f)
    (fun n => ?_) ?_ e)
  · have := ZbubCW_slide hQ lam [] hij n [] f
    rw [sum_linear hp] at this
    simpa using this
  · exact ZbubCW_of_lt lam _ i _ hd f

/-- A counterclockwise bubble slides through a strand of a colour with `Q_ij = b u + a v` from the
left to the right, where all the bubbles are real. -/
theorem ccw_slide_linear_left [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (hij : i ≠ j)
    {b : kˣ} {d : ℕ}
    (hp : Q i j = MvPolynomial.C b.1 * MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1)
    (hd : (d : ℤ) < -h i (lam + α j) - 1) (e : ℕ) :
    whisk k [] [(1, j)] (bubbleCCW k α (lam + α j) i (d + 1 + e)) - ∑ g ∈ Finset.range (e + 1),
        ((b⁻¹ : kˣ).1 * (-(b⁻¹ : kˣ).1 * a) ^ g) • (dotOn k α lam j ^ g *
          whisk k [(1, j)] [] (bubbleCCW k α lam i (d + e - g))) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        [(1, j)] [(1, j)] := by
  refine mem_ideal_of_rep (sub_mem (whisk_left_mem_cells (bubbleCCW_mem_cells _ i _))
    (sum_smul_mem_cells _ _ _ fun m => mul_mem_cells
      (pow_mem_cells (gen_dot_mem_cells lam [] j []) _)
      (whisk_right_mem_cells (bubbleCCW_mem_cells _ i _)))) fun f => ?_
  simp only [map_sub, map_sum, map_smul, map_mul, map_pow, rep_ccwLeft, rep_ccwRight, rep_dotOn,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
  refine sub_eq_zero.2 (eq_sum_of_linear_recursion (x := Zdot lam [] j [])
    (L := fun n => ZbubCCW lam [(1, j)] i n [] f) (R := fun n => ZbubCCW lam [] i n [(1, j)] f)
    (fun n => ?_) ?_ e)
  · have := ZbubCCW_slide hQ lam [] hij n [] f
    rw [sum_linear hp] at this
    rw [add_comm, ← swU_bubCCW_dot_0]
    simpa using this
  · exact ZbubCCW_of_lt lam _ i _ (by rwa [wordAct_E]) f

end Slides

end FurtherTheory.BubbleSlides

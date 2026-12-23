/-
One more strand next to a divided power in Rouquier's category of quiver Hecke algebras.
-/
import Canon.Lemmas.KacMoody.HalfDecategorificationFactorial

/-!
# The product of a divided power with `E_s`

In a ring with the relations of the nilHecke ring on at least `n + 1` strands, the idempotent
of the staircase and the longest word on the first `n` strands is the sum of `n + 1` orthogonal
idempotents that factor through the one on the first `n + 1` strands
(`KLRAlgebra.IsNilHecke.exists_factor_succ`). Hence
`[E_s] [E_s^{(n)}] = [E_s^{(n)}] [E_s] = (n + 1) [E_s^{(n + 1)}]` in `B_i^{≤1}`
(`KacMoody.B.K0.divClass_mul_of_E`).
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KLRAlgebra

variable {A : Type*} [Ring A] {X T : ℕ → A}

/-- With `S m` the staircase and `L m` the longest word on the first `m` strands, the idempotent
`S n * L n` is a sum of `n + 1` products `i r * p r` with `p r * i r' = δ_rr' S (n+1) * L (n+1)`
and `S (n+1) * L (n+1) * p r = p r`. -/
theorem IsNilHecke.exists_factor_succ {N n : ℕ} (h : IsNilHecke X T N) (hn : n + 1 ≤ N) :
    ∃ p i : Fin (n + 1) → A,
      (∀ r r', p r * i r' =
        if r = r' then nilStair X (n + 1) * nilLong T (n + 1) else 0) ∧
      (∀ r, nilStair X (n + 1) * nilLong T (n + 1) * p r = p r) ∧
      ∑ r, i r * p r = nilStair X n * nilLong T n := by
  have eL : nilLong T (n + 1) = nilCycUp T n * nilLong T n := h.nilLong_succ_eq_nilCycUp_mul hn
  have hLSL : ∀ m, m ≤ N → nilLong T m * nilStair X m * nilLong T m = nilLong T m := fun m hm =>
    h.mul_nilStair_mul_nilLong hm (nilLong T m) fun a ha => h.nilLong_mul_cross ha hm
  have hLSL₁ := hLSL (n + 1) hn
  refine ⟨fun r => nilStair X (n + 1) * nilLong T (n + 1) * nilElemCo X n r,
    fun r => ((-1 : ℤ) ^ (r : ℕ)) • (nilStair X n * X n ^ (r : ℕ) * nilLong T (n + 1)),
    fun r r' => ?_, fun r => ?_, ?_⟩
  · have hEL : nilLong T n * nilElemCo X n r = nilElemCo X n r * nilLong T n :=
      nilLong_mul_comm T fun a ha => h.cross_mul_nilElemCo ha (by omega) r
    have hXL := h.nilLong_mul_dot_pow_comm (m := n) (b := n) le_rfl (by omega) r'
    have hEX : nilElemCo X n r * X n ^ (r' : ℕ) = X n ^ (r' : ℕ) * nilElemCo X n r :=
      ((show Commute (X n) (nilElemCo X n r) from
        h.dot_mul_nilElemCo (by omega) (by omega) r).pow_left r').eq.symm
    have key : nilLong T (n + 1) * nilElemCo X n r * nilStair X n * X n ^ (r' : ℕ) *
        nilLong T (n + 1) =
          nilLong T (n + 1) * X n ^ (r' : ℕ) * nilElemCo X n r * nilCyc T n := by
      calc nilLong T (n + 1) * nilElemCo X n r * nilStair X n * X n ^ (r' : ℕ) *
            nilLong T (n + 1)
          = nilCycUp T n * (nilLong T n * nilElemCo X n r) * nilStair X n *
            (X n ^ (r' : ℕ) * nilLong T n) * nilCyc T n := by
            conv_lhs => enter [2]; rw [nilLong_succ]
            rw [eL]; simp only [mul_assoc]
        _ = nilCycUp T n * nilElemCo X n r * (nilLong T n * nilStair X n * nilLong T n) *
            X n ^ (r' : ℕ) * nilCyc T n := by rw [hEL, ← hXL]; simp only [mul_assoc]
        _ = nilCycUp T n * (nilElemCo X n r * nilLong T n) * X n ^ (r' : ℕ) * nilCyc T n := by
            rw [hLSL n (by omega)]; simp only [mul_assoc]
        _ = nilCycUp T n * nilLong T n * (nilElemCo X n r * X n ^ (r' : ℕ)) * nilCyc T n := by
            rw [← hEL]; simp only [mul_assoc]
        _ = _ := by rw [← eL, hEX]; simp only [mul_assoc]
    have e1 : nilStair X (n + 1) * nilLong T (n + 1) * nilElemCo X n r *
        (((-1 : ℤ) ^ (r' : ℕ)) • (nilStair X n * X n ^ (r' : ℕ) * nilLong T (n + 1))) =
        nilStair X (n + 1) * (((-1 : ℤ) ^ (r' : ℕ)) • (nilLong T (n + 1) * nilElemCo X n r *
          nilStair X n * X n ^ (r' : ℕ) * nilLong T (n + 1))) := by
      simp only [mul_smul_comm, mul_assoc]
    rw [e1, key, h.nilLong_mul_pow_mul_nilElemCo_mul_nilCyc hn r (Nat.lt_succ_iff.1 r'.2)]
    by_cases hr : r = r'
    · subst hr
      rw [if_pos rfl, if_pos rfl, ← mul_smul, ← pow_add, ← two_mul, pow_mul]
      simp
    · rw [if_neg fun e => hr (Fin.ext e), if_neg hr, smul_zero, mul_zero]
  · calc nilStair X (n + 1) * nilLong T (n + 1) *
          (nilStair X (n + 1) * nilLong T (n + 1) * nilElemCo X n r)
        = nilStair X (n + 1) * (nilLong T (n + 1) * nilStair X (n + 1) * nilLong T (n + 1)) *
          nilElemCo X n r := by simp only [mul_assoc]
      _ = _ := by rw [hLSL₁]
  · have h3 := h.sum_pow_mul_nilLong_mul_nilElemCo hn
    rw [← Fin.sum_univ_eq_sum_range (fun s => ((-1 : ℤ) ^ s) •
      (X n ^ s * nilLong T (n + 1) * nilElemCo X n s)) (n + 1)] at h3
    rw [← h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    calc nilStair X n * X n ^ (r : ℕ) * nilLong T (n + 1) *
          (nilStair X (n + 1) * nilLong T (n + 1) * nilElemCo X n r)
        = nilStair X n * X n ^ (r : ℕ) *
          (nilLong T (n + 1) * nilStair X (n + 1) * nilLong T (n + 1)) * nilElemCo X n r := by
          simp only [mul_assoc]
      _ = _ := by rw [hLSL₁]; simp only [mul_assoc]

end KLRAlgebra

namespace KacMoody

section Split

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]

/-- If 2-morphisms `η i : f ⟶ g` and `θ i : g ⟶ f`, for `i` in a finite type, satisfy
`θ i ≫ η j = δ_ij e₀`, `e₀ ≫ θ i = θ i` and `∑ i, η i ≫ θ i = e`, then the class of the image of
the idempotent `e` on `f` is the sum over `i` of the class of the image of `e₀` on `g`. -/
theorem classOfIdem_eq_sum_of_factor {a b : B} {f g : a ⟶ b} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {e : f ⟶ f} (he : e ≫ e = e) {e₀ : g ⟶ g} (he₀ : e₀ ≫ e₀ = e₀)
    (η : ι → (f ⟶ g)) (θ : ι → (g ⟶ f)) (h₁ : ∀ i j, θ i ≫ η j = if i = j then e₀ else 0)
    (h₀ : ∀ i, e₀ ≫ θ i = θ i) (h₂ : ∑ i, η i ≫ θ i = e) :
    SplitGrothendieck.classOfIdem f e he = ∑ _i : ι, SplitGrothendieck.classOfIdem g e₀ he₀ := by
  have hp : ∀ i j, (η i ≫ θ i) ≫ η j ≫ θ j = if i = j then η i ≫ θ i else 0 := by
    intro i j
    rw [Category.assoc, ← Category.assoc (θ i), h₁]
    split_ifs with hij
    · subst hij
      rw [h₀]
    · rw [Limits.zero_comp, Limits.comp_zero]
  have hidem : ∀ i, (η i ≫ θ i) ≫ η i ≫ θ i = η i ≫ θ i := fun i => (hp i i).trans (if_pos rfl)
  have hs : (∑ i, η i ≫ θ i) ≫ ∑ i, η i ≫ θ i = ∑ i, η i ≫ θ i := by rw [h₂, he]
  refine ((SplitGrothendieck.classOfIdem_congr f h₂ hs he).symm.trans
    (classOfIdem_sum f (fun i => η i ≫ θ i) hidem
      (fun i j hij => (hp i j).trans (if_neg hij)) Finset.univ hs)).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    SplitGrothendieck.classOfIdem_eq_of_factor _ _ (η i) (θ i) rfl ((h₁ i i).trans (if_pos rfl))

end Split

namespace B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- In the classes of the dots and crossings on `n + 1` strands of colour `s`, the idempotent
`b_n` with one more strand on the right is the staircase times the longest word on the first
`n` strands. -/
theorem nilStair_mul_nilLong_cls_succ (s : I) (n : ℕ) :
    KLRAlgebra.nilStair (fun a => cls (fun _ x y => halfRel k Q x y)
        (List.replicate (n + 1) s) (oneDot k s a (n + 1 - 1 - a))) n *
      KLRAlgebra.nilLong (fun a => cls (fun _ x y => halfRel k Q x y)
        (List.replicate (n + 1) s) (oneCross k s a (n + 1 - 2 - a))) n =
      cls (fun _ x y => halfRel k Q x y) (List.replicate (n + 1) s)
        (whisk k [] [s] (halfStair k s n * halfLong k s n)) := by
  have hrep : ∀ c, List.replicate c s ++ [s] = List.replicate (c + 1) s := fun c =>
    List.replicate_succ'.symm
  have hdot : ∀ a, a < n → whisk k [] [s] (halfDot k (List.replicate a s) s
      (List.replicate (n - 1 - a) s)) = oneDot k s a (n + 1 - 1 - a) := by
    intro a ha
    rw [oneDot, halfDot, halfDot, whisk, FreeAlgebra.lift_ι_apply]
    simp only [List.nil_append, hrep]
    rw [show n - 1 - a + 1 = n + 1 - 1 - a by omega]
  have hcross : ∀ j, j < n → ∀ r, r < j →
      whisk k [] [s] (halfCross k (List.replicate (j - 1 - r) s) s s
        (List.replicate (n - 1 - (j - r)) s)) =
        oneCross k s (j - 1 - r) (n + 1 - 2 - (j - 1 - r)) := by
    intro j hj r hr
    rw [oneCross, halfCross, halfCross, whisk, FreeAlgebra.lift_ι_apply]
    simp only [List.nil_append, hrep]
    rw [show n - 1 - (j - r) + 1 = n + 1 - 2 - (j - 1 - r) by omega]
  have hS : whisk k [] [s] (halfStair k s n) =
      ((List.range n).map fun a => oneDot k s a (n + 1 - 1 - a) ^ (n - 1 - a)).prod := by
    rw [halfStair, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
    rw [Function.comp_apply, map_pow, hdot a (List.mem_range.1 ha)]
  have hL : whisk k [] [s] (halfLong k s n) = ((List.range n).map fun j =>
      ((List.range j).map fun r =>
        oneCross k s (j - 1 - r) (n + 1 - 2 - (j - 1 - r))).prod).prod := by
    rw [halfLong, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    rw [Function.comp_apply, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun r hr =>
      hcross j (List.mem_range.1 hj) r (List.mem_range.1 hr))
  have mS : ∀ x ∈ (List.range n).map fun a => oneDot k s a (n + 1 - 1 - a) ^ (n - 1 - a),
      x ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
        HalfGen.cod () (List.replicate (n + 1) s) (List.replicate (n + 1) s) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact pow_mem_cells (oneDot_mem_cells s (by have := List.mem_range.1 ha; omega)) _
  have mC : ∀ j ∈ List.range n, ∀ x ∈ (List.range j).map fun r =>
      oneCross k s (j - 1 - r) (n + 1 - 2 - (j - 1 - r)),
      x ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
        HalfGen.cod () (List.replicate (n + 1) s) (List.replicate (n + 1) s) := by
    intro j hj x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact oneCross_mem_cells s (by
      have := List.mem_range.1 hr; have := List.mem_range.1 hj; omega)
  have mL : ∀ x ∈ (List.range n).map fun j => ((List.range j).map fun r =>
      oneCross k s (j - 1 - r) (n + 1 - 2 - (j - 1 - r))).prod,
      x ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
        HalfGen.cod () (List.replicate (n + 1) s) (List.replicate (n + 1) s) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact halfProd_mem_cells _ (mC j hj)
  rw [map_mul, hS, hL, cls_mul (halfProd_mem_cells _ mS) (halfProd_mem_cells _ mL),
    cls_list_prod _ mS, cls_list_prod _ mL, List.map_map, List.map_map,
    KLRAlgebra.nilStair_eq_prod _ (n + 1)
      (isNilHecke_cls (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) s
        (n + 1)).dot_comm n (Nat.le_succ n), KLRAlgebra.nilLong_eq_prod]
  refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun a ha => ?_))
    (congrArg List.prod (List.map_congr_left fun j hj => ?_))
  · exact (cls_pow (oneDot_mem_cells s (by have := List.mem_range.1 ha; omega)) _).symm
  · rw [Function.comp_apply, cls_list_prod _ (mC j hj), List.map_map, KLRAlgebra.nilCyc_eq_prod]
    rfl

/-- The class of an idempotent given by a combination of diagrams depends only on the word and
the combination. -/
theorem classOfIdem_cell_of_eq {x y : List I} (h : x = y) (m : PreCell k I (HalfGen I))
    (hf : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x x)
    (hg : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () y y)
    (e : word k Q x ⟶ word k Q x) (e' : word k Q y ⟶ word k Q y)
    (hx : e = cell (halfWord x) (halfWord x) m hf) (hy : e' = cell (halfWord y) (halfWord y) m hg)
    (he : e ≫ e = e) (he' : e' ≫ e' = e') :
    SplitGrothendieck.classOfIdem (word k Q x) e he =
      SplitGrothendieck.classOfIdem (word k Q y) e' he' := by
  subst h
  exact SplitGrothendieck.classOfIdem_congr _ (hx.trans hy.symm) _ _

/-- In `B_i^{≤1}` the product of the class of the divided power `E_s^{(n)}` with that of `E_s`
is `n + 1` times the class of `E_s^{(n + 1)}`. -/
theorem K0.divClass_mul_of_E (s : I) (n : ℕ) :
    divClass k Q s n * K0.of k Q (E k Q s) = (n + 1) • divClass k Q s (n + 1) := by
  have hH := isNilHecke_cls (R := fun _ x y => halfRel k Q x y) (fun _ _ => subset_rfl) s (n + 1)
  obtain ⟨p, i, h₁, h₀, h₂⟩ := hH.exists_factor_succ (n := n) le_rfl
  rw [nilStair_mul_nilLong_cls k Q s (n + 1)] at h₁ h₀
  rw [nilStair_mul_nilLong_cls_succ k Q s n] at h₂
  have hm : whisk k [] [s] (halfStair k s n * halfLong k s n) ∈
      cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod ()
        (List.replicate (n + 1) s) (List.replicate (n + 1) s) :=
    Hom₂.whisk_mem_cells_of_eq [] [s] rfl List.replicate_succ'.symm List.replicate_succ'.symm
      (mul_mem_cells (halfStair_mem_cells s n) (halfLong_mem_cells s n))
  rw [cls_of_mem hm] at h₂
  have h4 := hH.stair_mul_long_mul_self (Nat.le_succ n)
  rw [nilStair_mul_nilLong_cls_succ k Q s n, cls_of_mem hm] at h4
  have he := MulOpposite.op_injective h4
  have hsum : SplitGrothendieck.classOfIdem (power k Q s (n + 1)) _ he =
      (n + 1) • divClass k Q s (n + 1) := by
    refine (classOfIdem_eq_sum_of_factor he (divIdem_comp_divIdem k Q s (n + 1))
      (fun r => (i r).unop) (fun r => (p r).unop) (fun r r' => ?_) (fun r => ?_) ?_).trans ?_
    · refine (congrArg MulOpposite.unop (h₁ r r')).trans ?_
      by_cases hr : r = r'
      · exact (congrArg MulOpposite.unop (if_pos hr)).trans (if_pos hr).symm
      · exact (congrArg MulOpposite.unop (if_neg hr)).trans (if_neg hr).symm
    · exact congrArg MulOpposite.unop (h₀ r)
    · have h := congrArg MulOpposite.unop h₂
      rw [Finset.unop_sum] at h
      exact h
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rfl
  have hm' : whisk k [] [s] (halfStair k s n * halfLong k s n) ∈
      cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod ()
        (List.replicate n s ++ [s]) (List.replicate n s ++ [s]) :=
    Hom₂.whisk_mem_cells_of_eq [] [s] rfl rfl rfl
      (mul_mem_cells (halfStair_mem_cells s n) (halfLong_mem_cells s n))
  have h5 := SplitGrothendieck.classOfIdem_comp (E k Q s) (𝟙 _) (Category.id_comp _)
    (power k Q s n) (divIdem k Q s n) (divIdem_comp_divIdem k Q s n)
  refine (h5.trans ?_).trans hsum
  refine classOfIdem_cell_of_eq k Q List.replicate_succ'.symm _ hm' hm _ _ ?_ rfl _ _
  rw [id_whiskerRight, Category.id_comp]
  rfl

end B

end KacMoody

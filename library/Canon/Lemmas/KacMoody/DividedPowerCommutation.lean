/-
The commutation formula for the divided powers in the split Grothendieck category of Rouquier's
2-category, without grading.
-/
import Canon.Lemmas.Bicategory.ForgetShifts
import Canon.Lemmas.KacMoody.DividedPowerAtOne
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.GrothendieckFreeRouquier
import Canon.Lemmas.KacMoody.SameColourRouquier

/-!
# Lemma 4.14 of Rouquier without grading

With its grading, the morphism groups of the split Grothendieck category of Rouquier's 2-category
`A` over a field are free over `ℤ[T;T⁻¹]`, so they have no torsion modulo `T - 1`, and the
relations `[E_i]^n = [n]_i ! [E_i^(n)]`, `[E_i F_j] = [F_j E_i]` and
`[E_i F_i 1_λ] = [F_i E_i 1_λ] + [⟨h_i, λ⟩]_i` give the commutation of the divided powers modulo
`T - 1`. Forgetting the shifts gives it for `KacMoody.A.divClass`, with no factorial multiple.

* `KacMoody.A.divClass_divPow_commutation`: for `r = m - n + ε ⟨h_i, λ⟩`,
  `[E_{εi}^(m) E_{-εi}^(n) 1_λ] = ∑ a, choose r a [E_{-εi}^(n-a) E_{εi}^(m-a) 1_λ]`.
* `KacMoody.A.divClass_divPow_commute`: `[E_i^(m) F_j^(n) 1_λ] = [F_j^(n) E_i^(m) 1_λ]` for
  `i ≠ j`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory QuantumGroup LaurentPolynomial

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- Moving `a` raising and `a` lowering letters out keeps the weight. -/
theorem wtDiv_swap_sub (α : I → X) (e : ℤˣ) (i : I) (m n : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, m), (-e, i, n)] = mu) (a : Fin (min m n + 1)) :
    lam + Udot.wtDiv α [(-e, i, n - (a : ℕ)), (e, i, m - (a : ℕ))] = mu := by
  have ha : (a : ℕ) ≤ m ∧ (a : ℕ) ≤ n := by
    have := a.isLt
    omega
  rw [← hw]
  simp only [Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ← add_smul]
  congr 2
  push_cast [Nat.cast_sub ha.1, Nat.cast_sub ha.2]
  ring

/-- A family of degrees with generating function `∏ j < n, (1 + ⋯ + q ^ j)` has `n!` members. -/
theorem card_eq_factorial (n : ℕ) {ι : Type} [Fintype ι] (d : ι → ℕ)
    (hd : ∑ j, (1 : ℕ) ^ d j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), 1 ^ s) :
    Fintype.card ι = n.factorial := by
  simpa [Finset.prod_range_add_one_eq_factorial] using hd

/-- Modulo `T - 1`, a 1-morphism that is the sum of `n!` shifted images of one idempotent has
`n!` times the class of that image. -/
theorem mkQ_eq_factorial_smul {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} {f g : a ⟶ b} {e : g ⟶ g} {he : e ≫ e = e}
    {hd : e ∈ Grading.deg g g 0} {t : ℤ} (n : ℕ)
    {x y : (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b)}
    (hx : x = SplitGrothendieck.classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
      (Shifted.Hom.mk f 0))
    (hy : y = SplitGrothendieck.classOfShiftedIdem g t e he hd) (hfg : f = g)
    (h : ∃ (ι : Type) (_ : Fintype ι) (s : ι → ℤ), Fintype.card ι = n.factorial ∧
      SplitGrothendieck.classOfShiftedIdem g 0 (𝟙 _) (Category.id_comp _) (Grading.id_mem _) =
        ∑ j, SplitGrothendieck.classOfShiftedIdem g (s j) e he hd) :
    (kerAtOne _).mkQ x = (n.factorial : ℤ) • (kerAtOne _).mkQ y := by
  subst hfg hx hy
  obtain ⟨ι, _, s, hcard, hs⟩ := h
  refine (congrArg _ hs).trans ?_
  rw [map_sum, Finset.sum_congr rfl fun j _ =>
      SplitGrothendieck.mkQ_classOfShiftedIdem_eq f (s j) t e he hd,
    Finset.sum_const, Finset.card_univ, hcard, natCast_zsmul]

/-- Retracts that decompose `f` into `g` and copies of the identity 1-morphism give, modulo
`T - 1`, the relation `[f] = [g] + (number of copies) • 1`. -/
theorem mkQ_classOf_eq_add_card {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a : B} (f g : a ⟶ a) {u : a ⟶ a} (hu : u = 𝟙 a) {d : ℕ} (r : Fin d → ℤ)
    (σ : f ⟶ g) (ψ : g ⟶ f) (p : Fin d → (f ⟶ u)) (q : Fin d → (u ⟶ f))
    (hσ : σ ∈ Grading.deg f g 0) (hψ : ψ ∈ Grading.deg g f 0)
    (hp : ∀ t, p t ∈ Grading.deg f u (-r t)) (hq : ∀ t, q t ∈ Grading.deg u f (r t))
    (h1 : σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f) (h2 : ψ ≫ σ = 𝟙 g)
    (h3 : ∀ t s, q t ≫ p s = if t = s then 𝟙 u else 0) :
    (kerAtOne _).mkQ (SplitGrothendieck.classOf (B := Shifted B) (a := Shifted.mk a)
        (b := Shifted.mk a) (Shifted.Hom.mk f 0)) =
      (kerAtOne _).mkQ (SplitGrothendieck.classOf (B := Shifted B) (a := Shifted.mk a)
        (b := Shifted.mk a) (Shifted.Hom.mk g 0) +
        (d : ℤ) • 𝟙 (SplitGrothendieck.mk (Shifted.mk a))) := by
  subst hu
  rw [SplitGrothendieck.classOf_eq_add_sum_of_retracts f g _ r σ ψ p q hσ hψ hp hq h1 h2 h3,
    map_add, map_add, map_sum, map_zsmul, ← SplitGrothendieck.classOf_id (Shifted.mk a)]
  refine congrArg _ ((Finset.sum_congr rfl fun t _ => ?_).trans
    ((Finset.sum_const _).trans (by rw [Finset.card_univ, Fintype.card_fin, natCast_zsmul])))
  exact SplitGrothendieck.mkQ_classOfShiftedIdem_eq (𝟙 a) (r t) 0
    (𝟙 _) (Category.id_comp _) (Grading.id_mem _)

/-- A relation modulo `T - 1` between classes, carried to equal classes. -/
theorem mkQ_eq_add_of_eq {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    (a : B) {x x' y y' : (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk a)} (hx : x = x') (hy : y = y') {c c' : ℤ} (hc : c = c')
    (h : (kerAtOne _).mkQ x' = (kerAtOne _).mkQ (y' + c' • 𝟙 _)) :
    (kerAtOne _).mkQ x = (kerAtOne _).mkQ (y + c • 𝟙 _) := by
  rw [hx, hy, hc, h]

/-- The relation `x = y + c` modulo `T - 1`, solved for `y`. -/
theorem mkQ_eq_sub_of_eq_add {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] (a : B) {x y : (SplitGrothendieck.mk (Shifted.mk a) :
      SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk (Shifted.mk a)} {c : ℤ}
    (h : (kerAtOne _).mkQ x = (kerAtOne _).mkQ (y + c • 𝟙 _)) :
    (kerAtOne _).mkQ y = (kerAtOne _).mkQ (x + (-c) • 𝟙 _) := by
  rw [map_add (kerAtOne _).mkQ x, h, ← map_add, neg_smul, add_neg_cancel_right]

namespace A

variable (k : Type w) [Field k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (C : CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- With the grading, the class of a sequence without divided powers is that of its 1-morphism,
with no shift. -/
theorem gradedDivClass_eq_classOf_plain (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1)
    (lam mu : X) (hw : lam + Udot.wtDiv α w = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ w lam mu hw =
      SplitGrothendieck.classOf (Shifted.Hom.mk (A.word k α h Q w lam mu hw) 0 :
        Shifted.Hom (Shifted.mk (A.obj k α h Q lam)) (Shifted.mk (A.obj k α h Q mu))) := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  refine (A.gradedDivClass_eq_classOfShiftedIdem k α h Q C hα hQ0 hQ w lam mu hw).trans ?_
  refine SplitGrothendieck.classOfShiftedIdem_congr (B := A k α h Q) (A.word k α h Q w lam mu hw)
    (divShift_eq_zero_of_le_one C w hw1) ?_ _ _ (Category.id_comp _) (Grading.id_mem _)
  exact divIdem_eq_id_of_le_one w hw1 lam mu hw

/-- Forgetting the shifts sends the graded class to the class without grading. -/
theorem forgetShifts_gradedDivClass (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α w = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    SplitGrothendieck.forgetShifts _ _ (A.gradedDivClass k α h Q C hα hQ0 hQ w lam mu hw) =
      A.divClass k α h Q hQ0 w lam mu hw := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  exact SplitGrothendieck.forgetShifts_classOfShiftedIdem (B := A k α h Q) _ _ _ _ _

/-- Modulo `T - 1`, the `n`-th power of a letter is `n!` times its divided power. -/
theorem mk_gradedDivClass_replicate (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + Udot.wtDiv α (List.replicate n (e, i, 1)) = mu)
    (hw : lam + Udot.wtDiv α [(e, i, n)] = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    (kerAtOne _).mkQ (A.gradedDivClass k α h Q C hα hQ0 hQ (List.replicate n (e, i, 1)) lam mu
        hw') =
      (n.factorial : ℤ) •
        (kerAtOne _).mkQ (A.gradedDivClass k α h Q C hα hQ0 hQ [(e, i, n)] lam mu hw) := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have hRh : ∀ lam x y ρ, ρ ∈ coreRel (Ex := InvGen h) k α Q lam x y ∪ invRel k α h lam x y →
      ρ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        lam x y → ∃ m, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) m :=
    fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (invDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (invRel_homogeneous hα lam x y)
  have hword : A.word k α h Q (List.replicate n (e, i, 1)) lam mu hw' =
      A.word k α h Q [(e, i, n)] lam mu hw := divHom_replicate_eq e i n lam mu hw' hw
  refine mkQ_eq_factorial_smul (B := A k α h Q) n
    (gradedDivClass_eq_classOf_plain k α h Q C hα hQ0 hQ (List.replicate n (e, i, 1))
      (fun a ha => (List.mem_replicate.1 ha).2 ▸ le_rfl) lam mu hw')
    (A.gradedDivClass_eq_classOfShiftedIdem k α h Q C hα hQ0 hQ [(e, i, n)] lam mu hw) hword ?_
  rcases Int.units_eq_one_or e with rfl | rfl
  · obtain ⟨ι, _, d, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single i n lam mu hw Q hR
      hQ0 C (invDeg C h) hα hRh
    exact ⟨ι, inferInstance, _, card_eq_factorial n d (hc ℕ 1), hcl 0⟩
  · obtain ⟨ι, _, d, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single_down i n lam mu hw
      Q hR hQ0 C (invDeg C h) hα hRh
    exact ⟨ι, inferInstance, _, card_eq_factorial n d (hc ℕ 1), hcl 0⟩

/-- For `i ≠ j`, the classes of `E_i F_j 1_λ` and `F_j E_i 1_λ` are equal: the sideways crossing
has degree zero and is invertible. -/
theorem gradedDivClass_E_F_eq_F_E_of_ne (i j : I) (hij : i ≠ j) (lam nu : X)
    (h1 : lam + Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu)
    (h2 : lam + Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1), (-1, j, 1)] lam nu h1 =
      A.gradedDivClass k α h Q C hα hQ0 hQ [(-1, j, 1), (1, i, 1)] lam nu h2 := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  rw [gradedDivClass_eq_classOf_plain k α h Q C hα hQ0 hQ _ (by simp) lam nu h1,
    gradedDivClass_eq_classOf_plain k α h Q C hα hQ0 hQ _ (by simp) lam nu h2]
  have hsc : sigma (Ex := InvGen h) k α lam i j ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam
        (plainWord [(1, i, 1), (-1, j, 1)]) (plainWord [(-1, j, 1), (1, i, 1)]) := by
    simpa [plainWord] using sigma_mem_cells (k := k) (α := α) (regEx := invReg h)
      (domEx := invDom h) (codEx := invCod h) lam i j
  have hpc : psi k h lam i j ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam
        (plainWord [(-1, j, 1), (1, i, 1)]) (plainWord [(1, i, 1), (-1, j, 1)]) := by
    simpa [plainWord] using psi_mem_cells (k := k) (α := α) h lam i j
  let f := A.word k α h Q [(1, i, 1), (-1, j, 1)] lam nu h1
  let g := A.word k α h Q [(-1, j, 1), (1, i, 1)] lam nu h2
  let σ : f ⟶ g := cell f g (sigma k α lam i j) hsc
  let ψ : g ⟶ f := cell g f (psi k h lam i j) hpc
  have hσψ : σ ≫ ψ = 𝟙 f := by
    have hmem : sigma k α lam i j * psi k h lam i j - 1 ∈
        invRel k α h lam [(1, i), (-1, j)] [(1, i), (-1, j)] :=
      Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩
    show cell f f (sigma k α lam i j * psi k h lam i j) (mul_mem_cells hsc hpc) =
      cell f f 1 (one_mem_cells _ _)
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      (Set.mem_union_right _ hmem) (invRel_subset_cells h _ _ _ hmem))
  have hψσ : ψ ≫ σ = 𝟙 g := by
    have hmem : psi k h lam i j * sigma k α lam i j - 1 ∈
        invRel k α h lam [(-1, j), (1, i)] [(-1, j), (1, i)] :=
      Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)
    show cell g g (psi k h lam i j * sigma k α lam i j) (mul_mem_cells hpc hsc) =
      cell g g 1 (one_mem_cells _ _)
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      (Set.mem_union_right _ hmem) (invRel_subset_cells h _ _ _ hmem))
  have hσ : σ ∈ Grading.deg f g 0 :=
    mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (invDeg C h) hα lam i j)
  have hψ : ψ ∈ Grading.deg g f 0 :=
    mk_mem_grading_deg _ _ _ (psi_mem_homogeneousPart lam i j)
  exact SplitGrothendieck.classOf_eq_of_iso (B := Shifted (A k α h Q))
    ⟨(⟨σ, Grading.mem_of_eq (sub_self _).symm hσ⟩ :
        (Shifted.Hom.mk f 0 : Shifted.Hom (Shifted.mk (A.obj k α h Q lam))
          (Shifted.mk (A.obj k α h Q nu))) ⟶ Shifted.Hom.mk g 0),
      ⟨ψ, Grading.mem_of_eq (sub_self _).symm hψ⟩, Subtype.ext hσψ, Subtype.ext hψσ⟩

/-- Modulo `T - 1`, `[E_i F_i 1_λ] = [F_i E_i 1_λ] + ⟨h_i, λ⟩ [1_λ]` at every weight. -/
theorem mk_gradedDivClass_E_F (i : I) (lam : X)
    (h1 : lam + Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam) :
    letI := A.grading k α h Q C hα hQ0 hQ
    (kerAtOne _).mkQ (A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1) =
      (kerAtOne _).mkQ (A.gradedDivClass k α h Q C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 +
        h i lam • 𝟙 _) := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have h0 : lam + Udot.wtDiv α [] = lam := by simp [Udot.wtDiv]
  have hEF := gradedDivClass_eq_classOf_plain k α h Q C hα hQ0 hQ [(1, i, 1), (-1, i, 1)]
    (by simp) lam lam h1
  have hFE := gradedDivClass_eq_classOf_plain k α h Q C hα hQ0 hQ [(-1, i, 1), (1, i, 1)]
    (by simp) lam lam h2
  obtain ⟨d, hd | hd⟩ := Int.eq_nat_or_neg (h i lam)
  · obtain ⟨σ, ψ, p, q, ⟨r1, r2, r3⟩, hdeg⟩ :=
      A.exists_retracts_E_F k α h Q i lam d hd h1 h2 h0
    obtain ⟨d1, d2, d3, d4⟩ := hdeg C hα hQ0 hQ
    exact mkQ_eq_add_of_eq (A.obj k α h Q lam) hEF hFE hd
      (mkQ_classOf_eq_add_card _ _ rfl _ σ ψ p q d1 d2 d3 d4 r1 r2 r3)
  · obtain ⟨σ, ψ, p, q, ⟨r1, r2, r3⟩, hdeg⟩ :=
      A.exists_retracts_F_E k α h Q i lam d hd h2 h1 h0
    obtain ⟨d1, d2, d3, d4⟩ := hdeg C hα hQ0 hQ
    exact mkQ_eq_add_of_eq (A.obj k α h Q lam) hEF hFE hd
      (mkQ_eq_sub_of_eq_add (A.obj k α h Q lam)
        (mkQ_classOf_eq_add_card _ _ rfl _ σ ψ p q d1 d2 d3 d4 r1 r2 r3))

section

variable (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (hunit : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

include c hα hQ hQsymm hunit

/-- The graded classes of products of divided powers satisfy, modulo `T - 1`, the relations of
the enveloping algebra, and the morphism groups have no torsion modulo `T - 1`. -/
theorem isDividedPowerClasses_gradedDivClass :
    letI := A.grading k α h Q C hα hQ0 hQ
    AtOne.IsDividedPowerClasses α h
      (P := fun x : X => SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q x)))
      (fun w lam mu hw => A.gradedDivClass k α h Q C hα hQ0 hQ w lam mu hw) := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  refine
    { nil := fun lam hw => ?_
      append := fun w w' lam mu nu hw' hw h' => ?_
      power := fun e i n lam mu hw' hw => mk_gradedDivClass_replicate k α h Q C hα hQ0 hQ e i n
        lam mu hw' hw
      commute_one := fun i j hij lam mu h1 h2 => congrArg Submodule.Quotient.mk
        (gradedDivClass_E_F_eq_F_E_of_ne k α h Q C hα hQ0 hQ i j hij lam mu h1 h2)
      commutator := fun i lam h1 h2 => mk_gradedDivClass_E_F k α h Q C hα hQ0 hQ i lam h1 h2
      torsionFree := fun lam mu => ?_ }
  · exact (gradedDivClass_eq_classOf_plain k α h Q C hα hQ0 hQ [] (by simp) lam lam hw).trans
      (SplitGrothendieck.classOf_id (Shifted.mk (A.obj k α h Q lam)))
  · show A.gradedDivClass k α h Q C hα hQ0 hQ (w ++ w') lam nu h' = _
    simp only [A.gradedDivClass_eq_classOfShiftedIdem k α h Q C hα hQ0 hQ]
    exact SplitGrothendieck.classOfShiftedIdem_eq_comp_of_eqToHom (B := A k α h Q)
      (divHom_append w w' lam mu nu hw' hw h') (by rw [divShift_append, add_comm])
      (divIdem_append w w' lam mu nu hw' hw h') _ _ _ _ _ _
  · have := A.free_laurent_hom_of_symm c C hα hQ0 hQ hQsymm hunit
      (SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q lam)))
      (SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q mu)))
    exact LaurentPolynomial.isAddTorsionFree_quotient

/-- Rouquier's Lemma 4.14 without grading, for all exponents: with `r = m - n + ε ⟨h_i, λ⟩`,
`[E_{εi}^(m) E_{-εi}^(n) 1_λ] = ∑ a ≤ min m n, choose r a [E_{-εi}^(n-a) E_{εi}^(m-a) 1_λ]`,
where `E_{+i} = E_i`, `E_{-i} = F_i`, and `choose r a` is the binomial coefficient of the
integer `r`. -/
theorem divClass_divPow_commutation (i : I) (e : ℤˣ) (m n : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, m), (-e, i, n)] = mu) :
    A.divClass k α h Q hQ0 [(e, i, m), (-e, i, n)] lam mu hw =
      ∑ a : Fin (min m n + 1), Ring.choose ((m : ℤ) - n + (e : ℤ) * h i lam) (a : ℕ) •
        A.divClass k α h Q hQ0 [(-e, i, n - (a : ℕ)), (e, i, m - (a : ℕ))] lam mu
          (wtDiv_swap_sub α e i m n lam mu hw a) := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have key := (isDividedPowerClasses_gradedDivClass k α h Q C hα hQ0 hQ c hQsymm
    hunit).commutation i (by rw [hα, C.cartan_diag]) e m n lam mu hw
    (wtDiv_swap_sub α e i m n lam mu hw)
  rw [Submodule.Quotient.eq] at key
  have key2 := SplitGrothendieck.forgetShifts_eq_of_sub_mem_range key
  simp only [map_sum, map_zsmul] at key2
  refine (forgetShifts_gradedDivClass k α h Q C hα hQ0 hQ _ lam mu hw).symm.trans
    (key2.trans (Finset.sum_congr rfl fun a _ => ?_))
  exact congrArg _ (forgetShifts_gradedDivClass k α h Q C hα hQ0 hQ _ lam mu _)

/-- For `i ≠ j` the divided powers of `E_i` and `F_j` commute in the classes without grading, for
all exponents: `[E_i^(m) F_j^(n) 1_λ] = [F_j^(n) E_i^(m) 1_λ]`. -/
theorem divClass_divPow_commute (i j : I) (hij : i ≠ j) (m n : ℕ) (lam mu : X)
    (h1 : lam + Udot.wtDiv α [(1, i, m), (-1, j, n)] = mu)
    (h2 : lam + Udot.wtDiv α [(-1, j, n), (1, i, m)] = mu) :
    A.divClass k α h Q hQ0 [(1, i, m), (-1, j, n)] lam mu h1 =
      A.divClass k α h Q hQ0 [(-1, j, n), (1, i, m)] lam mu h2 := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have key := (isDividedPowerClasses_gradedDivClass k α h Q C hα hQ0 hQ c hQsymm
    hunit).commute i j hij m n lam mu h1 h2
  rw [Submodule.Quotient.eq] at key
  have key2 := SplitGrothendieck.forgetShifts_eq_of_sub_mem_range key
  exact (forgetShifts_gradedDivClass k α h Q C hα hQ0 hQ _ lam mu h1).symm.trans
    (key2.trans (forgetShifts_gradedDivClass k α h Q C hα hQ0 hQ _ lam mu h2))

end

end A

end KacMoody

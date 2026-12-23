/-
The decomposition of `E_i F_i 1_λ` and `F_i E_i 1_λ` in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.SameColour

/-!
# `E_i` and `F_i` of the same colour in Rouquier's 2-category

In Rouquier's 2-category `A` the map `ρ_{i,λ}` is inverted by adjoining the entries of its
inverse, so the decomposition of `E_i F_i 1_λ` (for `⟨h_i, λ⟩ ≥ 0`) and of `F_i E_i 1_λ` (for
`⟨h_i, λ⟩ ≤ 0`) is read off from the defining relations.

* `CategoryTheory.Bicategory.SplitGrothendieck.classOf_eq_add_card_nsmul_of_retracts`: a
  1-morphism `f` with a retract `g` and `n` further retracts `u`, orthogonal and adding up to
  the identity, has the class `[g] + n [u]`.
* `KacMoody.A.exists_retracts_E_F`, `KacMoody.A.exists_retracts_F_E`: the 2-morphisms that
  split `E_i F_i 1_λ` into `F_i E_i 1_λ` and `⟨h_i, λ⟩` copies of `1_λ`, and `F_i E_i 1_λ` into
  `E_i F_i 1_λ` and `-⟨h_i, λ⟩` copies of `1_λ`, with their degrees.
-/

universe u v w

open CategoryTheory

namespace CategoryTheory.Bicategory.SplitGrothendieck

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]

/-- If 2-morphisms `σ : f ⟶ g`, `ψ : g ⟶ f` and `p t : f ⟶ u`, `q t : u ⟶ f`, for `t` in a
finite type, satisfy `σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f`, `ψ ≫ σ = 𝟙 g`, `q t ≫ p t = 𝟙 u` and
`q t ≫ p s = 0` for `t ≠ s`, then `f` is the sum of `g` and of as many copies of `u` as there
are indices: `[f] = [g] + n [u]` in the split Grothendieck category. -/
theorem classOf_eq_add_card_nsmul_of_retracts {a b : B} (f g u : a ⟶ b) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : f ⟶ g) (ψ : g ⟶ f) (p : ι → (f ⟶ u)) (q : ι → (u ⟶ f))
    (h1 : σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f) (h2 : ψ ≫ σ = 𝟙 g)
    (h3 : ∀ t s, q t ≫ p s = if t = s then 𝟙 u else 0) :
    classOf f = classOf g + Fintype.card ι • classOf u := by
  have he : ∀ t, (p t ≫ q t) ≫ p t ≫ q t = p t ≫ q t := fun t => by
    rw [Category.assoc, ← Category.assoc (q t), h3 t t, if_pos rfl, Category.id_comp]
  have horth : ∀ t s, t ≠ s → (p t ≫ q t) ≫ p s ≫ q s = 0 := fun t s hts => by
    rw [Category.assoc, ← Category.assoc (q t), h3 t s, if_neg hts, Limits.zero_comp,
      Limits.comp_zero]
  have hS : (∑ t, p t ≫ q t) ≫ ∑ t, p t ≫ q t = ∑ t, p t ≫ q t := by
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single t (fun s _ hs => horth t s (Ne.symm hs))
      (fun h => absurd (Finset.mem_univ t) h), he]
  have he1 : (σ ≫ ψ) ≫ σ ≫ ψ = σ ≫ ψ := by
    rw [Category.assoc, ← Category.assoc ψ, h2, Category.id_comp]
  have e2 : ∑ t, p t ≫ q t = 𝟙 f - σ ≫ ψ := by rw [← h1]; abel
  have h12 : (σ ≫ ψ) ≫ ∑ t, p t ≫ q t = 0 := by
    rw [e2, Preadditive.comp_sub, Category.comp_id, he1, sub_self]
  have h21 : (∑ t, p t ≫ q t) ≫ σ ≫ ψ = 0 := by
    rw [e2, Preadditive.sub_comp, Category.id_comp, he1, sub_self]
  have s1 : classOf f = classOfIdem f (σ ≫ ψ) he1 + classOfIdem f (∑ t, p t ≫ q t) hS := by
    rw [← classOfIdem_add f (σ ≫ ψ) (∑ t, p t ≫ q t) he1 hS h12 h21]
    exact classOfIdem_congr f h1.symm _ _
  have s2 : classOfIdem f (σ ≫ ψ) he1 = classOf g :=
    classOfIdem_eq_of_factor _ _ σ ψ rfl h2
  have s3 : classOfIdem f (∑ t, p t ≫ q t) hS = ∑ t, classOfIdem f (p t ≫ q t) (he t) :=
    KacMoody.classOfIdem_sum f (fun t => p t ≫ q t) he horth Finset.univ hS
  have s4 : ∀ t, classOfIdem f (p t ≫ q t) (he t) = classOf u := fun t =>
    classOfIdem_eq_of_factor _ _ (p t) (q t) rfl ((h3 t t).trans (if_pos rfl))
  rw [s1, s2, s3, Finset.sum_congr rfl fun t _ => s4 t, Finset.sum_const, Finset.card_univ]

end CategoryTheory.Bicategory.SplitGrothendieck

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ)

section RetractsRouquier

open CategoryTheory.Bicategory PresentedBicategory

variable (Q : I → I → MvPolynomial (Fin 2) k)

/-- In `A`, at a weight `λ` with `⟨h_i, λ⟩ = d ≥ 0`, the 1-morphism `E_i F_i 1_λ` splits into
`F_i E_i 1_λ` and `d` copies of `1_λ`. There are 2-morphisms `σ` (the sideways crossing) from
`E_i F_i 1_λ` to `F_i E_i 1_λ` and `ψ` (the generator `ψ_ii`) back, and for `t < d`
2-morphisms `p t` (`t` dots and the counit) from `E_i F_i 1_λ` to `1_λ` and `q t` (the
generator `φ_t`) back, such that `σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙`, `ψ ≫ σ = 𝟙`, `q t ≫ p t = 𝟙` and
`q t ≫ p s = 0` for `t ≠ s`: the relations by which Rouquier inverts the map `ρ_{i,λ}`. For
every grading `A.grading`, `σ` and `ψ` have degree zero, `p t` has degree `-d_i (d - 1 - 2 t)`
and `q t` the opposite degree. -/
theorem A.exists_retracts_E_F (i : I) (lam : X) (d : ℕ) (hd : h i lam = d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    ∃ (σ : A.word k α h Q [(1, i, 1), (-1, i, 1)] lam lam h1 ⟶
        A.word k α h Q [(-1, i, 1), (1, i, 1)] lam lam h2)
      (ψ : A.word k α h Q [(-1, i, 1), (1, i, 1)] lam lam h2 ⟶
        A.word k α h Q [(1, i, 1), (-1, i, 1)] lam lam h1)
      (p : Fin d → (A.word k α h Q [(1, i, 1), (-1, i, 1)] lam lam h1 ⟶
        A.word k α h Q [] lam lam h0))
      (q : Fin d → (A.word k α h Q [] lam lam h0 ⟶
        A.word k α h Q [(1, i, 1), (-1, i, 1)] lam lam h1)),
      (σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 _ ∧ ψ ≫ σ = 𝟙 _ ∧
        ∀ t s, q t ≫ p s = if t = s then 𝟙 _ else 0) ∧
      ∀ (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
        (hQ0 : ∀ i, Q i i = 0)
        (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous
          ![C.pairing i i, C.pairing j j] (Q i j) (-(2 * C.pairing i j))),
        letI := A.grading k α h Q C hα hQ0 hQ
        σ ∈ Grading.deg _ _ 0 ∧ ψ ∈ Grading.deg _ _ 0 ∧
        (∀ t : Fin d, p t ∈ Grading.deg _ _ (-((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))))) ∧
        ∀ t : Fin d, q t ∈ Grading.deg _ _ ((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) := by
  have hdn : d = (h i lam).toNat := by omega
  subst hdn
  set f := A.word k α h Q [(1, i, 1), (-1, i, 1)] lam lam h1 with hf
  set g := A.word k α h Q [(-1, i, 1), (1, i, 1)] lam lam h2 with hg
  set u := A.word k α h Q [] lam lam h0 with hu
  let x : PreCell k (Letter I) (Gen I X (InvGen h)) := gen k α lam [] (Gen.dot i) [(-1, i)]
  let ε : PreCell k (Letter I) (Gen I X (InvGen h)) := gen k α lam [] (Gen.counit i) []
  have hx : x ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam (plainWord [(1, i, 1), (-1, i, 1)]) (plainWord [(1, i, 1), (-1, i, 1)]) := by
    have h := gen_dot_mem_cells (k := k) (α := α) (regEx := invReg h) (domEx := invDom h)
      (codEx := invCod h) lam [] i [(-1, i)]
    simpa [plainWord] using h
  have hε : ε ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam (plainWord [(1, i, 1), (-1, i, 1)]) (plainWord []) := by
    have h := gen_counit_mem_cells (k := k) (α := α) (regEx := invReg h) (domEx := invDom h)
      (codEx := invCod h) lam [] i []
    simpa [plainWord] using h
  have hσ : sigma k α lam i i ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam (plainWord [(1, i, 1), (-1, i, 1)])
        (plainWord [(-1, i, 1), (1, i, 1)]) := by
    have h := sigma_mem_cells (k := k) (α := α) (regEx := invReg h) (domEx := invDom h)
      (codEx := invCod h) lam i i
    simpa [plainWord] using h
  have hψ : psi k h lam i i ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam (plainWord [(-1, i, 1), (1, i, 1)])
        (plainWord [(1, i, 1), (-1, i, 1)]) := by
    have h := psi_mem_cells (k := k) (α := α) h lam i i
    simpa [plainWord] using h
  have hφ : ∀ n, phi k h lam i n ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam (plainWord []) (plainWord [(1, i, 1), (-1, i, 1)]) := fun n => by
    have h := phi_mem_cells (k := k) (α := α) h lam i n
    simpa [plainWord] using h
  have hp : ∀ t : ℕ, x ^ t * ε ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam (plainWord [(1, i, 1), (-1, i, 1)]) (plainWord []) :=
    fun t => mul_mem_cells (pow_mem_cells hx t) hε
  let σ : f ⟶ g := cell f g (sigma k α lam i i) hσ
  let ψ : g ⟶ f := cell g f (psi k h lam i i) hψ
  let p : Fin (h i lam).toNat → (f ⟶ u) := fun t => cell f u (x ^ (t : ℕ) * ε) (hp t)
  let q : Fin (h i lam).toNat → (u ⟶ f) := fun t => cell u f (phi k h lam i t) (hφ t)
  refine ⟨σ, ψ, p, q, ⟨?_, ?_, ?_⟩, fun C hα hQ0 hQ => ⟨
    mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (invDeg C h) hα lam i i),
    mk_mem_grading_deg _ _ _ (psi_mem_homogeneousPart lam i i),
    fun t => mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h (invDeg C h) lam [] i [(-1, i)]) t)
      (gen_counit_mem_homogeneousPart C h (invDeg C h) lam [] i []))
      (by simp only [wordAct_nil]; rw [← hd]; ring)),
    fun t => mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq
      (phi_mem_homogeneousPart lam i t) (by rw [← hd]))⟩⟩
  · -- the relation on `E_i F_i 1_λ`
    have hmem : sigma k α lam i i * psi k h lam i i +
        ∑ n : Fin (h i lam).toNat, gen k α lam [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
          gen k α lam [] (Gen.counit i) [] * phi k h lam i n - 1 ∈
        invRel k α h lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      (Set.mem_union_right _ hmem) (invRel_subset_cells h lam _ _ hmem)
    have h5 := cell_sum (f := f) (g := f) (Finset.univ : Finset (Fin (h i lam).toNat))
      (fun t => x ^ (t : ℕ) * ε * phi k h lam i t)
      (fun t => mul_mem_cells (hp t) (hφ t))
    have hs : ∑ t, p t ≫ q t = cell f f (∑ t : Fin (h i lam).toNat,
        x ^ (t : ℕ) * ε * phi k h lam i t)
        (Submodule.sum_mem _ fun t _ => mul_mem_cells (hp t) (hφ t)) := h5.symm
    rw [hs]
    exact cell_eq_cell_iff.2 h3
  · -- the relation on `F_i E_i 1_λ`
    have hmem : psi k h lam i i * sigma k α lam i i +
        ∑ n : Fin (-h i lam).toNat, chi k h lam i n * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1 ∈
        invRel k α h lam [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      (Set.mem_union_right _ hmem) (invRel_subset_cells h lam _ _ hmem)
    have hneg : (-h i lam).toNat = 0 := by omega
    have : IsEmpty (Fin (-h i lam).toNat) := by rw [hneg]; infer_instance
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h3
    exact cell_eq_cell_iff.2 h3
  · intro t s
    by_cases hts : t = s
    · subst hts
      rw [if_pos rfl]
      have hmem : phi k h lam i t * gen k α lam [] (Gen.dot i) [(-1, i)] ^ (t : ℕ) *
          gen k α lam [] (Gen.counit i) [] - 1 ∈ invRel k α h lam [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, t, rfl, rfl, rfl⟩)))))))
      have h3 := mem_ideal_of_mem
        (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
        (Set.mem_union_right _ hmem) (invRel_subset_cells h lam _ _ hmem)
      refine cell_eq_cell_iff.2 ?_
      rw [← mul_assoc]
      exact h3
    · rw [if_neg hts]
      have hmem : phi k h lam i t * gen k α lam [] (Gen.dot i) [(-1, i)] ^ (s : ℕ) *
          gen k α lam [] (Gen.counit i) [] ∈ invRel k α h lam [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, s, t, fun hst => hts hst.symm, rfl, rfl, rfl⟩))))))
      have h3 := mem_ideal_of_mem
        (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
        (Set.mem_union_right _ hmem) (invRel_subset_cells h lam _ _ hmem)
      refine cell_eq_zero_iff.2 ?_
      rw [← mul_assoc]
      exact h3

/-- In `A`, at a weight `λ` with `⟨h_i, λ⟩ = -d ≤ 0`, the 1-morphism `F_i E_i 1_λ` splits into
`E_i F_i 1_λ` and `d` copies of `1_λ`. There are 2-morphisms `σ` (the generator `ψ_ii`) from
`F_i E_i 1_λ` to `E_i F_i 1_λ` and `ψ` (the sideways crossing) back, and for `t < d`
2-morphisms `p t` (the generator `χ_{d - 1 - t}`) from `F_i E_i 1_λ` to `1_λ` and `q t` (the
unit and `d - 1 - t` dots) back, such that `σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙`, `ψ ≫ σ = 𝟙`,
`q t ≫ p t = 𝟙` and `q t ≫ p s = 0` for `t ≠ s`: the relations by which Rouquier inverts the
map `ρ_{i,λ}`. For every grading `A.grading`, `σ` and `ψ` have degree zero, `p t` has degree
`-d_i (d - 1 - 2 t)` and `q t` the opposite degree. -/
theorem A.exists_retracts_F_E (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    ∃ (σ : A.word k α h Q [(-1, i, 1), (1, i, 1)] lam lam h1 ⟶
        A.word k α h Q [(1, i, 1), (-1, i, 1)] lam lam h2)
      (ψ : A.word k α h Q [(1, i, 1), (-1, i, 1)] lam lam h2 ⟶
        A.word k α h Q [(-1, i, 1), (1, i, 1)] lam lam h1)
      (p : Fin d → (A.word k α h Q [(-1, i, 1), (1, i, 1)] lam lam h1 ⟶
        A.word k α h Q [] lam lam h0))
      (q : Fin d → (A.word k α h Q [] lam lam h0 ⟶
        A.word k α h Q [(-1, i, 1), (1, i, 1)] lam lam h1)),
      (σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 _ ∧ ψ ≫ σ = 𝟙 _ ∧
        ∀ t s, q t ≫ p s = if t = s then 𝟙 _ else 0) ∧
      ∀ (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
        (hQ0 : ∀ i, Q i i = 0)
        (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous
          ![C.pairing i i, C.pairing j j] (Q i j) (-(2 * C.pairing i j))),
        letI := A.grading k α h Q C hα hQ0 hQ
        σ ∈ Grading.deg _ _ 0 ∧ ψ ∈ Grading.deg _ _ 0 ∧
        (∀ t : Fin d, p t ∈ Grading.deg _ _ (-((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))))) ∧
        ∀ t : Fin d, q t ∈ Grading.deg _ _ ((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) := by
  have hdn : d = (-h i lam).toNat := by omega
  subst hdn
  have hd' : (((-h i lam).toNat : ℕ) : ℤ) = -h i lam := by omega
  set f := A.word k α h Q [(-1, i, 1), (1, i, 1)] lam lam h1 with hf
  set g := A.word k α h Q [(1, i, 1), (-1, i, 1)] lam lam h2 with hg
  set u := A.word k α h Q [] lam lam h0 with hu
  let x : PreCell k (Letter I) (Gen I X (InvGen h)) := gen k α lam [(-1, i)] (Gen.dot i) []
  let η : PreCell k (Letter I) (Gen I X (InvGen h)) := gen k α lam [] (Gen.unit i) []
  have hx : x ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam (plainWord [(-1, i, 1), (1, i, 1)]) (plainWord [(-1, i, 1), (1, i, 1)]) := by
    have h := gen_dot_mem_cells (k := k) (α := α) (regEx := invReg h) (domEx := invDom h)
      (codEx := invCod h) lam [(-1, i)] i []
    simpa [plainWord] using h
  have hη : η ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam (plainWord []) (plainWord [(-1, i, 1), (1, i, 1)]) := by
    have h := gen_unit_mem_cells (k := k) (α := α) (regEx := invReg h) (domEx := invDom h)
      (codEx := invCod h) lam [] i []
    simpa [plainWord] using h
  have hσ : sigma k α lam i i ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam (plainWord [(1, i, 1), (-1, i, 1)])
        (plainWord [(-1, i, 1), (1, i, 1)]) := by
    have h := sigma_mem_cells (k := k) (α := α) (regEx := invReg h) (domEx := invDom h)
      (codEx := invCod h) lam i i
    simpa [plainWord] using h
  have hψ : psi k h lam i i ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam (plainWord [(-1, i, 1), (1, i, 1)])
        (plainWord [(1, i, 1), (-1, i, 1)]) := by
    have h := psi_mem_cells (k := k) (α := α) h lam i i
    simpa [plainWord] using h
  have hχ : ∀ n, chi k h lam i n ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam (plainWord [(-1, i, 1), (1, i, 1)]) (plainWord []) := fun n => by
    have h := chi_mem_cells (k := k) (α := α) h lam i n
    simpa [plainWord] using h
  have hq : ∀ t : ℕ, η * x ^ t ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam (plainWord []) (plainWord [(-1, i, 1), (1, i, 1)]) :=
    fun t => mul_mem_cells hη (pow_mem_cells hx t)
  let σ : f ⟶ g := cell f g (psi k h lam i i) hψ
  let ψ : g ⟶ f := cell g f (sigma k α lam i i) hσ
  let p : Fin (-h i lam).toNat → (f ⟶ u) := fun t => cell f u (chi k h lam i t.rev) (hχ _)
  let q : Fin (-h i lam).toNat → (u ⟶ f) := fun t =>
    cell u f (η * x ^ ((t.rev : Fin (-h i lam).toNat) : ℕ)) (hq _)
  have hrev : ∀ t : Fin (-h i lam).toNat,
      (((t.rev : Fin (-h i lam).toNat) : ℕ) : ℤ) = -h i lam - 1 - ((t : ℕ) : ℤ) := fun t => by
    have := t.2
    rw [Fin.val_rev]
    omega
  refine ⟨σ, ψ, p, q, ⟨?_, ?_, ?_⟩, fun C hα hQ0 hQ => ⟨
    mk_mem_grading_deg _ _ _ (psi_mem_homogeneousPart lam i i),
    mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (invDeg C h) hα lam i i),
    fun t => mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq
      (chi_mem_homogeneousPart lam i t.rev) (by rw [hrev, hd']; ring)),
    fun t => mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (gen_unit_mem_homogeneousPart C h (invDeg C h) lam [] i [])
      (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h (invDeg C h) lam [(-1, i)] i []) _))
      (by simp only [wordAct_nil]; rw [hrev, hd']; ring))⟩⟩
  · -- the relation on `F_i E_i 1_λ`
    have hmem : psi k h lam i i * sigma k α lam i i +
        ∑ n : Fin (-h i lam).toNat, chi k h lam i n * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1 ∈
        invRel k α h lam [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      (Set.mem_union_right _ hmem) (invRel_subset_cells h lam _ _ hmem)
    have h5 := cell_sum (f := f) (g := f) (Finset.univ : Finset (Fin (-h i lam).toNat))
      (fun n => chi k h lam i n * (η * x ^ (n : ℕ)))
      (fun n => mul_mem_cells (hχ n) (hq n))
    have hs : ∑ t, p t ≫ q t = cell f f (∑ n : Fin (-h i lam).toNat,
        chi k h lam i n * (η * x ^ (n : ℕ)))
        (Submodule.sum_mem _ fun n _ => mul_mem_cells (hχ n) (hq n)) := by
      rw [h5]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun t => rfl
    rw [hs]
    refine cell_eq_cell_iff.2 ?_
    simp only [← mul_assoc]
    exact h3
  · -- the relation on `E_i F_i 1_λ`
    have hmem : sigma k α lam i i * psi k h lam i i +
        ∑ n : Fin (h i lam).toNat, gen k α lam [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
          gen k α lam [] (Gen.counit i) [] * phi k h lam i n - 1 ∈
        invRel k α h lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      (Set.mem_union_right _ hmem) (invRel_subset_cells h lam _ _ hmem)
    have hneg : (h i lam).toNat = 0 := by omega
    have : IsEmpty (Fin (h i lam).toNat) := by rw [hneg]; infer_instance
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h3
    exact cell_eq_cell_iff.2 h3
  · intro t s
    by_cases hts : t = s
    · subst hts
      rw [if_pos rfl]
      have hmem : gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((t.rev : Fin (-h i lam).toNat) : ℕ) *
          chi k h lam i t.rev - 1 ∈ invRel k α h lam [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨i, t.rev, rfl, rfl, rfl⟩))))))))))
      have h3 := mem_ideal_of_mem
        (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
        (Set.mem_union_right _ hmem) (invRel_subset_cells h lam _ _ hmem)
      exact cell_eq_cell_iff.2 h3
    · rw [if_neg hts]
      have hmem : gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((t.rev : Fin (-h i lam).toNat) : ℕ) *
          chi k h lam i s.rev ∈ invRel k α h lam [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, t.rev, s.rev, fun hst => hts (Fin.rev_inj.1 hst), rfl, rfl, rfl⟩))))))))))
      have h3 := mem_ideal_of_mem
        (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
        (Set.mem_union_right _ hmem) (invRel_subset_cells h lam _ _ hmem)
      exact cell_eq_zero_iff.2 h3

end RetractsRouquier

end KacMoody

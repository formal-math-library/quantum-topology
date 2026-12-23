/-
The inversion relations of Rouquier's 2-category hold in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Brundan.Assembly
import Canon.Lemmas.KacMoody.SameColour

/-!
# Brundan's isomorphism: the relations of `A` hold in `U`

The 2-functor from Rouquier's 2-category `KacMoody.A` to the 2-category `KacMoody.U` of
Khovanov and Lauda sends the generators `ψ`, `φ_n`, `χ_n` of `A` to the spans of diagrams
`KacMoody.imgAU`. This file shows that the images of the inversion relations `KacMoody.invRel`
are relations of `U`, that is, lie in the submodules `PresentedBicategory.ideal` of `U`.
-/

universe u v w

open PresentedBicategory CategoryTheory

namespace CategoryTheory

variable {C : Type*} [Category C] [Preadditive C]

/-- If `σ : f ⟶ g`, `ψ : g ⟶ f` and families `p t : f ⟶ u`, `q t : u ⟶ f` satisfy
`σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f`, `ψ ≫ σ = 𝟙 g` and `q t ≫ p s = δ_{ts}`, then `ψ ≫ p s = 0`
for every `s`: the summand `g` of `f` is orthogonal to the summands `u`. -/
theorem comp_eq_zero_of_retracts {f g u : C} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : f ⟶ g) (ψ : g ⟶ f) (p : ι → (f ⟶ u)) (q : ι → (u ⟶ f))
    (h1 : σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f) (h2 : ψ ≫ σ = 𝟙 g)
    (h3 : ∀ t s, q t ≫ p s = if t = s then 𝟙 u else 0) (s : ι) : ψ ≫ p s = 0 := by
  have e : ψ ≫ p s = ψ ≫ (σ ≫ ψ + ∑ t, p t ≫ q t) ≫ p s := by
    rw [h1, Category.id_comp]
  rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp, Category.assoc,
    ← Category.assoc ψ σ, h2, Category.id_comp, Finset.sum_eq_single s (fun t _ hts => by
      rw [Category.assoc, h3 t s, if_neg hts, Limits.comp_zero])
      (fun hs => absurd (Finset.mem_univ s) hs), Category.assoc, h3 s s, if_pos rfl,
    Category.comp_id] at e
  have e' : ψ ≫ p s + 0 = ψ ≫ p s + ψ ≫ p s := by rw [add_zero]; exact e
  exact (add_left_cancel e').symm

/-- If `σ : f ⟶ g`, `ψ : g ⟶ f` and families `p t : f ⟶ u`, `q t : u ⟶ f` satisfy
`σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f`, `ψ ≫ σ = 𝟙 g` and `q t ≫ p s = δ_{ts}`, then `q t ≫ σ = 0`
for every `t`. -/
theorem comp_eq_zero_of_retracts' {f g u : C} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : f ⟶ g) (ψ : g ⟶ f) (p : ι → (f ⟶ u)) (q : ι → (u ⟶ f))
    (h1 : σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f) (h2 : ψ ≫ σ = 𝟙 g)
    (h3 : ∀ t s, q t ≫ p s = if t = s then 𝟙 u else 0) (t : ι) : q t ≫ σ = 0 := by
  have e : q t ≫ σ = q t ≫ (σ ≫ ψ + ∑ s, p s ≫ q s) ≫ σ := by
    rw [h1, Category.id_comp]
  rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp, Category.assoc, h2,
    Category.comp_id, Preadditive.comp_sum, Finset.sum_eq_single t (fun s _ hst => by
      rw [Category.assoc, ← Category.assoc (q t), h3 t s, if_neg (Ne.symm hst),
        Limits.zero_comp])
      (fun ht => absurd (Finset.mem_univ t) ht), Category.assoc, ← Category.assoc (q t),
    h3 t t, if_pos rfl, Category.id_comp] at e
  have e' : q t ≫ σ + 0 = q t ≫ σ + q t ≫ σ := by rw [add_zero]; exact e
  exact (add_left_cancel e').symm

end CategoryTheory

namespace PresentedBicategory

universe u₁ u₂ u₃ u₄

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}

/-- Two spans of diagrams from the empty word to itself commute modulo the relations: the
endomorphisms of an identity 1-morphism commute. -/
theorem mul_sub_mul_comm_mem_ideal {a : X} {m n : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a [] []) (hn : n ∈ cells k act reg dom cod a [] []) :
    m * n - n * m ∈ ideal k act reg dom cod R a [] [] := by
  have e := exchange_mem_ideal (R := R) (a := a) (x := []) (y := []) (p := []) (q := []) hn hm
  simpa using e

/-- If `m - n` and `n - p` are relations then so is `m - p`. -/
theorem sub_mem_ideal_trans {a : X} {x y : List L} {m n p : PreCell k L G}
    (h₁ : m - n ∈ ideal k act reg dom cod R a x y) (h₂ : n - p ∈ ideal k act reg dom cod R a x y) :
    m - p ∈ ideal k act reg dom cod R a x y := by
  have e := add_mem h₁ h₂
  rwa [sub_add_sub_cancel] at e

end PresentedBicategory

namespace KacMoody

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- Reindexing a sum over the triples `(a, g, b)` with `a + g + b = N - 1`: summing over `b`
and `g` is the same as summing over `a` and `g`. -/
theorem sum_range_sum_range_sub_reflect (N : ℕ) (T : ℕ → ℕ → ℕ → M) :
    ∑ n ∈ Finset.range N, ∑ g ∈ Finset.range (N - n), T (N - 1 - n - g) g n =
      ∑ a ∈ Finset.range N, ∑ g ∈ Finset.range (N - a), T a g (N - 1 - a - g) := by
  have swap : ∀ F : ℕ → ℕ → M, ∑ n ∈ Finset.range N, ∑ g ∈ Finset.range (N - n), F n g =
      ∑ g ∈ Finset.range N, ∑ n ∈ Finset.range (N - g), F n g := fun F =>
    Finset.sum_comm' fun x y => by
      simp only [Finset.mem_range]
      omega
  rw [swap, swap fun a g => T a g (N - 1 - a - g)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_range_reflect (fun a => T a g (N - 1 - a - g)) (N - g)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n < N - g := Finset.mem_range.1 hn
  have e1 : N - g - 1 - n = N - 1 - n - g := by omega
  have e2 : N - 1 - (N - 1 - n - g) - g = n := by omega
  rw [e1, e2]

end Sums

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (c : X → I → kˣ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The 2-category of Khovanov and Lauda as a presented 2-category: the type of objects
underlying `KacMoody.U`, with its relations written out. -/
abbrev U.Pres : Type v :=
  PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)

variable {k α h c} in
/-- Every relation of `KacMoody.extendedRel` is a relation of `U`. -/
theorem U.mem_ideal_of_mem_extendedRel {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ extendedRel k α h c lam x y) :
    ρ ∈ U.rel α h k Q c lam x y :=
  mem_ideal_of_mem (Set.mem_union_right _ hρ) (extendedRel_subset_cells h c lam x y hρ)

variable {k α Q} in
/-- Every relation of `KacMoody.coreRel` is a relation of `U`. -/
theorem U.mem_ideal_of_mem_coreRel {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ coreRel k α Q lam x y) :
    ρ ∈ U.rel α h k Q c lam x y :=
  mem_ideal_of_mem (Set.mem_union_left _ hρ) (coreRel_subset_cells Q lam x y hρ)

/-- The image of the first inversion relation on `E_i F_i 1_λ` holds in `U`:
`σ ; (-σ') + ∑_n x^n ; ε ; Φ(φ_n) = 1`. -/
theorem U.imgAU_rel_EF (lam : X) (i : I) :
    sigma k α lam i i * -sigma' k α lam i i +
        ∑ n : Fin (h i lam).toNat, gen k α lam [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
          gen k α lam [] (Gen.counit i) [] *
          imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩))) - 1 ∈
      U.rel α h k Q c lam [(1, i), (-1, i)] [(1, i), (-1, i)] := by
  have hmem : 1 + sigma k α lam i i * sigma' k α lam i i -
      ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
          ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) ∈
      extendedRel k α h c lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
  have h3 := U.mem_ideal_of_mem_extendedRel (Q := Q) hmem
  have e := Fin.sum_univ_eq_sum_range (fun n => gen k α lam [] (Gen.dot i) [(-1, i)] ^ n *
    gen k α lam [] (Gen.counit i) [] * ∑ f ∈ Finset.range ((h i lam).toNat - n),
      ccwBubble k α h c lam i f * gen k α lam [] (Gen.lunit i) [] *
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - n - f)) (h i lam).toNat
  simp only [imgAU_phi]
  rw [e]
  have h4 : sigma k α lam i i * -sigma' k α lam i i +
      ∑ n ∈ Finset.range (h i lam).toNat, gen k α lam [] (Gen.dot i) [(-1, i)] ^ n *
        gen k α lam [] (Gen.counit i) [] * ∑ f ∈ Finset.range ((h i lam).toNat - n),
          ccwBubble k α h c lam i f * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - n - f) - 1 =
      -(1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂)) := by
    simp only [Finset.mul_sum, mul_assoc, mul_neg]
    abel
  rw [h4]
  exact neg_mem h3

/-- The image of the first inversion relation on `F_i E_i 1_λ` holds in `U`:
`(-σ') ; σ + ∑_n Φ(χ_n) ; η ; x^n = 1`. -/
theorem U.imgAU_rel_FE (lam : X) (i : I) :
    -sigma' k α lam i i * sigma k α lam i i +
        ∑ n : Fin (-h i lam).toNat,
          imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩))) *
            gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1 ∈
      U.rel α h k Q c lam [(-1, i), (1, i)] [(-1, i), (1, i)] := by
  have hmem : 1 + sigma' k α lam i i * sigma k α lam i i -
      ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
          cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) ∈
      extendedRel k α h c lam [(-1, i), (1, i)] [(-1, i), (1, i)] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩)))))))))))))
  have h3 := U.mem_ideal_of_mem_extendedRel (Q := Q) hmem
  have e := Fin.sum_univ_eq_sum_range (fun n => (∑ g ∈ Finset.range ((-h i lam).toNat - n),
      gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - n - g) *
        gen k α lam [] (Gen.lcounit i) [] * cwBubble k α h c lam i g) *
      gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ n)
    (-h i lam).toNat
  simp only [imgAU_chi]
  rw [e]
  have h5 := sum_range_sum_range_sub_reflect (-h i lam).toNat fun a g b =>
    gen k α lam [(-1, i)] (Gen.dot i) [] ^ a * gen k α lam [] (Gen.lcounit i) [] *
      cwBubble k α h c lam i g * gen k α lam [] (Gen.unit i) [] *
      gen k α lam [(-1, i)] (Gen.dot i) [] ^ b
  have h4 : -sigma' k α lam i i * sigma k α lam i i +
      ∑ n ∈ Finset.range (-h i lam).toNat, (∑ g ∈ Finset.range ((-h i lam).toNat - n),
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - n - g) *
          gen k α lam [] (Gen.lcounit i) [] * cwBubble k α h c lam i g) *
        gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ n - 1 =
      -(1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂)) := by
    rw [← h5]
    simp only [Finset.sum_mul, neg_mul]
    abel
  rw [h4]
  exact neg_mem h3


section Bubbles

/-- In a region `λ` with `⟨h_i, λ⟩ = d ≥ 0`, the counterclockwise bubbles of degree `< d`
(which are fake) are inverse to the clockwise bubbles: for `t, s < d` the sum over `f < d - t`
of the bubble `[f]⁻` times the clockwise bubble with `d - 1 - t - f + s` dots is `δ_{ts}`
modulo the relations of `U`. -/
theorem U.sum_ccwBubble_mul_bubbleCW_sub_mem_ideal (lam : X) (i : I) (d : ℕ)
    (hd : h i lam = d) {t s : ℕ} (ht : t < d) (hs : s < d) :
    ∑ f ∈ Finset.range (d - t),
        ccwBubble k α h c lam i f * bubbleCW k α lam i (d - 1 - t - f + s) -
      (if t = s then 1 else 0) ∈ U.rel α h k Q c lam [] [] := by
  let u : (mk lam : U.Pres k α h c Q) ⟶ mk lam := 𝟙 _
  have hcc : ∀ j, ccwBubble k α h c lam i j ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [] [] :=
    fun j => ccwBubble_mem_cells h c lam i j
  have hcw : ∀ m, bubbleCW k α lam i m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [] [] := fun m => bubbleCW_mem_cells lam i m
  have hr : ∀ r : k, algebraMap k (PreCell k (Letter I) (Gen I X (LeftGen I X))) r ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [] [] := fun r =>
          algebraMap_mem_cells _ _ r
  let P : ℕ → (u ⟶ u) := fun j => cell u u (ccwBubble k α h c lam i j) (hcc j)
  let β : ℕ → (u ⟶ u) := fun m => cell u u (bubbleCW k α lam i m) (hcw m)
  have hβ0 : ∀ m, m + 1 < d → β m = 0 := fun m hm => by
    have hmem : bubbleCW k α lam i m ∈ extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, by omega, rfl, rfl, rfl⟩))))
    exact cell_eq_zero_iff.2 (U.mem_ideal_of_mem_extendedRel (Q := Q) hmem)
  have hβ1 : 0 < d → β (d - 1) = (c lam i : k) • 𝟙 u := fun hd0 => by
    have hm1 : ((d - 1 : ℕ) : ℤ) = h i lam - 1 := by omega
    have hmem : bubbleCW k α lam i (d - 1) - algebraMap k _ (c lam i : k) ∈
        extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, d - 1, hm1, rfl, rfl, rfl⟩)))))
    have h4 : cell u u (bubbleCW k α lam i (d - 1)) (hcw (d - 1)) =
        cell u u (algebraMap k _ (c lam i : k)) (hr _) :=
      cell_eq_cell_iff.2 (U.mem_ideal_of_mem_extendedRel (Q := Q) hmem)
    exact h4.trans (cell_algebraMap u _ (hr _))
  have hP0 : P 0 = (((c lam i)⁻¹ : kˣ) : k) • 𝟙 u := by
    have h4 : cell u u (ccwBubble k α h c lam i 0) (hcc 0) =
        cell u u (algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) (hr _) :=
      cell_congr (ccwBubble_zero_of_nonneg k α h c lam i (by omega))
    exact h4.trans (cell_algebraMap u _ (hr _))
  have hP : ∀ j, 1 ≤ j → j < d → P j = -((((c lam i)⁻¹ : kˣ) : k) •
      ∑ a ∈ Finset.range j, P a ≫ β (d - 1 + (j - a))) := fun j hj1 hjd => by
    have hj0 : j ≠ 0 := by omega
    have h4 : cell u u (ccwBubble k α h c lam i j) (hcc j) =
        cell u u (-((((c lam i)⁻¹ : kˣ) : k) • ∑ a ∈ Finset.range j,
          ccwBubble k α h c lam i a * bubbleCW k α lam i (d - 1 + (j - a))))
          (neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
            mul_mem_cells (hcc a) (hcw _)))) :=
      cell_congr (ccwBubble_eq_neg_smul_sum k α h c lam i d hd hj0 hjd.le)
    have h5 := cell_sum (f := u) (g := u) (Finset.range j)
      (fun a => ccwBubble k α h c lam i a * bubbleCW k α lam i (d - 1 + (j - a)))
      (fun a => mul_mem_cells (hcc a) (hcw _))
    exact h4.trans (congrArg (fun z : u ⟶ u => -((((c lam i)⁻¹ : kˣ) : k) • z)) h5)
  have key := sum_comp_eq_ite_of_invSeries P β d (c lam i : k) (((c lam i)⁻¹ : kˣ) : k)
    (Units.mul_inv _) hβ0 hβ1 hP0 hP ht hs
  have h8 := cell_sum (f := u) (g := u) (Finset.range (d - t))
    (fun f₂ => ccwBubble k α h c lam i f₂ * bubbleCW k α lam i (d - 1 - t - f₂ + s))
    (fun f₂ => mul_mem_cells (hcc f₂) (hcw _))
  have hite : (if t = s then (1 : PreCell k (Letter I) (Gen I X (LeftGen I X))) else 0) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [] [] := by
    split_ifs
    exacts [one_mem_cells _ _, zero_mem _]
  have h9 : (if t = s then 𝟙 u else 0) = cell u u (if t = s then 1 else 0) hite := by
    by_cases hts : t = s
    · simp only [if_pos hts]
      rfl
    · simp only [if_neg hts]
      rfl
  have h10 := cell_eq_cell_iff.1 (h8.trans (key.trans h9))
  exact h10

/-- In a region `λ` with `⟨h_i, λ⟩ = -d ≤ 0`, the clockwise bubbles of degree `< d` (which are
fake) are inverse to the counterclockwise bubbles: for `t, s < d` the sum over `f < d - t` of
the bubble `[f]⁺` times the counterclockwise bubble with `d - 1 - t - f + s` dots is `δ_{ts}`
modulo the relations of `U`. -/
theorem U.sum_cwBubble_mul_bubbleCCW_sub_mem_ideal (lam : X) (i : I) (d : ℕ)
    (hd : h i lam = -d) {t s : ℕ} (ht : t < d) (hs : s < d) :
    ∑ f ∈ Finset.range (d - t),
        cwBubble k α h c lam i f * bubbleCCW k α lam i (d - 1 - t - f + s) -
      (if t = s then 1 else 0) ∈ U.rel α h k Q c lam [] [] := by
  let u : (mk lam : U.Pres k α h c Q) ⟶ mk lam := 𝟙 _
  have hcw : ∀ j, cwBubble k α h c lam i j ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [] [] :=
    fun j => cwBubble_mem_cells h c lam i j
  have hcc : ∀ m, bubbleCCW k α lam i m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [] [] :=
    fun m => bubbleCCW_mem_cells lam i m
  have hr : ∀ r : k, algebraMap k (PreCell k (Letter I) (Gen I X (LeftGen I X))) r ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [] [] := fun r =>
          algebraMap_mem_cells _ _ r
  let P : ℕ → (u ⟶ u) := fun j => cell u u (cwBubble k α h c lam i j) (hcw j)
  let β : ℕ → (u ⟶ u) := fun m => cell u u (bubbleCCW k α lam i m) (hcc m)
  have hβ0 : ∀ m, m + 1 < d → β m = 0 := fun m hm => by
    have hmem : bubbleCCW k α lam i m ∈ extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, m, by omega, rfl, rfl, rfl⟩))))))
    exact cell_eq_zero_iff.2 (U.mem_ideal_of_mem_extendedRel (Q := Q) hmem)
  have hβ1 : 0 < d → β (d - 1) = (((c lam i)⁻¹ : kˣ) : k) • 𝟙 u := fun hd0 => by
    have hm1 : ((d - 1 : ℕ) : ℤ) = -h i lam - 1 := by omega
    have hmem : bubbleCCW k α lam i (d - 1) - algebraMap k _ (((c lam i)⁻¹ : kˣ) : k) ∈
        extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, d - 1, hm1, rfl, rfl, rfl⟩)))))))
    have h4 : cell u u (bubbleCCW k α lam i (d - 1)) (hcc (d - 1)) =
        cell u u (algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) (hr _) :=
      cell_eq_cell_iff.2 (U.mem_ideal_of_mem_extendedRel (Q := Q) hmem)
    exact h4.trans (cell_algebraMap u _ (hr _))
  have hP0 : P 0 = (c lam i : k) • 𝟙 u := by
    have h4 : cell u u (cwBubble k α h c lam i 0) (hcw 0) =
        cell u u (algebraMap k _ (c lam i : k)) (hr _) :=
      cell_congr (cwBubble_zero_of_nonpos k α h c lam i (by omega))
    exact h4.trans (cell_algebraMap u _ (hr _))
  have hP : ∀ j, 1 ≤ j → j < d → P j = -((c lam i : k) •
      ∑ a ∈ Finset.range j, P a ≫ β (d - 1 + (j - a))) := fun j hj1 hjd => by
    have hj0 : j ≠ 0 := by omega
    have h4 : cell u u (cwBubble k α h c lam i j) (hcw j) =
        cell u u (-((c lam i : k) • ∑ a ∈ Finset.range j,
          cwBubble k α h c lam i a * bubbleCCW k α lam i (d - 1 + (j - a))))
          (neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
            mul_mem_cells (hcw a) (hcc _)))) :=
      cell_congr (cwBubble_eq_neg_smul_sum k α h c lam i d hd hj0 hjd.le)
    have h5 := cell_sum (f := u) (g := u) (Finset.range j)
      (fun a => cwBubble k α h c lam i a * bubbleCCW k α lam i (d - 1 + (j - a)))
      (fun a => mul_mem_cells (hcw a) (hcc _))
    exact h4.trans (congrArg (fun z : u ⟶ u => -((c lam i : k) • z)) h5)
  have key := sum_comp_eq_ite_of_invSeries P β d (((c lam i)⁻¹ : kˣ) : k) (c lam i : k)
    (Units.inv_mul _) hβ0 hβ1 hP0 hP ht hs
  have h8 := cell_sum (f := u) (g := u) (Finset.range (d - t))
    (fun f₂ => cwBubble k α h c lam i f₂ * bubbleCCW k α lam i (d - 1 - t - f₂ + s))
    (fun f₂ => mul_mem_cells (hcw f₂) (hcc _))
  have hite : (if t = s then (1 : PreCell k (Letter I) (Gen I X (LeftGen I X))) else 0) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [] [] := by
    split_ifs
    exacts [one_mem_cells _ _, zero_mem _]
  have h9 : (if t = s then 𝟙 u else 0) = cell u u (if t = s then 1 else 0) hite := by
    by_cases hts : t = s
    · simp only [if_pos hts]
      rfl
    · simp only [if_neg hts]
      rfl
  have h10 := cell_eq_cell_iff.1 (h8.trans (key.trans h9))
  exact h10

/-- In a region with `⟨h_i, λ⟩ ≥ 0` the relation `(-σ') ; σ = 1` on `F_i E_i 1_λ` holds in
`U`. -/
theorem U.neg_sigma'_mul_sigma_sub_one_mem_ideal (lam : X) (i : I) (hd : 0 ≤ h i lam) :
    -sigma' k α lam i i * sigma k α lam i i - 1 ∈ U.rel α h k Q c lam [(-1, i), (1, i)]
        [(-1, i), (1, i)] := by
  have e := U.imgAU_rel_FE k α h c Q lam i
  have h0 : (-h i lam).toNat = 0 := by omega
  have : IsEmpty (Fin (-h i lam).toNat) := by
    rw [h0]
    infer_instance
  rwa [Fintype.sum_empty, add_zero] at e

/-- In a region with `⟨h_i, λ⟩ ≤ 0` the relation `σ ; (-σ') = 1` on `E_i F_i 1_λ` holds in
`U`. -/
theorem U.sigma_mul_neg_sigma'_sub_one_mem_ideal (lam : X) (i : I) (hd : h i lam ≤ 0) :
    sigma k α lam i i * -sigma' k α lam i i - 1 ∈ U.rel α h k Q c lam [(1, i), (-1, i)]
        [(1, i), (-1, i)] := by
  have e := U.imgAU_rel_EF k α h c Q lam i
  have h0 : (h i lam).toNat = 0 := by omega
  have : IsEmpty (Fin (h i lam).toNat) := by
    rw [h0]
    infer_instance
  rwa [Fintype.sum_empty, add_zero] at e

/-- The images of the relations `φ_n ; x^m ; ε = δ_{mn}` hold in `U`. -/
theorem U.imgAU_phi_mul_pow_mul_counit (lam : X) (i : I) (n m : Fin (h i lam).toNat) :
    imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩))) *
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) * gen k α lam [] (Gen.counit i) [] -
      (if n = m then 1 else 0) ∈ U.rel α h k Q c lam [] [] := by
  have hN : h i lam = ((h i lam).toNat : ℕ) := by
    have := n.2
    omega
  have e := U.sum_ccwBubble_mul_bubbleCW_sub_mem_ideal k α h c Q lam i (h i lam).toNat hN n.2 m.2
  have e1 : imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩))) *
      gen k α lam [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) * gen k α lam [] (Gen.counit i) [] =
      ∑ f ∈ Finset.range ((h i lam).toNat - n), ccwBubble k α h c lam i f *
        bubbleCW k α lam i ((h i lam).toNat - 1 - n - f + m) := by
    rw [imgAU_phi, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [bubbleCW, mul_assoc, pow_add]
  rw [e1]
  simpa only [Fin.ext_iff] using e

/-- The images of the relations `η ; x^m ; χ_n = δ_{mn}` hold in `U`. -/
theorem U.imgAU_unit_mul_pow_mul_chi (lam : X) (i : I) (m n : Fin (-h i lam).toNat) :
    gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) *
        imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩))) -
      (if m = n then 1 else 0) ∈ U.rel α h k Q c lam [] [] := by
  have hN : h i lam = -((-h i lam).toNat : ℕ) := by
    have := n.2
    omega
  have e := U.sum_cwBubble_mul_bubbleCCW_sub_mem_ideal k α h c Q lam i (-h i lam).toNat hN n.2 m.2
  have e1 : gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) *
      imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩))) =
      ∑ g ∈ Finset.range ((-h i lam).toNat - n),
        bubbleCCW k α lam i ((-h i lam).toNat - 1 - n - g + m) * cwBubble k α h c lam i g := by
    rw [imgAU_chi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Nat.add_comm]
    simp only [bubbleCCW, mul_assoc, pow_add]
  rw [e1]
  have e2 : ∑ g ∈ Finset.range ((-h i lam).toNat - n),
        bubbleCCW k α lam i ((-h i lam).toNat - 1 - n - g + m) * cwBubble k α h c lam i g -
      ∑ g ∈ Finset.range ((-h i lam).toNat - n), cwBubble k α h c lam i g *
        bubbleCCW k α lam i ((-h i lam).toNat - 1 - n - g + m) ∈ U.rel α h k Q c lam [] [] := by
    rw [← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun g _ => mul_sub_mul_comm_mem_ideal
      (bubbleCCW_mem_cells lam i _) (cwBubble_mem_cells h c lam i g)
  refine sub_mem_ideal_trans e2 ?_
  simpa only [Fin.ext_iff, eq_comm] using e

/-- The images of the relations `ψ ; x^n ; ε = 0` and `φ_n ; σ = 0` hold in `U`: the summand
`F_i E_i 1_λ` of `E_i F_i 1_λ` is orthogonal to the summands `1_λ`. -/
theorem U.imgAU_psi_phi_orthogonal (lam : X) (i : I) :
    (∀ n : Fin (h i lam).toNat,
      -sigma' k α lam i i * gen k α lam [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
        gen k α lam [] (Gen.counit i) [] ∈ U.rel α h k Q c lam [(-1, i), (1, i)] []) ∧
    ∀ n : Fin (h i lam).toNat,
      imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩))) * sigma k α lam i i ∈
        U.rel α h k Q c lam [] [(-1, i), (1, i)] := by
  rcases Nat.eq_zero_or_pos (h i lam).toNat with h0 | hpos
  · have : IsEmpty (Fin (h i lam).toNat) := by
      rw [h0]
      infer_instance
    exact ⟨fun n => isEmptyElim n, fun n => isEmptyElim n⟩
  have hd : 0 ≤ h i lam := by omega
  let f : (mk lam : U.Pres k α h c Q) ⟶ mk lam := homMk [(1, i), (-1, i)] (by simp [wordAct])
  let g : (mk lam : U.Pres k α h c Q) ⟶ mk lam := homMk [(-1, i), (1, i)] (by simp [wordAct])
  let u : (mk lam : U.Pres k α h c Q) ⟶ mk lam := 𝟙 _
  have hσ : sigma k α lam i i ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [(1, i), (-1, i)] [(-1, i), (1, i)] :=
    sigma_mem_cells lam i i
  have hψ : -sigma' k α lam i i ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [(-1, i), (1, i)] [(1, i), (-1, i)] :=
    neg_mem (sigma'_mem_cells lam i i)
  have hp : ∀ t : ℕ, gen k α lam [] (Gen.dot i) [(-1, i)] ^ t * gen k α lam [] (Gen.counit i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
          [(1, i), (-1, i)] [] := fun t =>
    mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) t)
      (gen_counit_mem_cells lam [] i [])
  have hq : ∀ t : Fin (h i lam).toNat,
      imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), t⟩))) ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam []
            [(1, i), (-1, i)] := fun t =>
    imgAU_mem_cells k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), t⟩)))
  let σc : f ⟶ g := cell f g (sigma k α lam i i) hσ
  let ψc : g ⟶ f := cell g f (-sigma' k α lam i i) hψ
  let p : Fin (h i lam).toNat → (f ⟶ u) := fun t =>
    cell f u (gen k α lam [] (Gen.dot i) [(-1, i)] ^ (t : ℕ) * gen k α lam [] (Gen.counit i) [])
      (hp t)
  let q : Fin (h i lam).toNat → (u ⟶ f) := fun t =>
    cell u f (imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), t⟩)))) (hq t)
  have h1 : σc ≫ ψc + ∑ t, p t ≫ q t = 𝟙 f := by
    have hsum := cell_sum (f := f) (g := f) Finset.univ
      (fun t : Fin (h i lam).toNat => gen k α lam [] (Gen.dot i) [(-1, i)] ^ (t : ℕ) *
        gen k α lam [] (Gen.counit i) [] *
        imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), t⟩))))
      (fun t : Fin (h i lam).toNat => mul_mem_cells (hp t) (hq t))
    have h1' := (cell_eq_cell_iff (f := f) (g := f)
      (hm := add_mem (mul_mem_cells hσ hψ) (Submodule.sum_mem _
        fun (t : Fin (h i lam).toNat) _ => mul_mem_cells (hp t) (hq t)))
      (hn := one_mem_cells _ _)).2 (U.imgAU_rel_EF k α h c Q lam i)
    exact (congrArg (fun z => σc ≫ ψc + z) hsum.symm).trans h1'
  have h2 : ψc ≫ σc = 𝟙 g :=
    (cell_eq_cell_iff (f := g) (g := g) (hm := mul_mem_cells hψ hσ) (hn := one_mem_cells _ _)).2
      (U.neg_sigma'_mul_sigma_sub_one_mem_ideal k α h c Q lam i hd)
  have hite : ∀ t s : Fin (h i lam).toNat,
      (if t = s then (1 : PreCell k (Letter I) (Gen I X (LeftGen I X))) else 0) ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
            [] [] := fun t s => by
    split_ifs
    exacts [one_mem_cells _ _, zero_mem _]
  have h3 : ∀ t s, q t ≫ p s = if t = s then 𝟙 u else 0 := fun t s => by
    have e1 := (cell_eq_cell_iff (f := u) (g := u)
      (hm := mul_mem_cells (mul_mem_cells (hq t)
        (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) s))
        (gen_counit_mem_cells lam [] i []))
      (hn := hite t s)).2 (U.imgAU_phi_mul_pow_mul_counit k α h c Q lam i t s)
    have e2 : q t ≫ p s = cell u u (imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), t⟩))) *
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ (s : ℕ) * gen k α lam [] (Gen.counit i) [])
        (mul_mem_cells (mul_mem_cells (hq t)
          (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) s))
          (gen_counit_mem_cells lam [] i [])) :=
      cell_congr (mul_assoc _ _ _).symm
    have e3 : cell u u (if t = s then 1 else 0) (hite t s) = if t = s then 𝟙 u else 0 := by
      by_cases hts : t = s
      · simp only [if_pos hts]
        rfl
      · simp only [if_neg hts]
        rfl
    exact e2.trans (e1.trans e3)
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have e := comp_eq_zero_of_retracts σc ψc p q h1 h2 h3 n
    have e' := cell_eq_zero_iff.1 e
    rw [mul_assoc]
    exact e'
  · have e := comp_eq_zero_of_retracts' σc ψc p q h1 h2 h3 n
    have e' := cell_eq_zero_iff.1 e
    exact e'

/-- The images of the relations `σ ; χ_n = 0` and `η ; x^n ; ψ = 0` hold in `U`: the summand
`E_i F_i 1_λ` of `F_i E_i 1_λ` is orthogonal to the summands `1_λ`. -/
theorem U.imgAU_chi_psi_orthogonal (lam : X) (i : I) :
    (∀ n : Fin (-h i lam).toNat,
      sigma k α lam i i * imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩))) ∈
        U.rel α h k Q c lam [(1, i), (-1, i)] []) ∧
    ∀ n : Fin (-h i lam).toNat,
      gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) *
        -sigma' k α lam i i ∈ U.rel α h k Q c lam [] [(1, i), (-1, i)] := by
  rcases Nat.eq_zero_or_pos (-h i lam).toNat with h0 | hpos
  · have : IsEmpty (Fin (-h i lam).toNat) := by
      rw [h0]
      infer_instance
    exact ⟨fun n => isEmptyElim n, fun n => isEmptyElim n⟩
  have hd : h i lam ≤ 0 := by omega
  let f : (mk lam : U.Pres k α h c Q) ⟶ mk lam := homMk [(-1, i), (1, i)] (by simp [wordAct])
  let g : (mk lam : U.Pres k α h c Q) ⟶ mk lam := homMk [(1, i), (-1, i)] (by simp [wordAct])
  let u : (mk lam : U.Pres k α h c Q) ⟶ mk lam := 𝟙 _
  have hσ : -sigma' k α lam i i ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [(-1, i), (1, i)] [(1, i), (-1, i)] :=
    neg_mem (sigma'_mem_cells lam i i)
  have hψ : sigma k α lam i i ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [(1, i), (-1, i)] [(-1, i), (1, i)] :=
    sigma_mem_cells lam i i
  have hq : ∀ t : ℕ, gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ t ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam []
          [(-1, i), (1, i)] := fun t =>
    mul_mem_cells (gen_unit_mem_cells lam [] i [])
      (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) t)
  have hp : ∀ t : Fin (-h i lam).toNat,
      imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), t⟩))) ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
            [(-1, i), (1, i)] [] := fun t =>
    imgAU_mem_cells k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), t⟩)))
  let σc : f ⟶ g := cell f g (-sigma' k α lam i i) hσ
  let ψc : g ⟶ f := cell g f (sigma k α lam i i) hψ
  let p : Fin (-h i lam).toNat → (f ⟶ u) := fun t =>
    cell f u (imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), t⟩)))) (hp t)
  let q : Fin (-h i lam).toNat → (u ⟶ f) := fun t =>
    cell u f (gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (t : ℕ))
      (hq t)
  have h1 : σc ≫ ψc + ∑ t, p t ≫ q t = 𝟙 f := by
    have hsum := cell_sum (f := f) (g := f) Finset.univ
      (fun t : Fin (-h i lam).toNat =>
        imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), t⟩))) *
          (gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (t : ℕ)))
      (fun t : Fin (-h i lam).toNat => mul_mem_cells (hp t) (hq t))
    have e0 := U.imgAU_rel_FE k α h c Q lam i
    simp only [mul_assoc] at e0
    have h1' := (cell_eq_cell_iff (f := f) (g := f)
      (hm := add_mem (mul_mem_cells hσ hψ) (Submodule.sum_mem _
        fun (t : Fin (-h i lam).toNat) _ => mul_mem_cells (hp t) (hq t)))
      (hn := one_mem_cells _ _)).2 e0
    exact (congrArg (fun z => σc ≫ ψc + z) hsum.symm).trans h1'
  have h2 : ψc ≫ σc = 𝟙 g :=
    (cell_eq_cell_iff (f := g) (g := g) (hm := mul_mem_cells hψ hσ) (hn := one_mem_cells _ _)).2
      (U.sigma_mul_neg_sigma'_sub_one_mem_ideal k α h c Q lam i hd)
  have hite : ∀ t s : Fin (-h i lam).toNat,
      (if t = s then (1 : PreCell k (Letter I) (Gen I X (LeftGen I X))) else 0) ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
            [] [] := fun t s => by
    split_ifs
    exacts [one_mem_cells _ _, zero_mem _]
  have h3 : ∀ t s, q t ≫ p s = if t = s then 𝟙 u else 0 := fun t s => by
    have e1 := (cell_eq_cell_iff (f := u) (g := u)
      (hm := mul_mem_cells (hq t) (hp s)) (hn := hite t s)).2
      (U.imgAU_unit_mul_pow_mul_chi k α h c Q lam i t s)
    have e3 : cell u u (if t = s then 1 else 0) (hite t s) = if t = s then 𝟙 u else 0 := by
      by_cases hts : t = s
      · simp only [if_pos hts]
        rfl
      · simp only [if_neg hts]
        rfl
    exact e1.trans e3
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have e := comp_eq_zero_of_retracts σc ψc p q h1 h2 h3 n
    have e' := cell_eq_zero_iff.1 e
    exact e'
  · have e := comp_eq_zero_of_retracts' σc ψc p q h1 h2 h3 n
    have e' := cell_eq_zero_iff.1 e
    exact e'

end Bubbles

section Relations

variable {k α h c}

/-- The substitution along `imgAU` sends the generator `ψ_{ij,λ}` to its image. -/
theorem subst_imgAU_psi (lam : X) (i j : I) :
    subst (imgAU k α h c) (psi k h lam i j) = imgAU k α h c (Gen.extra (Sum.inl (i, j, lam))) := by
  rw [psi, subst_imgAU_extra, whisk_nil]

/-- The substitution along `imgAU` sends the generator `φ_{i,λ,n}` to its image. -/
theorem subst_imgAU_phi (lam : X) (i : I) (n : Fin (h i lam).toNat) :
    subst (imgAU k α h c) (phi k h lam i n) =
      imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩))) := by
  rw [phi, subst_imgAU_extra, whisk_nil]

/-- The substitution along `imgAU` sends the generator `χ_{i,λ,n}` to its image. -/
theorem subst_imgAU_chi (lam : X) (i : I) (n : Fin (-h i lam).toNat) :
    subst (imgAU k α h c) (chi k h lam i n) =
      imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩))) := by
  rw [chi, subst_imgAU_extra, whisk_nil]

variable (k α h c)

/-- The 2-functor from Rouquier's 2-category to the 2-category of Khovanov and Lauda respects
the inversion relations: the substitution along `imgAU` sends every relation of
`KacMoody.invRel` to a relation of `U`. -/
theorem U.subst_imgAU_mem_rel_of_mem_invRel (lam : X) (x y : List (Letter I))
    (ρ : PreCell k (Letter I) (Gen I X (InvGen h))) (hρ : ρ ∈ invRel k α h lam x y) :
    subst (imgAU k α h c) ρ ∈ U.rel α h k Q c lam x y := by
  rcases hρ with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
  · rw [map_sub, map_mul, map_one, subst_imgAU_sigma, subst_imgAU_psi, imgAU_psi_of_ne hij]
    exact U.mem_ideal_of_mem_extendedRel (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))
  · rw [map_sub, map_mul, map_one, subst_imgAU_sigma, subst_imgAU_psi, imgAU_psi_of_ne hij]
    exact U.mem_ideal_of_mem_extendedRel (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))))
  · simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, subst_imgAU_sigma,
      subst_imgAU_psi, subst_imgAU_phi, subst_imgAU_gen_dot, subst_imgAU_gen_counit,
      imgAU_psi_self]
    exact U.imgAU_rel_EF k α h c Q lam i
  · simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, subst_imgAU_sigma,
      subst_imgAU_psi, subst_imgAU_chi, subst_imgAU_gen_dot, subst_imgAU_gen_unit,
      imgAU_psi_self]
    exact U.imgAU_rel_FE k α h c Q lam i
  · simp only [map_mul, map_pow, subst_imgAU_psi, subst_imgAU_gen_dot, subst_imgAU_gen_counit,
      imgAU_psi_self]
    exact (U.imgAU_psi_phi_orthogonal k α h c Q lam i).1 n
  · simp only [map_mul, subst_imgAU_sigma, subst_imgAU_phi]
    exact (U.imgAU_psi_phi_orthogonal k α h c Q lam i).2 n
  · simp only [map_mul, map_pow, subst_imgAU_phi, subst_imgAU_gen_dot, subst_imgAU_gen_counit]
    have e := U.imgAU_phi_mul_pow_mul_counit k α h c Q lam i n m
    rwa [if_neg (Ne.symm hmn), sub_zero] at e
  · simp only [map_sub, map_mul, map_one, map_pow, subst_imgAU_phi, subst_imgAU_gen_dot,
      subst_imgAU_gen_counit]
    have e := U.imgAU_phi_mul_pow_mul_counit k α h c Q lam i n n
    rwa [if_pos rfl] at e
  · simp only [map_mul, subst_imgAU_sigma, subst_imgAU_chi]
    exact (U.imgAU_chi_psi_orthogonal k α h c Q lam i).1 n
  · simp only [map_mul, map_pow, subst_imgAU_psi, subst_imgAU_gen_dot, subst_imgAU_gen_unit,
      imgAU_psi_self]
    exact (U.imgAU_chi_psi_orthogonal k α h c Q lam i).2 n
  · simp only [map_mul, map_pow, subst_imgAU_chi, subst_imgAU_gen_dot, subst_imgAU_gen_unit]
    have e := U.imgAU_unit_mul_pow_mul_chi k α h c Q lam i m n
    rwa [if_neg hmn, sub_zero] at e
  · simp only [map_sub, map_mul, map_one, map_pow, subst_imgAU_chi, subst_imgAU_gen_dot,
      subst_imgAU_gen_unit]
    have e := U.imgAU_unit_mul_pow_mul_chi k α h c Q lam i n n
    rwa [if_pos rfl] at e

end Relations

end KacMoody

/-
Multiplicities of words in one colour at a weight that the raising or the lowering letter kills.
-/
import Canon.Lemmas.FoamCategories.Invariance.Multiplicity
import Canon.Lemmas.FoamCategories.Invariance.RetractDecomposition
import Canon.Lemmas.KacMoody.DividedPowerClasses

/-!
# Words in one colour at an extremal weight

Let a linear functor on the shifted endomorphism 1-morphisms of a weight `λ` of `KacMoody.U` send
the shifts of `1_λ` to a triangular family and kill every word whose first acting letter is
`E_{εi}`.  Then the image of `E_{εi}^a E_{-εi}^a 1_λ` is a sum of shifts of the image of `1_λ`
with multiplicity `∏ j < a, [j + 1]_i [ε ⟨h_i, λ⟩ - j]_i`, which is the square of `[a]_i !` for
`a = ε ⟨h_i, λ⟩`: the action on a highest weight vector, with the relation between
`E_i F_i 1_μ` and `F_i E_i 1_μ` at the weights in between.

The exchanges hold for words between any two weights and multiplicities in any triangular family
(`FoamCat.WordMultiplicityIn`); `FoamCat.WordMultiplicity` is the case of the shifts of `1_λ`.

## Main results

* `FoamCat.WordMultiplicity.exchange`: the exchange of two letters of one colour.
* `FoamCat.WordMultiplicity.commute`, `FoamCat.WordMultiplicity.commute_blocks`: different
  colours of opposite directions commute.
* `FoamCat.wordMultiplicity_block`: the multiplicity of such a block inside a word.
* `FoamCat.wordMultiplicity_raise`, `FoamCat.wordMultiplicity_lower`: blocks of unequal lengths.
* `FoamCat.wordMultiplicity_replicate`: the multiplicity of `E_{εi}^a E_{-εi}^a 1_λ`.
* `FoamCat.prod_qInt_mul_qInt_sub`: at `a = ε ⟨h_i, λ⟩` it is the square of the factorial.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup
  LaurentPolynomial

universe u v w u' v'

namespace FoamCat

section Words

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  [Grading (U k α h Q c)] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  {lam mu : X}

/-- All shifts of the word `w` from the weight `lam` to the weight `mu` have, in the target of the
functor, the multiplicity `P` in the family `Y`. -/
def WordMultiplicityIn (G : ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
    Shifted.mk (U.obj k α h Q c mu)) ⥤ D) (Y : ℤ → D) (w : List (Letter I))
    (P : LaurentPolynomial ℤ) : Prop :=
  ∀ (hw : wordAct (act α) w lam = mu) (s : ℤ), HasMultiplicity Y
    (G.obj (Shifted.Hom.mk (homMk w hw : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) s)) (T s * P)

variable (G : ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
    Shifted.mk (U.obj k α h Q c lam)) ⥤ D)

/-- The images of the shifts of the identity 1-morphism of the weight. -/
abbrev unitImage (s : ℤ) : D :=
  G.obj (Shifted.Hom.mk (𝟙 (U.obj k α h Q c lam)) s)

/-- All shifts of the word `w` at the weight have, in the target of the functor, the multiplicity
`P` in shifts of the identity 1-morphism. -/
abbrev WordMultiplicity (w : List (Letter I)) (P : LaurentPolynomial ℤ) : Prop :=
  WordMultiplicityIn G (unitImage G) w P

omit [Linear k D] in
/-- The empty word has multiplicity one. -/
theorem WordMultiplicity.nil : WordMultiplicity G [] 1 := by
  intro hw s
  rw [mul_one]
  exact HasMultiplicity.member s

end Words

section Colour

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {C : QuantumGroup.CartanDatum I}
  {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] {lam mu : X}

/-- The variable of the quantum integers of a colour: `T` to the power `d_i`. -/
noncomputable abbrev colourVar (C : QuantumGroup.CartanDatum I) (i : I) :
    (LaurentPolynomial ℤ)ˣ :=
  (isUnit_T 1).unit ^ C.d i

omit [Field k] [Fact (IsBubbleCompatible α h Q c)] [Category.{v'} D] [Preadditive D] [Linear k D] in
/-- The height of the weight after `m` letters `E_{-εi}`. -/
theorem WordMultiplicity.height_replicate (hα' : ∀ i j, h i (α j) = C.cartan i j) (e : ℤˣ) (i : I)
    (v : List (Letter I)) (m : ℕ) :
    (e : ℤ) * h i (wordAct (act α) (List.replicate m (-e, i) ++ v) lam) =
      (e : ℤ) * h i (wordAct (act α) v lam) - 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, wordAct_cons]
    simp only [act, map_add, map_zsmul, hα', C.cartan_diag, smul_eq_mul, Units.val_neg]
    rcases Int.units_eq_one_or e with rfl | rfl <;>
      (simp only [Units.val_one, Units.val_neg] at ih ⊢; push_cast; linarith)

variable (G : letI := U.grading k α h Q c C hα hQ0 hQ
    ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c mu)) ⥤ D)
  [G.Additive] {Y : ℤ → D} (tri : IsTriangular k Y) (h0 : ∀ t, 𝟙 (Y t) ≠ 0)
include tri h0

/-- The exchange of `E_i` and `F_i` in both directions: if `u v` has multiplicity `R`, then the
multiplicities of `u E_i F_i v` and `u F_i E_i v` differ by `[⟨h_i, μ⟩]_i R`, where `μ` is the
weight after `v`. -/
theorem WordMultiplicity.exchange_aux (i : I) (u v : List (Letter I))
    {P R : LaurentPolynomial ℤ}
    (hR : letI := U.grading k α h Q c C hα hQ0 hQ; WordMultiplicityIn G Y (u ++ v) R) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (WordMultiplicityIn G Y (u ++ (-1, i) :: (1, i) :: v) P →
      WordMultiplicityIn G Y (u ++ (1, i) :: (-1, i) :: v)
        (P + qInt (colourVar C i) (h i (wordAct (act α) v lam)) * R)) ∧
    (WordMultiplicityIn G Y (u ++ (1, i) :: (-1, i) :: v) P →
      WordMultiplicityIn G Y (u ++ (-1, i) :: (1, i) :: v)
        (P - qInt (colourVar C i) (h i (wordAct (act α) v lam)) * R)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hw2 : wordAct (act α) (u ++ (-1, i) :: (1, i) :: v) lam =
      wordAct (act α) (u ++ (1, i) :: (-1, i) :: v) lam := by
    simp [wordAct_append, wordAct_cons, act]
  by_cases hw : wordAct (act α) (u ++ (1, i) :: (-1, i) :: v) lam = mu
  swap
  · exact ⟨fun _ hw' => absurd hw' hw, fun _ hw' => absurd (hw2.symm.trans hw') hw⟩
  set μ := wordAct (act α) v lam with hμ
  have huμ : wordAct (act α) u μ = mu := by
    rw [hμ]
    simpa [wordAct_append, wordAct_cons, act] using hw
  have h1 : μ + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = μ := by
    simp [QuantumGroup.Udot.wtDiv]
  have h2 : μ + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = μ := by
    simp [QuantumGroup.Udot.wtDiv]
  have hn : μ + QuantumGroup.Udot.wtDiv α [] = μ := by simp [QuantumGroup.Udot.wtDiv]
  let x : U.obj k α h Q c lam ⟶ U.obj k α h Q c μ := homMk v hμ.symm
  let y : U.obj k α h Q c μ ⟶ U.obj k α h Q c mu := homMk u huμ
  have eEF : x ≫ U.word k α h Q c [(1, i, 1), (-1, i, 1)] μ μ h1 ≫ y =
      homMk (u ++ (1, i) :: (-1, i) :: v) hw := by
    refine Subtype.ext ?_
    show u ++ plainWord [(1, i, 1), (-1, i, 1)] ++ v = u ++ (1, i) :: (-1, i) :: v
    simp [plainWord]
  have eFE : x ≫ U.word k α h Q c [(-1, i, 1), (1, i, 1)] μ μ h2 ≫ y =
      homMk (u ++ (-1, i) :: (1, i) :: v) (hw2.trans hw) := by
    refine Subtype.ext ?_
    show u ++ plainWord [(-1, i, 1), (1, i, 1)] ++ v = u ++ (-1, i) :: (1, i) :: v
    simp [plainWord]
  let gEF : ℤ → D := fun s =>
    G.obj (Shifted.Hom.mk (x ≫ U.word k α h Q c [(1, i, 1), (-1, i, 1)] μ μ h1 ≫ y) s)
  let gFE : ℤ → D := fun s =>
    G.obj (Shifted.Hom.mk (x ≫ U.word k α h Q c [(-1, i, 1), (1, i, 1)] μ μ h2 ≫ y) s)
  have toEF : ∀ {P' : LaurentPolynomial ℤ}, (∀ s, HasMultiplicity Y (gEF s) (T s * P'))
      ↔ WordMultiplicityIn G Y (u ++ (1, i) :: (-1, i) :: v) P' := by
    intro P'
    simp only [gEF, eEF]
    exact ⟨fun H _ s => H s, fun H s => H hw s⟩
  have toFE : ∀ {P' : LaurentPolynomial ℤ}, (∀ s, HasMultiplicity Y (gFE s) (T s * P'))
      ↔ WordMultiplicityIn G Y (u ++ (-1, i) :: (1, i) :: v) P' := by
    intro P'
    simp only [gFE, eFE]
    exact ⟨fun H _ s => H s, fun H s => H (hw2.trans hw) s⟩
  have hR' : ∀ t, HasMultiplicity Y
      (G.obj (Shifted.Hom.mk (x ≫ U.word k α h Q c [] μ μ hn ≫ y) t)) (T t * R) := fun t => by
    have e : (x ≫ U.word k α h Q c [] μ μ hn ≫ y).1 = u ++ v := by
      show u ++ plainWord [] ++ v = _
      simp [plainWord]
    have hw0 : wordAct (act α) (u ++ v) lam = mu := by rw [wordAct_append, huμ]
    rw [show x ≫ U.word k α h Q c [] μ μ hn ≫ y = homMk (u ++ v) hw0 from Subtype.ext e]
    exact hR hw0 t
  have hsum : ∀ (s : ℤ) (d : ℕ),
      ∑ j : Fin d, T (s + (C.d i : ℤ) * (d - 1 - 2 * ((j : ℕ) : ℤ))) * R =
      T s * (qInt (colourVar C i) (d : ℤ) * R) := fun s d => by
    rw [qInt_T_pow_natCast, ← Fin.sum_univ_eq_sum_range (fun t =>
      (T ((C.d i : ℤ) * (d - 1 - 2 * (t : ℤ))) : LaurentPolynomial ℤ)) d, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [T_add, mul_assoc]
  obtain ⟨d, hd | hd⟩ := (h i μ).eq_nat_or_neg
  · obtain ⟨σ, ψ, p, q, d1, d2, d3, d4, r1, r2, r3⟩ :=
      U.exists_retracts_E_F k α h c Q C hα hQ0 hQ i μ d hd h1 h2 hn
    have Δ := fun s => (retractDecomposition x y
      (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) σ ψ p q d1 d2 d3 d4 r1 r2 r3
      s).mapOption G
    constructor
    · intro hP
      refine toEF.1 fun s => ?_
      have key := HasMultiplicity.of_decomposition (Q := fun o : Option (Fin d) => o.elim
        (T s * P) fun j => T (s + (C.d i : ℤ) * (d - 1 - 2 * ((j : ℕ) : ℤ))) * R) (Δ s)
        (Option.rec (toFE.2 hP s) fun j => hR' _)
      rw [Fintype.sum_option] at key
      simp only [Option.elim] at key
      rw [hsum] at key
      rwa [hd, mul_add]
    · intro hP
      refine toFE.1 fun s => ?_
      have key := HasMultiplicity.sub_of_decomposition (Q := fun j : Fin d =>
        T (s + (C.d i : ℤ) * (d - 1 - 2 * ((j : ℕ) : ℤ))) * R) tri h0 (toEF.2 hP s) (Δ s)
        (fun j => hR' _)
      rw [hsum] at key
      rwa [hd, mul_sub]
  · obtain ⟨σ, ψ, p, q, d1, d2, d3, d4, r1, r2, r3⟩ :=
      U.exists_retracts_F_E k α h c Q C hα hQ0 hQ i μ d hd h1 h2 hn
    have Δ := fun s => (retractDecomposition x y
      (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) σ ψ p q d1 d2 d3 d4 r1 r2 r3
      s).mapOption G
    constructor
    · intro hP
      refine toEF.1 fun s => ?_
      have key := HasMultiplicity.sub_of_decomposition (Q := fun j : Fin d =>
        T (s + (C.d i : ℤ) * (d - 1 - 2 * ((j : ℕ) : ℤ))) * R) tri h0 (toFE.2 hP s) (Δ s)
        (fun j => hR' _)
      rw [hsum] at key
      rwa [hd, qInt_neg, neg_mul, ← sub_eq_add_neg, mul_sub]
    · intro hP
      refine toFE.1 fun s => ?_
      have key := HasMultiplicity.of_decomposition (Q := fun o : Option (Fin d) => o.elim
        (T s * P) fun j => T (s + (C.d i : ℤ) * (d - 1 - 2 * ((j : ℕ) : ℤ))) * R) (Δ s)
        (Option.rec (toEF.2 hP s) fun j => hR' _)
      rw [Fintype.sum_option] at key
      simp only [Option.elim] at key
      rw [hsum] at key
      rwa [hd, qInt_neg, neg_mul, sub_neg_eq_add, mul_add]

/-- **Exchange of two letters of one colour.**  If `u E_{-εi} E_{εi} v` and `u v` have
multiplicities `P` and `R`, then `u E_{εi} E_{-εi} v` has multiplicity
`P + [ε ⟨h_i, μ⟩]_i R`, where `μ` is the weight after `v`. -/
theorem WordMultiplicity.exchange (e : ℤˣ) (i : I) (u v : List (Letter I))
    {P R : LaurentPolynomial ℤ}
    (hP : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicityIn G Y (u ++ (-e, i) :: (e, i) :: v) P)
    (hR : letI := U.grading k α h Q c C hα hQ0 hQ; WordMultiplicityIn G Y (u ++ v) R) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicityIn G Y (u ++ (e, i) :: (-e, i) :: v)
      (P + qInt (colourVar C i) ((e : ℤ) * h i (wordAct (act α) v lam)) * R) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa using (WordMultiplicity.exchange_aux G tri h0 i u v hR).1 hP
  · simp only [neg_neg] at hP ⊢
    simpa [qInt_neg, ← sub_eq_add_neg] using (WordMultiplicity.exchange_aux G tri h0 i u v hR).2 hP

omit [Linear k D] in
omit [G.Additive] tri h0 in
/-- Sideways crossings of different colours are isomorphisms: the words `u E_{εi} E_{-εj} v` and
`u E_{-εj} E_{εi} v` have the same multiplicities. -/
theorem WordMultiplicity.commute {i j : I} (hij : i ≠ j) (e : ℤˣ) (u v : List (Letter I))
    {P : LaurentPolynomial ℤ}
    (hP : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicityIn G Y (u ++ (-e, j) :: (e, i) :: v) P) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicityIn G Y (u ++ (e, i) :: (-e, j) :: v) P := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have key : ∀ (i j : I), i ≠ j →
      (WordMultiplicityIn G Y (u ++ (-1, j) :: (1, i) :: v) P ↔
        WordMultiplicityIn G Y (u ++ (1, i) :: (-1, j) :: v) P) := by
    intro i j hij
    have hw2 : wordAct (act α) (u ++ (-1, j) :: (1, i) :: v) lam =
        wordAct (act α) (u ++ (1, i) :: (-1, j) :: v) lam := by
      simp [wordAct_append, wordAct_cons, act]
      abel_nf
    by_cases hw : wordAct (act α) (u ++ (1, i) :: (-1, j) :: v) lam = mu
    swap
    · exact ⟨fun _ hw' => absurd hw' hw, fun _ hw' => absurd (hw2.symm.trans hw') hw⟩
    set μ := wordAct (act α) v lam with hμ
    set ν := μ + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] with hν
    have h2 : μ + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = ν := by
      rw [hν]
      simp [QuantumGroup.Udot.wtDiv]
      abel
    have hνl : wordAct (act α) u ν = mu := by
      refine Eq.trans ?_ hw
      rw [wordAct_append]
      refine congrArg (wordAct (act α) u) ?_
      simp [hν, hμ, QuantumGroup.Udot.wtDiv, wordAct_cons, act]
      abel
    let x : U.obj k α h Q c lam ⟶ U.obj k α h Q c μ := homMk v hμ.symm
    let y : U.obj k α h Q c ν ⟶ U.obj k α h Q c mu := homMk u hνl
    let f := U.word k α h Q c [(1, i, 1), (-1, j, 1)] μ ν hν.symm
    let g := U.word k α h Q c [(-1, j, 1), (1, i, 1)] μ ν h2
    obtain ⟨e1, e2⟩ := U.sigma_comp_sigma' k α h Q c i j hij μ ν hν.symm h2
    let σ : f ⟶ g := cell f g (sigma k α μ i j) (U.sigma_mem_cells_plainWord k α i j μ)
    let σ' : g ⟶ f := cell g f (sigma' k α μ i j) (U.sigma'_mem_cells_plainWord k α i j μ)
    have hσ : σ ∈ Grading.deg f g 0 :=
      mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (leftDeg C h) hα μ i j)
    have hσ' : σ' ∈ Grading.deg g f 0 :=
      mk_mem_grading_deg _ _ _ (sigma'_mem_homogeneousPart hα μ i j)
    have eEF : x ≫ f ≫ y = homMk (u ++ (1, i) :: (-1, j) :: v) hw := by
      refine Subtype.ext ?_
      show u ++ plainWord [(1, i, 1), (-1, j, 1)] ++ v = u ++ (1, i) :: (-1, j) :: v
      simp [plainWord]
    have eFE : x ≫ g ≫ y = homMk (u ++ (-1, j) :: (1, i) :: v) (hw2.trans hw) := by
      refine Subtype.ext ?_
      show u ++ plainWord [(-1, j, 1), (1, i, 1)] ++ v = u ++ (-1, j) :: (1, i) :: v
      simp [plainWord]
    let φ : ∀ s : ℤ, (Shifted.Hom.mk (x ≫ f ≫ y) s :
        (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ Shifted.mk _) ≅
        Shifted.Hom.mk (x ≫ g ≫ y) s := fun s =>
      ⟨⟨x ◁ σ ▷ y, Grading.mem_of_eq (sub_self s).symm
          (Grading.whiskerLeft_mem x (Grading.whiskerRight_mem y hσ))⟩,
        ⟨x ◁ σ' ▷ y, Grading.mem_of_eq (sub_self s).symm
          (Grading.whiskerLeft_mem x (Grading.whiskerRight_mem y hσ'))⟩,
        Subtype.ext (show x ◁ σ ▷ y ≫ x ◁ σ' ▷ y = 𝟙 (x ≫ f ≫ y) by
          rw [← whiskerLeft_comp, ← comp_whiskerRight, show σ ≫ σ' = 𝟙 f from e1,
            id_whiskerRight, whiskerLeft_id]),
        Subtype.ext (show x ◁ σ' ▷ y ≫ x ◁ σ ▷ y = 𝟙 (x ≫ g ≫ y) by
          rw [← whiskerLeft_comp, ← comp_whiskerRight, show σ' ≫ σ = 𝟙 g from e2,
            id_whiskerRight, whiskerLeft_id])⟩
    have hM : ∀ {z z' : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu}, z = z' → ∀ s : ℤ,
        HasMultiplicity Y (G.obj (Shifted.Hom.mk z' s)) (T s * P) →
        HasMultiplicity Y (G.obj (Shifted.Hom.mk z s)) (T s * P) :=
      fun e _ H => e ▸ H
    constructor
    · intro H _ s
      exact hM eEF.symm s (HasMultiplicity.of_iso (G.mapIso (φ s)) (hM eFE s (H _ s)))
    · intro H _ s
      exact hM eFE.symm s (HasMultiplicity.of_iso (G.mapIso (φ s)).symm (hM eEF s (H _ s)))
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact (key i j hij).1 hP
  · simp only [neg_neg] at hP ⊢
    exact (key j i hij.symm).2 hP

omit [Linear k D] in
omit [G.Additive] tri h0 in
/-- Blocks of different colours and opposite directions commute. -/
theorem WordMultiplicity.commute_blocks {i j : I} (hij : i ≠ j) (e : ℤˣ) (a b : ℕ)
    (u v : List (Letter I)) {P : LaurentPolynomial ℤ}
    (hP : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicityIn G Y
        (u ++ (List.replicate b (-e, j) ++ (List.replicate a (e, i) ++ v))) P) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicityIn G Y
      (u ++ (List.replicate a (e, i) ++ (List.replicate b (-e, j) ++ v))) P := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  -- one letter past a block
  have one : ∀ (b : ℕ) (u v : List (Letter I)),
      WordMultiplicityIn G Y (u ++ (List.replicate b (-e, j) ++ (e, i) :: v)) P →
      WordMultiplicityIn G Y (u ++ (e, i) :: (List.replicate b (-e, j) ++ v)) P := by
    intro b
    induction b with
    | zero => exact fun u v hP => by simpa using hP
    | succ b ih =>
      intro u v hP
      have h1 := ih (u ++ [(-e, j)]) v (by simpa [List.replicate_succ] using hP)
      have h2 := WordMultiplicity.commute G hij e u (List.replicate b (-e, j) ++ v)
        (by simpa using h1)
      simpa [List.replicate_succ] using h2
  induction a generalizing u v with
  | zero => simpa using hP
  | succ a ih =>
    have h1 := one b u (List.replicate a (e, i) ++ v) (by simpa [List.replicate_succ] using hP)
    have h2 := ih (u ++ [(e, i)]) v (by simpa using h1)
    simpa [List.replicate_succ] using h2

/-- One letter `E_{εi}` past `E_{-εi}^(b + 1)` at a weight `μ` that it kills: if `u E_{-εi}^b v`
has multiplicity `P`, then `u E_{εi} E_{-εi}^(b + 1) v` has multiplicity
`[b + 1]_i [ε ⟨h_i, μ⟩ - b]_i P`. -/
theorem wordMultiplicity_step (e : ℤˣ) (i : I) (v : List (Letter I))
    (hkill : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ u : List (Letter I), WordMultiplicityIn G Y (u ++ (e, i) :: v) 0) (b : ℕ)
    (u : List (Letter I)) {P : LaurentPolynomial ℤ}
    (hP : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicityIn G Y (u ++ (List.replicate b (-e, i) ++ v)) P) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicityIn G Y (u ++ (e, i) :: (List.replicate (b + 1) (-e, i) ++ v))
      (qInt (colourVar C i) ((b : ℤ) + 1) *
        qInt (colourVar C i) ((e : ℤ) * h i (wordAct (act α) v lam) - b) * P) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  set r : ℤ := (e : ℤ) * h i (wordAct (act α) v lam) with hr
  induction b generalizing u P with
  | zero =>
    have hP0 : WordMultiplicityIn G Y (u ++ (-e, i) :: (e, i) :: v) 0 := by
      simpa using hkill (u ++ [(-e, i)])
    have := WordMultiplicity.exchange G tri h0 e i u v hP0
      (by simpa using hP : WordMultiplicityIn G Y (u ++ v) P)
    simpa [← hr] using this
  | succ b ih =>
    have hP' : WordMultiplicityIn G Y ((u ++ [(-e, i)]) ++ (List.replicate b (-e, i) ++ v)) P := by
      simpa [List.replicate_succ] using hP
    have hmid : WordMultiplicityIn G Y
        (u ++ (-e, i) :: (e, i) :: (List.replicate (b + 1) (-e, i) ++ v))
        (qInt (colourVar C i) ((b : ℤ) + 1) * qInt (colourVar C i) (r - b) * P) := by
      simpa using ih (u ++ [(-e, i)]) hP'
    have := WordMultiplicity.exchange G tri h0 e i u
      (List.replicate (b + 1) (-e, i) ++ v) hmid hP
    rw [WordMultiplicity.height_replicate hα, ← hr] at this
    have hid : qInt (colourVar C i) ((b : ℤ) + 1) * qInt (colourVar C i) (r - b) * P +
        qInt (colourVar C i) (r - 2 * ((b + 1 : ℕ) : ℤ)) * P =
        qInt (colourVar C i) (((b + 1 : ℕ) : ℤ) + 1) *
          qInt (colourVar C i) (r - ((b + 1 : ℕ) : ℤ)) * P := by
      have hc := qInt_mul_qInt_sub_cyclic (colourVar C i) ((b : ℤ) + 2) ((b : ℤ) + 1)
        (2 * ((b : ℤ) + 1) - r)
      rw [show ((b : ℤ) + 1) - (2 * ((b : ℤ) + 1) - r) = r - ((b : ℤ) + 1) by ring,
        show 2 * ((b : ℤ) + 1) - r - ((b : ℤ) + 2) = -(r - b) by ring,
        show ((b : ℤ) + 2) - ((b : ℤ) + 1) = 1 by ring,
        show 2 * ((b : ℤ) + 1) - r = -(r - 2 * ((b : ℤ) + 1)) by ring,
        qInt_neg, qInt_neg, qInt_one] at hc
      push_cast
      rw [show (b : ℤ) + 1 + 1 = (b : ℤ) + 2 by ring]
      linear_combination (-P) * hc
    rw [hid] at this
    simpa [List.replicate_succ] using this

/-- **Raising past a longer block.**  If the words that continue `v` by `E_{εi}` are killed and
`p E_{-εi}^D v` has multiplicity `R`, then `p E_{εi}^N E_{-εi}^(D + N) v` has multiplicity
`∏ j < N, [D + j + 1]_i [ε ⟨h_i, μ⟩ - D - j]_i` times `R`, `μ` the weight after `v`. -/
theorem wordMultiplicity_raise (e : ℤˣ) (i : I) (v : List (Letter I))
    (hkill : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ u : List (Letter I), WordMultiplicityIn G Y (u ++ (e, i) :: v) 0) (D' : ℕ)
    (p : List (Letter I)) {R : LaurentPolynomial ℤ}
    (hR : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicityIn G Y (p ++ (List.replicate D' (-e, i) ++ v)) R) (N : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicityIn G Y
      (p ++ (List.replicate N (e, i) ++ (List.replicate (D' + N) (-e, i) ++ v)))
      ((∏ j ∈ Finset.range N, qInt (colourVar C i) ((D' : ℤ) + j + 1) *
        qInt (colourVar C i) ((e : ℤ) * h i (wordAct (act α) v lam) - D' - j)) * R) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  induction N with
  | zero => simpa using hR
  | succ N ih =>
    have := wordMultiplicity_step G tri h0 e i v hkill (D' + N) (p ++ List.replicate N (e, i))
      (by simpa using ih)
    rw [Finset.prod_range_succ, mul_comm (∏ j ∈ Finset.range N, _), mul_assoc, sub_sub]
    simpa [List.replicate_succ' (n := N) (a := (e, i)), add_assoc] using this

/-- A block `E_{εi}^a E_{-εi}^a` at the weight `μ` after the letters `v`, in a context `p`, `v`:
if the words that continue `v` by `E_{εi}` are killed and `p v` has multiplicity `R`, then
`p E_{εi}^a E_{-εi}^a v` has multiplicity `∏ j < a, [j + 1]_i [ε ⟨h_i, μ⟩ - j]_i` times `R`. -/
theorem wordMultiplicity_block (e : ℤˣ) (i : I) (v : List (Letter I))
    (hkill : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ u : List (Letter I), WordMultiplicityIn G Y (u ++ (e, i) :: v) 0) (p : List (Letter I))
    {R : LaurentPolynomial ℤ}
    (hR : letI := U.grading k α h Q c C hα hQ0 hQ; WordMultiplicityIn G Y (p ++ v) R) (a : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicityIn G Y (p ++ (List.replicate a (e, i) ++ (List.replicate a (-e, i) ++ v)))
      ((∏ j ∈ Finset.range a, qInt (colourVar C i) ((j : ℤ) + 1) *
        qInt (colourVar C i) ((e : ℤ) * h i (wordAct (act α) v lam) - j)) * R) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  simpa using wordMultiplicity_raise G tri h0 e i v hkill 0 p (by simpa using hR) a

/-- **A letter past a block.**  If `u E_{-εi} E_{εi}^(N + 1) w` and `u E_{εi}^N w` have
multiplicities `P` and `R`, then `u E_{εi}^(N + 1) E_{-εi} w` has multiplicity
`P + [N + 1]_i [ε ⟨h_i, μ⟩ + N]_i R`, `μ` the weight after `w`. -/
theorem WordMultiplicity.exchange_power (e : ℤˣ) (i : I) (N : ℕ) (u w : List (Letter I))
    {P R : LaurentPolynomial ℤ}
    (hP : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicityIn G Y (u ++ (-e, i) :: (List.replicate (N + 1) (e, i) ++ w)) P)
    (hR : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicityIn G Y (u ++ (List.replicate N (e, i) ++ w)) R) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicityIn G Y (u ++ (List.replicate (N + 1) (e, i) ++ (-e, i) :: w))
      (P + qInt (colourVar C i) ((N : ℤ) + 1) *
        qInt (colourVar C i) ((e : ℤ) * h i (wordAct (act α) w lam) + N) * R) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  induction N generalizing w with
  | zero =>
    simpa using WordMultiplicity.exchange G tri h0 e i u w (by simpa using hP)
      (by simpa using hR)
  | succ N ih =>
    have h1 := ih ((e, i) :: w)
      (by simpa [List.replicate_succ' (n := N + 1) (a := (e, i))] using hP)
      (by simpa [List.replicate_succ' (n := N) (a := (e, i))] using hR)
    have h2 := WordMultiplicity.exchange G tri h0 e i (u ++ List.replicate (N + 1) (e, i)) w
      (by simpa using h1) (by simpa using hR)
    set H : ℤ := (e : ℤ) * h i (wordAct (act α) w lam) with hH
    have hHe : (e : ℤ) * h i (act α (e, i) (wordAct (act α) w lam)) = H + 2 := by
      rw [hH]
      simp only [act, map_add, map_zsmul, hα, C.cartan_diag, smul_eq_mul]
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        (simp only [Units.val_one, Units.val_neg]; ring)
    rw [hHe] at h2
    have hid : qInt (colourVar C i) ((N : ℤ) + 1) * qInt (colourVar C i) (H + 2 + N) +
        qInt (colourVar C i) H =
        qInt (colourVar C i) (((N + 1 : ℕ) : ℤ) + 1) *
          qInt (colourVar C i) (H + ((N + 1 : ℕ) : ℤ)) := by
      have hc := qInt_mul_qInt_sub_cyclic (colourVar C i) ((N : ℤ) + 1) ((N : ℤ) + 2) (-H)
      rw [show ((N : ℤ) + 2) - -H = H + 2 + N by ring,
        show -H - ((N : ℤ) + 1) = -(H + ((N : ℤ) + 1)) by ring,
        show ((N : ℤ) + 1) - ((N : ℤ) + 2) = -1 by ring, qInt_neg, qInt_neg, qInt_neg,
        qInt_one] at hc
      push_cast
      rw [show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring]
      linear_combination hc
    rw [← hid, add_mul, ← add_assoc]
    simpa [List.replicate_succ' (n := N + 1) (a := (e, i))] using h2

/-- **Lowering to a shorter block.**  If the words that continue `v` by `E_{εi}^(K + 1)` are
killed and `p E_{εi}^K v` has multiplicity `R`, then `p E_{εi}^(K + M) E_{-εi}^M v` has
multiplicity `∏ j < M, [K + j + 1]_i [ε ⟨h_i, μ⟩ + K - j]_i` times `R`, `μ` the weight after
`v`. -/
theorem wordMultiplicity_lower (e : ℤˣ) (i : I) (v : List (Letter I)) (K M : ℕ)
    (hkill : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ u : List (Letter I),
        WordMultiplicityIn G Y (u ++ (List.replicate (K + 1) (e, i) ++ v)) 0)
    (p : List (Letter I)) {R : LaurentPolynomial ℤ}
    (hR : letI := U.grading k α h Q c C hα hQ0 hQ
      WordMultiplicityIn G Y (p ++ (List.replicate K (e, i) ++ v)) R) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicityIn G Y
      (p ++ (List.replicate (K + M) (e, i) ++ (List.replicate M (-e, i) ++ v)))
      ((∏ j ∈ Finset.range M, qInt (colourVar C i) ((K : ℤ) + j + 1) *
        qInt (colourVar C i) ((e : ℤ) * h i (wordAct (act α) v lam) + K - j)) * R) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  induction M generalizing K p R with
  | zero => simpa using hR
  | succ M ih =>
    have hzero : WordMultiplicityIn G Y ((p ++ [(-e, i)]) ++
        (List.replicate (K + 1 + M) (e, i) ++ (List.replicate M (-e, i) ++ v))) 0 := by
      simpa using ih (K + 1)
        (fun u => by simpa [List.replicate_succ] using hkill (u ++ [(e, i)]))
        (p ++ [(-e, i)]) (R := 0) (hkill (p ++ [(-e, i)]))
    have h1 := WordMultiplicity.exchange_power G tri h0 e i (K + M) p
      (List.replicate M (-e, i) ++ v) (P := 0)
      (by simpa [show K + 1 + M = K + M + 1 by omega] using hzero) (ih K hkill p hR)
    rw [WordMultiplicity.height_replicate hα, zero_add] at h1
    rw [Finset.prod_range_succ, mul_comm (∏ j ∈ Finset.range M, _), mul_assoc]
    simpa [List.replicate_succ (n := M) (a := (-e, i)), ← add_assoc,
      show ∀ x : ℤ, x - 2 * (M : ℤ) + ((K : ℤ) + M) = x + K - M by intro x; ring] using h1

end Colour

section Loops

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {C : QuantumGroup.CartanDatum I}
  {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] {lam : X}
  (G : letI := U.grading k α h Q c C hα hQ0 hQ
    ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c lam)) ⥤ D)
  [G.Additive] (tri : IsTriangular k (letI := U.grading k α h Q c C hα hQ0 hQ; unitImage G))
  (h0 : letI := U.grading k α h Q c C hα hQ0 hQ; ∀ t, 𝟙 (unitImage G t) ≠ 0)
include tri h0

/-- `E_{εi}^a E_{-εi}^a 1_λ`, for a functor that kills the words that begin with `E_{εi}`, has
multiplicity `∏ j < a, [j + 1]_i [ε ⟨h_i, λ⟩ - j]_i`. -/
theorem wordMultiplicity_replicate (e : ℤˣ) (i : I)
    (hkill : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ u : List (Letter I), WordMultiplicity G (u ++ [(e, i)]) 0) (a : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    WordMultiplicity G (List.replicate a (e, i) ++ List.replicate a (-e, i))
      (∏ j ∈ Finset.range a,
        qInt (colourVar C i) ((j : ℤ) + 1) * qInt (colourVar C i) ((e : ℤ) * h i lam - j)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  simpa [wordAct_nil] using
    wordMultiplicity_block G tri h0 e i [] hkill [] (WordMultiplicity.nil G) a

end Loops

/-- The product `∏ j < a, [j + 1] [a - j]` is the square of the quantum factorial. -/
theorem prod_qInt_mul_qInt_sub {R : Type*} [CommRing R] (x : Rˣ) (a : ℕ) :
    ∏ j ∈ Finset.range a, qInt x ((j : ℤ) + 1) * qInt x ((a : ℤ) - j) =
      qFactorial x a * qFactorial x a := by
  rw [Finset.prod_mul_distrib]
  refine congrArg (qFactorial x a * ·) ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  exact congrArg (qInt x) (by push_cast; ring)

end FoamCat

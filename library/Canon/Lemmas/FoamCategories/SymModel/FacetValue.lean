/-
Decorations and their signed box sums in the colouring model.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.FoamCategories.SymModel.FoamPieces
import Canon.Lemmas.FoamCategories.SymModel.SylvesterSum

/-!
# Decorations in the colouring model

* `FoamCat.SymModel.facetValue`: the value of a symmetric function on a coloured facet.
* `FoamCat.SymModel.stateOp_facetDecor`: a decoration multiplies a path by its value.
* `FoamCat.SymModel.facetValue_columnSchur`: a Schur function as a determinant.
* `FoamCat.SymModel.sum_boxPartitions_eq_discriminant`: the sum over the box is the product of
  the differences.
* `FoamCat.SymModel.stateOp_boxSum`: the value of a box sum of decorations.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp JacobiTrudi

variable {n : ℕ} {K : Type*} [Field K] (x : Fin n → K)

/-- The value of a polynomial in `e₁, …, e_a` on a facet with the pigments `S`. -/
noncomputable def facetValue {a : ℕ} (S : Finset (Fin n)) : MvPolynomial (Fin a) K →ₐ[K] K :=
  MvPolynomial.aeval fun j => elemOn x S (j + 1)

/-- A product of foams that multiply a path by scalars multiplies it by their product. -/
theorem stateOp_prod_eq_smul {ι : Type*} (l : List ι) (f : ι → FoamCell K) (r : ι → K)
    {v : List (List (Finset (Fin n))) →₀ K}
    (h : ∀ i ∈ l, stateOp (foamLoc x) (f i) v = r i • v) :
    stateOp (foamLoc x) ((l.map f).prod) v = (l.map r).prod • v := by
  induction l with
  | nil => simp [stateOp_one]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, stateOp_mul, LinearMap.comp_apply,
      h i List.mem_cons_self, map_smul, ih fun j hj => h j (List.mem_cons_of_mem _ hj), smul_smul,
      List.map_cons, List.prod_cons]

/-- A power of a foam that multiplies a path by a scalar. -/
theorem stateOp_pow_eq_smul (m : FoamCell K) (r : K) {v : List (List (Finset (Fin n))) →₀ K}
    (h : stateOp (foamLoc x) m v = r • v) (d : ℕ) :
    stateOp (foamLoc x) (m ^ d) v = r ^ d • v := by
  induction d with
  | zero => simp [stateOp_one]
  | succ d ih => rw [pow_succ, stateOp_mul, LinearMap.comp_apply, ih, map_smul, h, smul_smul,
      pow_succ]

variable {L R : List ℕ} {CL CR : List (Finset (Fin n))}

/-- **A decoration multiplies by its value.** -/
theorem stateOp_facetDecor (hL : CL.map Finset.card = L) {S : Finset (Fin n)} {a : ℕ}
    (hS : S.card = a) (P : MvPolynomial (Fin a) K) :
    stateOp (foamLoc x) (facetDecor K L a R P) (single (pathOf [CL ++ [S] ++ CR]) 1) =
      facetValue x S P • single (pathOf [CL ++ [S] ++ CR]) (1 : K) := by
  rw [facetDecor, map_sum, LinearMap.sum_apply, facetValue, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', Finset.sum_smul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, LinearMap.smul_apply,
    stateOp_prod_eq_smul x _ _ (fun j : Fin a => elemOn x S ((j : ℕ) + 1) ^ d j) fun j _ =>
      stateOp_pow_eq_smul x _ _ (stateOp_dot x hL hS j) (d j),
    smul_smul, Algebra.algebraMap_self, RingHom.id_apply, ← Fin.prod_univ_def]

/-- The value of an elementary symmetric function at any integer. -/
theorem facetValue_elemSymm {S : Finset (Fin n)} {a : ℕ} (hS : S.card = a) (z : ℤ) :
    facetValue x S (elemSymm K a z) = extend (elemOn x S) z := by
  rw [elemSymm]
  split_ifs with h₀ h₁
  · subst h₀
    simp [extend]
  · rw [facetValue, MvPolynomial.aeval_X, extend, if_pos (le_of_lt h₁.1)]
    congr 1
    simp only
    omega
  · rw [map_zero]
    rcases lt_or_ge z 0 with hz | hz
    · rw [extend_of_neg _ hz]
    · rw [extend, if_pos hz, elemOn_eq_zero x S (by omega)]

/-- The value of a Schur function given by its column lengths. -/
theorem facetValue_columnSchur {S : Finset (Fin n)} {a r : ℕ} (hS : S.card = a) (c : Fin r → ℕ) :
    facetValue x S (columnSchur K a c) = jtDet (elemOn x S) c := by
  rw [columnSchur, jtDet, AlgHom.map_det]
  congr 1
  ext i j
  simp [facetValue_elemSymm x hS]

/-- The column lengths decrease. -/
theorem colLengths_antitone {r : ℕ} (α : Fin r → ℕ) (w : ℕ) : Antitone (colLengths α w) := by
  intro i j hij
  refine Finset.card_le_card fun q hq => ?_
  simp only [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, lt_of_le_of_lt (Fin.le_def.1 hij) hq.2⟩

/-- The column lengths are at most the number of rows. -/
theorem colLengths_le {r : ℕ} (α : Fin r → ℕ) (w : ℕ) (j : Fin w) : colLengths α w j ≤ r :=
  (Finset.card_le_univ _).trans (Fintype.card_fin r).le

/-- The column lengths add up to the parts. -/
theorem sum_colLengths {r w : ℕ} (α : Fin r → ℕ) (h : ∀ i, α i ≤ w) :
    ∑ j, colLengths α w j = ∑ i, α i := by
  simp only [colLengths, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter,
    show (Finset.univ.filter fun j : Fin w => (j : ℕ) < α i) =
      (Finset.univ : Finset (Fin (α i))).map (Fin.castLEEmb (h i)) by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hj => ⟨⟨j, hj⟩, Fin.ext rfl⟩, fun ⟨q, hq⟩ => by rw [← hq]; exact q.2⟩,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Dual Cauchy over the partitions of a box.** -/
theorem sum_boxPartitions_eq_discriminant {A B : Finset (Fin n)} {a b : ℕ} (hA : A.card = a)
    (hB : B.card = b) :
    ∑ α ∈ boxPartitions a b, (-1 : K) ^ (a * b - ∑ i, (α i : ℕ)) *
        (jtDet (elemOn x A) (colLengths (fun i => (α i : ℕ)) b) *
          jtDet (elemOn x B) fun i : Fin a => b - (α i.rev : ℕ)) =
      discriminant x A B := by
  rw [discriminant_eq_sum_elem x hA hB]
  have hpos : ∀ α ∈ boxPartitions a b, StrictMono fun k : Fin a =>
      (⟨(α k.rev : ℕ) + k, by have := (α k.rev).isLt; have := k.isLt; omega⟩ : Fin (a + b)) := by
    intro α hα i j hij
    rw [boxPartitions, Finset.mem_filter] at hα
    have h := hα.2 _ _ (Fin.rev_le_rev.2 hij.le)
    simp only [Fin.lt_def, Fin.le_def] at hij h ⊢
    omega
  refine Finset.sum_bij (fun α hα =>
    (⟨Finset.univ.image fun k : Fin a =>
        (⟨(α k.rev : ℕ) + k, by have := (α k.rev).isLt; have := k.isLt; omega⟩ : Fin (a + b)),
      by rw [Finset.card_image_of_injective _ (hpos α hα).injective, Finset.card_univ,
        Fintype.card_fin]⟩ : {T : Finset (Fin (a + b)) // T.card = a}))
    (fun _ _ => Finset.mem_univ _) (fun α hα β hβ h => ?_) (fun T _ => ?_) fun α hα => ?_
  · have h' := congrArg Subtype.val h
    simp only at h'
    have hcard : (Finset.univ.image fun k : Fin a =>
        (⟨(β k.rev : ℕ) + k, by have := (β k.rev).isLt; have := k.isLt; omega⟩ :
          Fin (a + b))).card = a := by
      rw [Finset.card_image_of_injective _ (hpos β hβ).injective, Finset.card_univ,
        Fintype.card_fin]
    have e := (Finset.orderEmbOfFin_unique hcard
      (fun k => h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) (hpos α hα)).trans
      (Finset.orderEmbOfFin_unique hcard
        (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) (hpos β hβ)).symm
    funext i
    have ei := congrArg Fin.val (congrFun e i.rev)
    simp only [Fin.rev_rev] at ei
    exact Fin.ext (by omega)
  · have ht := le_and_le_of_strictMono _ (T.1.orderEmbOfFin T.2).strictMono
    have hα : (fun i : Fin a => (⟨((T.1.orderEmbOfFin T.2 i.rev : Fin (a + b)) : ℕ) - i.rev,
        by have := ht i.rev; omega⟩ : Fin (b + 1))) ∈ boxPartitions a b := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i j hij => ?_⟩
      have h := (ht i.rev).1
      have h' := (ht j.rev).1
      have hf : ∀ (d : ℕ) (p q : Fin a), (q : ℕ) = p + d →
          ((T.1.orderEmbOfFin T.2 p : Fin (a + b)) : ℕ) + d ≤ T.1.orderEmbOfFin T.2 q := by
        intro d
        induction d with
        | zero => intro p q e; rw [show p = q from Fin.ext (by omega)]; omega
        | succ d ih =>
          intro p q e
          have h₁ := ih p ⟨p + d, by omega⟩ rfl
          have h₂ := (T.1.orderEmbOfFin T.2).strictMono
            (show (⟨p + d, by omega⟩ : Fin a) < q from Fin.lt_def.2 (by simp only; omega))
          rw [Fin.lt_def] at h₂
          omega
      have hle := Fin.rev_le_rev.2 hij
      rw [Fin.le_def] at hle ⊢
      have := hf _ j.rev i.rev (Nat.add_sub_cancel' hle).symm
      simp only
      omega
    refine ⟨_, hα, Subtype.ext ?_⟩
    simp only [Fin.rev_rev]
    refine Eq.trans ?_ (Finset.image_orderEmbOfFin_univ T.1 T.2)
    refine Finset.image_congr fun k _ => Fin.ext ?_
    have := ht k
    simp only
    omega
  · set T : {T : Finset (Fin (a + b)) // T.card = a} := ⟨Finset.univ.image fun k : Fin a =>
        (⟨(α k.rev : ℕ) + k, by have := (α k.rev).isLt; have := k.isLt; omega⟩ : Fin (a + b)),
      by rw [Finset.card_image_of_injective _ (hpos α hα).injective, Finset.card_univ,
        Fintype.card_fin]⟩ with hT
    have hl : ∀ k, (splitColumns T (Sum.inl k) : ℕ) = (α k.rev : ℕ) + k := fun k => by
      have e := congrFun (Finset.orderEmbOfFin_unique T.2
        (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) (hpos α hα)) k
      rw [splitColumns, finSumEquivOfFinset_inl, ← e]
    have hanti : ∀ i j : Fin a, i ≤ j → α j ≤ α i := (Finset.mem_filter.1 hα).2
    set c := colLengths (fun i => (α i : ℕ)) b with hc
    have hca : ∀ s, c s ≤ a := colLengths_le _ _
    have hsum : ∑ i, (α i : ℕ) ≤ a * b :=
      (Finset.sum_le_sum (g := fun _ => b) fun i _ => Nat.lt_succ_iff.1 (α i).2).trans (by simp)
    have hr : ∀ s, (splitColumns T (Sum.inr s) : ℕ) = a + s - c s := fun s => by
      have hTc : T.1ᶜ.card = b := by
        rw [Finset.card_compl, T.2, Fintype.card_fin, Nat.add_sub_cancel_left]
      have e := congrFun (Finset.orderEmbOfFin_unique hTc
        (f := fun s : Fin b => (⟨a + s - c s, by have := s.isLt; omega⟩ : Fin (a + b)))
        (fun s => ?_) fun s s' hss => ?_) s
      · rw [splitColumns, finSumEquivOfFinset_inr, ← e]
      · rw [Finset.mem_compl, hT]
        intro h
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
        have hk' := congrArg Fin.val hk
        simp only at hk'
        have hcs := hca s
        rcases lt_or_ge (s : ℕ) (α k.rev : ℕ) with h1 | h1
        · have : (k.rev : ℕ) + 1 ≤ c s := by
            refine le_trans (le_of_eq ?_)
              (Finset.card_le_card (s := Finset.Iic k.rev) fun q hq => ?_)
            · rw [Fin.card_Iic]
            · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le h1 ?_⟩
              exact Fin.le_def.1 (hanti _ _ (Finset.mem_Iic.1 hq))
          rw [Fin.val_rev] at this
          omega
        · have : c s ≤ (k.rev : ℕ) := by
            refine le_trans (Finset.card_le_card (t := Finset.Iio k.rev) fun q hq => ?_)
              (le_of_eq (Fin.card_Iio _))
            rw [Finset.mem_Iio]
            by_contra hq'
            have h2 := Fin.le_def.1 (hanti _ _ (not_lt.1 hq'))
            have h3 : (s : ℕ) < (α q : ℕ) := (Finset.mem_filter.1 hq).2
            omega
          rw [Fin.val_rev] at this
          omega
      · rw [Fin.lt_def] at hss ⊢
        have := colLengths_antitone (fun i => (α i : ℕ)) b (Fin.le_def.2 hss.le)
        have := hca s'
        simp only [← hc] at *
        omega
    have eB : (fun i : Fin a => b - (α i.rev : ℕ)) = sylvesterParts T := funext fun k => by
      rw [sylvesterParts, hl]
      omega
    have eA : c = sylvesterPartsCompl T := funext fun s => by
      rw [sylvesterPartsCompl, hr]
      have := hca s
      omega
    rw [← eA, ← eB, eq_comm]
    have e₁ : ∑ k, ((splitColumns T (Sum.inl k) : ℕ) - k) = ∑ i, (α i : ℕ) := by
      rw [← Equiv.sum_comp Fin.revPerm fun i => (α i : ℕ)]
      exact Finset.sum_congr rfl fun k _ => by rw [hl]; simp
    have e₂ : ∑ i : Fin a, (b - (α i.rev : ℕ)) + ∑ i, (α i : ℕ) = a * b := by
      rw [← Equiv.sum_comp Fin.revPerm fun i => (α i : ℕ), ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun i _ => show (b - (α i.rev : ℕ)) + (α (Fin.revPerm i) : ℕ) = b by
        have := (α i.rev).isLt
        simp only [Fin.revPerm_apply]
        omega]
      simp
    rw [e₁, hc, sum_colLengths _ fun i => Nat.lt_succ_iff.1 (α i).2,
      show ∑ i, (α i : ℕ) + ∑ i : Fin a, (b - (α i.rev : ℕ)) + ∑ i, (α i : ℕ) =
        (a * b - ∑ i, (α i : ℕ)) + 2 * ∑ i, (α i : ℕ) by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]

/-- **A box sum of decorations** multiplies by the product of the differences. -/
theorem stateOp_boxSum {A B : Finset (Fin n)} {a b : ℕ} (hA : A.card = a) (hB : B.card = b)
    (f : MvPolynomial (Fin a) K → MvPolynomial (Fin b) K → FoamCell K)
    {v w : List (List (Finset (Fin n))) →₀ K}
    (hf : ∀ P Q, stateOp (foamLoc x) (f P Q) v = (facetValue x A P * facetValue x B Q) • w) :
    stateOp (foamLoc x) (boxSum K a b f) v = discriminant x A B • w := by
  rw [boxSum, map_sum, LinearMap.sum_apply, ← sum_boxPartitions_eq_discriminant x hA hB,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, LinearMap.smul_apply, hf, facetValue_columnSchur x hA, facetValue_columnSchur x hB,
    smul_smul]

end FoamCat.SymModel

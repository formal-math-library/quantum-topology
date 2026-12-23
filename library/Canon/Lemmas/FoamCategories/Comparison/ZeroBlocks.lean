/-
Blocks of zero rows counted.
-/
import Canon.Lemmas.FoamCategories.Comparison.ConstantFactor
import Canon.Lemmas.FoamCategories.Comparison.LinkFactor
import Canon.Lemmas.FoamCategories.Comparison.UnitModel

/-!
# Blocks of zero rows counted

A factor of zero rows gives one shifted copy of the other factors for each set of its rows.  For
blocks of `n` rows of degrees `2, …, 2 n` the copies are those of the straight web of labels `n`,
and the two blocks left by a pair of turns are one such block up to a shift.

* `FoamCat.ColouredKR.HasShifts`: a list of factors that gives shifted copies.
* `FoamCat.ColouredKR.Factor.link_zero`: a link from `0` to `0` has zero rows.
* `FoamCat.ColouredKR.nonempty_piEquiv_zeroBlocks`: **the count**.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial Koszul

/-- The sets of the disjoint union of a family are the families of sets. -/
def finsetSigmaEquiv {ι : Type} [Fintype ι] [DecidableEq ι] (β : ι → Type) [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] : Finset (Σ i, β i) ≃ ∀ i, Finset (β i) where
  toFun S i := Finset.univ.filter fun r => ⟨i, r⟩ ∈ S
  invFun f := Finset.univ.sigma f
  left_inv S := by ext ⟨i, r⟩; simp
  right_inv f := by funext i; ext r; simp

/-- Families over a product are families of families. -/
def piProdEquiv (R : Type) [Semiring R] {α β : Type} (M : α → β → Type)
    [∀ a b, AddCommMonoid (M a b)] [∀ a b, Module R (M a b)] :
    (∀ a b, M a b) ≃ₗ[R] ∀ x : α × β, M x.1 x.2 where
  toFun f x := f x.1 x.2
  invFun g a b := g (a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two arguments of a family exchanged. -/
def piSwapEquiv (R : Type) [Semiring R] {α β : Type} (M : α → β → Type)
    [∀ a b, AddCommMonoid (M a b)] [∀ a b, Module R (M a b)] :
    (∀ a b, M a b) ≃ₗ[R] ∀ b a, M a b where
  toFun f b a := f a b
  invFun g a b := g b a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k σ : Type} [CommRing k] {wt : σ → ℤ} {γ : ℤ}

/-- The list `Z`, in front of any other, gives one copy of it moved by `δ S` for each `S`, the
parities summed, and the product is the complex of a potential zero just when the other is. -/
def HasShifts (wt : σ → ℤ) (γ : ℤ) (Z : List (Factor k σ)) {ι : Type} (δ : ι → ℤ) : Prop :=
  ∀ L : List (Factor k σ),
    (IsTotalComplex (listFamily (Z ++ L)) wt γ ↔ IsTotalComplex (listFamily L) wt γ) ∧
      (IsTotalComplex (listFamily L) wt γ → ∀ i j, Nonempty
        ((∀ ε, totalHomology (listFamily (Z ++ L)) wt ε i j) ≃ₗ[k]
          ∀ (S : ι) ε, totalHomology (listFamily L) wt ε i (j - δ S)))

namespace HasShifts

variable {Z Z' : List (Factor k σ)} {ι ι' : Type} {δ : ι → ℤ} {δ' : ι' → ℤ}

/-- The same copies under other names. -/
theorem congr (h : HasShifts wt γ Z δ) (e : ι ≃ ι') (he : ∀ S, δ' (e S) = δ S) :
    HasShifts wt γ Z δ' := fun L => ⟨(h L).1, fun hL i j =>
  ((h L).2 hL i j).map fun E =>
    (E.trans (LinearEquiv.piCongrRight fun S =>
      LinearEquiv.cast (R := k)
        (M := fun t => ∀ ε, totalHomology (listFamily L) wt ε i (j - t)) (he S).symm)).trans
      (LinearEquiv.piCongrLeft k
        (fun S => ∀ ε, totalHomology (listFamily L) wt ε i (j - δ' S)) e)⟩

/-- No factor gives one copy. -/
theorem nil [Unique ι] (δ : ι → ℤ) (h : δ default = 0) :
    HasShifts wt γ ([] : List (Factor k σ)) δ :=
  fun L => ⟨Iff.rfl, fun _ i j => ⟨
    (LinearEquiv.cast (R := k) (M := fun t => ∀ ε, totalHomology (listFamily L) wt ε i t)
      (show j = j - δ default by rw [h, sub_zero])).trans
    (LinearEquiv.piUnique k fun S => ∀ ε, totalHomology (listFamily L) wt ε i (j - δ S)).symm⟩⟩

/-- Two lists give the products of their copies. -/
theorem append (h : HasShifts wt γ Z δ) (h' : HasShifts wt γ Z' δ') :
    HasShifts wt γ (Z ++ Z') fun S : ι × ι' => δ S.1 + δ' S.2 := fun L => by
  rw [List.append_assoc]
  refine ⟨(h _).1.trans (h' L).1, fun hL i j => ⟨?_⟩⟩
  exact ((h _).2 ((h' L).1.2 hL) i j).some.trans <|
    (LinearEquiv.piCongrRight fun S => ((h' L).2 hL i (j - δ S)).some.trans
      (LinearEquiv.piCongrRight fun T => LinearEquiv.cast (R := k)
        (M := fun t => ∀ ε, totalHomology (listFamily L) wt ε i t) (sub_sub j (δ S) (δ' T)))).trans
    (piProdEquiv k fun S T => ∀ ε, totalHomology (listFamily L) wt ε i (j - (δ S + δ' T)))

/-- A family of lists gives the families of copies. -/
theorem flatMap : ∀ {m : ℕ} {ι : Fin m → Type} {δ : ∀ i, ι i → ℤ}
    {Z : Fin m → List (Factor k σ)}, (∀ i, HasShifts wt γ (Z i) (δ i)) →
      HasShifts wt γ ((List.finRange m).flatMap Z) fun S : ∀ i, ι i => ∑ i, δ i (S i) := by
  intro m
  induction m with
  | zero => exact fun _ => nil _ (by simp)
  | succ m ih =>
    intro ι δ Z h
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    exact ((h 0).append (ih fun i => h i.succ)).congr (Fin.consEquiv ι)
      fun S => by simp [Fin.sum_univ_succ]

end HasShifts

/-- **A block of zero rows** gives a copy for each set of rows. -/
theorem hasShifts_ofRows {c : ℕ} (s : ℤ) (d : Fin c → ℤ) :
    HasShifts wt γ [Factor.ofRows (k := k) (σ := σ) γ s d 0 0] (rowsDegree γ s d) := fun L => by
  obtain ⟨e, he, hq⟩ := isKoszulHead_ofRows (γ := γ)
    (F := listFamily (Factor.ofRows (k := k) (σ := σ) γ s d 0 0 :: L)) (m := L.length) rfl
  refine ⟨⟨fun hT => (totalHomology_zeroHead_cons he hT).1, fun hL =>
      isTotalComplex_zeroHead he hL⟩,
    fun hL i j => ⟨?_⟩⟩
  have h := (totalHomology_zeroHead_cons he (isTotalComplex_zeroHead he hL)).2
  exact (LinearEquiv.piCongrRight fun ε => (h ε i j).some).trans <|
    (piSwapEquiv k _).trans (LinearEquiv.piCongrRight fun S =>
      (LinearEquiv.piCongrRight fun ε => LinearEquiv.cast (R := k)
        (M := fun t => totalHomology (listFamily L) wt (ε + (S.card : ZMod 2)) i t)
        (congrArg (j - ·) (hq S))).trans
      (LinearEquiv.piCongrLeft k (fun ε => totalHomology (listFamily L) wt ε i
        (j - rowsDegree γ s d S)) (Equiv.addRight (S.card : ZMod 2))))

variable {n : ℕ}

/-- A link from `0` to `0` of `n` functions has zero rows. -/
theorem Factor.link_zero {k : Type} [Field k] (s : ℤ) :
    Factor.link n s (0 : Fin n → MvPolynomial σ k) 0 =
      Factor.ofRows ((n : ℤ) + 1) s (fun i : Fin n => 2 * (((i : ℕ) : ℤ) + 1)) 0 0 := by
  rw [Factor.link]
  congr 1 <;> funext i
  · exact TurnPair.telescopingQuotient_powerSum_zero i
  · simp

/-- The degree of a set of rows of a block of `n` zero rows. -/
def blockDegree (n : ℕ) (S : Finset (Fin n)) : ℤ :=
  rowsDegree ((n : ℤ) + 1) 0 (fun i => 2 * (((i : ℕ) : ℤ) + 1)) S

/-- The sets of rows of the straight web of labels `n` are families of sets of rows of blocks. -/
theorem exists_straightBlockEquiv (M : ℕ) :
    ∃ e : Finset (Fin (straightWeb (List.replicate M n)).numRows) ≃ (Fin M → Finset (Fin n)),
      ∀ S, ∑ l, blockDegree n (e S l) = (straightWeb (List.replicate M n)).genDegree n S := by
  classical
  let W := straightWeb (List.replicate M n)
  let i₀ : Fin W.numVertices ≃ Fin M := finCongr (List.length_replicate (a := n))
  have hsize : ∀ v, W.size v = n := fun v => by
    show ([(List.replicate M n)[(v : ℕ)]'v.isLt] : List ℕ).sum = n
    rw [List.sum_singleton]
    exact List.getElem_replicate _
  let e₁ : Finset (Fin W.numRows) ≃ ∀ v : Fin W.numVertices, Finset (Fin (W.size v)) :=
    (finSigmaFinEquiv.symm.finsetCongr).trans (finsetSigmaEquiv _)
  let e₂ : (∀ v : Fin W.numVertices, Finset (Fin (W.size v))) ≃ (Fin M → Finset (Fin n)) :=
    Equiv.piCongr i₀ fun v => (finCongr (hsize v)).finsetCongr
  refine ⟨e₁.trans e₂, fun S => ?_⟩
  obtain ⟨f, rfl⟩ := e₁.symm.surjective S
  have hS : ∑ r ∈ e₁.symm f, W.rowDegree n r =
      ∑ v, ∑ r ∈ f v, (2 * (((r : ℕ) : ℤ) + 1) - n - 1) := by
    refine (Finset.sum_map _ _ _).trans ((Finset.sum_sigma _ _ _).trans ?_)
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ => ?_
    show 2 * ((((finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨v, r⟩)).2 : ℕ) : ℤ) + 1) - n - 1 = _
    rw [Equiv.symm_apply_apply]
  rw [MarkedWeb.genDegree, shift_straightWeb, zero_add, hS, ← i₀.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.piCongr_apply_apply, blockDegree,
    rowsDegree, zero_add, Equiv.finsetCongr_apply, Finset.sum_map]
  exact Finset.sum_congr rfl fun r _ => by simp; ring

/-- The two blocks left by a pair of turns are one block, shifted by `a c` more than they are. -/
theorem exists_pairBlockEquiv {a c : ℕ} (hn : a + c = n) (s : ℤ) :
    ∃ e : Finset (Fin a) × Finset (Fin c) ≃ Finset (Fin n), ∀ S,
      blockDegree n (e S) + (s + a * c) =
        rowsDegree ((n : ℤ) + 1) s (fun j : Fin a => 2 * ((c : ℤ) + (j : ℕ) + 1)) S.1 +
        rowsDegree ((n : ℤ) + 1) 0 (fun j : Fin c => 2 * ((a : ℤ) + (j : ℕ) + 1)) S.2 := by
  classical
  subst hn
  have htot : ∑ j : Fin a, (2 * ((c : ℤ) + (j : ℕ) + 1) - (((a + c : ℕ) : ℤ) + 1)) =
      (a : ℤ) * c := by
    have hg : ∀ q : ℕ, (∑ j : Fin q, (2 * ((j : ℕ) : ℤ) + 1)) = (q : ℤ) * q := fun q => by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, ih]
        push_cast
        ring
    rw [Finset.sum_congr rfl fun (j : Fin a) _ => show
      2 * ((c : ℤ) + (j : ℕ) + 1) - (((a + c : ℕ) : ℤ) + 1) =
        (2 * ((j : ℕ) : ℤ) + 1) + ((c : ℤ) - a) by push_cast; ring]
    simp [Finset.sum_add_distrib, hg]
  refine ⟨(Equiv.prodCongr ((compl_involutive (α := Finset (Fin a))).toPerm.trans
      Fin.revPerm.finsetCongr) (Equiv.refl _)).trans (rowPair a c), fun S => ?_⟩
  have e₀ : ∀ r : Fin (a + c), 2 * (((r : ℕ) : ℤ) + 1) - (((a + c : ℕ) : ℤ) + 1) =
      Fin.append (fun i : Fin a => 2 * (((i : ℕ) : ℤ) + 1) - (((a + c : ℕ) : ℤ) + 1))
        (fun i : Fin c => 2 * ((a : ℤ) + (i : ℕ) + 1) - (((a + c : ℕ) : ℤ) + 1)) r := fun r => by
    induction r using Fin.addCases <;> simp
  simp only [Equiv.trans_apply, blockDegree, rowsDegree, e₀, sum_rowPair, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, Equiv.finsetCongr_apply, Finset.sum_map, zero_add]
  rw [← htot, ← Finset.sum_add_sum_compl S.1
    fun j : Fin a => 2 * ((c : ℤ) + (j : ℕ) + 1) - (((a + c : ℕ) : ℤ) + 1)]
  have hrev : ∀ j : Fin a, (2 * (((Fin.revPerm j : Fin a) : ℕ) : ℤ) + 2 - (((a + c : ℕ) : ℤ) + 1)) =
      -(2 * ((c : ℤ) + (j : ℕ) + 1) - (((a + c : ℕ) : ℤ) + 1)) := fun j => by
    have := j.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    push_cast [show (j : ℕ) + 1 ≤ a by omega]
    ring
  simp only [Function.Involutive.coe_toPerm, Equiv.coe_toEmbedding, mul_add,
    mul_one, hrev, Finset.sum_neg_distrib]
  ring

variable {τ : Type} {wt' : τ → ℤ}

/-- **The count of the blocks.**  If `M` blocks of `n` zero rows beside `F` have the homology of
`A` blocks and the blocks of `m` pairs of turns beside `L`, and `M + s = m + A`, then `F`, copied
for `M` blocks, has the homology of `L`, copied for `M + s`, shifted by `sh i + a i c i` for each
pair. -/
theorem nonempty_piEquiv_zeroBlocks {k : Type} [Field k] [CharZero k] {m A M s : ℕ}
    (a c : Fin m → ℕ) (hn : ∀ i, a i + c i = n) (sh : Fin m → ℤ) (hcount : M + s = m + A)
    (F : List (Factor k σ)) (L : List (Factor k τ))
    (hF : IsTotalComplex (listFamily F) wt ((n : ℤ) + 1))
    (h : SameTotal wt wt' ((n : ℤ) + 1)
      (listFamily (List.replicate M (Factor.link n 0 (0 : Fin n → MvPolynomial σ k) 0) ++ F))
      (listFamily (List.replicate A (Factor.link n 0 (0 : Fin n → MvPolynomial τ k) 0) ++
        ((List.finRange m).flatMap fun i =>
          [Factor.ofRows ((n : ℤ) + 1) (sh i)
              (fun j : Fin (a i) => 2 * ((c i : ℤ) + (j : ℕ) + 1)) 0 0,
            Factor.ofRows ((n : ℤ) + 1) 0
              (fun j : Fin (c i) => 2 * ((a i : ℤ) + (j : ℕ) + 1)) 0 0]) ++ L))) :
    IsTotalComplex (listFamily L) wt' ((n : ℤ) + 1) ∧ ∀ i j, Nonempty
      ((∀ (w : Finset (Fin (straightWeb (List.replicate M n)).numRows)) ε,
          totalHomology (listFamily F) wt ε i
            (j - (straightWeb (List.replicate M n)).genDegree n w)) ≃ₗ[k]
        ∀ (w : Finset (Fin (straightWeb (List.replicate M n)).numRows))
          (q : Finset (Fin (straightWeb (List.replicate s n)).numRows)),
          totalHomology (listFamily L) wt' 0 i
              (j - (straightWeb (List.replicate M n)).genDegree n w -
                (straightWeb (List.replicate s n)).genDegree n q - ∑ p, (sh p + a p * c p)) ×
            totalHomology (listFamily L) wt' 1 i
              (j - (straightWeb (List.replicate M n)).genDegree n w -
                (straightWeb (List.replicate s n)).genDegree n q - ∑ p, (sh p + a p * c p))) := by
  classical
  have hrep : ∀ {υ : Type} (wu : υ → ℤ) (q : ℕ), HasShifts wu ((n : ℤ) + 1)
      (List.replicate q (Factor.link n 0 (0 : Fin n → MvPolynomial υ k) 0))
      fun S : Fin q → Finset (Fin n) => ∑ l, blockDegree n (S l) := fun wu q => by
    rw [Factor.link_zero, show ∀ G : Factor k _, List.replicate q G =
      (List.finRange q).flatMap fun _ => [G] from fun G => by simp [List.flatMap]]
    exact HasShifts.flatMap fun _ => hasShifts_ofRows 0 _
  choose e he using fun i => exists_pairBlockEquiv (hn i) (sh i)
  let b : Fin m → ℤ := fun i => sh i + a i * c i
  have hpairs : HasShifts wt' ((n : ℤ) + 1)
      ((List.finRange m).flatMap fun i =>
        [Factor.ofRows (k := k) ((n : ℤ) + 1) (sh i)
            (fun j : Fin (a i) => 2 * ((c i : ℤ) + (j : ℕ) + 1)) 0 0,
          Factor.ofRows ((n : ℤ) + 1) 0
            (fun j : Fin (c i) => 2 * ((a i : ℤ) + (j : ℕ) + 1)) 0 0])
      fun S : Fin m → Finset (Fin n) => ∑ i, blockDegree n (S i) + ∑ i, b i :=
    (HasShifts.flatMap fun i => ((hasShifts_ofRows (sh i) _).append (hasShifts_ofRows 0 _)).congr
      (δ' := fun S => blockDegree n S + b i) (e i) fun S => he i S).congr (Equiv.refl _)
      fun S => by simp [Finset.sum_add_distrib]
  obtain ⟨eM, heM⟩ := exists_straightBlockEquiv (n := n) M
  obtain ⟨es, hes⟩ := exists_straightBlockEquiv (n := n) s
  let g : (Fin A → Finset (Fin n)) × (Fin m → Finset (Fin n)) ≃
      Finset (Fin (straightWeb (List.replicate M n)).numRows) ×
        Finset (Fin (straightWeb (List.replicate s n)).numRows) :=
    ((((Fin.appendEquiv A m).trans
      ((finCongr ((Nat.add_comm A m).trans hcount.symm)).arrowCongr (Equiv.refl _))).trans
        (Fin.appendEquiv M s).symm)).trans (eM.symm.prodCongr es.symm)
  have hright := ((hrep wt' A).append hpairs).congr
    (δ' := fun S => (straightWeb (List.replicate M n)).genDegree n S.1 +
      (straightWeb (List.replicate s n)).genDegree n S.2 + ∑ i, b i) g fun S => by
    have h₁ : ∀ u : Fin (M + s) → Finset (Fin n),
        ∑ l, blockDegree n (((Fin.appendEquiv M s).symm u).1 l) +
          ∑ l, blockDegree n (((Fin.appendEquiv M s).symm u).2 l) = ∑ l, blockDegree n (u l) :=
      fun u => by simp [Fin.appendEquiv, Fin.sum_univ_add]
    simp only [g, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, ← heM, ← hes,
      Equiv.apply_symm_apply, h₁]
    rw [← (finCongr ((Nat.add_comm A m).trans hcount.symm)).sum_comp]
    simp [Fin.appendEquiv, Fin.sum_univ_add, add_assoc]
  obtain ⟨hiff, hequiv⟩ := hright L
  obtain ⟨hleft, hleq⟩ := ((hrep wt M).congr
    (δ' := fun w => (straightWeb (List.replicate M n)).genDegree n w) eM.symm fun S => by
    rw [← heM, Equiv.apply_symm_apply]) F
  obtain ⟨hT, hH⟩ := h (hleft.2 hF)
  refine ⟨hiff.1 hT, fun i j => ⟨?_⟩⟩
  exact (hleq hF i j).some.symm.trans <|
    (LinearEquiv.piCongrRight fun ε => (hH ε i j).some).trans <|
    (hequiv (hiff.1 hT) i j).some.trans <|
    (piProdEquiv k fun w q => ∀ ε, totalHomology (listFamily L) wt' ε i
      (j - ((straightWeb (List.replicate M n)).genDegree n w +
        (straightWeb (List.replicate s n)).genDegree n q + ∑ i, b i))).symm.trans
    (LinearEquiv.piCongrRight fun w => LinearEquiv.piCongrRight fun q =>
      (LinearEquiv.cast (R := k)
        (M := fun t => ∀ ε, totalHomology (listFamily L) wt' ε i t)
        (by ring : _ = j - (straightWeb (List.replicate M n)).genDegree n w -
          (straightWeb (List.replicate s n)).genDegree n q - ∑ i, b i)).trans
      (LinearEquiv.piFinTwo k fun ε => totalHomology (listFamily L) wt' ε i _))

end FoamCat.ColouredKR

end

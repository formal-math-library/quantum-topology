import Canon.Lemmas.FloerLinks.Webster.CrossingVectors
import Canon.Lemmas.FloerLinks.Webster.CupCapValue
import Canon.Lemmas.KLR.RedStrandAddition
import Canon.Lemmas.KLR.StrandAddition

/-!
# Vectors of triples and maps of leftmost arcs in rows

The vector of a triple with a black strand added on the right is its image under `F_i`, and that
of a triple with a red strand added on the right is the vector of the new end tensored with it.
The maps of diagrams commute with the `F_i`. The map of a cup at the two leftmost places puts the
vector of its arc on the left of the row, that of a cap contracts with the form of the arc, and
both commute with adding an end on the right.

## Main definitions

* `FloerLinks.Webster.rowPush`: an end put on the right of a row.

## Main results

* `FloerLinks.Webster.projectiveVector_addStrand`
* `FloerLinks.Webster.projectiveVector_addRed`
* `FloerLinks.Webster.rtHom_applyF`
* `FloerLinks.Webster.rtHom_cup_first`, `FloerLinks.Webster.rtHom_cap_first`
* `FloerLinks.Webster.rtHom_cup_rowPush`, `FloerLinks.Webster.rtHom_cap_rowPush`
* `FloerLinks.Webster.rtHom_cup_two`, `FloerLinks.Webster.rtHom_cap_two`
-/

universe u v

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

section Coherence

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}

/-- Between the same rows the changes of rows compose. -/
theorem rowCast_rowCast {K K' K'' : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)} (h : K = K')
    (h' : K' = K'') (x : (RibbonDiagramB.obj (listRow K)).obj.V) :
    rowCast h' (rowCast h x) = rowCast (h.trans h') x := by
  subst h h'
  rfl

/-- A row beside the empty row is the row. -/
theorem rowTensor_nil (L : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool))
    (x : (RibbonDiagramB.obj (listRow L)).obj.V) :
    rowTensor L [] (x ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹])) = rowCast (List.append_nil L).symm x := by
  have h : rowJoin L ([] : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)) =
      (ρ_ (RibbonDiagramB.obj (listRow L))).hom ≫
        eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) (List.append_nil L).symm) :=
    (congrArg (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
      (Subsingleton.elim (joinRow L []) ((ρ_ (listRow L)).hom ≫
        eqToHom (congrArg listRow (List.append_nil L).symm)))).trans
      (by erw [CategoryTheory.Functor.map_comp, eqToHom_map]; rfl)
  refine (congrArg (fun φ => φ.hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]))) h).trans ?_
  exact congrArg (rowCast (List.append_nil L).symm) (one_smul ℤ[T;T⁻¹] x)

/-- An end in front of a juxtaposition is the end in front of the first row. -/
theorem rowTensor_assoc (a : FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)
    (L M : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool))
    (v : (RibbonDiagramB.obj (listRow [a])).obj.V)
    (x : (RibbonDiagramB.obj (listRow L)).obj.V) (z : (RibbonDiagramB.obj (listRow M)).obj.V) :
    rowTensor (a :: L) M (rowTensor [a] L (v ⊗ₜ[ℤ[T;T⁻¹]] x) ⊗ₜ[ℤ[T;T⁻¹]] z) =
      rowTensor [a] (L ++ M) (v ⊗ₜ[ℤ[T;T⁻¹]] rowTensor L M (x ⊗ₜ[ℤ[T;T⁻¹]] z)) := by
  refine (congrArg (fun φ => φ.hom.1 (rowTensor [a] L (v ⊗ₜ[ℤ[T;T⁻¹]] x) ⊗ₜ[ℤ[T;T⁻¹]] z))
    (rowJoin_cons a L M)).trans ?_
  have h := congrArg (fun φ => φ.hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]] x)) (rowJoin_comp_rowSplit [a] L)
  exact congrArg (fun y => (rowJoin [a] (L ++ M)).hom.1
    ((RibbonDiagramB.obj (listRow [a]) ◁ rowJoin L M).hom.1
      ((α_ (RibbonDiagramB.obj (listRow [a])) (RibbonDiagramB.obj (listRow L))
        (RibbonDiagramB.obj (listRow M))).hom.hom.1 (y ⊗ₜ[ℤ[T;T⁻¹]] z)))) h

/-- Every element of a juxtaposition comes from the tensor product of the rows. -/
theorem rowTensor_surjective (L M : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)) :
    Function.Surjective (rowTensor L M) := fun y =>
  ⟨(rowSplit L M).hom.1 y, congrArg (fun φ => φ.hom.1 y)
    (((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map_comp _ _).symm.trans
      ((congrArg (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
        (Subsingleton.elim (splitRow L M ≫ joinRow L M) (𝟙 _))).trans
          (CategoryTheory.Functor.map_id _ _)))⟩

variable {P K₀ K₀' K K' : List (FreeLusztigRep G ℤ[T;T⁻¹] q × Bool)}

/-- A change of the second row is a change of the juxtaposition. -/
theorem rowTensor_rowCast (h : P = K') (hK : K₀ ++ K' = K)
    (x : (RibbonDiagramB.obj (listRow K₀)).obj.V) (t : (RibbonDiagramB.obj (listRow P)).obj.V) :
    rowCast hK (rowTensor K₀ K' (x ⊗ₜ[ℤ[T;T⁻¹]] rowCast h t)) =
      rowCast ((congrArg (K₀ ++ ·) h).trans hK) (rowTensor K₀ P (x ⊗ₜ[ℤ[T;T⁻¹]] t)) := by
  subst h
  rfl

/-- An end in front of a row whose last ends are those of `P`. -/
theorem rowTensor_cons_eq (a : FreeLusztigRep G ℤ[T;T⁻¹] q × Bool) (hK : K = K₀ ++ P)
    (hK' : K' = K₀' ++ P) (h₀ : a :: K₀' = K₀) (h : a :: K' = K)
    (v : (RibbonDiagramB.obj (listRow [a])).obj.V) (y : (RibbonDiagramB.obj (listRow K₀')).obj.V)
    (c : (RibbonDiagramB.obj (listRow P)).obj.V) :
    rowCast hK.symm (rowTensor K₀ P (rowCast h₀ (rowTensor [a] K₀' (v ⊗ₜ[ℤ[T;T⁻¹]] y)) ⊗ₜ[ℤ[T;T⁻¹]]
        c)) =
      rowCast h (rowTensor [a] K' (v ⊗ₜ[ℤ[T;T⁻¹]]
        rowCast hK'.symm (rowTensor K₀' P (y ⊗ₜ[ℤ[T;T⁻¹]] c)))) := by
  subst hK' h₀
  subst h
  exact rowTensor_assoc a K₀' P v y c

end Coherence

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I}

section Vectors

variable {q : ℤ[T;T⁻¹]ˣ} (col : Colouring C hC hN q w) {n : ℕ}
  (r : Fin (n + 1) → (I → ℕ) × Bool)

omit [DecidableEq I] in
/-- The last end of a row in front of the others. -/
theorem cons_rowList_init :
    signed col.obj (r (Fin.last n)) :: rowList col.obj (Fin.init r) = rowList col.obj r := by
  simp only [rowList, List.ofFn_succ, Fin.rev_zero, Fin.init_def]
  congr 1
  exact congrArg List.ofFn (funext fun a => by rw [Fin.rev_succ])

/-- An end put on the right of a row. -/
abbrev rowPush :
    (endObj col (r (Fin.last n))).obj.V ⊗[ℤ[T;T⁻¹]]
        (RibbonDiagramB.obj (rowObj col.obj (Fin.init r))).obj.V →ₗ[ℤ[T;T⁻¹]]
      (RibbonDiagramB.obj (rowObj col.obj r)).obj.V :=
  rowCast (cons_rowList_init col r) ∘ₗ
    rowTensor [signed col.obj (r (Fin.last n))] (rowList col.obj (Fin.init r))

omit [Fintype I] [DecidableEq I] in
/-- The last end in front of the others. -/
theorem endList_eq_cons : endList r = r (Fin.last n) :: endList (Fin.init r) := by
  rw [endList, List.ofFn_succ, Fin.rev_zero]
  congr 1
  exact congrArg List.ofFn (funext fun a => by rw [Fin.rev_succ]; rfl)

variable {ν : Multiset I}

omit [Fintype I] [DecidableEq I] in
/-- The labels after a black strand is added. -/
theorem ofFn_addStrand_seq {l : ℕ} {ls : Fin l → I → ℕ} (i : I) (t : StendhalTriple ls ν) :
    List.ofFn (t.addStrand i).seq.1 = List.ofFn t.seq.1 ++ [i] := by
  refine List.ext_getElem (by simp) fun c h₁ h₂ => ?_
  simp only [List.length_ofFn, Multiset.card_add, Multiset.card_singleton] at h₁
  rw [List.getElem_append]
  simp only [List.length_ofFn, List.getElem_ofFn]
  split_ifs with hc
  · have he : (⟨c, by simpa using h₁⟩ : Fin (Multiset.card (ν + {i}))) =
        KLRAlgebra.posLeft ν {i} ⟨c, hc⟩ := Fin.ext rfl
    rw [he]
    exact t.addStrand_seq_posLeft i _
  · obtain rfl : c = Multiset.card ν := by omega
    rw [List.getElem_singleton]
    exact t.addStrand_seq_last i _ rfl

omit [Fintype I] [DecidableEq I] in
/-- The places of the old red strands stay when a black strand is added. -/
theorem kappaOrCard_addStrand {l : ℕ} {ls : Fin l → I → ℕ} (i : I) (t : StendhalTriple ls ν)
    (m : ℕ) :
    kappaOrCard (t.addStrand i) m = kappaOrCard t m + if m < l then 0 else 1 := by
  unfold kappaOrCard
  split_ifs with h
  · rfl
  · rw [Multiset.card_add, Multiset.card_singleton]

omit [Fintype I] [DecidableEq I] in
/-- The new black strand joins the last group. -/
theorem blacksAfter_addStrand {l : ℕ} {ls : Fin (l + 1) → I → ℕ} (i : I)
    (t : StendhalTriple ls ν) (m : Fin (l + 1)) :
    blacksAfter (t.addStrand i) m =
      blacksAfter t m ++ if m = Fin.last l then [i] else [] := by
  have hm := (t.kappa m).isLt
  have hk : kappaOrCard t m = t.kappa m := dif_pos m.isLt
  rw [blacksAfter, blacksAfter, ofFn_addStrand_seq, kappaOrCard_addStrand, kappaOrCard_addStrand,
    if_pos m.isLt, add_zero, List.drop_append_of_le_length (by simp [hk]; omega)]
  by_cases h : m = Fin.last l
  · subst h
    have hlast : kappaOrCard t (l + 1) = Multiset.card ν := dif_neg (Nat.lt_irrefl _)
    simp only [Fin.val_last] at hk ⊢
    simp only [hk, hlast, lt_self_iff_false, ↓reduceIte]
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp)]
  · have h' : (m : ℕ) + 1 < l + 1 := by
      have := Fin.val_lt_last h
      omega
    rw [if_neg h, List.append_nil, if_pos h', add_zero, List.take_append_of_le_length]
    have hk' : kappaOrCard t ((m : ℕ) + 1) ≤ Multiset.card ν := by
      rw [kappaOrCard, dif_pos h']
      exact Nat.le_of_lt_succ (t.kappa _).isLt
    simp only [List.length_drop, List.length_ofFn]
    omega

omit [Fintype I] [DecidableEq I] in
/-- The groups of a triple, the last one first. -/
theorem groupList_eq_cons {μ : Multiset I} (u : StendhalTriple (labels C w r) μ) :
    groupList r u = blacksAfter u n :: List.ofFn fun a : Fin n => blacksAfter u a.rev := by
  rw [groupList, List.ofFn_succ, Fin.rev_zero]
  exact congrArg₂ _ rfl (congrArg List.ofFn (funext fun a => by
    rw [show ((a.succ.rev : Fin (n + 1)) : ℕ) = a.rev by simp]))

omit [Fintype I] [DecidableEq I] in
/-- The groups after a black strand is added. -/
theorem groupList_addStrand (i : I) (t : StendhalTriple (labels C w r) ν) :
    groupList r (t.addStrand i) =
      (blacksAfter t n ++ [i]) :: List.ofFn fun a : Fin n => blacksAfter t a.rev := by
  rw [groupList_eq_cons]
  refine congrArg₂ _ ?_ (congrArg List.ofFn (funext fun a => ?_))
  · have h := blacksAfter_addStrand i t (Fin.last n)
    rwa [if_pos rfl] at h
  · have h := blacksAfter_addStrand i t a.rev.castSucc
    rw [if_neg (Fin.castSucc_lt_last _).ne, List.append_nil] at h
    exact h

omit [Fintype I] [DecidableEq I] in
/-- The places of the old red strands stay when a red strand is added. -/
theorem kappaOrCard_addRed (t : StendhalTriple (labels C w (Fin.init r)) ν) {m : ℕ} (hm : m ≤ n) :
    kappaOrCard (t.addRed (labels C w r)) m = kappaOrCard t m := by
  rcases hm.lt_or_eq with h | rfl
  · rw [kappaOrCard, kappaOrCard, dif_pos h, dif_pos (by omega)]
    exact congrArg Fin.val (t.addRed_kappa_castSucc (labels C w r) ⟨m, h⟩)
  · rw [kappaOrCard, kappaOrCard, dif_neg (lt_irrefl _), dif_pos (Nat.lt_succ_self _)]
    exact congrArg Fin.val (t.addRed_kappa_last (labels C w r))

omit [Fintype I] [DecidableEq I] in
/-- The groups after a red strand is added. -/
theorem groupList_addRed (t : StendhalTriple (labels C w (Fin.init r)) ν) :
    groupList r (t.addRed (labels C w r)) = [] :: groupList (Fin.init r) t := by
  rw [groupList_eq_cons, groupList]
  refine congrArg₂ _ ?_ (congrArg List.ofFn (funext fun a => ?_))
  · have hlast : kappaOrCard (t.addRed (labels C w r)) (n + 1) = Multiset.card ν :=
      dif_neg (Nat.lt_irrefl _)
    have hn : kappaOrCard (t.addRed (labels C w r)) n = Multiset.card ν :=
      (kappaOrCard_addRed r t le_rfl).trans (dif_neg (Nat.lt_irrefl _))
    rw [blacksAfter, hlast, hn, Nat.sub_self, List.take_zero]
  · have ha := a.rev.isLt
    rw [blacksAfter, blacksAfter, kappaOrCard_addRed r t (by omega),
      kappaOrCard_addRed r t (by omega)]
    rfl

omit [DecidableEq I] in
/-- **A black strand added on the right** applies its `F_i` to the vector. -/
theorem projectiveVector_addStrand (i : I) (t : StendhalTriple (labels C w r) ν) :
    projectiveVector col r (t.addStrand i) =
      applyF (RibbonDiagramB.obj (rowObj col.obj r)).obj [i] (projectiveVector col r t) := by
  by_cases ht : kappaOrCard t 0 = 0
  · have ht' : kappaOrCard (t.addStrand i) 0 = 0 := by
      rw [kappaOrCard_addStrand, ht, if_pos (Nat.succ_pos n)]
    have key : ∀ (E : List ((I → ℕ) × Bool)) (hE : E.map (signed col.obj) = rowList col.obj r)
        (a : (I → ℕ) × Bool) (K : List ((I → ℕ) × Bool)), E = a :: K →
        ∀ (b : List I) (B : List (List I)), rowCast hE (rowVec col E ((b ++ [i]) :: B)) =
          applyF (RibbonDiagramB.obj (rowObj col.obj r)).obj [i]
            (rowCast hE (rowVec col E (b :: B))) := by
      rintro _ hE a K rfl b B
      simp only [rowVec, List.headD_cons, List.tail_cons, applyF_append]
      exact hom_applyF (eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) hE)) [i] _
    rw [projectiveVector_eq_rowVec col r _ ht', projectiveVector_eq_rowVec col r t ht,
      groupList_addStrand, groupList_eq_cons]
    exact key _ (map_endList col r) _ _ (endList_eq_cons r) _ _
  · have ht' : kappaOrCard (t.addStrand i) 0 ≠ 0 := by
      rw [kappaOrCard_addStrand, if_pos (Nat.succ_pos n)]
      exact ht
    rw [show projectiveVector col r (t.addStrand i) = 0 from if_neg ht',
      show projectiveVector col r t = 0 from if_neg ht]
    exact (map_zero _).symm

omit [DecidableEq I] in
/-- **A red strand added on the right** puts its vector on the right of the row. -/
theorem projectiveVector_addRed (t : StendhalTriple (labels C w (Fin.init r)) ν) :
    projectiveVector col r (t.addRed (labels C w r)) =
      rowPush col r (col.signedVec (r (Fin.last n)) ⊗ₜ[ℤ[T;T⁻¹]]
        projectiveVector col (Fin.init r) t) := by
  have h0 := kappaOrCard_addRed r t (Nat.zero_le n)
  by_cases ht : kappaOrCard t 0 = 0
  · have key : ∀ (E : List ((I → ℕ) × Bool)) (hE : E.map (signed col.obj) = rowList col.obj r),
        E = r (Fin.last n) :: endList (Fin.init r) → ∀ B : List (List I),
          rowCast hE (rowVec col E ([] :: B)) =
            rowPush col r (col.signedVec (r (Fin.last n)) ⊗ₜ[ℤ[T;T⁻¹]]
              rowCast (map_endList col (Fin.init r)) (rowVec col (endList (Fin.init r)) B)) := by
      rintro _ hE rfl B
      simp only [rowVec, List.headD_cons, List.tail_cons, applyF, List.foldl_nil, rowPush]
      refine Eq.trans ?_ (congrArg (rowCast (cons_rowList_init col r))
        (rowJoin_rowCast col (r (Fin.last n)) (map_endList col (Fin.init r)) _ _)).symm
      exact (rowCast_rowCast _ _ _).symm
    rw [projectiveVector_eq_rowVec col r _ (h0.trans ht),
      projectiveVector_eq_rowVec col (Fin.init r) t ht, groupList_addRed]
    exact key _ (map_endList col r) (endList_eq_cons r) _
  · rw [show projectiveVector col r (t.addRed (labels C w r)) = 0 from
        if_neg fun h => ht (h0.symm.trans h),
      show projectiveVector col (Fin.init r) t = 0 from if_neg ht, TensorProduct.tmul_zero,
      map_zero]

end Vectors

section Maps

variable {S : STData C hC hN w} (col : Colouring C hC hN S.q w)

/-- **The map of a diagram commutes with the operators `F`.** -/
theorem rtHom_applyF {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    (T : Diagram r s) (u : List I) (x : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V) :
    rtHom col T (applyF (RibbonDiagramB.obj (rowObj col.obj r)).obj u x) =
      applyF (RibbonDiagramB.obj (rowObj col.obj s)).obj u (rtHom col T x) :=
  letI : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :=
    (S.datum.laurentRibbon S.qRoot_eq).braided
  hom_applyF ((TensorCat.RibbonStructure.mk (S.datum.laurentRibbon S.qRoot_eq).twist
    (S.datum.laurentRibbon S.qRoot_eq).isRibbon).tangleCalculus.map (T.tangleClass col.obj)) u x

/-- The two ends of an arc, the right one first. -/
abbrev arcEnds (a : (I → ℕ) × Bool) :
    List (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q × Bool) :=
  [(col.obj a.1, !a.2), (col.obj a.1, a.2)]

variable {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
  (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (hj : (j : ℕ) = 0)

include h hj in
/-- A row whose leftmost ends are those of an arc. -/
theorem rowList_eq_arcEnds :
    rowList col.obj r = rowList col.obj (r ∘ gapSkip j) ++ arcEnds col (r j.castSucc) := by
  have h1 := rowList_eq_arc col r j h
  have hlen : (rowList col.obj r).length = n + 2 := List.length_ofFn
  rw [rowList_gapSkip col.obj r j]
  rw [hj, Nat.sub_zero] at h1 ⊢
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at h1 ⊢
  exact h1

/-- **The cup at the left end** puts the vector of its arc on the left of the row. -/
theorem rtHom_cup_first (x : (RibbonDiagramB.obj (rowObj col.obj (r ∘ gapSkip j))).obj.V) :
    rtHom col (.cup r j h (.nil r)) x =
      rowCast (rowList_eq_arcEnds col r j h hj).symm
        (rowTensor (rowList col.obj (r ∘ gapSkip j)) (arcEnds col (r j.castSucc))
          (x ⊗ₜ[ℤ[T;T⁻¹]]
            cupVector S.datum (col.obj (r j.castSucc).1) (r j.castSucc).2)) := by
  have hlen : (rowList col.obj r).length = n + 2 := List.length_ofFn
  have hL : (rowList col.obj r).take (n - j) = rowList col.obj (r ∘ gapSkip j) := by
    rw [rowList_gapSkip col.obj r j, hj, Nat.sub_zero, List.drop_eq_nil_of_le (by omega),
      List.append_nil]
  have hR : (rowList col.obj r).drop (n - j + 2) = [] := List.drop_eq_nil_of_le (by omega)
  have hK : rowList col.obj (r ∘ gapSkip j) = rowList col.obj (r ∘ gapSkip j) ++ ([] ++ []) :=
    (List.append_nil _).symm
  have hK' : rowList col.obj r =
      rowList col.obj (r ∘ gapSkip j) ++ (arcEnds col (r j.castSucc) ++ []) := by
    rw [List.append_nil]
    exact rowList_eq_arcEnds col r j h hj
  refine (congrArg (fun f => calculusMap S.datum S.qRoot_eq f x)
    ((Category.comp_id _).trans (slice_congr _ hL hR _ _ hK hK'))).trans ?_
  have h1 := calculusMap_slice_cupClass S.datum S.qRoot_eq (col.obj (r j.castSucc).1)
    (r j.castSucc).2 hK hK' x (1 : ℤ[T;T⁻¹])
  have e1 : rowCast hK.symm (rowTensor (rowList col.obj (r ∘ gapSkip j)) []
      (x ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]))) = x :=
    (congrArg (rowCast hK.symm) (rowTensor_nil _ x)).trans (rowCast_rowCast _ _ x)
  refine ((congrArg _ e1.symm).trans h1).trans ?_
  exact (congrArg (fun y => rowCast hK'.symm (rowTensor (rowList col.obj (r ∘ gapSkip j))
    (arcEnds col (r j.castSucc) ++ []) (x ⊗ₜ[ℤ[T;T⁻¹]] y))) (rowTensor_nil _ _)).trans
      (rowTensor_rowCast _ _ x _)

/-- **The cap at the left end** contracts the left ends with the form of its arc. -/
theorem rtHom_cap_first (x : (RibbonDiagramB.obj (rowObj col.obj (r ∘ gapSkip j))).obj.V)
    (t : (RibbonDiagramB.obj (listRow (arcEnds col (r j.castSucc)))).obj.V) :
    rtHom col (.cap r j h (.nil (r ∘ gapSkip j)))
        (rowCast (rowList_eq_arcEnds col r j h hj).symm
          (rowTensor (rowList col.obj (r ∘ gapSkip j)) (arcEnds col (r j.castSucc))
            (x ⊗ₜ[ℤ[T;T⁻¹]] t))) =
      capForm S.datum (col.obj (r j.castSucc).1) (r j.castSucc).2 t • x := by
  have hlen : (rowList col.obj r).length = n + 2 := List.length_ofFn
  have hL : (rowList col.obj r).take (n - j) = rowList col.obj (r ∘ gapSkip j) := by
    rw [rowList_gapSkip col.obj r j, hj, Nat.sub_zero, List.drop_eq_nil_of_le (by omega),
      List.append_nil]
  have hR : (rowList col.obj r).drop (n - j + 2) = [] := List.drop_eq_nil_of_le (by omega)
  have hK : rowList col.obj r =
      rowList col.obj (r ∘ gapSkip j) ++ (arcEnds col (r j.castSucc) ++ []) := by
    rw [List.append_nil]
    exact rowList_eq_arcEnds col r j h hj
  have hK' : rowList col.obj (r ∘ gapSkip j) = rowList col.obj (r ∘ gapSkip j) ++ ([] ++ []) :=
    (List.append_nil _).symm
  refine (congrArg (fun f => calculusMap S.datum S.qRoot_eq f _)
    ((Category.comp_id _).trans (slice_congr _ hL hR _ _ hK hK'))).trans ?_
  have h1 := calculusMap_slice_capClass S.datum S.qRoot_eq (col.obj (r j.castSucc).1)
    (r j.castSucc).2 hK hK' x (1 : ℤ[T;T⁻¹]) t
  have e1 : rowCast hK'.symm (rowTensor (rowList col.obj (r ∘ gapSkip j)) []
      (x ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]))) = x :=
    (congrArg (rowCast hK'.symm) (rowTensor_nil _ x)).trans (rowCast_rowCast _ _ x)
  have e2 : rowCast (rowList_eq_arcEnds col r j h hj).symm
      (rowTensor (rowList col.obj (r ∘ gapSkip j)) (arcEnds col (r j.castSucc))
        (x ⊗ₜ[ℤ[T;T⁻¹]] t)) =
      rowCast hK.symm (rowTensor (rowList col.obj (r ∘ gapSkip j))
        (arcEnds col (r j.castSucc) ++ [])
        (x ⊗ₜ[ℤ[T;T⁻¹]] rowTensor (arcEnds col (r j.castSucc)) [] (t ⊗ₜ[ℤ[T;T⁻¹]]
          (1 : ℤ[T;T⁻¹])))) :=
    ((congrArg (fun y => rowCast hK.symm (rowTensor (rowList col.obj (r ∘ gapSkip j))
      (arcEnds col (r j.castSucc) ++ []) (x ⊗ₜ[ℤ[T;T⁻¹]] y))) (rowTensor_nil _ t)).trans
        (rowTensor_rowCast _ _ x t)).symm
  exact (congrArg _ e2).trans (h1.trans (congrArg (_ • ·) e1))

end Maps

section Cons

variable {S : STData C hC hN w} (col : Colouring C hC hN S.q w) {n : ℕ}
  (r : Fin (n + 3) → (I → ℕ) × Bool) (j : Fin (n + 2))
  (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (hj : (j : ℕ) = 0)
  (j' : Fin (n + 1))
  (h' : Fin.init r j'.succ = ((Fin.init r j'.castSucc).1, !(Fin.init r j'.castSucc).2))
  (hj' : (j' : ℕ) = 0)

include hj hj'

/-- Leaving out the two leftmost ends commutes with the last end. -/
theorem cons_rowList_gapSkip :
    signed col.obj (r (Fin.last (n + 2))) :: rowList col.obj (Fin.init r ∘ gapSkip j') =
      rowList col.obj (r ∘ gapSkip j) := by
  rw [← cons_rowList_init col (r ∘ gapSkip j)]
  refine congrArg₂ (signed col.obj · :: ·) (congrArg r (Fin.ext ?_))
    (congrArg (rowList col.obj) (funext fun a => congrArg r (Fin.ext ?_)))
  · rw [gapSkip_val, if_neg (by omega)]
    rfl
  · rw [gapSkip_val, if_neg (by omega), Fin.val_castSucc, gapSkip_val, if_neg (by omega)]
    rfl

omit [Fintype I] [DecidableEq I] in
/-- The left ends stay when the last end is left out. -/
theorem init_castSucc_eq : Fin.init r j'.castSucc = r j.castSucc :=
  congrArg r (Fin.ext (by simp [hj, hj']))

/-- **A cup at the left end commutes with an end added on the right.** -/
theorem rtHom_cup_rowPush (v : (endObj col (r (Fin.last (n + 2)))).obj.V)
    (y : (RibbonDiagramB.obj (rowObj col.obj (Fin.init r ∘ gapSkip j'))).obj.V) :
    rtHom col (.cup r j h (.nil r))
        (rowCast (cons_rowList_gapSkip col r j hj j' hj')
          (rowTensor [signed col.obj (r (Fin.last (n + 2)))]
            (rowList col.obj (Fin.init r ∘ gapSkip j')) (v ⊗ₜ[ℤ[T;T⁻¹]] y))) =
      rowPush col r (v ⊗ₜ[ℤ[T;T⁻¹]]
        rtHom col (.cup (Fin.init r) j' h' (.nil (Fin.init r))) y) := by
  have e : ∀ (a : (I → ℕ) × Bool), Fin.init r j'.castSucc = a →
      ∀ hK : rowList col.obj (Fin.init r) =
        rowList col.obj (Fin.init r ∘ gapSkip j') ++ arcEnds col a,
      rtHom col (.cup (Fin.init r) j' h' (.nil (Fin.init r))) y = rowCast hK.symm
        (rowTensor (rowList col.obj (Fin.init r ∘ gapSkip j')) (arcEnds col a)
          (y ⊗ₜ[ℤ[T;T⁻¹]] cupVector S.datum (col.obj a.1) a.2)) := by
    rintro _ rfl hK
    exact rtHom_cup_first col (Fin.init r) j' h' hj' y
  have ha := init_castSucc_eq r j hj j' hj'
  have hK' : rowList col.obj (Fin.init r) =
      rowList col.obj (Fin.init r ∘ gapSkip j') ++ arcEnds col (r j.castSucc) :=
    ha ▸ rowList_eq_arcEnds col (Fin.init r) j' h' hj'
  rw [e _ ha hK']
  exact (rtHom_cup_first col r j h hj _).trans
    (rowTensor_cons_eq (signed col.obj (r (Fin.last (n + 2)))) (rowList_eq_arcEnds col r j h hj) hK'
      (cons_rowList_gapSkip col r j hj j' hj') (cons_rowList_init col r) v y _)

/-- **A cap at the left end commutes with an end added on the right.** -/
theorem rtHom_cap_rowPush (v : (endObj col (r (Fin.last (n + 2)))).obj.V)
    (z : (RibbonDiagramB.obj (rowObj col.obj (Fin.init r))).obj.V) :
    rtHom col (.cap r j h (.nil (r ∘ gapSkip j))) (rowPush col r (v ⊗ₜ[ℤ[T;T⁻¹]] z)) =
      rowCast (cons_rowList_gapSkip col r j hj j' hj')
        (rowTensor [signed col.obj (r (Fin.last (n + 2)))]
          (rowList col.obj (Fin.init r ∘ gapSkip j')) (v ⊗ₜ[ℤ[T;T⁻¹]]
            rtHom col (.cap (Fin.init r) j' h' (.nil (Fin.init r ∘ gapSkip j'))) z)) := by
  have e : ∀ (a : (I → ℕ) × Bool), Fin.init r j'.castSucc = a →
      ∀ (hK : rowList col.obj (Fin.init r) =
        rowList col.obj (Fin.init r ∘ gapSkip j') ++ arcEnds col a) x
        (t : (RibbonDiagramB.obj (listRow (arcEnds col a))).obj.V),
      rtHom col (.cap (Fin.init r) j' h' (.nil (Fin.init r ∘ gapSkip j'))) (rowCast hK.symm
        (rowTensor (rowList col.obj (Fin.init r ∘ gapSkip j')) (arcEnds col a)
          (x ⊗ₜ[ℤ[T;T⁻¹]] t))) = capForm S.datum (col.obj a.1) a.2 t • x := by
    rintro _ rfl hK x t
    exact rtHom_cap_first col (Fin.init r) j' h' hj' x t
  have ha := init_castSucc_eq r j hj j' hj'
  have hK' : rowList col.obj (Fin.init r) =
      rowList col.obj (Fin.init r ∘ gapSkip j') ++ arcEnds col (r j.castSucc) :=
    ha ▸ rowList_eq_arcEnds col (Fin.init r) j' h' hj'
  obtain ⟨u, rfl⟩ : ∃ u, rowCast hK'.symm (rowTensor (rowList col.obj (Fin.init r ∘ gapSkip j'))
      (arcEnds col (r j.castSucc)) u) = z := by
    obtain ⟨u, hu⟩ := rowTensor_surjective _ _ (rowCast hK' z)
    exact ⟨u, (congrArg (rowCast hK'.symm) hu).trans (rowCast_rowCast _ _ _)⟩
  let c := rowCast hK'.symm ∘ₗ
    rowTensor (rowList col.obj (Fin.init r ∘ gapSkip j')) (arcEnds col (r j.castSucc))
  refine DFunLike.congr_fun (f := rtHom col (.cap r j h (.nil (r ∘ gapSkip j))) ∘ₗ rowPush col r ∘ₗ
      TensorProduct.mk ℤ[T;T⁻¹] _ _ v ∘ₗ c)
    (g := rowCast (cons_rowList_gapSkip col r j hj j' hj') ∘ₗ
      rowTensor [signed col.obj (r (Fin.last (n + 2)))]
        (rowList col.obj (Fin.init r ∘ gapSkip j')) ∘ₗ TensorProduct.mk ℤ[T;T⁻¹] _ _ v ∘ₗ
          rtHom col (.cap (Fin.init r) j' h' (.nil (Fin.init r ∘ gapSkip j'))) ∘ₗ c)
    (TensorProduct.ext' fun x t => ?_) u
  refine ((congrArg (rtHom col (.cap r j h (.nil (r ∘ gapSkip j))))
    (rowTensor_cons_eq (signed col.obj (r (Fin.last (n + 2))))
      (rowList_eq_arcEnds col r j h hj) hK' (cons_rowList_gapSkip col r j hj j' hj')
      (cons_rowList_init col r) v x t).symm).trans (rtHom_cap_first col r j h hj _ t)).trans ?_
  refine ((rowCast (cons_rowList_gapSkip col r j hj j' hj') ∘ₗ
    rowTensor [signed col.obj (r (Fin.last (n + 2)))]
      (rowList col.obj (Fin.init r ∘ gapSkip j')) ∘ₗ
        TensorProduct.mk ℤ[T;T⁻¹] _ _ v).map_smul _ x).symm.trans ?_
  exact congrArg (fun y => rowCast (cons_rowList_gapSkip col r j hj j' hj')
    (rowTensor [signed col.obj (r (Fin.last (n + 2)))]
      (rowList col.obj (Fin.init r ∘ gapSkip j')) (v ⊗ₜ[ℤ[T;T⁻¹]] y))) (e _ ha hK' x t).symm

end Cons

section Two

variable {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  (r : Fin 2 → (I → ℕ) × Bool) (j : Fin 1)
  (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))

include h in
/-- A row of the two ends of an arc. -/
theorem rowList_two : rowList col.obj r = arcEnds col (r j.castSucc) :=
  rowList_eq_arcEnds col r j h (by omega)

/-- **The map of a single cup** takes `1` to the vector of its arc. -/
theorem rtHom_cup_two :
    rtHom col (.cup r j h (.nil r)) (1 : ℤ[T;T⁻¹]) = rowCast (rowList_two col r j h).symm
      (cupVector S.datum (col.obj (r j.castSucc).1) (r j.castSucc).2) :=
  (rtHom_cup_first col r j h (by omega) (1 : ℤ[T;T⁻¹])).trans
    (congrArg (rowCast (rowList_two col r j h).symm)
      (one_smul ℤ[T;T⁻¹] (cupVector S.datum (col.obj (r j.castSucc).1) (r j.castSucc).2)))

/-- **The map of a single cap** is the form of its arc. -/
theorem rtHom_cap_two
    (t : (RibbonDiagramB.obj (listRow (arcEnds col (r j.castSucc)))).obj.V) :
    rtHom col (.cap r j h (.nil (r ∘ gapSkip j))) (rowCast (rowList_two col r j h).symm t) =
      capForm S.datum (col.obj (r j.castSucc).1) (r j.castSucc).2 t :=
  (congrArg (fun y => rtHom col (.cap r j h (.nil (r ∘ gapSkip j)))
      (rowCast (rowList_two col r j h).symm y)) (one_smul ℤ[T;T⁻¹] t).symm).trans
    ((rtHom_cap_first col r j h (by omega) (1 : ℤ[T;T⁻¹]) t).trans
      (mul_one (capForm S.datum (col.obj (r j.castSucc).1) (r j.castSucc).2 t)))

end Two

end FloerLinks.Webster

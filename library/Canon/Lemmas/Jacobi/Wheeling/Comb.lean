import Canon.Lemmas.Jacobi.Wheeling.Tree
import Canon.Lemmas.KashiwaraVergne.Cosimplicial

/-!
# Combs: the rooted trees of left-normed brackets

The left-normed bracketing `((⋯(y z₁)⋯) z_d)` of a word gives a rooted tree, its comb. The Lie
monomial of this bracketing is the iterated commutator of the letters of the word, so the facts
on the trees of bracketing patterns give, for combs: with the root on a strand the comb is the
iterated commutator of the struts, and grafting a comb into a strut is the commutator of this
iterated commutator with the strut.
-/

noncomputable section

namespace FreeMagma

variable {ι : Type*}

/-- The left-normed bracketing pattern `((⋯(y z₁)⋯) z_d)` of the word `y z₁ ⋯ z_d`. -/
def comb (y : ι) (w : List ι) : FreeMagma ι :=
  w.foldl (fun a z => a * FreeMagma.of z) (FreeMagma.of y)

/-- The left-normed bracketing of a word of one letter is the letter. -/
theorem comb_nil (y : ι) : comb y [] = FreeMagma.of y :=
  rfl

/-- The left-normed bracketing of a word with a letter appended is the product of the
bracketing of the word with the letter. -/
theorem comb_append_singleton (y : ι) (w : List ι) (z : ι) :
    comb y (w ++ [z]) = comb y w * FreeMagma.of z := by
  rw [comb, List.foldl_append]
  rfl

/-- The left-normed bracketing of a word has as many letters as the word. -/
theorem length_comb (y : ι) (w : List ι) : (comb y w).length = w.length + 1 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w z ih =>
    rw [comb_append_singleton, List.length_append, List.length_singleton]
    exact congrArg (· + 1) ih

end FreeMagma

namespace FreeLieAlgebra

variable (k : Type*) [CommRing k] {ι : Type*}

/-- The Lie monomial of the left-normed bracketing of a word, evaluated at elements of an
algebra with the commutator as bracket, is the iterated commutator along the word. -/
theorem lift_toFreeAlgebra_monomial_comb {A : Type*} [Ring A] [Algebra k A] (X : ι → A) (y : ι)
    (w : List ι) :
    FreeAlgebra.lift k X (toFreeAlgebra k ι (monomial k ι (FreeMagma.comb y w)))
      = KV.commWord X (y :: w) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [FreeMagma.comb_nil, monomial_of, toFreeAlgebra_of, FreeAlgebra.lift_ι_apply]
    rfl
  | append_singleton w z ih =>
    rw [FreeMagma.comb_append_singleton, monomial_mul, toFreeAlgebra_lie, monomial_of,
      toFreeAlgebra_of, map_sub, map_mul, map_mul, ih, FreeAlgebra.lift_ι_apply]
    simp only [KV.commWord, List.foldl_append, List.foldl_cons, List.foldl_nil]

end FreeLieAlgebra

namespace Jacobi

namespace TangleSpace

open TangleDiagram RootedDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind) {ι : Type*}

/-- The class of the comb of a word in letters coloured by `c`: the rooted tree of the
left-normed bracketing of the letters; zero for the empty word. -/
def comb (c : ι → S) : List ι → TangleSpace k (rootKinds κ)
  | [] => 0
  | y :: w => tree κ c (FreeMagma.comb y w)

/-- The comb of a word is homogeneous of degree the length of the word. -/
theorem comb_mem_degreePart (c : ι → S) (v : List ι) :
    comb (k := k) κ c v ∈ degreePart k (rootKinds κ) v.length := by
  cases v with
  | nil => exact Submodule.zero_mem _
  | cons y w =>
    have h := tree_mem_degreePart (k := k) κ c (FreeMagma.comb y w)
    rw [FreeMagma.length_comb] at h
    exact h

variable [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The comb of a word in letters of plain colours has no legs on the strands. -/
theorem comb_mem_freeLegged (c : ι → S) (hc : ∀ i, κ (c i) = SiteKind.asterisk) (v : List ι) :
    comb (k := k) κ c v ∈ freeLegged (k := k) (rootKinds κ) := by
  cases v with
  | nil => exact Submodule.zero_mem _
  | cons y w => exact tree_mem_freeLegged κ c hc _

/-- The tree of a bracketing pattern followed by a letter `j` is obtained from the tree of the
pattern and the strut from a spare colour `t` to the colour of `j`, by merging the end of the
strut at `t` into the root. -/
theorem tree_mul_of (c : ι → S) {t : S} (ht : κ t = SiteKind.asterisk) (htc : ∀ i, t ≠ c i)
    (m : FreeMagma ι) (j : ι) :
    tree κ c (m * FreeMagma.of j)
      = fuseSum (k := k) (rootKinds κ) none (some t) (rootKinds_none κ)
          ((rootKinds_some κ t).trans ht)
          (tree κ c m * of k (rootKinds κ)
            (struts (some t) (some (c j)) (fun h => htc j (Option.some_injective _ h)) 1)) := by
  have htj : (some t : Option S) ≠ some (c j) := fun h => htc j (Option.some_injective _ h)
  have hT : (ofMagma c m).diagram.legs (some t) = [] :=
    ofMagma_legs_some_eq_nil c (fun i => (htc i).symm) m
  unfold tree
  rw [of_mul_of, fuseSum_of]
  unfold TangleDiagram.fuseSum
  -- only the end of the strut at `t` is merged, and only into the root
  have h1 : ∀ q : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1), q ≠ Sum.inr (Sum.inl 0) →
      ∑ v : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1), fuseTerm k (rootKinds κ) none (some t)
        ((ofMagma c m).diagram.stack (struts (some t) (some (c j)) htj 1)) v q = 0 := by
    intro q hq
    refine Finset.sum_eq_zero fun v _ => fuseTerm_of_notMem_right _ fun h => hq ?_
    rcases q with q | q
    · have h' := (inl_mem_stack_legs (ofMagma c m).diagram
        (struts (some t) (some (c j)) htj 1) (some t) q).mp h
      rw [hT] at h'
      exact absurd h' List.not_mem_nil
    · have h' : q ∈ (struts (some t) (some (c j)) htj 1).legs (some t) :=
        (inr_mem_stack_legs (ofMagma c m).diagram (struts (some t) (some (c j)) htj 1)
          (some t) q).mp h
      rw [struts_legs_left] at h'
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp h'
      exact congrArg Sum.inr (congrArg Sum.inl (Subsingleton.elim i 0))
  have h2 : ∀ v : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1), v ≠ Sum.inl (ofMagma c m).root →
      fuseTerm k (rootKinds κ) none (some t)
        ((ofMagma c m).diagram.stack (struts (some t) (some (c j)) htj 1)) v
        (Sum.inr (Sum.inl 0)) = 0 := by
    intro v hv
    refine fuseTerm_of_notMem_left _ fun h => hv ?_
    rcases v with v | v
    · have h' := (inl_mem_stack_legs (ofMagma c m).diagram
        (struts (some t) (some (c j)) htj 1) none v).mp h
      rw [(ofMagma c m).legs_none] at h'
      exact congrArg Sum.inl (List.mem_singleton.mp h')
    · have h' : v ∈ (struts (some t) (some (c j)) htj 1).legs none :=
        (inr_mem_stack_legs (ofMagma c m).diagram (struts (some t) (some (c j)) htj 1)
          none v).mp h
      rw [struts_legs_of_ne (some t) (some (c j)) htj 1 (Option.some_ne_none t).symm
        (Option.some_ne_none (c j)).symm] at h'
      exact absurd h' List.not_mem_nil
  have hne : (Sum.inl (ofMagma c m).root : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1))
      ≠ Sum.inr (Sum.inl 0) := Sum.inl_ne_inr
  have hv : (Sum.inl (ofMagma c m).root : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1))
      ∈ ((ofMagma c m).diagram.stack (struts (some t) (some (c j)) htj 1)).legs none := by
    refine (inl_mem_stack_legs (ofMagma c m).diagram (struts (some t) (some (c j)) htj 1)
      none _).mpr ?_
    rw [(ofMagma c m).legs_none]
    exact List.mem_singleton_self _
  have hq : (Sum.inr (Sum.inl 0) : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1))
      ∈ ((ofMagma c m).diagram.stack (struts (some t) (some (c j)) htj 1)).legs (some t) := by
    refine (inr_mem_stack_legs (ofMagma c m).diagram (struts (some t) (some (c j)) htj 1)
      (some t) _).mpr ?_
    change Sum.inl 0 ∈ (struts (some t) (some (c j)) htj 1).legs (some t)
    rw [struts_legs_left]
    exact List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩
  have e1 : (∑ q : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1),
      ∑ v : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1), fuseTerm k (rootKinds κ) none (some t)
        ((ofMagma c m).diagram.stack (struts (some t) (some (c j)) htj 1)) v q)
      = of k (rootKinds κ) (((ofMagma c m).diagram.stack
        (struts (some t) (some (c j)) htj 1)).fuse (Sum.inl (ofMagma c m).root)
          (Sum.inr (Sum.inl 0)) hne) := by
    refine (Finset.sum_eq_single (Sum.inr (Sum.inl 0)) (fun q _ hq => h1 q hq)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    refine (Finset.sum_eq_single (Sum.inl (ofMagma c m).root) (fun v _ hv => h2 v hv)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    exact fuseTerm_of_ne _ hne hv hq
  refine Eq.trans ?_ e1.symm
  -- the merged end may as well have the colour of the root
  refine (of_iso (Iso.of_same (V := Option ((ofMagma c m).diagram.V ⊕ Empty))
    (L := {l : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1) // l ≠ Sum.inr (Sum.inl 0)}) rfl
    (fun o => ?_) ..)).symm
  change List.filterMap (fun l : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1) =>
        if h : l ≠ Sum.inr (Sum.inl 0) then
          some (⟨l, h⟩ : {l : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1) // l ≠ Sum.inr (Sum.inl 0)})
        else none)
      (((ofMagma c m).diagram.legs o).map
        (Sum.inl : (ofMagma c m).diagram.L → (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1))
      ++ ((struts (some t) (some (c j)) htj 1).legs o).map
        (Sum.inr : Fin 1 ⊕ Fin 1 → (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1)))
    = List.filterMap (fun l : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1) =>
        if h : l ≠ Sum.inr (Sum.inl 0) then
          some (⟨l, h⟩ : {l : (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1) // l ≠ Sum.inr (Sum.inl 0)})
        else none)
      (((ofMagma c m).diagram.legs o).map
        (Sum.inl : (ofMagma c m).diagram.L → (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1))
      ++ ((struts none (some (c j)) (Option.some_ne_none (c j)).symm 1).legs o).map
        (Sum.inr : Fin 1 ⊕ Fin 1 → (ofMagma c m).diagram.L ⊕ (Fin 1 ⊕ Fin 1)))
  rw [List.filterMap_append, List.filterMap_append]
  congr 1
  by_cases ho1 : o = none
  · subst ho1
    rw [struts_legs_left, struts_legs_of_ne (some t) (some (c j)) htj 1
      (Option.some_ne_none t).symm (Option.some_ne_none (c j)).symm]
    exact (List.filterMap_cons_none (dif_neg (not_not.mpr rfl))).symm
  · by_cases ho2 : o = some t
    · subst ho2
      rw [struts_legs_left, struts_legs_of_ne none (some (c j)) _ 1 ho1 htj]
      exact List.filterMap_cons_none (dif_neg (not_not.mpr rfl))
    · by_cases ho3 : o = some (c j)
      · subst ho3
        rw [struts_legs_right, struts_legs_right]
      · rw [struts_legs_of_ne none (some (c j)) _ 1 ho1 ho3,
          struts_legs_of_ne (some t) (some (c j)) htj 1 ho2 ho3]
        rfl

/-- The comb of a nonempty word followed by a letter `j` is obtained from the comb of the word
and the strut from a spare colour `t` to the colour of `j`, by merging the end of the strut at
`t` into the root. -/
theorem comb_append_singleton (c : ι → S) {t : S} (ht : κ t = SiteKind.asterisk)
    (htc : ∀ i, t ≠ c i) {v : List ι} (hv : v ≠ []) (j : ι) :
    comb κ c (v ++ [j])
      = fuseSum (k := k) (rootKinds κ) none (some t) (rootKinds_none κ)
          ((rootKinds_some κ t).trans ht)
          (comb κ c v * of k (rootKinds κ)
            (struts (some t) (some (c j)) (fun h => htc j (Option.some_injective _ h)) 1)) := by
  cases v with
  | nil => exact absurd rfl hv
  | cons y w =>
    change tree κ c (FreeMagma.comb y (w ++ [j])) = _
    rw [FreeMagma.comb_append_singleton]
    exact tree_mul_of κ c ht htc (FreeMagma.comb y w) j

/-- Grafting the comb of a word into the strut from the strand `z` to the colour of a letter
`j`, at a colour `s`: for `c j = s` the result is the commutator of the iterated commutator of
the struts along the word with the strut of `j`; otherwise it is zero. -/
theorem graft_comb_struts (c : ι → S) {z : S} (hz : κ z = SiteKind.interval)
    (hc : ∀ i, κ (c i) = SiteKind.asterisk) (hzc : ∀ i, z ≠ c i) (v : List ι) (s : S)
    (hs : κ s = SiteKind.asterisk) (j : ι) :
    graft κ s hs (comb κ c v) (of k κ (struts z (c j) (hzc j) 1))
      = if c j = s then
          KV.commWord (fun i => of k κ (struts z (c i) (hzc i) 1)) v
            * of k κ (struts z (c j) (hzc j) 1)
          - of k κ (struts z (c j) (hzc j) 1)
            * KV.commWord (fun i => of k κ (struts z (c i) (hzc i) 1)) v
        else 0 := by
  cases v with
  | nil =>
    have h0 : KV.commWord (fun i => of k κ (struts z (c i) (hzc i) 1)) [] = 0 := rfl
    rw [h0, zero_mul, mul_zero, sub_zero, ite_self]
    exact LinearMap.congr_fun (map_zero (graft κ s hs)) _
  | cons y w =>
    rw [← FreeLieAlgebra.lift_toFreeAlgebra_monomial_comb k]
    exact graft_tree_struts κ c hz hc hzc (FreeMagma.comb y w) s hs j

end TangleSpace

end Jacobi

end

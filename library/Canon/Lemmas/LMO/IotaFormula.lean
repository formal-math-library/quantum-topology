import Canon.LMO.IotaFormula
import Canon.Lemmas.LMO.Trees
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.ChordDiagram.Splice
import Canon.Lemmas.Jacobi.Truncation

/-!
# Values of the formula of Le, Murakami and Ohtsuki

Lemmas for computing with the formula for the map `ι_n` on Gauss codes and on chord diagrams.

* Values of the formula on Gauss codes: the empty code, the circle without chords, the circle
  with one chord; the same for the formula on the chord diagrams with these codes. For `n = 0`
  the code without chords on any number of circles gives the empty graph.
* The element `T_m^n` consists of graphs with `m - 2n` trivalent vertices, and the formula sends
  a chord diagram with `d` chords on `k` circles to a combination of graphs with `2d - 2nk`
  trivalent vertices (`LMO.iota.value_mem_trivalentPart`).
-/

noncomputable section

namespace LMO

open Jacobi ChordDiagram

open tree forest

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-! ### The formula on Gauss codes -/

/-- The value of the formula on a code, written for the list of its words. -/
theorem iota.code_eq (δ : R) (n : ℕ) {k : ℕ} (w : Fin k → List ℕ) (ws : List (List ℕ))
    (hw : List.ofFn w = ws) :
    iota.code R δ n w =
      if h : ∀ p, partner (letters ws) p ≠ p then
        haveI : IsEmpty {p // partner (letters ws) p = p} := ⟨fun p => h p.1 p.2⟩
        Space.relabelLegs R (Equiv.equivEmpty _)
          (Space.contract R δ (partner (letters ws)) (partner_partner _)
            (iota.forestCircles R n (ws.map List.length)))
      else 0 := by
  subst hw; rfl

omit [Algebra ℚ R] in
/-- Gluing nothing on the empty graph gives the empty graph. -/
theorem contract_nil (δ : R) {L : Type} [DecidableEq L] [Fintype L] [IsEmpty L] (m : L → L)
    (hm : ∀ l, m (m l) = l) (e : {l // m l = l} ≃ Empty) (x : Space R L)
    (hx : x = (Diagram.nil (Fin 0) L).cls R) :
    Space.relabelLegs R e (Space.contract R δ m hm x) = 1 := by
  subst hx
  rw [Space.contract_cls, map_smul, Space.relabelLegs_cls, Space.one_def]
  have h0 : (Diagram.nil (Fin 0) L).glueLoops m = 0 := by
    unfold Diagram.glueLoops
    rw [Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨l, -, -⟩ := Finset.mem_image.1 hx
      exact isEmptyElim l
  rw [h0, pow_zero, one_smul]
  congr 1
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

/-- The formula gives the empty graph on the code without circles. -/
theorem iota.code_empty (δ : R) (n : ℕ) (w : Fin 0 → List ℕ) : iota.code R δ n w = 1 := by
  rw [iota.code_eq R δ n w [] rfl,
    dif_pos (show ∀ p : Fin (List.map List.length ([] : List (List ℕ))).sum,
      partner (letters []) p ≠ p from fun p => Fin.elim0 p)]
  have : IsEmpty (Fin (List.map List.length ([] : List (List ℕ))).sum) :=
    inferInstanceAs (IsEmpty (Fin 0))
  exact contract_nil R _ _ _ _ _ rfl

/-- For circles without feet the elements `T_0^0` side by side are the empty graph. -/
theorem iota.forestCircles_zero : ∀ (ms : List ℕ) [IsEmpty (Fin ms.sum)],
    iota.forestCircles R 0 ms = (Diagram.nil (Fin 0) (Fin ms.sum)).cls R := by
  intro ms
  induction ms with
  | nil => intro _; rfl
  | cons m ms ih =>
    intro hE
    have hsum : m + ms.sum = 0 := by
      by_contra h
      exact hE.false ⟨0, Nat.pos_of_ne_zero h⟩
    obtain rfl : m = 0 := by omega
    have hE' : IsEmpty (Fin ms.sum) := ⟨fun p => by have := p.2; omega⟩
    change Space.relabelLegs R finSumFinEquiv
      (Space.union R (forest R 0 (Fin 0)) (iota.forestCircles R 0 ms)) = _
    have hf : forest R 0 (Fin 0) = (Diagram.nil (Fin 0) (Fin 0)).cls R := by
      rw [forest, dif_pos (by simp)]
    rw [ih, union_nil_right, hf, Space.relabelLegs_cls]
    congr 1
    exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact hE.elim l]

/-- The formula for `ι_0` gives the empty graph on the code without chords, on any number of
circles: `T_0^0` is the empty graph. -/
theorem iota.code_zero_empty (δ : R) (k : ℕ) :
    iota.code R δ 0 (fun _ : Fin k => ([] : List ℕ)) = 1 := by
  have hw : List.ofFn (fun _ : Fin k => ([] : List ℕ)) = List.replicate k [] :=
    List.ofFn_const k []
  have hs : ((List.replicate k ([] : List ℕ)).map List.length).sum = 0 := by simp
  have hE : IsEmpty (Fin ((List.replicate k ([] : List ℕ)).map List.length).sum) :=
    ⟨fun p => by have := p.2; omega⟩
  rw [iota.code_eq R δ 0 _ _ hw, dif_pos (fun p => isEmptyElim p)]
  exact contract_nil R _ _ _ _ _ (iota.forestCircles_zero R _)

/-- For one circle with `m` feet the element glued to the feet is `T_m^n`. -/
theorem iota.forestCircles_single (n m : ℕ) :
    iota.forestCircles R n [m] = forest R n (Fin m) := by
  change Space.relabelLegs R finSumFinEquiv
    (Space.union R (forest R n (Fin m)) ((Diagram.nil (Fin 0) (Fin 0)).cls R)) = _
  rw [union_nil_right]
  have he : ((Equiv.sumEmpty (Fin m) (Fin 0)).symm.trans finSumFinEquiv) =
      Equiv.refl (Fin m) := by
    ext a
    rfl
  rw [he, relabelLegs_refl]

/-- `T_2^1` is the strut. -/
theorem forest_one_two : forest R 1 (Fin 2) = Space.of R 0 strut := by
  rw [forest_one, treeOn_eq R (Fin 2) 0 rfl, tree_zero,
    Space.relabelLegs_cls, eq_strut (Diagram.relabelLegs _ _), Diagram.cls_fin]

/-- For `n = 1` the formula sends the circle with one chord to `δ` times the empty graph: the
circle is replaced by `T_2`, an edge, which closes the chord up to a circle without vertices. -/
theorem iota.code_theta (δ : R) : iota.code R δ 1 ![[0, 0]] = δ • 1 := by
  rw [iota.code_eq R δ 1 _ [[0, 0]] rfl, dif_pos (by decide)]
  have key : ∀ (m : Fin 2 → Fin 2) (hm : ∀ l, m (m l) = l) (e : {l // m l = l} ≃ Empty)
      (x : Space R (Fin 2)), m = ![1, 0] → x = Space.of R 0 strut →
      Space.relabelLegs R e (Space.contract R δ m hm x) = δ • 1 := by
    intro m hm e x hm' hx
    subst hm' hx
    rw [← contract_strut R δ]
    congr 2
    exact Subsingleton.elim _ _
  refine key _ _ _ _ (funext (show ∀ x : Fin 2,
    (partner (letters [[0, 0]]) x : Fin 2) = (![1, 0] : Fin 2 → Fin 2) x by decide)) ?_
  change iota.forestCircles R 1 [2] = _
  rw [iota.forestCircles_single, forest_one_two]

/-- For `n ≥ 1` the formula sends the circle without chords to zero: `T_0^n = 0`. -/
theorem iota.code_circle (δ : R) (n : ℕ) :
    iota.code R δ (n + 1) (fun _ : Fin 1 => ([] : List ℕ)) = 0 := by
  rw [iota.code_eq R δ (n + 1) _ [[]] rfl]
  split_ifs with h
  · have h0 : iota.forestCircles R (n + 1) (List.map List.length [([] : List ℕ)]) = 0 := by
      change iota.forestCircles R (n + 1) [0] = _
      rw [iota.forestCircles_single, forest_eq_zero R (n + 1) (Fin 0) (by simp)]
      rfl
    rw [h0, map_zero, map_zero]
  · rfl

/-! ### Numbers of trivalent vertices -/

omit [Algebra ℚ R] in
/-- Renaming the legs does not change the number of trivalent vertices. -/
theorem relabelLegs_mem_trivalentPart {L M : Type*} [DecidableEq L] [DecidableEq M] (e : L ≃ M)
    {d : ℕ} {x : Space R L} (hx : x ∈ Space.trivalentPart R L d) :
    Space.relabelLegs R e x ∈ Space.trivalentPart R M d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [← Diagram.cls_fin, Space.relabelLegs_cls]
    have h := Space.cls_mem_trivalentPart R (D.relabelLegs e)
    rwa [Fintype.card_fin] at h
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

omit [Algebra ℚ R] in
/-- Gluing legs does not change the number of trivalent vertices. -/
theorem contract_mem_trivalentPart {L : Type*} [DecidableEq L] [Fintype L] (δ : R) (m : L → L)
    (hm : ∀ l, m (m l) = l) {d : ℕ} {x : Space R L} (hx : x ∈ Space.trivalentPart R L d) :
    Space.contract R δ m hm x ∈ Space.trivalentPart R {l : L // m l = l} d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [Space.contract_of]
    have h := Space.cls_mem_trivalentPart R (D.glue m (D.glueValid_of_involutive hm))
    rw [Fintype.card_fin] at h
    exact Submodule.smul_mem _ _ h
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The element `T_{k+2}` is a combination of trees with `k` trivalent vertices. -/
theorem tree_mem_trivalentPart (k : ℕ) : tree R k ∈ Space.trivalentPart R (Fin (k + 2)) k := by
  unfold tree
  refine Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ ?_
  have h := Space.cls_mem_trivalentPart R (comb τ)
  rwa [Fintype.card_fin] at h

/-- The element `T` on a set of `k + 2` legs is a combination of trees with `k` trivalent
vertices. -/
theorem treeOn_mem_trivalentPart (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] (k : ℕ)
    (h : Fintype.card α = k + 2) : treeOn R α ∈ Space.trivalentPart R α k := by
  rw [treeOn_eq R α k h]
  exact relabelLegs_mem_trivalentPart R _ (tree_mem_trivalentPart R k)

/-- For one circle with `k + 2` feet and `n = 1` the element glued to the feet has `k` trivalent
vertices. -/
theorem iota.forestCircles_one_mem (ms : List ℕ) (k : ℕ) (h : ms = [k + 2]) :
    iota.forestCircles R 1 ms ∈ Space.trivalentPart R (Fin ms.sum) k := by
  subst h
  rw [iota.forestCircles_single, forest_one]
  exact treeOn_mem_trivalentPart R (Fin (k + 2)) k (Fintype.card_fin _)

/-- For `n = 1` the formula sends a word with `k + 2` letters to a combination of graphs with `k`
trivalent vertices. -/
theorem iota.code_one_mem_trivalentPart (δ : R) (w : Fin 1 → List ℕ) (k : ℕ)
    (h : (w 0).length = k + 2) : iota.code R δ 1 w ∈ Space.trivalentPart R Empty k := by
  unfold iota.code
  split_ifs with hp
  · refine relabelLegs_mem_trivalentPart R _ (contract_mem_trivalentPart R _ _ _ ?_)
    refine iota.forestCircles_one_mem R _ k ?_
    simp [h]
  · exact zero_mem _

/-- The codes of a chord diagram have twice as many letters as the diagram has chords. -/
theorem length_of_mem_codes {k : ℕ} (D : OnCircles k) {w : Fin k → List ℕ} (hw : w ∈ D.1) :
    ∑ c, (w c).length = 2 * D.order := by
  obtain ⟨v, hv, rfl⟩ := D.exists_mk
  obtain ⟨u, hu, rfl⟩ := mem_codes.mp hw
  have h1 : ∑ c, (standardize u c).length = ∑ c, (v c).length :=
    Finset.sum_congr rfl fun c _ => by rw [length_standardize, (hu c).perm.length_eq]
  rw [h1, OnCircles.order_mk, ← length_flat, hv.length_flat, Nat.mul_div_cancel_left _ (by decide)]

/-- For `n = 1` the formula sends a diagram with `k + 1` chords on one circle to a combination of
graphs with `2k` trivalent vertices. -/
theorem iota.value_one_mem_trivalentPart (δ : R) (D : OnCircles 1) (k : ℕ) (h : D.order = k + 1) :
    iota.value R δ 1 D ∈ Space.trivalentPart R Empty (2 * k) := by
  unfold iota.value
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w hw => ?_)
  refine iota.code_one_mem_trivalentPart R δ w (2 * k) ?_
  have := length_of_mem_codes D hw
  rw [Fin.sum_univ_one, h] at this
  omega

/-! ### The formula on one circle -/

/-- The formula sends the diagram without chords on one circle to zero, for `n ≥ 1`. -/
theorem iota.value_circle (δ : R) (n : ℕ) :
    iota.value R δ (n + 1) (OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) isCode_empty) = 0 := by
  have hc : (OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) isCode_empty).1 = {fun _ => []} := by
    change codes (fun _ : Fin 1 => ([] : List ℕ)) = _
    decide
  unfold iota.value
  rw [hc, Finset.sum_singleton, iota.code_circle, smul_zero]

/-- For `n = 1` the formula sends the diagram with one chord on one circle to `δ` times the
empty graph. -/
theorem iota.value_theta (δ : R) :
    iota.value R δ 1 (OnCircles.mk ![[0, 0]] (by decide)) = δ • 1 := by
  have hc : (OnCircles.mk ![[0, 0]] (by decide) : OnCircles 1).1 = {![[0, 0]]} := by
    change codes ![[0, 0]] = _
    decide
  unfold iota.value
  rw [hc, Finset.card_singleton, Finset.sum_singleton, iota.code_theta]
  simp

/-! ### Numbers of trivalent vertices, for any `n` and any number of circles -/

omit [Algebra ℚ R] in
/-- The disjoint union adds the numbers of trivalent vertices. -/
theorem union_mem_trivalentPart {L M : Type*} [DecidableEq L] [DecidableEq M] {i j : ℕ}
    {x : Space R L} {y : Space R M} (hx : x ∈ Space.trivalentPart R L i)
    (hy : y ∈ Space.trivalentPart R M j) :
    Space.union R x y ∈ Space.trivalentPart R (L ⊕ M) (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, rfl⟩ := hy
      rw [Space.union_of_of]
      have h := Space.cls_mem_trivalentPart R (D.sum E)
      rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
    | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [map_add, LinearMap.add_apply]; exact add_mem hx hx'
  | smul r x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

/-- The element `T_m^n` is a combination of graphs with `m - 2n` trivalent vertices: `n` trees
on `m` legs in all. -/
theorem forest_mem_trivalentPart (n : ℕ) :
    ∀ (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α],
      forest R n α ∈ Space.trivalentPart R α (Fintype.card α - 2 * n) := by
  induction n with
  | zero =>
    intro α _ _ _
    rw [forest]
    split_ifs with h
    · have h0 := Space.cls_mem_trivalentPart R
        (@Diagram.nil (Fin 0) α _ (Fintype.card_eq_zero_iff.mp h))
      rw [Fintype.card_fin] at h0
      rw [h]
      exact h0
    · exact zero_mem _
  | succ n ih =>
    intro α _ _ _
    rw [forest]
    refine Submodule.sum_mem _ fun B hB => ?_
    have hB2 : 2 ≤ B.card := (Finset.mem_filter.mp hB).2.1
    have hc : Fintype.card {a // a ∉ B} = Fintype.card α - B.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hle := Finset.card_le_univ B
    by_cases hlt : Fintype.card {a // a ∉ B} < 2 * n
    · rw [forest_eq_zero R n {a // a ∉ B} hlt, map_zero, map_zero]
      exact zero_mem _
    · have h1 := treeOn_mem_trivalentPart R {a // a ∈ B} (B.card - 2)
        (by rw [Fintype.card_coe]; omega)
      have h3 := relabelLegs_mem_trivalentPart R (Equiv.sumCompl (· ∈ B))
        (union_mem_trivalentPart R h1 (ih {a // a ∉ B}))
      have he : B.card - 2 + (Fintype.card {a // a ∉ B} - 2 * n)
          = Fintype.card α - 2 * (n + 1) := by omega
      rwa [he] at h3

/-- The elements `T_m^n` side by side vanish when there are fewer than `2n` points for each of
them on average: one of them has fewer than `2n` legs. -/
theorem iota.forestCircles_eq_zero (n : ℕ) :
    ∀ ms : List ℕ, ms.sum < 2 * n * ms.length → iota.forestCircles R n ms = 0 := by
  intro ms
  induction ms with
  | nil => intro h; simp at h
  | cons m ms ih =>
    intro h
    rw [List.sum_cons, List.length_cons, Nat.mul_succ] at h
    change Space.relabelLegs R finSumFinEquiv
      (Space.union R (forest R n (Fin m)) (iota.forestCircles R n ms)) = 0
    by_cases hm : m < 2 * n
    · rw [forest_eq_zero R n (Fin m) (by rwa [Fintype.card_fin]), map_zero,
        LinearMap.zero_apply, map_zero]
    · rw [ih (by omega), map_zero, map_zero]

/-- The elements `T_m^n` side by side, for a list `ms` of numbers of legs, are a combination of
graphs with `ms.sum - 2n * ms.length` trivalent vertices. -/
theorem iota.forestCircles_mem_trivalentPart (n : ℕ) :
    ∀ ms : List ℕ, iota.forestCircles R n ms ∈
      Space.trivalentPart R (Fin ms.sum) (ms.sum - 2 * n * ms.length) := by
  intro ms
  induction ms with
  | nil =>
    have h := Space.cls_mem_trivalentPart R (Diagram.nil (Fin 0) (Fin 0))
    rwa [Fintype.card_fin] at h
  | cons m ms ih =>
    by_cases hm : m < 2 * n
    · have h0 : iota.forestCircles R n (m :: ms) = 0 := by
        change Space.relabelLegs R finSumFinEquiv
          (Space.union R (forest R n (Fin m)) (iota.forestCircles R n ms)) = 0
        rw [forest_eq_zero R n (Fin m) (by rwa [Fintype.card_fin]), map_zero,
          LinearMap.zero_apply, map_zero]
      rw [h0]
      exact zero_mem _
    · by_cases hs : ms.sum < 2 * n * ms.length
      · have h0 : iota.forestCircles R n (m :: ms) = 0 := by
          change Space.relabelLegs R finSumFinEquiv
            (Space.union R (forest R n (Fin m)) (iota.forestCircles R n ms)) = 0
          rw [iota.forestCircles_eq_zero R n ms hs, map_zero, map_zero]
        rw [h0]
        exact zero_mem _
      · have h1 := forest_mem_trivalentPart R n (Fin m)
        rw [Fintype.card_fin] at h1
        have h3 := relabelLegs_mem_trivalentPart R (finSumFinEquiv (m := m) (n := ms.sum))
          (union_mem_trivalentPart R h1 ih)
        have he : m - 2 * n + (ms.sum - 2 * n * ms.length)
            = (m :: ms).sum - 2 * n * (m :: ms).length := by
          rw [List.sum_cons, List.length_cons, Nat.mul_succ]
          omega
        rw [he] at h3
        exact h3

/-- The formula for `ι_n` gives, on a family of `k` words, a combination of graphs whose number
of trivalent vertices is the total length of the words minus `2nk`. -/
theorem iota.code_mem_trivalentPart (δ : R) (n : ℕ) {k : ℕ} (w : Fin k → List ℕ) :
    iota.code R δ n w ∈ Space.trivalentPart R Empty (∑ c, (w c).length - 2 * n * k) := by
  unfold iota.code
  split_ifs with h
  · have : IsEmpty {p // partner (letters (List.ofFn w)) p = p} := ⟨fun p => h p.1 p.2⟩
    have h1 := iota.forestCircles_mem_trivalentPart R n ((List.ofFn w).map List.length)
    have hs : ((List.ofFn w).map List.length).sum = ∑ c, (w c).length := by
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    have hl : ((List.ofFn w).map List.length).length = k := by
      rw [List.length_map, List.length_ofFn]
    rw [hl] at h1
    have h2 := relabelLegs_mem_trivalentPart R (Equiv.equivEmpty _)
      (contract_mem_trivalentPart R δ (partner (letters (List.ofFn w)))
        (partner_partner _) h1)
    have he : ((List.ofFn w).map List.length).sum - 2 * n * k
        = ∑ c, (w c).length - 2 * n * k := by rw [hs]
    rw [← he]
    exact h2
  · exact zero_mem _

/-- The formula for `ι_n` sends a chord diagram with `d` chords on `k` circles to a combination
of graphs with `2d - 2nk` trivalent vertices: each circle, with `m` feet, is replaced by `n`
trees with `m - 2n` trivalent vertices in all. -/
theorem iota.value_mem_trivalentPart (δ : R) (n : ℕ) {k : ℕ} (D : OnCircles k) :
    iota.value R δ n D ∈ Space.trivalentPart R Empty (2 * D.order - 2 * n * k) := by
  unfold iota.value
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w hw => ?_)
  have h := iota.code_mem_trivalentPart R δ n w
  rwa [length_of_mem_codes D hw] at h

end LMO

end

/-
The state sum of a sliced diagram through the scan of its rows.
-/
import Canon.Lemmas.Hopf.ScanSumCross
import Canon.Lemmas.Hopf.ScanSumMin
import Canon.Lemmas.Diagram.SlicedScanOK

/-!
# The tangle form as the state sum of the scan

The state sum `Hopf.tangleForm` of a sliced diagram without upper ends is the state sum
`Hopf.scanSum` of the scan of the diagram: a sum, over the choices of a term of the R-matrix or
of its inverse for every crossing, of products of matrix entries of words in the Hopf algebra,
one for each arc, and of traces, one for each closed component.

## Main results

* `Hopf.pieceOp_scanSum`, `Hopf.rowOp_scanSum`, `Hopf.wordOp_scanSum`: reading a piece, a row, a
  word.
* `Hopf.tangleForm_seg_eq_scanSum`: the tangle form is the state sum of the scan.
* `Hopf.tangleForm_eq_sum_prod`: the tangle form of a diagram whose scan consists of arcs from
  the place `2 j + 1` to the place `2 j`.
-/

namespace Hopf

open Diagram Diagram.Sliced TensorProduct

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ} {J : Type*}
  [Fintype J]

/-- Reading one piece: the action of the piece on the state sum of a scan state is the state sum
of the next scan state. -/
theorem pieceOp_scanSum (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (aP bP aN bN : J → A) (hR : R = ∑ j, aP j ⊗ₜ[k] bP j)
    (hRinv : Ring.inverse R = ∑ j, aN j ⊗ₜ[k] bN j) (i a b : ℕ) (e : Elementary)
    (st : ScanState) (r : ℕ) (hst : ScanOK st (b + e.ends true + r)) :
    pieceOp ρ R κ e b (scanSum ρ κ aP bP aN bN st) =
      scanSum ρ κ aP bP aN bN (pieceStep i a b e st) := by
  funext l
  cases e with
  | id => exact pieceOp_scanSum_id ρ R κ aP bP aN bN i a b st _ hst (by simp only [Elementary.ends]; omega) l
  | crossPos =>
    exact pieceOp_scanSum_cross ρ R κ aP bP aN bN hR hRinv i a b _ rfl st _ hst
      (by simp only [Elementary.ends]; omega) l
  | crossNeg =>
    exact pieceOp_scanSum_cross ρ R κ aP bP aN bN hR hRinv i a b _ rfl st _ hst
      (by simp only [Elementary.ends]; omega) l
  | max => exact pieceOp_scanSum_max ρ R κ aP bP aN bN i a b st l
  | min =>
    exact pieceOp_scanSum_min ρ R κ aP bP aN bN i a b st _ hst (by simp only [Elementary.ends]; omega) l

/-- Reading the rest of a row. -/
theorem rowOp_scanSum (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (aP bP aN bN : J → A) (hR : R = ∑ j, aP j ⊗ₜ[k] bP j)
    (hRinv : Ring.inverse R = ∑ j, aN j ⊗ₜ[k] bN j) (i : ℕ) (s : List Elementary) (a b : ℕ)
    (st : ScanState) (r : ℕ) (hst : ScanOK st (b + simpleEnds s true + r)) :
    rowOp ρ R κ s b (scanSum ρ κ aP bP aN bN st) =
        scanSum ρ κ aP bP aN bN (rowScan i s a b st) ∧
      ScanOK (rowScan i s a b st) (b + simpleEnds s false + r) := by
  induction s generalizing a b st r with
  | nil => exact ⟨rfl, hst⟩
  | cons e s ih =>
    have hst' : ScanOK st (b + e.ends true + (simpleEnds s true + r)) := by
      have : b + simpleEnds (e :: s) true + r = b + e.ends true + (simpleEnds s true + r) := by
        rw [simpleEnds_cons]
        omega
      rwa [this] at hst
    have h1 := scanOK_pieceStep i a b e st _ hst'
    have h2 : ScanOK (pieceStep i a b e st) (b + e.ends false + simpleEnds s true + r) := by
      have : b + e.ends false + simpleEnds s true + r =
          b + e.ends false + (simpleEnds s true + r) := by omega
      rwa [this]
    obtain ⟨h3, h4⟩ := ih (a + e.ends true) (b + e.ends false) (pieceStep i a b e st) r h2
    refine ⟨?_, ?_⟩
    · simp only [rowOp, rowScan]
      rw [pieceOp_scanSum ρ R κ aP bP aN bN hR hRinv i a b e st _ hst', h3]
    · simp only [rowScan]
      have : b + simpleEnds (e :: s) false + r = b + e.ends false + simpleEnds s false + r := by
        rw [simpleEnds_cons]
        omega
      rwa [this]

/-- Reading the rows of a sliced word. -/
theorem wordOp_scanSum (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (aP bP aN bN : J → A) (hR : R = ∑ j, aP j ⊗ₜ[k] bP j)
    (hRinv : Ring.inverse R = ∑ j, aN j ⊗ₜ[k] bN j) (w : List (List Elementary)) (i bot N : ℕ)
    (hw : IsSliced w bot N) (st : ScanState) (hst : ScanOK st N) :
    wordOp ρ R κ w (scanSum ρ κ aP bP aN bN st) =
      scanSum ρ κ aP bP aN bN (scanFrom i w st) := by
  induction w generalizing i N st with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := hw
    subst h1
    have h3 := rowOp_scanSum ρ R κ aP bP aN bN hR hRinv i s 0 0 st 0 (by simpa using hst)
    simp only [wordOp, List.foldl_cons, scanFrom]
    rw [h3.1]
    exact ih (i + 1) _ h2 _ (by simpa using h3.2)

/-- The tangle form of a sliced word without upper ends is the state sum of its scan. -/
theorem tangleForm_seg_eq_scanSum (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (aP bP aN bN : J → A) (hR : R = ∑ j, aP j ⊗ₜ[k] bP j)
    (hRinv : Ring.inverse R = ∑ j, aN j ⊗ₜ[k] bN j) (w : List (List Elementary)) (b : ℕ)
    (hw : IsSliced w b 0) (l : ℕ → Bool × Fin n) :
    tangleForm ρ R κ w (seg l 0 b) = scanSum ρ κ aP bP aN bN (scan w) l := by
  rw [tangleForm_seg ρ R κ w b hw]
  have h0 : (fun _ : ℕ → Bool × Fin n => (1 : k)) = scanSum ρ κ aP bP aN bN ([], [], 0) := by
    funext l'
    rw [scanSum_nil]
  rw [h0, wordOp_scanSum ρ R κ aP bP aN bN hR hRinv w 0 b 0 hw _ scanOK_nil]
  rfl

/-- The weight of a list of arcs does not change when some of the arcs are turned around. -/
theorem arcsWeight_of_forall₂_swap (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (lit : Event → A)
    {arcs arcs' : List Arc} (h : List.Forall₂ (fun c c' : Arc => c' = c ∨ c' = c.swap) arcs arcs')
    (l : ℕ → Bool × Fin n) : arcsWeight ρ lit arcs l = arcsWeight ρ lit arcs' l := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [arcsWeight_cons, arcsWeight_cons, ih]
    rcases h with rfl | rfl
    · rfl
    · rw [arcWeight_swap]

/-- The list of the pairs `f j`, `g j` for `j < m` as a segment of a sequence. -/
theorem flatMap_range_pair_eq_seg {α : Type*} (m : ℕ) (f g : ℕ → α) :
    (List.range m).flatMap (fun j => [f j, g j]) =
      seg (fun x => if x % 2 = 0 then f (x / 2) else g (x / 2)) 0 (2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, show 2 * (m + 1) = 2 * m + 2 by ring, seg_add]
    congr 1
    simp [seg, List.ofFn_succ, Nat.add_mod, Nat.add_div]

/-- The tangle form of a diagram of a bottom tangle whose scan has the arcs `path j`. -/
theorem tangleForm_eq_sum_prod (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A)
    (κ : A) (aP bP aN bN : J → A) (hR : R = ∑ j, aP j ⊗ₜ[k] bP j)
    (hRinv : Ring.inverse R = ∑ j, aN j ⊗ₜ[k] bN j) (T : List (List Elementary)) (m : ℕ)
    (hT : IsSliced T (2 * m) 0) (path back : Fin m → List Event) (arcs' : List Arc)
    (hloops : (scan T).2.1 = [])
    (hF2 : List.Forall₂ (fun c c' : Arc => c' = c ∨ c' = c.swap) (scan T).1 arcs')
    (hperm : arcs'.Perm
      ((List.finRange m).map fun j => (2 * j.val + 1, 2 * j.val, path j, back j)))
    (hn : 0 < n) (a b : Fin m → Fin n) :
    tangleForm ρ R κ T ((List.finRange m).flatMap fun j => [(false, a j), (true, b j)]) =
      ∑ f : Fin (scan T).2.2 → J, ∏ j : Fin m,
        ρ (evWord k κ (legAt aP f) (legAt bP f) (legAt aN f) (legAt bN f) (path j)) (a j) (b j) := by
  classical
  let d : Fin n := ⟨0, hn⟩
  let a' : ℕ → Bool × Fin n := fun x => (false, if h : x < m then a ⟨x, h⟩ else d)
  let b' : ℕ → Bool × Fin n := fun x => (true, if h : x < m then b ⟨x, h⟩ else d)
  let l : ℕ → Bool × Fin n := fun x => if x % 2 = 0 then a' (x / 2) else b' (x / 2)
  have hlist : ((List.finRange m).flatMap fun j => [(false, a j), (true, b j)]) =
      seg l 0 (2 * m) := by
    rw [← flatMap_range_pair_eq_seg m a' b', ← List.map_coe_finRange_eq_range,
      List.flatMap_map]
    refine List.flatMap_congr fun j _ => ?_
    simp [a', b']
  rw [hlist, tangleForm_seg_eq_scanSum ρ R κ aP bP aN bN hR hRinv T (2 * m) hT l]
  unfold scanSum
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hloops, List.map_nil, List.prod_nil, one_mul,
    arcsWeight_of_forall₂_swap ρ _ hF2 l, arcsWeight_perm ρ _ hperm l]
  unfold arcsWeight
  rw [List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : l (2 * j.val + 1) = (true, b j) := by
    have : (2 * j.val + 1) % 2 = 1 := by omega
    have h2 : (2 * j.val + 1) / 2 = j.val := by omega
    simp [l, b', this, h2]
  have h2 : l (2 * j.val) = (false, a j) := by
    have : (2 * j.val) % 2 = 0 := by omega
    have h2 : (2 * j.val) / 2 = j.val := by omega
    simp [l, a', this, h2]
  simp only [Function.comp, arcWeight, h1, h2, arcEntry]
  simp
  rfl

/-- The tangle form of a word all of whose rows are empty is `1`. -/
theorem tangleForm_of_forall_eq_nil (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A)
    (κ : A)
    (T : List (List Elementary)) (hT : ∀ row ∈ T, row = []) : tangleForm ρ R κ T [] = 1 := by
  unfold tangleForm
  have key : ∀ (T : List (List Elementary)) (G : List (Bool × Fin n) → k),
      (∀ row ∈ T, row = []) →
      T.foldl (fun G s l => ∑ u : Fin (simpleEnds s true) → Bool × Fin n,
        rowWeight ρ R κ s l (List.ofFn u) * G (List.ofFn u)) G [] = G [] := by
    intro T
    induction T with
    | nil => intro G _; rfl
    | cons s T ih =>
      intro G h
      have hs : s = [] := h s List.mem_cons_self
      subst hs
      rw [List.foldl_cons, ih _ fun row hrow => h row (List.mem_cons_of_mem _ hrow)]
      change ∑ u : Fin 0 → Bool × Fin n,
        rowWeight ρ R κ [] [] (List.ofFn u) * G (List.ofFn u) = G []
      simp [rowWeight]
  rw [key T _ hT]
  simp

end Hopf

import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.Fuse
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# State sums of a structure tensor on Jacobi diagrams on a skeleton

A tensor with three indices in a finite set that is alternating and satisfies the Jacobi identity
extends from graphs to diagrams on a skeleton: every site contributes a factor computed from the
colours of its legs, and a factor that turns the exchange of two neighbours into the contraction
with the tensor respects STU.

## Main definitions

* `Jacobi.IsStructureTensor f`
* `Jacobi.TangleDiagram.tensorSum`, `Jacobi.TangleSpace.tensorLift`
-/

noncomputable section

namespace Jacobi

open Equiv Finset

namespace Diagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
variable {V L V' L' : Type*}

section general

variable [Fintype V] [Fintype L] [Fintype V'] [Fintype L'] [DecidableEq V] [DecidableEq L]
  [DecidableEq V'] [DecidableEq L']

/-- The state sum of a graph whose vertices and legs are renamed. -/
theorem stateSum_map_sumCongr (f : ι → ι → ι → R) (D : Diagram V L) (g : V ≃ V') (e : L ≃ L')
    (c' : L' → ι) :
    stateSum f (D.map (Equiv.sumCongr (Equiv.prodCongr g (Equiv.refl (Fin 3))) e)) c' =
      stateSum f D (c' ∘ e) := by
  have h : D.map (Equiv.sumCongr (Equiv.prodCongr g (Equiv.refl (Fin 3))) e) =
      (D.relabel g).relabelLegs e := by
    rw [relabelLegs, relabel, map_map]
    congr 1
    ext x; rcases x with ⟨v, i⟩ | l <;> rfl
  rw [h, stateSum_relabelLegs, stateSum_relabel]

/-- A sum of state sums against a function of the colours of the legs, as one sum over the
colourings of the half-edges. -/
theorem sum_stateSum_mul (f : ι → ι → ι → R) (D : Diagram V L) (Φ : (L → ι) → R) :
    ∑ c : L → ι, stateSum f D c * Φ c =
      ∑ col : HalfEdge V L → ι,
        if D.IsColoring col then vertexProd f col * Φ (fun l => col (Sum.inr l)) else 0 := by
  unfold stateSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Finset.sum_eq_single (fun l => col (Sum.inr l))]
  · by_cases h : D.IsColoring col
    · rw [if_pos ⟨h, fun _ => rfl⟩, if_pos h]
    · rw [if_neg fun hh => h hh.1, if_neg h, zero_mul]
  · intro c _ hc
    rw [if_neg, zero_mul]
    exact fun hh => hc (funext fun l => (hh.2 l).symm)
  · intro hh
    exact absurd (Finset.mem_univ _) hh

end general

section fuse

variable [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

omit [Fintype V] [Fintype L] [DecidableEq V] in
/-- Slot `0` of the new vertex comes from the first new half-edge. -/
theorem fuseEquiv_symm_none_zero (p q : L) (hpq : p ≠ q) :
    (fuseEquiv (V := V) p q hpq).symm (Sum.inl (none, 0)) = Sum.inr 0 :=
  (Equiv.symm_apply_eq _).mpr (fuseEquiv_inr_zero p q hpq).symm

omit [Fintype V] [Fintype L] [DecidableEq V] in
/-- Slot `1` of the new vertex comes from the half-edge of the leg `q`. -/
theorem fuseEquiv_symm_none_one (p q : L) (hpq : p ≠ q) :
    (fuseEquiv (V := V) p q hpq).symm (Sum.inl (none, 1)) = Sum.inl (Sum.inr q) :=
  (Equiv.symm_apply_eq _).mpr (fuseEquiv_inl_inr_right p q hpq).symm

omit [Fintype V] [Fintype L] [DecidableEq V] in
/-- Slot `2` of the new vertex comes from the half-edge of the leg `p`. -/
theorem fuseEquiv_symm_none_two (p q : L) (hpq : p ≠ q) :
    (fuseEquiv (V := V) p q hpq).symm (Sum.inl (none, 2)) = Sum.inl (Sum.inr p) :=
  (Equiv.symm_apply_eq _).mpr (fuseEquiv_inl_inr_left p q hpq).symm

omit [Fintype V] [Fintype L] [DecidableEq V] in
/-- The half-edges at the old vertices are kept. -/
theorem fuseEquiv_symm_some (p q : L) (hpq : p ≠ q) (v : V) (i : Fin 3) :
    (fuseEquiv (V := V) p q hpq).symm (Sum.inl (some v, i)) = Sum.inl (Sum.inl (v, i)) := rfl

omit [Fintype V] [Fintype L] [DecidableEq V] in
/-- The half-edge of the remaining leg comes from the second new half-edge. -/
theorem fuseEquiv_symm_leg (p q : L) (hpq : p ≠ q) :
    (fuseEquiv (V := V) p q hpq).symm (Sum.inr ⟨p, hpq⟩) = Sum.inr 1 :=
  (Equiv.symm_apply_eq _).mpr (fuseEquiv_inr_one p q hpq).symm

omit [Fintype V] [Fintype L] [DecidableEq V] in
/-- The half-edges of the other legs are kept. -/
theorem fuseEquiv_symm_leg_of_ne (p q : L) (hpq : p ≠ q) {l : L} (hq : l ≠ q) (hp : l ≠ p) :
    (fuseEquiv (V := V) p q hpq).symm (Sum.inr ⟨l, hq⟩) = Sum.inl (Sum.inr l) :=
  (Equiv.symm_apply_eq _).mpr (fuseEquiv_inl_inr_of_ne p q hpq hq hp).symm

/-- A sum over the admissible colourings of the graph in which two legs `p`, `q` are merged at a
new vertex, as a sum over the admissible colourings of the graph itself and the colour of the
new edge. -/
theorem sum_isColoring_fuse (f : ι → ι → ι → R) (G : Diagram V L) (p q : L) (hpq : p ≠ q)
    (hp) (hp') (Ψ : ({l : L // l ≠ q} → ι) → R) :
    ∑ col' : HalfEdge (Option V) {l : L // l ≠ q} → ι,
      (if (ofPerm (fuseEquiv p q hpq) (Equiv.sumCongr G.pair (Equiv.swap 0 1)) hp
          hp').IsColoring col' then vertexProd f col' * Ψ (fun l => col' (Sum.inr l)) else 0) =
    ∑ col : HalfEdge V L → ι,
      if G.IsColoring col then
        vertexProd f col * ∑ e : ι, f e (col (Sum.inr q)) (col (Sum.inr p)) *
          Ψ (fun l => Function.update (fun m => col (Sum.inr m)) p e l.1)
      else 0 := by
  set E := ofPerm (fuseEquiv p q hpq) (Equiv.sumCongr G.pair (Equiv.swap 0 1)) hp hp' with hE
  let φ : (HalfEdge V L → ι) × (Fin 2 → ι) ≃ (HalfEdge (Option V) {l : L // l ≠ q} → ι) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      ((fuseEquiv p q hpq).arrowCongr (Equiv.refl ι))
  have hφ : ∀ (col : HalfEdge V L → ι) (γ : Fin 2 → ι) (y),
      φ (col, γ) y = Sum.elim col γ ((fuseEquiv p q hpq).symm y) := fun col γ y => rfl
  have hφ' : ∀ (col : HalfEdge V L → ι) (γ : Fin 2 → ι) (a),
      φ (col, γ) (fuseEquiv p q hpq a) = Sum.elim col γ a := fun col γ a => by
    rw [hφ, Equiv.symm_apply_apply]
  have hcol : ∀ (col : HalfEdge V L → ι) (γ : Fin 2 → ι),
      E.IsColoring (φ (col, γ)) ↔ G.IsColoring col ∧ γ 0 = γ 1 := by
    intro col γ
    constructor
    · intro h
      refine ⟨fun x => ?_, ?_⟩
      · have := h (fuseEquiv p q hpq (Sum.inl x))
        rw [hE, ofPerm_pair_apply, hφ', hφ'] at this
        simpa using this
      · have := h (fuseEquiv p q hpq (Sum.inr 1))
        rw [hE, ofPerm_pair_apply, hφ', hφ'] at this
        simpa using this
    · rintro ⟨h1, h2⟩ y
      obtain ⟨a, rfl⟩ := (fuseEquiv (V := V) p q hpq).surjective y
      rw [hE, ofPerm_pair_apply, hφ', hφ']
      rcases a with x | i
      · simpa using h1 x
      · fin_cases i
        · simpa using h2.symm
        · simpa using h2
  have hvp : ∀ (col : HalfEdge V L → ι) (γ : Fin 2 → ι),
      vertexProd f (φ (col, γ)) =
        f (γ 0) (col (Sum.inr q)) (col (Sum.inr p)) * vertexProd f col := by
    intro col γ
    unfold vertexProd
    rw [Fintype.prod_option]
    simp only [hφ, fuseEquiv_symm_none_zero, fuseEquiv_symm_none_one, fuseEquiv_symm_none_two,
      fuseEquiv_symm_some, Sum.elim_inl, Sum.elim_inr]
  have hleg : ∀ (col : HalfEdge V L → ι) (γ : Fin 2 → ι) (l : {l : L // l ≠ q}),
      φ (col, γ) (Sum.inr l) = Function.update (fun m => col (Sum.inr m)) p (γ 1) l.1 := by
    intro col γ l
    obtain ⟨l, hl⟩ := l
    by_cases h : l = p
    · subst h
      rw [hφ, fuseEquiv_symm_leg, Function.update_self, Sum.elim_inr]
    · rw [hφ, fuseEquiv_symm_leg_of_ne p q hpq hl h, Function.update_of_ne h, Sum.elim_inl]
  rw [← Fintype.sum_equiv φ (fun x => if E.IsColoring (φ x) then
    vertexProd f (φ x) * Ψ (fun l => φ x (Sum.inr l)) else 0) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun col _ => ?_
  simp only [hcol, hvp, hleg]
  by_cases h : G.IsColoring col
  · simp only [h, true_and, if_true]
    rw [← Fintype.sum_equiv (finTwoArrowEquiv ι).symm (fun x : ι × ι => if x.1 = x.2 then
      f x.1 (col (Sum.inr q)) (col (Sum.inr p)) * vertexProd f col *
        Ψ (fun l => Function.update (fun m => col (Sum.inr m)) p x.2 l.1) else 0) _
      (fun x => by simp [finTwoArrowEquiv]),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq Finset.univ e, if_pos (Finset.mem_univ e)]
    ring
  · simp [h]

end fuse

end Diagram

/-- The colours read along a list of legs from which `q` is left out. -/
theorem map_filterMap_ne {α β : Type*} [DecidableEq α] (q : α) (c : α → β) (l : List α) :
    (l.filterMap fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none).map
      (fun a => c a.1) = (l.filter fun a => decide (a ≠ q)).map c := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = q
    · rw [List.filterMap_cons_none (by simp [h]), List.filter_cons_of_neg (by simp [h]), ih]
    · rw [List.filterMap_cons_some (b := ⟨a, h⟩) (by simp [h]), List.filter_cons_of_pos (by simp [h]),
        List.map_cons, List.map_cons, ih]

/-- A tensor with three indices is a structure tensor: it changes sign when two neighbouring
indices are exchanged and satisfies the Jacobi identity. -/
structure IsStructureTensor {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    (f : ι → ι → ι → R) : Prop where
  /-- It changes sign when the first two indices are exchanged. -/
  swap12 : ∀ a b c, f b a c = - f a b c
  /-- It changes sign when the last two indices are exchanged. -/
  swap23 : ∀ a b c, f a c b = - f a b c
  /-- The Jacobi identity, contracted in the first index. -/
  jacobi : ∀ a b c d, ∑ e, f e a b * f e c d = ∑ e, f e a c * f e b d + ∑ e, f e a d * f e c b

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TangleDiagram

variable {R : Type*} [CommRing R] {S : Type} [Fintype S] {κ : S → SiteKind}

/-- The state sum of a diagram on a skeleton for a tensor with three indices: the sum
over the colourings of the edges of the product of the values of the tensor at the trivalent
vertices and of the factors `φ s` of the sites, each evaluated on the list of the colours of the
legs at the site. -/
def tensorSum (f : ι → ι → ι → R) (φ : S → List ι → R) (D : TangleDiagram S) : R :=
  ∑ c : D.L → ι, D.graph.stateSum f c * ∏ s, φ s ((D.legs s).map c)

/-- The state sum takes the same value on identified diagrams when each factor respects the
placement of the legs at its site. -/
theorem tensorSum_iso (f : ι → ι → ι → R)
    (φ : S → List ι → R)
    (hφ : ∀ s l l', (κ s).SameLegs l l' → φ s l = φ s l') {D E : TangleDiagram S}
    (h : Iso κ D E) : tensorSum f φ E = tensorSum f φ D := by
  obtain ⟨σ, g, hg, hl⟩ := h
  unfold tensorSum
  refine Fintype.sum_equiv (g.arrowCongr (Equiv.refl ι)).symm _ _ fun c' => ?_
  rw [hg, Diagram.stateSum_map_sumCongr]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [hφ s _ _ ((hl s).map c'), List.map_map]
  rfl

/-- AS for the state sum. -/
theorem tensorSum_swapSlots {f : ι → ι → ι → R} (hf : IsStructureTensor f) (φ : S → List ι → R)
    (D : TangleDiagram S) (v : D.V)
    {i j : Fin 3} (hij : i ≠ j) : tensorSum f φ (D.swapSlots v i j) = - tensorSum f φ D := by
  show ∑ c : D.L → ι,
    (D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).stateSum f c *
      ∏ s, φ s ((D.legs s).map c) = - tensorSum f φ D
  unfold tensorSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Diagram.stateSum_swap_slots _ hf.swap12 hf.swap23 _ _ hij, neg_mul]

/-- IHX for the state sum. -/
theorem tensorSum_ihx {f : ι → ι → ι → R} (hf : IsStructureTensor f) (φ : S → List ι → R)
    (D : TangleDiagram S) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    tensorSum f φ D = tensorSum f φ (D.ihxSwap v w 1 hD (by decide)) +
      tensorSum f φ (D.ihxSwap v w 2 hD (by decide)) := by
  show tensorSum f φ D = ∑ c : D.L → ι,
    (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).stateSum f c *
      ∏ s, φ s ((D.legs s).map c) + ∑ c : D.L → ι,
    (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).stateSum f c *
      ∏ s, φ s ((D.legs s).map c)
  unfold tensorSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Diagram.stateSum_ihx _ hf.jacobi _ hvw hD, add_mul]

/-- STU for the state sum, when the factor of the site turns the exchange of two neighbouring
colours into the contraction with the tensor. -/
theorem tensorSum_fuse (f : ι → ι → ι → R)
    (φ : S → List ι → R) (D : TangleDiagram S) {s : S}
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q) (hl : D.legs s = l₁ ++ p :: q :: l₂)
    (hφ : ∀ (m₁ m₂ : List ι) (a b : ι),
      ∑ e, f e b a * φ s (m₁ ++ e :: m₂) =
        φ s (m₁ ++ a :: b :: m₂) - φ s (m₁ ++ b :: a :: m₂)) :
    tensorSum f φ (D.fuse p q hpq) =
      tensorSum f φ D - tensorSum f φ (D.permLegs (Equiv.swap p q)) := by
  classical
  have hnd := D.legs_nodup s
  rw [hl] at hnd
  have hp1 : p ∉ l₁ := fun h => by
    have := (List.nodup_append.mp hnd).2.2 p h p (by simp)
    exact this rfl
  have hq1 : q ∉ l₁ := fun h => by
    have := (List.nodup_append.mp hnd).2.2 q h q (by simp)
    exact this rfl
  have hnd2 := (List.nodup_append.mp hnd).2.1
  have hp2 : p ∉ l₂ := fun h => by
    have := (List.nodup_cons.mp hnd2).1
    exact this (List.mem_cons_of_mem _ h)
  have hq2 : q ∉ l₂ := (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1
  have hps : p ∈ D.legs s := by rw [hl]; simp
  have hqs : q ∈ D.legs s := by rw [hl]; simp
  have hpt : ∀ t, t ≠ s → p ∉ D.legs t := fun t hts h => D.legs_disjoint t s hts h hps
  have hqt : ∀ t, t ≠ s → q ∉ D.legs t := fun t hts h => D.legs_disjoint t s hts h hqs
  have e1 : tensorSum f φ D = ∑ col : HalfEdge D.V D.L → ι,
      if D.graph.IsColoring col then Diagram.vertexProd f col *
        ∏ t, φ t ((D.legs t).map fun l => col (Sum.inr l)) else 0 :=
    Diagram.sum_stateSum_mul f D.graph fun c => ∏ t, φ t ((D.legs t).map c)
  have e2 : tensorSum f φ (D.permLegs (Equiv.swap p q)) = ∑ col : HalfEdge D.V D.L → ι,
      if D.graph.IsColoring col then Diagram.vertexProd f col *
        ∏ t, φ t (((D.legs t).map (Equiv.swap p q)).map fun l => col (Sum.inr l)) else 0 :=
    Diagram.sum_stateSum_mul f D.graph
      fun c => ∏ t, φ t (((D.legs t).map (Equiv.swap p q)).map c)
  have e3 : tensorSum f φ (D.fuse p q hpq) = ∑ col : HalfEdge D.V D.L → ι,
      if D.graph.IsColoring col then Diagram.vertexProd f col *
        ∑ e, f e (col (Sum.inr q)) (col (Sum.inr p)) *
          ∏ t, φ t (((D.fuse p q hpq).legs t).map
            fun l => Function.update (fun m => col (Sum.inr m)) p e l.1) else 0 := by
    refine (Diagram.sum_stateSum_mul f (D.fuse p q hpq).graph
      fun c => ∏ t, φ t (((D.fuse p q hpq).legs t).map c)).trans ?_
    exact Diagram.sum_isColoring_fuse f D.graph p q hpq
      (fun a => by rcases a with a | a <;> simp)
      (fun a => by
        rcases a with a | a
        · simp [D.graph.pair_ne]
        · fin_cases a <;> simp)
      fun c => ∏ t, φ t (((D.fuse p q hpq).legs t).map c)
  rw [e1, e2, e3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun col _ => ?_
  by_cases hc : D.graph.IsColoring col
  swap
  · simp [hc]
  rw [if_pos hc, if_pos hc, if_pos hc, ← mul_sub]
  congr 1
  set c : D.L → ι := fun l => col (Sum.inr l) with hc_def
  have hsplit : ∀ F : S → R, ∏ t, F t = F s * ∏ t ∈ Finset.univ.erase s, F t := fun F =>
    (Finset.mul_prod_erase Finset.univ F (Finset.mem_univ s)).symm
  have hA : ∀ l : List D.L, p ∉ l → q ∉ l → (l.map (Equiv.swap p q)).map c = l.map c := by
    intro l hp hq
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have h1 : a ≠ p := fun h => hp (h ▸ ha)
    have h2 : a ≠ q := fun h => hq (h ▸ ha)
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hB : ∀ (e : ι) (l : List D.L), p ∉ l → q ∉ l →
      (l.filter fun a => decide (a ≠ q)).map (Function.update c p e) = l.map c := by
    intro e l hp hq
    rw [List.filter_eq_self.mpr fun a ha => by
      have h2 : a ≠ q := fun h => hq (h ▸ ha)
      simpa using h2]
    refine List.map_congr_left fun a ha => ?_
    have h1 : a ≠ p := fun h => hp (h ▸ ha)
    rw [Function.update_of_ne h1]
  have h1 : ∏ t, φ t ((D.legs t).map c) =
      φ s (l₁.map c ++ c p :: c q :: l₂.map c) *
        ∏ t ∈ Finset.univ.erase s, φ t ((D.legs t).map c) := by
    rw [hsplit, hl]
    simp
  have h2 : ∏ t, φ t (((D.legs t).map (Equiv.swap p q)).map c) =
      φ s (l₁.map c ++ c q :: c p :: l₂.map c) *
        ∏ t ∈ Finset.univ.erase s, φ t ((D.legs t).map c) := by
    rw [hsplit, hl]
    congr 1
    · rw [List.map_append, List.map_append, hA l₁ hp1 hq1]
      simp only [List.map_cons, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [hA l₂ hp2 hq2]
    · refine Finset.prod_congr rfl fun t ht => ?_
      have hts : t ≠ s := (Finset.mem_erase.mp ht).1
      rw [hA _ (hpt t hts) (hqt t hts)]
  have h3 : ∀ e : ι, ∏ t, φ t (((D.fuse p q hpq).legs t).map
        fun l => Function.update c p e l.1) =
      φ s (l₁.map c ++ e :: l₂.map c) *
        ∏ t ∈ Finset.univ.erase s, φ t ((D.legs t).map c) := by
    intro e
    have hlegs : ∀ t, ((D.fuse p q hpq).legs t).map (fun l => Function.update c p e l.1) =
        ((D.legs t).filter fun a => decide (a ≠ q)).map (Function.update c p e) :=
      fun t => map_filterMap_ne q (Function.update c p e) (D.legs t)
    simp only [hlegs]
    rw [hsplit, hl]
    congr 1
    · rw [List.filter_append, List.map_append, hB e l₁ hp1 hq1]
      have : (p :: q :: l₂).filter (fun a => decide (a ≠ q)) =
          p :: l₂.filter (fun a => decide (a ≠ q)) := by
        simp [hpq]
      rw [this, List.map_cons, hB e l₂ hp2 hq2, Function.update_self]
    · refine Finset.prod_congr rfl fun t ht => ?_
      have hts : t ≠ s := (Finset.mem_erase.mp ht).1
      rw [hB e _ (hpt t hts) (hqt t hts)]
  rw [h1, h2]
  simp only [h3]
  rw [← sub_mul, ← hφ]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring


/-- The state sum as a sum over the colourings of the edges: if `q` maps the half-edges onto a
set `K` so that two half-edges have the same image exactly when they are equal or partners, then
the admissible colourings are the colourings of `K`. -/
theorem tensorSum_eq_sum_comp {K : Type*} [Fintype K] [DecidableEq K] (f : ι → ι → ι → R)
    (φ : S → List ι → R)
    (D : TangleDiagram S) (q : HalfEdge D.V D.L → K) (hq : Function.Surjective q)
    (hq' : ∀ x y, q x = q y ↔ y = x ∨ y = D.graph.pair x) :
    tensorSum f φ D = ∑ k : K → ι, Diagram.vertexProd f (k ∘ q) *
      ∏ s, φ s ((D.legs s).map fun l => k (q (Sum.inr l))) := by
  unfold tensorSum
  simp_rw [Diagram.stateSum_eq_sum_comp f D.graph _ q hq hq', Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (fun l => k (q (Sum.inr l)))]
  · rw [if_pos fun _ => rfl]
  · intro c _ hc
    rw [if_neg, zero_mul]
    exact fun hh => hc (funext fun l => (hh l).symm)
  · intro hh
    exact absurd (Finset.mem_univ _) hh

end TangleDiagram

namespace TangleSpace

variable (R : Type*) [CommRing R] {S : Type} [Fintype S] (κ : S → SiteKind)

/-- The linear functional on a space of diagrams without link relations given by the state sum
of a tensor with site factors `φ`: each factor must respect the
placement of the legs at its site and, at a site on the skeleton, turn the exchange of two
neighbouring colours into the contraction with the tensor. -/
def tensorLift {f : ι → ι → ι → R} (hf : IsStructureTensor f) (φ : S → List ι → R)
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (hiso : ∀ s l l', (κ s).SameLegs l l' → φ s l = φ s l')
    (hstu : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle →
      ∀ (m₁ m₂ : List ι) (a b : ι),
        ∑ e, f e b a * φ s (m₁ ++ e :: m₂) =
          φ s (m₁ ++ a :: b :: m₂) - φ s (m₁ ++ b :: a :: m₂)) :
    TangleSpace R κ →ₗ[R] R :=
  lift (fun D => D.tensorSum f φ) (fun _ _ h => TangleDiagram.tensorSum_iso f φ hiso h)
    (fun D v _ _ hij => TangleDiagram.tensorSum_swapSlots hf φ D v hij)
    (fun D _ _ hD hvw => TangleDiagram.tensorSum_ihx hf φ D hD hvw)
    (fun D s _ _ _ _ hpq hs hl => TangleDiagram.tensorSum_fuse f φ D hpq hl (hstu s hs))
    (fun _ s _ hs _ => absurd hs (hκ s))

/-- The functional of a state sum on the class of a diagram is the state sum of the diagram. -/
theorem tensorLift_of {f : ι → ι → ι → R} (hf : IsStructureTensor f) (φ : S → List ι → R)
    (hκ) (hiso) (hstu) (D : TangleDiagram S) :
    tensorLift R κ hf φ hκ hiso hstu (of R κ D) = D.tensorSum f φ :=
  lift_of _ _ _ _ _ _ D

end TangleSpace

end Jacobi

end

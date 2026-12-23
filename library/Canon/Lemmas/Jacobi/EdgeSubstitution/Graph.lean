/-
Graphs cut at half-edges.
-/
import Canon.Jacobi.EdgeSubstitution
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.Linked

/-!
# Graphs cut at half-edges

A graph is cut at some of its half-edges, each of which exchanges its partner with one end of a
loose edge.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L : Type*} {n : ℕ}

theorem old_eq (n : ℕ) (x : HalfEdge V L) :
    (Sum.map id Sum.inl x : HalfEdge V (L ⊕ Fin n × Fin 2)) =
      Equiv.sumAssoc (V × Fin 3) L (Fin n × Fin 2) (Sum.inl x) := by
  rcases x with x | x <;> rfl

theorem addStruts_pair_old (Γ : Diagram V L) (n : ℕ) (x : HalfEdge V L) :
    (Γ.addStruts n).pair (Sum.map id Sum.inl x) = Sum.map id Sum.inl (Γ.pair x) := by
  have := Γ.finite_vertices
  have := Γ.finite_legs
  rw [old_eq, old_eq]
  exact ofPerm_pair_apply _ _ _ _ _

theorem addStruts_pair_new (Γ : Diagram V L) (i : Fin n) (b : Fin 2) :
    (Γ.addStruts n).pair (Sum.inr (Sum.inr (i, b))) = Sum.inr (Sum.inr (i, b.rev)) := rfl

/-- An old or a new half-edge. -/
theorem old_or_new (z : HalfEdge V (L ⊕ Fin n × Fin 2)) :
    (∃ x : HalfEdge V L, z = Sum.map id Sum.inl x) ∨ ∃ i b, z = Sum.inr (Sum.inr (i, b)) := by
  rcases z with x | x | ⟨i, b⟩
  · exact Or.inl ⟨Sum.inl x, rfl⟩
  · exact Or.inl ⟨Sum.inr x, rfl⟩
  · exact Or.inr ⟨i, b, rfl⟩

theorem old_injective :
    Function.Injective (Sum.map id Sum.inl : HalfEdge V L → HalfEdge V (L ⊕ Fin n × Fin 2)) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩

/-! ### Maps of the half-edges and of the names of the cuts -/

section cutMap

variable {W M : Type*} {m : ℕ} (φ : HalfEdge V L → HalfEdge W M) (ι : Fin n → Fin m)

/-- A map of half-edges and of the names of the cuts. -/
def cutMap (z : HalfEdge V (L ⊕ Fin n × Fin 2)) : HalfEdge W (M ⊕ Fin m × Fin 2) :=
  Equiv.sumAssoc (W × Fin 3) M (Fin m × Fin 2)
    (Sum.map φ (Prod.map ι id) ((Equiv.sumAssoc (V × Fin 3) L (Fin n × Fin 2)).symm z))

theorem cutMap_old (x : HalfEdge V L) :
    cutMap φ ι (Sum.map id Sum.inl x) = Sum.map id Sum.inl (φ x) := by
  rw [old_eq, old_eq, cutMap, Equiv.symm_apply_apply]
  rfl

theorem cutMap_new (i : Fin n) (b : Fin 2) :
    cutMap φ ι (Sum.inr (Sum.inr (i, b))) = Sum.inr (Sum.inr (ι i, b)) := rfl

variable {φ ι}

theorem cutMap_injective (hφ : Function.Injective φ) (hι : Function.Injective ι) :
    Function.Injective (cutMap φ ι) :=
  (Equiv.injective _).comp ((Sum.map_injective.mpr ⟨hφ, hι.prodMap Function.injective_id⟩).comp
    (Equiv.injective _))

end cutMap

variable [DecidableEq V] [DecidableEq L] (Γ : Diagram V L) (c : Fin n → HalfEdge V L)

/-- The exchange at the cut `i`. -/
abbrev cutSwap (i : Fin n) : Equiv.Perm (HalfEdge V (L ⊕ Fin n × Fin 2)) :=
  Equiv.swap (Sum.map id Sum.inl (c i)) (Sum.inr (Sum.inr (i, 0)))

theorem cut_nil : Γ.cut c [] = Γ.addStruts n := rfl

theorem cut_cons (i : Fin n) (l : List (Fin n)) :
    Γ.cut c (i :: l) = (Γ.cut c l).conj (cutSwap c i) := rfl

/-- A loose edge that has not been used is still there. -/
theorem cut_pair_new {i : Fin n} {l : List (Fin n)} (hi : i ∉ l) (b : Fin 2) :
    (Γ.cut c l).pair (Sum.inr (Sum.inr (i, b))) = Sum.inr (Sum.inr (i, b.rev)) := by
  induction l with
  | nil => rw [cut_nil, addStruts_pair_new]
  | cons j l ih =>
    have hj : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
    have e : ∀ b : Fin 2, cutSwap c j (Sum.inr (Sum.inr (i, b))) = Sum.inr (Sum.inr (i, b)) :=
      fun b => Equiv.swap_apply_of_ne_of_ne (map_inl_ne_inr _ _).symm (by simp [hj])
    rw [cut_cons]
    conv_lhs => rw [← e b]
    rw [map_pair_apply, ih fun h => hi (List.mem_cons_of_mem _ h), e]

/-- A map that respects the edges respects the cuts. -/
theorem cut_pair_cutMap {W M : Type*} [DecidableEq W] [DecidableEq M] {m : ℕ}
    {φ : HalfEdge V L → HalfEdge W M} (hφ : Function.Injective φ) {ι : Fin n → Fin m}
    {r : Fin m → Option (Fin n)} (hr : Function.IsPartialInv ι r) {Γ' : Diagram W M}
    (h : ∀ x, Γ'.pair (φ x) = φ (Γ.pair x)) {C : Fin m → HalfEdge W M}
    (hC : ∀ i, C (ι i) = φ (c i)) (hC' : ∀ j, r j = none → ∀ x, C j ≠ φ x) (l : List (Fin m))
    (z : HalfEdge V (L ⊕ Fin n × Fin 2)) :
    (Γ'.cut C l).pair (cutMap φ ι z) = cutMap φ ι ((Γ.cut c (l.filterMap r)).pair z) := by
  induction l generalizing z with
  | nil =>
    rw [List.filterMap_nil, cut_nil, cut_nil]
    rcases old_or_new z with ⟨w, rfl⟩ | ⟨i, b, rfl⟩
    · rw [cutMap_old, addStruts_pair_old, addStruts_pair_old, h, cutMap_old]
    · rw [cutMap_new, addStruts_pair_new, addStruts_pair_new, cutMap_new]
  | cons j l ih =>
    cases hj : r j with
    | none =>
      have e : ∀ z, cutSwap C j (cutMap φ ι z) = cutMap φ ι z := fun z => by
        rcases old_or_new z with ⟨w, rfl⟩ | ⟨i, b, rfl⟩
        · rw [cutMap_old]
          exact Equiv.swap_apply_of_ne_of_ne (old_injective.ne (hC' j hj w).symm)
            (map_inl_ne_inr _ _)
        · rw [cutMap_new]
          refine swap_inr _ fun h => ?_
          rw [← show ι i = j from congrArg Prod.fst h, (hr i (ι i)).mpr rfl] at hj
          cases hj
      rw [List.filterMap_cons_none hj, cut_cons]
      conv_lhs => rw [← e z]
      rw [map_pair_apply, ih, e]
    | some i =>
      obtain rfl := (hr i j).mp hj
      have e : ∀ z, cutSwap C (ι i) (cutMap φ ι z) = cutMap φ ι (cutSwap c i z) := fun z => by
        rw [cutSwap, cutSwap, ← (cutMap_injective hφ hr.injective).swap_apply, cutMap_old,
          cutMap_new, hC]
      rw [List.filterMap_cons_some hj, cut_cons, cut_cons]
      obtain ⟨z, rfl⟩ := (cutSwap c i).surjective z
      rw [map_pair_apply, ← e, ← e, map_pair_apply, ih]

/-! ### Moving the half-edges of the graph -/

section map

variable {W M : Type*} (e : HalfEdge V L ≃ HalfEdge W M)

/-- The old half-edges moved along `e`, the new ones kept. -/
def oldEquiv (n : ℕ) (e : HalfEdge V L ≃ HalfEdge W M) :
    HalfEdge V (L ⊕ Fin n × Fin 2) ≃ HalfEdge W (M ⊕ Fin n × Fin 2) :=
  (Equiv.sumAssoc (V × Fin 3) L (Fin n × Fin 2)).symm.trans
    ((Equiv.sumCongr e (Equiv.refl _)).trans (Equiv.sumAssoc (W × Fin 3) M (Fin n × Fin 2)))

omit [DecidableEq V] [DecidableEq L] in
theorem oldEquiv_old (x : HalfEdge V L) :
    oldEquiv n e (Sum.map id Sum.inl x) = Sum.map id Sum.inl (e x) := by
  rw [old_eq, old_eq, oldEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

omit [DecidableEq V] [DecidableEq L] in
theorem oldEquiv_new (y : Fin n × Fin 2) :
    oldEquiv n e (Sum.inr (Sum.inr y)) = Sum.inr (Sum.inr y) := rfl

omit [DecidableEq V] [DecidableEq L] in
theorem addStruts_map : (Γ.map e).addStruts n = (Γ.addStruts n).map (oldEquiv n e) := by
  refine Diagram.ext fun z => ?_
  obtain ⟨z, rfl⟩ := (oldEquiv n e).surjective z
  rw [map_pair_apply]
  rcases old_or_new z with ⟨w, rfl⟩ | ⟨i, b, rfl⟩
  · rw [oldEquiv_old, addStruts_pair_old, addStruts_pair_old, map_pair_apply, oldEquiv_old]
  · rw [oldEquiv_new, addStruts_pair_new, addStruts_pair_new, oldEquiv_new]

/-- Moving the half-edges before or after the cuts. -/
theorem cut_map [DecidableEq W] [DecidableEq M] (l : List (Fin n)) :
    (Γ.map e).cut (e ∘ c) l = (Γ.cut c l).map (oldEquiv n e) := by
  induction l with
  | nil => rw [cut_nil, cut_nil, addStruts_map]
  | cons i l ih =>
    rw [cut_cons, cut_cons, ih, map_conj_swap, oldEquiv_old, oldEquiv_new]
    rfl

end map

theorem oldEquiv_swap (x y : HalfEdge V L) :
    oldEquiv n (Equiv.swap x y) = Equiv.swap (Sum.map id Sum.inl x) (Sum.map id Sum.inl y) := by
  refine Equiv.ext fun z => ?_
  rcases old_or_new z with ⟨w, rfl⟩ | ⟨i, b, rfl⟩
  · rw [oldEquiv_old, old_injective.swap_apply]
  · rw [oldEquiv_new,
      Equiv.swap_apply_of_ne_of_ne (map_inl_ne_inr _ _).symm (map_inl_ne_inr _ _).symm]

/-! ### Moving the loose edges -/

/-- The loose edges renamed by `σ`. -/
def newPerm (V L : Type*) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (HalfEdge V (L ⊕ Fin n × Fin 2)) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl L) (Equiv.prodCongr σ (Equiv.refl _)))

omit [DecidableEq V] [DecidableEq L] in
theorem newPerm_old (σ : Equiv.Perm (Fin n)) (x : HalfEdge V L) :
    newPerm V L σ (Sum.map id Sum.inl x) = Sum.map id Sum.inl x := by
  rcases x with x | x <;> rfl

omit [DecidableEq V] [DecidableEq L] in
theorem newPerm_new (σ : Equiv.Perm (Fin n)) (i : Fin n) (b : Fin 2) :
    newPerm V L σ (Sum.inr (Sum.inr (i, b))) = Sum.inr (Sum.inr (σ i, b)) := rfl

omit [DecidableEq V] [DecidableEq L] in
theorem addStruts_conj_newPerm (σ : Equiv.Perm (Fin n)) :
    (Γ.addStruts n).conj (newPerm V L σ) = Γ.addStruts n := by
  refine Diagram.ext fun z => ?_
  obtain ⟨z, rfl⟩ := (newPerm V L σ).surjective z
  rw [map_pair_apply]
  rcases old_or_new z with ⟨w, rfl⟩ | ⟨i, b, rfl⟩
  · rw [newPerm_old, addStruts_pair_old, newPerm_old]
  · rw [newPerm_new, addStruts_pair_new, addStruts_pair_new, newPerm_new]

/-- The cuts with other names. -/
theorem cut_rename (σ : Equiv.Perm (Fin n)) (l : List (Fin n)) :
    Γ.cut c (l.map σ) = (Γ.cut (c ∘ σ) l).conj (newPerm V L σ) := by
  induction l with
  | nil => rw [List.map_nil, cut_nil, cut_nil, addStruts_conj_newPerm]
  | cons i l ih =>
    rw [List.map_cons, cut_cons, cut_cons, ih, ← conj_mul, ← conj_mul]
    congr 1
    have h := Equiv.mul_swap_eq_swap_mul (newPerm V L σ) (Sum.map id Sum.inl ((c ∘ σ) i))
      (Sum.inr (Sum.inr (i, 0)))
    rw [newPerm_old, newPerm_new] at h
    exact h.symm

/-- Cuts at one half-edge in another order are the same cuts with other names. -/
theorem exists_cut_perm {l l' : List (Fin n)} (h : l.Perm l') (hl : l.Nodup) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i ∉ l, σ i = i) ∧ c ∘ σ = c ∧
      Γ.cut c l' = (Γ.cut c l).conj (newPerm V L σ) := by
  have hone : newPerm V L (1 : Equiv.Perm (Fin n)) = 1 := Equiv.ext fun z => by
    rcases z with z | z | ⟨i, b⟩ <;> rfl
  induction h with
  | nil => exact ⟨1, fun _ _ => rfl, rfl, by rw [hone, conj_one]⟩
  | cons x _ ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨σ, hσ, hc, e⟩ := ih hl.2
    refine ⟨σ, fun i hi => hσ i fun h => hi (List.mem_cons_of_mem _ h), hc, ?_⟩
    rw [cut_cons, cut_cons, e, ← conj_mul, ← conj_mul]
    congr 1
    have h := Equiv.mul_swap_eq_swap_mul (newPerm V L σ) (Sum.map id Sum.inl (c x))
      (Sum.inr (Sum.inr (x, 0)))
    rw [newPerm_old, newPerm_new, hσ x hl.1] at h
    exact h.symm
  | swap x y l =>
    have hxy : y ≠ x := fun h => (List.nodup_cons.mp hl).1 (h ▸ List.mem_cons_self)
    have hx : x ∉ l := (List.nodup_cons.mp (List.nodup_cons.mp hl).2).1
    have hy : y ∉ l := fun h => (List.nodup_cons.mp hl).1 (List.mem_cons_of_mem _ h)
    by_cases hc : c x = c y
    · refine ⟨Equiv.swap x y, fun i hi => Equiv.swap_apply_of_ne_of_ne
        (fun h => hi (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))
        (fun h => hi (h ▸ List.mem_cons_self)), funext fun i => ?_, ?_⟩
      · rw [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, hc]
        · rw [h2, hc]
        · rfl
      · have e : (y :: x :: l).map (Equiv.swap x y) = x :: y :: l := by
          rw [List.map_cons, List.map_cons, Equiv.swap_apply_right, Equiv.swap_apply_left]
          congr 2
          refine (List.map_congr_left fun i hi => ?_).trans (List.map_id l)
          exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hi)) fun h => hy (h ▸ hi)
        rw [← e, cut_rename]
        congr 2
        funext i
        rw [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, hc]
        · rw [h2, hc]
        · rfl
    · refine ⟨1, fun _ _ => rfl, rfl, ?_⟩
      rw [hone, conj_one, cut_cons, cut_cons, cut_cons, cut_cons, ← conj_mul,
        ← conj_mul]
      congr 1
      refine (Equiv.Perm.disjoint_swap_swap ?_).commute.eq
      have h1 : (Sum.map id Sum.inl (c x) : HalfEdge V (L ⊕ Fin n × Fin 2)) ≠
        Sum.map id Sum.inl (c y) := old_injective.ne hc
      simp [map_inl_ne_inr, (map_inl_ne_inr _ _).symm, h1, hxy.symm]
  | trans h₁ _ ih₁ ih₂ =>
    obtain ⟨σ, hσ, hc, e⟩ := ih₁ hl
    obtain ⟨τ, hτ, hc', e'⟩ := ih₂ (h₁.nodup hl)
    refine ⟨τ * σ, fun i hi => ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hσ i hi, hτ i fun h => hi (h₁.mem_iff.mpr h)]
    · rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hc', hc]
    · rw [e', e, ← conj_mul]
      congr 1
      exact Equiv.ext fun z => by rcases z with z | z | ⟨i, b⟩ <;> rfl

end Diagram

end Jacobi

end

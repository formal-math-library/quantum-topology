import Canon.Lemmas.LMO.CombWeights
import Canon.Lemmas.LMO.ForestSymm
import Canon.Lemmas.FurtherNotions.GraphCoproduct.JoinColours

/-!
# The elements `T_m^n` on coloured points

On a set of coloured points the element `T_m^n` gives a combination of open diagrams with coloured
legs. Splitting it is dividing the points and the groups into two parts, as for a product of
exponentials.

## Main definitions and results

* `FurtherNotions.GraphCoproduct.forestClass`: the element `T_m^n` on a set of coloured points.
* `FurtherNotions.GraphCoproduct.joinColours_openClass`: gluing the legs of equal colours.
* `FurtherNotions.GraphCoproduct.splitHom_forestClass`: splitting the element `T_m^n`.
-/

open scoped TensorProduct
open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Jacobi.GaussianParts LMO LMO.forest

noncomputable section

namespace FurtherNotions.GraphCoproduct

section Linked

variable (k : Type*) [CommRing k] {p : ℕ} {L M : Type} [Fintype L] [DecidableEq L] [Fintype M]
  [DecidableEq M]

variable (L) in
/-- The combinations of graphs with a leg on every component. -/
def linkedPart : Submodule k (Space k L) :=
  Submodule.span k {x | ∃ (n : ℕ) (G : Diagram (Fin n) L), AllLinked G ∧ x = G.cls k}

variable {k}

omit [Fintype L] in
/-- The class of a graph with a leg on every component. -/
theorem cls_mem_linkedPart {V : Type} [Fintype V] {G : Diagram V L} (h : AllLinked G) :
    G.cls k ∈ linkedPart k L := by
  refine Submodule.subset_span ⟨_, G.map (halfEdgeEquiv (Fintype.equivFin V) (Equiv.refl L)),
    (forall_exists_linked_map_iff G _ _).2 h, (cls_relabel G (Fintype.equivFin V)).symm.trans ?_⟩
  exact congrArg (fun e => (G.map e).cls k) (by ext (⟨v, i⟩ | l) <;> rfl)

omit [Fintype L] [Fintype M] in
/-- Renaming the legs keeps the legs on the components. -/
theorem relabelLegs_mem_linkedPart (e : L ≃ M) {x : Space k L} (hx : x ∈ linkedPart k L) :
    Space.relabelLegs k e x ∈ linkedPart k M := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, G, hG, rfl⟩ := h
    have h : G.relabelLegs e = G.map (halfEdgeEquiv (Equiv.refl _) e) :=
      congrArg (fun e => G.map e) (by ext (⟨v, i⟩ | l) <;> rfl)
    rw [Space.relabelLegs_cls, h]
    exact cls_mem_linkedPart ((forall_exists_linked_map_iff G (Equiv.refl _) e).2 hG)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

omit [Fintype L] [Fintype M] in
/-- The disjoint union keeps the legs on the components. -/
theorem union_mem_linkedPart {x : Space k L} {y : Space k M} (hx : x ∈ linkedPart k L)
    (hy : y ∈ linkedPart k M) : Space.union k x y ∈ linkedPart k (L ⊕ M) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, G, hG, rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, H, hH, rfl⟩ := h
      rw [Space.union_cls_cls]
      exact cls_mem_linkedPart ((forall_exists_linked_sum_iff G H).2 ⟨hG, hH⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ a hx

/-- The empty graph gives the unit. -/
theorem openClass_nil [IsEmpty L] (col : L → Colour p) :
    openClass k col ((nil (Fin 0) L).cls k) = 1 := by
  rw [openClass_cls, openValue_of_linked _ fun v => v.elim0, colouredOpenAlgebra.one_def]
  exact TangleSpace.of_iso (colouredOpenAlgebra.iso_of_equiv (D := empty (Colour p))
    (@Equiv.equivOfIsEmpty Empty (Fin 0) _ _) (@Equiv.equivOfIsEmpty Empty L _ _)
    (fun x => x.elim (fun v => v.1.elim) Empty.elim) fun s l => Empty.elim l)

/-- Gluing the legs of equal colours before and after forgetting the names of the legs. -/
theorem joinColours_openClass (δ : k) (col : L → Colour p) {x : Space k L}
    (hx : x ∈ linkedPart k L) : joinColours δ (openClass k col x) = joinLegs δ col x := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, G, hG, rfl⟩ := h
    rw [openClass_cls, openValue_of_linked col hG, joinColours_of]
    refine congrArg (fun c => joinLegs δ c (G.cls k)) (funext fun l => ?_)
    exact (colouredTangle G col hG).site_eq_of_mem ((mem_colouredTangle_legs G col hG _ l).2 rfl)
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => simp only [map_smul, hx]

/-- The elements `T` have a leg on every component. -/
theorem treeOn_mem_linkedPart [Algebra ℚ k] (α : Type) [Fintype α] [LinearOrder α]
    [DecidableEq α] : treeOn k α ∈ linkedPart k α := by
  rw [treeOn]
  split_ifs
  · refine relabelLegs_mem_linkedPart _ (Submodule.sum_mem _ fun τ _ =>
      Submodule.smul_mem _ _ (cls_mem_linkedPart fun v => ⟨0, (comb_connected τ).2 _ _⟩))
  · exact zero_mem _

/-- The elements `T_m^n` have a leg on every component. -/
theorem forest_mem_linkedPart [Algebra ℚ k] (n : ℕ) : ∀ (α : Type) [Fintype α] [LinearOrder α]
    [DecidableEq α], forest k n α ∈ linkedPart k α := by
  induction n with
  | zero =>
    intro α _ _ _
    rw [forest]
    split_ifs
    · exact cls_mem_linkedPart fun v => v.elim0
    · exact zero_mem _
  | succ n ih =>
    intro α _ _ _
    exact Submodule.sum_mem _ fun B _ => relabelLegs_mem_linkedPart _
      (union_mem_linkedPart (treeOn_mem_linkedPart _) (ih _))

end Linked

section Forest

variable (k : Type*) [CommRing k] [Algebra ℚ k] {p : ℕ} {α : Type} [LinearOrder α]
  [DecidableEq α] (col : α → Colour p)

/-- The element `T` on a set of coloured points. -/
def treeClass (S : Finset α) : TangleSpace k (colourKinds p) :=
  openClass k (fun a : {a // a ∈ S} => col a) (treeOn k {a // a ∈ S})

/-- The element `T_m^n` on a set of coloured points. -/
def forestClass (n : ℕ) (S : Finset α) : TangleSpace k (colourKinds p) :=
  openClass k (fun a : {a // a ∈ S} => col a) (forest k n {a // a ∈ S})

variable {k col} in
/-- The element `T` on any ordered set of coloured points. -/
theorem treeClass_eq {β : Type} [Fintype β] [LinearOrder β] [DecidableEq β] {S : Finset α}
    (f : β → α) (hf : StrictMono f) (hS : ∀ a, a ∈ S ↔ ∃ b, f b = a) {c : β → Colour p}
    (hc : ∀ b, c b = col (f b)) : openClass k c (treeOn k β) = treeClass k col S := by
  let e : β ≃o {a // a ∈ S} := StrictMono.orderIsoOfSurjective
    (fun b => ⟨f b, (hS _).2 ⟨b, rfl⟩⟩) (fun _ _ h => hf h)
    fun a => ((hS a).1 a.2).imp fun _ h => Subtype.ext h
  rw [treeClass, ← relabelLegs_treeOn k e, openClass_relabelLegs e.toEquiv c _ fun b => (hc b).symm]

variable {k col} in
/-- The element `T_m^n` on any ordered set of coloured points. -/
theorem forestClass_eq (n : ℕ) {β : Type} [Fintype β] [LinearOrder β] [DecidableEq β]
    {S : Finset α} (f : β → α) (hf : StrictMono f) (hS : ∀ a, a ∈ S ↔ ∃ b, f b = a)
    {c : β → Colour p} (hc : ∀ b, c b = col (f b)) :
    openClass k c (forest k n β) = forestClass k col n S := by
  let e : β ≃o {a // a ∈ S} := StrictMono.orderIsoOfSurjective
    (fun b => ⟨f b, (hS _).2 ⟨b, rfl⟩⟩) (fun _ _ h => hf h)
    fun a => ((hS a).1 a.2).imp fun _ h => Subtype.ext h
  rw [forestClass, ← forest_orderIso k n e,
    openClass_relabelLegs e.toEquiv c _ fun b => (hc b).symm]

/-- There is only the empty set without groups. -/
theorem forestClass_zero (S : Finset α) : forestClass k col 0 S = if S = ∅ then 1 else 0 := by
  rw [forestClass, forest]
  by_cases h : S = ∅
  · have h' : Fintype.card {a // a ∈ S} = 0 := by rw [Fintype.card_coe, h, Finset.card_empty]
    have hS : IsEmpty {a // a ∈ S} := Fintype.card_eq_zero_iff.1 h'
    rw [dif_pos h', if_pos h, openClass_nil]
  · rw [dif_neg (by rwa [Fintype.card_coe, Finset.card_eq_zero]), if_neg h, map_zero]

/-- There is no group of the empty set. -/
theorem forestClass_succ_empty (n : ℕ) : forestClass k col (n + 1) (∅ : Finset α) = 0 := by
  rw [forestClass, forest_eq_zero k _ _ (by simp), map_zero]

/-- The recursion over the group of a point. -/
theorem forestClass_succ (n : ℕ) {S : Finset α} {x : α} (hx : x ∈ S) :
    forestClass k col (n + 1) S =
      ∑ B ∈ S.powerset with x ∈ B, treeClass k col B * forestClass k col n (S \ B) := by
  have h0 : ∑ B ∈ S.powerset with x ∈ B, treeClass k col B * forestClass k col n (S \ B) =
      ∑ B ∈ S.powerset with 2 ≤ B.card ∧ x ∈ B,
        treeClass k col B * forestClass k col n (S \ B) := by
    refine (Finset.sum_subset (fun B hB => ?_) fun B hB hB' => ?_).symm
    · simp only [Finset.mem_filter] at hB ⊢
      exact ⟨hB.1, hB.2.2⟩
    · have h : ¬ 2 ≤ Fintype.card {a // a ∈ B} := fun h => hB' (by
        simp only [Finset.mem_filter] at hB ⊢
        exact ⟨hB.1, by rwa [Fintype.card_coe] at h, hB.2⟩)
      rw [treeClass, treeOn, dif_neg h, map_zero, zero_mul]
  rw [h0, forestClass, forest_succ_eq_sum_base k n {a // a ∈ S} ⟨x, hx⟩, map_sum]
  refine Finset.sum_nbij' (fun B => B.map (Function.Embedding.subtype _))
    (fun B => B.subtype (· ∈ S)) (fun B hB => ?_) (fun B hB => ?_) (fun B _ => ?_) (fun B hB => ?_)
    fun B _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_map]
    refine ⟨fun a ha => ?_, hB.1, Finset.mem_map.2 ⟨_, hB.2, rfl⟩⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact b.2
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_subtype]
    refine ⟨?_, hB.2.2⟩
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun a ha => hB.1 ha]
    exact hB.2.1
  · ext a
    simp
  · exact Finset.subtype_map_of_mem fun a ha =>
      Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1 ha
  · rw [openClass_relabelLegs _ (Sum.elim (fun a => col a.1) fun a => col a.1) _
      (Sum.rec (fun _ => rfl) fun _ => rfl), openClass_union]
    refine congrArg₂ (· * ·) (treeClass_eq (fun a => a.1.1) (fun _ _ h => h) (fun a => ?_)
      fun _ => rfl) (forestClass_eq n (fun a => a.1.1) (fun _ _ h => h) (fun a => ?_) fun _ => rfl)
    · simp
    · suffices (a ∈ S ∧ ∀ h : a ∈ S, ⟨a, h⟩ ∉ B) ↔ ∃ h : a ∈ S, ⟨a, h⟩ ∉ B by simpa
      exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- The element `T` is primitive. -/
theorem splitHom_treeClass (S : Finset α) :
    splitHom k p (treeClass k col S) = treeClass k col S ⊗ₜ 1 + 1 ⊗ₜ treeClass k col S := by
  rw [treeClass, treeOn]
  split_ifs
  · rw [openClass_relabelLegs _ _ _ fun _ => rfl, tree]
    simp only [map_sum, map_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun τ _ => congrArg _ ?_
    rw [openClass_cls, openValue_of_linked _ fun v => ⟨0, (comb_connected τ).2 _ _⟩]
    exact splitHom_of_connected _ (comb_connected τ)
  · simp only [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

omit [LinearOrder α] in
/-- Summing over the subsets and over their complements. -/
theorem sum_powerset_compl {M : Type*} [AddCommMonoid M] (S : Finset α)
    (h : Finset α → Finset α → M) :
    ∑ W ∈ S.powerset, h W (S \ W) = ∑ W ∈ S.powerset, h (S \ W) W :=
  Finset.sum_nbij' (S \ ·) (S \ ·) (fun _ _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun _ _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 h))
    fun _ h => by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 h)]

/-- **Splitting the element `T_m^n`** is dividing its points and its groups. -/
theorem splitHom_forestClass (n : ℕ) (S : Finset α) :
    splitHom k p (forestClass k col n S) =
      ∑ U ∈ S.powerset, ∑ a ∈ Finset.antidiagonal n,
        forestClass k col a.1 U ⊗ₜ forestClass k col a.2 (S \ U) := by
  induction n generalizing S with
  | zero =>
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, forestClass_zero]
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp [Algebra.TensorProduct.one_def]
    · rw [if_neg h.ne_empty, map_zero]
      refine (Finset.sum_eq_zero fun U _ => ?_).symm
      by_cases hU : U = ∅
      · rw [hU, Finset.sdiff_empty, if_neg h.ne_empty, TensorProduct.tmul_zero]
      · rw [if_neg hU, TensorProduct.zero_tmul]
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [forestClass_succ_empty, map_zero, Finset.powerset_empty, Finset.sum_singleton,
        Finset.Nat.sum_antidiagonal_succ]
      simp only [forestClass_succ_empty, Finset.sdiff_empty, TensorProduct.tmul_zero,
        TensorProduct.zero_tmul, Finset.sum_const_zero, add_zero]
    · have swap (g : Finset α → Finset α → colouredOpenAlgebra k p ⊗[k] colouredOpenAlgebra k p) :
          ∑ B ∈ S.powerset with x ∈ B, ∑ W ∈ (S \ B).powerset, g B W =
            ∑ W ∈ S.powerset with x ∉ W, ∑ B ∈ (S \ W).powerset with x ∈ B, g B W := by
        refine Finset.sum_comm' fun B W => ?_
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
        constructor
        · rintro ⟨⟨hB, hx⟩, hW, h⟩
          exact ⟨⟨⟨hB, h.symm⟩, hx⟩, hW, fun h' => Finset.disjoint_left.1 h h' hx⟩
        · rintro ⟨⟨⟨hB, h⟩, hx⟩, hW, -⟩
          exact ⟨⟨hB, hx⟩, hW, h.symm⟩
      have part (W : Finset α) (hW : W ∈ S.powerset.filter (x ∉ ·)) : x ∈ S \ W :=
        Finset.mem_sdiff.2 ⟨hx, (Finset.mem_filter.1 hW).2⟩
      have hne (W : Finset α) (hW : x ∈ W) : forestClass k col 0 W = 0 := by
        rw [forestClass_zero, if_neg (Finset.ne_empty_of_mem hW)]
      rw [forestClass_succ k col n hx, map_sum]
      simp only [map_mul, splitHom_treeClass, ih, add_mul, Finset.mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, Finset.sum_add_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not S.powerset (x ∈ ·)]
      congr 1
      · rw [Finset.sum_congr rfl fun B _ => sum_powerset_compl (S \ B) fun W V =>
          ∑ a ∈ Finset.antidiagonal n,
            (treeClass k col B * forestClass k col a.1 W) ⊗ₜ[k] forestClass k col a.2 V, swap,
          Finset.sum_filter (x ∈ ·), sum_powerset_compl S fun U V => if x ∈ U then
            ∑ a ∈ Finset.antidiagonal (n + 1),
              forestClass k col a.1 U ⊗ₜ[k] forestClass k col a.2 V else 0]
        simp only [Finset.mem_sdiff, hx, true_and]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun W hW => ?_
        rw [Finset.Nat.sum_antidiagonal_succ, hne _ (part W hW), TensorProduct.zero_tmul, zero_add]
        simp only [forestClass_succ k col _ (part W hW), TensorProduct.sum_tmul]
        rw [Finset.sum_comm]
        simp only [sdiff_right_comm S W]
      · rw [swap]
        refine Finset.sum_congr rfl fun W hW => ?_
        rw [Finset.Nat.sum_antidiagonal_succ', hne _ (part W hW), TensorProduct.tmul_zero, zero_add]
        simp only [forestClass_succ k col _ (part W hW), TensorProduct.tmul_sum]
        rw [Finset.sum_comm]
        simp only [sdiff_right_comm S W]

end Forest

end FurtherNotions.GraphCoproduct

end

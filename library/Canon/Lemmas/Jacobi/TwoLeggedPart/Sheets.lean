/-
The doubling of a strand followed by joining the two parallels end to end.
-/
import Canon.Lemmas.Jacobi.Cabling.LapCount
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.DiffOpLink

/-!
# Two sheets over a strand

The operation `ψ²` at one interval of a skeleton: every leg of the interval is put on one of two
parallels, and the parallels are joined end to end.  It respects the relations, and on a
symmetrized diagram with `m` legs at the interval it is multiplication by `2 ^ m`.

## Main definitions and results

* `Jacobi.TangleSpace.sheetMap`: the operation.
* `Jacobi.TangleSpace.sheetMap_sum_setLegs`: its value on the sum over the orderings.
-/

noncomputable section

namespace List

variable {α : Type*} [DecidableEq α]

/-- The entries outside `T` followed by those in `T`, both in their order. -/
def sheetSort (T : Finset α) (l : List α) : List α :=
  (l.filter fun a => decide (a ∉ T)) ++ l.filter fun a => decide (a ∈ T)

theorem sheetSort_perm (T : Finset α) (l : List α) : (sheetSort T l).Perm l := by
  have h := filter_append_perm (fun a => decide (a ∉ T)) l
  simpa [sheetSort] using h

theorem sheetSort_map {β : Type*} [DecidableEq β] (g : α → β) (T : Finset β) (T' : Finset α)
    (l : List α) (h : ∀ a ∈ l, a ∈ T' ↔ g a ∈ T) :
    sheetSort T (l.map g) = (sheetSort T' l).map g := by
  unfold sheetSort
  rw [filter_map, filter_map, map_append]
  congr 2 <;> exact filter_congr fun a ha => by simp [h a ha]

/-- Over all orderings and all subsets, every ordering is a sorted one `2 ^ m` times. -/
theorem sum_permutations_sum_sheetSort {M : Type*} [AddCommMonoid M] {l₀ : List α}
    (h : l₀.Nodup) (G : List α → M) :
    (l₀.permutations.map fun l => ∑ T ∈ l₀.toFinset.powerset, G (sheetSort T l)).sum =
      2 ^ l₀.length • (l₀.permutations.map G).sum := by
  classical
  have hatt : l₀.attach.map Subtype.val = l₀ := attach_map_subtype_val l₀
  have key := Jacobi.sum_permutations_sum_lapSort (α := {a // a ∈ l₀}) (l₀ := l₀.attach)
    h.attach (fun a => mem_attach _ a) 2 fun m => G (m.map Subtype.val)
  rw [length_attach] at key
  have hperm : l₀.attach.permutations.map (List.map Subtype.val) = l₀.permutations := by
    rw [map_permutations, hatt]
  rw [← hperm, map_map, map_map]
  refine Eq.trans (congrArg List.sum (map_congr_left fun m _ => ?_)) key
  symm
  refine Finset.sum_bij' (fun f _ => (Finset.univ.filter fun a : {a // a ∈ l₀} => f a = 1).map
      (Function.Embedding.subtype _))
    (fun T _ a => if a.1 ∈ T then (1 : Fin 2) else 0) (fun f _ => ?_) (fun T _ => Finset.mem_univ _)
    (fun f _ => ?_) (fun T hT => ?_) fun f _ => ?_
  · rw [Finset.mem_powerset]
    intro a ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp ha
    exact mem_toFinset.mpr b.2
  · funext a
    rcases Fin.exists_fin_two.1 ⟨f a, rfl⟩ with hf | hf <;>
      simp [Finset.mem_map, a.2, hf]
  · ext a
    rw [Finset.mem_powerset] at hT
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    refine ⟨?_, fun ha => ⟨⟨a, mem_toFinset.mp (hT ha)⟩, by simp [ha], rfl⟩⟩
    rintro ⟨b, hb, rfl⟩
    by_contra hn
    simp [hn] at hb
  · refine congrArg G ?_
    rw [sheetSort_map Subtype.val _ (Finset.univ.filter fun a : {a // a ∈ l₀} => f a = 1) m
      fun a _ => (Finset.mem_map' _).symm]
    refine congrArg (List.map Subtype.val) ?_
    have e : finRange 2 = [0, 1] := rfl
    rw [Jacobi.lapSort, e]
    simp only [flatMap_cons, flatMap_nil, append_nil, sheetSort]
    congr 1 <;> refine filter_congr fun a _ => ?_ <;>
      rcases Fin.exists_fin_two.1 ⟨f a, rfl⟩ with hf | hf <;> simp [hf]

end List

namespace Finset

variable {α M : Type*} [DecidableEq α] [AddCommMonoid M] {A : Finset α} {q : α}
  {A' : Finset {a : α // a ≠ q}}

/-- The subsets of a set without `q`, as subsets of the complement of `q`. -/
theorem sum_powerset_subtype_ne_of_notMem (h : ∀ a, a ∈ A' ↔ a.1 ∈ A) (hq : q ∉ A)
    (F : Finset α → M) (F' : Finset {a : α // a ≠ q} → M)
    (hF : ∀ T : Finset α, F' (T.subtype _) = F T) :
    ∑ T' ∈ A'.powerset, F' T' = ∑ T ∈ A.powerset, F T := by
  symm
  refine sum_nbij' (fun T => T.subtype _) (fun T' => T'.map (Function.Embedding.subtype _))
    (fun T hT => ?_) (fun T' hT => ?_) (fun T hT => ?_) (fun T' _ => ?_) fun T _ => (hF T).symm
  · rw [mem_powerset] at hT ⊢
    exact fun a ha => (h a).mpr (hT (mem_subtype.mp ha))
  · rw [mem_powerset] at hT ⊢
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    exact (h b).mp (hT hb)
  · rw [mem_powerset] at hT
    exact subtype_map_of_mem fun a ha e => hq (hT (e ▸ ha))
  · ext a
    simp [a.2]

/-- The subsets containing `q` exactly when they contain `p`, as subsets of the complement of
`q`. -/
theorem sum_powerset_subtype_ne_of_mem (h : ∀ a, a ∈ A' ↔ a.1 ∈ A) (hq : q ∈ A) {p : α}
    (hpq : p ≠ q) (F : Finset α → M) (F' : Finset {a : α // a ≠ q} → M)
    (hF : ∀ T : Finset α, F' (T.subtype _) = F T) :
    ∑ T' ∈ A'.powerset, F' T' = ∑ T ∈ A.powerset with (p ∈ T ↔ q ∈ T), F T := by
  symm
  refine sum_nbij' (fun T => T.subtype _) (fun T' => T'.map (Function.Embedding.subtype _) ∪
      if (⟨p, hpq⟩ : {a : α // a ≠ q}) ∈ T' then {q} else ∅)
    (fun T hT => ?_) (fun T' hT => ?_) (fun T hT => ?_) (fun T' _ => ?_) fun T _ => (hF T).symm
  · rw [mem_filter, mem_powerset] at hT
    rw [mem_powerset]
    exact fun a ha => (h a).mpr (hT.1 (mem_subtype.mp ha))
  · rw [mem_powerset] at hT
    rw [mem_filter, mem_powerset]
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases mem_union.mp ha with ha | ha
      · obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
        exact (h b).mp (hT hb)
      · split_ifs at ha
        · rwa [mem_singleton.mp ha]
        · simp at ha
    · split_ifs with hp <;> simp [hp, hpq]
  · rw [mem_filter] at hT
    ext a
    rcases eq_or_ne a q with rfl | haq
    · by_cases hp : p ∈ T
      · simp [hp, hT.2.mp hp]
      · simp [hp, mt hT.2.mpr hp]
    · by_cases hp : p ∈ T <;> simp [hp, haq]
  · ext a
    rw [mem_subtype, mem_union]
    split_ifs <;> simp [a.2]

end Finset

namespace Jacobi

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- The legs at `s` outside `T` followed by those in `T`. -/
def sheets (D : TangleDiagram S) (s : S) (T : Finset D.L) : TangleDiagram S :=
  D.setLegs s ((D.legs s).sheetSort T)

theorem sheets_legs_self (D : TangleDiagram S) (s : S) (T : Finset D.L) :
    (D.sheets s T).legs s = (D.legs s).sheetSort T :=
  setLegs_legs_self D (List.sheetSort_perm _ _)

theorem sheets_legs_of_ne (D : TangleDiagram S) {s t : S} (T : Finset D.L) (h : t ≠ s) :
    (D.sheets s T).legs t = D.legs t :=
  setLegs_legs_of_ne D _ h

/-- Merging two legs commutes with sorting into sheets. -/
theorem sheets_fuse (D : TangleDiagram S) (s : S) {p q : D.L} (hpq : p ≠ q) (T : Finset D.L)
    (T' : Finset {l : D.L // l ≠ q}) (h : ∀ a, a ∈ T' ↔ a.1 ∈ T) :
    (D.fuse p q hpq).sheets s T' = (D.sheets s T).fuse p q hpq := by
  refine Eq.trans ?_ (setLegs_fuse D s (List.sheetSort_perm T (D.legs s)) p q hpq).symm
  change (D.fuse p q hpq).setLegs s
    (List.sheetSort (α := {l : D.L // l ≠ q}) T' ((D.legs s).filterMap (D.keepLeg q))) = _
  refine congrArg ((D.fuse p q hpq).setLegs s) ?_
  change (List.filterMap (β := {l : D.L // l ≠ q}) (D.keepLeg q) (D.legs s)).filter
      (fun a => decide (a ∉ T')) ++
    (List.filterMap (β := {l : D.L // l ≠ q}) (D.keepLeg q) (D.legs s)).filter
      (fun a => decide (a ∈ T')) = _
  erw [List.filterMap_append, List.filter_filterMap, List.filter_filterMap, List.filterMap_filter,
    List.filterMap_filter]
  congr 1 <;> refine List.filterMap_congr fun a _ => ?_ <;>
    by_cases ha : a = q <;> by_cases hT : a ∈ T <;> simp [keepLeg, ha, hT, h, Option.filter]

/-- Renaming the legs commutes with sorting into sheets. -/
theorem sheets_permLegs (D : TangleDiagram S) (s : S) (σ : Equiv.Perm D.L) (T : Finset D.L) :
    (D.permLegs σ).sheets s (T.map σ.toEmbedding) = (D.sheets s T).permLegs σ := by
  refine Eq.trans ?_ (setLegs_permLegs D s _ σ)
  exact congrArg ((D.permLegs σ).setLegs s)
    (List.sheetSort_map σ _ _ _ fun a _ => (Finset.mem_map' σ.toEmbedding).symm)

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind) (s : S)

/-- The sum over the ways of putting the legs at `s` on two sheets. -/
def sheetSum (D : TangleDiagram S) : TangleSpace k κ :=
  ∑ T ∈ (D.legs s).toFinset.powerset, of k κ (D.sheets s T)

variable {k κ s}

theorem sheetSum_iso (hs : κ s = SiteKind.interval) {D E : TangleDiagram S} (h : Iso κ D E) :
    sheetSum k κ s E = sheetSum k κ s D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have he : E.legs s = (D.legs s).map g := by
    have := hlegs s
    rw [hs] at this
    exact this
  unfold sheetSum
  symm
  refine Finset.sum_equiv (Equiv.finsetCongr g) (fun T => ?_) fun T _ =>
    (of_iso (D := D.sheets s T) (E := E.sheets s (Equiv.finsetCongr g T))
      ⟨f, g, hgraph, fun t => ?_⟩).symm
  · rw [Finset.mem_powerset, Finset.mem_powerset, Equiv.finsetCongr_apply, he]
    rw [show ((D.legs s).map g).toFinset = (D.legs s).toFinset.map g.toEmbedding by
      ext a; simp [Finset.mem_map_equiv, ← Equiv.eq_symm_apply]]
    exact Finset.map_subset_map.symm
  · by_cases ht : t = s
    · subst ht
      rw [sheets_legs_self, sheets_legs_self, hs, he, List.sheetSort_map g _ T _ fun a _ => by
        simp [Equiv.finsetCongr_apply]]
      rfl
    · rw [sheets_legs_of_ne E _ ht, sheets_legs_of_ne D _ ht]
      exact hlegs t

theorem sheetSum_permLegs (D : TangleDiagram S) (σ : Equiv.Perm D.L) :
    sheetSum k κ s (D.permLegs σ) =
      ∑ T ∈ (D.legs s).toFinset.powerset, of k κ ((D.sheets s T).permLegs σ) := by
  unfold sheetSum
  symm
  refine Finset.sum_equiv (Equiv.finsetCongr σ) (fun T => ?_)
    (fun T _ => congrArg (of k κ) (sheets_permLegs D s σ T).symm)
  have e : (List.toFinset ((D.legs s).map σ) : Finset D.L) =
      (D.legs s).toFinset.map σ.toEmbedding := by
    ext a
    simp [Finset.mem_map_equiv, ← Equiv.eq_symm_apply]
  exact (Finset.mem_powerset.trans Finset.map_subset_map.symm).trans
    ((e ▸ Iff.rfl : T.map σ.toEmbedding ⊆ (D.legs s).toFinset.map σ.toEmbedding ↔
      T.map σ.toEmbedding ⊆ (List.toFinset ((D.legs s).map σ) : Finset D.L)).trans
      Finset.mem_powerset.symm)

theorem sheetSum_fuse (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) (hq : q ∉ D.legs s) :
    sheetSum k κ s (D.fuse p q hpq) =
      ∑ T ∈ (D.legs s).toFinset.powerset, of k κ ((D.sheets s T).fuse p q hpq) := by
  exact Finset.sum_powerset_subtype_ne_of_notMem
    (fun a : {l : D.L // l ≠ q} =>
      List.mem_toFinset.trans ((mem_fuse_legs D hpq s a).trans List.mem_toFinset.symm))
    (fun h => hq (List.mem_toFinset.mp h)) _ _ fun T =>
      congrArg (of k κ) (sheets_fuse D s hpq T _ fun _ => Finset.mem_subtype)

/-- STU for two legs on the strand that is doubled. -/
theorem sheetSum_stu_self (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram S) {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    sheetSum k κ s (D.fuse p q hpq) =
      sheetSum k κ s D - sheetSum k κ s (D.permLegs (Equiv.swap p q)) := by
  set σ := Equiv.swap p q with hσ
  set A := (D.legs s).toFinset with hA
  have hp : p ∈ D.legs s := by rw [hl]; simp
  have hq : q ∈ D.legs s := by rw [hl]; simp
  have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ D.legs_nodup s
  obtain ⟨-, hnd', hdis⟩ := List.nodup_append.mp hnd
  rw [List.nodup_cons, List.nodup_cons] at hnd'
  have h1 : l₁.map σ = l₁ := map_eq_self fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (hdis a ha p (by simp)) (hdis a ha q (by simp))
  have h2 : l₂.map σ = l₂ := map_eq_self fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hnd'.1 (List.mem_cons_of_mem _ (e ▸ ha)))
      (fun e => hnd'.2.1 (e ▸ ha))
  have hmap : (D.legs s).map σ = l₁ ++ q :: p :: l₂ := by
    rw [hl, List.map_append, List.map_cons, List.map_cons, h1, h2, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  have hAσ : ((D.permLegs σ).legs s).toFinset = A := by
    change ((D.legs s).map σ).toFinset = A
    ext a
    rw [hmap, hA, hl]
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
    tauto
  have key : ∀ T : Finset D.L,
      of k κ (D.sheets s T) - of k κ ((D.permLegs σ).sheets s T) =
        if (p ∈ T ↔ q ∈ T) then of k κ ((D.sheets s T).fuse p q hpq) else 0 := by
    intro T
    by_cases hT : p ∈ T ↔ q ∈ T
    · rw [if_pos hT]
      have hTσ : T.map σ.toEmbedding = T := by
        ext a
        rw [Finset.mem_map_equiv, hσ, Equiv.symm_swap]
        rcases eq_or_ne a p with rfl | hap
        · rw [Equiv.swap_apply_left]
          exact hT.symm
        rcases eq_or_ne a q with rfl | haq
        · rw [Equiv.swap_apply_right]
          exact hT
        rw [Equiv.swap_apply_of_ne_of_ne hap haq]
      have hlist : ∃ m₁ m₂ : List D.L, (D.legs s).sheetSort T = m₁ ++ p :: q :: m₂ := by
        rw [hl, List.sheetSort]
        by_cases hpT : p ∈ T
        · exact ⟨(l₁ ++ p :: q :: l₂).filter (fun a => decide (a ∉ T)) ++
            l₁.filter (fun a => decide (a ∈ T)), l₂.filter (fun a => decide (a ∈ T)), by
              simp [List.filter_append, hpT, hT.mp hpT]⟩
        · exact ⟨l₁.filter (fun a => decide (a ∉ T)), l₂.filter (fun a => decide (a ∉ T)) ++
            (l₁ ++ p :: q :: l₂).filter (fun a => decide (a ∈ T)), by
              simp [List.filter_append, hpT, mt hT.mpr hpT]⟩
      obtain ⟨m₁, m₂, hm'⟩ := hlist
      have hm := (sheets_legs_self D s T).trans hm'
      have e : (D.permLegs σ).sheets s T = (D.sheets s T).permLegs σ :=
        (congrArg (fun U : Finset D.L => (D.permLegs σ).sheets s U) hTσ.symm).trans
          (sheets_permLegs D s σ T)
      rw [e]
      exact (of_stu (D.sheets s T) hpq hs hm).symm
    · rw [if_neg hT, sub_eq_zero]
      refine congrArg (of k κ) (mk_legs_congr _ (funext fun t => ?_) ..)
      change (D.sheets s T).legs t = ((D.permLegs σ).sheets s T).legs t
      by_cases ht : t = s
      · subst ht
        refine (sheets_legs_self D t T).trans ?_
        refine Eq.trans ?_ (sheets_legs_self (D.permLegs σ) t T).symm
        change (D.legs t).sheetSort T = List.sheetSort (α := D.L) T ((D.legs t).map σ)
        rw [hmap, hl, List.sheetSort, List.sheetSort]
        by_cases hpT : p ∈ T
        · have hqT : q ∉ T := fun h => hT ⟨fun _ => h, fun _ => hpT⟩
          simp [List.filter_append, hpT, hqT]
        · have hqT : q ∈ T := by_contra fun h => hT ⟨fun h' => absurd h' hpT, fun h' => absurd h' h⟩
          simp [List.filter_append, hpT, hqT]
      · refine (sheets_legs_of_ne D _ ht).trans ?_
        refine Eq.trans ?_ (sheets_legs_of_ne (D.permLegs σ) T ht).symm
        refine (map_eq_self fun a ha => Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm
        · rintro rfl
          exact D.legs_disjoint t s ht ha hp
        · rintro rfl
          exact D.legs_disjoint t s ht ha hq
  have hperm : sheetSum k κ s (D.permLegs σ) =
      ∑ T ∈ A.powerset, of k κ ((D.permLegs σ).sheets s T) :=
    (congrArg (fun X : Finset D.L =>
      ∑ T ∈ X.powerset, of k κ ((D.permLegs σ).sheets s T)) hAσ :)
  refine Eq.trans ?_ (congrArg (sheetSum k κ s D - ·) hperm).symm
  refine Eq.trans ?_ (Finset.sum_sub_distrib (s := A.powerset) (fun T => of k κ (D.sheets s T))
    fun T => of k κ ((D.permLegs σ).sheets s T))
  rw [Finset.sum_congr rfl fun T _ => key T, ← Finset.sum_filter]
  exact Finset.sum_powerset_subtype_ne_of_mem
    (fun a : {l : D.L // l ≠ q} =>
      List.mem_toFinset.trans ((mem_fuse_legs D hpq s a).trans List.mem_toFinset.symm))
    (List.mem_toFinset.mpr hq) hpq _ _ fun T =>
      congrArg (of k κ) (sheets_fuse D s hpq T _ fun _ => Finset.mem_subtype)

variable (k κ s)

/-- The operation `ψ²` at the interval `s`: the sum over the lifts of its legs to two parallels,
the parallels joined end to end. -/
def sheetMap (hs : κ s = SiteKind.interval) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (sheetSum k κ s) (fun _ _ h => sheetSum_iso hs h)
    (fun D v i j hij => by
      unfold sheetSum
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun T _ => of_swapSlots (D.sheets s T) v hij)
    (fun D v w hD hvw =>
      (Finset.sum_congr rfl fun T _ => of_ihx (D.sheets s T) hD hvw).trans Finset.sum_add_distrib)
    (fun D t l₁ l₂ p q hpq ht hl => by
      by_cases hts : t = s
      · subst hts
        exact sheetSum_stu_self (Or.inl hs) D hpq hl
      · have hq : q ∉ D.legs s := fun h => D.legs_disjoint t s hts (by rw [hl]; simp) h
        rw [sheetSum_fuse D hpq hq, sheetSum_permLegs, sheetSum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun T _ =>
          of_stu (D.sheets s T) hpq ht ((sheets_legs_of_ne D T hts).trans hl))
    (fun _ t _ ht _ => absurd ht (hno t))

variable {k κ s}

theorem sheetMap_of (hs : κ s = SiteKind.interval) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk)
    (D : TangleDiagram S) :
    sheetMap k κ s hs hno (of k κ D) =
      ∑ T ∈ (D.legs s).toFinset.powerset, of k κ (D.sheets s T) :=
  lift_of _ _ _ _ _ _ D

end TangleSpace

open TangleSpace TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind} {s : S}

/-- `ψ²` at a strand on the sum over the orderings of the legs there. -/
theorem TangleSpace.sheetMap_sum_setLegs (hs : κ s = SiteKind.interval)
    (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) (D : TangleDiagram S) :
    sheetMap k κ s hs hno
        ((D.legs s).permutations.map fun l => of k κ (D.setLegs s l)).sum =
      (2 : k) ^ D.numLegs s •
        ((D.legs s).permutations.map fun l => of k κ (D.setLegs s l)).sum := by
  rw [show ((2 : k) ^ D.numLegs s) = ((2 ^ D.numLegs s : ℕ) : k) by norm_num,
    Nat.cast_smul_eq_nsmul, map_list_sum, List.map_map]
  refine Eq.trans ?_ (List.sum_permutations_sum_sheetSort (D.legs_nodup s)
    fun l => of k κ (D.setLegs s l))
  refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
  have hl' : l.Perm (D.legs s) := List.mem_permutations.mp hl
  refine (sheetMap_of hs hno (D.setLegs s l)).trans ?_
  refine Finset.sum_congr ?_ fun T _ => congrArg (of k κ) ?_
  · rw [setLegs_legs_self D hl']
    exact congrArg Finset.powerset (List.toFinset_eq_of_perm _ _ hl')
  · refine mk_legs_congr _ (funext fun t => ?_) ..
    change ((D.setLegs s l).sheets s T).legs t = (D.setLegs s (l.sheetSort T)).legs t
    by_cases ht : t = s
    · subst ht
      exact ((sheets_legs_self _ t T).trans
        (congrArg (List.sheetSort (α := D.L) T) (setLegs_legs_self D hl'))).trans
          (setLegs_legs_self D ((List.sheetSort_perm (α := D.L) T l).trans hl')).symm
    · exact ((sheets_legs_of_ne _ _ ht).trans (setLegs_legs_of_ne D _ ht)).trans
        (setLegs_legs_of_ne D _ ht).symm

end Jacobi

end

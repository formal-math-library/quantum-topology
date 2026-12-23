import Canon.Lemmas.Jacobi.Wheeling.LinkKernel
import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra
import Canon.Lemmas.Jacobi.PBW.FuseNatural
import Canon.Lemmas.Jacobi.PBW.FuseComm

/-!
# The sum of all mergings of the legs of two free colours

For two plain free colours `s` and `r` of a space of Jacobi diagrams, the operator `fuseSum`
sends a diagram to the sum, over the legs `q` of colour `r` and the legs `v` of colour `s`, of
the diagrams in which `q` is merged into `v`. For a fixed `q` the terms are those of the link
relator of `q` at `s`. The file also defines the span `linkRelators κ s` of the link relators at
`s`, on which every map that imposes the link relations at `s` vanishes.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} (k : Type*) [CommRing k] (κ : S → SiteKind) (s r : S)

/-- The term of `fuseSum` for a pair of legs `v`, `q` of a diagram: the class of the diagram in
which `q` is merged into `v`, when `v` has colour `s`, `q` has colour `r` and `v ≠ q`; zero
otherwise. -/
def fuseTerm (D : TangleDiagram S) (v q : D.L) : TangleSpace k κ :=
  if h : v ≠ q then (if v ∈ D.legs s ∧ q ∈ D.legs r then TangleSpace.of k κ (D.fuse v q h) else 0)
  else 0

/-- The sum, over the legs `q` of colour `r` and the legs `v` of colour `s` of a diagram, of the
classes of the diagrams in which `q` is merged into `v`. -/
def fuseSum (D : TangleDiagram S) : TangleSpace k κ :=
  ∑ q : D.L, ∑ v : D.L, fuseTerm k κ s r D v q

variable {k κ s r}

/-- The term of the sum of all mergings for two distinct legs, the first of colour `s` and the
second of colour `r`, is the class of the diagram in which the second is merged into the first. -/
theorem fuseTerm_of_ne (D : TangleDiagram S) {v q : D.L} (h : v ≠ q) (hv : v ∈ D.legs s)
    (hq : q ∈ D.legs r) : fuseTerm k κ s r D v q = TangleSpace.of k κ (D.fuse v q h) := by
  rw [fuseTerm, dif_pos h, if_pos ⟨hv, hq⟩]

/-- The term of the sum of all mergings vanishes when the first leg does not have the colour
`s`. -/
theorem fuseTerm_of_notMem_left (D : TangleDiagram S) {v q : D.L} (hv : v ∉ D.legs s) :
    fuseTerm k κ s r D v q = 0 := by
  unfold fuseTerm
  split_ifs with h h'
  · exact absurd h'.1 hv
  · rfl
  · rfl

/-- The term of the sum of all mergings vanishes when the second leg does not have the colour
`r`. -/
theorem fuseTerm_of_notMem_right (D : TangleDiagram S) {v q : D.L} (hq : q ∉ D.legs r) :
    fuseTerm k κ s r D v q = 0 := by
  unfold fuseTerm
  split_ifs with h h'
  · exact absurd h'.2 hq
  · rfl
  · rfl

/-- The sum of all mergings is the sum of the link relators at `s` of the legs of colour `r`. -/
theorem fuseSum_eq_sum_linkRelator (D : TangleDiagram S) :
    fuseSum k κ s r D
      = ∑ q : D.L, if q ∈ D.legs r then TangleSpace.linkRelator κ s D q else 0 := by
  unfold fuseSum
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ D.legs r
  · rw [if_pos hq, TangleSpace.linkRelator, Fintype.sum_eq_add_sum_subtype_ne _ q]
    have h0 : fuseTerm k κ s r D q q = 0 := dif_neg (not_not.mpr rfl)
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v.1 ∈ D.legs s
    · rw [if_pos hv, fuseTerm_of_ne D v.2 hv hq]
    · rw [if_neg hv, fuseTerm_of_notMem_left D hv]
  · rw [if_neg hq]
    exact Finset.sum_eq_zero fun v _ => fuseTerm_of_notMem_right D hq

/-- The sum of all mergings takes equal values on identified diagrams. -/
theorem fuseSum_iso {D E : TangleDiagram S} (h : Iso κ D E) :
    fuseSum k κ s r E = fuseSum k κ s r D := by
  obtain ⟨f, g, hg, hl⟩ := h
  have hmem : ∀ (t : S) (l : D.L), g l ∈ E.legs t ↔ l ∈ D.legs t := fun t l => by
    rw [(SiteKind.SameLegs.perm (hl t)).mem_iff, List.mem_map_of_injective g.injective]
  unfold fuseSum
  rw [← Equiv.sum_comp g]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Equiv.sum_comp g]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hvq : v = q
  · subst hvq
    rw [fuseTerm, fuseTerm, dif_neg (not_not.mpr rfl), dif_neg (not_not.mpr rfl)]
  · by_cases hv : v ∈ D.legs s
    · by_cases hq : q ∈ D.legs r
      · rw [fuseTerm_of_ne D hvq hv hq,
          fuseTerm_of_ne E (fun h => hvq (g.injective h)) ((hmem s v).mpr hv) ((hmem r q).mpr hq)]
        exact TangleSpace.of_iso (iso_fuse_of_iso f g hg hl hvq)
      · rw [fuseTerm_of_notMem_right D hq,
          fuseTerm_of_notMem_right E fun h => hq ((hmem r q).mp h)]
    · rw [fuseTerm_of_notMem_left D hv, fuseTerm_of_notMem_left E fun h => hv ((hmem s v).mp h)]

/-- The terms of the sum of all mergings change sign with the cyclic order at a vertex. -/
theorem fuseTerm_swapSlots (D : TangleDiagram S) (u : D.V) {i j : Fin 3} (hij : i ≠ j)
    (v q : D.L) :
    fuseTerm k κ s r (D.swapSlots u i j) v q = - fuseTerm k κ s r D v q := by
  by_cases hvq : v ≠ q
  · by_cases hm : v ∈ D.legs s ∧ q ∈ D.legs r
    · rw [fuseTerm_of_ne D hvq hm.1 hm.2, fuseTerm_of_ne (D.swapSlots u i j) hvq hm.1 hm.2,
        fuse_swapSlots D u i j hvq]
      exact TangleSpace.of_swapSlots _ _ hij
    · rw [not_and_or] at hm
      rcases hm with hm | hm
      · rw [fuseTerm_of_notMem_left D hm, neg_zero]
        exact fuseTerm_of_notMem_left (D.swapSlots u i j) hm
      · rw [fuseTerm_of_notMem_right D hm, neg_zero]
        exact fuseTerm_of_notMem_right (D.swapSlots u i j) hm
  · have e : fuseTerm k κ s r D v q = 0 := dif_neg hvq
    rw [e, neg_zero]
    exact dif_neg hvq

/-- The sum of all mergings respects the AS relation. -/
theorem fuseSum_swapSlots (D : TangleDiagram S) (u : D.V) {i j : Fin 3} (hij : i ≠ j) :
    fuseSum k κ s r (D.swapSlots u i j) = - fuseSum k κ s r D := by
  change (∑ q : D.L, ∑ v : D.L, fuseTerm k κ s r (D.swapSlots u i j) v q) = _
  unfold fuseSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun v _ => fuseTerm_swapSlots D u hij v q

/-- The terms of the sum of all mergings respect the IHX relation. -/
theorem fuseTerm_ihx (D : TangleDiagram S) {u w : D.V}
    (hD : D.graph.pair (Sum.inl (u, 0)) = Sum.inl (w, 0)) (huw : u ≠ w) (v q : D.L) :
    fuseTerm k κ s r D v q = fuseTerm k κ s r (D.ihxSwap u w 1 hD (by decide)) v q
      + fuseTerm k κ s r (D.ihxSwap u w 2 hD (by decide)) v q := by
  by_cases hvq : v ≠ q
  · by_cases hm : v ∈ D.legs s ∧ q ∈ D.legs r
    · have hD' : (D.fuse v q hvq).graph.pair (Sum.inl (some u, 0)) = Sum.inl (some w, 0) := by
        have h := fuse_pair_emb D hvq (Sum.inl (u, 0))
        rw [hD] at h
        exact h
      rw [fuseTerm_of_ne D hvq hm.1 hm.2,
        fuseTerm_of_ne (D.ihxSwap u w 1 hD (by decide)) hvq hm.1 hm.2,
        fuseTerm_of_ne (D.ihxSwap u w 2 hD (by decide)) hvq hm.1 hm.2,
        fuse_ihxSwap D u w 1 hD (by decide) hvq hD', fuse_ihxSwap D u w 2 hD (by decide) hvq hD']
      exact TangleSpace.of_ihx _ hD' (fun h => huw (Option.some_injective _ h))
    · rw [not_and_or] at hm
      rcases hm with hm | hm
      · have e1 : fuseTerm k κ s r (D.ihxSwap u w 1 hD (by decide)) v q = 0 :=
          fuseTerm_of_notMem_left (D.ihxSwap u w 1 hD (by decide)) hm
        have e2 : fuseTerm k κ s r (D.ihxSwap u w 2 hD (by decide)) v q = 0 :=
          fuseTerm_of_notMem_left (D.ihxSwap u w 2 hD (by decide)) hm
        rw [fuseTerm_of_notMem_left D hm, e1, e2, add_zero]
      · have e1 : fuseTerm k κ s r (D.ihxSwap u w 1 hD (by decide)) v q = 0 :=
          fuseTerm_of_notMem_right (D.ihxSwap u w 1 hD (by decide)) hm
        have e2 : fuseTerm k κ s r (D.ihxSwap u w 2 hD (by decide)) v q = 0 :=
          fuseTerm_of_notMem_right (D.ihxSwap u w 2 hD (by decide)) hm
        rw [fuseTerm_of_notMem_right D hm, e1, e2, add_zero]
  · have e0 : fuseTerm k κ s r D v q = 0 := dif_neg hvq
    have e1 : fuseTerm k κ s r (D.ihxSwap u w 1 hD (by decide)) v q = 0 := dif_neg hvq
    have e2 : fuseTerm k κ s r (D.ihxSwap u w 2 hD (by decide)) v q = 0 := dif_neg hvq
    rw [e0, e1, e2, add_zero]

/-- The sum of all mergings respects the IHX relation. -/
theorem fuseSum_ihx (D : TangleDiagram S) {u w : D.V}
    (hD : D.graph.pair (Sum.inl (u, 0)) = Sum.inl (w, 0)) (huw : u ≠ w) :
    fuseSum k κ s r D = fuseSum k κ s r (D.ihxSwap u w 1 hD (by decide))
      + fuseSum k κ s r (D.ihxSwap u w 2 hD (by decide)) := by
  change _ = (∑ q : D.L, ∑ v : D.L, fuseTerm k κ s r (D.ihxSwap u w 1 hD (by decide)) v q)
    + ∑ q : D.L, ∑ v : D.L, fuseTerm k κ s r (D.ihxSwap u w 2 hD (by decide)) v q
  unfold fuseSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => fuseTerm_ihx D hD huw v q

/-- A leg lies at a site of the diagram with renamed legs exactly when the leg it was named after
lies there in the original diagram. -/
theorem mem_permLegs_legs (D : TangleDiagram S) (σ : Equiv.Perm D.L) (t : S) (l : D.L) :
    l ∈ (D.permLegs σ).legs t ↔ σ.symm l ∈ D.legs t := by
  change l ∈ (D.legs t).map σ ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Equiv.symm_apply_apply]
  · intro h
    exact ⟨_, h, Equiv.apply_symm_apply σ l⟩

/-- Exchanging two legs and then merging two other legs, or merging first and exchanging then,
gives the same lists of legs. -/
theorem filterMap_map_swap {L : Type*} [DecidableEq L] {p q b : L} (hp : p ≠ b) (hq : q ≠ b)
    (l : List L) :
    (l.map (Equiv.swap p q)).filterMap
        (fun x => if h : x ≠ b then some (⟨x, h⟩ : {x : L // x ≠ b}) else none)
      = (l.filterMap fun x => if h : x ≠ b then some (⟨x, h⟩ : {x : L // x ≠ b}) else none).map
          (Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩) := by
  rw [List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  by_cases hx : x = b
  · subst hx
    simp [Equiv.swap_apply_of_ne_of_ne hp.symm hq.symm]
  · by_cases h1 : x = p
    · subst h1
      simp [hx, hq]
    · by_cases h2 : x = q
      · subst h2
        simp [hx, hp]
      · have e : (Equiv.swap (⟨p, hp⟩ : {x : L // x ≠ b}) ⟨q, hq⟩) ⟨x, hx⟩ = ⟨x, hx⟩ :=
          Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Subtype.val h))
            (fun h => h2 (congrArg Subtype.val h))
        simp [hx, Equiv.swap_apply_of_ne_of_ne h1 h2, e]

/-- Merging two legs commutes with exchanging two other legs. -/
theorem iso_permLegs_fuse (κ : S → SiteKind) (D : TangleDiagram S) {p q a b : D.L} (hab : a ≠ b)
    (hp : p ≠ b) (hq : q ≠ b) :
    Iso κ ((D.fuse a b hab).permLegs (Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩))
      ((D.permLegs (Equiv.swap p q)).fuse a b hab) :=
  Iso.of_same rfl (fun t => filterMap_map_swap hp hq (D.legs t)) ..

/-- The terms of the sum of all mergings respect the STU relation at another site. -/
theorem fuseTerm_stu (D : TangleDiagram S) {t : S} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle) (hl : D.legs t = l₁ ++ p :: q :: l₂)
    (hts : t ≠ s) (htr : t ≠ r) (a b : {l : D.L // l ≠ q}) :
    fuseTerm k κ s r (D.fuse p q hpq) a b
      = fuseTerm k κ s r D a.1 b.1 - fuseTerm k κ s r (D.permLegs (Equiv.swap p q)) a.1 b.1 := by
  have hpt : p ∈ D.legs t := by rw [hl]; simp
  have hqt : q ∈ D.legs t := by rw [hl]; simp
  -- legs of the colours `s` and `r` are not moved by the exchange of `p` and `q`
  have hfix : ∀ (u : S), t ≠ u → ∀ l : D.L, l ∈ (D.permLegs (Equiv.swap p q)).legs u ↔
      l ∈ D.legs u := by
    intro u htu l
    rw [mem_permLegs_legs, Equiv.symm_swap]
    by_cases h1 : l = p
    · subst h1
      rw [Equiv.swap_apply_left]
      exact ⟨fun h => absurd hqt (fun h' => D.legs_disjoint t u htu h' h),
        fun h => absurd hpt (fun h' => D.legs_disjoint t u htu h' h)⟩
    · by_cases h2 : l = q
      · subst h2
        rw [Equiv.swap_apply_right]
        exact ⟨fun h => absurd hpt (fun h' => D.legs_disjoint t u htu h' h),
          fun h => absurd hqt (fun h' => D.legs_disjoint t u htu h' h)⟩
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  by_cases hab : a = b
  · subst hab
    have e0 : fuseTerm k κ s r (D.fuse p q hpq) a a = 0 := dif_neg (not_not.mpr rfl)
    have e1 : fuseTerm k κ s r D a.1 a.1 = 0 := dif_neg (not_not.mpr rfl)
    have e2 : fuseTerm k κ s r (D.permLegs (Equiv.swap p q)) a.1 a.1 = 0 :=
      dif_neg (not_not.mpr rfl)
    rw [e0, e1, e2, sub_zero]
  · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    by_cases ha : a.1 ∈ D.legs s
    · by_cases hb : b.1 ∈ D.legs r
      · have hpa : p ≠ a.1 := fun h => D.legs_disjoint t s hts hpt (h ▸ ha)
        have hpb : p ≠ b.1 := fun h => D.legs_disjoint t r htr hpt (h ▸ hb)
        have hqb : q ≠ b.1 := fun h => D.legs_disjoint t r htr hqt (h ▸ hb)
        have e0 : fuseTerm k κ s r (D.fuse p q hpq) a b
            = TangleSpace.of k κ ((D.fuse p q hpq).fuse a b hab) :=
          fuseTerm_of_ne (D.fuse p q hpq) hab ((mem_fuse_legs D hpq s a).mpr ha)
            ((mem_fuse_legs D hpq r b).mpr hb)
        have e2 : fuseTerm k κ s r (D.permLegs (Equiv.swap p q)) a.1 b.1
            = TangleSpace.of k κ ((D.permLegs (Equiv.swap p q)).fuse a.1 b.1 hab') :=
          fuseTerm_of_ne (D.permLegs (Equiv.swap p q)) hab' ((hfix s hts a.1).mpr ha)
            ((hfix r htr b.1).mpr hb)
        rw [e0, fuseTerm_of_ne D hab' ha hb, e2]
        have hcomm := TangleSpace.of_iso (k := k)
          (iso_fuse_fuse_comm κ D hpq hab' hpa hpb a.2.symm b.2.symm)
        have hl' : (D.fuse a.1 b.1 hab').legs t
            = (l₁.filterMap fun x => if h : x ≠ b.1 then some (⟨x, h⟩ : {x : D.L // x ≠ b.1})
                else none) ++ ⟨p, hpb⟩ :: ⟨q, hqb⟩ ::
              (l₂.filterMap fun x => if h : x ≠ b.1 then some (⟨x, h⟩ : {x : D.L // x ≠ b.1})
                else none) := by
          change (D.legs t).filterMap _ = _
          rw [hl, List.filterMap_append, List.filterMap_cons, List.filterMap_cons, dif_pos hpb,
            dif_pos hqb]
        have hstu := TangleSpace.of_stu (k := k) (κ := κ) (D.fuse a.1 b.1 hab')
          (p := ⟨p, hpb⟩) (q := ⟨q, hqb⟩) (fun h => hpq (congrArg Subtype.val h)) ht hl'
        have hperm := TangleSpace.of_iso (k := k) (iso_permLegs_fuse κ D hab' hpb hqb)
        rw [hperm]
        exact hcomm.symm.trans hstu
      · have e0 : fuseTerm k κ s r (D.fuse p q hpq) a b = 0 :=
          fuseTerm_of_notMem_right (D.fuse p q hpq) fun h => hb ((mem_fuse_legs D hpq r b).mp h)
        have e2 : fuseTerm k κ s r (D.permLegs (Equiv.swap p q)) a.1 b.1 = 0 :=
          fuseTerm_of_notMem_right (D.permLegs (Equiv.swap p q))
            fun h => hb ((hfix r htr b.1).mp h)
        rw [e0, fuseTerm_of_notMem_right D hb, e2, sub_zero]
    · have e0 : fuseTerm k κ s r (D.fuse p q hpq) a b = 0 :=
        fuseTerm_of_notMem_left (D.fuse p q hpq) fun h => ha ((mem_fuse_legs D hpq s a).mp h)
      have e2 : fuseTerm k κ s r (D.permLegs (Equiv.swap p q)) a.1 b.1 = 0 :=
        fuseTerm_of_notMem_left (D.permLegs (Equiv.swap p q))
          fun h => ha ((hfix s hts a.1).mp h)
      rw [e0, fuseTerm_of_notMem_left D ha, e2, sub_zero]

/-- The sum of all mergings respects the STU relation at another site. -/
theorem fuseSum_stu (D : TangleDiagram S) {t : S} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle) (hl : D.legs t = l₁ ++ p :: q :: l₂)
    (hts : t ≠ s) (htr : t ≠ r) :
    fuseSum k κ s r (D.fuse p q hpq)
      = fuseSum k κ s r D - fuseSum k κ s r (D.permLegs (Equiv.swap p q)) := by
  have hpt : p ∈ D.legs t := by rw [hl]; simp
  have hqt : q ∈ D.legs t := by rw [hl]; simp
  have hq : ∀ u : S, t ≠ u → q ∉ D.legs u ∧ q ∉ (D.permLegs (Equiv.swap p q)).legs u := by
    intro u htu
    refine ⟨fun h => D.legs_disjoint t u htu hqt h, fun h => ?_⟩
    rw [mem_permLegs_legs, Equiv.symm_swap, Equiv.swap_apply_right] at h
    exact D.legs_disjoint t u htu hpt h
  set G : D.L → D.L → TangleSpace k κ := fun a b =>
    fuseTerm k κ s r D a b - fuseTerm k κ s r (D.permLegs (Equiv.swap p q)) a b with hG
  have hG1 : ∀ a, G a q = 0 := by
    intro a
    have e2 : fuseTerm k κ s r (D.permLegs (Equiv.swap p q)) a q = 0 :=
      fuseTerm_of_notMem_right (D.permLegs (Equiv.swap p q)) (hq r htr).2
    rw [hG]
    dsimp only
    rw [fuseTerm_of_notMem_right D (hq r htr).1, e2, sub_zero]
  have hG2 : ∀ b, G q b = 0 := by
    intro b
    have e2 : fuseTerm k κ s r (D.permLegs (Equiv.swap p q)) q b = 0 :=
      fuseTerm_of_notMem_left (D.permLegs (Equiv.swap p q)) (hq s hts).2
    rw [hG]
    dsimp only
    rw [fuseTerm_of_notMem_left D (hq s hts).1, e2, sub_zero]
  have hR : fuseSum k κ s r D - fuseSum k κ s r (D.permLegs (Equiv.swap p q))
      = ∑ b : D.L, ∑ a : D.L, G a b := by
    change (∑ b : D.L, ∑ a : D.L, fuseTerm k κ s r D a b)
      - (∑ b : D.L, ∑ a : D.L, fuseTerm k κ s r (D.permLegs (Equiv.swap p q)) a b) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hR, Fintype.sum_eq_add_sum_subtype_ne _ q, Finset.sum_eq_zero (fun a _ => hG1 a), zero_add]
  change (∑ b : {l : D.L // l ≠ q}, ∑ a : {l : D.L // l ≠ q},
    fuseTerm k κ s r (D.fuse p q hpq) a b) = _
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ q, hG2, zero_add]
  exact Finset.sum_congr rfl fun a _ => fuseTerm_stu D hpq ht hl hts htr a b

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The span of the link relators at the colour `s` of the free legs of all diagrams: the sums,
over the legs `v` of colour `s` of a diagram, of the diagrams in which a chosen free leg is
merged into `v`. -/
def linkRelators (s : S) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ (D : TangleDiagram S) (t : S) (ℓ : D.L),
    (κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) ∧ ℓ ∈ D.legs t ∧
      x = linkRelator κ s D ℓ}

/-- The link relators at `s` vanish as soon as the link relations are imposed at `s`. -/
theorem toLinked_eq_zero_of_mem_linkRelators (κ' : S → SiteKind)
    (h : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circledAsterisk))
    (s : S) (hs' : κ' s = SiteKind.circledAsterisk) {x : TangleSpace k κ}
    (hx : x ∈ linkRelators κ s) : toLinked κ κ' h x = 0 := by
  have key : linkRelators (k := k) κ s ≤ LinearMap.ker (toLinked (k := k) κ κ' h) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, t, ℓ, ht, hℓ, rfl⟩
    have ht' : κ' t = SiteKind.asterisk ∨ κ' t = SiteKind.circledAsterisk := by
      rcases h t with h1 | ⟨-, h2⟩
      · rw [h1]
        exact ht
      · exact Or.inr h2
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    unfold linkRelator
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (of_link_of_mem D hs' ht' hℓ)
    split_ifs
    · exact toLinked_of κ κ' h _
    · exact map_zero _
  exact LinearMap.mem_ker.mp (key hx)

/-- A diagrammatic differential operator at a plain colour `s`, followed by the projection onto
the diagrams without legs at `s`, kills the link relators at `s`. -/
theorem legFree_diffOp_eq_zero_of_mem_linkRelators [Invertible (2 : k)] [DecidableEq S] (s : S)
    (hs : κ s = SiteKind.asterisk) (c : OpenSpace k) {x : TangleSpace k κ}
    (hx : x ∈ linkRelators κ s) :
    legFree κ s (Or.inl hs) (diffOp k s (Or.inl hs) c x) = 0 := by
  have key : linkRelators (k := k) κ s ≤
      LinearMap.ker (legFree (k := k) κ s (Or.inl hs) ∘ₗ diffOp k s (Or.inl hs) c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, t, ℓ, ht, hℓ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
    exact legFree_diffOp_linkRelator κ s hs c D ht hℓ
  exact LinearMap.mem_ker.mp (key hx)

/-- The sum of all mergings of the legs of a plain free colour `r` into the legs of a plain free
colour `s`, on a space of diagrams without link relations: the class of a diagram goes to the sum,
over its legs `q` of colour `r` and its legs `v` of colour `s`, of the classes of the diagrams in
which `q` is merged into `v`. -/
def fuseSum [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)] (s r : S)
    (hs : κ s = SiteKind.asterisk) (hr : κ r = SiteKind.asterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => D.fuseSum k κ s r)
    (fun _ _ h => fuseSum_iso h)
    (fun D v _ _ hij => fuseSum_swapSlots D v hij)
    (fun D _ _ hD hvw => fuseSum_ihx D hD hvw)
    (fun D t _ _ _ _ hpq ht hl => fuseSum_stu D hpq ht hl
      (fun h => by subst h; rcases ht with ht | ht <;> rw [hs] at ht <;> cases ht)
      (fun h => by subst h; rcases ht with ht | ht <;> rw [hr] at ht <;> cases ht))
    (fun _ t _ ht _ => absurd ht (by rcases hκ.out t with h | h <;> simp [h]))

variable [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- On the class of a diagram, the operator of all mergings is the sum of the classes of the
diagrams in which a leg of colour `r` is merged into a leg of colour `s`. -/
@[simp]
theorem fuseSum_of (s r : S) (hs : κ s = SiteKind.asterisk) (hr : κ r = SiteKind.asterisk)
    (D : TangleDiagram S) :
    fuseSum (k := k) κ s r hs hr (of k κ D) = D.fuseSum k κ s r :=
  lift_of _ _ _ _ _ _ D

end TangleSpace

end Jacobi

end

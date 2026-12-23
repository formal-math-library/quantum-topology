import Canon.Lemmas.Jacobi.UnionAt
import Canon.Lemmas.Jacobi.LegSlide
import Canon.Lemmas.Jacobi.LinkRelation

/-!
# Products of Jacobi diagrams respect the relations

The class of the product `Jacobi.TangleDiagram.unionAt s D E` depends only on the classes of its
two factors: this is what makes the disjoint union with open diagrams and the connected sum with
closed diagrams well defined on the spaces of diagrams.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind} (s : S)

/-- AS in the second factor. -/
theorem of_unionAt_swapSlots_right (D : TangleDiagram Unit) (E : TangleDiagram S) (v : E.V)
    {i j : Fin 3} (hij : i ≠ j) :
    of k κ (unionAt s D (E.swapSlots v i j)) = - of k κ (unionAt s D E) := by
  rw [of_iso (iso_unionAt_swapSlots_right s D E v i j)]
  exact of_swapSlots (unionAt s D E) (Sum.inr v) hij

/-- AS in the first factor. -/
theorem of_unionAt_swapSlots_left (D : TangleDiagram Unit) (E : TangleDiagram S) (v : D.V)
    {i j : Fin 3} (hij : i ≠ j) :
    of k κ (unionAt s (D.swapSlots v i j) E) = - of k κ (unionAt s D E) := by
  rw [of_iso (iso_unionAt_swapSlots_left s D E v i j)]
  exact of_swapSlots (unionAt s D E) (Sum.inl v) hij

/-- IHX in the second factor. -/
theorem of_unionAt_ihx_right (D : TangleDiagram Unit) (E : TangleDiagram S) {v w : E.V}
    (hD : E.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    of k κ (unionAt s D E) = of k κ (unionAt s D (E.ihxSwap v w 1 hD (by decide)))
      + of k κ (unionAt s D (E.ihxSwap v w 2 hD (by decide))) := by
  have hD' := unionAt_pair_inr_zero s D E hD
  rw [of_iso (iso_unionAt_ihxSwap_right s D E 1 hD (by decide) hD'),
    of_iso (iso_unionAt_ihxSwap_right s D E 2 hD (by decide) hD')]
  exact of_ihx (unionAt s D E) hD' (fun h => hvw (Sum.inr_injective h))

/-- IHX in the first factor. -/
theorem of_unionAt_ihx_left (D : TangleDiagram Unit) (E : TangleDiagram S) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    of k κ (unionAt s D E) = of k κ (unionAt s (D.ihxSwap v w 1 hD (by decide)) E)
      + of k κ (unionAt s (D.ihxSwap v w 2 hD (by decide)) E) := by
  have hD' := unionAt_pair_inl_zero s D E hD
  rw [of_iso (iso_unionAt_ihxSwap_left s D E 1 hD (by decide) hD'),
    of_iso (iso_unionAt_ihxSwap_left s D E 2 hD (by decide) hD')]
  exact of_ihx (unionAt s D E) hD' (fun h => hvw (Sum.inl_injective h))

/-- STU in the second factor. -/
theorem of_unionAt_stu_right (D : TangleDiagram Unit) (E : TangleDiagram S) {t : S}
    {l₁ l₂ : List E.L} {p q : E.L} (hpq : p ≠ q)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle) (hl : E.legs t = l₁ ++ p :: q :: l₂) :
    of k κ (unionAt s D (E.fuse p q hpq))
      = of k κ (unionAt s D E) - of k κ (unionAt s D (E.permLegs (Equiv.swap p q))) := by
  have hpq' : (Sum.inr p : D.L ⊕ E.L) ≠ Sum.inr q := fun h => hpq (Sum.inr_injective h)
  have hl' : (unionAt s D E).legs t
      = ((if t = s then (D.legs ()).map Sum.inl else []) ++ l₁.map Sum.inr)
        ++ Sum.inr p :: Sum.inr q :: l₂.map Sum.inr := by
    have e : ((if t = s then (D.legs ()).map Sum.inl else []) ++ (E.legs t).map Sum.inr
        : List (D.L ⊕ E.L))
        = ((if t = s then (D.legs ()).map Sum.inl else []) ++ l₁.map Sum.inr)
          ++ Sum.inr p :: Sum.inr q :: l₂.map Sum.inr := by
      rw [hl, List.map_append, List.map_cons, List.map_cons, List.append_assoc]
    exact e
  have h := of_stu (k := k) (κ := κ) (unionAt s D E) hpq' ht hl'
  have e : Equiv.sumCongr (Equiv.refl D.L) (Equiv.swap p q)
      = Equiv.swap (Sum.inr p) (Sum.inr q) := Equiv.Perm.sumCongr_refl_swap p q
  rw [of_iso (iso_unionAt_fuse_right s D E hpq hpq'),
    of_iso (iso_unionAt_permLegs_right s D E (Equiv.swap p q))]
  exact h.trans (congrArg (fun σ => of k κ (unionAt s D E) - of k κ ((unionAt s D E).permLegs σ))
    e.symm)

/-- STU in the first factor. -/
theorem of_unionAt_stu_left (D : TangleDiagram Unit) (E : TangleDiagram S)
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    of k κ (unionAt s (D.fuse p q hpq) E)
      = of k κ (unionAt s D E) - of k κ (unionAt s (D.permLegs (Equiv.swap p q)) E) := by
  have hpq' : (Sum.inl p : D.L ⊕ E.L) ≠ Sum.inl q := fun h => hpq (Sum.inl_injective h)
  have hl' : (unionAt s D E).legs s
      = l₁.map Sum.inl ++ Sum.inl p :: Sum.inl q :: (l₂.map Sum.inl ++ (E.legs s).map Sum.inr) := by
    have e : ((if s = s then (D.legs ()).map Sum.inl else []) ++ (E.legs s).map Sum.inr
        : List (D.L ⊕ E.L))
        = l₁.map Sum.inl ++ Sum.inl p :: Sum.inl q
          :: (l₂.map Sum.inl ++ (E.legs s).map Sum.inr) := by
      rw [if_pos rfl, hl, List.map_append, List.map_cons, List.map_cons, List.append_assoc]
      rfl
    exact e
  have h := of_stu (k := k) (κ := κ) (unionAt s D E) hpq' hs hl'
  have e : Equiv.sumCongr (Equiv.swap p q) (Equiv.refl E.L)
      = Equiv.swap (Sum.inl p) (Sum.inl q) := Equiv.Perm.sumCongr_swap_refl p q
  rw [of_iso (iso_unionAt_fuse_left s D E hpq hpq'),
    of_iso (iso_unionAt_permLegs_left s D E (Equiv.swap p q))]
  exact h.trans (congrArg (fun σ => of k κ (unionAt s D E) - of k κ ((unionAt s D E).permLegs σ))
    e.symm)

/-- Identified second factors give the same class, away from circles. -/
theorem of_unionAt_iso_right_of_ne_circle (D : TangleDiagram Unit) {E E' : TangleDiagram S}
    (h : Iso κ E E') (hs : κ s ≠ SiteKind.circle) :
    of k κ (unionAt s D E') = of k κ (unionAt s D E) := by
  obtain ⟨f, g, hg, hl⟩ := h
  exact of_iso (iso_unionAt_right s D f g hg hl (fun h => absurd h hs))

/-- Identified open first factors give the same class at a free colour. -/
theorem of_unionAt_iso_left_of_asterisk {D D' : TangleDiagram Unit} (E : TangleDiagram S)
    (h : Iso (fun _ : Unit => SiteKind.asterisk) D D')
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) :
    of k κ (unionAt s D' E) = of k κ (unionAt s D E) := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine of_iso (iso_unionAt_left s E f g hg ?_)
  have hp : (D'.legs ()).Perm ((D.legs ()).map g) := hl ()
  have h2 : ((D'.legs ()).map Sum.inl ++ (E.legs s).map (Sum.inr : E.L → D'.L ⊕ E.L)).Perm
      (((D.legs ()).map g).map Sum.inl ++ (E.legs s).map Sum.inr) :=
    (hp.map Sum.inl).append_right _
  rcases hs with hs | hs <;> rw [hs] <;> exact h2

/-- A leg on the skeleton can be moved across all the legs of a union of components of the
graph, when these legs are its right neighbours. -/
theorem of_setLegs_slide_eq [Invertible (2 : k)] (F : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (a : F.L) (l₁ r l₂ : List F.L)
    (hperm : (l₁ ++ a :: (r ++ l₂)).Perm (F.legs s)) (P : Set (F.V ⊕ F.L))
    (hP : ∀ x y, F.graph.Adj x y → x ∈ P → y ∈ P)
    (hr : ∀ v, v ∈ r ↔ v ≠ a ∧ Sum.inr v ∈ P) :
    of k κ (F.setLegs s (l₁ ++ a :: (r ++ l₂))) = of k κ (F.setLegs s (l₁ ++ r ++ a :: l₂)) := by
  classical
  have hslide := of_setLegs_slide (k := k) (κ := κ) F hs a r l₂ l₁ hperm
  have hperm' : (l₁ ++ r ++ a :: l₂).Perm (F.legs s) := by
    refine List.Perm.trans ?_ hperm
    rw [List.append_assoc]
    refine List.Perm.append_left l₁ ?_
    exact (List.perm_middle (l₁ := r) (l₂ := l₂) (a := a))
  have hnd : r.Nodup := by
    have h1 : (l₁ ++ a :: (r ++ l₂)).Nodup := hperm.nodup_iff.mpr (F.legs_nodup s)
    have h2 := (List.nodup_append.mp h1).2.1
    rw [List.nodup_cons] at h2
    exact (List.nodup_append.mp h2.2).1
  set m₀ := (l₁ ++ r ++ l₂).filterMap (F.keepLeg a) with hm₀
  have hfuse : ∀ v : {v : F.L // v ≠ a},
      (F.setLegs s (l₁ ++ r ++ a :: l₂)).fuse v.1 a v.2 = F.fuseSetLegs s v.1 a v.2 m₀ := by
    intro v
    rw [setLegs_fuse F s hperm' v.1 a v.2, hm₀]
    congr 1
    simp only [List.filterMap_append, List.filterMap_cons, keepLeg_self]
  have hsum : (r.map (slideTerm k κ F s a m₀)).sum = 0 := by
    have hk := sum_fuse_eq_zero (k := k) (κ := κ) (F.setLegs s (l₁ ++ r ++ a :: l₂)) a P hP
    rw [← List.sum_toFinset _ hnd]
    rw [← hk]
    have e1 : ∑ v ∈ r.toFinset, slideTerm k κ F s a m₀ v
        = ∑ v : F.L, if v ∈ r then slideTerm k κ F s a m₀ v else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp
    rw [e1]
    have e2 : ∑ v : F.L, (if v ∈ r then slideTerm k κ F s a m₀ v else 0)
        = ∑ v ∈ Finset.univ.filter (· ≠ a), if v ∈ r then slideTerm k κ F s a m₀ v else 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_).symm
      have hva : v = a := by simpa using hv
      rw [if_neg]
      rw [hva, hr]
      exact fun h => h.1 rfl
    rw [e2, Finset.sum_subtype (Finset.univ.filter (· ≠ a)) (p := (· ≠ a)) (by simp)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv : v.1 ∈ r ↔ Sum.inr v.1 ∈ P := by
      rw [hr]
      exact ⟨fun h => h.2, fun h => ⟨v.2, h⟩⟩
    by_cases hvP : Sum.inr v.1 ∈ P
    · rw [if_pos (hv.mpr hvP), slideTerm, dif_pos v.2, ← hfuse v]
      exact (if_pos hvP).symm
    · rw [if_neg (fun h => hvP (hv.mp h))]
      exact (if_neg hvP).symm
  rw [hsum, neg_zero, sub_eq_zero] at hslide
  exact hslide

end TangleSpace

namespace TangleDiagram

open Diagram

variable {S : Type} [DecidableEq S] (s : S) (D : TangleDiagram Unit) (E : TangleDiagram S)

/-- The legs of a product at the site of the product. -/
theorem unionAt_legs_self :
    (unionAt s D E).legs s = (D.legs ()).map Sum.inl ++ (E.legs s).map Sum.inr := by
  change (if s = s then (D.legs ()).map Sum.inl else []) ++ (E.legs s).map Sum.inr = _
  rw [if_pos rfl]

/-- The legs of a product at another site. -/
theorem unionAt_legs_of_ne {t : S} (h : t ≠ s) :
    (unionAt s D E).legs t = (E.legs t).map Sum.inr := by
  change (if t = s then (D.legs ()).map Sum.inl else []) ++ (E.legs t).map Sum.inr = _
  rw [if_neg h]
  rfl

/-- Every leg of a diagram on one site lies in its list of legs. -/
theorem mem_legs_unit (d : D.L) : d ∈ D.legs () := by
  obtain ⟨u, hu⟩ := D.legs_cover d
  exact hu

/-- Reordering the legs of the second factor at the site of the product. -/
theorem unionAt_setLegs_right {l : List E.L} (hl : l.Perm (E.legs s)) :
    unionAt s D (E.setLegs s l)
      = (unionAt s D E).setLegs s ((D.legs ()).map Sum.inl ++ l.map Sum.inr) := by
  have hp : ((D.legs ()).map Sum.inl ++ l.map (Sum.inr : E.L → D.L ⊕ E.L)).Perm
      ((unionAt s D E).legs s) := by
    rw [unionAt_legs_self]
    exact List.Perm.append_left _ (hl.map _)
  refine mk_legs_congr _ (funext fun t => ?_) ..
  by_cases h : t = s
  · subst h
    refine Eq.trans ?_ (setLegs_legs_self (unionAt t D E) hp).symm
    exact (unionAt_legs_self t D (E.setLegs t l)).trans
      (congrArg (fun m => (D.legs ()).map Sum.inl ++ m.map Sum.inr) (setLegs_legs_self E hl))
  · refine Eq.trans ?_ (setLegs_legs_of_ne (unionAt s D E) _ h).symm
    change (if t = s then (D.legs ()).map Sum.inl else []) ++ ((E.setLegs s l).legs t).map Sum.inr
      = (if t = s then (D.legs ()).map Sum.inl else []) ++ (E.legs t).map Sum.inr
    rw [setLegs_legs_of_ne E l h]
    rfl

/-- Reordering the legs of the first factor. -/
theorem unionAt_setLegs_left {l : List D.L} (hl : l.Perm (D.legs ())) :
    unionAt s (D.setLegs () l) E
      = (unionAt s D E).setLegs s (l.map Sum.inl ++ (E.legs s).map Sum.inr) := by
  have hp : (l.map (Sum.inl : D.L → D.L ⊕ E.L) ++ (E.legs s).map Sum.inr).Perm
      ((unionAt s D E).legs s) := by
    rw [unionAt_legs_self]
    exact List.Perm.append_right _ (hl.map _)
  refine mk_legs_congr _ (funext fun t => ?_) ..
  by_cases h : t = s
  · subst h
    refine Eq.trans ?_ (setLegs_legs_self (unionAt t D E) hp).symm
    exact (unionAt_legs_self t (D.setLegs () l) E).trans
      (congrArg (fun m => m.map Sum.inl ++ (E.legs t).map Sum.inr) (setLegs_legs_self D hl))
  · refine Eq.trans ?_ (setLegs_legs_of_ne (unionAt s D E) _ h).symm
    change (if t = s then ((D.setLegs () l).legs ()).map Sum.inl else []) ++ (E.legs t).map Sum.inr
      = (if t = s then (D.legs ()).map Sum.inl else []) ++ (E.legs t).map Sum.inr
    rw [if_neg h, if_neg h]
    rfl

/-- A leg of the first factor lies at the site of the product and nowhere else. -/
theorem inl_mem_unionAt_legs (d : D.L) (t : S) :
    (Sum.inl d : D.L ⊕ E.L) ∈ (unionAt s D E).legs t ↔ t = s := by
  constructor
  · intro h
    by_contra hts
    have h' : (Sum.inl d : D.L ⊕ E.L) ∈ (E.legs t).map Sum.inr := unionAt_legs_of_ne s D E hts ▸ h
    obtain ⟨v, -, hv⟩ := List.mem_map.mp h'
    exact Sum.inr_ne_inl hv
  · rintro rfl
    have h' : (Sum.inl d : D.L ⊕ E.L) ∈ (D.legs ()).map Sum.inl ++ (E.legs t).map Sum.inr :=
      List.mem_append_left _ (List.mem_map.mpr ⟨d, D.mem_legs_unit d, rfl⟩)
    exact (unionAt_legs_self t D E).symm ▸ h'

/-- A leg of the second factor lies in the product where it lies in that factor. -/
theorem inr_mem_unionAt_legs (v : E.L) (t : S) :
    (Sum.inr v : D.L ⊕ E.L) ∈ (unionAt s D E).legs t ↔ v ∈ E.legs t := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · split_ifs at h
      · obtain ⟨d, -, hd⟩ := List.mem_map.mp h
        exact absurd hd Sum.inl_ne_inr
      · exact absurd h List.not_mem_nil
    · obtain ⟨w, hw, hwv⟩ := List.mem_map.mp h
      exact Sum.inr_injective hwv ▸ hw
  · intro h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨v, h, rfl⟩)

/-- The vertices and legs of the first factor, among those of a product. -/
def firstPart : Set ((unionAt s D E).V ⊕ (unionAt s D E).L) :=
  Set.range (Sum.map Sum.inl Sum.inl : D.V ⊕ D.L → (D.V ⊕ E.V) ⊕ (D.L ⊕ E.L))

theorem inr_mem_firstPart (w : D.L ⊕ E.L) :
    (Sum.inr w : (unionAt s D E).V ⊕ (unionAt s D E).L) ∈ firstPart s D E ↔ ∃ d, w = Sum.inl d := by
  constructor
  · rintro ⟨c | c, hc⟩
    · exact absurd hc (by simp)
    · exact ⟨c, (Sum.inr_injective hc).symm⟩
  · rintro ⟨d, rfl⟩
    exact ⟨Sum.inr d, rfl⟩

/-- No edge leaves the first factor of a product. -/
theorem firstPart_adj (a b : (unionAt s D E).V ⊕ (unionAt s D E).L)
    (h : (unionAt s D E).graph.Adj a b) (ha : a ∈ firstPart s D E) : b ∈ firstPart s D E := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨z, rfl⟩ := (sumEquiv D.V E.V D.L E.L).surjective x
  rcases z with y | w
  · refine ⟨vertexOf (D.graph.pair y), ?_⟩
    rw [← vertexOf_sumEquiv_inl]
    exact congrArg vertexOf (unionAt_pair_inl s D E y).symm
  · exfalso
    obtain ⟨c, hc⟩ := ha
    have h2 := hc.trans (vertexOf_sumEquiv_inr (V := D.V) (L := D.L) w)
    generalize vertexOf w = u at h2
    rcases c with c | c <;> rcases u with u | u
    · exact Sum.inl_ne_inr (Sum.inl_injective h2)
    · exact Sum.inl_ne_inr h2
    · exact Sum.inr_ne_inl h2
    · exact Sum.inl_ne_inr (Sum.inr_injective h2)

end TangleDiagram

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind} (s : S)

/-- A function of lists that does not change when the first entry of a reordering of `l₀` is moved
to the end takes equal values on rotated reorderings of `l₀`. -/
theorem eq_of_isRotated {α β : Type*} (f : List α → β) (l₀ : List α)
    (h : ∀ x m, (x :: m).Perm l₀ → f (m ++ [x]) = f (x :: m)) {l l' : List α}
    (hl : l.Perm l₀) (hr : l.IsRotated l') : f l' = f l := by
  obtain ⟨n, rfl⟩ := hr
  induction n with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    rw [← List.rotate_rotate]
    have hp : (l.rotate n).Perm l₀ := (List.rotate_perm l n).trans hl
    rcases hm : l.rotate n with _ | ⟨x, m⟩
    · rw [hm] at ih
      rw [List.rotate_nil]
      exact ih
    · rw [hm] at ih hp
      rw [List.rotate_cons_succ, List.rotate_zero, h x m hp]
      exact ih

/-- In a product along a circle, the first leg of the second factor can be moved behind its
other legs. -/
theorem of_unionAt_rotate_right [Invertible (2 : k)] (D : TangleDiagram Unit) (E : TangleDiagram S)
    (hs : κ s = SiteKind.circle) (x : E.L) (m : List E.L) (hm : (x :: m).Perm (E.legs s)) :
    of k κ ((unionAt s D E).setLegs s ((D.legs ()).map Sum.inl ++ (m ++ [x]).map Sum.inr))
      = of k κ ((unionAt s D E).setLegs s ((D.legs ()).map Sum.inl ++ (x :: m).map Sum.inr)) := by
  have hperm : ((Sum.inr x : D.L ⊕ E.L) :: ((D.legs ()).map Sum.inl ++ m.map Sum.inr)).Perm
      ((unionAt s D E).legs s) := by
    rw [unionAt_legs_self]
    refine List.Perm.trans (List.perm_middle (l₁ := (D.legs ()).map Sum.inl)).symm ?_
    exact List.Perm.append_left _ (hm.map Sum.inr)
  have hr : ∀ v : D.L ⊕ E.L, v ∈ (D.legs ()).map Sum.inl ↔
      v ≠ Sum.inr x ∧ (Sum.inr v : (unionAt s D E).V ⊕ (unionAt s D E).L) ∈ firstPart s D E := by
    intro v
    refine Iff.trans ?_ (and_congr_right' (inr_mem_firstPart s D E v).symm)
    constructor
    · intro hv
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hv
      exact ⟨Sum.inl_ne_inr, d, rfl⟩
    · rintro ⟨-, d, rfl⟩
      exact List.mem_map.mpr ⟨d, D.mem_legs_unit d, rfl⟩
  have h1 := of_iso (k := k) (Iso.setLegs_rotate (κ := κ) (unionAt s D E) hs hperm)
  have h2 := of_setLegs_slide_eq (k := k) (κ := κ) (unionAt s D E) (Or.inr hs) (Sum.inr x) []
    ((D.legs ()).map Sum.inl) (m.map Sum.inr) hperm (firstPart s D E) (firstPart_adj s D E) hr
  have e1 : (D.legs ()).map Sum.inl ++ (m ++ [x]).map (Sum.inr : E.L → D.L ⊕ E.L)
      = ((D.legs ()).map Sum.inl ++ m.map Sum.inr) ++ [Sum.inr x] := by
    rw [List.map_append, List.append_assoc]
    rfl
  exact (congrArg (fun l => of k κ ((unionAt s D E).setLegs s l)) e1).trans (h1.trans h2)

/-- In a product along a circle, the first leg of the first factor can be moved behind its other
legs. -/
theorem of_unionAt_rotate_left [Invertible (2 : k)] (D : TangleDiagram Unit) (E : TangleDiagram S)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (y : D.L) (m : List D.L)
    (hm : (y :: m).Perm (D.legs ())) :
    of k κ ((unionAt s D E).setLegs s ((m ++ [y]).map Sum.inl ++ (E.legs s).map Sum.inr))
      = of k κ ((unionAt s D E).setLegs s ((y :: m).map Sum.inl ++ (E.legs s).map Sum.inr)) := by
  have hperm : ((Sum.inl y : D.L ⊕ E.L) :: (m.map Sum.inl ++ (E.legs s).map Sum.inr)).Perm
      ((unionAt s D E).legs s) := by
    rw [unionAt_legs_self]
    exact List.Perm.append_right _ (hm.map Sum.inl)
  have hnd : (y :: m).Nodup := hm.nodup_iff.mpr (D.legs_nodup ())
  have hr : ∀ v : D.L ⊕ E.L, v ∈ m.map Sum.inl ↔
      v ≠ Sum.inl y ∧ (Sum.inr v : (unionAt s D E).V ⊕ (unionAt s D E).L) ∈ firstPart s D E := by
    intro v
    refine Iff.trans ?_ (and_congr_right' (inr_mem_firstPart s D E v).symm)
    constructor
    · intro hv
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
      refine ⟨fun e => ?_, d, rfl⟩
      rw [Sum.inl_injective e] at hd
      exact (List.nodup_cons.mp hnd).1 hd
    · rintro ⟨hne, d, rfl⟩
      refine List.mem_map.mpr ⟨d, ?_, rfl⟩
      rcases List.mem_cons.mp (hm.mem_iff.mpr (D.mem_legs_unit d)) with h | h
      · exact absurd (congrArg Sum.inl h) hne
      · exact h
  have h2 := of_setLegs_slide_eq (k := k) (κ := κ) (unionAt s D E) hs (Sum.inl y) []
    (m.map Sum.inl) ((E.legs s).map Sum.inr) hperm (firstPart s D E) (firstPart_adj s D E) hr
  have e1 : (m ++ [y]).map (Sum.inl : D.L → D.L ⊕ E.L) ++ (E.legs s).map Sum.inr
      = [] ++ m.map Sum.inl ++ Sum.inl y :: (E.legs s).map Sum.inr := by
    rw [List.map_append, List.append_assoc]
    rfl
  exact (congrArg (fun l => of k κ ((unionAt s D E).setLegs s l)) e1).trans h2.symm

/-- Identified second factors give the same class of the product. -/
theorem of_unionAt_iso_right [Invertible (2 : k)] (D : TangleDiagram Unit) {E E' : TangleDiagram S}
    (h : Iso κ E E') : of k κ (unionAt s D E') = of k κ (unionAt s D E) := by
  by_cases hs : κ s = SiteKind.circle
  · obtain ⟨f, g, hg, hl⟩ := h
    have hrot : (E'.legs s).IsRotated ((E.legs s).map g) := by
      have := hl s
      rw [hs] at this
      exact this
    have hmap : ((E'.legs s).map g.symm).map g = E'.legs s := by
      rw [List.map_map]
      simp
    have hrot' : (E.legs s).IsRotated ((E'.legs s).map g.symm) := by
      have h1 := (hrot.map g.symm).symm
      rw [List.map_map] at h1
      simpa using h1
    have hperm : ((E'.legs s).map g.symm).Perm (E.legs s) := hrot'.perm.symm
    have hiso : Iso κ (unionAt s D (E.setLegs s ((E'.legs s).map g.symm))) (unionAt s D E') := by
      refine iso_unionAt_right s D f g hg (fun t => ?_) (fun _ => ?_)
      · by_cases ht : t = s
        · subst ht
          exact SiteKind.SameLegs.of_eq _
            ((congrArg (List.map g) (setLegs_legs_self E hperm)).trans hmap).symm
        · have e : (E.legs t).map g = ((E.setLegs s ((E'.legs s).map g.symm)).legs t).map g :=
            congrArg (List.map g) (setLegs_legs_of_ne E _ ht).symm
          exact e ▸ hl t
      · exact ((congrArg (List.map g) (setLegs_legs_self E hperm)).trans hmap).symm
    rw [of_iso hiso, unionAt_setLegs_right s D E hperm]
    have key := eq_of_isRotated
      (fun l => of k κ ((unionAt s D E).setLegs s ((D.legs ()).map Sum.inl ++ l.map Sum.inr)))
      (E.legs s) (fun x m hm => of_unionAt_rotate_right s D E hs x m hm) (List.Perm.refl _) hrot'
    refine key.trans ?_
    have e : (D.legs ()).map Sum.inl ++ (E.legs s).map Sum.inr = (unionAt s D E).legs s :=
      (unionAt_legs_self s D E).symm
    exact (congrArg (fun l => of k κ ((unionAt s D E).setLegs s l)) e).trans
      (congrArg (of k κ) (setLegs_self (unionAt s D E) s))
  · exact of_unionAt_iso_right_of_ne_circle s D h hs

/-- Identified closed first factors give the same class of the connected sum. -/
theorem of_unionAt_iso_left_of_circle [Invertible (2 : k)] {D D' : TangleDiagram Unit}
    (E : TangleDiagram S) (h : Iso (fun _ : Unit => SiteKind.circle) D D')
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) :
    of k κ (unionAt s D' E) = of k κ (unionAt s D E) := by
  obtain ⟨f, g, hg, hl⟩ := h
  have hrot : (D'.legs ()).IsRotated ((D.legs ()).map g) := hl ()
  have hmap : ((D'.legs ()).map g.symm).map g = D'.legs () := by
    rw [List.map_map]
    simp
  have hrot' : (D.legs ()).IsRotated ((D'.legs ()).map g.symm) := by
    have h1 := (hrot.map g.symm).symm
    rw [List.map_map] at h1
    simpa using h1
  have hperm : ((D'.legs ()).map g.symm).Perm (D.legs ()) := hrot'.perm.symm
  have hiso : Iso κ (unionAt s (D.setLegs () ((D'.legs ()).map g.symm)) E) (unionAt s D' E) := by
    refine iso_unionAt_left s E f g hg ?_
    have e : ((D.setLegs () ((D'.legs ()).map g.symm)).legs ()).map g = D'.legs () :=
      (congrArg (List.map g) (setLegs_legs_self D hperm)).trans hmap
    exact SiteKind.SameLegs.of_eq _
      (congrArg (fun l => l.map Sum.inl ++ (E.legs s).map Sum.inr) e.symm)
  rw [of_iso hiso, unionAt_setLegs_left s D E hperm]
  have key := eq_of_isRotated
    (fun l => of k κ ((unionAt s D E).setLegs s (l.map Sum.inl ++ (E.legs s).map Sum.inr)))
    (D.legs ()) (fun y m hm => of_unionAt_rotate_left s D E hs y m hm) (List.Perm.refl _) hrot'
  refine key.trans ?_
  have e : (D.legs ()).map Sum.inl ++ (E.legs s).map Sum.inr = (unionAt s D E).legs s :=
    (unionAt_legs_self s D E).symm
  exact (congrArg (fun l => of k κ ((unionAt s D E).setLegs s l)) e).trans
    (congrArg (of k κ) (setLegs_self (unionAt s D E) s))

/-- Two vanishing sums over the points of a disjoint union other than a point `q` of the second
set, whose terms agree on the first set, the second sum having no terms on the second set: the
part of the first sum over the second set vanishes. -/
theorem sum_inr_eq_zero_of_sum_eq_zero {A B M : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [AddCommMonoid M] (q : B) (X : {w : A ⊕ B // w ≠ Sum.inr q} → M)
    (p₁ p₂ : {w : A ⊕ B // w ≠ Sum.inr q} → Prop) {d₁ : DecidablePred p₁} {d₂ : DecidablePred p₂}
    (h1 : ∑ w, (if p₁ w then X w else 0) = 0) (h2 : ∑ w, (if p₂ w then X w else 0) = 0)
    (ha : ∀ a : A, p₁ ⟨Sum.inl a, Sum.inl_ne_inr⟩ ↔ p₂ ⟨Sum.inl a, Sum.inl_ne_inr⟩)
    (hb : ∀ b : {b : B // b ≠ q}, ¬ p₂ ⟨Sum.inr b.1, fun e => b.2 (Sum.inr_injective e)⟩) :
    ∑ b : {b : B // b ≠ q},
      (if p₁ ⟨Sum.inr b.1, fun e => b.2 (Sum.inr_injective e)⟩
        then X ⟨Sum.inr b.1, fun e => b.2 (Sum.inr_injective e)⟩ else 0) = 0 := by
  rw [← (subtypeSumRight A q).symm.sum_comp, Fintype.sum_sum_type] at h1 h2
  have e2 : ∑ b : {b : B // b ≠ q},
      (if p₂ ((subtypeSumRight A q).symm (Sum.inr b))
        then X ((subtypeSumRight A q).symm (Sum.inr b)) else 0) = 0 :=
    Finset.sum_eq_zero fun b _ => if_neg (hb b)
  rw [e2, add_zero] at h2
  have e1 : ∑ a : A, (if p₁ ((subtypeSumRight A q).symm (Sum.inl a))
        then X ((subtypeSumRight A q).symm (Sum.inl a)) else 0)
      = ∑ a : A, (if p₂ ((subtypeSumRight A q).symm (Sum.inl a))
        then X ((subtypeSumRight A q).symm (Sum.inl a)) else 0) :=
    Finset.sum_congr rfl fun a _ => if_congr (ha a) rfl rfl
  rw [e1, h2, zero_add] at h1
  exact h1

/-- The link relation in the second factor of a product. -/
theorem sum_of_unionAt_fuse_right [Invertible (2 : k)] (D : TangleDiagram Unit)
    (E : TangleDiagram S) {t : S} {ℓ : E.L} (ht : κ t = SiteKind.circledAsterisk)
    (hℓ : ℓ ∈ E.legs t) :
    ∑ v : {v : E.L // v ≠ ℓ},
      (if v.1 ∈ E.legs t then of k κ (unionAt s D (E.fuse v.1 ℓ v.2)) else 0) = 0 := by
  classical
  have hℓ' : (Sum.inr ℓ : D.L ⊕ E.L) ∈ (unionAt s D E).legs t :=
    (inr_mem_unionAt_legs s D E ℓ t).mpr hℓ
  have hlink := of_link (k := k) (κ := κ) (unionAt s D E) ht hℓ'
  let P : Set ((unionAt s D E).V ⊕ (unionAt s D E).L) := {y | y ∈ firstPart s D E ∧ t = s}
  have hP : ∀ a b, (unionAt s D E).graph.Adj a b → a ∈ P → b ∈ P :=
    fun a b hab ha => ⟨firstPart_adj s D E a b hab ha.1, ha.2⟩
  have hK := sum_fuse_eq_zero (k := k) (κ := κ) (unionAt s D E) (Sum.inr ℓ) P hP
  have key := sum_inr_eq_zero_of_sum_eq_zero (A := D.L) (B := E.L) ℓ
    (fun w => of k κ ((unionAt s D E).fuse w.1 (Sum.inr ℓ) w.2))
    (fun w => w.1 ∈ (unionAt s D E).legs t)
    (fun w => (Sum.inr w.1 : (unionAt s D E).V ⊕ (unionAt s D E).L) ∈ P) hlink hK
    (fun a => by
      refine (inl_mem_unionAt_legs s D E a t).trans ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      exact (inr_mem_firstPart s D E _).mpr ⟨a, rfl⟩)
    (fun b h => by
      obtain ⟨d, hd⟩ := (inr_mem_firstPart s D E _).mp h.1
      exact Sum.inr_ne_inl hd)
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
  by_cases hv : v.1 ∈ E.legs t
  · rw [if_pos hv]
    refine Eq.trans ?_ (if_pos ((inr_mem_unionAt_legs s D E v.1 t).mpr hv)).symm
    exact of_iso (iso_unionAt_fuse_right s D E v.2 _)
  · rw [if_neg hv]
    exact (if_neg (fun h => hv ((inr_mem_unionAt_legs s D E v.1 t).mp h))).symm

end TangleSpace

end Jacobi

import Canon.Lemmas.Jacobi.SupportKirchhoff
import Canon.Lemmas.Jacobi.SupportReverse
import Canon.Lemmas.Jacobi.Product
import Mathlib.Tactic.Abel

/-!
# Sliding a univalent vertex along the support of a chord diagram

Moving a univalent vertex of a chord diagram with support a 1-manifold across its neighbours on a
component changes the class by the classes of the diagrams in which the vertex is merged into the
vertices it has passed. Together with the generalised link relation this shows that a univalent
vertex can be moved across all the univalent vertices of a union of connected components of the
dashed graph, when these are its neighbours on its component and fill circles elsewhere.
-/

noncomputable section

namespace Jacobi

namespace ListedDiagram

variable {X : Type}

/-- The chord diagram with the dashed graph of `F` whose univalent vertices are placed on the
support by other lists. -/
abbrev ofLegs (F : ListedDiagram X) (legs : X → List F.L) (h1 : ∀ x, (legs x).Nodup)
    (h2 : ∀ x y, x ≠ y → (legs x).Disjoint (legs y)) (h3 : ∀ l, ∃ x, l ∈ legs x) :
    ListedDiagram X :=
  .ofNames F.names F.graph legs h1 h2 h3

theorem ofLegs_congr (F : ListedDiagram X) {legs legs' : X → List F.L}
    (e : ∀ x, legs x = legs' x) (h1 h2 h3 h1' h2' h3') :
    F.ofLegs legs h1 h2 h3 = F.ofLegs legs' h1' h2' h3' := by
  obtain rfl : legs = legs' := funext e
  rfl

theorem ofLegs_self (F : ListedDiagram X) (h1 h2 h3) : F.ofLegs F.legs h1 h2 h3 = F :=
  rfl

/-- Placing the univalent vertices by lists that agree on the intervals and are rotated on the
circles gives identified diagrams. -/
theorem iso_ofLegs {closed : X → Bool} (F : ListedDiagram X) {legs legs' : X → List F.L}
    (h1 h2 h3 h1' h2' h3')
    (h : ∀ x, if closed x then (legs' x).IsRotated (legs x) else legs' x = legs x) :
    Iso closed (F.ofLegs legs h1 h2 h3) (F.ofLegs legs' h1' h2' h3') := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun x => ?_⟩
  · have e : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl F.V) (Equiv.refl (Fin 3)))
        (Equiv.refl F.L) = Equiv.refl _ := by
      ext a; rcases a with ⟨v, i⟩ | l <;> rfl
    change F.graph = F.graph.map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl F.V) (Equiv.refl (Fin 3))) (Equiv.refl F.L))
    rw [e, Diagram.map_refl]
  · have hm : (legs x).map (Equiv.refl F.L) = legs x := by simp
    change if closed x then (legs' x).IsRotated ((legs x).map (Equiv.refl F.L))
      else legs' x = (legs x).map (Equiv.refl F.L)
    rw [hm]
    exact h x

/-- Removing a point from a list and then dropping it from the names changes nothing. -/
theorem filterMap_erase {L : Type*} [DecidableEq L] (q : L) (l : List L) :
    (l.erase q).filterMap
        (fun x => if h : x ≠ q then some (⟨x, h⟩ : {x : L // x ≠ q}) else none)
      = l.filterMap
        (fun x => if h : x ≠ q then some (⟨x, h⟩ : {x : L // x ≠ q}) else none) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = q
    · subst hb
      rw [List.erase_cons_head, List.filterMap_cons_none (dif_neg (not_not.mpr rfl))]
    · rw [List.erase_cons_tail (by simpa using hb), List.filterMap_cons_some (dif_pos hb),
        List.filterMap_cons_some (dif_pos hb), ih]

/-- A transposition fixes the lists that contain neither of its two points. -/
theorem map_swap_eq_self {L : Type*} [DecidableEq L] {p q : L} {l : List L} (hp : p ∉ l)
    (hq : q ∉ l) : l.map (Equiv.swap p q) = l := by
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun a ha => ?_
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hp (h ▸ ha)) (fun h => hq (h ▸ ha))

/-- Merging two univalent vertices of a diagram whose vertices are placed by other lists. -/
theorem fuse_ofLegs (F : ListedDiagram X) {legs : X → List F.L} (h1 h2 h3) {p q : F.L}
    (hpq : p ≠ q)
    (e : ∀ x, (legs x).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : F.L // l ≠ q}) else none)
      = (F.legs x).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : F.L // l ≠ q}) else none)) :
    (F.ofLegs legs h1 h2 h3).fuse p q hpq = F.fuse p q hpq :=
  mk_congr_legs _ _ _ e _ _ _ _ _ _

variable [DecidableEq X]

theorem mem_movedLegs (F : ListedDiagram X) (a : F.L) (t : X) {u w : List F.L}
    (h : u ++ w = (F.legs t).erase a) (v : F.L) (z : X) :
    v ∈ (if z = t then u ++ a :: w else (F.legs z).erase a)
      ↔ (v = a ∧ z = t) ∨ (v ≠ a ∧ v ∈ F.legs z) := by
  by_cases hz : z = t
  · subst hz
    rw [if_pos rfl, List.mem_append, List.mem_cons, ← (F.legs_nodup z).mem_erase_iff, ← h,
      List.mem_append]
    simp only [and_true]
    tauto
  · rw [if_neg hz, (F.legs_nodup z).mem_erase_iff]
    tauto

/-- The chord diagram in which the univalent vertex `a` is taken off its place and put on the
component `t`, after the vertices `u` and before the vertices `w`, which are the other univalent
vertices on `t`. -/
abbrev moveLeg (F : ListedDiagram X) (a : F.L) (t : X) (u w : List F.L)
    (h : u ++ w = (F.legs t).erase a) : ListedDiagram X :=
  F.ofLegs (fun z => if z = t then u ++ a :: w else (F.legs z).erase a)
    (fun z => by
      by_cases hz : z = t
      · subst hz
        rw [if_pos rfl]
        refine List.nodup_middle.mpr (List.nodup_cons.mpr ⟨?_, ?_⟩)
        · rw [h]
          exact fun ha => ((F.legs_nodup z).mem_erase_iff.mp ha).1 rfl
        · rw [h]
          exact (F.legs_nodup z).erase a
      · rw [if_neg hz]
        exact (F.legs_nodup z).erase a)
    (fun x y hxy v hx hy => by
      rcases (F.mem_movedLegs a t h v x).mp hx with ⟨hva, hxt⟩ | ⟨hva, hvx⟩ <;>
        rcases (F.mem_movedLegs a t h v y).mp hy with ⟨hva', hyt⟩ | ⟨hva', hvy⟩
      · exact hxy (hxt.trans hyt.symm)
      · exact hva' hva
      · exact hva hva'
      · exact F.legs_disjoint x y hxy hvx hvy)
    (fun v => by
      by_cases hva : v = a
      · exact ⟨t, (F.mem_movedLegs a t h v t).mpr (Or.inl ⟨hva, rfl⟩)⟩
      · obtain ⟨x, hx⟩ := F.legs_cover v
        exact ⟨x, (F.mem_movedLegs a t h v x).mpr (Or.inr ⟨hva, hx⟩)⟩)

theorem moveLeg_congr (F : ListedDiagram X) (a : F.L) (t : X) {u u' w w' : List F.L}
    (hu : u = u') (hw : w = w') (h h') : F.moveLeg a t u w h = F.moveLeg a t u' w' h' := by
  subst hu hw
  rfl

/-- Putting a univalent vertex at its own place changes nothing. -/
theorem moveLeg_eq_self (F : ListedDiagram X) {a : F.L} {s : X} {l₁ l₂ : List F.L}
    (hs : F.legs s = l₁ ++ a :: l₂) (h : l₁ ++ l₂ = (F.legs s).erase a) :
    F.moveLeg a s l₁ l₂ h = F := by
  refine (F.ofLegs_congr (fun z => ?_) _ _ _ F.legs_nodup F.legs_disjoint F.legs_cover).trans
    (F.ofLegs_self _ _ _)
  by_cases hz : z = s
  · subst hz
    rw [if_pos rfl, hs]
  · rw [if_neg hz]
    exact List.erase_of_not_mem fun ha => F.legs_disjoint z s hz ha (by rw [hs]; simp)

/-- Merging a vertex into the vertex that was moved does not depend on where it was moved. -/
theorem fuse_moveLeg (F : ListedDiagram X) (a : F.L) (t : X) (u w : List F.L)
    (h : u ++ w = (F.legs t).erase a) {v : F.L} (hva : v ≠ a) :
    (F.moveLeg a t u w h).fuse v a hva = F.fuse v a hva := by
  refine fuse_ofLegs F _ _ _ hva (fun x => ?_)
  by_cases hx : x = t
  · subst hx
    simp only [↓reduceIte]
    rw [List.filterMap_append, List.filterMap_cons_none (dif_neg (not_not.mpr rfl)),
      ← List.filterMap_append, h, filterMap_erase]
  · simp only [if_neg hx]
    rw [filterMap_erase]

/-- Exchanging the moved vertex with its left neighbour moves it one place to the left. -/
theorem permLegs_moveLeg (F : ListedDiagram X) (a : F.L) (t : X) (u w : List F.L) (v : F.L)
    (h : (u ++ [v]) ++ w = (F.legs t).erase a) (h' : u ++ v :: w = (F.legs t).erase a) :
    (F.moveLeg a t (u ++ [v]) w h).permLegs (Equiv.swap v a) = F.moveLeg a t u (v :: w) h' := by
  have hnd : ((u ++ [v]) ++ a :: w).Nodup := by
    have := (F.moveLeg a t (u ++ [v]) w h).legs_nodup t
    change (if t = t then (u ++ [v]) ++ a :: w else _).Nodup at this
    rwa [if_pos rfl] at this
  have hvt : v ∈ F.legs t := by
    have h1 : v ∈ (u ++ [v]) ++ w := by simp
    rw [h] at h1
    exact List.mem_of_mem_erase h1
  have hva : v ≠ a := fun e => by
    rw [List.append_assoc, List.singleton_append, e] at hnd
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (by simp)
  refine F.ofLegs_congr (legs := fun z => ((if z = t then (u ++ [v]) ++ a :: w
    else (F.legs z).erase a)).map (Equiv.swap v a)) (fun z => ?_) _ _ _ _ _ _
  by_cases hz : z = t
  · subst hz
    rw [if_pos rfl, if_pos rfl]
    rw [List.append_assoc, List.singleton_append] at hnd
    have hu : v ∉ u ∧ a ∉ u := by
      have := List.disjoint_of_nodup_append hnd
      exact ⟨fun hm => this hm (by simp), fun hm => this hm (by simp)⟩
    have hw : v ∉ w ∧ a ∉ w := by
      have h2 := (List.nodup_append.mp hnd).2.1
      rw [List.nodup_cons, List.nodup_cons] at h2
      exact ⟨fun hm => h2.1 (by simp [hm]), h2.2.1⟩
    rw [List.append_assoc, List.singleton_append, List.map_append, List.map_cons, List.map_cons,
      map_swap_eq_self hu.1 hu.2, map_swap_eq_self hw.1 hw.2, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  · rw [if_neg hz, if_neg hz]
    refine map_swap_eq_self (fun hm => ?_) (fun hm => ?_)
    · exact F.legs_disjoint z t hz (List.mem_of_mem_erase hm) hvt
    · exact ((F.legs_nodup z).mem_erase_iff.mp hm).1 rfl

end ListedDiagram

namespace SupportSpace

open ListedDiagram

variable {k : Type*} [CommRing k] {X : Type} [DecidableEq X] {closed : X → Bool}

/-- The class of the chord diagram in which the univalent vertex `a` is merged into the
univalent vertex `v`; zero for `v = a`. -/
def slideTerm (k : Type*) [CommRing k] (closed : X → Bool) (F : ListedDiagram X) (a v : F.L) :
    SupportSpace k closed :=
  if h : v ≠ a then of k closed (F.fuse v a h) else 0

/-- Moving a univalent vertex `a` across its left neighbour `v`. -/
theorem of_moveLeg_step (F : ListedDiagram X) (a : F.L) (t : X) (u w : List F.L) (v : F.L)
    (h : (u ++ [v]) ++ w = (F.legs t).erase a) (h' : u ++ v :: w = (F.legs t).erase a) :
    of k closed (F.moveLeg a t (u ++ [v]) w h) - of k closed (F.moveLeg a t u (v :: w) h')
      = slideTerm k closed F a v := by
  have hva : v ≠ a := by
    have h1 : v ∈ u ++ v :: w := by simp
    rw [h'] at h1
    exact ((F.legs_nodup t).mem_erase_iff.mp h1).1
  have hl : (F.moveLeg a t (u ++ [v]) w h).legs t = u ++ v :: a :: w := by
    change (if t = t then (u ++ [v]) ++ a :: w else (F.legs t).erase a) = _
    rw [if_pos rfl, List.append_assoc, List.singleton_append]
  have hstu := of_stu (k := k) (closed := closed) (F.moveLeg a t (u ++ [v]) w h) hva hl
  rw [fuse_moveLeg, permLegs_moveLeg F a t u w v h h'] at hstu
  rw [slideTerm, dif_pos hva, hstu]

/-- Moving a univalent vertex `a` across the vertices `m` to its left changes the class by the
classes of the diagrams in which `a` is merged into a vertex of `m`. -/
theorem of_moveLeg_slide (F : ListedDiagram X) (a : F.L) (t : X) (m : List F.L) :
    ∀ (u w : List F.L) (h : (u ++ m) ++ w = (F.legs t).erase a)
      (h' : u ++ (m ++ w) = (F.legs t).erase a),
      of k closed (F.moveLeg a t (u ++ m) w h) - of k closed (F.moveLeg a t u (m ++ w) h')
        = (m.map (slideTerm k closed F a)).sum := by
  induction m with
  | nil =>
    intro u w h h'
    have e : F.moveLeg a t (u ++ []) w h = F.moveLeg a t u ([] ++ w) h' :=
      F.moveLeg_congr a t (List.append_nil u) rfl h h'
    rw [e, sub_self]
    rfl
  | cons v m ih =>
    intro u w h h'
    have h1 : ((u ++ [v]) ++ m) ++ w = (F.legs t).erase a := by
      rw [← h]; simp
    have h1' : (u ++ [v]) ++ (m ++ w) = (F.legs t).erase a := by
      rw [← h]; simp
    have h2 : u ++ v :: (m ++ w) = (F.legs t).erase a := by
      rw [← h]; simp
    have e1 := ih (u ++ [v]) w h1 h1'
    have e2 := of_moveLeg_step (k := k) (closed := closed) F a t u (m ++ w) v h1' h2
    rw [F.moveLeg_congr a t (u := u ++ v :: m) (u' := (u ++ [v]) ++ m) (by simp) rfl h h1,
      F.moveLeg_congr a t (w := (v :: m) ++ w) (w' := v :: (m ++ w)) rfl rfl h' h2,
      List.map_cons, List.sum_cons, ← e1, ← e2]
    abel

/-- The classes of the diagrams in which a univalent vertex is merged into the univalent vertices
of a circle that does not carry it have sum zero. -/
theorem sum_slideTerm_legs_eq_zero (F : ListedDiagram X) (a : F.L) {t : X}
    (ht : closed t = true) (hat : a ∉ F.legs t) :
    ((F.legs t).map (slideTerm k closed F a)).sum = 0 := by
  have h : ([] ++ F.legs t) ++ [] = (F.legs t).erase a := by
    rw [List.erase_of_not_mem hat]; simp
  have h' : [] ++ (F.legs t ++ []) = (F.legs t).erase a := by
    rw [List.erase_of_not_mem hat]; simp
  rw [← of_moveLeg_slide (k := k) (closed := closed) F a t (F.legs t) [] [] h h', sub_eq_zero]
  refine of_iso (iso_ofLegs F _ _ _ _ _ _ fun x => ?_)
  by_cases hx : x = t
  · subst hx
    rw [if_pos ht, if_pos rfl, if_pos rfl]
    simp only [List.nil_append, List.append_nil]
    exact List.isRotated_append
  · rw [if_neg hx, if_neg hx]
    split_ifs
    exacts [List.IsRotated.refl _, rfl]

/-- A univalent vertex `a` can be moved across the univalent vertices `r` to its right, when
these are the univalent vertices on its component, other than `a`, of a union `P` of connected
components of the dashed graph, and the further univalent vertices of `P` fill circles. -/
theorem of_moveLeg_eq [Invertible (2 : k)] (F : ListedDiagram X) (a : F.L) (s : X)
    (l₁ r l₂ : List F.L) (hs : F.legs s = l₁ ++ a :: (r ++ l₂)) (P : Set (F.V ⊕ F.L))
    (hP : ∀ x y, F.graph.Adj x y → x ∈ P → y ∈ P) (hr : ∀ v ∈ r, Sum.inr v ∈ P)
    (hl : ∀ v ∈ l₁ ++ l₂, Sum.inr v ∉ P)
    (hother : ∀ t, t ≠ s → ∀ v ∈ F.legs t, Sum.inr v ∈ P →
      closed t = true ∧ ∀ w ∈ F.legs t, Sum.inr w ∈ P)
    (h : (l₁ ++ r) ++ l₂ = (F.legs s).erase a) :
    of k closed (F.moveLeg a s (l₁ ++ r) l₂ h) = of k closed F := by
  classical
  have h' : l₁ ++ (r ++ l₂) = (F.legs s).erase a := by
    rw [← h, List.append_assoc]
  have tel := of_moveLeg_slide (k := k) (closed := closed) F a s r l₁ l₂ h h'
  rw [F.moveLeg_eq_self hs h'] at tel
  suffices hsum : (r.map (slideTerm k closed F a)).sum = 0 by
    rw [hsum, sub_eq_zero] at tel
    exact tel
  have has : a ∈ F.legs s := by rw [hs]; simp
  have hz : slideTerm k closed F a a = 0 := dif_neg (not_not.mpr rfl)
  -- the generalised link relation, as a sum over all univalent vertices
  have hK : ∑ v : F.L, (if Sum.inr v ∈ P then slideTerm k closed F a v else 0) = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ a, hz, ite_self, zero_add]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
      (sum_fuse_eq_zero (k := k) (closed := closed) F a P hP)
    rw [slideTerm, dif_pos v.2]
  -- the sum, component by component
  choose site hsite using F.legs_cover
  have hsite' : ∀ v t, v ∈ F.legs t ↔ site v = t := fun v t =>
    ⟨fun hv => by_contra fun hne => F.legs_disjoint (site v) t hne (hsite v) hv,
      fun e => e ▸ hsite v⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image site)
    (g := site) (fun v _ => Finset.mem_image_of_mem site (Finset.mem_univ v))
    (fun v => if Sum.inr v ∈ P then slideTerm k closed F a v else 0)
  rw [hK] at hfib
  have hinner : ∀ j ∈ Finset.univ.image site,
      (∑ v ∈ Finset.univ.filter (fun v => site v = j),
        (if Sum.inr v ∈ P then slideTerm k closed F a v else 0))
        = if j = s then (r.map (slideTerm k closed F a)).sum else 0 := by
    intro j _
    have e1 : Finset.univ.filter (fun v => site v = j) = (F.legs j).toFinset := by
      ext v
      simp [hsite']
    rw [e1, List.sum_toFinset _ (F.legs_nodup j)]
    by_cases hj : j = s
    · subst hj
      rw [if_pos rfl, hs, List.map_append, List.map_cons, List.map_append, List.sum_append,
        List.sum_cons, List.sum_append, hz, ite_self, zero_add]
      have z1 : (l₁.map fun v => if Sum.inr v ∈ P then slideTerm k closed F a v else 0).sum
          = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        exact if_neg (hl v (List.mem_append_left _ hv))
      have z2 : (l₂.map fun v => if Sum.inr v ∈ P then slideTerm k closed F a v else 0).sum
          = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        exact if_neg (hl v (List.mem_append_right _ hv))
      rw [z1, z2, zero_add, add_zero]
      exact congrArg List.sum (List.map_congr_left fun v hv => if_pos (hr v hv))
    · rw [if_neg hj]
      by_cases hex : ∃ v ∈ F.legs j, Sum.inr v ∈ P
      · obtain ⟨v, hv, hvP⟩ := hex
        obtain ⟨hc, hall⟩ := hother j hj v hv hvP
        rw [List.map_congr_left fun w hw => if_pos (hall w hw)]
        exact sum_slideTerm_legs_eq_zero F a hc
          (fun haj => F.legs_disjoint j s hj haj has)
      · refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        exact if_neg fun hvP => hex ⟨v, hv, hvP⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ s, if_pos] at hfib
  · exact hfib
  · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, (hsite' a s).mp has⟩

end SupportSpace

namespace ListedDiagram

variable {X : Type} [DecidableEq X]

theorem perm_update (F : ListedDiagram X) (s : X) (l : List F.L) (x : X) :
    (Function.update F.legs s (if l.Perm (F.legs s) then l else F.legs s) x).Perm (F.legs x) := by
  by_cases hx : x = s
  · subst hx
    rw [Function.update_self]
    split_ifs with h
    · exact h
    · exact List.Perm.refl _
  · rw [Function.update_of_ne hx]

/-- The chord diagram in which the univalent vertices on the component `s` are met in the order
`l`, a reordering of the list of `F` on `s`; the dashed graph and the other components are
unchanged. A list that is no reordering changes nothing. -/
abbrev setSite (F : ListedDiagram X) (s : X) (l : List F.L) : ListedDiagram X :=
  F.ofLegs (Function.update F.legs s (if l.Perm (F.legs s) then l else F.legs s))
    (fun x => (F.perm_update s l x).nodup_iff.mpr (F.legs_nodup x))
    (fun x y hxy _ ha hb => F.legs_disjoint x y hxy ((F.perm_update s l x).mem_iff.mp ha)
      ((F.perm_update s l y).mem_iff.mp hb))
    (fun v => by
      obtain ⟨x, hx⟩ := F.legs_cover v
      exact ⟨x, (F.perm_update s l x).mem_iff.mpr hx⟩)

theorem setSite_legs_self (F : ListedDiagram X) {s : X} {l : List F.L}
    (hp : l.Perm (F.legs s)) : (F.setSite s l).legs s = l := by
  change Function.update F.legs s (if l.Perm (F.legs s) then l else F.legs s) s = l
  rw [Function.update_self, if_pos hp]

theorem setSite_legs_of_ne (F : ListedDiagram X) {s x : X} (l : List F.L) (hx : x ≠ s) :
    (F.setSite s l).legs x = F.legs x := by
  change Function.update F.legs s (if l.Perm (F.legs s) then l else F.legs s) x = F.legs x
  rw [Function.update_of_ne hx]

/-- Listing the univalent vertices of a component in their own order changes nothing. -/
theorem setSite_self (F : ListedDiagram X) (s : X) : F.setSite s (F.legs s) = F := by
  refine (F.ofLegs_congr (fun z => ?_) _ _ _ F.legs_nodup F.legs_disjoint F.legs_cover).trans
    (F.ofLegs_self _ _ _)
  rw [if_pos (List.Perm.refl _), Function.update_eq_self]

/-- Moving a univalent vertex within its component, in a diagram whose vertices on this component
were listed anew. -/
theorem moveLeg_setSite (F : ListedDiagram X) {s : X} {l u w : List F.L} {a : F.L}
    (hp₀ : l.Perm (F.legs s)) (ha : a ∈ l) (hp : (u ++ a :: w).Perm (F.legs s))
    (h : u ++ w = ((F.setSite s l).legs s).erase a) :
    (F.setSite s l).moveLeg a s u w h = F.setSite s (u ++ a :: w) := by
  refine F.ofLegs_congr (legs := fun z => if z = s then u ++ a :: w
    else ((F.setSite s l).legs z).erase a) (fun z => ?_) _ _ _ _ _ _
  by_cases hz : z = s
  · subst hz
    rw [if_pos rfl, Function.update_self, if_pos hp]
  · rw [if_neg hz, Function.update_of_ne hz, setSite_legs_of_ne F l hz]
    exact List.erase_of_not_mem fun haz =>
      F.legs_disjoint z s hz haz (hp₀.mem_iff.mp ha)

end ListedDiagram

namespace SupportSpace

open ListedDiagram

variable {k : Type*} [CommRing k] {X : Type} [DecidableEq X] {closed : X → Bool}

/-- On a circle the list of the univalent vertices may be rotated. -/
theorem of_setSite_rotate (F : ListedDiagram X) {s : X} (hs : closed s = true)
    {l l' : List F.L} (hp : l.Perm (F.legs s)) (hr : l'.IsRotated l) :
    of k closed (F.setSite s l') = of k closed (F.setSite s l) := by
  have hp' : l'.Perm (F.legs s) := hr.perm.trans hp
  refine of_iso (iso_ofLegs F (legs := Function.update F.legs s
    (if l.Perm (F.legs s) then l else F.legs s)) (legs' := Function.update F.legs s
    (if l'.Perm (F.legs s) then l' else F.legs s)) _ _ _ _ _ _ fun x => ?_)
  by_cases hx : x = s
  · subst hx
    rw [if_pos hs, Function.update_self, Function.update_self, if_pos hp, if_pos hp']
    exact hr
  · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    split_ifs
    exacts [List.IsRotated.refl _, rfl]

variable [Invertible (2 : k)]

/-- A univalent vertex `a` can be moved across the univalent vertices `r` to its right, when
these are the univalent vertices on its component, other than `a`, of a union `P` of connected
components of the dashed graph, and the further univalent vertices of `P` fill circles. -/
theorem of_setSite_slide (F : ListedDiagram X) (s : X) (a : F.L) (l₁ r l₂ : List F.L)
    (hp : (l₁ ++ a :: (r ++ l₂)).Perm (F.legs s)) (P : Set (F.V ⊕ F.L))
    (hP : ∀ x y, F.graph.Adj x y → x ∈ P → y ∈ P) (hr : ∀ v ∈ r, Sum.inr v ∈ P)
    (hl : ∀ v ∈ l₁ ++ l₂, Sum.inr v ∉ P)
    (hother : ∀ t, t ≠ s → ∀ v ∈ F.legs t, Sum.inr v ∈ P →
      closed t = true ∧ ∀ w ∈ F.legs t, Sum.inr w ∈ P) :
    of k closed (F.setSite s ((l₁ ++ r) ++ a :: l₂))
      = of k closed (F.setSite s (l₁ ++ a :: (r ++ l₂))) := by
  have hnd : (l₁ ++ a :: (r ++ l₂)).Nodup := hp.nodup_iff.mpr (F.legs_nodup s)
  have ha₁ : a ∉ l₁ := fun ha => List.disjoint_of_nodup_append hnd ha (by simp)
  have hsG : (F.setSite s (l₁ ++ a :: (r ++ l₂))).legs s = l₁ ++ a :: (r ++ l₂) :=
    F.setSite_legs_self hp
  have h : (l₁ ++ r) ++ l₂ = ((F.setSite s (l₁ ++ a :: (r ++ l₂))).legs s).erase a := by
    rw [hsG, List.erase_append_right _ ha₁, List.erase_cons_head, List.append_assoc]
  have hp' : ((l₁ ++ r) ++ a :: l₂).Perm (F.legs s) := by
    refine List.Perm.trans ?_ hp
    rw [List.append_assoc]
    exact List.Perm.append_left l₁ (List.perm_middle (l₁ := r) (l₂ := l₂) (a := a))
  have key := of_moveLeg_eq (k := k) (closed := closed) (F.setSite s (l₁ ++ a :: (r ++ l₂))) a s
    l₁ r l₂ hsG P hP hr hl
    (fun t ht v hv hvP => by
      rw [F.setSite_legs_of_ne _ ht] at hv ⊢
      exact hother t ht v hv hvP) h
  rwa [F.moveLeg_setSite hp (by simp) hp'] at key

/-- The univalent vertices `r` of a union `P` of connected components of the dashed graph, when
they stand together on their component and the further univalent vertices of `P` fill circles,
can be moved across the vertices `m` to their left. -/
theorem of_setSite_block (F : ListedDiagram X) (s : X) (r : List F.L) (P : Set (F.V ⊕ F.L))
    (hP : ∀ x y, F.graph.Adj x y → x ∈ P → y ∈ P) (hr : ∀ v ∈ r, Sum.inr v ∈ P)
    (hother : ∀ t, t ≠ s → ∀ v ∈ F.legs t, Sum.inr v ∈ P →
      closed t = true ∧ ∀ w ∈ F.legs t, Sum.inr w ∈ P) :
    ∀ m pre post : List F.L, (∀ v ∈ pre ++ (m ++ post), Sum.inr v ∉ P) →
      (pre ++ (m ++ (r ++ post))).Perm (F.legs s) →
      of k closed (F.setSite s (pre ++ (r ++ (m ++ post))))
        = of k closed (F.setSite s (pre ++ (m ++ (r ++ post)))) := by
  intro m
  induction m with
  | nil =>
    intro pre post _ _
    rfl
  | cons a m ih =>
    intro pre post hl hp
    have e1 : (pre ++ [a]) ++ (m ++ (r ++ post)) = pre ++ (a :: m ++ (r ++ post)) := by simp
    have e2 : (pre ++ [a]) ++ (r ++ (m ++ post)) = pre ++ a :: (r ++ (m ++ post)) := by simp
    have e3 : pre ++ (r ++ (a :: m ++ post)) = (pre ++ r) ++ a :: (m ++ post) := by simp
    have h1 := ih (pre ++ [a]) post (fun v hv => hl v (by simpa using hv)) (e1 ▸ hp)
    have hp2 : (pre ++ a :: (r ++ (m ++ post))).Perm (F.legs s) := by
      refine List.Perm.trans ?_ hp
      refine List.Perm.append_left pre ?_
      rw [List.cons_append]
      refine List.Perm.cons a ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right post List.perm_append_comm
    have h2 := of_setSite_slide (k := k) (closed := closed) F s a pre r (m ++ post) hp2 P hP hr
      (fun v hv => hl v (by
        rcases List.mem_append.mp hv with hv | hv
        · exact List.mem_append_left _ hv
        · exact List.mem_append_right _ (by simp [List.mem_append.mp hv]))) hother
    rw [e3, h2, ← e2, h1, e1]

/-- On a circle, behind the univalent vertices `r` of a union `P` of connected components of the
dashed graph that stand together, the list of the other univalent vertices may be rotated. -/
theorem of_setSite_rotate_after (F : ListedDiagram X) (s : X) (hs : closed s = true)
    (r l l' : List F.L) (hp : (r ++ l).Perm (F.legs s)) (hrot : l.IsRotated l')
    (P : Set (F.V ⊕ F.L)) (hP : ∀ x y, F.graph.Adj x y → x ∈ P → y ∈ P)
    (hr : ∀ v ∈ r, Sum.inr v ∈ P) (hl : ∀ v ∈ l, Sum.inr v ∉ P)
    (hother : ∀ t, t ≠ s → ∀ v ∈ F.legs t, Sum.inr v ∈ P →
      closed t = true ∧ ∀ w ∈ F.legs t, Sum.inr w ∈ P) :
    of k closed (F.setSite s (r ++ l')) = of k closed (F.setSite s (r ++ l)) := by
  obtain ⟨n, rfl⟩ := hrot
  have e0 : l.take (n % l.length) ++ l.drop (n % l.length) = l := List.take_append_drop _ _
  have hp1 : (l.take (n % l.length) ++ (r ++ l.drop (n % l.length))).Perm (F.legs s) := by
    refine List.Perm.trans ?_ hp
    rw [← List.append_assoc]
    refine (List.Perm.append_right _ List.perm_append_comm).trans ?_
    rw [List.append_assoc, e0]
  have h1 := of_setSite_rotate (k := k) (closed := closed) F hs hp1
    (l' := r ++ (l.drop (n % l.length) ++ l.take (n % l.length)))
    (by rw [← List.append_assoc]; exact List.isRotated_append)
  have h2 := of_setSite_block (k := k) (closed := closed) F s r P hP hr hother
    (l.take (n % l.length)) [] (l.drop (n % l.length))
    (fun v hv => hl v (by rw [← e0]; simpa using hv)) hp1
  rw [List.rotate_eq_drop_append_take_mod, h1]
  rw [List.nil_append, List.nil_append, e0] at h2
  exact h2.symm

/-- The univalent vertices `r` of a union `P` of connected components of the dashed graph, when
they stand at the beginning of their component and the further univalent vertices of `P` fill
circles, may be listed in a rotated order. -/
theorem of_setSite_rotate_block (F : ListedDiagram X) (s : X) (r r' post : List F.L)
    (hp : (r ++ post).Perm (F.legs s)) (hrot : r.IsRotated r') (P : Set (F.V ⊕ F.L))
    (hP : ∀ x y, F.graph.Adj x y → x ∈ P → y ∈ P) (hr : ∀ v ∈ r, Sum.inr v ∈ P)
    (hl : ∀ v ∈ post, Sum.inr v ∉ P)
    (hother : ∀ t, t ≠ s → ∀ v ∈ F.legs t, Sum.inr v ∈ P →
      closed t = true ∧ ∀ w ∈ F.legs t, Sum.inr w ∈ P) :
    of k closed (F.setSite s (r' ++ post)) = of k closed (F.setSite s (r ++ post)) := by
  refine TangleSpace.eq_of_isRotated (fun l => of k closed (F.setSite s (l ++ post))) r
    (fun x m hxm => ?_) (List.Perm.refl r) hrot
  have hp1 : ([] ++ x :: (m ++ post)).Perm (F.legs s) :=
    (List.Perm.append_right post hxm).trans hp
  have h1 := of_setSite_slide (k := k) (closed := closed) F s x [] m post hp1 P hP
    (fun v hv => hr v (hxm.mem_iff.mp (List.mem_cons_of_mem x hv))) (fun v hv => hl v hv) hother
  have e1 : (m ++ [x]) ++ post = ([] ++ m) ++ x :: post := by simp
  rw [e1, h1]
  rfl

end SupportSpace

end Jacobi

end

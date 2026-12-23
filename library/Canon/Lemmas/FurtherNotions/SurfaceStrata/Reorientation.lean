/-
The lists that present a surface differ by changes of orientation.
-/
import Canon.ChainFactorization.CellularGluing.ChainMaps
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Final
import Canon.Lemmas.FurtherTheory.Costello.StableBasis.Stabilisation
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Coordinate
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Nodal
import Canon.Lemmas.FurtherNotions.SurfaceStrata.SameItems

/-!
# Changes of orientation

If the slots of a list are renamed, its items reordered, a disc rotated or an edge reversed, the
list presents the same surfaces, and any two lists that present one surface are related in this way.

## Main results

* `FurtherNotions.SurfaceStrata.presents_iff_of_isReorientation`: lists with the same surfaces.
* `FurtherNotions.SurfaceStrata.Presents.eqvGen`: two lists of one surface.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {α β : OpenClosedBoundary L} {S : BorderedNodalSurface α β}

/-- A change of orientation of a list does not change the surfaces that it presents. -/
theorem presents_iff_of_isReorientation {l l' : {l : CellList α β // l.IsSurface}}
    (h : IsReorientation l l') : Presents S l.1 ↔ Presents S l'.1 := by
  obtain ⟨l, hl⟩ := l
  obtain ⟨l', hl'⟩ := l'
  obtain ⟨c, h⟩ := h
  obtain ⟨f, -, rfl⟩ | ⟨pre, post, x, y, rfl, -, rfl⟩ | ⟨pre, post, q, t, rfl, -, rfl⟩ |
    ⟨pre, post, a, b, rfl, -, rfl⟩ := Supplements.relation_of_isSurface hl h
  · refine ⟨fun h => h.map f, fun h => ?_⟩
    have := Presents.map h f.symm
    rwa [FurtherTheory.Costello.map_mapSlots_symm] at this
  · have h (x y) : SameItems (pre ++ x :: y :: post) (pre ++ y :: x :: post) :=
      sameItems_of_perm ((List.Perm.swap ..).append_left _)
    exact ⟨fun h' => h'.of_sameItems (h x y), fun h' => h'.of_sameItems (h y x)⟩
  · have h : (q :: t) ~r (t ++ [q]) := List.isRotated_append (l := [q])
    exact ⟨fun h' => h'.of_sameItems ((SameItem.disc h).sameItems ..), fun h' =>
      h'.of_sameItems ((SameItem.disc h.symm).sameItems ..)⟩
  · exact ⟨fun h => h.of_sameItems ((SameItem.edge a b).sameItems ..), fun h =>
      h.of_sameItems ((SameItem.edge b a).sameItems ..)⟩

variable {l l' g g' : CellList α β} {slot slot' : Special S → ℕ}
  {brane brane' : Fin S.holes → Circle → L} {i i' : Fin S.holes}

/-- The cut of an annulus has one end on the free boundary. -/
theorem IsCutEnd.unique {c c' ζ ζ'} (h : IsCutEnd S c i ζ) (h' : IsCutEnd S c' i' ζ')
    (hi : i ∉ range S.closedOut) (hi' : i' ∉ range S.closedOut)
    (hc : S.coords.point i' ∈ connectedComponent (S.coords.point i)) :
    c = c' ∧ i = i' ∧ ζ = ζ' := by
  obtain rfl := ((h.1 i').1 hc).resolve_right fun e => hi' ⟨c, e.symm⟩
  have hc' := (h.1 (S.closedOut c')).1 ((h'.1 _).2 (.inr rfl))
  obtain rfl := S.closedOut.injective (hc'.resolve_left fun e => hi ⟨_, e⟩)
  obtain ⟨-, -, Φ, hΦ, e⟩ := h
  obtain ⟨-, -, Φ', hΦ', e'⟩ := h'
  have ht (ζ : Circle) := S.coords.closedBall_subset i' (inv_mem_closedBall ζ)
  exact ⟨rfl, rfl, Circle.ext (inv_injective ((S.coords.coord i').symm.injOn (ht ζ) (ht ζ')
    (e.symm.trans ((hΦ.eqOn hΦ' (by simp [ring])).trans e'))))⟩

/-- Two descriptions of one component have the same items if the numbers of the special points and
of the ends of its own edge are matched. -/
theorem Describes.exists_pairs (h : Describes S slot brane i g)
    (h' : Describes S slot' brane' i' g')
    (hc : S.coords.point i' ∈ connectedComponent (S.coords.point i))
    (hb : ∀ i ∉ range S.closedOut, brane i = brane' i) :
    ∃ P : Multiset (ℕ × ℕ), P.map Prod.fst = .ofList (g.flatMap CellItem.ends) ∧
      P.map Prod.snd = .ofList (g'.flatMap CellItem.ends) ∧
      ∀ f : ℕ → ℕ, (∀ s, f (slot s) = slot' s) → (∀ p ∈ P, f p.1 = p.2) →
        SameItems (g.map (.mapSlots f)) g' := by
  have hi := h.notMem_closedOut
  have hi' := h'.notMem_closedOut
  have hc' : S.coords.point i ∈ connectedComponent (S.coords.point i') :=
    connectedComponent_eq hc ▸ mem_connectedComponent
  have hl (f : ℕ → ℕ) (hf : ∀ s, f (slot s) = slot' s) (w : List (Special S)) :
      (w.map (letter S slot brane)).map (Prod.map f id) = w.map (letter S slot' brane') := by
    rw [List.map_map]
    exact List.map_congr_left fun s _ =>
      Prod.ext (hf s) (congrArg some (congrFun (hb _ (S.special_not_closed s)) _))
  have hcut {c ζ k} (h : BoundsDisc S.coords k) (h' : IsCutEnd S c k ζ) : False :=
    h'.2.1 (h.2 _ ((h'.1 _).2 (.inr rfl))).symm
  have hexc {c ζ k k'} (h : IsCutEnd S c k ζ) (h' : S.IsExceptionalAnnulus k')
      (hk : S.coords.point k ∈ connectedComponent (S.coords.point k')) : False :=
    (h'.2.2 _ (connectedComponent_eq hk ▸ (h.1 _).2 (.inr rfl))).1 ⟨c, rfl⟩
  have hrim {k ζ s w} (h : IsRim S k 1 []) (h' : IsRim S k ζ (s :: w)) : False :=
    List.not_mem_nil ((h.2 s).2 ((h'.2 s).1 List.mem_cons_self))
  have he {x} {a b : ℕ} (hx : Joins (α := α) (β := β) x a b) :
      {a, b} = Multiset.ofList (x.ends ++ []) := by rw [List.append_nil, hx.coe_ends]
  cases h with
  | freeDisc h hw =>
    obtain rfl := h.2 i' hc
    cases h' with
    | freeDisc h' hw' =>
      refine ⟨0, rfl, rfl, fun f hf _ => sameItems_of_forall₂ (.cons ?_ .nil)⟩
      rw [hb _ hi]
      exact .refl _
    | disc h' hw' => exact (hrim hw hw').elim
    | annulus h' | freeAnnulus h' => exact (hcut h h').elim
    | exceptional h' hij hj => exact absurd (h.2 _ hj) hij
  | disc h hw =>
    obtain rfl := h.2 i' hc
    cases h' with
    | freeDisc h' hw' => exact (hrim hw' hw).elim
    | disc h' hw' =>
      refine ⟨0, rfl, rfl, fun f hf _ => sameItems_of_forall₂ (.cons ?_ .nil)⟩
      rw [CellItem.mapSlots, hl f hf]
      exact .disc ((hw.isRotated hw').map _)
    | annulus h' | freeAnnulus h' => exact (hcut h h').elim
    | exceptional h' hij hj => exact absurd (h.2 _ hj) hij
  | annulus h hw hs =>
    cases h' with
    | freeDisc h' | disc h' =>
      obtain rfl := h'.2 i hc'
      exact (hcut h' h).elim
    | annulus h' hw' =>
      obtain ⟨rfl, rfl, rfl⟩ := h.unique h' hi hi' hc
      refine ⟨0, rfl, rfl, fun f hf _ => sameItems_of_forall₂ (.cons ?_ .nil)⟩
      rw [CellItem.mapSlots, hl f hf, hw.eq hw']
      exact .refl _
    | freeAnnulus h' hw' hζ' =>
      obtain ⟨rfl, rfl, rfl⟩ := h.unique h' hi hi' hc
      exact absurd ⟨_, Prod.ext ((hw.2 _).1 List.mem_cons_self) hs⟩ hζ'
    | exceptional h' => exact (hexc h h' hc').elim
  | @freeAnnulus _ _ _ _ a b _ h hw hζ hx =>
    cases h' with
    | freeDisc h' | disc h' =>
      obtain rfl := h'.2 i hc'
      exact (hcut h' h).elim
    | annulus h' hw' hs' =>
      obtain ⟨rfl, rfl, rfl⟩ := h.unique h' hi hi' hc
      exact absurd ⟨_, Prod.ext ((hw'.2 _).1 List.mem_cons_self) hs'⟩ hζ
    | @freeAnnulus _ _ _ _ a' b' _ h' hw' hζ' hx' =>
      obtain ⟨rfl, rfl, rfl⟩ := h.unique h' hi hi' hc
      refine ⟨{(a, a'), (b, b')}, he hx, he hx', fun f hf hP => ?_⟩
      obtain ⟨rfl, rfl⟩ : f a = a' ∧ f b = b' := by simpa using hP
      rw [← hb _ hi]
      refine sameItems_of_forall₂
        (.cons ?_ (.cons ((hx.map f).sameItem hx') (.cons (.refl _) .nil)))
      rw [CellItem.mapSlots, List.map_cons, hl f hf, hw.eq hw']
      exact .refl _
    | exceptional h' => exact (hexc h h' hc').elim
  | @exceptional _ j a b _ h hij hj hx =>
    cases h' with
    | freeDisc h' | disc h' =>
      obtain rfl := h'.2 i hc'
      exact absurd (h'.2 _ hj) hij
    | annulus h' | freeAnnulus h' => exact (hexc h' h hc).elim
    | @exceptional _ j' a' b' _ h' hij' hj' hx' =>
      have hbj := hb j (h.2.2 j hj).1
      have hm := mem_annulus_iff h hij hj
      rw [← connectedComponent_eq hc] at hj'
      obtain rfl | rfl := (hm i').1 hc
      · obtain rfl := ((hm j').1 hj').resolve_left hij'
        refine ⟨{(a, a'), (b, b')}, he hx, he hx', fun f hf hP => ?_⟩
        obtain ⟨rfl, rfl⟩ : f a = a' ∧ f b = b' := by simpa using hP
        rw [hb _ hi, hbj]
        exact sameItems_of_forall₂ (.cons (.refl _) (.cons ((hx.map f).sameItem hx') .nil))
      · obtain rfl := ((hm j').1 hj').resolve_right hij'
        refine ⟨{(b, a'), (a, b')}, he hx.symm, he hx', fun f hf hP => ?_⟩
        obtain ⟨rfl, rfl⟩ : f b = a' ∧ f a = b' := by simpa using hP
        rw [hb _ hi, hbj]
        exact sameItems_of_forall₂ (.cons (.disc (List.isRotated_append (l := [_])))
          (.cons ((hx.map f).sameItem hx'.symm) .nil))

/-- The holes that two lists choose in the components correspond. -/
theorem Reading.exists_bijOn (R : Reading S l) (R' : Reading S l') :
    ∃ m : Fin S.holes → Fin S.holes, BijOn m R.hole R'.hole ∧
      ∀ i, S.coords.point (m i) ∈ connectedComponent (S.coords.point i) := by
  choose m hm using fun i => (R'.existsUnique_hole (S.coords.point i)).exists
  have hc (i) := connectedComponent_eq (hm i).2
  refine ⟨m, ⟨fun i _ => (hm i).1, fun i hi i' hi' e => ?_, fun i' hi' => ?_⟩, fun i => (hm i).2⟩
  · exact (R.existsUnique_hole (S.coords.point (m i))).unique
      ⟨hi, hc i ▸ mem_connectedComponent⟩ ⟨hi', e ▸ hc i' ▸ mem_connectedComponent⟩
  · obtain ⟨i, hi, -⟩ := R.existsUnique_hole (S.coords.point i')
    exact ⟨i, hi.1, (R'.existsUnique_hole (S.coords.point i')).unique
      ⟨(hm i).1, connectedComponent_eq hi.2 ▸ (hm i).2⟩ ⟨hi', mem_connectedComponent⟩⟩

/-- Finitely many numbers are exchanged for others by a permutation. -/
theorem exists_perm {P : Multiset (ℕ × ℕ)} (h : (P.map Prod.fst).Nodup)
    (h' : (P.map Prod.snd).Nodup) : ∃ f : Equiv.Perm ℕ, ∀ p ∈ P, f p.1 = p.2 := by
  induction P using Multiset.induction with
  | empty => exact ⟨1, by simp⟩
  | cons p P ih =>
    rw [Multiset.map_cons, Multiset.nodup_cons] at h h'
    obtain ⟨f, hf⟩ := ih h.2 h'.2
    refine ⟨Equiv.swap (f p.1) p.2 * f, fun q hq => ?_⟩
    obtain rfl | hq := Multiset.mem_cons.1 hq
    · simp
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hf q hq]
      · exact fun e => h.1 (Multiset.mem_map.2 ⟨q, hq, f.injective e⟩)
      · exact fun e => h'.1 (Multiset.mem_map.2 ⟨q, hq, (hf q hq).symm.trans e⟩)

/-- Two lists of one surface have the same items up to the numbers of the slots. -/
theorem Presents.exists_sameItems (h : Presents S l) (h' : Presents S l') :
    ∃ f : Equiv.Perm ℕ, SameItems (l.map (.mapSlots f)) l' := by
  obtain ⟨R⟩ := h
  obtain ⟨R'⟩ := h'
  obtain ⟨m, hm, hmc⟩ := R.exists_bijOn R'
  have hP (i) (hi : i ∈ R.hole) := (R.describes i hi).exists_pairs (R'.describes _ (hm.mapsTo hi))
    (hmc i) fun i hi => funext fun ζ => (R.after i hi ζ).unique (R'.after i hi ζ)
  choose! P h1 h2 hP using hP
  have hmap (p : ℕ × ℕ → ℕ) : (∑ i ∈ R.hole, P i + ∑ s, {(R.slot s, R'.slot s)}).map p =
      ∑ i ∈ R.hole, (P i).map p + ∑ s, {p (R.slot s, R'.slot s)} :=
    (map_add (Multiset.mapAddMonoidHom p) _ _).trans (congrArg₂ _ (map_sum ..) (map_sum ..))
  obtain ⟨f, hf⟩ := exists_perm (P := ∑ i ∈ R.hole, P i + ∑ s, {(R.slot s, R'.slot s)})
    (by
      rw [hmap, Finset.sum_congr rfl h1]
      exact R.coe_slots ▸ Multiset.coe_nodup.2 R.nodup)
    (by
      rw [hmap, (Finset.sum_congr rfl h2).trans (Finset.sum_nbij m hm.mapsTo hm.injOn hm.surjOn
        (g := fun i => .ofList ((R'.items i).flatMap CellItem.ends)) fun _ _ => rfl)]
      exact R'.coe_slots ▸ Multiset.coe_nodup.2 R'.nodup)
  have hs (s) : f (R.slot s) = R'.slot s := hf (R.slot s, R'.slot s) (Multiset.mem_add.2
    (.inr (Multiset.mem_sum.2 ⟨s, Finset.mem_univ s, Multiset.mem_singleton_self _⟩)))
  have hs' : (R.map f).slot = R'.slot := funext hs
  refine ⟨f, ?_⟩
  rw [SameItems, (R.map f).eq_sum, R'.eq_sum, hs',
    ← Finset.sum_nbij m hm.mapsTo hm.injOn hm.surjOn fun _ _ => rfl]
  exact (((rel_sum fun i hi => hP i hi f hs fun p hp => hf p (Multiset.mem_add.2
    (.inl (Multiset.mem_sum.2 ⟨i, hi, hp⟩)))).add (rel_sum fun k _ =>
      .cons ((hs' ▸ (R.map f).joins k).sameItem (R'.joins k)) .zero)).add
    (rel_sum fun o _ => .cons (.refl _) .zero)).add (rel_sum fun o _ => .cons (.refl _) .zero)

theorem SameItems.eqvGen (h : SameItems l l') (hl : Presents S l) (hs : l.IsSurface)
    (hs' : l'.IsSurface) : Relation.EqvGen IsReorientation ⟨l, hs⟩ ⟨l', hs'⟩ := by
  replace h := h.turns
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | head ht _ ih =>
    have hm := hl.of_sameItems ht.2
    have hr : IsReorientation ⟨_, hs⟩ ⟨_, hm.isSurface⟩ := ht.1
    exact .trans _ _ _ (.rel _ _ hr) (ih hm _)

/-- **Two lists of one surface** differ by changes of orientation. -/
theorem Presents.eqvGen {l l' : {l : CellList α β // l.IsSurface}} (h : Presents S l.1)
    (h' : Presents S l'.1) : Relation.EqvGen IsReorientation l l' := by
  obtain ⟨f, hf⟩ := h.exists_sameItems h'
  exact .trans _ ⟨_, (h.map f).isSurface⟩ _ (.rel _ _ ⟨1, .rename l.1 f⟩)
    (hf.eqvGen (h.map f) _ l'.2)

end FurtherNotions.SurfaceStrata

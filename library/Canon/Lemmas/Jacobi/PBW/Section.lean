import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.PBW.Potential
import Canon.Lemmas.Jacobi.PBW.FuseNatural
import Canon.Lemmas.Jacobi.PBW.FuseComm
import Canon.Lemmas.Jacobi.PBW.FuseJacobi
import Canon.Lemmas.Jacobi.LegSlide
import Canon.Lemmas.Jacobi.SymmetrizationValue
import Canon.Lemmas.Jacobi.SymmetrizationAll

/-!
# A left inverse of the symmetrization map at a site

The symmetrization map at a site `s` places the free legs of one colour of a Jacobi diagram on a
strand in all possible orders and averages. This file constructs a left inverse, following
Bar-Natan's proof of the Poincaré–Birkhoff–Witt theorem for diagrams: by induction on the number
`n` of legs on the strand, a diagram `D` with legs on the strand is sent to the diagram with free
legs plus a correction made of diagrams with fewer legs. Exchanging two neighbours on the strand
costs, by STU, the diagram in which they are merged, whose image is known by induction; these
costs have a potential on the orderings of the legs (`Jacobi.exists_isPotential`), because they
are compatible with the relations between exchanges of neighbours: AS for an exchange done twice,
STU for two exchanges far from each other, and the Jacobi identity (IHX) for the braid relation.
The correction is the value of the potential whose values on the orderings add up to zero.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {S : Type} [DecidableEq S] {M : Type*} [AddCommGroup M]

/-- The value of `G` on the diagram in which the legs at `s` are listed as `u ++ x :: y :: v` and
the neighbours `x`, `y` are merged; zero for `x = y`. -/
def fuseTerm (G : TangleDiagram S → M) (s : S) (D : TangleDiagram S) (u : List D.L) (x y : D.L)
    (v : List D.L) : M :=
  if h : x ≠ y then G ((D.setLegs s (u ++ x :: y :: v)).fuse x y h) else 0

/-- The value for two different neighbours. -/
theorem fuseTerm_of_ne (G : TangleDiagram S → M) (s : S) (D : TangleDiagram S) (u : List D.L)
    {x y : D.L} (v : List D.L) (h : x ≠ y) :
    fuseTerm G s D u x y v = G ((D.setLegs s (u ++ x :: y :: v)).fuse x y h) :=
  dif_pos h

variable (k : Type*) [Field k] [CharZero k] (κ : S → SiteKind) (s : S)

/-- The left inverse of the symmetrization map at `s` on the diagrams with at most `n` legs at
`s`: the diagram with free legs plus the normalised potential of the images of the diagrams in
which two neighbours are merged. -/
def pbwAux : ℕ → TangleDiagram S → TangleSpace k κ
  | 0, D => of k κ D
  | n + 1, D => of k κ D + potentialValue k (fuseTerm (pbwAux n) s D) (D.legs s)

/-- The left inverse of the symmetrization map at `s` on diagrams. -/
def pbwSection (D : TangleDiagram S) : TangleSpace k κ :=
  pbwAux k κ s (D.numLegs s) D

variable {k κ s}

omit [DecidableEq S] in
/-- Two different entries that follow each other in a list without repetitions. -/
theorem ne_of_perm_legs (D : TangleDiagram S) {t : S} {u v : List D.L} {x y : D.L}
    (h : (u ++ x :: y :: v).Perm (D.legs t)) : x ≠ y := by
  have hnd : (u ++ x :: y :: v).Nodup := h.nodup_iff.mpr (D.legs_nodup t)
  have h2 := (List.nodup_append.mp hnd).2.1
  rw [List.nodup_cons] at h2
  exact fun e => h2.1 (e ▸ List.mem_cons_self)

/-- Merging two neighbours of a reordering of the legs at `s` leaves one leg less at `s`. -/
theorem numLegs_setLegs_fuse (D : TangleDiagram S) {u v : List D.L} {x y : D.L}
    (h : (u ++ x :: y :: v).Perm (D.legs s)) (hxy : x ≠ y) :
    ((D.setLegs s (u ++ x :: y :: v)).fuse x y hxy).numLegs s + 1 = D.numLegs s := by
  have hy : y ∈ (D.setLegs s (u ++ x :: y :: v)).legs s := by
    rw [setLegs_legs_self D h]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [numLegs_fuse_add_one (D.setLegs s (u ++ x :: y :: v)) x y hxy hy, numLegs_setLegs]

/-- Merging two neighbours of a reordering of the legs at `s` of a diagram with at most `n`
legs at `s` leaves fewer than `n` legs at `s`. -/
theorem numLegs_setLegs_fuse_lt (D : TangleDiagram S) {u v : List D.L} {x y : D.L}
    (h : (u ++ x :: y :: v).Perm (D.legs s)) (hxy : x ≠ y) {n : ℕ} (hD : D.numLegs s ≤ n) :
    ((D.setLegs s (u ++ x :: y :: v)).fuse x y hxy).numLegs s < n :=
  (Nat.lt_of_succ_le (numLegs_setLegs_fuse D h hxy).le).trans_le hD

/-- The defining equation of the left inverse on diagrams. -/
theorem pbwSection_eq (D : TangleDiagram S) :
    pbwSection k κ s D =
      of k κ D + potentialValue k (fuseTerm (pbwSection k κ s) s D) (D.legs s) := by
  unfold pbwSection
  cases hn : D.numLegs s with
  | zero =>
    have h0 : D.legs s = [] := List.length_eq_zero_iff.mp hn
    rw [h0, potentialValue_nil, add_zero]
    rfl
  | succ m =>
    change of k κ D + potentialValue k (fuseTerm (pbwAux k κ s m) s D) (D.legs s) = _
    congr 1
    refine potentialValue_congr fun u x y v huv => ?_
    have hxy := ne_of_perm_legs D huv
    rw [fuseTerm_of_ne _ _ _ _ _ hxy, fuseTerm_of_ne _ _ _ _ _ hxy]
    have h1 := numLegs_setLegs_fuse D huv hxy
    rw [hn] at h1
    rw [Nat.succ_injective h1]

/-! ### Reordering the legs at a site: further lemmas -/

omit [DecidableEq S] in
/-- A leg other than `q` is kept when `q` is merged into another leg. -/
theorem keepLeg_of_ne (D : TangleDiagram S) {q x : D.L} (h : x ≠ q) :
    D.keepLeg q x = some ⟨x, h⟩ := by
  simp [keepLeg, h]

/-- Reordering the legs at a site twice is reordering them once. -/
theorem setLegs_setLegs (D : TangleDiagram S) {t : S} {b c : List D.L}
    (hb : b.Perm (D.legs t)) (hc : c.Perm (D.legs t)) :
    (D.setLegs t b).setLegs t c = D.setLegs t c := by
  have h1 : (D.setLegs t b).reorder t c = c :=
    (D.setLegs t b).reorder_of_perm (hc.trans ((setLegs_legs_self D hb).symm ▸ hb.symm))
  refine mk_legs_congr _ (funext fun r => ?_) ..
  by_cases hr : r = t
  · subst hr
    rw [Function.update_self, Function.update_self, h1, D.reorder_of_perm hc]
  · rw [Function.update_of_ne hr, Function.update_of_ne hr]
    exact setLegs_legs_of_ne D b hr

/-- At a site whose legs are unordered, reordering the legs gives an identified diagram. -/
theorem iso_setLegs_of_asterisk {κ : S → SiteKind} (D : TangleDiagram S) {t : S}
    (ht : κ t = SiteKind.asterisk) {l : List D.L} (hl : l.Perm (D.legs t)) :
    Iso κ D (D.setLegs t l) := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun r => ?_⟩
  · have : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L)
        = Equiv.refl _ := by
      ext y; rcases y with ⟨v, i⟩ | y <;> rfl
    change D.graph = D.graph.map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L))
    rw [this, Diagram.map_refl]
  · by_cases hr : r = t
    · subst hr
      have e1 : (D.setLegs r l).legs r = l := setLegs_legs_self D hl
      rw [ht]
      change List.Perm (α := D.L) ((D.setLegs r l).legs r) (List.map id (D.legs r))
      rw [e1, List.map_id]
      exact hl
    · have e : (D.setLegs t l).legs r = (D.legs r).map (Equiv.refl D.L) := by
        rw [setLegs_legs_of_ne D _ hr]
        exact (List.map_id _).symm
      rw [e]
      exact SiteKind.SameLegs.refl _ _

omit [DecidableEq S] in
/-- An identification of diagrams for kinds with an interval at `t` is an identification for
any kinds that agree with them away from `t`. -/
theorem iso_of_iso_interval {κ κ' : S → SiteKind} {t : S} (ht : κ' t = SiteKind.interval)
    (hκ : ∀ r, r ≠ t → κ' r = κ r) {D E : TangleDiagram S} (h : Iso κ' D E) : Iso κ D E := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine ⟨f, g, hg, fun r => ?_⟩
  by_cases hr : r = t
  · subst hr
    have h1 := hl r
    rw [ht] at h1
    exact SiteKind.SameLegs.of_eq _ h1
  · rw [← hκ r hr]
    exact hl r


omit [DecidableEq S] in
/-- Merging a leg at the site `t` into another leg leaves fewer legs at `t`. -/
theorem numLegs_fuse_lt (X : TangleDiagram S) {t : S} {n : ℕ} (p q : X.L) (hpq : p ≠ q)
    (hq : q ∈ X.legs t) (hX : X.numLegs t ≤ n) : (X.fuse p q hpq).numLegs t < n := by
  have := numLegs_fuse_add_one X p q hpq hq
  omega

omit [DecidableEq S] in
/-- The entries other than `y` of a list in which `y` follows `x`. -/
theorem filterMap_keepLeg_right (D : TangleDiagram S) {x y : D.L} (hxy : x ≠ y)
    (u v : List D.L) :
    (u ++ x :: y :: v).filterMap (D.keepLeg y) =
      u.filterMap (D.keepLeg y) ++ ⟨x, hxy⟩ :: v.filterMap (D.keepLeg y) := by
  rw [List.filterMap_append, List.filterMap_cons_some (keepLeg_of_ne D hxy),
    List.filterMap_cons_none (keepLeg_self D y)]

omit [DecidableEq S] in
/-- The entries other than `y` of a list in which `x` follows `y`. -/
theorem filterMap_keepLeg_left (D : TangleDiagram S) {x y : D.L} (hxy : x ≠ y)
    (u v : List D.L) :
    (u ++ y :: x :: v).filterMap (D.keepLeg y) =
      u.filterMap (D.keepLeg y) ++ ⟨x, hxy⟩ :: v.filterMap (D.keepLeg y) := by
  rw [List.filterMap_append, List.filterMap_cons_none (keepLeg_self D y),
    List.filterMap_cons_some (keepLeg_of_ne D hxy)]

/-- The diagram in which two legs are merged after the legs at `t` are reordered, as a
reordering of the diagram in which the two legs are merged. -/
theorem setLegs_fuse_eq (D : TangleDiagram S) {t : S} {l : List D.L} (hl : l.Perm (D.legs t))
    {x y : D.L} (hxy : x ≠ y) {m : List {l : D.L // l ≠ y}}
    (hm : l.filterMap (D.keepLeg y) = m) :
    (D.setLegs t l).fuse x y hxy = (D.fuse x y hxy).setLegs t m := by
  subst hm
  exact setLegs_fuse D t hl x y hxy

omit [DecidableEq S] in
/-- The entries other than `y` of a list with two neighbours different from `y`. -/
theorem filterMap_keepLeg_pair (D : TangleDiagram S) {y a b : D.L} (ha : a ≠ y) (hb : b ≠ y)
    (w v : List D.L) :
    (w ++ a :: b :: v).filterMap (D.keepLeg y) =
      w.filterMap (D.keepLeg y) ++ ⟨a, ha⟩ :: ⟨b, hb⟩ :: v.filterMap (D.keepLeg y) := by
  rw [List.filterMap_append, List.filterMap_cons_some (keepLeg_of_ne D ha),
    List.filterMap_cons_some (keepLeg_of_ne D hb)]

/-- An entry of a reordering of the legs at `t` is a leg at `t` of the reordered diagram. -/
theorem mem_legs_setLegs (D : TangleDiagram S) {t : S} {l : List D.L}
    (hl : l.Perm (D.legs t)) {z : D.L} (hz : z ∈ l) : z ∈ (D.setLegs t l).legs t := by
  rw [setLegs_legs_self D hl]
  exact hz

omit [DecidableEq S] in
/-- Equal diagrams have the same lists of legs. -/
theorem heq_legs {Y Z : TangleDiagram S} (e : Y = Z) : HEq Y.legs Z.legs := by
  subst e
  rfl

/-- The legs of a diagram with two legs merged and the legs at `t` reordered. -/
theorem legs_setLegs_fuse (D : TangleDiagram S) {t : S} {l : List D.L} (hl : l.Perm (D.legs t))
    {x y : D.L} (hxy : x ≠ y) {m : List {l : D.L // l ≠ y}}
    (hm : l.filterMap (D.keepLeg y) = m) :
    ((D.setLegs t l).fuse x y hxy).legs = ((D.fuse x y hxy).setLegs t m).legs :=
  eq_of_heq (heq_legs (setLegs_fuse_eq D hl hxy hm))

/-- Merging two further legs in the two descriptions of a diagram with two legs merged and the
legs at `t` reordered. -/
theorem fuse_setLegs_fuse (D : TangleDiagram S) {t : S} {l : List D.L} (hl : l.Perm (D.legs t))
    {x y : D.L} (hxy : x ≠ y) {m : List {l : D.L // l ≠ y}}
    (hm : l.filterMap (D.keepLeg y) = m) (p q : {l : D.L // l ≠ y}) (hpq : p ≠ q) :
    ((D.setLegs t l).fuse x y hxy).fuse p q hpq = ((D.fuse x y hxy).setLegs t m).fuse p q hpq := by
  refine mk_legs_congr _ (funext fun r => ?_) ..
  exact congrArg (List.filterMap _) (congrFun (legs_setLegs_fuse D hl hxy hm) r)

omit [DecidableEq S] in
/-- Identified diagrams have the same number of legs at every site. -/
private theorem numLegs_eq_of_iso {κ : S → SiteKind} {D E : TangleDiagram S} (h : Iso κ D E)
    (t : S) :
    E.numLegs t = D.numLegs t := by
  obtain ⟨f, g, -, hl⟩ := h
  have := (hl t).perm.length_eq
  rw [List.length_map] at this
  exact this

/-- From three differences and a relation between them to a relation between six terms. -/
theorem braid_arith {t₁ t₂ t₃ t₄ t₅ t₆ a b c : M} (h₁ : t₁ - t₆ = a) (h₂ : t₂ - t₅ = b)
    (h₃ : t₄ - t₃ = c) (h : a + b = c) : t₁ + t₂ + t₃ = t₄ + t₅ + t₆ := by
  subst h₁ h₂ h₃
  have e : t₁ + t₂ + t₃ = (t₁ - t₆) + (t₂ - t₅) + (t₃ + t₅ + t₆) := by abel
  rw [e, h]
  abel

/-- Merging two legs after the legs at `t` are reordered twice. -/
theorem fuse_setLegs_setLegs (D : TangleDiagram S) {t : S} {b c : List D.L}
    (hb : b.Perm (D.legs t)) (hc : c.Perm (D.legs t)) {x y : D.L} (hxy : x ≠ y) :
    ((D.setLegs t b).setLegs t c).fuse x y hxy = (D.setLegs t c).fuse x y hxy := by
  have hlegs : ((D.setLegs t b).setLegs t c).legs = (D.setLegs t c).legs :=
    eq_of_heq (heq_legs (setLegs_setLegs D hb hc))
  refine mk_legs_congr _ (funext fun r => ?_) ..
  exact congrArg (List.filterMap _) (congrFun hlegs r)

/-- Listing the legs at `t` in their own order before two legs are merged changes nothing. -/
theorem fuse_setLegs_of_eq (D : TangleDiagram S) {t : S} {l : List D.L} (hl : D.legs t = l)
    {p q : D.L} (hpq : p ≠ q) : (D.setLegs t l).fuse p q hpq = D.fuse p q hpq := by
  subst hl
  exact (setLegs_fuse_eq D (List.Perm.refl _) hpq rfl).trans (setLegs_self (D.fuse p q hpq) t)

/-! ### Functions that respect the relations on the diagrams with few legs -/

/-- The function `G` on diagrams respects, on the diagrams with fewer than `n` legs at `s`, the
identification of diagrams for the kinds `κ'` and the AS, IHX and STU relations. -/
structure RespectsBelow (κ' : S → SiteKind) (s : S) (n : ℕ) (G : TangleDiagram S → M) :
    Prop where
  /-- Identified diagrams have the same value. -/
  iso : ∀ D E : TangleDiagram S, D.numLegs s < n → Iso κ' D E → G E = G D
  /-- AS. -/
  swapSlots : ∀ (D : TangleDiagram S) (v : D.V) (i j : Fin 3), D.numLegs s < n → i ≠ j →
    G (D.swapSlots v i j) = - G D
  /-- IHX. -/
  ihx : ∀ (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), D.numLegs s < n → v ≠ w →
    G D = G (D.ihxSwap v w 1 hD (by decide)) + G (D.ihxSwap v w 2 hD (by decide))
  /-- STU. -/
  stu : ∀ (D : TangleDiagram S) (t : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
    D.numLegs s < n → (κ' t = SiteKind.interval ∨ κ' t = SiteKind.circle) →
    D.legs t = l₁ ++ p :: q :: l₂ →
    G (D.fuse p q hpq) = G D - G (D.permLegs (Equiv.swap p q))

namespace RespectsBelow

variable {κ' : S → SiteKind} {s : S} {n : ℕ} {G : TangleDiagram S → M}

/-- STU at the site `s` in terms of reorderings: exchanging two neighbours costs the diagram in
which they are merged. -/
theorem sub_swap (R : RespectsBelow κ' s n G) (hs' : κ' s = SiteKind.interval)
    (E : TangleDiagram S) (hE : E.numLegs s < n) {l l' a b : List E.L} {p q : E.L}
    (hl : l = a ++ p :: q :: b) (hl' : l' = a ++ q :: p :: b) (h : l.Perm (E.legs s))
    (hpq : p ≠ q) :
    G (E.setLegs s l) - G (E.setLegs s l') = G ((E.setLegs s l).fuse p q hpq) := by
  subst hl hl'
  have h1 := R.stu (E.setLegs s (a ++ p :: q :: b)) s a b p q hpq
    (by rw [numLegs_setLegs]; exact hE) (Or.inl hs') (setLegs_legs_self E h)
  rw [setLegs_permLegs_swap E s h] at h1
  exact h1.symm

/-- The value on the diagram with two neighbours merged changes sign when the neighbours are
exchanged first. -/
theorem fuseTerm_add_swap (R : RespectsBelow κ' s n G) (D : TangleDiagram S)
    (hD : D.numLegs s ≤ n) {u v : List D.L} {x y : D.L}
    (h : (u ++ x :: y :: v).Perm (D.legs s)) :
    fuseTerm G s D u x y v + fuseTerm G s D u y x v = 0 := by
  have hxy := ne_of_perm_legs D h
  have h' : (u ++ y :: x :: v).Perm (D.legs s) := ((List.Perm.swap x y v).append_left u).trans h
  rw [fuseTerm_of_ne _ _ _ _ _ hxy, fuseTerm_of_ne _ _ _ _ _ hxy.symm]
  have hX : (D.setLegs s (u ++ x :: y :: v)).legs s = u ++ x :: y :: v := setLegs_legs_self D h
  have e : (D.setLegs s (u ++ y :: x :: v)).fuse y x hxy.symm =
      (D.setLegs s (u ++ x :: y :: v)).fuse y x hxy.symm := by
    rw [setLegs_fuse_eq D h' hxy.symm (filterMap_keepLeg_right D hxy.symm u v),
      setLegs_fuse_eq D h hxy.symm (filterMap_keepLeg_left D hxy.symm u v)]
  have hn : (D.setLegs s (u ++ x :: y :: v)).numLegs s ≤ n := by
    rw [numLegs_setLegs]; exact hD
  have h1 := R.iso _ _
    (numLegs_fuse_lt (D.setLegs s (u ++ x :: y :: v)) x y hxy
      (mem_legs_setLegs D h (by simp)) hn)
    (iso_fuse_flip (κ := κ') (D.setLegs s (u ++ x :: y :: v)) hxy hxy.symm hX)
  have h2 := R.swapSlots ((D.setLegs s (u ++ x :: y :: v)).fuse y x hxy.symm) none 1 2
    (numLegs_fuse_lt (D.setLegs s (u ++ x :: y :: v)) y x hxy.symm
      (mem_legs_setLegs D h (by simp)) hn)
    (by decide)
  rw [e, ← h1, h2, neg_add_cancel]

/-- The values on the diagrams with two neighbours merged are compatible with the exchanges of
two pairs of neighbours far from each other. -/
theorem fuseTerm_far (R : RespectsBelow κ' s n G) (hs' : κ' s = SiteKind.interval)
    (D : TangleDiagram S) (hD : D.numLegs s ≤ n) {u w v : List D.L} {x y x' y' : D.L}
    (h : (u ++ x :: y :: (w ++ x' :: y' :: v)).Perm (D.legs s)) :
    fuseTerm G s D u x y (w ++ x' :: y' :: v) + fuseTerm G s D (u ++ y :: x :: w) x' y' v =
      fuseTerm G s D (u ++ x :: y :: w) x' y' v + fuseTerm G s D u x y (w ++ y' :: x' :: v) := by
  have hnd : (u ++ x :: y :: (w ++ x' :: y' :: v)).Nodup := h.nodup_iff.mpr (D.legs_nodup s)
  have hxy : x ≠ y := by rintro rfl; simp [List.nodup_append, List.nodup_cons] at hnd
  have hx'y' : x' ≠ y' := by rintro rfl; simp [List.nodup_append, List.nodup_cons] at hnd
  have hxx' : x ≠ x' := by rintro rfl; simp [List.nodup_append, List.nodup_cons] at hnd
  have hxy' : x ≠ y' := by rintro rfl; simp [List.nodup_append, List.nodup_cons] at hnd
  have hyx' : y ≠ x' := by rintro rfl; simp [List.nodup_append, List.nodup_cons] at hnd
  have hyy' : y ≠ y' := by rintro rfl; simp [List.nodup_append, List.nodup_cons] at hnd
  have hA : (u ++ x :: y :: w) ++ x' :: y' :: v = u ++ x :: y :: (w ++ x' :: y' :: v) := by
    simp
  have hB : (u ++ y :: x :: w) ++ x' :: y' :: v = u ++ y :: x :: (w ++ x' :: y' :: v) := by
    simp
  have h2 : (u ++ y :: x :: (w ++ x' :: y' :: v)).Perm (D.legs s) :=
    ((List.Perm.swap x y _).append_left u).trans h
  have h4 : (u ++ x :: y :: (w ++ y' :: x' :: v)).Perm (D.legs s) :=
    ((((List.Perm.swap x' y' v).append_left w).cons y).cons x |>.append_left u).trans h
  rw [fuseTerm_of_ne _ _ _ _ _ hxy, fuseTerm_of_ne _ _ _ _ _ hx'y',
    fuseTerm_of_ne _ _ _ _ _ hx'y', fuseTerm_of_ne _ _ _ _ _ hxy, hA, hB]
  have hn : (D.setLegs s (u ++ x :: y :: (w ++ x' :: y' :: v))).numLegs s ≤ n := by
    rw [numLegs_setLegs]; exact hD
  -- the first pair is merged, the second pair is exchanged
  have hm1 : (u ++ x :: y :: (w ++ x' :: y' :: v)).filterMap (D.keepLeg y) =
      (u.filterMap (D.keepLeg y) ++ ⟨x, hxy⟩ :: w.filterMap (D.keepLeg y)) ++
        ⟨x', hyx'.symm⟩ :: ⟨y', hyy'.symm⟩ :: v.filterMap (D.keepLeg y) := by
    rw [filterMap_keepLeg_right D hxy, filterMap_keepLeg_pair D hyx'.symm hyy'.symm]
    simp
  have hm4 : (u ++ x :: y :: (w ++ y' :: x' :: v)).filterMap (D.keepLeg y) =
      (u.filterMap (D.keepLeg y) ++ ⟨x, hxy⟩ :: w.filterMap (D.keepLeg y)) ++
        ⟨y', hyy'.symm⟩ :: ⟨x', hyx'.symm⟩ :: v.filterMap (D.keepLeg y) := by
    rw [filterMap_keepLeg_right D hxy, filterMap_keepLeg_pair D hyy'.symm hyx'.symm]
    simp
  have hy : y ∈ D.legs s := h.mem_iff.mp (by simp)
  have hperm1 : ((u.filterMap (D.keepLeg y) ++ ⟨x, hxy⟩ :: w.filterMap (D.keepLeg y)) ++
      ⟨x', hyx'.symm⟩ :: ⟨y', hyy'.symm⟩ :: v.filterMap (D.keepLeg y)).Perm
        ((D.fuse x y hxy).legs s) := by
    have h0 : ((u ++ x :: y :: (w ++ x' :: y' :: v)).filterMap (D.keepLeg y)).Perm
        ((D.fuse x y hxy).legs s) := h.filterMap (D.keepLeg y)
    rwa [hm1] at h0
  have hstep1 := R.sub_swap hs' (D.fuse x y hxy) (numLegs_fuse_lt D x y hxy hy hD) rfl rfl
    hperm1 (fun e => hx'y' (congrArg Subtype.val e))
  -- the second pair is merged, the first pair is exchanged
  have hm3 : (u ++ x :: y :: (w ++ x' :: y' :: v)).filterMap (D.keepLeg y') =
      u.filterMap (D.keepLeg y') ++ ⟨x, hxy'⟩ :: ⟨y, hyy'⟩ ::
        (w.filterMap (D.keepLeg y') ++ ⟨x', hx'y'⟩ :: v.filterMap (D.keepLeg y')) := by
    rw [← hA, filterMap_keepLeg_right D hx'y', filterMap_keepLeg_pair D hxy' hyy']
    simp
  have hm2 : (u ++ y :: x :: (w ++ x' :: y' :: v)).filterMap (D.keepLeg y') =
      u.filterMap (D.keepLeg y') ++ ⟨y, hyy'⟩ :: ⟨x, hxy'⟩ ::
        (w.filterMap (D.keepLeg y') ++ ⟨x', hx'y'⟩ :: v.filterMap (D.keepLeg y')) := by
    rw [← hB, filterMap_keepLeg_right D hx'y', filterMap_keepLeg_pair D hyy' hxy']
    simp
  have hy' : y' ∈ D.legs s := h.mem_iff.mp (by simp)
  have hperm3 : (u.filterMap (D.keepLeg y') ++ ⟨x, hxy'⟩ :: ⟨y, hyy'⟩ ::
      (w.filterMap (D.keepLeg y') ++ ⟨x', hx'y'⟩ :: v.filterMap (D.keepLeg y'))).Perm
        ((D.fuse x' y' hx'y').legs s) := by
    have h0 : ((u ++ x :: y :: (w ++ x' :: y' :: v)).filterMap (D.keepLeg y')).Perm
        ((D.fuse x' y' hx'y').legs s) := h.filterMap (D.keepLeg y')
    rwa [hm3] at h0
  have hstep3 := R.sub_swap hs' (D.fuse x' y' hx'y') (numLegs_fuse_lt D x' y' hx'y' hy' hD)
    rfl rfl hperm3 (fun e => hxy (congrArg Subtype.val e))
  -- the two pairs can be merged in either order
  have hq : (⟨y', hyy'.symm⟩ : {l : D.L // l ≠ y}) ∈
      ((D.setLegs s (u ++ x :: y :: (w ++ x' :: y' :: v))).fuse x y hxy).legs s := by
    rw [congrFun (legs_setLegs_fuse D h hxy hm1) s]
    exact mem_legs_setLegs _ hperm1
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hiso := R.iso _ _
    (numLegs_fuse_lt ((D.setLegs s (u ++ x :: y :: (w ++ x' :: y' :: v))).fuse x y hxy)
      ⟨x', hyx'.symm⟩ ⟨y', hyy'.symm⟩ (fun e => hx'y' (congrArg Subtype.val e)) hq
      (numLegs_fuse_lt (D.setLegs s (u ++ x :: y :: (w ++ x' :: y' :: v))) x y hxy
        (mem_legs_setLegs D h (by simp)) hn).le)
    (iso_fuse_fuse_comm κ' (D.setLegs s (u ++ x :: y :: (w ++ x' :: y' :: v)))
      hxy hx'y' hxx' hxy' hyx' hyy')
  rw [← sub_eq_sub_iff_add_eq_add, setLegs_fuse_eq D h hxy hm1, setLegs_fuse_eq D h4 hxy hm4,
    setLegs_fuse_eq D h hx'y' hm3, setLegs_fuse_eq D h2 hx'y' hm2]
  refine (hstep1.trans ?_).trans hstep3.symm
  exact ((congrArg G (fuse_setLegs_fuse D h hxy hm1 _ _ _)).symm.trans hiso.symm).trans
    (congrArg G (fuse_setLegs_fuse D h hx'y' hm3 _ _ _))

omit [DecidableEq S] in
/-- The Jacobi identity for three legs that follow each other at `s`, for a function that
respects the relations on the diagrams with fewer than `n` legs at `s` and a diagram with at
most `n + 1` legs at `s`: the function that agrees with `G` on the diagrams with fewer than `n`
legs at `s` and vanishes on the others respects the identification of diagrams, AS and IHX on
all diagrams. -/
theorem jacobi_of_respectsBelow (R : RespectsBelow κ' s n G) (X : TangleDiagram S)
    {u v : List X.L} {x y z : X.L} (hl : X.legs s = u ++ x :: y :: z :: v) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hX : X.numLegs s ≤ n + 1) :
    G ((X.fuse x y hxy).fuse ⟨x, hxy⟩ ⟨z, hyz.symm⟩ fun h => hxz (congrArg Subtype.val h))
      + G ((X.fuse x z hxz).fuse ⟨y, hyz⟩ ⟨x, hxz⟩ fun h => hxy (congrArg Subtype.val h).symm)
      = G ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ fun h => hxy (congrArg Subtype.val h)) := by
  have key := jacobi_fuse κ' (fun E => if E.numLegs s < n then G E else 0)
    (fun D E hDE => by
      rw [numLegs_eq_of_iso hDE s]
      split_ifs with h
      · exact R.iso D E h hDE
      · rfl)
    (fun D v i j hij => by
      change (if D.numLegs s < n then G (D.swapSlots v i j) else 0) = _
      split_ifs with h
      · exact R.swapSlots D v i j h hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      change (if D.numLegs s < n then G D else 0) =
        (if D.numLegs s < n then G (D.ihxSwap v w 1 hD (by decide)) else 0) +
          (if D.numLegs s < n then G (D.ihxSwap v w 2 hD (by decide)) else 0)
      split_ifs with h
      · exact R.ihx D v w hD h hvw
      · exact (add_zero _).symm)
    X hl hxy hxz hyz
  have hx : x ∈ X.legs s := by rw [hl]; simp
  have hy : y ∈ X.legs s := by rw [hl]; simp
  have hz : z ∈ X.legs s := by rw [hl]; simp
  have mem_fuse : ∀ {p q r : X.L} (hpq : p ≠ q) (hrq : r ≠ q), r ∈ X.legs s →
      (⟨r, hrq⟩ : {l : X.L // l ≠ q}) ∈ (X.fuse p q hpq).legs s := fun {p q r} hpq hrq hr =>
    List.mem_filterMap.mpr ⟨r, hr, by simp [hrq]⟩
  have h1 : ((X.fuse x y hxy).fuse ⟨x, hxy⟩ ⟨z, hyz.symm⟩
      fun h => hxz (congrArg Subtype.val h)).numLegs s < n :=
    numLegs_fuse_lt _ _ _ _ (mem_fuse hxy hyz.symm hz)
      (Nat.lt_succ_iff.mp (numLegs_fuse_lt X x y hxy hy hX))
  have h2 : ((X.fuse x z hxz).fuse ⟨y, hyz⟩ ⟨x, hxz⟩
      fun h => hxy (congrArg Subtype.val h).symm).numLegs s < n :=
    numLegs_fuse_lt _ _ _ _ (mem_fuse hxz hxz hx)
      (Nat.lt_succ_iff.mp (numLegs_fuse_lt X x z hxz hz hX))
  have h3 : ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩
      fun h => hxy (congrArg Subtype.val h)).numLegs s < n :=
    numLegs_fuse_lt _ _ _ _ (mem_fuse hyz hyz hy)
      (Nat.lt_succ_iff.mp (numLegs_fuse_lt X y z hyz hz hX))
  rwa [if_pos h1, if_pos h2, if_pos h3] at key

/-- The values on the diagrams with two neighbours merged are compatible with the two ways of
reversing three neighbours by three exchanges. -/
theorem fuseTerm_braid (R : RespectsBelow κ' s n G) (hs' : κ' s = SiteKind.interval)
    (D : TangleDiagram S) (hD : D.numLegs s ≤ n) {u v : List D.L} {x y z : D.L}
    (h : (u ++ x :: y :: z :: v).Perm (D.legs s)) :
    fuseTerm G s D u x y (z :: v) + fuseTerm G s D (u ++ [y]) x z v +
        fuseTerm G s D u y z (x :: v) =
      fuseTerm G s D (u ++ [x]) y z v + fuseTerm G s D u x z (y :: v) +
        fuseTerm G s D (u ++ [z]) x y v := by
  have hnd : (u ++ x :: y :: z :: v).Nodup := h.nodup_iff.mpr (D.legs_nodup s)
  have hxy : x ≠ y := by rintro rfl; simp [List.nodup_append, List.nodup_cons] at hnd
  have hxz : x ≠ z := by rintro rfl; simp [List.nodup_append, List.nodup_cons] at hnd
  have hyz : y ≠ z := by rintro rfl; simp [List.nodup_append, List.nodup_cons] at hnd
  have hy : y ∈ D.legs s := h.mem_iff.mp (by simp)
  have hz : z ∈ D.legs s := h.mem_iff.mp (by simp)
  -- the six orderings
  have l2 : (u ++ [y]) ++ x :: z :: v = u ++ y :: x :: z :: v := by simp
  have l4 : (u ++ [x]) ++ y :: z :: v = u ++ x :: y :: z :: v := by simp
  have l6 : (u ++ [z]) ++ x :: y :: v = u ++ z :: x :: y :: v := by simp
  have p2 : (u ++ y :: x :: z :: v).Perm (D.legs s) :=
    ((List.Perm.swap x y _).append_left u).trans h
  have p5 : (u ++ x :: z :: y :: v).Perm (D.legs s) :=
    (((List.Perm.swap y z v).cons x).append_left u).trans h
  have p3 : (u ++ y :: z :: x :: v).Perm (D.legs s) :=
    (((List.Perm.swap x z v).cons y).append_left u).trans p2
  have p6 : (u ++ z :: x :: y :: v).Perm (D.legs s) :=
    ((List.Perm.swap x z _).append_left u).trans p5
  rw [fuseTerm_of_ne _ _ _ _ _ hxy, fuseTerm_of_ne _ _ _ _ _ hxz, fuseTerm_of_ne _ _ _ _ _ hyz,
    fuseTerm_of_ne _ _ _ _ _ hyz, fuseTerm_of_ne _ _ _ _ _ hxz, fuseTerm_of_ne _ _ _ _ _ hxy,
    l2, l4, l6]
  -- the lists of the remaining legs
  have m1 : (u ++ x :: y :: z :: v).filterMap (D.keepLeg y) =
      u.filterMap (D.keepLeg y) ++ ⟨x, hxy⟩ :: ⟨z, hyz.symm⟩ :: v.filterMap (D.keepLeg y) := by
    rw [filterMap_keepLeg_right D hxy, List.filterMap_cons_some (keepLeg_of_ne D hyz.symm)]
  have m6 : (u ++ z :: x :: y :: v).filterMap (D.keepLeg y) =
      u.filterMap (D.keepLeg y) ++ ⟨z, hyz.symm⟩ :: ⟨x, hxy⟩ :: v.filterMap (D.keepLeg y) := by
    rw [List.filterMap_append, List.filterMap_cons_some (keepLeg_of_ne D hyz.symm),
      List.filterMap_cons_some (keepLeg_of_ne D hxy), List.filterMap_cons_none (keepLeg_self D y)]
  have m2 : (u ++ y :: x :: z :: v).filterMap (D.keepLeg z) =
      u.filterMap (D.keepLeg z) ++ ⟨y, hyz⟩ :: ⟨x, hxz⟩ :: v.filterMap (D.keepLeg z) := by
    rw [List.filterMap_append, List.filterMap_cons_some (keepLeg_of_ne D hyz),
      List.filterMap_cons_some (keepLeg_of_ne D hxz), List.filterMap_cons_none (keepLeg_self D z)]
  have m5 : (u ++ x :: z :: y :: v).filterMap (D.keepLeg z) =
      u.filterMap (D.keepLeg z) ++ ⟨x, hxz⟩ :: ⟨y, hyz⟩ :: v.filterMap (D.keepLeg z) := by
    rw [filterMap_keepLeg_right D hxz, List.filterMap_cons_some (keepLeg_of_ne D hyz)]
  have m4 : (u ++ x :: y :: z :: v).filterMap (D.keepLeg z) =
      u.filterMap (D.keepLeg z) ++ ⟨x, hxz⟩ :: ⟨y, hyz⟩ :: v.filterMap (D.keepLeg z) := by
    rw [List.filterMap_append, List.filterMap_cons_some (keepLeg_of_ne D hxz),
      List.filterMap_cons_some (keepLeg_of_ne D hyz), List.filterMap_cons_none (keepLeg_self D z)]
  have m3 : (u ++ y :: z :: x :: v).filterMap (D.keepLeg z) =
      u.filterMap (D.keepLeg z) ++ ⟨y, hyz⟩ :: ⟨x, hxz⟩ :: v.filterMap (D.keepLeg z) := by
    rw [filterMap_keepLeg_right D hyz, List.filterMap_cons_some (keepLeg_of_ne D hxz)]
  -- `[[x, y], z]`
  have q1 : (u.filterMap (D.keepLeg y) ++ ⟨x, hxy⟩ :: ⟨z, hyz.symm⟩ ::
      v.filterMap (D.keepLeg y)).Perm ((D.fuse x y hxy).legs s) := by
    have h0 : ((u ++ x :: y :: z :: v).filterMap (D.keepLeg y)).Perm
        ((D.fuse x y hxy).legs s) := h.filterMap (D.keepLeg y)
    rwa [m1] at h0
  have s1 := R.sub_swap hs' (D.fuse x y hxy) (numLegs_fuse_lt D x y hxy hy hD) rfl rfl q1
    (fun e => hxz (congrArg Subtype.val e))
  -- `[y, [x, z]]`
  have q2 : (u.filterMap (D.keepLeg z) ++ ⟨y, hyz⟩ :: ⟨x, hxz⟩ ::
      v.filterMap (D.keepLeg z)).Perm ((D.fuse x z hxz).legs s) := by
    have h0 : ((u ++ y :: x :: z :: v).filterMap (D.keepLeg z)).Perm
        ((D.fuse x z hxz).legs s) := p2.filterMap (D.keepLeg z)
    rwa [m2] at h0
  have q2' : (u.filterMap (D.keepLeg z) ++ ⟨x, hxz⟩ :: ⟨y, hyz⟩ ::
      v.filterMap (D.keepLeg z)).Perm ((D.fuse x z hxz).legs s) :=
    ((List.Perm.swap _ _ _).append_left _).trans q2
  have s2 := R.sub_swap hs' (D.fuse x z hxz) (numLegs_fuse_lt D x z hxz hz hD) rfl rfl q2
    (fun e => hxy (congrArg Subtype.val e).symm)
  have e2 : ((D.fuse x z hxz).setLegs s (u.filterMap (D.keepLeg z) ++ ⟨y, hyz⟩ :: ⟨x, hxz⟩ ::
        v.filterMap (D.keepLeg z))).fuse ⟨y, hyz⟩ ⟨x, hxz⟩
          (fun e => hxy (congrArg Subtype.val e).symm) =
      ((D.fuse x z hxz).setLegs s (u.filterMap (D.keepLeg z) ++ ⟨x, hxz⟩ :: ⟨y, hyz⟩ ::
        v.filterMap (D.keepLeg z))).fuse ⟨y, hyz⟩ ⟨x, hxz⟩
          (fun e => hxy (congrArg Subtype.val e).symm) :=
    (setLegs_fuse_eq (D.fuse x z hxz) q2 _
      (filterMap_keepLeg_right (D.fuse x z hxz)
        (fun e => hxy (congrArg Subtype.val e).symm) _ _)).trans
        (setLegs_fuse_eq (D.fuse x z hxz) q2' _
          (filterMap_keepLeg_left (D.fuse x z hxz)
            (fun e => hxy (congrArg Subtype.val e).symm) _ _)).symm
  -- `[x, [y, z]]`
  have q3 : (u.filterMap (D.keepLeg z) ++ ⟨x, hxz⟩ :: ⟨y, hyz⟩ ::
      v.filterMap (D.keepLeg z)).Perm ((D.fuse y z hyz).legs s) := by
    have h0 : ((u ++ x :: y :: z :: v).filterMap (D.keepLeg z)).Perm
        ((D.fuse y z hyz).legs s) := h.filterMap (D.keepLeg z)
    rwa [m4] at h0
  have s3 := R.sub_swap hs' (D.fuse y z hyz) (numLegs_fuse_lt D y z hyz hz hD) rfl rfl q3
    (fun e => hxy (congrArg Subtype.val e))
  -- the Jacobi identity
  have hX : (D.setLegs s (u ++ x :: y :: z :: v)).numLegs s ≤ n + 1 := by
    rw [numLegs_setLegs]; exact hD.trans (Nat.le_succ n)
  have jac := R.jacobi_of_respectsBelow (D.setLegs s (u ++ x :: y :: z :: v))
    (setLegs_legs_self D h) hxy hxz hyz hX
  rw [setLegs_fuse_eq D h hxy m1, setLegs_fuse_eq D p2 hxz m2, setLegs_fuse_eq D p3 hyz m3,
    setLegs_fuse_eq D h hyz m4, setLegs_fuse_eq D p5 hxz m5, setLegs_fuse_eq D p6 hxy m6]
  refine braid_arith s1 s2 s3 ?_
  have a1 := congrArg G (fuse_setLegs_fuse D h hxy m1 ⟨x, hxy⟩ ⟨z, hyz.symm⟩
    fun e => hxz (congrArg Subtype.val e))
  have a2 := congrArg G (fuse_setLegs_fuse D h hxz m4 ⟨y, hyz⟩ ⟨x, hxz⟩
    fun e => hxy (congrArg Subtype.val e).symm)
  have a3 := congrArg G (fuse_setLegs_fuse D h hyz m4 ⟨x, hxz⟩ ⟨y, hyz⟩
    fun e => hxy (congrArg Subtype.val e))
  exact (congrArg₂ (· + ·) a1.symm ((congrArg G e2).trans a2.symm)).trans (jac.trans a3)

/-- The values on the diagrams with two neighbours merged have a potential on the orderings of
the legs at `s`. -/
theorem exists_isPotential (R : RespectsBelow κ' s n G) (hs' : κ' s = SiteKind.interval)
    (D : TangleDiagram S) (hD : D.numLegs s ≤ n) :
    ∃ Φ, IsPotential (fuseTerm G s D) (D.legs s) Φ :=
  Jacobi.exists_isPotential _ _ (D.legs_nodup s)
    (fun _ _ _ _ h => R.fuseTerm_add_swap D hD h)
    (fun _ _ _ _ _ _ _ h => R.fuseTerm_far hs' D hD h)
    (fun _ _ _ _ _ h => R.fuseTerm_braid hs' D hD h)

end RespectsBelow

/-! ### The induction step -/

section step

variable {k : Type*} [Field k] [CharZero k] {κ κ' : S → SiteKind} {s : S}

/-- The left inverse on a reordering of a diagram: the diagram with free legs plus the value of
the normalised potential at the ordering. -/
theorem pbwSection_setLegs (hs : κ s = SiteKind.asterisk) (D : TangleDiagram S) {b : List D.L}
    (hb : b.Perm (D.legs s)) :
    pbwSection k κ s (D.setLegs s b) =
      of k κ D + potentialValue k (fuseTerm (pbwSection k κ s) s D) b := by
  have h2 : potentialValue k (fuseTerm (pbwSection k κ s) s (D.setLegs s b))
      ((D.setLegs s b).legs s) = potentialValue k (fuseTerm (pbwSection k κ s) s D) b := by
    have e : (D.setLegs s b).legs s = b := setLegs_legs_self D hb
    rw [e]
    refine potentialValue_congr fun u x y v huv => ?_
    have hxy := ne_of_perm_legs D (huv.trans hb)
    refine (fuseTerm_of_ne _ _ (D.setLegs s b) u v hxy).trans ?_
    refine Eq.trans ?_ (fuseTerm_of_ne _ _ D u v hxy).symm
    exact congrArg (pbwSection k κ s) (fuse_setLegs_setLegs D hb (huv.trans hb) hxy)
  rw [pbwSection_eq, h2, of_iso (iso_setLegs_of_asterisk D hs hb)]

variable {n : ℕ}

/-- The left inverse takes the same value on identified diagrams with at most `n` legs at
`s`. -/
theorem pbwSection_iso (R : RespectsBelow κ' s n (pbwSection k κ s))
    (hs' : κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (D E : TangleDiagram S) (hD : D.numLegs s ≤ n) (h : Iso κ' D E) :
    pbwSection k κ s E = pbwSection k κ s D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hE : E.legs s = (D.legs s).map g := by
    have h1 := hlegs s
    rw [hs'] at h1
    exact h1
  have hnE : E.numLegs s = D.numLegs s := numLegs_eq_of_iso ⟨f, g, hgraph, hlegs⟩ s
  rw [pbwSection_eq E, pbwSection_eq D,
    of_iso (iso_of_iso_interval hs' hκ ⟨f, g, hgraph, hlegs⟩), hE]
  congr 1
  refine potentialValue_map g ?_ fun u x y v huv => ?_
  · have h1 := R.exists_isPotential hs' E (hnE.le.trans hD)
    rwa [hE] at h1
  · have hxy := ne_of_perm_legs D huv
    have hxy' : g x ≠ g y := fun e => hxy (g.injective e)
    have hl : u.map g ++ g x :: g y :: v.map g = (u ++ x :: y :: v).map g := by simp
    have hperm : ((u ++ x :: y :: v).map g).Perm (E.legs s) := by
      rw [hE]
      exact huv.map g
    rw [fuseTerm_of_ne _ _ _ _ _ hxy', fuseTerm_of_ne _ _ _ _ _ hxy, hl]
    have hiso : Iso κ' ((D.setLegs s (u ++ x :: y :: v)).fuse x y hxy)
        ((E.setLegs s ((u ++ x :: y :: v).map g)).fuse (g x) (g y) hxy') :=
      iso_fuse_of_iso (D := D.setLegs s (u ++ x :: y :: v))
        (E := E.setLegs s ((u ++ x :: y :: v).map g)) f g hgraph (fun t => ?_) hxy
    · exact R.iso _ _ (numLegs_setLegs_fuse_lt D huv hxy hD) hiso
    · by_cases ht : t = s
      · subst ht
        refine SiteKind.SameLegs.of_eq _ ?_
        exact (setLegs_legs_self E hperm).trans
          (congrArg (List.map g) (setLegs_legs_self D huv)).symm
      · have e1 : (E.setLegs s ((u ++ x :: y :: v).map g)).legs t = E.legs t :=
          setLegs_legs_of_ne E _ ht
        have e2 : (D.setLegs s (u ++ x :: y :: v)).legs t = D.legs t :=
          setLegs_legs_of_ne D _ ht
        rw [e1]
        exact e2 ▸ hlegs t

/-- The left inverse respects AS on the diagrams with at most `n` legs at `s`. -/
theorem pbwSection_swapSlots (R : RespectsBelow κ' s n (pbwSection k κ s))
    (hs' : κ' s = SiteKind.interval) (D : TangleDiagram S) (v : D.V)
    (i j : Fin 3) (hD : D.numLegs s ≤ n) (hij : i ≠ j) :
    pbwSection k κ s (D.swapSlots v i j) = - pbwSection k κ s D := by
  have key : potentialValue k (fuseTerm (pbwSection k κ s) s (D.swapSlots v i j)) (D.legs s) =
      - potentialValue k (fuseTerm (pbwSection k κ s) s D) (D.legs s) := by
    refine potentialValue_neg (R.exists_isPotential hs' D hD) fun u x y w huv => ?_
    have hxy := ne_of_perm_legs D huv
    have e : ((D.swapSlots v i j).setLegs s (u ++ x :: y :: w)).fuse x y hxy =
        ((D.setLegs s (u ++ x :: y :: w)).fuse x y hxy).swapSlots (some v) i j :=
      fuse_swapSlots (D.setLegs s (u ++ x :: y :: w)) v i j hxy
    refine (fuseTerm_of_ne _ _ (D.swapSlots v i j) u w hxy).trans ?_
    refine Eq.trans ?_ (congrArg Neg.neg (fuseTerm_of_ne _ _ D u w hxy)).symm
    refine (congrArg (pbwSection k κ s) e).trans ?_
    exact R.swapSlots ((D.setLegs s (u ++ x :: y :: w)).fuse x y hxy) (some v) i j
      (numLegs_setLegs_fuse_lt D huv hxy hD) hij
  rw [pbwSection_eq, pbwSection_eq D, neg_add, ← of_swapSlots D v hij]
  exact congrArg (of k κ (D.swapSlots v i j) + ·) key

/-- The left inverse respects IHX on the diagrams with at most `n` legs at `s`. -/
theorem pbwSection_ihx (R : RespectsBelow κ' s n (pbwSection k κ s))
    (hs' : κ' s = SiteKind.interval) (D : TangleDiagram S) (v w : D.V)
    (hvw' : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hD : D.numLegs s ≤ n)
    (hvw : v ≠ w) :
    pbwSection k κ s D = pbwSection k κ s (D.ihxSwap v w 1 hvw' (by decide)) +
      pbwSection k κ s (D.ihxSwap v w 2 hvw' (by decide)) := by
  have key : potentialValue k (fuseTerm (pbwSection k κ s) s D) (D.legs s) =
      potentialValue k (fuseTerm (pbwSection k κ s) s (D.ihxSwap v w 1 hvw' (by decide)))
          (D.legs s) +
        potentialValue k (fuseTerm (pbwSection k κ s) s (D.ihxSwap v w 2 hvw' (by decide)))
          (D.legs s) := by
    refine potentialValue_add
      (R.exists_isPotential hs' (D.ihxSwap v w 1 hvw' (by decide)) hD)
      (R.exists_isPotential hs' (D.ihxSwap v w 2 hvw' (by decide)) hD) fun u x y l huv => ?_
    have hxy := ne_of_perm_legs D huv
    have hF : ((D.setLegs s (u ++ x :: y :: l)).fuse x y hxy).graph.pair (Sum.inl (some v, 0)) =
        Sum.inl (some w, 0) := by
      have h0 := fuse_pair_emb (D.setLegs s (u ++ x :: y :: l)) hxy (Sum.inl (v, 0))
      have h1 : (D.setLegs s (u ++ x :: y :: l)).graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) :=
        hvw'
      rw [h1] at h0
      exact h0
    have e1 : ((D.ihxSwap v w 1 hvw' (by decide)).setLegs s (u ++ x :: y :: l)).fuse x y hxy =
        ((D.setLegs s (u ++ x :: y :: l)).fuse x y hxy).ihxSwap (some v) (some w) 1 hF
          (by decide) :=
      fuse_ihxSwap (D.setLegs s (u ++ x :: y :: l)) v w 1 hvw' (by decide) hxy hF
    have e2 : ((D.ihxSwap v w 2 hvw' (by decide)).setLegs s (u ++ x :: y :: l)).fuse x y hxy =
        ((D.setLegs s (u ++ x :: y :: l)).fuse x y hxy).ihxSwap (some v) (some w) 2 hF
          (by decide) :=
      fuse_ihxSwap (D.setLegs s (u ++ x :: y :: l)) v w 2 hvw' (by decide) hxy hF
    refine (fuseTerm_of_ne _ _ D u l hxy).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      ((fuseTerm_of_ne _ _ (D.ihxSwap v w 1 hvw' (by decide)) u l hxy).trans
        (congrArg (pbwSection k κ s) e1))
      ((fuseTerm_of_ne _ _ (D.ihxSwap v w 2 hvw' (by decide)) u l hxy).trans
        (congrArg (pbwSection k κ s) e2))).symm
    exact R.ihx ((D.setLegs s (u ++ x :: y :: l)).fuse x y hxy) (some v) (some w) hF
      (numLegs_setLegs_fuse_lt D huv hxy hD) (fun e => hvw (Option.some.inj e))
  rw [pbwSection_eq D, pbwSection_eq (D.ihxSwap v w 1 hvw' (by decide)),
    pbwSection_eq (D.ihxSwap v w 2 hvw' (by decide)), of_ihx D hvw' hvw, add_add_add_comm]
  exact congrArg (_ + ·) key

/-- The left inverse respects STU at the site `s` on the diagrams with at most `n` legs at
`s`. -/
theorem pbwSection_stu_self (R : RespectsBelow κ' s n (pbwSection k κ s))
    (hs : κ s = SiteKind.asterisk) (hs' : κ' s = SiteKind.interval)
    (D : TangleDiagram S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q) (hD : D.numLegs s ≤ n)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    pbwSection k κ s (D.fuse p q hpq) =
      pbwSection k κ s D - pbwSection k κ s (D.permLegs (Equiv.swap p q)) := by
  have hperm : (l₁ ++ p :: q :: l₂).Perm (D.legs s) := hl ▸ List.Perm.refl _
  have hperm' : (l₁ ++ q :: p :: l₂).Perm (D.legs s) :=
    ((List.Perm.swap p q l₂).append_left l₁).trans hperm
  have e0 : D.setLegs s (l₁ ++ p :: q :: l₂) = D := by
    rw [← hl]
    exact setLegs_self D s
  have e' : D.permLegs (Equiv.swap p q) = D.setLegs s (l₁ ++ q :: p :: l₂) := by
    have h0 := setLegs_permLegs_swap D s hperm
    have h1 : (D.setLegs s (l₁ ++ p :: q :: l₂)).permLegs (Equiv.swap p q) =
        D.permLegs (Equiv.swap p q) := by
      have hlegs : (D.setLegs s (l₁ ++ p :: q :: l₂)).legs = D.legs := eq_of_heq (heq_legs e0)
      refine mk_legs_congr _ (funext fun r => ?_) ..
      exact congrArg (List.map _) (congrFun hlegs r)
    exact h1.symm.trans h0
  have h1 := pbwSection_setLegs (k := k) hs D hperm
  rw [e0] at h1
  have h2 := pbwSection_setLegs (k := k) hs D hperm'
  rw [e', h1, h2, add_sub_add_left_eq_sub,
    potentialValue_sub_swap (R.exists_isPotential hs' D hD) hperm, fuseTerm_of_ne _ _ _ _ _ hpq,
    fuse_setLegs_of_eq D hl hpq]

/-- Exchanging two neighbours in the list of the legs at a site, as a reordering. -/
theorem permLegs_swap_eq_setLegs (D : TangleDiagram S) {t : S} {a b : List D.L} {p q : D.L}
    (h : D.legs t = a ++ p :: q :: b) :
    D.permLegs (Equiv.swap p q) = D.setLegs t (a ++ q :: p :: b) := by
  have hperm : (a ++ p :: q :: b).Perm (D.legs t) := h ▸ List.Perm.refl _
  refine Eq.trans ?_ (setLegs_permLegs_swap D t hperm)
  have e0 : (D.setLegs t (a ++ p :: q :: b)).legs = D.legs := by
    funext r
    by_cases hr : r = t
    · subst hr
      exact (setLegs_legs_self D hperm).trans h.symm
    · exact setLegs_legs_of_ne D _ hr
  refine mk_legs_congr _ (funext fun r => ?_) ..
  exact congrArg (List.map (Equiv.swap p q)) (congrFun e0 r).symm

/-- Merging two legs after the legs at two different sites are reordered, in either order. -/
theorem fuse_setLegs_comm (D : TangleDiagram S) {s t : S} (hst : s ≠ t) (a b : List D.L)
    (x y : D.L) (hxy : x ≠ y) :
    ((D.setLegs t b).setLegs s a).fuse x y hxy = ((D.setLegs s a).setLegs t b).fuse x y hxy := by
  have e : ((D.setLegs t b).setLegs s a).legs = ((D.setLegs s a).setLegs t b).legs :=
    eq_of_heq (heq_legs (setLegs_comm D hst a b))
  refine mk_legs_congr _ (funext fun r => ?_) ..
  exact congrArg (List.filterMap _) (congrFun e r)

omit [CharZero k] in
/-- The left inverse on a diagram in which two neighbours at another component `t` of the
skeleton and then two neighbours `x`, `y` at `s` are merged: by STU at `t` on the diagram in
which only `x` and `y` are merged, it is the difference of the values on the diagrams in which
`x` and `y` are merged before and after the two neighbours at `t` are exchanged. -/
theorem pbwSection_fuse_fuse_other (R : RespectsBelow κ' s n (pbwSection k κ s))
    (D : TangleDiagram S) (t : S) (hts : t ≠ s) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hD : D.numLegs s ≤ n) (ht : κ' t = SiteKind.interval ∨ κ' t = SiteKind.circle)
    (hl : D.legs t = l₁ ++ p :: q :: l₂) {u v : List D.L} {x y : D.L}
    (huv : (u ++ x :: y :: v).Perm (D.legs s)) (hxq : x ≠ q) (hyq : y ≠ q)
    {m : List {l : D.L // l ≠ q}}
    (hm : (u ++ x :: y :: v).filterMap (D.keepLeg q) = m)
    (hne : (⟨x, hxq⟩ : {l : D.L // l ≠ q}) ≠ ⟨y, hyq⟩) :
    pbwSection k κ s (((D.fuse p q hpq).setLegs s m).fuse ⟨x, hxq⟩ ⟨y, hyq⟩ hne) =
      fuseTerm (pbwSection k κ s) s D u x y v -
        fuseTerm (pbwSection k κ s) s (D.setLegs t (l₁ ++ q :: p :: l₂)) u x y v := by
  have hxy : x ≠ y := ne_of_perm_legs D huv
  have hp : p ∈ D.legs t := by rw [hl]; simp
  have hq : q ∈ D.legs t := by rw [hl]; simp
  have hx : x ∈ D.legs s := huv.mem_iff.mp (by simp)
  have hy : y ∈ D.legs s := huv.mem_iff.mp (by simp)
  have hxp : x ≠ p := fun e => D.legs_disjoint t s hts hp (e ▸ hx)
  have hyp : y ≠ p := fun e => D.legs_disjoint t s hts hp (e ▸ hy)
  have hqs : q ∉ D.legs s := fun h => D.legs_disjoint t s hts hq h
  have hperm : (l₁ ++ p :: q :: l₂).Perm (D.legs t) := hl ▸ List.Perm.refl _
  have hperm' : (l₁ ++ q :: p :: l₂).Perm (D.legs t) :=
    ((List.Perm.swap p q l₂).append_left l₁).trans hperm
  -- the diagram `X` with the legs at `s` reordered, and `H`, in which `x` and `y` are merged
  have hXt : (D.setLegs s (u ++ x :: y :: v)).legs t = l₁ ++ p :: q :: l₂ :=
    (setLegs_legs_of_ne D _ hts).trans hl
  have hXs : (D.setLegs s (u ++ x :: y :: v)).legs s = u ++ x :: y :: v :=
    setLegs_legs_self D huv
  have hXn : (D.setLegs s (u ++ x :: y :: v)).numLegs s ≤ n := by
    rw [numLegs_setLegs]; exact hD
  have hHn : ((D.setLegs s (u ++ x :: y :: v)).fuse x y hxy).numLegs s < n :=
    numLegs_fuse_lt (D.setLegs s (u ++ x :: y :: v)) x y hxy
      (mem_legs_setLegs D huv (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      hXn
  have hHt : ((D.setLegs s (u ++ x :: y :: v)).fuse x y hxy).legs t =
      l₁.filterMap ((D.setLegs s (u ++ x :: y :: v)).keepLeg y) ++
        ⟨p, hyp.symm⟩ :: ⟨q, hyq.symm⟩ ::
          l₂.filterMap ((D.setLegs s (u ++ x :: y :: v)).keepLeg y) := by
    change List.filterMap ((D.setLegs s (u ++ x :: y :: v)).keepLeg y)
      ((D.setLegs s (u ++ x :: y :: v)).legs t) = _
    rw [hXt]
    exact filterMap_keepLeg_pair (D.setLegs s (u ++ x :: y :: v)) hyp.symm hyq.symm l₁ l₂
  have hpq' : (⟨p, hyp.symm⟩ : {l : D.L // l ≠ y}) ≠ ⟨q, hyq.symm⟩ :=
    fun e => hpq (congrArg Subtype.val e)
  have hstu := R.stu ((D.setLegs s (u ++ x :: y :: v)).fuse x y hxy) t _ _
    ⟨p, hyp.symm⟩ ⟨q, hyq.symm⟩ hpq' hHn ht hHt
  -- merging `p` and `q` changes nothing at `s`
  have hqH : (⟨q, hyq.symm⟩ : {l : D.L // l ≠ y}) ∉
      ((D.setLegs s (u ++ x :: y :: v)).fuse x y hxy).legs s := by
    intro h
    obtain ⟨z, hz, hzq⟩ := List.mem_filterMap.mp h
    rw [hXs] at hz
    have hzq' : z = q := by
      by_cases hzy : z ≠ y
      · exact congrArg Subtype.val (Option.some.inj
          ((keepLeg_of_ne (D.setLegs s (u ++ x :: y :: v)) hzy).symm.trans hzq))
      · have h0 : (D.setLegs s (u ++ x :: y :: v)).keepLeg y z = none :=
          not_not.mp hzy ▸ keepLeg_self (D.setLegs s (u ++ x :: y :: v)) y
        exact absurd (h0.symm.trans hzq) (Option.some_ne_none _).symm
    exact hqs (huv.mem_iff.mp (hzq' ▸ hz))
  have hHn' : (((D.setLegs s (u ++ x :: y :: v)).fuse x y hxy).fuse
      ⟨p, hyp.symm⟩ ⟨q, hyq.symm⟩ hpq').numLegs s < n := lt_of_eq_of_lt
      (numLegs_fuse_of_notMem ((D.setLegs s (u ++ x :: y :: v)).fuse x y hxy) hpq' hqH) hHn
  have a1 := congrArg (pbwSection k κ s)
    (fuse_setLegs_fuse D huv hpq hm ⟨x, hxq⟩ ⟨y, hyq⟩ hne)
  have a2 := R.iso _ _ hHn'
    (iso_fuse_fuse_comm κ' (D.setLegs s (u ++ x :: y :: v)) hxy hpq hxp hxq hyp hyq)
  have a3 := fuseTerm_of_ne (pbwSection k κ s) s D u v hxy
  have a4 := fuseTerm_of_ne (pbwSection k κ s) s (D.setLegs t (l₁ ++ q :: p :: l₂)) u v hxy
  have a5 := congrArg (pbwSection k κ s)
    (fuse_setLegs_comm D hts.symm (u ++ x :: y :: v) (l₁ ++ q :: p :: l₂) x y hxy)
  have hpermX : (l₁ ++ q :: p :: l₂).Perm ((D.setLegs s (u ++ x :: y :: v)).legs t) := by
    rw [setLegs_legs_of_ne D _ hts]
    exact hperm'
  have a6 := congrArg (pbwSection k κ s)
    (setLegs_fuse_eq (D.setLegs s (u ++ x :: y :: v)) hpermX hxy
      (filterMap_keepLeg_pair (D.setLegs s (u ++ x :: y :: v)) hyq.symm hyp.symm l₁ l₂))
  have a7 := congrArg (pbwSection k κ s) (permLegs_swap_eq_setLegs _ hHt)
  exact a1.symm.trans (a2.trans (hstu.trans
    (congrArg₂ (· - ·) a3.symm (a4.trans (a5.trans (a6.trans a7.symm))).symm)))

/-- The left inverse respects STU at the other components of the skeleton on the diagrams with
at most `n` legs at `s`. -/
theorem pbwSection_stu_other (R : RespectsBelow κ' s n (pbwSection k κ s))
    (hs' : κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (D : TangleDiagram S) (t : S) (hts : t ≠ s) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hD : D.numLegs s ≤ n) (ht : κ' t = SiteKind.interval ∨ κ' t = SiteKind.circle)
    (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    pbwSection k κ s (D.fuse p q hpq) =
      pbwSection k κ s D - pbwSection k κ s (D.permLegs (Equiv.swap p q)) := by
  have hq : q ∈ D.legs t := by rw [hl]; simp
  have hqs : q ∉ D.legs s := fun h => D.legs_disjoint t s hts hq h
  have hκt : κ t = SiteKind.interval ∨ κ t = SiteKind.circle := hκ t hts ▸ ht
  have hof := of_stu (k := k) (κ := κ) D hpq hκt hl
  rw [permLegs_swap_eq_setLegs D hl] at hof ⊢
  -- the legs at `s` of the three diagrams
  obtain ⟨j, hj, hjmap⟩ : ∃ j : D.L → {l : D.L // l ≠ q}, (∀ x (h : x ≠ q), j x = ⟨x, h⟩) ∧
      ∀ l : List D.L, q ∉ l → l.filterMap (D.keepLeg q) = l.map j :=
    ⟨fun x => if h : x ≠ q then ⟨x, h⟩ else ⟨p, hpq⟩, fun x h => dif_pos h,
      fun l hl => filterMap_keepLeg_eq_map D hpq hl⟩
  have hFs : (D.fuse p q hpq).legs s = (D.legs s).map j := hjmap _ hqs
  have hD's : (D.setLegs t (l₁ ++ q :: p :: l₂)).legs s = D.legs s :=
    setLegs_legs_of_ne D _ hts.symm
  have h1 := R.exists_isPotential hs' (D.fuse p q hpq)
    ((numLegs_fuse_of_notMem D hpq hqs).le.trans hD)
  have h2 := R.exists_isPotential hs' D hD
  have h3 := R.exists_isPotential hs' (D.setLegs t (l₁ ++ q :: p :: l₂))
    ((numLegs_setLegs D t s _).le.trans hD)
  have hpot : potentialValue k (fuseTerm (pbwSection k κ s) s (D.fuse p q hpq))
        ((D.fuse p q hpq).legs s) =
      potentialValue k (fuseTerm (pbwSection k κ s) s D) (D.legs s) -
        potentialValue k (fuseTerm (pbwSection k κ s) s (D.setLegs t (l₁ ++ q :: p :: l₂)))
          ((D.setLegs t (l₁ ++ q :: p :: l₂)).legs s) := by
    rw [hD's] at h3 ⊢
    rw [hFs] at h1 ⊢
    refine Eq.trans ?_ (potentialValue_sub h2 h3 fun _ _ _ _ _ => rfl)
    refine potentialValue_map j h1 fun u x y v huv => ?_
    have hxy := ne_of_perm_legs D huv
    have hxq : x ≠ q := fun e => hqs (huv.mem_iff.mp (e ▸ by simp))
    have hyq : y ≠ q := fun e => hqs (huv.mem_iff.mp (e ▸ by simp))
    have hne : (⟨x, hxq⟩ : {l : D.L // l ≠ q}) ≠ ⟨y, hyq⟩ :=
      fun e => hxy (congrArg Subtype.val e)
    have hm : (u ++ x :: y :: v).filterMap (D.keepLeg q) =
        u.map j ++ ⟨x, hxq⟩ :: ⟨y, hyq⟩ :: v.map j := by
      rw [hjmap _ fun h => hqs (huv.mem_iff.mp h), List.map_append, List.map_cons, List.map_cons,
        hj x hxq, hj y hyq]
    rw [hj x hxq, hj y hyq]
    refine (fuseTerm_of_ne (pbwSection k κ s) s (D.fuse p q hpq) (u.map j) (v.map j) hne).trans ?_
    exact pbwSection_fuse_fuse_other R D t hts l₁ l₂ p q hpq hD ht hl huv hxq hyq hm hne
  rw [pbwSection_eq (D.fuse p q hpq), pbwSection_eq D,
    pbwSection_eq (D.setLegs t (l₁ ++ q :: p :: l₂)), hof, hpot]
  abel

/-- The left inverse respects the identification of diagrams and the AS, IHX and STU relations on
the diagrams with fewer than `n` legs at `s`, for every `n`. -/
theorem respectsBelow_pbwSection (hs : κ s = SiteKind.asterisk)
    (hs' : κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t) :
    ∀ n : ℕ, RespectsBelow κ' s n (pbwSection k κ s)
  | 0 =>
    ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    have R := respectsBelow_pbwSection hs hs' hκ n
    refine ⟨fun D E hD h => pbwSection_iso R hs' hκ D E (Nat.lt_succ_iff.mp hD) h,
      fun D v i j hD hij => pbwSection_swapSlots R hs' D v i j (Nat.lt_succ_iff.mp hD) hij,
      fun D v w hvw' hD hvw => pbwSection_ihx R hs' D v w hvw' (Nat.lt_succ_iff.mp hD) hvw,
      fun D t l₁ l₂ p q hpq hD ht hl => ?_⟩
    by_cases hts : t = s
    · subst hts
      exact pbwSection_stu_self R hs hs' D l₁ l₂ p q hpq (Nat.lt_succ_iff.mp hD) hl
    · exact pbwSection_stu_other R hs' hκ D t hts l₁ l₂ p q hpq (Nat.lt_succ_iff.mp hD) ht hl

end step

end TangleSpace

end Jacobi

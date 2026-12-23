import Canon.LinkPoly.FoamEvaluation.Foam
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Decidable criteria for the laws of a finite foam

For an explicitly given finite foam the link models, the counts of regions and the facets are
found by spreading along a relation until nothing new is reached.  The lemmas here turn such
computations into the statements used in the definition of a foam.

* `GlFoam.FiniteCheck.reach`: what is reached from a point in `n` steps of a relation, either way.
* `GlFoam.FiniteCheck.card_quot_eq`: the number of classes of a relation on a finite type.
* `GlFoam.FiniteCheck.isInteriorLink_of_check`, `GlFoam.FiniteCheck.isBoundaryLink_of_check`:
  link models of finite graphs.
-/

namespace GlFoam.FiniteCheck

variable {D : Type} [Fintype D] [DecidableEq D] (r : D → D → Prop) [DecidableRel r]

/-- One step of spreading: the set with everything related to it in either direction. -/
def spread (S : Finset D) : Finset D :=
  Finset.univ.filter fun x => x ∈ S ∨ ∃ y ∈ S, r x y ∨ r y x

/-- What is reached from `a` in `n` steps along the relation or against it. -/
def reach : ℕ → D → Finset D
  | 0, a => {a}
  | n + 1, a => spread r (reach n a)

/-- A point belongs to what is reached from it. -/
theorem self_mem_reach (n : ℕ) (a : D) : a ∈ reach r n a := by
  induction n with
  | zero => simp [reach]
  | succ n ih => simp [reach, spread, ih]

/-- Whatever is reached is equivalent to the starting point. -/
theorem eqvGen_of_mem_reach {n : ℕ} {a b : D} (h : b ∈ reach r n a) :
    Relation.EqvGen r a b := by
  induction n generalizing b with
  | zero =>
    simp only [reach, Finset.mem_singleton] at h
    subst h
    exact .refl _
  | succ n ih =>
    simp only [reach, spread, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨y, hy, hxy | hyx⟩
    · exact ih h
    · exact .trans _ _ _ (ih hy) (.symm _ _ (.rel _ _ hxy))
    · exact .trans _ _ _ (ih hy) (.rel _ _ hyx)

/-- When related points reach the same set, the classes of the relation are as many as the sets
reached. -/
theorem card_quot_eq (n : ℕ) (h : ∀ a b, r a b → reach r n a = reach r n b) :
    Nat.card (Quot r) = (Finset.univ.image (reach r n)).card := by
  have e : Quot r ≃ (Finset.univ.image (reach r n) : Finset (Finset D)) := by
    refine Equiv.ofBijective
      (Quot.lift (fun a => ⟨reach r n a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
        fun a b hab => Subtype.ext (h a b hab)) ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ hab
      have hab' : reach r n a = reach r n b := congrArg Subtype.val hab
      exact Quot.eqvGen_sound (eqvGen_of_mem_reach r (hab' ▸ self_mem_reach r n b))
    · rintro ⟨S, hS⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hS
      exact ⟨Quot.mk r a, rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Whatever is reached along the adjacency of a graph is reachable in it. -/
theorem reachable_of_mem_reach {n : ℕ} {a b : V} (h : b ∈ reach G.Adj n a) : G.Reachable a b := by
  suffices ∀ x y, Relation.EqvGen G.Adj x y → G.Reachable x y from
    this a b (eqvGen_of_mem_reach G.Adj h)
  intro x y hxy
  induction hxy with
  | rel x y hxy => exact hxy.reachable
  | refl x => exact SimpleGraph.Reachable.refl x
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [DecidableEq V] in
/-- The neighbours of a node of a finite graph, counted. -/
theorem ncard_neighborSet (w : V) :
    (G.neighborSet w).ncard = (Finset.univ.filter fun x => G.Adj w x).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- The branch points of a finite graph, as a finite set. -/
def branchFinset : Finset V :=
  Finset.univ.filter fun w => (Finset.univ.filter fun x => G.Adj w x).card = 3

/-- The finite set of branch points is the set of branch points. -/
theorem coe_branchFinset : (branchFinset G : Set V) = branchPoints G := by
  ext w
  simp [branchFinset, branchPoints, ncard_neighborSet G]

/-- The graph without the edges at the branch points other than two given ones. -/
def avoiding (u w : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ branchFinset G → x = u ∨ x = w) ∧
    (y ∈ branchFinset G → y = u ∨ y = w)
  symm := ⟨fun _ _ ⟨h, hx, hy⟩ => ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (u w : V) : DecidableRel (avoiding G u w).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ (x ∈ branchFinset G → x = u ∨ x = w) ∧
    (y ∈ branchFinset G → y = u ∨ y = w)))

/-- The graph without one edge. -/
def without (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, fun hc => h' (hc.symm.imp And.symm And.symm)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (x y : V) : DecidableRel (without G x y).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a b ∧ ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))))

omit [DecidableEq V] in
/-- On a walk in the graph without the edges at the other branch points every branch point after
the first is one of the two given ones. -/
theorem support_avoiding {u w a b : V} (p : (avoiding G u w).Walk a b)
    (ha : a ∈ branchFinset G → a = u ∨ a = w) :
    ∀ x ∈ p.support, x ∈ branchFinset G → x = u ∨ x = w := by
  induction p with
  | nil => simpa using ha
  | cons hab q ih =>
    intro x hx
    rcases List.mem_cons.1 (by simpa using hx) with rfl | hq
    · exact ha
    · exact ih hab.2.2 x hq

/-- A path avoiding the other branch points comes from reaching in the graph without their
edges. -/
theorem exists_walk_of_mem_reach {n : ℕ} {u w : V} (h : w ∈ reach (avoiding G u w).Adj n u) :
    ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ branchPoints G → x = u ∨ x = w := by
  obtain ⟨p⟩ := reachable_of_mem_reach _ h
  have hle : avoiding G u w ≤ G := fun a b hab => hab.1
  refine ⟨p.mapLe hle, fun x hx hb => ?_⟩
  rw [← coe_branchFinset, Finset.mem_coe] at hb
  exact support_avoiding G p (fun _ => Or.inl rfl) x (by simpa using hx) hb

/-- The graph stays connected between the ends of a removed edge when they reach each other. -/
theorem not_isBridge_of_mem_reach {n : ℕ} {x y : V} (h : y ∈ reach (without G x y).Adj n x) :
    ¬ G.IsBridge s(x, y) := by
  rw [SimpleGraph.isBridge_iff, not_not]
  refine (reachable_of_mem_reach _ h).mono ?_
  intro a b hab
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨hab.1, fun he => hab.2 ?_⟩
  simpa [Sym2.eq_iff] using he

/-- A criterion for the link of an interior point, decidable but for the bridges. -/
theorem isInteriorLink_of_reach (n : ℕ) (a : V)
    (hconn : reach G.Adj n a = Finset.univ)
    (hdeg : ∀ w, (Finset.univ.filter fun x => G.Adj w x).card = 2 ∨
      (Finset.univ.filter fun x => G.Adj w x).card = 3)
    (hbridge : ∀ x y, G.Adj x y → ¬ G.IsBridge s(x, y))
    (hbranch : (branchFinset G).card = 0 ∨ (branchFinset G).card = 2 ∨
      (branchFinset G).card = 4)
    (hpath : ∀ u ∈ branchFinset G, ∀ w ∈ branchFinset G, u ≠ w →
      w ∈ reach (avoiding G u w).Adj n u) :
    IsInteriorLink G := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : Nonempty V := ⟨a⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    exact (reachable_of_mem_reach G (hconn ▸ Finset.mem_univ x)).symm.trans
      (reachable_of_mem_reach G (hconn ▸ Finset.mem_univ y))
  · intro w
    rw [ncard_neighborSet]
    exact hdeg w
  · intro e he
    induction e with
    | h x y => exact hbridge x y he
  · rw [← coe_branchFinset, Set.ncard_coe_finset]
    exact hbranch
  · intro u hu w hw huw
    rw [← coe_branchFinset, Finset.mem_coe] at hu hw
    exact exists_walk_of_mem_reach G (hpath u hu w hw huw)

/-- A decidable criterion for the link of an interior point. -/
theorem isInteriorLink_of_check (n : ℕ) (a : V)
    (hconn : reach G.Adj n a = Finset.univ)
    (hdeg : ∀ w, (Finset.univ.filter fun x => G.Adj w x).card = 2 ∨
      (Finset.univ.filter fun x => G.Adj w x).card = 3)
    (hbridge : ∀ x y, G.Adj x y → y ∈ reach (without G x y).Adj n x)
    (hbranch : (branchFinset G).card = 0 ∨ (branchFinset G).card = 2 ∨
      (branchFinset G).card = 4)
    (hpath : ∀ u ∈ branchFinset G, ∀ w ∈ branchFinset G, u ≠ w →
      w ∈ reach (avoiding G u w).Adj n u) :
    IsInteriorLink G :=
  isInteriorLink_of_reach G n a hconn hdeg
    (fun x y h => not_isBridge_of_mem_reach G (hbridge x y h)) hbranch hpath

/-- A decidable criterion for the link of a boundary point. -/
theorem isBoundaryLink_of_check (n : ℕ) (a : V)
    (hconn : reach G.Adj n a = Finset.univ)
    (hedges : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card + 2 = 2 * Fintype.card V)
    (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ w, (Finset.univ.filter fun x => G.Adj w x).card ≤ 3)
    (hbranch : (branchFinset G).card ≤ 1) :
    IsBoundaryLink G := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have : Nonempty V := ⟨a⟩
      refine SimpleGraph.Connected.mk fun x y => ?_
      exact (reachable_of_mem_reach G (hconn ▸ Finset.mem_univ x)).symm.trans
        (reachable_of_mem_reach G (hconn ▸ Finset.mem_univ y))
    · have h2 : 2 * G.edgeFinset.card =
          (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card := by
        rw [SimpleGraph.two_mul_card_edgeFinset]
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
      omega
  · rw [Nat.card_eq_fintype_card]
    exact hcard
  · intro w
    rw [ncard_neighborSet]
    exact hdeg w
  · rw [← coe_branchFinset, Set.ncard_coe_finset]
    exact hbranch

section Foam

open Triangulation

variable {T m : ℕ} (vertex : Fin T → Fin 3 → Fin m)

instance decidableMemNeighbours (v w : Fin m) : Decidable (w ∈ neighbours vertex v) :=
  inferInstanceAs (Decidable (∃ s, edge vertex s = s(v, w)))

instance decidableLinkAdj (v : Fin m) : DecidableRel (linkGraph vertex v).Adj := fun w w' =>
  inferInstanceAs (Decidable (w ≠ w' ∧ ∃ t, (∃ k, vertex t k = v) ∧ (∃ k, vertex t k = w.1) ∧
    ∃ k, vertex t k = w'.1))

instance decidableBinding (s : Fin T × Fin 3) : Decidable (IsBinding vertex s) :=
  inferInstanceAs (Decidable ((sidesAlong vertex s).card = 3))

instance decidableRegular (s : Fin T × Fin 3) : Decidable (IsRegular vertex s) :=
  inferInstanceAs (Decidable ((sidesAlong vertex s).card = 2))

instance decidableBoundary (s : Fin T × Fin 3) : Decidable (IsBoundary vertex s) :=
  inferInstanceAs (Decidable ((sidesAlong vertex s).card = 1))

instance decidableThick (next : Fin T × Fin 3 → Fin T × Fin 3) (s : Fin T × Fin 3) :
    Decidable (IsThick vertex next s) :=
  inferInstanceAs (Decidable (IsBinding vertex s ∧ tail vertex (next s) ≠ tail vertex s ∧
    tail vertex (next (next s)) ≠ tail vertex s))

instance decidableTurnsTo (next : Fin T × Fin 3 → Fin T × Fin 3) (d d' : (Fin T × Fin 3) × Bool) :
    Decidable (TurnsTo vertex next d d') :=
  inferInstanceAs (Decidable (dartPoint vertex d' = dartPoint vertex d ∧
    edge vertex d'.1 = edge vertex d.1 ∧
    (IsBinding vertex d.1 →
      d'.1 = next d.1 ∧ (d.2 = true ↔ ¬ IsThick vertex next d.1) ∨
      d'.1 = next (next d.1) ∧ (d.2 = true ↔ IsThick vertex next d.1)) ∧
    (¬ IsBinding vertex d.1 → d'.1 ≠ d.1 ∨ IsBoundary vertex d.1)))

instance decidableRegularAdj : DecidableRel (RegularAdj vertex) := fun t t' =>
  inferInstanceAs (Decidable (t ≠ t' ∧
    ∃ k k', edge vertex (t, k) = edge vertex (t', k') ∧ IsRegular vertex (t, k)))

/-- The number of regions from a certificate: a successor among the darts, and a labelling of the
darts by their regions that respects the turns and whose classes are orbits of the successor. -/
theorem card_linkFace_of_certificate (next : Fin T × Fin 3 → Fin T × Fin 3)
    (succ : (Fin T × Fin 3) × Bool → (Fin T × Fin 3) × Bool)
    (label : (Fin T × Fin 3) × Bool → ℕ) (n : ℕ)
    (hlabel : ∀ a b, dartPoint vertex a = dartPoint vertex b →
      TurnsTo vertex next (otherCorner a) b → label a = label b)
    (hsucc : ∀ a, dartPoint vertex (succ a) = dartPoint vertex a ∧
      TurnsTo vertex next (otherCorner a) (succ a))
    (horbit : ∀ a b, dartPoint vertex a = dartPoint vertex b → label a = label b →
      ∃ j : Fin n, succ^[j] a = b)
    (v : Fin m) :
    Nat.card (LinkFace vertex next v) =
      ((Finset.univ.filter fun d => dartPoint vertex d = v).image label).card := by
  unfold LinkFace
  let R := fun x y : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v} =>
    TurnsTo vertex next (otherCorner x.1) y.1
  have hiter : ∀ (j : ℕ) (a : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v})
      (hb : dartPoint vertex (succ^[j] a.1) = v), Quot.mk R a = Quot.mk R ⟨succ^[j] a.1, hb⟩ := by
    intro j
    induction j with
    | zero => intro a hb; rfl
    | succ j ih =>
      intro a hb
      have hstep := hsucc (succ^[j] a.1)
      simp only [Function.iterate_succ', Function.comp_apply] at hb ⊢
      exact (ih a (hstep.1 ▸ hb)).trans (Quot.sound hstep.2)
  let f : Quot R → ((Finset.univ.filter fun d => dartPoint vertex d = v).image label :
      Finset ℕ) :=
    Quot.lift (fun a => ⟨label a.1, Finset.mem_image.2 ⟨a.1, by simp [a.2], rfl⟩⟩)
      fun a b h => Subtype.ext (hlabel a.1 b.1 (a.2.trans b.2.symm) h)
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ hab
      obtain ⟨j, hj⟩ := horbit a.1 b.1 (a.2.trans b.2.symm) (congrArg Subtype.val hab)
      exact (hiter j a (hj ▸ b.2)).trans (congrArg (Quot.mk R) (Subtype.ext hj))
    · rintro ⟨l, hl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
      exact ⟨Quot.mk R ⟨a, (Finset.mem_filter.1 ha).2⟩, rfl⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A criterion for compatibility from a certificate: a successor among the darts, and a labelling
of the darts by their regions that respects the turns and whose classes are orbits of the
successor. -/
theorem isCompatibleAt_of_certificate (next : Fin T × Fin 3 → Fin T × Fin 3)
    (succ : (Fin T × Fin 3) × Bool → (Fin T × Fin 3) × Bool)
    (label : (Fin T × Fin 3) × Bool → ℕ) (n : ℕ)
    (hlabel : ∀ a b, dartPoint vertex a = dartPoint vertex b →
      TurnsTo vertex next (otherCorner a) b → label a = label b)
    (hsucc : ∀ a, dartPoint vertex (succ a) = dartPoint vertex a ∧
      TurnsTo vertex next (otherCorner a) (succ a))
    (horbit : ∀ a b, dartPoint vertex a = dartPoint vertex b → label a = label b →
      ∃ j : Fin n, succ^[j] a = b)
    (v : Fin m)
    (hcount : ((Finset.univ.filter fun d => dartPoint vertex d = v).image label).card +
        (Finset.univ.filter fun w => w ∈ neighbours vertex v).card =
      (Finset.univ.filter fun t => ∃ k, vertex t k = v).card + 2) :
    IsCompatibleAt vertex next v := by
  unfold IsCompatibleAt
  rw [card_linkFace_of_certificate vertex next succ label n hlabel hsucc horbit v, ← hcount,
    Nat.card_eq_fintype_card, Fintype.card_subtype]


end Foam

end GlFoam.FiniteCheck

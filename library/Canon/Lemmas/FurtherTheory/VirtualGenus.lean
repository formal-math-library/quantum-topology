/-
Properties of the genus of the surface of a virtual link diagram.
-/
import Canon.Lemmas.FurtherTheory.TwoValentVertex
import Canon.Lemmas.Virtual.Arrow.CarrierGenus
import Canon.Virtual.SupportingGenus

/-!
# The genus of the surface of a virtual link diagram

## Main results

* `FurtherTheory.VirtualGenus.two_mul_genus_add`: Euler's formula holds without rounding.
* `FurtherTheory.VirtualGenus.numPieces_eq_classes`: the pieces of the surface.
* `FurtherTheory.VirtualGenus.genus_eq_zero_of_no_virtual`: plane diagrams lie on spheres.
* `FurtherTheory.VirtualGenus.genus_eq_zero_of_all_virtual`: virtual crossings alone need no
  handle.
* `FurtherTheory.VirtualGenus.genus_congr`: the genus is that of the picture without levels.
* `FurtherTheory.VirtualGenus.genus_eq_of_isVirtualMove`: the virtual moves and the mixed move
  keep the surface.
-/

open Equiv Equiv.Perm Diagram Virtual FurtherTheory.TwoValent
open CombinatorialMapB (numOrbits numOrbits_singleton numOrbits_pair)

namespace FurtherTheory.VirtualGenus

variable (D : LinkDiagram)

/-- The classes of darts under turns and arcs. -/
abbrev carrier : Setoid D.code.Dart :=
  SameCycle.setoid D.turn ⊔ SameCycle.setoid D.code.edgePerm

/-- The darts are four to a crossing. -/
theorem card_dart : Fintype.card D.code.Dart = 4 * D.code.numCrossings := by
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]

/-- One more step reaches what was reached and the edge and turn images of it. -/
theorem mem_reach_succ (d x : D.code.Dart) (k : ℕ) :
    x ∈ D.reach d (k + 1) ↔
      x ∈ D.reach d k ∨ ∃ y ∈ D.reach d k, D.code.edge y = x ∨ D.turn y = x := by
  simp only [LinkDiagram.reach, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, hy, rfl | rfl | rfl⟩
    exacts [Or.inl hy, Or.inr ⟨y, hy, Or.inl rfl⟩, Or.inr ⟨y, hy, Or.inr rfl⟩]
  · rintro (h | ⟨y, hy, rfl | rfl⟩)
    exacts [⟨x, h, Or.inl rfl⟩, ⟨y, hy, Or.inr (Or.inl rfl)⟩, ⟨y, hy, Or.inr (Or.inr rfl)⟩]

/-- What is reached in fewer steps is reached in more. -/
theorem reach_mono (d : D.code.Dart) {j k : ℕ} (h : j ≤ k) : D.reach d j ⊆ D.reach d k :=
  monotone_nat_of_le_succ (f := D.reach d) (fun _ _ hx => (mem_reach_succ D d _ _).2 (Or.inl hx)) h

/-- After as many steps as there are darts nothing new is reached. -/
theorem reach_stable (d : D.code.Dart) :
    D.reach d (4 * D.code.numCrossings + 1) ⊆ D.reach d (4 * D.code.numCrossings) := by
  obtain ⟨j, hj, hstab⟩ : ∃ j ≤ 4 * D.code.numCrossings, D.reach d (j + 1) ⊆ D.reach d j := by
    by_contra hne
    push Not at hne
    have grow : ∀ k ≤ 4 * D.code.numCrossings + 1, k < (D.reach d k).card := by
      intro k hk
      induction k with
      | zero => simp [LinkDiagram.reach]
      | succ k ih =>
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨reach_mono D d (Nat.le_add_right k 1), fun h => hne k (by omega) h.ge⟩)
        have := ih (by omega)
        omega
    have h1 := grow _ le_rfl
    have h2 := Finset.card_le_univ (D.reach d (4 * D.code.numCrossings + 1))
    rw [card_dart] at h2
    omega
  have all : ∀ m, D.reach d (j + m) ⊆ D.reach d j := by
    intro m
    induction m with
    | zero => exact subset_rfl
    | succ m ih =>
      refine fun x hx => hstab ((mem_reach_succ D d x j).2 ?_)
      rcases (mem_reach_succ D d x (j + m)).1 hx with h | ⟨y, hy, h⟩
      exacts [Or.inl (ih h), Or.inr ⟨y, ih hy, h⟩]
  intro x hx
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_succ_of_le hj)
  rw [show 4 * D.code.numCrossings + 1 = j + m from hm] at hx
  exact reach_mono D d hj (all m hx)

/-- Reaching finds the whole class of a dart. -/
theorem mem_reach_iff (d x : D.code.Dart) :
    x ∈ D.reach d (4 * D.code.numCrossings) ↔ carrier D d x := by
  have e1 : ∀ y, carrier D y (D.code.edge y) := fun y =>
    (le_sup_right : SameCycle.setoid D.code.edgePerm ≤ carrier D)
      (⟨1, by rw [zpow_one]; rfl⟩ : D.code.edgePerm.SameCycle y (D.code.edge y))
  have e2 : ∀ y, carrier D y (D.turn y) := fun y =>
    (le_sup_left : SameCycle.setoid D.turn ≤ carrier D)
      (⟨1, by rw [zpow_one]⟩ : D.turn.SameCycle y (D.turn y))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · revert h
    generalize 4 * D.code.numCrossings = k
    induction k generalizing x with
    | zero =>
      intro h
      simp only [LinkDiagram.reach, Finset.mem_singleton] at h
      rw [h]
    | succ k ih =>
      intro h
      rcases (mem_reach_succ D d x k).1 h with h | ⟨y, hy, rfl | rfl⟩
      exacts [ih x h, Setoid.trans' _ (ih y hy) (e1 y), Setoid.trans' _ (ih y hy) (e2 y)]
  · have closed : ∀ (g : Perm D.code.Dart), (∀ y, D.code.edge y = g y ∨ D.turn y = g y) →
        ∀ y, (y ∈ D.reach d (4 * D.code.numCrossings) ↔
          g y ∈ D.reach d (4 * D.code.numCrossings)) := by
      intro g hg
      have hsub : ∀ y ∈ D.reach d (4 * D.code.numCrossings),
          g y ∈ D.reach d (4 * D.code.numCrossings) := fun y hy => reach_stable D d
        ((mem_reach_succ D d _ _).2 (Or.inr ⟨y, hy, hg y⟩))
      have himg : (D.reach d (4 * D.code.numCrossings)).image g =
          D.reach d (4 * D.code.numCrossings) :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hsub)
          (le_of_eq (Finset.card_image_of_injective _ g.injective).symm)
      intro y
      refine ⟨hsub y, fun hy => ?_⟩
      rw [← himg, Finset.mem_image] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      rwa [← g.injective hzy]
    have hle : carrier D ≤ Setoid.ker fun y => y ∈ D.reach d (4 * D.code.numCrossings) :=
      sup_le (sameCycle_setoid_le_of_step _ _ fun y => propext (closed _ (fun _ => Or.inr rfl) y))
        (sameCycle_setoid_le_of_step _ _ fun y => propext (closed _ (fun _ => Or.inl rfl) y))
    have : (d ∈ D.reach d (4 * D.code.numCrossings)) =
        (x ∈ D.reach d (4 * D.code.numCrossings)) := hle h
    exact this ▸ reach_mono D d (Nat.zero_le _) (Finset.mem_singleton_self d)

/-- The number of pieces is the number of classes under turns and arcs. -/
theorem numPieces_eq_card : D.numPieces = Nat.card (Quotient (carrier D)) := by
  rw [LinkDiagram.numPieces, ← Nat.card_eq_finsetCard]
  let c : D.code.Dart → {s // s ∈ Finset.univ.image fun d => D.reach d (4 * D.code.numCrossings)} :=
    fun d => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ d)⟩
  refine (card_quotient_eq_of_classifier (carrier D) c (fun ⟨s, hs⟩ => ?_) fun a b => ?_).symm
  · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨d, rfl⟩
  · constructor
    · intro h
      have h' : D.reach a _ = D.reach b _ := congrArg Subtype.val h
      rw [← mem_reach_iff, h', mem_reach_iff]
    · intro h
      refine Subtype.ext (Finset.ext fun x => ?_)
      show x ∈ D.reach a _ ↔ x ∈ D.reach b _
      rw [mem_reach_iff, mem_reach_iff]
      exact ⟨Setoid.trans' _ (Setoid.symm' _ h), Setoid.trans' _ h⟩

/-- **The pieces of the surface.**  Darts are on one piece when a chain joins them whose steps
are arcs, any two ends at a classical crossing, and the two ends of one band at a virtual
crossing. -/
theorem numPieces_eq_classes :
    D.numPieces = Nat.card (Quotient (Relation.EqvGen.setoid fun d e : D.code.Dart =>
      e = D.code.edge d ∨ (e.1 = d.1 ∧ (D.isVirtual d.1 = false ∨ e.2 = d.2 + 2)))) := by
  rw [numPieces_eq_card]
  refine congrArg (fun s => Nat.card (Quotient s)) (le_antisymm ?_ ?_)
  · refine sup_le (sameCycle_setoid_le_of_step _ _ fun d => ?_)
      (sameCycle_setoid_le_of_step _ _ fun d => Relation.EqvGen.rel _ _ (Or.inl rfl))
    refine Relation.EqvGen.rel _ _ (Or.inr ⟨Arrow.turn_fst D d, ?_⟩)
    cases h : D.isVirtual d.1
    · exact Or.inl rfl
    · refine Or.inr ?_
      show (if D.isVirtual d.1 then D.code.opp d else D.code.rot d).2 = _
      rw [h]; rfl
  · refine Setoid.eqvGen_le fun d e h => ?_
    have et : ∀ y, carrier D y (D.turn y) := fun y =>
      (le_sup_left : SameCycle.setoid D.turn ≤ carrier D)
        (⟨1, by rw [zpow_one]⟩ : D.turn.SameCycle y (D.turn y))
    rcases h with rfl | ⟨h1, h2⟩
    · exact (le_sup_right : SameCycle.setoid D.code.edgePerm ≤ carrier D)
        (⟨1, by rw [zpow_one]; rfl⟩ : D.code.edgePerm.SameCycle d (D.code.edge d))
    obtain ⟨c, i⟩ := d
    obtain ⟨c', j⟩ := e
    obtain rfl : c' = c := h1
    cases hv : D.isVirtual c'
    · have step : ∀ m, carrier D (c', m) (c', m + 1) := fun m => by
        have := et (c', m)
        rwa [show D.turn (c', m) = (c', m + 1) by
          show (if D.isVirtual c' then D.code.opp (c', m) else D.code.rot (c', m)) = _
          rw [hv]; rfl] at this
      have all : ∀ k : ℕ, carrier D (c', i) (c', i + k) := by
        intro k
        induction k with
        | zero => rw [Nat.cast_zero, add_zero]
        | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact Setoid.trans' _ ih (step _)
      have := all (j - i).val
      rwa [ZMod.natCast_val, ZMod.cast_id, add_sub_cancel] at this
    · simp only [hv, Bool.true_eq_false, false_or] at h2
      subst h2
      have := et (c', i)
      rwa [show D.turn (c', i) = (c', i + 2) by
        show (if D.isVirtual c' then D.code.opp (c', i) else D.code.rot (c', i)) = _
        rw [hv]; rfl] at this

/-- Classical and virtual crossings make up all crossings. -/
theorem numClassical_add_numVirtual :
    D.numClassical + D.numVirtual = D.code.numCrossings := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.code.Crossing))
    (fun c => D.isVirtual c = false)
  rw [Finset.card_univ, Fintype.card_fin] at h
  simpa [LinkDiagram.numClassical, LinkDiagram.numVirtual] using h

/-- **Euler's formula without rounding.** -/
theorem two_mul_genus_add :
    2 * D.genus + numCycles D.nextCorner = D.numClassical + 2 * D.numPieces := by
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_genus D.turn D.code.edgePerm
  rw [← numPieces_eq_card, ← numOrbits_singleton, ← numOrbits_singleton, ← numOrbits_singleton,
    Nat.card_eq_fintype_card, card_dart] at hg
  have hF : numCycles D.nextCorner = numOrbits ({D.turn * D.code.edgePerm} : Set _) :=
    numCycles_eq_numOrbits _
  have hV := Arrow.numOrbits_turn D
  have hE : numOrbits ({D.code.edgePerm} : Set (Perm D.code.Dart)) = 2 * D.code.numCrossings :=
    D.code.numOrbits_edgePerm
  have hsplit := numClassical_add_numVirtual D
  simp only [LinkDiagram.numVirtual, LinkDiagram.numClassical] at hsplit
  simp only [LinkDiagram.genus, LinkDiagram.numClassical]
  omega

/-- **The Euler characteristic of the carrier.**  With two vertices at each virtual crossing, one
on each band, the cells of the closed surface satisfy `V - E + F = 2 c - 2 g`. -/
theorem carrier_euler :
    numOrbits ({D.turn} : Set (Perm D.code.Dart)) +
        numOrbits ({D.turn * D.code.edgePerm} : Set (Perm D.code.Dart)) + 2 * D.genus =
      numOrbits ({D.code.edgePerm} : Set (Perm D.code.Dart)) +
        2 * numOrbits ({D.turn, D.code.edgePerm} : Set (Perm D.code.Dart)) := by
  have h := two_mul_genus_add D
  have hV := Arrow.numOrbits_turn D
  have hE : numOrbits ({D.code.edgePerm} : Set (Perm D.code.Dart)) = 2 * D.code.numCrossings :=
    D.code.numOrbits_edgePerm
  have hP : numOrbits ({D.turn, D.code.edgePerm} : Set (Perm D.code.Dart)) = D.numPieces := by
    rw [numOrbits_pair, numPieces_eq_card]
  have hF : numCycles D.nextCorner = numOrbits ({D.turn * D.code.edgePerm} : Set _) :=
    numCycles_eq_numOrbits _
  have hsplit := numClassical_add_numVirtual D
  simp only [LinkDiagram.numVirtual, LinkDiagram.numClassical] at hsplit h
  omega

/-- A diagram in the plane without virtual crossings lies on spheres. -/
theorem genus_eq_zero_of_no_virtual (h : ∀ c, D.isVirtual c = false) : D.genus = 0 := by
  have ht : D.turn = D.code.rotPerm := Equiv.ext fun d => by
    show (if D.isVirtual d.1 then D.code.opp d else D.code.rot d) = D.code.rot d
    rw [h]; rfl
  have hP : D.numPieces = D.code.numPieces := by
    rw [← D.code.numOrbits_rotPerm_edgePerm, numOrbits_pair, numPieces_eq_card, carrier, ht]
  have hF : numCycles D.nextCorner = D.code.numFaces := by
    rw [LinkDiagram.nextCorner, ht]; rfl
  have hV : D.numClassical = D.code.numCrossings := by
    simp [LinkDiagram.numClassical, h]
  have := two_mul_genus_add D
  have := D.code.numFaces_eq
  omega

/-- Curves that meet in virtual crossings alone lie on spheres, one for each curve. -/
theorem genus_eq_zero_of_all_virtual (X : OrientedDiagram) (h : ∀ c, X.isVirtual c = true) :
    X.genus = 0 := by
  have ht : ∀ d, X.turn d = X.code.opp d := fun d => by
    show (if X.isVirtual d.1 then X.code.opp d else X.code.rot d) = X.code.opp d
    rw [h]; rfl
  let g : X.code.Dart → Quotient (carrier X.toLinkDiagram) × Bool :=
    fun d => (⟦d⟧, X.orientation.out d)
  have hg : ∀ d, g (X.nextCorner d) = g d := fun d => by
    refine Prod.ext ?_ ?_
    · exact (Quotient.sound ((sameCycle_setoid_mul_le X.turn X.code.edgePerm)
        (⟨1, by rw [zpow_one]; rfl⟩ :
          (X.turn * X.code.edgePerm).SameCycle d (X.nextCorner d)))).symm
    · show X.orientation.out (X.turn (X.code.edge d)) = _
      rw [ht, X.orientation.out_opp, X.orientation.out_edge, Bool.not_not]
  have hker := sameCycle_setoid_le_of_step X.nextCorner (Setoid.ker g) fun d => (hg d).symm
  have hsurj : Function.Surjective
      (Quotient.lift g fun a b hab => hker hab : Quotient (SameCycle.setoid X.nextCorner) → _) := by
    rintro ⟨q, b⟩
    induction q using Quotient.inductionOn with
    | h d =>
      rcases eq_or_ne (X.orientation.out d) b with e | e
      · exact ⟨⟦d⟧, Prod.ext rfl e⟩
      · refine ⟨⟦X.code.edge d⟧, Prod.ext (Quotient.sound (Setoid.symm' _
          ((le_sup_right : SameCycle.setoid X.code.edgePerm ≤ carrier X.toLinkDiagram)
            (⟨1, by rw [zpow_one]; rfl⟩ : X.code.edgePerm.SameCycle d (X.code.edge d))))) ?_⟩
        show X.orientation.out (X.code.edge d) = b
        rw [X.orientation.out_edge]
        revert e
        cases X.orientation.out d <;> cases b <;> simp
  have hF : 2 * X.numPieces ≤ numCycles X.nextCorner := by
    have := Nat.card_le_card_of_surjective _ hsurj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      ← numPieces_eq_card, ← numOrbits_singleton, ← numCycles_eq_numOrbits] at this
    omega
  have hV : X.numClassical = 0 := by simp [LinkDiagram.numClassical, h]
  have := two_mul_genus_add X.toLinkDiagram
  omega

/-- Twice the genus is the classical crossings plus twice the pieces less the faces. -/
theorem two_mul_genus :
    2 * (D.genus : ℤ) = D.numClassical + excess D.turn D.code.edgePerm := by
  have h := two_mul_genus_add D
  rw [numPieces_eq_card, numCycles_eq_numOrbits, numOrbits_singleton] at h
  simp only [excess]
  change 2 * (D.genus : ℤ) = D.numClassical +
    (2 * (Nat.card (Quotient (carrier D)) : ℤ) -
      Nat.card (Quotient (SameCycle.setoid D.nextCorner)))
  omega

variable {D} {X : LinkDiagram}

/-- An involution `β` of the darts of `X` with the excess of its arcs gives the genus of every
diagram that has the arcs `β` up to a relabelling that keeps the kinds of the crossings. -/
theorem genus_eq_of_conj (β : Perm X.code.Dart)
    (hβ : excess X.turn β = excess X.turn X.code.edgePerm)
    (e : X.code.Crossing ≃ D.code.Crossing) (r : X.code.Crossing → ZMod 4)
    (hedge : ∀ x i, D.code.edge (e x, i + r x) = (e (β (x, i)).1, (β (x, i)).2 + r (β (x, i)).1))
    (hvirt : ∀ x, D.isVirtual (e x) = X.isVirtual x) : D.genus = X.genus := by
  let φ : X.code.Dart ≃ D.code.Dart :=
    (Equiv.prodShear e fun x => Equiv.addRight (r x))
  have hturn : ∀ d, D.turn (φ d) = φ (X.turn d) := fun ⟨x, i⟩ => by
    show (if D.isVirtual (e x) then D.code.opp (e x, i + r x) else D.code.rot (e x, i + r x)) =
      φ (if X.isVirtual x then X.code.opp (x, i) else X.code.rot (x, i))
    rw [hvirt]
    cases X.isVirtual x <;> exact Prod.ext rfl (add_right_comm i (r x) _)
  have hex : excess D.turn D.code.edgePerm = excess X.turn β :=
    excess_congr φ hturn fun ⟨x, i⟩ => hedge x i
  have hV : D.numClassical = X.numClassical :=
    (Finset.card_equiv e fun x => by simp [hvirt]).symm
  have h1 := two_mul_genus D
  have h2 := two_mul_genus X
  rw [hex, hβ, hV] at h1
  omega

/-- **The genus sees the picture alone.**  A relabelling that keeps arcs and kinds of crossings
keeps the genus, whatever it does to levels and directions. -/
theorem genus_congr (e : X.code.Crossing ≃ D.code.Crossing) (r : X.code.Crossing → ZMod 4)
    (hedge : ∀ x i, D.code.edge (e x, i + r x) =
      (e (X.code.edge (x, i)).1, (X.code.edge (x, i)).2 + r (X.code.edge (x, i)).1))
    (hvirt : ∀ x, D.isVirtual (e x) = X.isVirtual x) : D.genus = X.genus :=
  genus_eq_of_conj X.code.edgePerm rfl e r hedge hvirt

/-- A dart of a virtual crossing turns to the opposite one. -/
theorem turn_of_isVirtual {c : D.code.Crossing} (h : D.isVirtual c = true) (i : ZMod 4) :
    D.turn (c, i) = (c, i + 2) := by
  show (if D.isVirtual c then D.code.opp (c, i) else D.code.rot (c, i)) = _
  rw [h]; rfl

/-- Two darts at different places of a crossing differ. -/
theorem dart_ne {c : D.code.Crossing} {i j : ZMod 4} (h : i ≠ j) :
    ((c, i) : D.code.Dart) ≠ (c, j) :=
  fun e => h (congrArg Prod.snd e)

/-- The arcs with the bands at virtual crossings pulled straight, and their excess. -/
theorem exists_straightenedPerm : ∀ cs : List D.code.Crossing,
    (∀ c ∈ cs, D.isVirtual c = true) →
    ∃ β : Perm D.code.Dart, (∀ d, β (β d) = d) ∧ (∀ d, β d ≠ d) ∧
      ⇑β = D.code.straightened cs ∧ excess D.turn β = excess D.turn D.code.edgePerm ∧
      ∀ c ∈ cs, β (c, 0) = (c, 2) ∧ β (c, 1) = (c, 3)
  | [], _ => ⟨D.code.edgePerm, D.code.edge_edge, D.code.edge_ne, rfl, rfl,
      fun _ h => absurd h List.not_mem_nil⟩
  | c :: cs, hcs => by
    obtain ⟨β, hinv, hne, heq, hex, hpair⟩ :=
      exists_straightenedPerm cs fun x hx => hcs x (List.mem_cons_of_mem c hx)
    have hc := hcs c List.mem_cons_self
    have k : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
    have h02 : ((c, 0) : D.code.Dart) ≠ (c, 2) := dart_ne (by decide)
    have h13 : ((c, 1) : D.code.Dart) ≠ (c, 3) := dart_ne (by decide)
    obtain ⟨i1, n1⟩ := detachPerm_spec hinv hne (c, 0) (c, 2)
    obtain ⟨i2, n2⟩ := detachPerm_spec i1 n1 (c, 1) (c, 3)
    refine ⟨_, i2, n2, ?_, ?_, ?_⟩
    · rw [coe_detachPerm, coe_detachPerm, heq]; rfl
    · rw [excess_detach h13 (turn_of_isVirtual hc 1) (turn_of_isVirtual hc 3) i1 n1,
        excess_detach h02 (turn_of_isVirtual hc 0) (turn_of_isVirtual hc 2) hinv hne, hex]
    · intro x hx
      by_cases hxc : x = c
      · subst hxc
        exact ⟨detachPerm_of_pair i1 (detachPerm_apply hinv hne h02)
            (dart_ne (by decide))
            (dart_ne (by decide))
            (dart_ne (by decide))
            (dart_ne (by decide)),
          detachPerm_apply i1 n1 h13⟩
      · have hmem : x ∈ cs := by simpa [hxc] using hx
        have far : ∀ i j : ZMod 4, ((x, i) : D.code.Dart) ≠ (c, j) :=
          fun i j h => hxc (congrArg Prod.fst h)
        exact ⟨detachPerm_of_pair i1
            (detachPerm_of_pair hinv (hpair x hmem).1 (far _ _) (far _ _) (far _ _) (far _ _))
            (far _ _) (far _ _) (far _ _) (far _ _),
          detachPerm_of_pair i1
            (detachPerm_of_pair hinv (hpair x hmem).2 (far _ _) (far _ _) (far _ _) (far _ _))
            (far _ _) (far _ _) (far _ _) (far _ _)⟩

/-- Erasing virtual crossings by pulling their bands straight keeps the genus. -/
theorem genus_of_erases {X Y : OrientedDiagram} {cs : List Y.code.Crossing}
    (hcs : ∀ c ∈ cs, Y.isVirtual c = true) (h : OrientedDiagram.Erases Y cs X) :
    Y.genus = X.genus := by
  obtain ⟨-, f, r, hf, hmem, hedge, hvirt, -, -⟩ := h
  obtain ⟨β, hinv, hne, heq, hex, hpair⟩ := exists_straightenedPerm cs hcs
  have hout : ∀ y : Y.code.Dart, y.1 ∈ cs → Y.turn y = Y.code.opp y ∧ β y = Y.code.opp y := by
    rintro ⟨c, i⟩ hc
    obtain ⟨p0, p1⟩ := hpair c hc
    refine ⟨turn_of_isVirtual (hcs c hc) i, ?_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    show β (c, i) = (c, i + 2)
    rcases hi with rfl | rfl | rfl | rfl
    · exact p0
    · exact p1
    · rw [← p0, hinv]; rfl
    · rw [← p1, hinv]; rfl
  have hJinv : Function.Involutive
      (fun y : {y : Y.code.Dart // y.1 ∈ cs} => (⟨Y.code.opp y.1, y.2⟩ : {y // y.1 ∈ cs})) :=
    fun y => Subtype.ext (Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 2 = i) y.1.2))
  let J : Perm {y : Y.code.Dart // y.1 ∈ cs} := hJinv.toPerm
  have hJne : ∀ y, J y ≠ y := fun y hy =>
    (by decide : ∀ i : ZMod 4, i + 2 ≠ i) y.1.2
      (congrArg (fun z : {y : Y.code.Dart // y.1 ∈ cs} => z.1.2) hy)
  let g : X.code.Dart ⊕ {y : Y.code.Dart // y.1 ∈ cs} → Y.code.Dart :=
    Sum.elim (fun d => (f d.1, d.2 + r d.1)) Subtype.val
  have hnot : ∀ x, f x ∉ cs := fun x hx => (hmem _).1 hx x rfl
  have hg : Function.Bijective g := by
    refine ⟨?_, fun ⟨c, i⟩ => ?_⟩
    · rintro (⟨x, i⟩ | ⟨y, hy⟩) (⟨x', i'⟩ | ⟨y', hy'⟩) h
      · simp only [g, Sum.elim_inl, Prod.mk.injEq] at h
        obtain rfl := hf h.1
        rw [add_right_cancel h.2]
      · simp only [g, Sum.elim_inl, Sum.elim_inr] at h
        exact absurd hy' (by rw [← h]; exact hnot x)
      · simp only [g, Sum.elim_inl, Sum.elim_inr] at h
        exact absurd hy (by rw [h]; exact hnot x')
      · simp only [g, Sum.elim_inr] at h
        subst h; rfl
    · by_cases hc : c ∈ cs
      · exact ⟨Sum.inr ⟨(c, i), hc⟩, rfl⟩
      · have := mt (hmem c).2 hc
        push Not at this
        obtain ⟨x, rfl⟩ := this
        exact ⟨Sum.inl (x, i - r x), Prod.ext rfl (sub_add_cancel i (r x))⟩
  have key : excess Y.turn β =
      excess (Equiv.Perm.sumCongr X.turn J) (Equiv.Perm.sumCongr X.code.edgePerm J) := by
    refine excess_congr (Equiv.ofBijective g hg) ?_ ?_
    · rintro (⟨x, i⟩ | y)
      · show (if Y.isVirtual (f x) then Y.code.opp (f x, i + r x)
            else Y.code.rot (f x, i + r x)) =
          g (Sum.inl (if X.isVirtual x then X.code.opp (x, i) else X.code.rot (x, i)))
        rw [hvirt]
        cases X.isVirtual x <;> exact Prod.ext rfl (add_right_comm i (r x) _)
      · exact (hout y.1 y.2).1
    · rintro (⟨x, i⟩ | y)
      · show β (f x, i + r x) = _
        rw [heq, hedge x i]; rfl
      · exact (hout y.1 y.2).2
  have hV : Y.numClassical = X.numClassical := by
    refine (Finset.card_bij (fun x _ => f x) (fun x hx => ?_) (fun x _ x' _ h => hf h)
      fun c hc => ?_).symm
    · simpa [hvirt] using hx
    · have hc' : Y.isVirtual c = false := by simpa using hc
      have := mt (hmem c).2 fun h => by rw [hcs c h] at hc'; exact Bool.noConfusion hc'
      push Not at this
      obtain ⟨x, rfl⟩ := this
      exact ⟨x, by simpa [hvirt] using hc', rfl⟩
  have h1 := two_mul_genus Y.toLinkDiagram
  have h2 := two_mul_genus X.toLinkDiagram
  rw [← hex, key, excess_sum_circles _ _ J hJinv hJne, hV] at h1
  omega

/-- A strand with two virtual crossings that is moved across a crossing keeps the genus. -/
theorem genus_of_flipsAt {X Y : OrientedDiagram} {a b c : X.code.Dart}
    (ht : OrientedDiagram.IsTriangle X a b c) (hb : X.isVirtual b.1 = true)
    (hc : X.isVirtual c.1 = true) (h : OrientedDiagram.FlipsAt X a b c Y) :
    Y.genus = X.genus := by
  obtain ⟨hab, hbc, hac, eab, ebc, eca⟩ := ht
  obtain ⟨-, e, r, hedge, hvirt, -, -⟩ := h
  obtain ⟨cA, iA⟩ := a
  obtain ⟨cB, iB⟩ := b
  obtain ⟨cC, iC⟩ := c
  simp only at hab hbc hac hb hc
  have nk : ∀ i : ZMod 4, i ≠ i + 2 ∧ i + 1 ≠ i ∧ i + 1 + 2 ≠ i ∧ i + 1 ≠ i + 2 := by decide
  have k22 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  set A := X.code.edgePerm
  set t1 := swap (cA, iA + 1) (cB, iB + 2) * swap (cA, iA + 1 + 2) (cB, iB) with ht1
  set t2 := swap (cB, iB + 1) (cC, iC + 2) * swap (cB, iB + 1 + 2) (cC, iC) with ht2
  set t3 := swap (cC, iC + 1) (cA, iA + 2) * swap (cC, iC + 1 + 2) (cA, iA) with ht3
  have ne2 : ∀ {p q : X.code.Crossing} (i j : ZMod 4), p ≠ q → ((p, i) : X.code.Dart) ≠ (q, j) :=
    fun i j hpq h => hpq (congrArg Prod.fst h)
  have ne1 : ∀ {p : X.code.Crossing} {i j : ZMod 4}, i ≠ j → ((p, i) : X.code.Dart) ≠ (p, j) :=
    fun hij h => hij (congrArg Prod.snd h)
  have inv : ∀ {p q p' q' : X.code.Dart}, p ≠ p' → p ≠ q' → q ≠ p' → q ≠ q' →
      ∀ d, (swap p q * swap p' q') ((swap p q * swap p' q') d) = d := by
    intro p q p' q' h1 h2 h3 h4 d
    have hcomm : Commute (swap p q) (swap p' q') :=
      (Equiv.Perm.disjoint_iff_eq_or_eq.2 fun x => by
        by_cases hx : x = p ∨ x = q
        · rcases hx with rfl | rfl
          exacts [Or.inr (swap_apply_of_ne_of_ne h1 h2), Or.inr (swap_apply_of_ne_of_ne h3 h4)]
        · push Not at hx
          exact Or.inl (swap_apply_of_ne_of_ne hx.1 hx.2)).commute
    rw [← Perm.mul_apply, hcomm.symm.mul_mul_mul_comm, swap_mul_self, swap_mul_self, one_mul,
      Perm.one_apply]
  have i1 : ∀ d, t1 (t1 d) = d :=
    inv (ne1 (nk (iA + 1)).1) (ne2 _ _ hab) (ne2 _ _ hab.symm) (ne1 (nk iB).1.symm)
  have i2 : ∀ d, t2 (t2 d) = d :=
    inv (ne1 (nk (iB + 1)).1) (ne2 _ _ hbc) (ne2 _ _ hbc.symm) (ne1 (nk iC).1.symm)
  have i3 : ∀ d, t3 (t3 d) = d :=
    inv (ne1 (nk (iC + 1)).1) (ne2 _ _ hac.symm) (ne2 _ _ hac) (ne1 (nk iA).1.symm)
  have cinv : ∀ (t B : Perm X.code.Dart), (∀ d, t (t d) = d) → (∀ d, B (B d) = d) →
      (∀ d, B d ≠ d) → (∀ d, (t * B * t) ((t * B * t) d) = d) ∧ ∀ d, (t * B * t) d ≠ d :=
    fun t B ht hB hB' => ⟨fun d => by simp [Perm.mul_apply, ht, hB],
      fun d h => hB' (t d) (by
        have := congrArg t h
        simpa [Perm.mul_apply, ht] using this)⟩
  -- the strand from `c` back to `a`
  have e3 : excess X.turn (t3 * A * t3) = excess X.turn A := by
    have hdj : Commute (swap ((cA, iA) : X.code.Dart) (cC, iC + 1 + 2))
        (swap (cA, iA + 2) (cC, iC + 1)) :=
      (Equiv.Perm.disjoint_iff_eq_or_eq.2 fun x => by
        by_cases hx : x = ((cA, iA) : X.code.Dart) ∨ x = (cC, iC + 1 + 2)
        · rcases hx with rfl | rfl
          exacts [Or.inr (swap_apply_of_ne_of_ne (ne1 (nk iA).1) (ne2 _ _ hac)),
            Or.inr (swap_apply_of_ne_of_ne (ne2 _ _ hac.symm) (ne1 (nk (iC + 1)).1.symm))]
        · push Not at hx
          exact Or.inl (swap_apply_of_ne_of_ne hx.1 hx.2)).commute
    have : t3 = swap (cA, iA) (cC, iC + 1 + 2) * swap (cA, iA + 2) (cC, iC + 1) := by
      rw [ht3, hdj.eq, swap_comm (cC, iC + 1 + 2), swap_comm (cC, iC + 1)]
    rw [this]
    refine excess_slide (ne1 (nk (iC + 1)).1) (ne1 (nk iA).1.symm) (ne2 _ _ hac) (ne2 _ _ hac)
      (ne2 _ _ hac) (ne2 _ _ hac) (turn_of_isVirtual hc _) ?_ X.code.edge_edge X.code.edge_ne ?_
    · rw [turn_of_isVirtual hc, k22]
    · show X.code.edge (cA, iA) = (cC, iC + 1)
      rw [← eca, X.code.edge_edge]; rfl
  obtain ⟨j3, m3⟩ := cinv t3 A i3 X.code.edge_edge X.code.edge_ne
  -- the strand from `b` to `c`
  have a3 : (t3 * A * t3) (cB, iB + 1) = (cC, iC) := by
    have f1 : t3 (cB, iB + 1) = (cB, iB + 1) := by
      rw [ht3, Perm.mul_apply, swap_apply_of_ne_of_ne (ne2 _ _ hbc) (ne2 _ _ hab.symm),
        swap_apply_of_ne_of_ne (ne2 _ _ hbc) (ne2 _ _ hab.symm)]
    have f2 : t3 (cC, iC) = (cC, iC) := by
      rw [ht3, Perm.mul_apply, swap_apply_of_ne_of_ne (ne1 (nk iC).2.2.1.symm) (ne2 _ _ hac.symm),
        swap_apply_of_ne_of_ne (ne1 (nk iC).2.1.symm) (ne2 _ _ hac.symm)]
    rw [Perm.mul_apply, Perm.mul_apply, f1]
    exact (congrArg t3 ebc).trans f2
  have e2 : excess X.turn (t2 * (t3 * A * t3) * t2) = excess X.turn (t3 * A * t3) :=
    excess_slide (ne1 (nk iC).1) (ne1 (nk (iB + 1)).1.symm) (ne2 _ _ hbc) (ne2 _ _ hbc)
      (ne2 _ _ hbc) (ne2 _ _ hbc) (turn_of_isVirtual hc _)
      (by rw [turn_of_isVirtual hc, k22]) j3 m3 a3
  obtain ⟨j2, m2⟩ := cinv t2 _ i2 j3 m3
  -- the strand from `a` to `b`
  have a2 : (t2 * (t3 * A * t3) * t2) (cA, iA + 1) = (cB, iB) := by
    have f1 : t2 (cA, iA + 1) = (cA, iA + 1) := by
      rw [ht2, Perm.mul_apply, swap_apply_of_ne_of_ne (ne2 _ _ hab) (ne2 _ _ hac),
        swap_apply_of_ne_of_ne (ne2 _ _ hab) (ne2 _ _ hac)]
    have f2 : t2 (cB, iB) = (cB, iB) := by
      rw [ht2, Perm.mul_apply, swap_apply_of_ne_of_ne (ne1 (nk iB).2.2.1.symm) (ne2 _ _ hbc),
        swap_apply_of_ne_of_ne (ne1 (nk iB).2.1.symm) (ne2 _ _ hbc)]
    have f3 : t3 (cA, iA + 1) = (cA, iA + 1) := by
      rw [ht3, Perm.mul_apply, swap_apply_of_ne_of_ne (ne2 _ _ hac) (ne1 (nk iA).2.1),
        swap_apply_of_ne_of_ne (ne2 _ _ hac) (ne1 (nk iA).2.2.2)]
    have f4 : t3 (cB, iB) = (cB, iB) := by
      rw [ht3, Perm.mul_apply, swap_apply_of_ne_of_ne (ne2 _ _ hbc) (ne2 _ _ hab.symm),
        swap_apply_of_ne_of_ne (ne2 _ _ hbc) (ne2 _ _ hab.symm)]
    simp only [Perm.mul_apply, f1, f3]
    exact (congrArg (fun z => t2 (t3 z)) eab).trans ((congrArg t2 f4).trans f2)
  have e1 : excess X.turn (t1 * (t2 * (t3 * A * t3) * t2) * t1) =
      excess X.turn (t2 * (t3 * A * t3) * t2) :=
    excess_slide (ne1 (nk iB).1) (ne1 (nk (iA + 1)).1.symm) (ne2 _ _ hab) (ne2 _ _ hab)
      (ne2 _ _ hab) (ne2 _ _ hab) (turn_of_isVirtual hb _)
      (by rw [turn_of_isVirtual hb, k22]) j2 m2 a2
  set T := X.code.trianglePerm (cA, iA) (cB, iB) (cC, iC)
  have hT : T = t1 * t2 * t3 := by
    simp only [T, ht1, ht2, ht3, PD.trianglePerm, PD.rot, PD.opp, mul_assoc]
  have hT' : ∀ d, T.symm d = t3 (t2 (t1 d)) := fun d => by
    rw [Equiv.symm_apply_eq, hT]
    simp only [Perm.mul_apply, i3, i2, i1]
  refine genus_eq_of_conj (t1 * (t2 * (t3 * A * t3) * t2) * t1) (e1.trans (e2.trans e3)) e r
    (fun x i => ?_) hvirt
  have : (t1 * (t2 * (t3 * A * t3) * t2) * t1) (x, i) =
      X.code.flipEdge (cA, iA) (cB, iB) (cC, iC) (x, i) := by
    show _ = T (A (T.symm (x, i)))
    rw [hT', hT]
    simp only [Perm.mul_apply]
  rw [this]
  exact hedge x i

/-- **The virtual moves keep the surface**, the mixed move among them. -/
theorem genus_eq_of_isVirtualMove {X Y : OrientedDiagram}
    (h : OrientedDiagram.IsVirtualMove X Y) : X.genus = Y.genus := by
  have curl : ∀ {X Y : OrientedDiagram}, OrientedDiagram.AddsCurl true X Y → Y.genus = X.genus :=
    fun ⟨d, _, hv, he⟩ => genus_of_erases
      (fun c hc => by rw [List.mem_singleton.1 hc]; exact hv) he
  have bigon : ∀ {X Y : OrientedDiagram}, OrientedDiagram.AddsVirtualBigon X Y →
      Y.genus = X.genus :=
    fun ⟨a, b, _, ha, hb, he⟩ => genus_of_erases
      (fun c hc => by
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ha
        · rw [List.mem_singleton.1 hc]; exact hb) he
  have tri : ∀ {X Y : OrientedDiagram},
      OrientedDiagram.FlipsVirtualTriangle X Y ∨ OrientedDiagram.FlipsMixedTriangle X Y →
        Y.genus = X.genus := by
    rintro X Y (⟨a, b, c, ht, -, hb, hc, hf⟩ | ⟨a, b, c, ht, -, hb, hc, hf⟩) <;>
      exact genus_of_flipsAt ht hb hc hf
  rcases h with (h | h) | (h | h) | (h | h) | (h | h)
  exacts [(curl h).symm, curl h, (bigon h).symm, bigon h, (tri (Or.inl h)).symm, tri (Or.inl h),
    (tri (Or.inr h)).symm, tri (Or.inr h)]

end FurtherTheory.VirtualGenus

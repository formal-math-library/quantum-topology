import Canon.Jacobi.Reorderings
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.VertexFree
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Multiset.Bind

/-!
# Symmetrization at all colours: lemmas

The legs of every colour of an open Jacobi diagram with several colours are placed on a strand of
their own. This file compares two descriptions of the resulting map: the composite of the
symmetrization maps at the colours, taken one after the other, and the sum over all ways of
ordering the legs of every colour, divided by the number of these ways.

## Main definitions

* `Jacobi.strandKinds κ l`: the kinds of the sites after the sites of the list `l` have become
  strands.
* `Jacobi.symmetrizationOver k κ l`: the composite of the symmetrization maps at the sites of a
  list of distinct free colours.
* `Jacobi.TangleSpace.castKinds`: the identification of the spaces of diagrams for equal kinds.
* `Jacobi.TangleSpace.reorderingSum m c`: the sum of the classes of all reorderings of a diagram
  with `m` colours, with a coefficient that depends on the numbers of legs of the colours.

## Main results

* `Jacobi.TangleSpace.sum_of_reorderings`: the sum of the classes of all reorderings of a diagram
  along a list of sites is the product of the factorials of the numbers of legs times the value
  of the composite of the symmetrization maps.
* `Jacobi.TangleSpace.reorderingSum_iso`, `reorderingSum_swapSlots`, `reorderingSum_ihx`,
  `reorderingSum_stu`, `reorderingSum_link`: the sum over the reorderings respects the relations
  of the space of open diagrams with `m` colours.
-/

noncomputable section

namespace Jacobi

variable {S : Type} [DecidableEq S]

/-- The kinds of the sites after the sites of the list `l` have become strands: a site of `l` is
an interval, the others keep their kinds. -/
def strandKinds (κ : S → SiteKind) (l : List S) : S → SiteKind :=
  l.foldr (fun s κ' => Function.update κ' s SiteKind.interval) κ

theorem strandKinds_of_notMem (κ : S → SiteKind) {l : List S} {s : S} (h : s ∉ l) :
    strandKinds κ l s = κ s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : s ≠ a := fun e => h (e ▸ List.mem_cons_self)
    have hl : s ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    exact (Function.update_of_ne ha _ _).trans (ih hl)

theorem strandKinds_of_mem (κ : S → SiteKind) {l : List S} {s : S} (h : s ∈ l) :
    strandKinds κ l s = SiteKind.interval := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
    by_cases ha : s = a
    · subst ha
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne ha _ _).trans (ih ((List.mem_cons.mp h).resolve_left ha))

theorem strandKinds_finRange (m : ℕ) :
    strandKinds (fun _ : Fin m => SiteKind.asterisk) (List.finRange m)
      = fun _ => SiteKind.interval :=
  funext fun s => strandKinds_of_mem _ (List.mem_finRange s)

/-- The symmetrization maps at the sites of a list of distinct free colours, applied one after the
other, the last site of the list first: the legs of each of these colours are placed on a strand
of their own in all possible orders, and the results are averaged. -/
def symmetrizationOver (k : Type*) [Field k] [CharZero k] (κ : S → SiteKind) :
    (l : List S) → (∀ s ∈ l, κ s = SiteKind.asterisk) → l.Nodup →
      (TangleSpace k κ →ₗ[k] TangleSpace k (strandKinds κ l))
  | [], _, _ => LinearMap.id
  | s :: l, h, hl =>
    (symmetrizationAt k s (strandKinds κ l) (strandKinds κ (s :: l))
      (Or.inl ⟨(strandKinds_of_notMem κ (List.nodup_cons.mp hl).1).trans
        (h s List.mem_cons_self), Function.update_self _ _ _⟩)
      (fun _ ht => Function.update_of_ne ht _ _)).comp
    (symmetrizationOver k κ l (fun t ht => h t (List.mem_cons_of_mem _ ht))
      (List.nodup_cons.mp hl).2)

namespace TangleDiagram

@[simp]
theorem reorderings_nil (D : TangleDiagram S) : D.reorderings [] = [D] :=
  rfl

theorem reorderings_cons (D : TangleDiagram S) (s : S) (l : List S) :
    D.reorderings (s :: l) =
      (D.reorderings l).flatMap fun E => (E.legs s).permutations.map fun p => E.setLegs s p :=
  rfl

/-- Reordering the legs at a site changes the number of legs at no site. -/
theorem numLegs_setLegs (D : TangleDiagram S) (s t : S) (p : List D.L) :
    (D.setLegs s p).numLegs t = D.numLegs t := by
  by_cases h : t = s
  · subst h
    change (Function.update D.legs t (D.reorder t p) t).length = _
    rw [Function.update_self]
    exact (D.reorder_perm t p).length_eq
  · change (Function.update D.legs s (D.reorder s p) t).length = _
    rw [Function.update_of_ne h]
    rfl

/-- A reordering of a diagram has as many legs at every site as the diagram. -/
theorem numLegs_of_mem_reorderings {D E : TangleDiagram S} {l : List S}
    (h : E ∈ D.reorderings l) (t : S) : E.numLegs t = D.numLegs t := by
  induction l generalizing E with
  | nil =>
    rw [reorderings_nil, List.mem_singleton] at h
    rw [h]
  | cons s l ih =>
    rw [reorderings_cons, List.mem_flatMap] at h
    obtain ⟨F, hF, hE⟩ := h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hE
    rw [numLegs_setLegs, ih hF]

/-- A reordering of a diagram has the degree of the diagram. -/
theorem degree_of_mem_reorderings {D E : TangleDiagram S} {l : List S}
    (h : E ∈ D.reorderings l) : E.degree = D.degree := by
  induction l generalizing E with
  | nil =>
    rw [reorderings_nil, List.mem_singleton] at h
    rw [h]
  | cons s l ih =>
    rw [reorderings_cons, List.mem_flatMap] at h
    obtain ⟨F, hF, hE⟩ := h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hE
    exact (show (F.setLegs s p).degree = F.degree from rfl).trans (ih hF)

/-- Reordering the legs at two different sites can be done in either order. -/
theorem setLegs_comm (D : TangleDiagram S) {s t : S} (hst : s ≠ t) (p q : List D.L) :
    (D.setLegs t q).setLegs s p = (D.setLegs s p).setLegs t q := by
  have h1 : (D.setLegs t q).reorder s p = D.reorder s p := by
    unfold reorder
    rw [setLegs_legs_of_ne D q hst]
    rfl
  have h2 : (D.setLegs s p).reorder t q = D.reorder t q := by
    unfold reorder
    rw [setLegs_legs_of_ne D p hst.symm]
    rfl
  refine mk_legs_congr _ ?_ _ _ _ _ _ _ _
  change Function.update (Function.update D.legs t (D.reorder t q)) s
      ((D.setLegs t q).reorder s p) =
    Function.update (Function.update D.legs s (D.reorder s p)) t ((D.setLegs s p).reorder t q)
  rw [h1, h2, Function.update_comm hst]

/-- The diagrams obtained from the diagrams of a multiset by listing their legs at the site `s`
in all possible orders. -/
def reorderAt (s : S) (Ms : Multiset (TangleDiagram S)) : Multiset (TangleDiagram S) :=
  Ms.bind fun E => (((E.legs s).permutations.map fun p => E.setLegs s p : List _) : Multiset _)

theorem coe_reorderings (D : TangleDiagram S) (l : List S) :
    ((D.reorderings l : List _) : Multiset (TangleDiagram S)) = l.foldr reorderAt {D} := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [reorderings_cons, List.foldr_cons, ← ih]
    unfold reorderAt
    rw [Multiset.coe_bind]

theorem reorderAt_comm (s t : S) (Ms : Multiset (TangleDiagram S)) :
    reorderAt s (reorderAt t Ms) = reorderAt t (reorderAt s Ms) := by
  by_cases hst : s = t
  · rw [hst]
  unfold reorderAt
  rw [Multiset.bind_assoc, Multiset.bind_assoc]
  refine Multiset.bind_congr fun E _ => ?_
  obtain ⟨f, hf⟩ : ∃ f : S → S → List E.L → List E.L → TangleDiagram S,
      ∀ b a q p, f b a q p = (E.setLegs b q).setLegs a p := ⟨_, fun _ _ _ _ => rfl⟩
  have key : ∀ (a b : S), a ≠ b →
      ((((E.legs b).permutations.map fun q => E.setLegs b q : List _) :
        Multiset (TangleDiagram S)).bind fun F =>
          (((F.legs a).permutations.map fun p => F.setLegs a p : List _) : Multiset _)) =
      ((E.legs b).permutations : Multiset _).bind fun q =>
        Multiset.map (f b a q) ((E.legs a).permutations : Multiset (List E.L)) := by
    intro a b hab
    rw [← Multiset.map_coe, Multiset.bind_map]
    refine Multiset.bind_congr fun q _ => ?_
    rw [← Multiset.map_coe]
    have h1 : (fun p => (E.setLegs b q).setLegs a p) = f b a q := funext fun p => (hf b a q p).symm
    rw [h1]
    exact congrArg (fun l : List E.L => Multiset.map (f b a q)
      ((List.permutations l : List (List E.L)) : Multiset (List E.L)))
      (setLegs_legs_of_ne E q hab)
  rw [key s t hst, key t s (Ne.symm hst), Multiset.bind_map_comm]
  refine Multiset.bind_congr fun p _ => Multiset.map_congr rfl fun q _ => ?_
  rw [hf, hf]
  exact setLegs_comm E hst p q

instance : LeftCommutative (reorderAt (S := S)) := ⟨reorderAt_comm⟩

/-- The reorderings of a diagram along two lists with the same sites are the same diagrams, up to
their order in the list. -/
theorem reorderings_perm (D : TangleDiagram S) {l l' : List S} (h : l.Perm l') :
    (D.reorderings l).Perm (D.reorderings l') := by
  rw [← Multiset.coe_eq_coe, coe_reorderings, coe_reorderings]
  exact h.foldr_eq _

theorem permutations_of_length_le_one {α : Type*} {l : List α} (h : l.length ≤ 1) :
    l.permutations = [l] := by
  have h1 : l.permutations.length = 1 := by
    rw [List.length_permutations]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h0 <;> rw [h0] <;> rfl
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
  have h2 : l ∈ l.permutations := List.mem_permutations.mpr (List.Perm.refl l)
  rw [ha, List.mem_singleton] at h2
  rw [ha, h2]

/-- A diagram with at most one leg at every site of a list has no other reordering along the
list. -/
theorem reorderings_of_numLegs_le_one (D : TangleDiagram S) (l : List S)
    (h : ∀ s ∈ l, D.numLegs s ≤ 1) : D.reorderings l = [D] := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [reorderings_cons, ih fun t ht => h t (List.mem_cons_of_mem _ ht), List.flatMap_singleton,
      permutations_of_length_le_one (h s List.mem_cons_self), List.map_singleton, setLegs_self]

omit [DecidableEq S] in
theorem permutations_pair {α : Type*} (a b : α) : [a, b].permutations = [[a, b], [b, a]] := by
  simp [List.permutations, List.permutationsAux_cons, List.permutationsAux_nil,
    List.permutationsAux2]

/-- A site with at most one leg contributes nothing to the reorderings. -/
theorem reorderings_cons_of_numLegs_le_one (D : TangleDiagram S) (s : S) (l : List S)
    (h : D.numLegs s ≤ 1) : D.reorderings (s :: l) = D.reorderings l := by
  rw [reorderings_cons]
  have h1 : ∀ E ∈ D.reorderings l,
      ((E.legs s).permutations.map fun p => E.setLegs s p) = [E] := by
    intro E hE
    have h2 : (E.legs s).length ≤ 1 := (numLegs_of_mem_reorderings hE s).trans_le h
    rw [permutations_of_length_le_one h2, List.map_singleton, setLegs_self]
  rw [List.flatMap_congr h1]
  exact List.flatMap_singleton' _

/-- The reorderings of a diagram with at most one leg at every site of the list but the site `a`
are the diagrams with the legs at `a` listed in all possible orders. -/
theorem reorderings_eq_of_numLegs_le_one (D : TangleDiagram S) (a : S) (l : List S)
    (hl : l.Nodup) (ha : a ∈ l) (h : ∀ s ∈ l, s ≠ a → D.numLegs s ≤ 1) :
    D.reorderings l = (D.legs a).permutations.map fun p => D.setLegs a p := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons s l ih =>
    by_cases hs : s = a
    · subst hs
      have h1 : ∀ t ∈ l, D.numLegs t ≤ 1 := fun t ht =>
        h t (List.mem_cons_of_mem _ ht) fun e => (List.nodup_cons.mp hl).1 (e ▸ ht)
      rw [reorderings_cons, reorderings_of_numLegs_le_one D l h1, List.flatMap_singleton]
    · rw [reorderings_cons_of_numLegs_le_one D s l (h s List.mem_cons_self hs)]
      exact ih (List.nodup_cons.mp hl).2 ((List.mem_cons.mp ha).resolve_left (Ne.symm hs))
        fun t ht => h t (List.mem_cons_of_mem _ ht)

/-- The reorderings of a diagram with two legs `x`, `y` at the site `a` and at most one leg at
the other sites of the list: the diagram itself and the diagram with `x` and `y` exchanged. -/
theorem reorderings_eq_pair (D : TangleDiagram S) (a : S) (l : List S) (hl : l.Nodup)
    (ha : a ∈ l) (h : ∀ s ∈ l, s ≠ a → D.numLegs s ≤ 1) {x y : D.L} (hxy : D.legs a = [x, y]) :
    D.reorderings l = [D, D.setLegs a [y, x]] := by
  rw [reorderings_eq_of_numLegs_le_one D a l hl ha h, hxy, permutations_pair, List.map_cons,
    List.map_singleton, ← hxy, setLegs_self]

/-- The diagrams obtained from a diagram with two legs `x`, `y` at the site `s` by listing these
legs in all possible orders: the diagram itself and the diagram with `x` and `y` exchanged. -/
theorem map_setLegs_permutations_pair (D : TangleDiagram S) (s : S) {x y : D.L}
    (h : D.legs s = [x, y]) :
    ((D.legs s).permutations.map fun p => D.setLegs s p) = [D, D.setLegs s [y, x]] := by
  rw [h, permutations_pair, List.map_cons, List.map_singleton, ← h, setLegs_self]

/-- The reorderings of a diagram with two colours that has two legs of each colour: the diagram,
the diagram with the two legs of one colour exchanged, for each of the colours, and the diagram
with both pairs of legs exchanged. -/
theorem reorderings_two (D : TangleDiagram (Fin 2)) {x y z w : D.L} (h0 : D.legs 0 = [x, y])
    (h1 : D.legs 1 = [z, w]) :
    D.reorderings (List.finRange 2) =
      [D, D.setLegs 0 [y, x], D.setLegs 1 [w, z], (D.setLegs 1 [w, z]).setLegs 0 [y, x]] := by
  have h : List.finRange 2 = [0, 1] := rfl
  have h2 : (D.setLegs 1 [w, z]).legs 0 = [x, y] :=
    (setLegs_legs_of_ne D _ (by decide)).trans h0
  rw [h, reorderings_cons, reorderings_cons, reorderings_nil, List.flatMap_singleton,
    map_setLegs_permutations_pair D 1 h1, List.flatMap_cons, List.flatMap_singleton,
    map_setLegs_permutations_pair D 0 h0,
    map_setLegs_permutations_pair (D.setLegs 1 [w, z]) 0 (x := x) (y := y) h2]
  rfl

/-- The number of reorderings of a diagram along a list of sites is the product of the factorials
of the numbers of its legs at these sites. -/
theorem length_reorderings (D : TangleDiagram S) (l : List S) :
    (D.reorderings l).length = (l.map fun s => (D.numLegs s).factorial).prod := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [reorderings_cons, List.length_flatMap, List.map_cons, List.prod_cons, ← ih]
    have h1 : ∀ E ∈ D.reorderings l,
        ((E.legs s).permutations.map fun p => E.setLegs s p).length = (D.numLegs s).factorial := by
      intro E hE
      rw [List.length_map, List.length_permutations]
      exact congrArg Nat.factorial (numLegs_of_mem_reorderings hE s)
    rw [List.map_congr_left h1, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]

/-- A reordering of a diagram has as many trivalent vertices and as many legs as the diagram. -/
theorem card_of_mem_reorderings {D E : TangleDiagram S} {l : List S}
    (h : E ∈ D.reorderings l) :
    Fintype.card E.V = Fintype.card D.V ∧ Fintype.card E.L = Fintype.card D.L := by
  induction l generalizing E with
  | nil =>
    rw [reorderings_nil, List.mem_singleton] at h
    rw [h]
    exact ⟨rfl, rfl⟩
  | cons s l ih =>
    rw [reorderings_cons, List.mem_flatMap] at h
    obtain ⟨F, hF, hE⟩ := h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hE
    exact @ih F hF

/-- A sum over the reorderings of a diagram of terms that are all equal is this term times the
number of reorderings. -/
theorem sum_map_reorderings_eq_nsmul {M : Type*} [AddCommMonoid M] (D : TangleDiagram S)
    (l : List S) (f : TangleDiagram S → M) (y : M) (h : ∀ E ∈ D.reorderings l, f E = y) :
    ((D.reorderings l).map f).sum = (l.map fun s => (D.numLegs s).factorial).prod • y := by
  rw [List.map_congr_left h, List.map_const', List.sum_replicate, length_reorderings]

end TangleDiagram

namespace TangleSpace

open TangleDiagram

/-- The identification of the spaces of diagrams on the same sites for equal kinds. -/
def castKinds (k : Type*) [CommRing k] {κ κ' : S → SiteKind} (h : κ = κ') :
    TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  h ▸ LinearMap.id

omit [DecidableEq S] in
@[simp]
theorem castKinds_of (k : Type*) [CommRing k] {κ κ' : S → SiteKind} (h : κ = κ')
    (D : TangleDiagram S) : castKinds k h (of k κ D) = of k κ' D := by
  subst h
  rfl

omit [DecidableEq S] in
/-- The identification of the spaces of diagrams for equal kinds is surjective. -/
theorem castKinds_surjective (k : Type*) [CommRing k] {κ κ' : S → SiteKind} (h : κ = κ') :
    Function.Surjective (castKinds k h) := by
  subst h
  exact Function.surjective_id

omit [DecidableEq S] in
theorem list_sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β)
    (g : β → M) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

variable {k : Type*} [Field k] [CharZero k]

/-- The sum of the classes of all reorderings of a diagram along a list of distinct free colours
is the product of the factorials of the numbers of legs of these colours times the value of the
composite of the symmetrization maps at these colours. -/
theorem sum_of_reorderings (κ : S → SiteKind) (l : List S)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk) (hl : l.Nodup) (D : TangleDiagram S) :
    ((D.reorderings l).map fun E => of k (strandKinds κ l) E).sum =
      (l.map fun s => ((D.numLegs s).factorial : k)).prod •
        symmetrizationOver k κ l h hl (of k κ D) := by
  induction l with
  | nil =>
    change ([of k κ D]).sum = (1 : k) • of k κ D
    rw [List.sum_singleton, one_smul]
  | cons s l ih =>
    have hs : (strandKinds κ l s = SiteKind.asterisk ∧
        strandKinds κ (s :: l) s = SiteKind.interval) ∨
        ((strandKinds κ l s = SiteKind.asterisk ∨ strandKinds κ l s = SiteKind.circledAsterisk) ∧
          strandKinds κ (s :: l) s = SiteKind.circle) :=
      Or.inl ⟨(strandKinds_of_notMem κ (List.nodup_cons.mp hl).1).trans
        (h s List.mem_cons_self), Function.update_self _ _ _⟩
    have hκ : ∀ t, t ≠ s → strandKinds κ (s :: l) t = strandKinds κ l t :=
      fun _ ht => Function.update_of_ne ht _ _
    have key : ∀ E ∈ D.reorderings l,
        (((E.legs s).permutations.map fun p => E.setLegs s p).map
          fun F => of k (strandKinds κ (s :: l)) F).sum =
        ((D.numLegs s).factorial : k) •
          symmetrizationAt k s (strandKinds κ l) (strandKinds κ (s :: l)) hs hκ
            (of k (strandKinds κ l) E) := by
      intro E hE
      have h1 : symmetrizationAt k s (strandKinds κ l) (strandKinds κ (s :: l)) hs hκ
          (of k (strandKinds κ l) E) = ((E.numLegs s).factorial : k)⁻¹ •
            ((E.legs s).permutations.map fun p =>
              of k (strandKinds κ (s :: l)) (E.setLegs s p)).sum :=
        lift_of _ _ _ _ _ _ E
      rw [h1, numLegs_of_mem_reorderings hE, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul, List.map_map]
      rfl
    rw [reorderings_cons, list_sum_map_flatMap, List.map_congr_left key, List.map_cons,
      List.prod_cons]
    have h2 : ((D.reorderings l).map fun E => ((D.numLegs s).factorial : k) •
        symmetrizationAt k s (strandKinds κ l) (strandKinds κ (s :: l)) hs hκ
          (of k (strandKinds κ l) E)).sum =
        ((D.numLegs s).factorial : k) •
          symmetrizationAt k s (strandKinds κ l) (strandKinds κ (s :: l)) hs hκ
            ((D.reorderings l).map fun E => of k (strandKinds κ l) E).sum := by
      rw [map_list_sum, List.map_map, List.smul_sum, List.map_map]
      rfl
    rw [h2, ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) (List.nodup_cons.mp hl).2, map_smul,
      smul_smul]
    rfl

/-- The kinds of the sites after the sites of a list have become strands, when they are given
in advance. -/
theorem strandKinds_eq {κ κ' : S → SiteKind} {l : List S}
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) : strandKinds κ l = κ' :=
  funext fun t => by
    by_cases ht : t ∈ l
    · exact (strandKinds_of_mem κ ht).trans (h t ht).2.symm
    · exact (strandKinds_of_notMem κ ht).trans (hκ t ht).symm

/-- The composite of the symmetrization maps at the sites of a list of distinct free colours, as
a map to the space of diagrams in which these sites are strands and the other sites are as
before. -/
def symmetrizationAlong (k : Type*) [Field k] [CharZero k] (l : List S) (κ κ' : S → SiteKind)
    (hl : l.Nodup) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) : TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  (castKinds k (strandKinds_eq h hκ)).comp
    (symmetrizationOver k κ l (fun s hs => (h s hs).1) hl)

/-- The sum of the classes of all reorderings of a diagram along a list of sites, with a
coefficient: the product over the sites of the list of a function `c` of the number of legs. -/
def reorderingSum {k : Type*} [CommRing k] (κ' : S → SiteKind) (l : List S) (c : ℕ → k)
    (D : TangleDiagram S) : TangleSpace k κ' :=
  (l.map fun s => c (D.numLegs s)).prod • ((D.reorderings l).map fun E => of k κ' E).sum

omit [DecidableEq S] in
/-- Merging a leg into another one changes the number of legs at no site without the merged
leg. -/
theorem numLegs_fuse_of_notMem (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) {s : S}
    (hq : q ∉ D.legs s) : (D.fuse p q hpq).numLegs s = D.numLegs s := by
  change ((D.legs s).filterMap (D.keepLeg q)).length = _
  rw [filterMap_keepLeg_eq_map D hpq hq, List.length_map]
  rfl

section Along

variable {κ κ' : S → SiteKind} {l : List S} (hl : l.Nodup)
  (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ l → κ' t = κ t) (c : ℕ → k)

/-- The scalar by which the sum over the reorderings of a diagram differs from the value of the
composite of the symmetrization maps. -/
def reorderingScalar (l : List S) (c : ℕ → k) (D : TangleDiagram S) : k :=
  (l.map fun s => c (D.numLegs s)).prod * (l.map fun s => ((D.numLegs s).factorial : k)).prod

omit [DecidableEq S] [CharZero k] in
theorem reorderingScalar_congr {D E : TangleDiagram S} (hn : ∀ s ∈ l, E.numLegs s = D.numLegs s) :
    reorderingScalar l c E = reorderingScalar l c D := by
  have h1 : (l.map fun s => c (E.numLegs s)) = l.map fun s => c (D.numLegs s) :=
    List.map_congr_left fun s hs => by rw [hn s hs]
  have h2 : (l.map fun s => ((E.numLegs s).factorial : k)) =
      l.map fun s => ((D.numLegs s).factorial : k) :=
    List.map_congr_left fun s hs => by rw [hn s hs]
  unfold reorderingScalar
  rw [h1, h2]

include hl h hκ

/-- The sum over the reorderings of a diagram along a list of distinct free colours is a multiple
of the value of the composite of the symmetrization maps at these colours. -/
theorem reorderingSum_eq (D : TangleDiagram S) :
    reorderingSum κ' l c D =
      reorderingScalar l c D • symmetrizationAlong k l κ κ' hl h hκ (of k κ D) := by
  have h1 := congrArg (castKinds k (strandKinds_eq h hκ))
    (sum_of_reorderings (k := k) κ l (fun s hs => (h s hs).1) hl D)
  rw [map_list_sum, List.map_map, map_smul] at h1
  have h2 : ((D.reorderings l).map
      (⇑(castKinds k (strandKinds_eq h hκ)) ∘ fun E => of k (strandKinds κ l) E)) =
      (D.reorderings l).map fun E => of k κ' E :=
    List.map_congr_left fun E _ => castKinds_of k _ E
  unfold reorderingSum reorderingScalar
  rw [← h2, h1, smul_smul]
  rfl

/-- The sum over the reorderings takes the same value on identified diagrams. -/
theorem reorderingSum_iso (D E : TangleDiagram S) (hi : TangleDiagram.Iso κ D E) :
    reorderingSum κ' l c E = reorderingSum κ' l c D := by
  have hn : ∀ s ∈ l, E.numLegs s = D.numLegs s := by
    obtain ⟨f, g, -, hg⟩ := hi
    intro s _
    have hp : (κ s).SameLegs (E.legs s) ((D.legs s).map g) := hg s
    exact hp.perm.length_eq.trans (List.length_map _)
  rw [reorderingSum_eq hl h hκ, reorderingSum_eq hl h hκ, reorderingScalar_congr c hn, of_iso hi]

/-- The sum over the reorderings changes sign when the cyclic order at a vertex is reversed. -/
theorem reorderingSum_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (hij : i ≠ j) :
    reorderingSum κ' l c (D.swapSlots v i j) = - reorderingSum κ' l c D := by
  have hn : ∀ s ∈ l, (D.swapSlots v i j).numLegs s = D.numLegs s := fun _ _ => rfl
  rw [reorderingSum_eq hl h hκ, reorderingSum_eq hl h hκ, reorderingScalar_congr c hn,
    of_swapSlots D v hij, map_neg, smul_neg]

/-- The sum over the reorderings respects the IHX relation. -/
theorem reorderingSum_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    reorderingSum κ' l c D = reorderingSum κ' l c (D.ihxSwap v w 1 hD (by decide))
      + reorderingSum κ' l c (D.ihxSwap v w 2 hD (by decide)) := by
  have h1 : ∀ s ∈ l, (D.ihxSwap v w 1 hD (by decide)).numLegs s = D.numLegs s := fun _ _ => rfl
  have h2 : ∀ s ∈ l, (D.ihxSwap v w 2 hD (by decide)).numLegs s = D.numLegs s := fun _ _ => rfl
  rw [reorderingSum_eq hl h hκ, reorderingSum_eq hl h hκ, reorderingSum_eq hl h hκ,
    reorderingScalar_congr c h1, reorderingScalar_congr c h2, of_ihx D hD hvw, map_add, smul_add]

/-- The sum over the reorderings respects the STU relations at the components of the skeleton
that are there from the start: the two legs of such a relation are legs of no colour of the
list. -/
theorem reorderingSum_stu (D : TangleDiagram S) (t : S) (l₁ l₂ : List D.L) (p q : D.L)
    (hpq : p ≠ q) (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hD : D.legs t = l₁ ++ p :: q :: l₂) :
    reorderingSum κ' l c (D.fuse p q hpq) =
      reorderingSum κ' l c D - reorderingSum κ' l c (D.permLegs (Equiv.swap p q)) := by
  have hq : q ∈ D.legs t := by
    rw [hD]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h1 : ∀ s ∈ l, (D.fuse p q hpq).numLegs s = D.numLegs s := by
    intro s hs
    have hst : s ≠ t := by
      rintro rfl
      rw [(h s hs).1] at ht
      rcases ht with ht | ht <;> cases ht
    exact numLegs_fuse_of_notMem D hpq fun hqs => D.legs_disjoint s t hst hqs hq
  have h2 : ∀ s ∈ l, (D.permLegs (Equiv.swap p q)).numLegs s = D.numLegs s :=
    fun s _ => List.length_map _
  rw [reorderingSum_eq hl h hκ, reorderingSum_eq hl h hκ, reorderingSum_eq hl h hκ,
    reorderingScalar_congr c h1, reorderingScalar_congr c h2, of_stu D hpq ht hD, map_sub,
    smul_sub]

/-- The sum over the reorderings respects the link relations at the colours that carry them:
such a colour is no colour of the list. -/
theorem reorderingSum_link (D : TangleDiagram S) (t : S) (ℓ : D.L)
    (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then reorderingSum κ' l c (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  have h1 : ∀ (v : {v : D.L // v ≠ ℓ}), ∀ s ∈ l,
      (D.fuse v.1 ℓ v.2).numLegs s = D.numLegs s := by
    intro v s hs
    have hst : s ≠ t := by
      rintro rfl
      rw [(h s hs).1] at ht
      cases ht
    exact numLegs_fuse_of_notMem D v.2 fun hqs => D.legs_disjoint s t hst hqs hℓ
  have h2 := congrArg (fun x => reorderingScalar l c D • symmetrizationAlong k l κ κ' hl h hκ x)
    (of_link (k := k) D ht hℓ)
  simp only [map_sum, map_zero, smul_zero, Finset.smul_sum] at h2
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h2
  split_ifs
  · rw [reorderingSum_eq hl h hκ, reorderingScalar_congr c (h1 v)]
  · rw [map_zero, smul_zero]

omit [CharZero k] hl h hκ in
/-- The sum over the reorderings of a diagram lies in the part of the degree of the diagram. -/
theorem reorderingSum_mem_degreePart (D : TangleDiagram S) :
    reorderingSum κ' l c D ∈ degreePart k κ' D.degree := by
  refine Submodule.smul_mem _ _ (list_sum_mem fun y hy => ?_)
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hy
  exact Submodule.subset_span ⟨E, degree_of_mem_reorderings hE, rfl⟩

omit [CharZero k] hl h hκ in
/-- On a diagram with at most one leg at every site of the list the sum over the reorderings has
one term. -/
theorem reorderingSum_of_numLegs_le_one (D : TangleDiagram S) (h1 : ∀ s ∈ l, D.numLegs s ≤ 1) :
    reorderingSum κ' l c D = (l.map fun s => c (D.numLegs s)).prod • of k κ' D := by
  unfold reorderingSum
  rw [reorderings_of_numLegs_le_one D _ h1, List.map_singleton, List.sum_singleton]

omit [CharZero k] hl h hκ in
/-- If all reorderings of a diagram have the same class, the sum over the reorderings is this
class times the number of reorderings and the coefficient. -/
theorem reorderingSum_eq_smul (D : TangleDiagram S) (x : TangleSpace k κ')
    (h1 : ∀ E ∈ D.reorderings l, of k κ' E = x) :
    reorderingSum κ' l c D = reorderingScalar l c D • x := by
  unfold reorderingSum reorderingScalar
  rw [sum_map_reorderings_eq_nsmul D _ _ x h1, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    Nat.cast_list_prod, List.map_map]
  rfl

omit [CharZero k] hl h hκ in
/-- The functional that sees the diagrams without trivalent vertices and with `n` legs takes the
same value on all reorderings of a diagram. -/
theorem vertexFree_reorderingSum (κ : S → SiteKind) (n : ℕ) (D : TangleDiagram S) :
    vertexFree k κ' n (reorderingSum κ' l c D) =
      reorderingScalar l c D * vertexFree k κ n (of k κ D) := by
  have h1 : ∀ E ∈ D.reorderings l,
      (⇑(vertexFree k κ' n) ∘ fun E => of k κ' E) E = vertexFree k κ n (of k κ D) := by
    intro E hE
    rw [Function.comp, vertexFree_of, vertexFree_of, (card_of_mem_reorderings hE).1,
      (card_of_mem_reorderings hE).2]
  unfold reorderingSum reorderingScalar
  rw [map_smul, map_list_sum, List.map_map, sum_map_reorderings_eq_nsmul D _ _ _ h1, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_list_prod, List.map_map, mul_assoc]
  rfl

end Along

end TangleSpace

end Jacobi

end

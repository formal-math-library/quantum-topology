import Canon.Jacobi.SupportLift
import Canon.Lemmas.Jacobi.SupportDiagrams
import Canon.Jacobi.SkeletonSpace
import Canon.Jacobi.Connected
import Canon.Lemmas.Jacobi.TangleSpace
import Mathlib.Algebra.DirectSum.Module

/-!
# Lemmas on the space of chord diagrams with support a 1-manifold

The relations between the classes of chord diagrams, induction on the elements of the space, and
linear maps out of it used to tell classes apart: the indicator of a pattern of chords, the part
without univalent vertices as a class of trivalent graphs, and the map from the space of Jacobi
diagrams on a skeleton, whose diagrams have a univalent vertex in every component.
-/

noncomputable section

namespace Jacobi

open Finsupp

namespace ListedDiagram

variable {X : Type}

/-- A chord diagram is identified with itself. -/
theorem Iso.refl (closed : X → Bool) (D : ListedDiagram X) : Iso closed D D := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun x => ?_⟩
  · have h : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3)))
        (Equiv.refl D.L) = Equiv.refl _ := by
      ext a; rcases a with ⟨v, i⟩ | l <;> rfl
    rw [h, Diagram.map_refl]
  · have hm : (D.legs x).map (Equiv.refl D.L) = D.legs x := by simp
    rw [hm]
    split_ifs
    exacts [List.IsRotated.refl _, rfl]

/-- The identification of chord diagrams is symmetric. -/
theorem Iso.symm {closed : X → Bool} {D E : ListedDiagram X} (h : Iso closed D E) :
    Iso closed E D := by
  obtain ⟨f, g, hG, hl⟩ := h
  refine ⟨f.symm, g.symm, ?_, fun x => ?_⟩
  · rw [hG, Diagram.map_map]
    have h1 : (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).trans
        (Equiv.sumCongr (Equiv.prodCongr f.symm (Equiv.refl (Fin 3))) g.symm) = Equiv.refl _ := by
      ext a; rcases a with ⟨v, i⟩ | l <;> simp
    rw [h1, Diagram.map_refl]
  · have hx := hl x
    have hm : ((D.legs x).map g).map g.symm = D.legs x := by simp
    split_ifs with hc
    · rw [if_pos hc] at hx
      have := (hx.map g.symm).symm
      rwa [hm] at this
    · rw [if_neg hc] at hx
      rw [hx, hm]

/-- The identification of chord diagrams is transitive. -/
theorem Iso.trans {closed : X → Bool} {D E F : ListedDiagram X} (h : Iso closed D E)
    (h' : Iso closed E F) : Iso closed D F := by
  obtain ⟨f, g, hG, hl⟩ := h
  obtain ⟨f', g', hG', hl'⟩ := h'
  refine ⟨f.trans f', g.trans g', ?_, fun x => ?_⟩
  · rw [hG', hG, Diagram.map_map]
    congr 1
    ext a; rcases a with ⟨v, i⟩ | l <;> rfl
  · have hx := hl x
    have hx' := hl' x
    have hm : (D.legs x).map (g.trans g') = ((D.legs x).map g).map g' := by simp
    split_ifs with hc
    · rw [if_pos hc] at hx hx'
      rw [hm]
      exact hx'.trans (hx.map g')
    · rw [if_neg hc] at hx hx'
      rw [hm, hx', hx]

/-- The chord diagram with the same dashed graph in which the univalent vertices on each
component are met in another order. -/
def withLegs (D : ListedDiagram X) (legs : X → List D.L) (h : ∀ x, (legs x).Perm (D.legs x)) :
    ListedDiagram X :=
  .ofNames D.names (graph := D.graph) (legs := legs)
    (legs_nodup := fun x => (h x).nodup_iff.mpr (D.legs_nodup x))
    (legs_disjoint := fun x y hxy a ha hb =>
      D.legs_disjoint x y hxy ((h x).mem_iff.mp ha) ((h y).mem_iff.mp hb))
    (legs_cover := fun l => by
      obtain ⟨x, hx⟩ := D.legs_cover l
      exact ⟨x, (h x).mem_iff.mpr hx⟩)

/-- Starting the list of the univalent vertices of a circle at another point, and keeping the
lists on the intervals, gives an identified diagram. -/
theorem iso_withLegs {closed : X → Bool} (D : ListedDiagram X) (legs : X → List D.L)
    (h : ∀ x, (legs x).Perm (D.legs x))
    (h' : ∀ x, if closed x then (legs x).IsRotated (D.legs x) else legs x = D.legs x) :
    Iso closed D (D.withLegs legs h) := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun x => ?_⟩
  · have h1 : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3)))
        (Equiv.refl D.L) = Equiv.refl _ := by
      ext a; rcases a with ⟨v, i⟩ | l <;> rfl
    show D.graph = D.graph.map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L))
    rw [h1, Diagram.map_refl]
  · have hm : (D.legs x).map (Equiv.refl D.L) = D.legs x := by simp
    show if closed x then (legs x).IsRotated ((D.legs x).map (Equiv.refl D.L))
      else legs x = (D.legs x).map (Equiv.refl D.L)
    rw [hm]
    exact h' x

end ListedDiagram

namespace SupportSpace

variable {k : Type*} [CommRing k] {X : Type} {closed : X → Bool}

theorem mk_surjective : Function.Surjective (mk k closed) :=
  Submodule.mkQ_surjective _

theorem mk_eq_zero_of_mem {r : ListedDiagram X →₀ k} (hr : r ∈ relators k closed) :
    mk k closed r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hr)

/-- Identified chord diagrams have the same class. -/
theorem of_iso {D E : ListedDiagram X} (h : ListedDiagram.Iso closed D E) :
    of k closed E = of k closed D := by
  rw [of, of, ← sub_eq_zero, ← map_sub]
  exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inl ⟨D, E, h, rfl⟩)))

/-- AS: reversing the cyclic order at a trivalent vertex changes the sign of the class. -/
theorem of_swapSlots (D : ListedDiagram X) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    of k closed (D.swapSlots v i j) = - of k closed D := by
  rw [of, of, eq_neg_iff_add_eq_zero, ← map_add]
  exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inr ⟨D, v, i, j, hij, rfl⟩)))

/-- IHX, `I = H - X`, for an edge joining slot `0` of `v` to slot `0` of another vertex `w`. -/
theorem of_ihx (D : ListedDiagram X) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k closed D = of k closed (D.ihxH v w) - of k closed (D.ihxX v w) := by
  have h := mk_eq_zero_of_mem (k := k) (closed := closed)
    (Or.inl (Or.inr ⟨D, v, w, hvw, hD, rfl⟩))
  rw [map_add, map_sub] at h
  rw [of, of, of, eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
  exact add_sub_right_comm _ _ _

/-- STU, `S = T - U`, for two univalent vertices that follow each other on a component. -/
theorem of_stu (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    of k closed (D.fuse p q hpq) = of k closed D - of k closed (D.permLegs (Equiv.swap p q)) := by
  have h := mk_eq_zero_of_mem (k := k) (closed := closed)
    (Or.inr ⟨D, x, l₁, l₂, p, q, hpq, hl, rfl⟩)
  rw [map_add, map_sub] at h
  rw [of, of, of, eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
  exact add_sub_right_comm _ _ _

/-- The diagram `H` of an IHX relation has the class of the diagram in which the slots `2` of the
two vertices have exchanged their partners. -/
theorem of_ihxH (D : ListedDiagram X) (v w : D.V) :
    of k closed (D.ihxH v w)
      = of k closed (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  have h1 := of_swapSlots (k := k) (closed := closed)
    ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).swapSlots v 1 2) w
    (i := 1) (j := 2) (by decide)
  have h2 := of_swapSlots (k := k) (closed := closed)
    (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) v (i := 1) (j := 2) (by decide)
  rw [ListedDiagram.ihxH, h1, h2, neg_neg]

/-- The diagram `X` of an IHX relation has the opposite of the class of the diagram in which slot
`2` of the first vertex and slot `1` of the second have exchanged their partners. -/
theorem of_ihxX (D : ListedDiagram X) (v w : D.V) :
    of k closed (D.ihxX v w)
      = - of k closed (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) :=
  of_swapSlots (k := k) (closed := closed)
    (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) w (i := 1) (j := 2) (by decide)

/-- IHX in the form of a sum: the class of a diagram with an edge joining slot `0` of `v` to slot
`0` of `w` is the sum of the classes of the two diagrams in which slot `2` of `v` has exchanged
partners with slot `1`, respectively slot `2`, of `w`. -/
theorem of_ihx_add (D : ListedDiagram X) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k closed D = of k closed (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
      + of k closed (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  rw [of_ihx D hvw hD, of_ihxH, of_ihxX, sub_neg_eq_add, add_comm]

section lift

variable {M : Type*} [AddCommGroup M] [Module k M]

@[simp]
theorem lift_of (f : ListedDiagram X → M) (hiso) (has) (hihx) (hstu) (D : ListedDiagram X) :
    lift (k := k) (closed := closed) f hiso has hihx hstu (of k closed D) = f D := by
  change (Finsupp.lift M k (ListedDiagram X) f) (single D 1) = f D
  simp

end lift

theorem induction_on {P : SupportSpace k closed → Prop} (a : SupportSpace k closed) (h0 : P 0)
    (hof : ∀ D, P (of k closed D)) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : k) a, P a → P (r • a)) : P a := by
  obtain ⟨y, rfl⟩ := mk_surjective a
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact h0
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | single D r =>
    have := hsmul r _ (hof D)
    rwa [of, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at this

/-- Two linear maps out of the space of chord diagrams that agree on all diagrams are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module k M] {f g : SupportSpace k closed →ₗ[k] M}
    (h : ∀ D, f (of k closed D) = g (of k closed D)) : f = g := by
  ext a
  induction a using induction_on with
  | h0 => simp
  | hof D => exact h D
  | hadd a b ha hb => simp [ha, hb]
  | hsmul r a ha => simp [ha]

/-- The class of a chord diagram lies in the part of its degree. -/
theorem of_mem_degreePart (D : ListedDiagram X) :
    of k closed D ∈ degreePart k closed D.degree :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- A linear map that vanishes on the classes of the chord diagrams of degree `n` vanishes on the
part of degree `n`. -/
theorem eq_zero_of_mem_degreePart {M : Type*} [AddCommGroup M] [Module k M]
    (f : SupportSpace k closed →ₗ[k] M) {n : ℕ}
    (hf : ∀ D : ListedDiagram X, D.degree = n → f (of k closed D) = 0)
    {a : SupportSpace k closed} (ha : a ∈ degreePart k closed n) : f a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    exact hf D hD
  | zero => exact map_zero f
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- The classes of the chord diagrams span the space. -/
theorem span_range_of : Submodule.span k (Set.range (of k closed)) = ⊤ := by
  have key : ∀ a : SupportSpace k closed, a ∈ Submodule.span k (Set.range (of k closed)) := by
    intro a
    induction a using induction_on with
    | h0 => exact Submodule.zero_mem _
    | hof D => exact Submodule.subset_span ⟨D, rfl⟩
    | hadd a b ha hb => exact Submodule.add_mem _ ha hb
    | hsmul r a ha => exact Submodule.smul_mem _ r ha
  exact eq_top_iff.mpr fun a _ => key a

/-! ### The grading -/

/-- Identified chord diagrams have the same degree. -/
theorem degree_eq_of_iso {D E : ListedDiagram X} (h : ListedDiagram.Iso closed D E) :
    E.degree = D.degree := by
  obtain ⟨f, g, -, -⟩ := h
  unfold ListedDiagram.degree
  rw [Fintype.card_congr f, Fintype.card_congr g]

/-- Merging two univalent vertices at a new trivalent vertex keeps the degree. -/
theorem degree_fuse (D : ListedDiagram X) {p q : D.L} (hpq : p ≠ q) :
    (D.fuse p q hpq).degree = D.degree := by
  have h1 : Fintype.card {l : D.L // l ≠ q} = Fintype.card D.L - 1 := by
    rw [Fintype.card_subtype_compl (· = q), Fintype.card_subtype_eq]
  have h2 : 0 < Fintype.card D.L := Fintype.card_pos_iff.mpr ⟨q⟩
  change (Fintype.card (Option D.V) + Fintype.card {l : D.L // l ≠ q}) / 2
    = (Fintype.card D.V + Fintype.card D.L) / 2
  rw [Fintype.card_option, h1]
  congr 1
  omega

variable (k closed) in
/-- The projection onto the part of degree `n`: the class of a chord diagram of degree `n` is
kept and the classes of the diagrams of other degrees go to zero. It exists because every
instance of AS, IHX and STU involves diagrams of one degree only. -/
def degreeProj (n : ℕ) : SupportSpace k closed →ₗ[k] SupportSpace k closed :=
  lift (fun D => if D.degree = n then of k closed D else 0)
    (fun D E h => by
      rw [degree_eq_of_iso h]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      change (if D.degree = n then of k closed (D.swapSlots v i j) else 0)
        = -(if D.degree = n then of k closed D else 0)
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hvw hD => by
      change (if D.degree = n then of k closed D else 0)
        = (if D.degree = n then of k closed (D.ihxH v w) else 0)
          - (if D.degree = n then of k closed (D.ihxX v w) else 0)
      split_ifs
      · exact of_ihx D hvw hD
      · exact (sub_zero 0).symm)
    (fun D x l₁ l₂ p q hpq hl => by
      rw [degree_fuse]
      change (if D.degree = n then of k closed (D.fuse p q hpq) else 0)
        = (if D.degree = n then of k closed D else 0)
          - (if D.degree = n then of k closed (D.permLegs (Equiv.swap p q)) else 0)
      split_ifs
      · exact of_stu D hpq hl
      · exact (sub_zero 0).symm)

theorem degreeProj_of (n : ℕ) (D : ListedDiagram X) :
    degreeProj k closed n (of k closed D) = if D.degree = n then of k closed D else 0 :=
  lift_of _ _ _ _ _ D

/-- Every element is a sum of homogeneous elements. -/
theorem iSup_degreePart : ⨆ n, degreePart k closed n = ⊤ := by
  rw [eq_top_iff, ← span_range_of, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  exact Submodule.mem_iSup_of_mem D.degree (of_mem_degreePart D)

/-- The parts of different degrees are independent. -/
theorem iSupIndep_degreePart : iSupIndep (degreePart k closed) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro a ha ha'
  have h1 : ∀ b ∈ degreePart k closed n, degreeProj k closed n b = b := by
    intro b hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨D, hD, rfl⟩
      rw [degreeProj_of, if_pos hD]
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add, ha, hb]
    · intro r a _ ha
      rw [map_smul, ha]
  have h2 : (⨆ j, ⨆ (_ : j ≠ n), degreePart k closed j)
      ≤ LinearMap.ker (degreeProj k closed n) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    rw [degreePart, Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, degreeProj_of, if_neg (hD ▸ hj)]
  rw [← h1 a ha]
  exact h2 ha'

/-! ### The indicator of a pattern of chords -/

open Classical in
/-- The linear form on the space of chord diagrams that is `1` on the diagrams without trivalent
vertices that show a pattern `P`, and `0` on all other diagrams. The pattern must be kept by the
identification of diagrams and by the exchange of two univalent vertices that follow each other
on a component. -/
def chordIndicator (P : ListedDiagram X → Prop)
    (hiso : ∀ D E, ListedDiagram.Iso closed D E → (P D ↔ P E))
    (hperm : ∀ (D : ListedDiagram X) (x : X) (l₁ l₂ : List D.L) (p q : D.L),
      D.legs x = l₁ ++ p :: q :: l₂ → (P D ↔ P (D.permLegs (Equiv.swap p q)))) :
    SupportSpace k closed →ₗ[k] k :=
  lift (fun D => if IsEmpty D.V ∧ P D then 1 else 0)
    (fun D E h => by
      obtain ⟨f, g, -, -⟩ := id h
      have hV : IsEmpty D.V ↔ IsEmpty E.V := f.isEmpty_congr
      simp only [hV, hiso D E h])
    (fun D v i j _ => by
      have h1 : ¬ IsEmpty D.V := not_isEmpty_iff.mpr ⟨v⟩
      have h2 : ¬ IsEmpty (D.swapSlots v i j).V := h1
      rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1), neg_zero])
    (fun D v w _ _ => by
      have h1 : ¬ IsEmpty D.V := not_isEmpty_iff.mpr ⟨v⟩
      have h2 : ¬ IsEmpty (D.ihxH v w).V := h1
      have h3 : ¬ IsEmpty (D.ihxX v w).V := h1
      rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1), if_neg (fun h => h3 h.1), sub_zero])
    (fun D x l₁ l₂ p q hpq hl => by
      have h1 : ¬ IsEmpty (D.fuse p q hpq).V := not_isEmpty_iff.mpr ⟨(none : Option D.V)⟩
      have h2 : IsEmpty (D.permLegs (Equiv.swap p q)).V ↔ IsEmpty D.V := Iff.rfl
      rw [if_neg (fun h => h1 h.1)]
      simp only [h2, ← hperm D x l₁ l₂ p q hl, sub_self])

open Classical in
theorem chordIndicator_of (P : ListedDiagram X → Prop) (hiso) (hperm) (D : ListedDiagram X) :
    chordIndicator (k := k) (closed := closed) P hiso hperm (of k closed D)
      = if IsEmpty D.V ∧ P D then 1 else 0 :=
  lift_of _ _ _ _ _ D

variable (k closed) in
open Classical in
/-- The linear form on the space of chord diagrams that is `1` on the diagrams without trivalent
vertices that have exactly `n` univalent vertices on the component `x`, and `0` on all other
diagrams. -/
def lengthIndicator (x : X) (n : ℕ) : SupportSpace k closed →ₗ[k] k :=
  chordIndicator (fun D => (D.legs x).length = n)
    (fun D E hDE => by
      obtain ⟨f, g, -, hl⟩ := hDE
      have hx := hl x
      have : (E.legs x).length = (D.legs x).length := by
        split_ifs at hx
        · rw [hx.perm.length_eq, List.length_map]
        · rw [hx, List.length_map]
      rw [this])
    (fun D y l₁ l₂ p q _ => by
      rw [show ((D.permLegs (Equiv.swap p q)).legs x).length = (D.legs x).length from
        List.length_map _])

open Classical in
theorem lengthIndicator_of (x : X) (n : ℕ) (D : ListedDiagram X) :
    lengthIndicator k closed x n (of k closed D)
      = if IsEmpty D.V ∧ (D.legs x).length = n then 1 else 0 := by
  rw [lengthIndicator, chordIndicator_of]
  by_cases h : IsEmpty D.V ∧ (D.legs x).length = n
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- The class of a chord diagram without trivalent vertices is not zero. -/
theorem of_ne_zero_of_isEmpty [Nontrivial k] (D : ListedDiagram X) (h : IsEmpty D.V) :
    of k closed D ≠ 0 := by
  intro h0
  have h1 := congrArg (chordIndicator (k := k) (closed := closed) (fun _ => True)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)) h0
  rw [chordIndicator_of, map_zero, if_pos ⟨h, trivial⟩] at h1
  exact one_ne_zero h1

/-! ### The part without univalent vertices -/

open Classical in
/-- The class, as a trivalent graph, of the dashed graph of a chord diagram without univalent
vertices; zero for a diagram that has univalent vertices. -/
def closedClass (k : Type*) [CommRing k] (D : ListedDiagram X) : Space k Empty :=
  if h : IsEmpty D.L then (D.graph.relabelLegs (@Equiv.equivEmpty D.L h)).cls k else 0

open Classical in
theorem closedClass_eq (D : ListedDiagram X) (h : IsEmpty D.L) :
    closedClass k D = (D.graph.relabelLegs (@Equiv.equivEmpty D.L h)).cls k :=
  dif_pos h

open Classical in
theorem closedClass_eq_zero (D : ListedDiagram X) (l : D.L) : closedClass k D = 0 :=
  dif_neg (not_isEmpty_iff.mpr ⟨l⟩)

theorem closedClass_conj_swap (D : ListedDiagram X) (a b : D.V × Fin 3) (h : IsEmpty D.L) :
    closedClass k (D.conj (Equiv.swap (Sum.inl a) (Sum.inl b)))
      = ((D.graph.relabelLegs (@Equiv.equivEmpty D.L h)).conj
          (Equiv.swap (Sum.inl a) (Sum.inl b))).cls k := by
  rw [closedClass_eq (D.conj (Equiv.swap (Sum.inl a) (Sum.inl b))) h,
    ← Diagram.relabelLegs_conj_swap]

theorem closedClass_swapSlots (D : ListedDiagram X) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    closedClass k (D.swapSlots v i j) = - closedClass k D := by
  by_cases h : IsEmpty D.L
  · rw [ListedDiagram.swapSlots, closedClass_conj_swap D _ _ h, closedClass_eq D h,
      Diagram.cls_swap_slots _ v hij]
  · obtain ⟨l⟩ := not_isEmpty_iff.mp h
    rw [closedClass_eq_zero (D.swapSlots v i j) l, closedClass_eq_zero D l, neg_zero]

/-- The linear map from the space of chord diagrams to the space of trivalent graphs that sends
a diagram without univalent vertices to its dashed graph and the other diagrams to zero. -/
def toClosed : SupportSpace k closed →ₗ[k] Space k Empty :=
  lift (closedClass k)
    (fun D E h => by
      obtain ⟨f, g, hg, -⟩ := id h
      by_cases hD : IsEmpty D.L
      · have hE : IsEmpty E.L := g.isEmpty_congr.mp hD
        rw [closedClass_eq E hE, closedClass_eq D hD, ← Diagram.cls_relabel (R := k) _ f, hg,
          Diagram.relabelLegs, Diagram.relabelLegs, Diagram.relabel, Diagram.map_map,
          Diagram.map_map]
        congr 2
        ext a
        rcases a with ⟨v, i⟩ | l
        · rfl
        · exact (hD.false l).elim
      · obtain ⟨l⟩ := not_isEmpty_iff.mp hD
        rw [closedClass_eq_zero E (g l), closedClass_eq_zero D l])
    (fun D v i j hij => closedClass_swapSlots D v hij)
    (fun D v w hvw hD => by
      have h1 := closedClass_swapSlots (k := k)
        ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).swapSlots v 1 2) w
        (i := 1) (j := 2) (by decide)
      have h2 := closedClass_swapSlots (k := k)
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) v (i := 1) (j := 2) (by decide)
      have h3 := closedClass_swapSlots (k := k)
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) w (i := 1) (j := 2) (by decide)
      rw [ListedDiagram.ihxH, ListedDiagram.ihxX, h1, h2, h3, neg_neg, sub_neg_eq_add]
      by_cases h : IsEmpty D.L
      · rw [closedClass_conj_swap D _ _ h, closedClass_conj_swap D _ _ h, closedClass_eq D h,
          add_comm]
        refine Diagram.cls_ihx _ hvw ?_
        rw [Diagram.relabelLegs_pair_inl, hD]
        rfl
      · obtain ⟨l⟩ := not_isEmpty_iff.mp h
        rw [closedClass_eq_zero D l,
          closedClass_eq_zero (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) l,
          closedClass_eq_zero (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) l,
          add_zero])
    (fun D x l₁ l₂ p q hpq _ => by
      rw [closedClass_eq_zero (D.fuse p q hpq) ⟨p, hpq⟩, closedClass_eq_zero D p,
        closedClass_eq_zero (D.permLegs (Equiv.swap p q)) p, sub_zero])

@[simp]
theorem toClosed_of (D : ListedDiagram X) :
    toClosed (closed := closed) (of k closed D) = closedClass k D :=
  lift_of _ _ _ _ _ D

/-- The chord diagram without univalent vertices on a trivalent graph is sent to the class of
that graph. -/
theorem toClosed_of_ofClosed {n : ℕ} (G : Diagram (Fin n) Empty) :
    toClosed (closed := closed) (of k closed (ListedDiagram.ofClosed X G)) = G.cls k := by
  rw [toClosed_of, closedClass_eq _ (inferInstanceAs (IsEmpty Empty))]
  congr 1
  ext a
  rcases a with p | l
  · rw [Diagram.relabelLegs_pair_inl]
    show Diagram.legEquiv (Fin n) _ (G.pair (Sum.inl p)) = G.pair (Sum.inl p)
    rcases G.pair (Sum.inl p) with q | l
    · rfl
    · exact l.elim
  · exact l.elim

/-! ### Diagrams with a univalent vertex in every component -/

/-- The linear map from the space of Jacobi diagrams on a skeleton, in which every component of
a diagram has a univalent vertex, to the space of chord diagrams with that support: a diagram is
sent to itself. -/
def ofTangle : TangleSpace k (skeletonKinds closed) →ₗ[k] SupportSpace k closed :=
  TangleSpace.lift (fun D => of k closed D.toSupport)
    (fun D E h => by
      obtain ⟨f, g, hg, hl⟩ := id h
      refine of_iso ⟨f, g, hg, fun x => ?_⟩
      have hx := hl x
      unfold skeletonKinds at hx
      cases hc : closed x <;> rw [hc] at hx <;>
        simp only [Bool.false_eq_true, if_false, if_true] <;> exact hx)
    (fun D v i j hij => of_swapSlots D.toSupport v hij)
    (fun D v w hD hvw => of_ihx_add D.toSupport hvw hD)
    (fun D x l₁ l₂ p q hpq _ hl => of_stu D.toSupport hpq hl)
    (fun D x ℓ hx _ => by
      cases hc : closed x <;> simp [skeletonKinds, hc] at hx)

@[simp]
theorem ofTangle_of (D : TangleDiagram X) :
    ofTangle (closed := closed) (TangleSpace.of k (skeletonKinds closed) D)
      = of k closed D.toSupport :=
  TangleSpace.lift_of _ _ _ _ _ _ D

end SupportSpace

end Jacobi

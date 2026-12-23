import Canon.Jacobi.BasedSpace
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.BasedDiagrams

/-!
# Lemmas on the space of Jacobi diagrams based on a skeleton and a set of asterisks

The universal property of `Jacobi.BasedSpace k closed Y`, its relations in the form of
identities between classes, the grading by the degree, linear forms that count diagrams without
trivalent vertices, the comparison with the space of chord diagrams on the skeleton, and the
signed count of the tripods whose three legs carry three given labels.
-/

noncomputable section

namespace Jacobi

open Finsupp

namespace ListedDiagram

variable {X Y : Type}

/-- A diagram based on `X ∪ Y` is identified with itself. -/
theorem BasedIso.refl (closed : X → Bool) (D : ListedDiagram (X ⊕ Y)) : BasedIso closed D D := by
  have hm : ∀ s, (D.legs s).map (Equiv.refl D.L) = D.legs s := fun s => by simp
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun x => ?_, fun y => ?_⟩
  · have h : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3)))
        (Equiv.refl D.L) = Equiv.refl _ := by
      ext a; rcases a with ⟨v, i⟩ | l <;> rfl
    rw [h, Diagram.map_refl]
  · rw [hm]
    split_ifs
    exacts [List.IsRotated.refl _, rfl]
  · rw [hm]

/-- Listing the univalent vertices in another way, a rotation on the circles of the skeleton and
any order at the labels, gives an identified diagram. -/
theorem basedIso_withLegs {closed : X → Bool} (D : ListedDiagram (X ⊕ Y))
    (legs : X ⊕ Y → List D.L) (h : ∀ s, (legs s).Perm (D.legs s))
    (h' : ∀ x, if closed x then (legs (Sum.inl x)).IsRotated (D.legs (Sum.inl x))
      else legs (Sum.inl x) = D.legs (Sum.inl x)) :
    BasedIso closed D (D.withLegs legs h) := by
  have hm : ∀ s, (D.legs s).map (Equiv.refl D.L) = D.legs s := fun s => by simp
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun x => ?_, fun y => ?_⟩
  · have h1 : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3)))
        (Equiv.refl D.L) = Equiv.refl _ := by
      ext a; rcases a with ⟨v, i⟩ | l <;> rfl
    show D.graph = D.graph.map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L))
    rw [h1, Diagram.map_refl]
  · show if closed x then (legs (Sum.inl x)).IsRotated ((D.legs (Sum.inl x)).map (Equiv.refl D.L))
      else legs (Sum.inl x) = (D.legs (Sum.inl x)).map (Equiv.refl D.L)
    rw [hm]
    exact h' x
  · show (legs (Sum.inr y)).Perm ((D.legs (Sum.inr y)).map (Equiv.refl D.L))
    rw [hm]
    exact h (Sum.inr y)

end ListedDiagram

namespace BasedSpace

variable {k : Type*} [CommRing k] {X : Type} {closed : X → Bool} {Y : Type}

theorem mk_surjective : Function.Surjective (mk k closed Y) :=
  Submodule.mkQ_surjective _

theorem mk_eq_zero_of_mem {r : ListedDiagram (X ⊕ Y) →₀ k} (hr : r ∈ relators k closed Y) :
    mk k closed Y r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hr)

/-- Identified diagrams have the same class. -/
theorem of_iso {D E : ListedDiagram (X ⊕ Y)} (h : ListedDiagram.BasedIso closed D E) :
    of k closed Y E = of k closed Y D := by
  rw [of, of, ← sub_eq_zero, ← map_sub]
  exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inl ⟨D, E, h, rfl⟩)))

/-- AS: reversing the cyclic order at a trivalent vertex changes the sign of the class. -/
theorem of_swapSlots (D : ListedDiagram (X ⊕ Y)) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    of k closed Y (D.swapSlots v i j) = - of k closed Y D := by
  rw [of, of, eq_neg_iff_add_eq_zero, ← map_add]
  exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inr ⟨D, v, i, j, hij, rfl⟩)))

/-- IHX, `I = H - X`, for an edge joining slot `0` of `v` to slot `0` of another vertex `w`. -/
theorem of_ihx (D : ListedDiagram (X ⊕ Y)) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k closed Y D = of k closed Y (D.ihxH v w) - of k closed Y (D.ihxX v w) := by
  have h : mk k closed Y (single D 1 - single (D.ihxH v w) 1 + single (D.ihxX v w) 1) = 0 :=
    mk_eq_zero_of_mem (Or.inl (Or.inr ⟨D, v, w, hvw, hD, rfl⟩))
  rw [map_add, map_sub] at h
  rw [of, of, of, ← sub_eq_zero, ← h]
  abel

/-- STU, `S = T - U`, at two univalent vertices that follow each other on a component of the
skeleton. -/
theorem of_stu (D : ListedDiagram (X ⊕ Y)) {x : X} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hl : D.legs (Sum.inl x) = l₁ ++ p :: q :: l₂) :
    of k closed Y (D.fuse p q hpq)
      = of k closed Y D - of k closed Y (D.permLegs (Equiv.swap p q)) := by
  have h : mk k closed Y (single (D.fuse p q hpq) 1 - single D 1
      + single (D.permLegs (Equiv.swap p q)) 1) = 0 :=
    mk_eq_zero_of_mem (Or.inr ⟨D, x, l₁, l₂, p, q, hpq, hl, rfl⟩)
  rw [map_add, map_sub] at h
  rw [of, of, of, ← sub_eq_zero, ← h]
  abel

section lift

variable {M : Type*} [AddCommGroup M] [Module k M]

variable (k closed Y) in
/-- A linear map out of the space `A^f(X ∪ Y)` is given by a function on the diagrams based on
`X ∪ Y` that takes equal values on identified diagrams and respects the relations AS, IHX
(`I = H - X`) and STU (`S = T - U`, on the skeleton). -/
def lift (f : ListedDiagram (X ⊕ Y) → M)
    (hiso : ∀ D E, ListedDiagram.BasedIso closed D E → f E = f D)
    (has : ∀ (D : ListedDiagram (X ⊕ Y)) (v : D.V) (i j : Fin 3), i ≠ j →
      f (D.swapSlots v i j) = - f D)
    (hihx : ∀ (D : ListedDiagram (X ⊕ Y)) (v w : D.V), v ≠ w →
      D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → f D = f (D.ihxH v w) - f (D.ihxX v w))
    (hstu : ∀ (D : ListedDiagram (X ⊕ Y)) (x : X) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      D.legs (Sum.inl x) = l₁ ++ p :: q :: l₂ →
      f (D.fuse p q hpq) = f D - f (D.permLegs (Equiv.swap p q))) :
    BasedSpace k closed Y →ₗ[k] M :=
  Submodule.liftQ _ (Finsupp.lift M k (ListedDiagram (X ⊕ Y)) f) <| by
    rw [Submodule.span_le]
    rintro r (((⟨D, E, h, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hvw, hD, rfl⟩) |
      ⟨D, x, l₁, l₂, p, q, hpq, hl, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, hiso D E h, sub_self]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, has D v i j hij, neg_add_cancel]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul]
      rw [hihx D v w hvw hD, sub_sub_cancel_left, neg_add_cancel]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, hstu D x l₁ l₂ p q hpq hl]
      rw [sub_right_comm, sub_self, zero_sub, neg_add_cancel]

@[simp]
theorem lift_of (f : ListedDiagram (X ⊕ Y) → M) (hiso) (has) (hihx) (hstu)
    (D : ListedDiagram (X ⊕ Y)) :
    lift k closed Y f hiso has hihx hstu (of k closed Y D) = f D := by
  change (Finsupp.lift M k (ListedDiagram (X ⊕ Y)) f) (single D 1) = f D
  simp

end lift

theorem induction_on {P : BasedSpace k closed Y → Prop} (a : BasedSpace k closed Y) (h0 : P 0)
    (hof : ∀ D, P (of k closed Y D)) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : k) a, P a → P (r • a)) : P a := by
  obtain ⟨y, rfl⟩ := mk_surjective a
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact h0
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | single D r =>
    have := hsmul r _ (hof D)
    rwa [of, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at this

/-- Two linear maps out of the space of diagrams that agree on all diagrams are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module k M] {f g : BasedSpace k closed Y →ₗ[k] M}
    (h : ∀ D, f (of k closed Y D) = g (of k closed Y D)) : f = g := by
  ext a
  induction a using induction_on with
  | h0 => simp
  | hof D => exact h D
  | hadd a b ha hb => simp [ha, hb]
  | hsmul r a ha => simp [ha]

/-- The class of a diagram lies in the part of its degree. -/
theorem of_mem_degreePart (D : ListedDiagram (X ⊕ Y)) :
    of k closed Y D ∈ degreePart k closed Y D.degree :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- A linear map that vanishes on the classes of the diagrams of degree `n` vanishes on the part
of degree `n`. -/
theorem eq_zero_of_mem_degreePart {M : Type*} [AddCommGroup M] [Module k M]
    (f : BasedSpace k closed Y →ₗ[k] M) {n : ℕ}
    (hf : ∀ D : ListedDiagram (X ⊕ Y), D.degree = n → f (of k closed Y D) = 0)
    {a : BasedSpace k closed Y} (ha : a ∈ degreePart k closed Y n) : f a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    exact hf D hD
  | zero => exact map_zero f
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- The classes of the diagrams span the space. -/
theorem span_range_of : Submodule.span k (Set.range (of k closed Y)) = ⊤ := by
  have key : ∀ a : BasedSpace k closed Y, a ∈ Submodule.span k (Set.range (of k closed Y)) := by
    intro a
    induction a using induction_on with
    | h0 => exact Submodule.zero_mem _
    | hof D => exact Submodule.subset_span ⟨D, rfl⟩
    | hadd a b ha hb => exact Submodule.add_mem _ ha hb
    | hsmul r a ha => exact Submodule.smul_mem _ r ha
  exact eq_top_iff.mpr fun a _ => key a

/-! ### The grading -/

/-- Identified diagrams have the same degree. -/
theorem degree_eq_of_basedIso {D E : ListedDiagram (X ⊕ Y)}
    (h : ListedDiagram.BasedIso closed D E) : E.degree = D.degree := by
  obtain ⟨f, g, -, -⟩ := h
  unfold ListedDiagram.degree
  rw [Fintype.card_congr f, Fintype.card_congr g]

variable (k closed Y) in
/-- The projection onto the part of degree `n`: the class of a diagram of degree `n` is kept and
the classes of the diagrams of other degrees go to zero. It exists because every instance of
AS, IHX and STU involves diagrams of one degree only. -/
def degreeProj (n : ℕ) : BasedSpace k closed Y →ₗ[k] BasedSpace k closed Y :=
  lift k closed Y (fun D => if D.degree = n then of k closed Y D else 0)
    (fun D E h => by
      rw [degree_eq_of_basedIso h]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      change (if D.degree = n then of k closed Y (D.swapSlots v i j) else 0)
        = -(if D.degree = n then of k closed Y D else 0)
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hvw hD => by
      change (if D.degree = n then of k closed Y D else 0)
        = (if D.degree = n then of k closed Y (D.ihxH v w) else 0)
          - (if D.degree = n then of k closed Y (D.ihxX v w) else 0)
      split_ifs
      · exact of_ihx D hvw hD
      · exact (sub_zero 0).symm)
    (fun D x l₁ l₂ p q hpq hl => by
      rw [SupportSpace.degree_fuse]
      change (if D.degree = n then of k closed Y (D.fuse p q hpq) else 0)
        = (if D.degree = n then of k closed Y D else 0)
          - (if D.degree = n then of k closed Y (D.permLegs (Equiv.swap p q)) else 0)
      split_ifs
      · exact of_stu D hpq hl
      · exact (sub_zero 0).symm)

theorem degreeProj_of (n : ℕ) (D : ListedDiagram (X ⊕ Y)) :
    degreeProj k closed Y n (of k closed Y D) = if D.degree = n then of k closed Y D else 0 :=
  lift_of _ _ _ _ _ D

/-- The projection onto the part of degree `n` keeps the elements of degree `n`. -/
theorem degreeProj_of_mem {n : ℕ} {a : BasedSpace k closed Y} (ha : a ∈ degreePart k closed Y n) :
    degreeProj k closed Y n a = a := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D, hD, rfl⟩
    rw [degreeProj_of, if_pos hD]
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro r a _ ha
    rw [map_smul, ha]

/-- The projection onto the part of degree `n` kills the elements of another degree. -/
theorem degreeProj_of_mem_ne {n j : ℕ} (hj : j ≠ n) {a : BasedSpace k closed Y}
    (ha : a ∈ degreePart k closed Y j) : degreeProj k closed Y n a = 0 :=
  eq_zero_of_mem_degreePart _ (fun D hD => by rw [degreeProj_of, if_neg (hD ▸ hj)]) ha

/-- Every element is a sum of homogeneous elements. -/
theorem iSup_degreePart : ⨆ n, degreePart k closed Y n = ⊤ := by
  rw [eq_top_iff, ← span_range_of, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  exact Submodule.mem_iSup_of_mem D.degree (of_mem_degreePart D)

/-- The parts of different degrees are independent. -/
theorem iSupIndep_degreePart : iSupIndep (degreePart k closed Y) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro a ha ha'
  have h2 : (⨆ j, ⨆ (_ : j ≠ n), degreePart k closed Y j)
      ≤ LinearMap.ker (degreeProj k closed Y n) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro b hb
    exact degreeProj_of_mem_ne hj hb
  rw [← degreeProj_of_mem ha]
  exact h2 ha'

/-! ### Counting the diagrams without trivalent vertices -/

open Classical in
variable (k closed Y) in
/-- The linear form on the space of diagrams that is `1` on the diagrams without trivalent
vertices that show a pattern `P`, and `0` on all other diagrams. The pattern must be kept by the
identification of diagrams and by the exchange of two univalent vertices that follow each other
on a component of the skeleton. -/
def chordIndicator (P : ListedDiagram (X ⊕ Y) → Prop)
    (hiso : ∀ D E, ListedDiagram.BasedIso closed D E → (P D ↔ P E))
    (hperm : ∀ (D : ListedDiagram (X ⊕ Y)) (x : X) (l₁ l₂ : List D.L) (p q : D.L),
      D.legs (Sum.inl x) = l₁ ++ p :: q :: l₂ → (P D ↔ P (D.permLegs (Equiv.swap p q)))) :
    BasedSpace k closed Y →ₗ[k] k :=
  lift k closed Y (fun D => if IsEmpty D.V ∧ P D then 1 else 0)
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
theorem chordIndicator_of (P : ListedDiagram (X ⊕ Y) → Prop) (hiso) (hperm)
    (D : ListedDiagram (X ⊕ Y)) :
    chordIndicator k closed Y P hiso hperm (of k closed Y D)
      = if IsEmpty D.V ∧ P D then 1 else 0 :=
  lift_of _ _ _ _ _ D

/-- Identified diagrams have as many univalent vertices at each place. -/
theorem length_legs_of_basedIso {D E : ListedDiagram (X ⊕ Y)}
    (h : ListedDiagram.BasedIso closed D E) (s : X ⊕ Y) :
    (E.legs s).length = (D.legs s).length := by
  obtain ⟨f, g, -, hx, hy⟩ := h
  rcases s with x | y
  · have h1 := hx x
    split_ifs at h1
    · rw [h1.perm.length_eq, List.length_map]
    · rw [h1, List.length_map]
  · rw [(hy y).length_eq, List.length_map]

open Classical in
variable (k closed Y) in
/-- The linear form on the space of diagrams that is `1` on the diagrams without trivalent
vertices that have exactly `n` univalent vertices at the place `s`, a component of the skeleton
or a label, and `0` on all other diagrams. -/
def lengthIndicator (s : X ⊕ Y) (n : ℕ) : BasedSpace k closed Y →ₗ[k] k :=
  chordIndicator k closed Y (fun D => (D.legs s).length = n)
    (fun D E hDE => by rw [length_legs_of_basedIso hDE s])
    (fun D y l₁ l₂ p q _ => by
      rw [show ((D.permLegs (Equiv.swap p q)).legs s).length = (D.legs s).length from
        List.length_map _])

open Classical in
theorem lengthIndicator_of (s : X ⊕ Y) (n : ℕ) (D : ListedDiagram (X ⊕ Y)) :
    lengthIndicator k closed Y s n (of k closed Y D)
      = if IsEmpty D.V ∧ (D.legs s).length = n then 1 else 0 := by
  rw [lengthIndicator, chordIndicator_of]
  by_cases h : IsEmpty D.V ∧ (D.legs s).length = n
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- The class of a diagram without trivalent vertices is not zero. -/
theorem of_ne_zero_of_isEmpty [Nontrivial k] (D : ListedDiagram (X ⊕ Y)) (h : IsEmpty D.V) :
    of k closed Y D ≠ 0 := by
  intro h0
  have h1 := congrArg (chordIndicator k closed Y (fun _ => True)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)) h0
  rw [chordIndicator_of, map_zero, if_pos ⟨h, trivial⟩] at h1
  exact one_ne_zero h1

end BasedSpace

/-! ### Diagrams without labelled univalent vertices -/

namespace ListedDiagram

variable {X Y : Type}

theorem basedIso_based {closed : X → Bool} {D E : ListedDiagram X} (h : Iso closed D E) :
    BasedIso closed (D.based Y) (E.based Y) := by
  obtain ⟨f, g, hg, hl⟩ := h
  exact ⟨f, g, hg, hl, fun _ => List.Perm.refl _⟩

/-- Identified diagrams have labelled univalent vertices together. -/
theorem BasedIso.legs_eq_nil_iff {closed : X → Bool} {D E : ListedDiagram (X ⊕ Y)}
    (h : BasedIso closed D E) :
    (∀ y, E.legs (Sum.inr y) = []) ↔ ∀ y, D.legs (Sum.inr y) = [] := by
  obtain ⟨f, g, -, -, hy⟩ := h
  refine forall_congr' fun y => ?_
  constructor
  · intro hE
    have := hy y
    rw [hE] at this
    exact List.map_eq_nil_iff.1 (List.Perm.nil_eq this).symm
  · intro hD
    have := hy y
    rw [hD] at this
    exact List.Perm.eq_nil this

end ListedDiagram

namespace BasedSpace

variable {k : Type*} [CommRing k] {X : Type} {closed : X → Bool} {Y : Type}

theorem of_based_swapSlots (D : ListedDiagram X) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    of k closed Y ((D.swapSlots v i j).based Y) = -of k closed Y (D.based Y) := by
  rw [ListedDiagram.based_swapSlots]
  exact of_swapSlots (D.based Y) v hij

theorem of_based_ihx (D : ListedDiagram X) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k closed Y (D.based Y) =
      of k closed Y ((D.ihxH v w).based Y) - of k closed Y ((D.ihxX v w).based Y) := by
  rw [ListedDiagram.based_ihxH, ListedDiagram.based_ihxX]
  exact of_ihx (D.based Y) hvw hD

theorem of_based_stu (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    of k closed Y ((D.fuse p q hpq).based Y) =
      of k closed Y (D.based Y) - of k closed Y ((D.permLegs (Equiv.swap p q)).based Y) := by
  rw [ListedDiagram.based_fuse, ListedDiagram.based_permLegs]
  exact of_stu (D.based Y) (x := x) (l₁ := l₁) (l₂ := l₂) hpq hl

variable (k closed Y) in
/-- The linear map from the space of chord diagrams with support the skeleton to the space of
diagrams based on the skeleton and a set of labels: a diagram is sent to itself, with no
labelled univalent vertex. -/
def ofSupport : SupportSpace k closed →ₗ[k] BasedSpace k closed Y :=
  SupportSpace.lift (fun D => of k closed Y (D.based Y))
    (fun _ _ h => of_iso (ListedDiagram.basedIso_based h))
    (fun D v _ _ hij => of_based_swapSlots D v hij)
    (fun D _ _ hvw hD => of_based_ihx D hvw hD)
    (fun D _ _ _ _ _ hpq hl => of_based_stu D hpq hl)

@[simp]
theorem ofSupport_of (D : ListedDiagram X) :
    ofSupport k closed Y (SupportSpace.of k closed D) = of k closed Y (D.based Y) :=
  SupportSpace.lift_of _ _ _ _ _ D

open Classical in
variable (k closed) in
/-- The class, in the space of chord diagrams with support the skeleton, of a diagram without
labelled univalent vertices, and zero for the other diagrams. -/
def unbasedClass (D : ListedDiagram (X ⊕ Y)) : SupportSpace k closed :=
  if h : ∀ y, D.legs (Sum.inr y) = [] then SupportSpace.of k closed (D.unbased h) else 0

theorem unbasedClass_eq (D : ListedDiagram (X ⊕ Y)) (h : ∀ y, D.legs (Sum.inr y) = []) :
    unbasedClass k closed D = SupportSpace.of k closed (D.unbased h) := by
  rw [unbasedClass, dif_pos h]

theorem unbasedClass_eq_zero (D : ListedDiagram (X ⊕ Y)) (h : ¬ ∀ y, D.legs (Sum.inr y) = []) :
    unbasedClass k closed D = 0 := by
  rw [unbasedClass, dif_neg h]

theorem unbasedClass_iso {D E : ListedDiagram (X ⊕ Y)} (h : ListedDiagram.BasedIso closed D E) :
    unbasedClass k closed E = unbasedClass k closed D := by
  by_cases hD : ∀ y, D.legs (Sum.inr y) = []
  · rw [unbasedClass_eq D hD, unbasedClass_eq E (h.legs_eq_nil_iff.2 hD)]
    obtain ⟨f, g, hg, hl, -⟩ := h
    exact SupportSpace.of_iso ⟨f, g, hg, hl⟩
  · rw [unbasedClass_eq_zero D hD, unbasedClass_eq_zero E fun hE => hD (h.legs_eq_nil_iff.1 hE)]

theorem unbasedClass_swapSlots (D : ListedDiagram (X ⊕ Y)) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) :
    unbasedClass k closed (D.swapSlots v i j) = -unbasedClass k closed D := by
  by_cases hD : ∀ y, D.legs (Sum.inr y) = []
  · rw [unbasedClass_eq D hD, unbasedClass_eq (D.swapSlots v i j) hD,
      ListedDiagram.unbased_swapSlots]
    exact SupportSpace.of_swapSlots (D.unbased hD) v hij
  · rw [unbasedClass_eq_zero D hD, unbasedClass_eq_zero (D.swapSlots v i j) hD, neg_zero]

theorem unbasedClass_ihx (D : ListedDiagram (X ⊕ Y)) {v w : D.V} (hvw : v ≠ w)
    (hp : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    unbasedClass k closed D =
      unbasedClass k closed (D.ihxH v w) - unbasedClass k closed (D.ihxX v w) := by
  by_cases hD : ∀ y, D.legs (Sum.inr y) = []
  · rw [unbasedClass_eq D hD, unbasedClass_eq (D.ihxH v w) hD, unbasedClass_eq (D.ihxX v w) hD,
      ListedDiagram.unbased_ihxH, ListedDiagram.unbased_ihxX]
    exact SupportSpace.of_ihx (D.unbased hD) hvw hp
  · rw [unbasedClass_eq_zero D hD, unbasedClass_eq_zero (D.ihxH v w) hD,
      unbasedClass_eq_zero (D.ihxX v w) hD, sub_zero]

theorem unbasedClass_stu (D : ListedDiagram (X ⊕ Y)) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs (Sum.inl x) = l₁ ++ p :: q :: l₂) :
    unbasedClass k closed (D.fuse p q hpq) =
      unbasedClass k closed D - unbasedClass k closed (D.permLegs (Equiv.swap p q)) := by
  have hq : q ∈ D.legs (Sum.inl x) := by rw [hl]; simp
  have hσ : (∀ y, (D.permLegs (Equiv.swap p q)).legs (Sum.inr y) = []) ↔
      ∀ y, D.legs (Sum.inr y) = [] :=
    forall_congr' fun y => List.map_eq_nil_iff
  by_cases hD : ∀ y, D.legs (Sum.inr y) = []
  · rw [unbasedClass_eq D hD, unbasedClass_eq _ ((D.fuse_legs_eq_nil_iff hpq hq).2 hD),
      unbasedClass_eq _ (hσ.2 hD), ListedDiagram.unbased_fuse D hD,
      ListedDiagram.unbased_permLegs D hD]
    exact SupportSpace.of_stu (D.unbased hD) (x := x) (l₁ := l₁) (l₂ := l₂) hpq hl
  · rw [unbasedClass_eq_zero D hD,
      unbasedClass_eq_zero _ fun h => hD ((D.fuse_legs_eq_nil_iff hpq hq).1 h),
      unbasedClass_eq_zero _ fun h => hD (hσ.1 h), sub_zero]

variable (k closed Y) in
/-- The linear map from the space of diagrams based on the skeleton and a set of labels to the
space of chord diagrams with support the skeleton that keeps the diagrams without labelled
univalent vertices and sends the other diagrams to zero. -/
def toSupport : BasedSpace k closed Y →ₗ[k] SupportSpace k closed :=
  lift k closed Y (unbasedClass k closed) (fun _ _ h => unbasedClass_iso h)
    (fun D v _ _ hij => unbasedClass_swapSlots D v hij)
    (fun D _ _ hvw hp => unbasedClass_ihx D hvw hp)
    (fun D _ _ _ _ _ hpq hl => unbasedClass_stu D hpq hl)

theorem toSupport_of (D : ListedDiagram (X ⊕ Y)) (h : ∀ y, D.legs (Sum.inr y) = []) :
    toSupport k closed Y (of k closed Y D) = SupportSpace.of k closed (D.unbased h) := by
  rw [toSupport, lift_of, unbasedClass_eq D h]

/-- A diagram with a labelled univalent vertex is sent to zero. -/
theorem toSupport_of_ne (D : ListedDiagram (X ⊕ Y)) {y : Y} (h : D.legs (Sum.inr y) ≠ []) :
    toSupport k closed Y (of k closed Y D) = 0 := by
  rw [toSupport, lift_of, unbasedClass_eq_zero D fun h' => h (h' y)]

theorem toSupport_ofSupport (a : SupportSpace k closed) :
    toSupport k closed Y (ofSupport k closed Y a) = a := by
  induction a using SupportSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D =>
    rw [ofSupport_of,
      toSupport_of (D.based Y) (show ∀ y : Y, (D.based Y).legs (Sum.inr y) = [] from fun _ => rfl)]
    rfl
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]

/-- The space of chord diagrams with support the skeleton embeds in the space of diagrams based
on the skeleton and any set of labels. -/
theorem ofSupport_injective : Function.Injective (ofSupport k closed Y) :=
  Function.LeftInverse.injective toSupport_ofSupport

theorem ofSupport_toSupport [IsEmpty Y] (a : BasedSpace k closed Y) :
    ofSupport k closed Y (toSupport k closed Y a) = a := by
  induction a using induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D =>
    rw [toSupport_of D fun y => isEmptyElim y, ofSupport_of, ListedDiagram.based_unbased]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]

variable (k closed Y) in
/-- With no labels, the space of diagrams based on the skeleton is the space of chord diagrams
with support the skeleton. -/
def equivSupport [IsEmpty Y] : SupportSpace k closed ≃ₗ[k] BasedSpace k closed Y :=
  LinearEquiv.ofLinearMap (ofSupport k closed Y) (toSupport k closed Y)
    (LinearMap.ext ofSupport_toSupport) (LinearMap.ext toSupport_ofSupport)

/-- The map from the space of chord diagrams keeps the degree. -/
theorem ofSupport_mem_degreePart {n : ℕ} {a : SupportSpace k closed}
    (ha : a ∈ SupportSpace.degreePart k closed n) :
    ofSupport k closed Y a ∈ degreePart k closed Y n := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    rw [ofSupport_of]
    exact Submodule.subset_span ⟨D.based Y, hD, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

end BasedSpace

/-! ### Diagrams with a univalent vertex in every component -/

namespace BasedSpace

variable {k : Type*} [CommRing k] {X : Type} {closed : X → Bool} {Y : Type}

theorem of_ihxH (D : ListedDiagram (X ⊕ Y)) (v w : D.V) :
    of k closed Y (D.ihxH v w)
      = of k closed Y (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  have h1 := of_swapSlots (k := k) (closed := closed)
    ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).swapSlots v 1 2) w
    (i := 1) (j := 2) (by decide)
  have h2 := of_swapSlots (k := k) (closed := closed)
    (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) v (i := 1) (j := 2) (by decide)
  rw [ListedDiagram.ihxH, h1, h2, neg_neg]

theorem of_ihxX (D : ListedDiagram (X ⊕ Y)) (v w : D.V) :
    of k closed Y (D.ihxX v w)
      = - of k closed Y (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) :=
  of_swapSlots (k := k) (closed := closed)
    (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) w (i := 1) (j := 2) (by decide)

/-- IHX in the form of a sum: the class of a diagram with an edge joining slot `0` of `v` to slot
`0` of another vertex `w` is the sum of the classes of the two diagrams in which slot `2` of `v`
has exchanged partners with slot `1`, respectively slot `2`, of `w`. -/
theorem of_ihx_add (D : ListedDiagram (X ⊕ Y)) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k closed Y D = of k closed Y (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
      + of k closed Y (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  rw [of_ihx D hvw hD, of_ihxH, of_ihxX, sub_neg_eq_add, add_comm]

/-- The kinds of the places of the univalent vertices of a diagram based on a skeleton and a set
of labels: the components of the skeleton are circles and intervals, the labels are plain
colours of free univalent vertices. -/
def basedKinds (closed : X → Bool) (Y : Type) : X ⊕ Y → SiteKind :=
  Sum.elim (skeletonKinds closed) fun _ => SiteKind.asterisk

variable (k closed Y) in
/-- The linear map from the space of the Jacobi diagrams in which every component has a
univalent vertex, with the univalent vertices on the skeleton and at the labels, to the space
of diagrams based on the skeleton and the labels: a diagram is sent to itself. -/
def ofTangle : TangleSpace k (basedKinds closed Y) →ₗ[k] BasedSpace k closed Y :=
  TangleSpace.lift (fun D => of k closed Y D.toSupport)
    (fun D E h => by
      obtain ⟨f, g, hg, hl⟩ := id h
      refine of_iso ⟨f, g, hg, fun x => ?_, fun y => hl (Sum.inr y)⟩
      have hx := hl (Sum.inl x)
      unfold basedKinds skeletonKinds at hx
      simp only [Sum.elim_inl] at hx
      cases hc : closed x <;> rw [hc] at hx <;>
        simp only [Bool.false_eq_true, if_false, if_true] <;> exact hx)
    (fun D v i j hij => of_swapSlots D.toSupport v hij)
    (fun D v w hD hvw => of_ihx_add D.toSupport hvw hD)
    (fun D s l₁ l₂ p q hpq hs hl => by
      rcases s with x | y
      · exact of_stu D.toSupport hpq hl
      · simp [basedKinds] at hs)
    (fun D s ℓ hs _ => by
      rcases s with x | y
      · cases hc : closed x <;> simp [basedKinds, skeletonKinds, hc] at hs
      · simp [basedKinds] at hs)

@[simp]
theorem ofTangle_of (D : TangleDiagram (X ⊕ Y)) :
    ofTangle k closed Y (TangleSpace.of k (basedKinds closed Y) D)
      = of k closed Y D.toSupport :=
  TangleSpace.lift_of _ _ _ _ _ _ D

end BasedSpace

end Jacobi

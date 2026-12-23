import Canon.Lemmas.Jacobi.Forest.SelfChords
import Canon.Lemmas.Jacobi.SplitSumSTU

/-!
# The deframing of Jacobi diagrams on strands

The deframing of a Jacobi diagram on strands replaces, for every set of its *self-chords*
(components that are a chord with both feet on one strand of a given set `A` of strands), these
chords by isolated chords at the start of their strands, with the sign of the number of chords
replaced, and takes the sum over all such sets. It is the convolution of the character of
self-chords with the identity along the coproduct that splits a diagram in two unions of
components, so it is a well defined linear map of the space of diagrams; it is multiplicative
for the stacking product, kills the isolated chords on the strands of `A`, and is idempotent.

## Main definitions and results

* `Jacobi.TangleSpace.deframe k A`: the deframing at the strands of `A`.
* `Jacobi.TangleSpace.deframe_of`: its value on a diagram, a sum over the splittings.
* `Jacobi.TangleSpace.deframe_mul`, `deframe_one`: it is multiplicative and unital.
* `Jacobi.TangleSpace.deframe_strandChord`, `deframe_strandChord_mul`: it kills every product
  with a chord with neighbouring feet on a strand of `A`.
* `Jacobi.TangleSpace.deframe_deframe`: it is idempotent.
* `Jacobi.TangleSpace.deframe_of_eq_self`: it fixes the diagrams without self-chords.
* `Jacobi.TangleSpace.deframe_of_mem`: a criterion for the deframing of a diagram to lie in a
  submodule.
-/

noncomputable section

namespace Jacobi

open TangleDiagram SmallDiagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] [Fintype S]

/-- The bilinear map of the deframing: the character of self-chords of the first argument times
the second argument. -/
def deframePairing (A : Set S) :
    TangleSpace k (fun _ : S => SiteKind.interval) →ₗ[k]
      TangleSpace k (fun _ : S => SiteKind.interval) →ₗ[k]
        TangleSpace k (fun _ : S => SiteKind.interval) :=
  (LinearMap.mul k (TangleSpace k (fun _ : S => SiteKind.interval))).comp
    (selfChordCharacter k A)

/-- The bilinear map of the deframing on two elements: the character of self-chords of the first
times the second. -/
theorem deframePairing_apply (A : Set S)
    (x y : TangleSpace k (fun _ : S => SiteKind.interval)) :
    deframePairing k A x y = selfChordCharacter k A x * y :=
  rfl

/-- The deframing of Jacobi diagrams on the strands `S`, at the strands of `A`: the linear map
of the algebra of diagrams on strands that sends the class of a diagram `D` to the sum, over the
sets `J` of components of `D` that are chords with both feet on one strand of `A`, of
`(-1) ^ |J|` times the class of the diagram in which the chords of `J` are replaced by isolated
chords at the start of their strands. The sets `J` are given by the colourings of the vertices
and legs of `D` that are constant along the edges, the part of colour `0` being made of the
chords of `J`. -/
def deframe (A : Set S) :
    TangleSpace k (fun _ : S => SiteKind.interval) →ₗ[k]
      TangleSpace k (fun _ : S => SiteKind.interval) :=
  lift (splitSum (deframePairing k A))
    (fun _ _ h => splitSum_iso _ h)
    (fun D v i j hij => splitSum_swapSlots _ D v i j hij)
    (fun D v w hD hvw => splitSum_ihx _ D v w hD hvw)
    (fun D s l₁ l₂ p q hpq hs hl => splitSum_stu _ D s l₁ l₂ p q hpq hs hl)
    (fun _ s _ hs _ => absurd hs (by decide))

/-- The deframing of a diagram: the sum, over the splittings of the diagram in two parts, of
the character of self-chords of the first part times the class of the second part. -/
theorem deframe_of (A : Set S) (D : TangleDiagram S) :
    deframe k A (of k _ D) =
      ∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c then
        selfChordCharacter k A (of k _ (D.part c h 0)) * of k _ (D.part c h 1) else 0 :=
  lift_of _ _ _ _ _ _ D

/-- The deframing sends the unit to the unit. -/
theorem deframe_one (A : Set S) :
    deframe k A (1 : TangleSpace k (fun _ : S => SiteKind.interval)) = 1 := by
  change deframe k A (of k _ (empty S)) = 1
  rw [deframe, lift_of, splitSum_empty, deframePairing_apply]
  change selfChordCharacter k A 1 * 1 = 1
  rw [selfChordCharacter_one, mul_one]

/-- The deframing is multiplicative for the stacking product. -/
theorem deframe_mul (A : Set S) (x y : TangleSpace k (fun _ : S => SiteKind.interval)) :
    deframe k A (x * y) = deframe k A x * deframe k A y := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    induction y using induction_on with
    | h0 => simp
    | hof E =>
      rw [of_mul_of_eq_of_stack, deframe_of k A D, deframe_of k A E, Finset.sum_mul_sum, deframe,
        lift_of, splitSum_stack]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hc : D.IsNodeColoring c
      · by_cases he : E.IsNodeColoring e
        · rw [dif_pos ⟨hc, he⟩, dif_pos hc, dif_pos he, deframePairing_apply,
            ← of_mul_of_eq_of_stack, ← of_mul_of_eq_of_stack, selfChordCharacter_mul, mul_assoc,
            mul_assoc]
          congr 1
          rw [← mul_assoc, ← mul_assoc, selfChordCharacter_mul_comm]
        · rw [dif_neg fun h => he h.2, dif_neg he, mul_zero]
      · rw [dif_neg fun h => hc h.1, dif_neg hc, zero_mul]
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

omit [Fintype S] in
/-- A chord between two strands is connected. -/
theorem connected_strandChord (a b : S) : (strandChord a b).graph.Connected := by
  have h01 : (strandChord a b).graph.Linked (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) :=
    Diagram.linked_pair (strandChord a b).graph (Sum.inr (0 : Fin 2))
  refine ⟨⟨Sum.inr (0 : Fin 2)⟩, ?_⟩
  rintro (v | x) (w | y)
  · exact v.elim
  · exact v.elim
  · exact w.elim
  · fin_cases x <;> fin_cases y
    · exact Diagram.Linked.refl _ _
    · exact h01
    · exact h01.symm
    · exact Diagram.Linked.refl _ _

/-- The deframing kills the chord with neighbouring feet on a strand of `A`. -/
theorem deframe_strandChord {A : Set S} {s : S} (hs : s ∈ A) :
    deframe k A (of k _ (strandChord s s)) = 0 := by
  rw [deframe, lift_of, splitSum_of_connected _ _ (connected_strandChord s s),
    deframePairing_apply, deframePairing_apply, selfChordCharacter_strandChord k hs]
  change -of k _ (strandChord s s) * 1 + selfChordCharacter k A 1 * of k _ (strandChord s s) = 0
  rw [selfChordCharacter_one, mul_one, one_mul, neg_add_cancel]

/-- The deframing kills every product with a chord with neighbouring feet on a strand of
`A`. -/
theorem deframe_strandChord_mul {A : Set S} {s : S} (hs : s ∈ A)
    (x : TangleSpace k (fun _ : S => SiteKind.interval)) :
    deframe k A (of k _ (strandChord s s) * x) = 0 := by
  rw [deframe_mul, deframe_strandChord k hs, zero_mul]

/-- The deframing kills the isolated chords: the class of `n s` isolated chords on every strand
`s` goes to zero as soon as there is a chord on a strand of `A`. -/
theorem deframe_chordPower {A : Set S} {s : S} (hs : s ∈ A) {n : S → ℕ} (hn : 0 < n s) :
    deframe k A (chordPower k n) = 0 := by
  have e : n = fun t => (fun t => n t - if t = s then 1 else 0) t + if t = s then 1 else 0 := by
    funext t
    by_cases hts : t = s
    · subst hts
      simp only [if_pos]
      omega
    · simp [hts]
  rw [e, chordPower_add_single, map_neg, deframe_strandChord_mul k hs, neg_zero]

omit [DecidableEq S] [Fintype S] in
/-- A sum over the splittings of a diagram in which every splitting with a vertex or a leg in
the first part contributes zero is the term of the splitting with everything in the second
part. -/
theorem sum_splittings_eq {M : Type*} [AddCommMonoid M] (D : TangleDiagram S)
    (F : (c : D.V ⊕ D.L → Fin 2) → D.IsNodeColoring c → M)
    (hF : ∀ c h, (∃ a, c a = 0) → F c h = 0) :
    (∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c then F c h else 0) =
      F (fun _ => 1) (fun _ => rfl) := by
  have hconst : D.IsNodeColoring (fun _ : D.V ⊕ D.L => (1 : Fin 2)) := fun _ => rfl
  rw [Finset.sum_eq_single (fun _ : D.V ⊕ D.L => (1 : Fin 2))]
  · rw [dif_pos hconst]
  · intro c _ hc
    by_cases h : D.IsNodeColoring c
    · rw [dif_pos h]
      refine hF c h ?_
      by_contra hne
      refine hc (funext fun a => ?_)
      rcases Fin.exists_fin_two.mp ⟨c a, rfl⟩ with h0 | h1
      · exact absurd ⟨a, h0⟩ hne
      · exact h1
    · rw [dif_neg h]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [DecidableEq S] [Fintype S] in
/-- A part with a vertex or a leg that is made of self-chords has a leg. -/
theorem exists_mem_legs_part_of_isSelfChords {A : Set S} (D : TangleDiagram S)
    {c : D.V ⊕ D.L → Fin 2} (h : D.IsNodeColoring c) {a : D.V ⊕ D.L} (ha : c a = 0)
    (hP : (D.part c h 0).IsSelfChords A) :
    ∃ s, ∃ l : (D.part c h 0).L, l ∈ (D.part c h 0).legs s := by
  rcases a with v | l
  · exact (hP.1.false ⟨v, ha⟩).elim
  · obtain ⟨s, hs⟩ := (D.part c h 0).legs_cover ⟨l, ha⟩
    exact ⟨s, _, hs⟩

/-- The deframing is idempotent. -/
theorem deframe_deframe (A : Set S) (x : TangleSpace k (fun _ : S => SiteKind.interval)) :
    deframe k A (deframe k A x) = deframe k A x := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    have hconst : D.IsNodeColoring (fun _ : D.V ⊕ D.L => (1 : Fin 2)) := fun _ => rfl
    conv_lhs => rw [deframe_of, map_sum]
    have e : ∀ c : D.V ⊕ D.L → Fin 2,
        deframe k A (if h : D.IsNodeColoring c then
          selfChordCharacter k A (of k _ (D.part c h 0)) * of k _ (D.part c h 1) else 0) =
        if h : D.IsNodeColoring c then
          deframe k A (selfChordCharacter k A (of k _ (D.part c h 0))) *
            deframe k A (of k _ (D.part c h 1)) else 0 := by
      intro c
      by_cases h : D.IsNodeColoring c
      · rw [dif_pos h, dif_pos h, deframe_mul]
      · rw [dif_neg h, dif_neg h, map_zero]
    rw [Finset.sum_congr rfl fun c _ => e c,
      sum_splittings_eq D (fun c h => deframe k A (selfChordCharacter k A
        (of k _ (D.part c h 0))) * deframe k A (of k _ (D.part c h 1)))]
    · rw [of_part_of_forall_ne D _ hconst 0 (fun _ => by decide),
        of_part_of_forall_eq D _ hconst 1 (fun _ => rfl)]
      change deframe k A (selfChordCharacter k A 1) * _ = _
      rw [selfChordCharacter_one, deframe_one, one_mul]
    · rintro c h ⟨a, ha⟩
      by_cases hP : (D.part c h 0).IsSelfChords A
      · obtain ⟨s, l, hl⟩ := exists_mem_legs_part_of_isSelfChords D h ha hP
        have hs : s ∈ A := (hP.2 s l hl).1
        have hpos : 0 < (D.part c h 0).numLegs s / 2 := by
          obtain ⟨b, hb⟩ := hP.even_numLegs s
          have : 0 < (D.part c h 0).numLegs s := List.length_pos_of_mem hl
          omega
        rw [selfChordCharacter_of_of_isSelfChords k hP, deframe_chordPower k hs hpos, zero_mul]
      · rw [selfChordCharacter_of_of_not k hP, map_zero, zero_mul]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

omit [DecidableEq S] [Fintype S] in
/-- The legs of a part at a site are legs of the diagram at that site. -/
theorem val_mem_legs_of_mem_legs_part (D : TangleDiagram S) {c : D.V ⊕ D.L → Fin 2}
    (h : D.IsNodeColoring c) (i : Fin 2) {s : S} {l : (D.part c h i).L}
    (hl : l ∈ (D.part c h i).legs s) : l.1 ∈ D.legs s := by
  obtain ⟨x, hx, hxl⟩ := List.mem_filterMap.mp hl
  by_cases hc : c (Sum.inr x) = i
  · rw [dif_pos hc] at hxl
    rw [← Option.some_injective _ hxl]
    exact hx
  · rw [dif_neg hc] at hxl
    exact absurd hxl (by simp)

omit [DecidableEq S] [Fintype S] in
/-- An edge of a part that joins two legs is an edge of the diagram. -/
theorem pair_val_of_part_pair (D : TangleDiagram S) {c : D.V ⊕ D.L → Fin 2}
    (h : D.IsNodeColoring c) (i : Fin 2) {l l' : (D.part c h i).L}
    (hp : (D.part c h i).graph.pair (Sum.inr l) = Sum.inr l') :
    D.graph.pair (Sum.inr l.1) = Sum.inr l'.1 := by
  have e := D.partIncl_restrictGraph_pair (fun a => c a = i) (h.isPart i) (Sum.inr l)
  have hp' : (D.restrictGraph (fun a => c a = i) (h.isPart i)).pair (Sum.inr l) = Sum.inr l' :=
    hp
  rw [hp'] at e
  exact e.symm

/-- The deframing of a diagram lies in a submodule that is stable under the multiplication by
the chords with neighbouring feet on the strands of `A`, as soon as the submodule contains the
classes of the diagrams obtained by taking away self-chords of `A`. -/
theorem deframe_of_mem {A : Set S}
    (N : Submodule k (TangleSpace k (fun _ : S => SiteKind.interval)))
    (hN : ∀ s ∈ A, ∀ x ∈ N, of k _ (strandChord s s) * x ∈ N) (D : TangleDiagram S)
    (hD : ∀ (c : D.V ⊕ D.L → Fin 2) (h : D.IsNodeColoring c), (D.part c h 0).IsSelfChords A →
      of k _ (D.part c h 1) ∈ N) :
    deframe k A (of k _ D) ∈ N := by
  have key : ∀ (n : ℕ) (m : S → ℕ), (∑ s, m s = n) → (∀ s, 0 < m s → s ∈ A) →
      ∀ x ∈ N, chordPower k m * x ∈ N := by
    intro n
    induction n with
    | zero =>
      intro m hm _ x hx
      have hm0 : m = fun _ => 0 := by
        funext s
        exact (Finset.sum_eq_zero_iff.mp hm) s (Finset.mem_univ s)
      rw [hm0, chordPower_zero, one_mul]
      exact hx
    | succ n ih =>
      intro m hm hA x hx
      obtain ⟨s, hs⟩ : ∃ s, 0 < m s := by
        by_contra hne
        have : ∑ s, m s = 0 := Finset.sum_eq_zero fun s _ => by
          by_contra h0
          exact hne ⟨s, Nat.pos_of_ne_zero h0⟩
        omega
      have e : m = fun t => (fun t => m t - if t = s then 1 else 0) t + if t = s then 1 else 0 := by
        funext t
        by_cases hts : t = s
        · subst hts
          simp only [if_pos]
          omega
        · simp [hts]
      have hsum : ∑ t, (m t - if t = s then 1 else 0) = n := by
        have h1 : ∑ t, m t = ∑ t, ((m t - if t = s then 1 else 0) + if t = s then 1 else 0) :=
          Finset.sum_congr rfl fun t _ => congrFun e t
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ s (fun _ => 1),
          if_pos (Finset.mem_univ s)] at h1
        omega
      rw [e, chordPower_add_single, neg_mul, mul_assoc]
      refine N.neg_mem (hN s (hA s hs) _ (ih _ hsum (fun t ht => hA t ?_) x hx))
      exact lt_of_lt_of_le ht (Nat.sub_le _ _)
  rw [deframe_of]
  refine N.sum_mem fun c _ => ?_
  by_cases h : D.IsNodeColoring c
  · rw [dif_pos h]
    by_cases hP : (D.part c h 0).IsSelfChords A
    · rw [selfChordCharacter_of_of_isSelfChords k hP]
      refine key _ _ rfl (fun s hs => ?_) _ (hD c h hP)
      have hne : (D.part c h 0).legs s ≠ [] := by
        intro hnil
        have : (D.part c h 0).numLegs s = 0 := by
          change ((D.part c h 0).legs s).length = 0
          rw [hnil]
          rfl
        omega
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
      exact (hP.2 s l hl).1
    · rw [selfChordCharacter_of_of_not k hP, zero_mul]
      exact N.zero_mem
  · rw [dif_neg h]
    exact N.zero_mem

/-- The deframing fixes every diagram without self-chords: no edge joins two legs of one strand
of `A`. -/
theorem deframe_of_eq_self {A : Set S} (D : TangleDiagram S)
    (hD : ∀ s ∈ A, ∀ l ∈ D.legs s, ∀ l' ∈ D.legs s, D.graph.pair (Sum.inr l) ≠ Sum.inr l') :
    deframe k A (of k _ D) = of k _ D := by
  have hconst : D.IsNodeColoring (fun _ : D.V ⊕ D.L => (1 : Fin 2)) := fun _ => rfl
  rw [deframe_of, sum_splittings_eq D (fun c h =>
    selfChordCharacter k A (of k _ (D.part c h 0)) * of k _ (D.part c h 1))]
  · rw [of_part_of_forall_ne D _ hconst 0 (fun _ => by decide),
      of_part_of_forall_eq D _ hconst 1 (fun _ => rfl)]
    change selfChordCharacter k A 1 * _ = _
    rw [selfChordCharacter_one, one_mul]
  · rintro c h ⟨a, ha⟩
    have hP : ¬ (D.part c h 0).IsSelfChords A := by
      intro hP
      obtain ⟨s, l, hl⟩ := exists_mem_legs_part_of_isSelfChords D h ha hP
      obtain ⟨hs, l', hl', hp⟩ := hP.2 s l hl
      exact hD s hs l.1 (val_mem_legs_of_mem_legs_part D h 0 hl) l'.1
        (val_mem_legs_of_mem_legs_part D h 0 hl') (pair_val_of_part_pair D h 0 hp)
    rw [selfChordCharacter_of_of_not k hP, zero_mul]

end TangleSpace

end Jacobi

end

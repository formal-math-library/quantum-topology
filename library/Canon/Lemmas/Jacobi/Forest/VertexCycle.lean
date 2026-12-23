import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Jacobi.TreeWord
import Canon.Lemmas.Jacobi.LegSlide
import Canon.Lemmas.Jacobi.PBW.Section

/-!
# Diagrams with a trivalent vertex on one component of the skeleton

On a skeleton with one component, an interval or a circle, the class of every Jacobi diagram
that has a trivalent vertex is a combination of classes of diagrams with a cycle
(`Jacobi.TangleSpace.of_mem_cyclePart_of_nonempty`).

The proof is an induction on the number of legs. A graph without cycles that has a trivalent
vertex has a trivalent vertex two of whose edges end at legs
(`Jacobi.Diagram.exists_pair_inr_pair_inr`). Reordering the legs on the component changes the
class by diagrams in which two legs are merged (`Jacobi.TangleSpace.of_setLegs_sub_mem_of_fuse`);
these have a trivalent vertex and one leg less. So the two legs may be taken to be neighbours,
and exchanging them changes the sign of the class, by the antisymmetry relation, and changes the
class by a diagram with one leg less, by the STU relation.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L : Type*} [Finite V] [Finite L]

/-- A finite graph without cycles that has a trivalent vertex has a trivalent vertex two of whose
edges end at legs: the edges at its slots `i + 1` and `i + 2`, for some slot `i`. -/
theorem exists_pair_inr_pair_inr {D : Diagram V L} (hD : ¬ D.HasCycle) (v₀ : V) :
    ∃ (v : V) (i : Fin 3) (p q : L),
      D.pair (Sum.inl (v, i + 1)) = Sum.inr p ∧ D.pair (Sum.inl (v, i + 2)) = Sum.inr q := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite L
  by_cases hA : ∃ x : HalfEdge V L, ∃ v i, D.pair x = Sum.inl (v, i)
  · obtain ⟨x, hx⟩ := hA
    obtain ⟨y, hyA, hymin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun x : HalfEdge V L => ∃ v i, D.pair x = Sum.inl (v, i))
      (fun x => (D.reach x).card) ⟨x, by simpa using hx⟩
    obtain ⟨v, i, hy⟩ : ∃ v i, D.pair y = Sum.inl (v, i) := by simpa using hyA
    have key : ∀ z : HalfEdge V L, D.Step y z → ∃ l, D.pair z = Sum.inr l := by
      intro z hz
      rcases hp : D.pair z with ⟨w, j⟩ | l
      · have h1 := hymin z (by simpa using ⟨w, j, hp⟩)
        have h2 := card_reach_lt hD hz
        omega
      · exact ⟨l, rfl⟩
    obtain ⟨p, hp⟩ := key _ (step_add_one hy)
    obtain ⟨q, hq⟩ := key _ (step_add_two hy)
    exact ⟨v, i, p, q, hp, hq⟩
  · have key : ∀ z : HalfEdge V L, ∃ l, D.pair z = Sum.inr l := by
      intro z
      rcases hp : D.pair z with ⟨w, j⟩ | l
      · exact absurd ⟨z, w, j, hp⟩ hA
      · exact ⟨l, rfl⟩
    obtain ⟨p, hp⟩ := key (Sum.inl (v₀, 0 + 1))
    obtain ⟨q, hq⟩ := key (Sum.inl (v₀, 0 + 2))
    exact ⟨v₀, 0, p, q, hp, hq⟩

end Diagram

namespace TangleDiagram

variable {S : Type} {κ : S → SiteKind}

/-- When two edges at a trivalent vertex end at legs, exchanging the two half-edges at the vertex
gives the diagram in which the two legs have exchanged their places. -/
theorem iso_swapSlots_permLegs_swap (X : TangleDiagram S) (w : X.V) {a b : Fin 3} {p q : X.L}
    (hp : X.graph.pair (Sum.inl (w, a)) = Sum.inr p)
    (hq : X.graph.pair (Sum.inl (w, b)) = Sum.inr q) :
    Iso κ (X.swapSlots w a b) (X.permLegs (Equiv.swap p q)) := by
  have hp' : X.graph.pair (Sum.inr p) = Sum.inl (w, a) := (X.graph.pair_eq_iff.mp hp).symm
  have hq' : X.graph.pair (Sum.inr q) = Sum.inl (w, b) := (X.graph.pair_eq_iff.mp hq).symm
  refine Iso.of_pair (D := X.swapSlots w a b) (E := X.permLegs (Equiv.swap p q)) (Equiv.refl _)
    (Equiv.swap p q) ?_ (fun s => SiteKind.SameLegs.of_eq _ rfl)
  intro (x : HalfEdge X.V X.L)
  refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.refl X.V) (Equiv.swap p q))
    (swapSlots_pair X w a b x).symm)
  change X.graph.pair (halfEdgeEquiv (Equiv.refl X.V) (Equiv.swap p q) x) =
    halfEdgeEquiv (Equiv.refl X.V) (Equiv.swap p q)
      (Equiv.swap (Sum.inl (w, a)) (Sum.inl (w, b))
        (X.graph.pair (Equiv.swap (Sum.inl (w, a)) (Sum.inl (w, b)) x)))
  have g_inl : ∀ y : X.V × Fin 3,
      halfEdgeEquiv (Equiv.refl X.V) (Equiv.swap p q) (Sum.inl y) = Sum.inl y := fun y => rfl
  have g_p : halfEdgeEquiv (Equiv.refl X.V) (Equiv.swap p q) (Sum.inr p) = Sum.inr q :=
    congrArg Sum.inr (Equiv.swap_apply_left p q)
  have g_q : halfEdgeEquiv (Equiv.refl X.V) (Equiv.swap p q) (Sum.inr q) = Sum.inr p :=
    congrArg Sum.inr (Equiv.swap_apply_right p q)
  have g_ne : ∀ l : X.L, l ≠ p → l ≠ q →
      halfEdgeEquiv (Equiv.refl X.V) (Equiv.swap p q) (Sum.inr l) = Sum.inr l :=
    fun l h1 h2 => congrArg Sum.inr (Equiv.swap_apply_of_ne_of_ne h1 h2)
  have τ_a : Equiv.swap (Sum.inl (w, a) : HalfEdge X.V X.L) (Sum.inl (w, b)) (Sum.inl (w, a)) =
      Sum.inl (w, b) := Equiv.swap_apply_left _ _
  have τ_b : Equiv.swap (Sum.inl (w, a) : HalfEdge X.V X.L) (Sum.inl (w, b)) (Sum.inl (w, b)) =
      Sum.inl (w, a) := Equiv.swap_apply_right _ _
  have τ_inr : ∀ l : X.L,
      Equiv.swap (Sum.inl (w, a) : HalfEdge X.V X.L) (Sum.inl (w, b)) (Sum.inr l) = Sum.inr l :=
    fun l => Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
  have τ_ne : ∀ y : X.V × Fin 3, y ≠ (w, a) → y ≠ (w, b) →
      Equiv.swap (Sum.inl (w, a) : HalfEdge X.V X.L) (Sum.inl (w, b)) (Sum.inl y) = Sum.inl y :=
    fun y h1 h2 => Equiv.swap_apply_of_ne_of_ne (fun e => h1 (Sum.inl.inj e))
      (fun e => h2 (Sum.inl.inj e))
  -- a half-edge whose partner is none of the four special ones is fixed by both exchanges
  have fixed : ∀ u : HalfEdge X.V X.L, X.graph.pair u ≠ Sum.inl (w, a) →
      X.graph.pair u ≠ Sum.inl (w, b) → X.graph.pair u ≠ Sum.inr p →
      X.graph.pair u ≠ Sum.inr q →
      halfEdgeEquiv (Equiv.refl X.V) (Equiv.swap p q)
        (Equiv.swap (Sum.inl (w, a)) (Sum.inl (w, b)) (X.graph.pair u)) = X.graph.pair u := by
    intro u h1 h2 h3 h4
    rcases hu : X.graph.pair u with z | l
    · rw [hu] at h1 h2
      rw [τ_ne z (fun e => h1 (congrArg Sum.inl e)) (fun e => h2 (congrArg Sum.inl e)), g_inl]
    · rw [hu] at h3 h4
      rw [τ_inr, g_ne l (fun e => h3 (congrArg Sum.inr e)) (fun e => h4 (congrArg Sum.inr e))]
  rcases x with y | l
  · by_cases h1 : y = (w, a)
    · subst h1
      rw [g_inl, τ_a, hq, τ_inr, g_q, hp]
    · by_cases h2 : y = (w, b)
      · subst h2
        rw [g_inl, τ_b, hp, τ_inr, g_p, hq]
      · rw [g_inl, τ_ne y h1 h2]
        refine (fixed _ ?_ ?_ ?_ ?_).symm
        · intro e
          have := X.graph.pair_eq_iff.mp e
          rw [hp] at this
          cases this
        · intro e
          have := X.graph.pair_eq_iff.mp e
          rw [hq] at this
          cases this
        · intro e
          have := X.graph.pair_eq_iff.mp e
          rw [hp'] at this
          exact h1 (Sum.inl.inj this)
        · intro e
          have := X.graph.pair_eq_iff.mp e
          rw [hq'] at this
          exact h2 (Sum.inl.inj this)
  · by_cases h1 : l = p
    · subst h1
      rw [g_p, τ_inr, hp', τ_a, g_inl, hq']
    · by_cases h2 : l = q
      · subst h2
        rw [g_q, τ_inr, hq', τ_b, g_inl, hp']
      · rw [g_ne l h1 h2, τ_inr]
        refine (fixed _ ?_ ?_ ?_ ?_).symm
        · intro e
          have := X.graph.pair_eq_iff.mp e
          rw [hp] at this
          exact h1 (Sum.inr.inj this)
        · intro e
          have := X.graph.pair_eq_iff.mp e
          rw [hq] at this
          exact h2 (Sum.inr.inj this)
        · intro e
          have := X.graph.pair_eq_iff.mp e
          rw [hp'] at this
          cases this
        · intro e
          have := X.graph.pair_eq_iff.mp e
          rw [hq'] at this
          cases this

end TangleDiagram

namespace TangleSpace

open TangleDiagram

section Reorder

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind} {s : S}

/-- On a component of the skeleton, two orderings of the legs of a diagram give classes that
differ by an element of a submodule `N`, as soon as `N` contains the classes of the diagrams in
which two neighbours of an ordering of these legs are merged. -/
theorem of_setLegs_sub_mem_of_fuse (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram S) (N : Submodule k (TangleSpace k κ))
    (hN : ∀ (a m : List D.L) (x y : D.L) (hxy : x ≠ y), (a ++ x :: y :: m).Perm (D.legs s) →
      of k κ ((D.setLegs s (a ++ x :: y :: m)).fuse x y hxy) ∈ N)
    {l l' : List D.L} (h : l.Perm l') :
    ∀ a : List D.L, (a ++ l).Perm (D.legs s) →
      of k κ (D.setLegs s (a ++ l)) - of k κ (D.setLegs s (a ++ l')) ∈ N := by
  induction h with
  | nil =>
    intro a _
    rw [sub_self]
    exact N.zero_mem
  | cons x _ ih =>
    intro a ha
    have h := ih (a ++ [x]) (by simpa using ha)
    simpa using h
  | swap x y m =>
    intro a ha
    have hyx : y ≠ x := ne_of_perm_legs D ha
    have hT := setLegs_legs_self D ha
    have key := of_stu (k := k) (κ := κ) (D.setLegs s (a ++ y :: x :: m)) hyx hs hT
    rw [setLegs_permLegs_swap D s ha] at key
    rw [← key]
    exact hN a m y x hyx ha
  | trans h₁ _ ih₁ ih₂ =>
    intro a ha
    have := N.add_mem (ih₁ a ha) (ih₂ a ((h₁.symm.append_left a).trans ha))
    rwa [sub_add_sub_cancel] at this

end Reorder

variable {k : Type*} [Field k] [CharZero k] {κ : Unit → SiteKind}

/-- On a skeleton with one component, an interval or a circle, the class of a diagram that has a
trivalent vertex is a combination of classes of diagrams with a cycle. -/
theorem of_mem_cyclePart_of_nonempty (hκ : κ () = SiteKind.interval ∨ κ () = SiteKind.circle)
    (D : TangleDiagram Unit) (hV : Nonempty D.V) : of k κ D ∈ cyclePart k κ := by
  have main : ∀ (n : ℕ) (D : TangleDiagram Unit), D.numLegs () = n → Nonempty D.V →
      of k κ D ∈ cyclePart k κ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D hn hV
      by_cases hc : D.graph.HasCycle
      · exact Submodule.subset_span ⟨D, hc, rfl⟩
      obtain ⟨w, j, p, q, hp, hq⟩ := D.graph.exists_pair_inr_pair_inr hc hV.some
      have hj : j + 1 ≠ j + 2 := (by decide : ∀ j : Fin 3, j + 1 ≠ j + 2) j
      have hpq : p ≠ q := by
        rintro rfl
        have h := D.graph.pair_injective (hp.trans hq.symm)
        exact hj (congrArg Prod.snd (Sum.inl.inj h))
      have hmem : ∀ l : D.L, l ∈ D.legs () := fun l => by
        obtain ⟨s, hs⟩ := D.legs_cover l
        exact hs
      have hfuse : ∀ (a m : List D.L) (x y : D.L) (hxy : x ≠ y),
          (a ++ x :: y :: m).Perm (D.legs ()) →
          of k κ ((D.setLegs () (a ++ x :: y :: m)).fuse x y hxy) ∈ cyclePart k κ := by
        intro a m x y hxy hperm
        have h1 := numLegs_setLegs_fuse D hperm hxy
        exact ih _ (by omega) _ rfl ⟨none⟩
      set rest := ((D.legs ()).erase p).erase q with hrest
      have hperm : (p :: q :: rest).Perm (D.legs ()) := by
        have h1 : (p :: (D.legs ()).erase p).Perm (D.legs ()) :=
          (List.perm_cons_erase (hmem p)).symm
        have hq' : q ∈ (D.legs ()).erase p := (List.mem_erase_of_ne (Ne.symm hpq)).mpr (hmem q)
        have h2 : (q :: rest).Perm ((D.legs ()).erase p) := (List.perm_cons_erase hq').symm
        exact (List.Perm.cons p h2).trans h1
      have hA := of_setLegs_sub_mem_of_fuse hκ D (cyclePart k κ) hfuse hperm.symm []
        (by simp)
      rw [List.nil_append, List.nil_append, setLegs_self] at hA
      have hT : (D.setLegs () (p :: q :: rest)).legs () = [] ++ p :: q :: rest :=
        setLegs_legs_self D hperm
      have hstu := of_stu (k := k) (κ := κ) (D.setLegs () (p :: q :: rest)) hpq hκ hT
      have hsw := setLegs_permLegs_swap D () (a := []) (b := rest) (p := p) (q := q) hperm
      rw [List.nil_append, List.nil_append] at hsw
      rw [hsw] at hstu
      have hB : of k κ ((D.setLegs () (p :: q :: rest)).fuse p q hpq) ∈ cyclePart k κ :=
        hfuse [] rest p q hpq hperm
      have hiso : Iso κ ((D.setLegs () (p :: q :: rest)).swapSlots w (j + 1) (j + 2))
          (D.setLegs () (q :: p :: rest)) :=
        hsw ▸ iso_swapSlots_permLegs_swap (D.setLegs () (p :: q :: rest)) w hp hq
      have hAS : of k κ (D.setLegs () (q :: p :: rest)) =
          - of k κ (D.setLegs () (p :: q :: rest)) := by
        rw [of_iso hiso]
        exact of_swapSlots (D.setLegs () (p :: q :: rest)) w hj
      rw [hstu, hAS, sub_neg_eq_add, ← two_smul k] at hB
      have h2 : of k κ (D.setLegs () (p :: q :: rest)) ∈ cyclePart k κ := by
        have := (cyclePart k κ).smul_mem (2⁻¹ : k) hB
        rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
      have := (cyclePart k κ).add_mem hA h2
      rwa [sub_add_cancel] at this
  exact main _ D rfl hV

end TangleSpace

end Jacobi

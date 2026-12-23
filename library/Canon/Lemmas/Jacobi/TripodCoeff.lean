import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.StrandChords
import Mathlib.GroupTheory.Perm.Sign

/-!
# A linear functional that sees the tripod with legs of three colours

On the space of Jacobi diagrams with legs of three colours there is a linear functional that is
zero on every diagram with more than one trivalent vertex or with none, zero on every diagram
with one trivalent vertex one of whose half-edges is joined to a half-edge of a trivalent vertex,
and `± 1` on a tripod with one leg of each colour: the sign of the permutation that sends the
slot of a half-edge of the vertex to the colour of its leg. It shows that the class of such a
tripod is not a combination of classes of diagrams with a cycle.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open Classical in
/-- The signed count of the ways in which a diagram with legs of three colours is a tripod with
one leg of each colour: zero unless the diagram has exactly one trivalent vertex, and then the
sum of the signs of the permutations `σ` of the colours such that, for every slot `i`, the
half-edge of the vertex in slot `i` is joined to a leg of colour `σ i`. -/
def tripodCount (k : Type*) [CommRing k] (D : TangleDiagram (Fin 3)) : k :=
  if Fintype.card D.V = 1 then
    ∑ v : D.V, ∑ σ : Equiv.Perm (Fin 3),
      if ∀ i, ∃ l ∈ D.legs (σ i), D.graph.pair (Sum.inl (v, i)) = Sum.inr l then
        ((Equiv.Perm.sign σ : ℤ) : k) else 0
  else 0

variable (k : Type*) [CommRing k]

/-- Isomorphic diagrams with legs of three colours have the same signed count of tripods. -/
theorem tripodCount_iso {D E : TangleDiagram (Fin 3)}
    (h : TangleDiagram.Iso (fun _ : Fin 3 => SiteKind.asterisk) D E) :
    tripodCount k E = tripodCount k D := by
  classical
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  rw [tripodCount, tripodCount, Fintype.card_congr f]
  split_ifs with hV
  · rw [← Equiv.sum_comp f]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (∀ i, ∃ l ∈ E.legs (σ i), E.graph.pair (Sum.inl (f v, i)) = Sum.inr l) ↔
        ∀ i, ∃ l ∈ D.legs (σ i), D.graph.pair (Sum.inl (v, i)) = Sum.inr l := by
      refine forall_congr' fun i => ?_
      have hE : E.graph.pair (Sum.inl (f v, i)) =
          Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g
            (D.graph.pair (Sum.inl (v, i))) := by
        rw [hgraph, Diagram.map_pair]
        congr 2
        rw [Equiv.symm_apply_eq]
        rfl
      have hmem : ∀ l : D.L, g l ∈ E.legs (σ i) ↔ l ∈ D.legs (σ i) := by
        intro l
        have hp : (E.legs (σ i)).Perm ((D.legs (σ i)).map g) := hlegs (σ i)
        rw [hp.mem_iff, List.mem_map]
        exact ⟨fun ⟨a, ha, hga⟩ => g.injective hga ▸ ha, fun hl => ⟨l, hl, rfl⟩⟩
      constructor
      · rintro ⟨l', hl', hpair⟩
        rw [hE] at hpair
        rcases hD : D.graph.pair (Sum.inl (v, i)) with p | l
        · rw [hD] at hpair
          exact absurd hpair (by simp)
        · rw [hD] at hpair
          have : g l = l' := by simpa using hpair
          exact ⟨l, (hmem l).mp (this ▸ hl'), rfl⟩
      · rintro ⟨l, hl, hpair⟩
        exact ⟨g l, (hmem l).mpr hl, by rw [hE, hpair]; rfl⟩
    rw [if_congr hiff rfl rfl]
  · rfl

/-- Exchanging two different slots of a trivalent vertex changes the sign of the signed count of
tripods. -/
theorem tripodCount_swapSlots (D : TangleDiagram (Fin 3)) (v₀ : D.V) (i₀ j₀ : Fin 3)
    (hij : i₀ ≠ j₀) : tripodCount k (D.swapSlots v₀ i₀ j₀) = - tripodCount k D := by
  classical
  have hV : Fintype.card (D.swapSlots v₀ i₀ j₀).V = Fintype.card D.V := rfl
  rw [tripodCount, tripodCount, hV]
  split_ifs with h1
  · have hsub : ∀ v : D.V, v = v₀ := by
      obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
      exact fun v => (hu v).trans (hu v₀).symm
    have key : ∀ v : D.V, (∑ σ : Equiv.Perm (Fin 3),
        if ∀ i, ∃ l ∈ (D.swapSlots v₀ i₀ j₀).legs (σ i),
          (D.swapSlots v₀ i₀ j₀).graph.pair (Sum.inl (v, i)) = Sum.inr l then
            ((Equiv.Perm.sign σ : ℤ) : k) else 0) =
        - ∑ σ : Equiv.Perm (Fin 3),
          if ∀ i, ∃ l ∈ D.legs (σ i), D.graph.pair (Sum.inl (v, i)) = Sum.inr l then
            ((Equiv.Perm.sign σ : ℤ) : k) else 0 := by
      intro v
      obtain rfl := hsub v
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i₀ j₀))]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hiff : (∀ i, ∃ l ∈ (D.swapSlots v i₀ j₀).legs ((σ * Equiv.swap i₀ j₀) i),
            (D.swapSlots v i₀ j₀).graph.pair (Sum.inl (v, i)) = Sum.inr l) ↔
          ∀ i, ∃ l ∈ D.legs (σ i), D.graph.pair (Sum.inl (v, i)) = Sum.inr l := by
        have hpair : ∀ i, (D.swapSlots v i₀ j₀).graph.pair (Sum.inl (v, i)) =
            Equiv.swap (Sum.inl (v, i₀)) (Sum.inl (v, j₀))
              (D.graph.pair (Sum.inl (v, Equiv.swap i₀ j₀ i))) := by
          intro i
          change Equiv.swap (Sum.inl (v, i₀)) (Sum.inl (v, j₀)) (D.graph.pair
            ((Equiv.swap (Sum.inl (v, i₀)) (Sum.inl (v, j₀))).symm (Sum.inl (v, i)))) = _
          congr 2
          rw [Equiv.symm_swap]
          by_cases h1 : i = i₀
          · subst h1; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h2 : i = j₀
            · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne (by simp [h1])
                (by simp [h2])]
        have hinr : ∀ (y : HalfEdge D.V D.L) (l : D.L),
            Equiv.swap (Sum.inl (v, i₀)) (Sum.inl (v, j₀)) y = Sum.inr l ↔ y = Sum.inr l := by
          intro y l
          rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        constructor
        · intro h i
          obtain ⟨l, hl, hp⟩ := h (Equiv.swap i₀ j₀ i)
          have hp' := (hinr _ l).mp ((hpair _).symm.trans hp)
          rw [Equiv.swap_apply_self] at hp'
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self] at hl
          exact ⟨l, hl, hp'⟩
        · intro h i
          obtain ⟨l, hl, hp⟩ := h (Equiv.swap i₀ j₀ i)
          exact ⟨l, hl, (hpair i).trans ((hinr _ l).mpr hp)⟩
      rw [Equiv.coe_mulRight, if_congr hiff rfl rfl, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap hij]
      split_ifs
      · simp
      · simp
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => key v
  · rw [neg_zero]

/-- The linear functional on the space of diagrams with legs of three colours that takes the
signed count of tripods of a diagram. -/
def tripodCoeff : TangleSpace k (fun _ : Fin 3 => SiteKind.asterisk) →ₗ[k] k :=
  lift (tripodCount k)
    (fun _ _ h => tripodCount_iso k h)
    (fun D v i j hij => tripodCount_swapSlots k D v i j hij)
    (fun D v w hD hvw => by
      have hV : Fintype.card D.V ≠ 1 := fun h =>
        hvw (Fintype.card_le_one_iff.mp h.le v w)
      have h1 : Fintype.card (D.ihxSwap v w 1 hD (by decide)).V ≠ 1 := hV
      have h2 : Fintype.card (D.ihxSwap v w 2 hD (by decide)).V ≠ 1 := hV
      rw [tripodCount, tripodCount, tripodCount, if_neg hV, if_neg h1, if_neg h2, add_zero])
    (fun D s l₁ l₂ p q hpq hs hl => by
      rcases hs with hs | hs <;> exact absurd hs (by decide))
    (fun D s ℓ hs hℓ => absurd hs (by decide))

variable {k}

/-- In the tripod `strandTripod 0 1 2` the leg `l` has the colour `s` exactly when `s = l`. -/
private theorem mem_legs_strandTripod :
    ∀ s l : Fin 3, l ∈ (SmallDiagram.strandTripod (0 : Fin 3) 1 2).legs s ↔ s = l := by
  change ∀ s l : Fin 3, l ∈ ((if s = 0 then [0] else []) ++ ((if s = 1 then [1] else []) ++
    (if s = 2 then [2] else [])) : List (Fin 3)) ↔ s = l
  decide

/-- The functional `tripodCoeff` takes on the class of a diagram `D` the signed count of tripods of
`D`. -/
theorem tripodCoeff_of (D : TangleDiagram (Fin 3)) :
    tripodCoeff k (of k _ D) = tripodCount k D :=
  lift_of _ _ _ _ _ _ D

/-- The functional vanishes on a diagram in which a half-edge of a trivalent vertex is joined to
a half-edge of a trivalent vertex. -/
theorem tripodCoeff_of_eq_zero {D : TangleDiagram (Fin 3)}
    (h : ∃ (v : D.V) (i : Fin 3) (p : D.V × Fin 3), D.graph.pair (Sum.inl (v, i)) = Sum.inl p) :
    tripodCoeff k (of k _ D) = 0 := by
  classical
  obtain ⟨v₀, i, p, hp⟩ := h
  rw [tripodCoeff_of, tripodCount]
  split_ifs with h1
  · refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun σ _ => ?_
    have hv : v = v₀ := Fintype.card_le_one_iff.mp h1.le v v₀
    rw [if_neg]
    intro hall
    obtain ⟨l, -, hl⟩ := hall i
    rw [hv, hp] at hl
    exact absurd hl (by simp)
  · rfl

/-- The functional is `1` on the tripod whose legs in the slots `0`, `1`, `2` have the colours
`0`, `1`, `2`. -/
theorem tripodCoeff_of_strandTripod :
    tripodCoeff k (of k _ (SmallDiagram.strandTripod (0 : Fin 3) 1 2)) = 1 := by
  classical
  rw [tripodCoeff_of, tripodCount, if_pos (by rfl)]
  refine (Finset.sum_eq_single (() : (SmallDiagram.strandTripod (0 : Fin 3) 1 2).V)
    (fun b _ hb => absurd rfl hb) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
  · rw [if_pos, Equiv.Perm.sign_one]
    · simp
    · intro i
      exact ⟨i, (mem_legs_strandTripod _ _).mpr rfl, rfl⟩
  · intro σ _ hσ
    rw [if_neg]
    intro hall
    apply hσ
    ext i
    obtain ⟨l, hl, hp⟩ := hall i
    have hli : l = i := by
      have : (Sum.inr i : HalfEdge Unit (Fin 3)) = Sum.inr l := hp
      exact (Sum.inr.inj this).symm
    subst hli
    rw [(mem_legs_strandTripod _ _).mp hl]
    rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

end TangleSpace

end Jacobi

end

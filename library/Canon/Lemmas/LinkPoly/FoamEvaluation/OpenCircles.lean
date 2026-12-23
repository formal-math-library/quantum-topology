/-
The positive circles of a coloured open foam, closed up by reference arcs in the two planes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleLevels

/-!
# Circles of open foams

References at a level are pairs of a point at which a positive binding goes up through the level
and one at which one comes down, every such point in one pair.  With references at both planes the
arcs of a coloured slab foam close up to circles, and their number adds up under
stacking modulo two and the number of references in the middle.

* `GlFoam.IsLevelReference`: references for given points of ascent and descent.
* `GlFoam.Colouring.openCircleCount`: the number of circles.
* `GlFoam.SlabFoam.even_openCircleCount_stack`: additivity modulo two.
-/

namespace GlFoam

open Triangulation

/-- Pairs that join the points of `up` bijectively to those of `down`. -/
structure IsLevelReference (R : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (up down : Set (ℝ × ℝ)) : Prop where
  fst_injOn : Set.InjOn Prod.fst (R : Set ((ℝ × ℝ) × (ℝ × ℝ)))
  snd_injOn : Set.InjOn Prod.snd (R : Set ((ℝ × ℝ) × (ℝ × ℝ)))
  mem_up : ∀ p, p ∈ up ↔ ∃ r ∈ R, r.1 = p
  mem_down : ∀ p, p ∈ down ↔ ∃ r ∈ R, r.2 = p

namespace Colouring

variable {N : ℕ} {F : Foam ((ℝ × ℝ) × ℝ)} (c : Colouring N F) (i j : Fin N)
  (R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ)))

/-- Where an arc starts: a binding, or a reference in the lower or in the upper plane. -/
noncomputable def arcStart : c.PositiveSides i j ⊕ (↥R₀ ⊕ ↥R₁) → (ℝ × ℝ) × ℝ :=
  Sum.elim (fun x => head F.vertex x.1)
    (Sum.elim (fun r => (r.1.2, 0)) fun r => (r.1.1, 1))

/-- Where an arc ends. -/
noncomputable def arcEnd : c.PositiveSides i j ⊕ (↥R₀ ⊕ ↥R₁) → (ℝ × ℝ) × ℝ :=
  Sum.elim (fun x => tail F.vertex x.1)
    (Sum.elim (fun r => (r.1.1, 0)) fun r => (r.1.2, 1))

/-- The number of circles formed by the positive bindings of an open foam and the references in
its two planes. -/
noncomputable def openCircleCount : ℕ :=
  arcCircleCount (c.arcStart i j R₀ R₁) (c.arcEnd i j R₀ R₁)

/-- Without references and in a closed foam these are the positive circles. -/
theorem openCircleCount_of_isClosed (hF : F.IsClosed) :
    c.openCircleCount i j ∅ ∅ = c.positiveCircleCount i j := by
  rw [c.positiveCircleCount_eq_arcCircleCount i j hF]
  refine arcCircleCount_congr (Equiv.sumEmpty _ _).symm Function.injective_id
    (fun _ => rfl) fun _ => rfl

end Colouring

namespace SlabFoam

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {N : ℕ} {i j : Fin N}

/-- With references the arcs of an open foam form circles. -/
theorem isArcSystem_open (F : SlabFoam Γ₀ Γ₁) {c : Colouring N F.toFoam}
    (hc : c.IsOpenArcs i j) {R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ))}
    (h₀ : IsLevelReference R₀ (c.startsAt i j 0) (c.endsAt i j 0))
    (h₁ : IsLevelReference R₁ (c.endsAt i j 1) (c.startsAt i j 1)) :
    IsArcSystem (c.arcStart i j R₀ R₁) (c.arcEnd i j R₀ R₁) := by
  have d₀ := Set.disjoint_left.1 (disjoint_startsAt_endsAt F c i j (z := 0) (Or.inl rfl))
  have d₁ := Set.disjoint_left.1 (disjoint_startsAt_endsAt F c i j (z := 1) (Or.inr rfl))
  refine ⟨hc.start_injective.sumElim (Function.Injective.sumElim ?_ ?_ ?_) ?_,
    hc.end_injective.sumElim (Function.Injective.sumElim ?_ ?_ ?_) ?_, ?_⟩
  · exact fun r r' e => Subtype.ext (h₀.snd_injOn r.2 r'.2 (congrArg Prod.fst e))
  · exact fun r r' e => Subtype.ext (h₁.fst_injOn r.2 r'.2 (Prod.ext_iff.1 e).1)
  · exact fun r r' e => zero_ne_one (congrArg Prod.snd e)
  · rintro x (r | r) e
    · exact d₀ ⟨x, e⟩ ((h₀.mem_down _).2 ⟨r.1, r.2, rfl⟩)
    · exact d₁ ⟨x, e⟩ ((h₁.mem_up _).2 ⟨r.1, r.2, rfl⟩)
  · exact fun r r' e => Subtype.ext (h₀.fst_injOn r.2 r'.2 (Prod.ext_iff.1 e).1)
  · exact fun r r' e => Subtype.ext (h₁.snd_injOn r.2 r'.2 (congrArg Prod.fst e))
  · exact fun r r' e => zero_ne_one (congrArg Prod.snd e)
  · rintro x (r | r) e
    · exact d₀ ((h₀.mem_up _).2 ⟨r.1, r.2, rfl⟩) ⟨x, e⟩
    · exact d₁ ((h₁.mem_down _).2 ⟨r.1, r.2, rfl⟩) ⟨x, e⟩
  rintro (x | r | r)
  · have hz := F.height_mem x.1.1 x.1.2
    rcases eq_or_lt_of_le hz.1 with hz₀ | hz₀
    · obtain ⟨r, hr, he⟩ := (h₀.mem_down _).1
        ⟨x, show tail F.vertex x.1 = ((tail F.vertex x.1).1, (0 : ℝ)) from Prod.ext rfl hz₀.symm⟩
      exact ⟨Sum.inr (Sum.inl ⟨r, hr⟩), Prod.ext he hz₀⟩
    rcases eq_or_lt_of_le hz.2 with hz₁ | hz₁
    · obtain ⟨r, hr, he⟩ := (h₁.mem_up _).1
        ⟨x, show tail F.vertex x.1 = ((tail F.vertex x.1).1, (1 : ℝ)) from Prod.ext rfl hz₁⟩
      exact ⟨Sum.inr (Sum.inr ⟨r, hr⟩), Prod.ext he hz₁.symm⟩
    obtain ⟨y, hy⟩ := hc.next x ⟨hz₀, hz₁⟩
    exact ⟨Sum.inl y, hy⟩
  · obtain ⟨y, hy⟩ := (h₀.mem_up _).2 ⟨r.1, r.2, rfl⟩
    exact ⟨Sum.inl y, hy⟩
  · obtain ⟨y, hy⟩ := (h₁.mem_down _).2 ⟨r.1, r.2, rfl⟩
    exact ⟨Sum.inl y, hy⟩

variable {F : SlabFoam Γ₀ Γ₁} {G : SlabFoam Γ₁ Γ₂} {c : Colouring N (F.stack G).toFoam}
  {R₀ R₁ R₂ : Finset ((ℝ × ℝ) × (ℝ × ℝ))}

/-- **Additivity.**  The circles of the two parts of a stack, of the stack, and the references
between the parts are even in number together. -/
theorem even_openCircleCount_stack (hc : c.IsOpenArcs i j)
    (h₀ : IsLevelReference R₀ ((F.lowerColouring G c).startsAt i j 0)
      ((F.lowerColouring G c).endsAt i j 0))
    (h₁ : IsLevelReference R₁ ((F.lowerColouring G c).endsAt i j 1)
      ((F.lowerColouring G c).startsAt i j 1))
    (h₂ : IsLevelReference R₂ ((F.upperColouring G c).endsAt i j 1)
      ((F.upperColouring G c).startsAt i j 1)) :
    Even ((F.lowerColouring G c).openCircleCount i j R₀ R₁ +
      (F.upperColouring G c).openCircleCount i j R₁ R₂ + c.openCircleCount i j R₀ R₂ +
      R₁.card) := by
  obtain ⟨hup, hdown⟩ := endsAt_lower_eq hc
  obtain ⟨s₀, e₀, s₂, e₂⟩ := startsAt_endsAt_stack (F := F) (G := G) (c := c) (i := i)
    (j := j)
  have hA := F.isArcSystem_open (isOpenArcs_lower hc) h₀ h₁
  have hB := G.isArcSystem_open (isOpenArcs_upper hc) (hup ▸ hdown ▸ h₁) h₂
  have hC := (F.stack G).isArcSystem_open hc (s₀ ▸ e₀ ▸ h₀) (s₂ ▸ e₂ ▸ h₂)
  set a := F.lowerColouring G c
  set b := F.upperColouring G c
  obtain ⟨e, he⟩ := F.exists_positiveSidesEquiv G c rfl rfl i j
  let s₁ : a.PositiveSides i j ⊕ ↥R₀ → (ℝ × ℝ) × ℝ :=
    fun x => lowerHalf (a.arcStart i j R₀ R₁ (x.map id Sum.inl))
  let t₁ : a.PositiveSides i j ⊕ ↥R₀ → (ℝ × ℝ) × ℝ :=
    fun x => lowerHalf (a.arcEnd i j R₀ R₁ (x.map id Sum.inl))
  let s₃ : b.PositiveSides i j ⊕ ↥R₂ → (ℝ × ℝ) × ℝ :=
    fun x => upperHalf (b.arcStart i j R₁ R₂ (x.map id Sum.inr))
  let t₃ : b.PositiveSides i j ⊕ ↥R₂ → (ℝ × ℝ) × ℝ :=
    fun x => upperHalf (b.arcEnd i j R₁ R₂ (x.map id Sum.inr))
  let u : ↥R₁ → (ℝ × ℝ) × ℝ := fun r => (r.1.1, 1 / 2)
  let d : ↥R₁ → (ℝ × ℝ) × ℝ := fun r => (r.1.2, 1 / 2)
  let φA : a.PositiveSides i j ⊕ (↥R₀ ⊕ ↥R₁) ≃ (a.PositiveSides i j ⊕ ↥R₀) ⊕ ↥R₁ :=
    (Equiv.sumAssoc _ _ _).symm
  let φB : b.PositiveSides i j ⊕ (↥R₁ ⊕ ↥R₂) ≃ (b.PositiveSides i j ⊕ ↥R₂) ⊕ ↥R₁ :=
    ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm
  let φC : c.PositiveSides i j ⊕ (↥R₀ ⊕ ↥R₂) ≃
      (a.PositiveSides i j ⊕ ↥R₀) ⊕ (b.PositiveSides i j ⊕ ↥R₂) :=
    (e.symm.sumCongr (Equiv.refl _)).trans (Equiv.sumSumSumComm _ _ _ _)
  have sA : ∀ x, Sum.elim s₁ u (φA x) = lowerHalf (a.arcStart i j R₀ R₁ x) ∧
      Sum.elim t₁ d (φA x) = lowerHalf (a.arcEnd i j R₀ R₁ x) := by
    rintro (x | r | r)
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · constructor <;> simp [φA, u, d, Colouring.arcStart, Colouring.arcEnd, lowerHalf]
  have sB : ∀ x, Sum.elim s₃ d (φB x) = upperHalf (b.arcStart i j R₁ R₂ x) ∧
      Sum.elim t₃ u (φB x) = upperHalf (b.arcEnd i j R₁ R₂ x) := by
    rintro (x | r | r)
    · exact ⟨rfl, rfl⟩
    · constructor <;> simp [φB, u, d, Colouring.arcStart, Colouring.arcEnd, upperHalf]
    · exact ⟨rfl, rfl⟩
  have sC : ∀ x, Sum.elim s₁ s₃ (φC x) = id (c.arcStart i j R₀ R₂ x) ∧
      Sum.elim t₁ t₃ (φC x) = id (c.arcEnd i j R₀ R₂ x) := by
    rintro (x | r | r)
    · obtain ⟨y, rfl⟩ := e.surjective x
      rcases y with y | y
      · have hy : φC (Sum.inl (e (Sum.inl y))) = Sum.inl (Sum.inl y) := by simp [φC]
        rw [hy]
        simp only [Colouring.arcStart, Colouring.arcEnd, Sum.elim_inl, id_eq, s₁, t₁, Sum.map_inl]
        rw [he]
        exact ⟨(F.head_lowerSide G y.1).symm, (F.tail_lowerSide G y.1).symm⟩
      · have hy : φC (Sum.inl (e (Sum.inr y))) = Sum.inr (Sum.inl y) := by simp [φC]
        rw [hy]
        simp only [Colouring.arcStart, Colouring.arcEnd, Sum.elim_inl, Sum.elim_inr, id_eq,
          s₃, t₃, Sum.map_inl]
        rw [he]
        exact ⟨(F.head_upperSide G y.1).symm, (F.tail_upperSide G y.1).symm⟩
    · constructor <;> simp [φC, s₁, t₁, Colouring.arcStart, Colouring.arcEnd, lowerHalf]
    · constructor <;> simp [φC, s₃, t₃, Colouring.arcStart, Colouring.arcEnd, upperHalf]
  have key := (hA.congr φA lowerHalf_injective (fun x => (sA x).1) fun x => (sA x).2).even_count_glue
    (hB.congr φB upperHalf_injective (fun x => (sB x).1) fun x => (sB x).2)
    (hC.congr φC Function.injective_id (fun x => (sC x).1) fun x => (sC x).2)
    (fun r r' hrr => Set.disjoint_left.1
      (disjoint_startsAt_endsAt F a i j (z := 1) (Or.inr rfl))
      ((h₁.mem_down _).2 ⟨r'.1, r'.2, rfl⟩)
      (by
        have : r.1.1 = r'.1.2 := congrArg Prod.fst hrr
        exact this ▸ (h₁.mem_up _).2 ⟨r.1, r.2, rfl⟩))
  rw [arcCircleCount_congr φA lowerHalf_injective (fun x => (sA x).1) (fun x => (sA x).2),
    arcCircleCount_congr φB upperHalf_injective (fun x => (sB x).1) (fun x => (sB x).2),
    arcCircleCount_congr φC Function.injective_id (fun x => (sC x).1) (fun x => (sC x).2),
    Nat.card_eq_fintype_card, Fintype.card_coe] at key
  exact key

end SlabFoam

end GlFoam

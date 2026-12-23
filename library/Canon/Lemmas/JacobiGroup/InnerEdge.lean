/-
Edges between two trivalent vertices and the moves of the IHX relation.
-/
import Canon.Lemmas.JacobiGroup.Antisymmetry
import Canon.Lemmas.Perm.LocalCycle

/-!
# Inner edges and the moves of the IHX relation

At an edge between two different trivalent vertices four further half-edges meet. This file permutes
them. The moves of the antisymmetry and IHX relations are of this form.

## Main definitions

* `UniTrivalentGraph.IsInner`: an edge between two different trivalent vertices.
* `UniTrivalentGraph.IsInner.glue`: the graph with the four half-edges next to it permuted.

## Main results

* `UniTrivalentGraph.IsInner.ihxMove_eq_glue`: the move of the IHX relation.
* `UniTrivalentGraph.IsInner.isGenerator_glue`: the graph is a generator again.
-/

open Set

namespace UniTrivalentGraph

section General

variable {α : Type*} (D : UniTrivalentGraph α) (u : D.HalfEdge)

/-- The edge of `u` joins two different trivalent vertices. -/
structure IsInner : Prop where
  rot_ne : D.rot u ≠ u
  rot_pair_ne : D.rot (D.pair u) ≠ D.pair u
  pair_ne_rot : D.pair u ≠ D.rot u
  pair_ne_rot_rot : D.pair u ≠ D.rot (D.rot u)

variable {D u}

theorem rot_rot_ne {x : D.HalfEdge} (hx : D.rot x ≠ x) : D.rot (D.rot x) ≠ x :=
  fun e => hx ((congrArg D.rot e).symm.trans (D.rot_rot_rot x))

theorem rot_rot_ne_rot {x : D.HalfEdge} (hx : D.rot x ≠ x) : D.rot (D.rot x) ≠ D.rot x :=
  fun e => hx (D.rot_injective e)

namespace IsInner

variable (hu : D.IsInner u)

include hu

theorem not_isAt {x y : D.HalfEdge} (hx : D.IsAt u x) (hy : D.IsAt (D.pair u) y) : x ≠ y := by
  rintro rfl
  rcases hx.trans hy.symm with h | h | h
  exacts [D.pair_ne u h, hu.pair_ne_rot h, hu.pair_ne_rot_rot h]

/-- The four half-edges next to an inner edge. -/
def slots : Fin 4 ↪ D.HalfEdge where
  toFun := ![D.rot u, D.rot (D.rot u), D.rot (D.pair u), D.rot (D.rot (D.pair u))]
  inj' := by
    have h1 := rot_rot_ne_rot hu.rot_ne
    have h2 := rot_rot_ne_rot hu.rot_pair_ne
    have h3 := hu.not_isAt (.inr (.inl rfl)) (.inr (.inl rfl))
    have h4 := hu.not_isAt (.inr (.inl rfl)) (.inr (.inr rfl))
    have h5 := hu.not_isAt (.inr (.inr rfl)) (.inr (.inl rfl))
    have h6 := hu.not_isAt (.inr (.inr rfl)) (.inr (.inr rfl))
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by assumption) |
      exact absurd h.symm (by assumption)

theorem mem_range_slots {x : D.HalfEdge} : x ∈ range hu.slots ↔
    x = D.rot u ∨ x = D.rot (D.rot u) ∨ x = D.rot (D.pair u) ∨ x = D.rot (D.rot (D.pair u)) := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem self_notMem_range_slots : u ∉ range hu.slots := by
  rw [hu.mem_range_slots]
  rintro (h | h | h | h)
  exacts [hu.rot_ne h.symm, rot_rot_ne hu.rot_ne h.symm,
    hu.not_isAt (.inl rfl) (.inr (.inl rfl)) h, hu.not_isAt (.inl rfl) (.inr (.inr rfl)) h]

theorem pair_notMem_range_slots : D.pair u ∉ range hu.slots := by
  rw [hu.mem_range_slots]
  rintro (h | h | h | h)
  exacts [hu.pair_ne_rot h, hu.pair_ne_rot_rot h, hu.rot_pair_ne h.symm,
    rot_rot_ne hu.rot_pair_ne h.symm]

theorem notMem_range_slots_of_rot_eq {x : D.HalfEdge} (hx : D.rot x = x) : x ∉ range hu.slots := by
  rw [hu.mem_range_slots]
  rintro (rfl | rfl | rfl | rfl)
  exacts [hu.rot_ne (D.rot_injective hx), rot_rot_ne_rot hu.rot_ne (D.rot_injective hx),
    hu.rot_pair_ne (D.rot_injective hx), rot_rot_ne_rot hu.rot_pair_ne (D.rot_injective hx)]

/-- The permutation of the half-edges next to an inner edge. -/
noncomputable def slotPerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm D.HalfEdge :=
  σ.viaEmbedding hu.slots

/-- The graph `D` with the edges that meet an inner edge permuted. -/
noncomputable def glue (σ : Equiv.Perm (Fin 4)) : UniTrivalentGraph α :=
  D.conjPair (hu.slotPerm σ)

variable (σ τ : Equiv.Perm (Fin 4))

theorem slotPerm_slots (i : Fin 4) : hu.slotPerm σ (hu.slots i) = hu.slots (σ i) :=
  σ.viaEmbedding_apply _ _

theorem slotPerm_of_notMem {x : D.HalfEdge} (hx : x ∉ range hu.slots) : hu.slotPerm σ x = x :=
  σ.viaEmbedding_apply_of_notMem _ _ hx

theorem glue_pair (x : D.HalfEdge) :
    (hu.glue σ).pair (hu.slotPerm σ x) = hu.slotPerm σ (D.pair x) :=
  congrArg (hu.slotPerm σ) (congrArg D.pair ((hu.slotPerm σ).symm_apply_apply x))

theorem glue_pair_of_notMem {x : D.HalfEdge} (hx : x ∉ range hu.slots)
    (hx' : D.pair x ∉ range hu.slots) : (hu.glue σ).pair x = D.pair x := by
  have h := hu.glue_pair σ x
  rwa [hu.slotPerm_of_notMem σ hx, hu.slotPerm_of_notMem σ hx'] at h

theorem glue_pair_self : (hu.glue σ).pair u = D.pair u :=
  hu.glue_pair_of_notMem σ hu.self_notMem_range_slots hu.pair_notMem_range_slots

theorem isInner_glue : (hu.glue σ).IsInner u where
  rot_ne := hu.rot_ne
  rot_pair_ne := by
    rw [hu.glue_pair_self]
    exact hu.rot_pair_ne
  pair_ne_rot := by
    rw [hu.glue_pair_self]
    exact hu.pair_ne_rot
  pair_ne_rot_rot := by
    rw [hu.glue_pair_self]
    exact hu.pair_ne_rot_rot

theorem slots_isInner_glue : (hu.isInner_glue σ).slots = hu.slots :=
  DFunLike.coe_injective (congrArg
    (fun y => ![D.rot u, D.rot (D.rot u), D.rot y, D.rot (D.rot y)]) (hu.glue_pair_self σ))

theorem glue_glue : (hu.isInner_glue σ).glue τ = hu.glue (τ * σ) := by
  have h1 : (hu.isInner_glue σ).slotPerm τ = hu.slotPerm τ :=
    congrArg (Equiv.Perm.viaEmbedding τ) (hu.slots_isInner_glue σ)
  have h2 : hu.slotPerm τ * hu.slotPerm σ = hu.slotPerm (τ * σ) :=
    (Equiv.Perm.viaEmbedding_mul _ _ _).symm
  exact (congrArg (hu.glue σ).conjPair h1).trans (congrArg D.conjPair h2)

theorem glue_one : hu.glue 1 = D := by
  have h1 : hu.slotPerm 1 = 1 := map_one (Equiv.Perm.viaEmbeddingHom hu.slots)
  exact congrArg D.conjPair h1

theorem asMove_eq_glue : D.asMove u = hu.glue (Equiv.swap 0 1) :=
  congrArg D.conjPair (Equiv.Perm.viaEmbedding_swap hu.slots 0 1).symm

theorem asMove_pair_eq_glue : D.asMove (D.pair u) = hu.glue (Equiv.swap 2 3) :=
  congrArg D.conjPair (Equiv.Perm.viaEmbedding_swap hu.slots 2 3).symm

theorem slotPerm_swap_mul_swap : hu.slotPerm (Equiv.swap 0 1 * Equiv.swap 1 2) =
    Equiv.swap (D.rot u) (D.rot (D.rot u)) * Equiv.swap (D.rot (D.rot u)) (D.rot (D.pair u)) := by
  rw [slotPerm, Equiv.Perm.viaEmbedding_mul, Equiv.Perm.viaEmbedding_swap,
    Equiv.Perm.viaEmbedding_swap]
  rfl

theorem ihxMove_eq_glue : D.ihxMove u = hu.glue (Equiv.swap 0 1 * Equiv.swap 1 2) :=
  congrArg D.conjPair hu.slotPerm_swap_mul_swap.symm

theorem ihxMove_ihxMove_eq_glue : (D.ihxMove u).ihxMove u =
    hu.glue (Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2)) :=
  (congrArg (fun ρ => (D.conjPair ρ).ihxMove u) hu.slotPerm_swap_mul_swap.symm).trans
    ((hu.isInner_glue _).ihxMove_eq_glue.trans (hu.glue_glue _ _))

theorem isInner_ihxMove : (D.ihxMove u).IsInner u := by
  have h : (D.conjPair (hu.slotPerm (Equiv.swap 0 1 * Equiv.swap 1 2))).IsInner u :=
    hu.isInner_glue _
  rwa [hu.slotPerm_swap_mul_swap] at h

theorem isAt_slots (i : Fin 4) : D.IsAt u (hu.slots i) ∨ D.IsAt (D.pair u) (hu.slots i) := by
  fin_cases i
  exacts [.inl (.inr (.inl rfl)), .inl (.inr (.inr rfl)), .inr (.inr (.inl rfl)),
    .inr (.inr (.inr rfl))]

theorem notMem_range_slots_of_not_isAt {x : D.HalfEdge} (h1 : ¬ D.IsAt u x)
    (h2 : ¬ D.IsAt (D.pair u) x) : x ∉ range hu.slots := by
  rintro ⟨i, rfl⟩
  exact (hu.isAt_slots i).elim h1 h2

theorem slotPerm_of_not_isAt {x : D.HalfEdge} (h1 : ¬ D.IsAt u x) (h2 : ¬ D.IsAt (D.pair u) x) :
    hu.slotPerm σ x = x :=
  hu.slotPerm_of_notMem σ (hu.notMem_range_slots_of_not_isAt h1 h2)

/-- Permuting the edges keeps strictness. -/
theorem isStrict_glue (hD : D.IsStrict) : (hu.glue σ).IsStrict := by
  let R : D.HalfEdge → D.HalfEdge → Prop :=
    fun a b => b = (hu.glue σ).pair a ∨ b = (hu.glue σ).rot a
  have hrot {w h : D.HalfEdge} (hw : D.IsAt w h) : Relation.ReflTransGen R w h := by
    rcases hw with rfl | rfl | rfl
    exacts [.refl, .single (.inr rfl), .tail (.single (.inr rfl)) (.inr rfl)]
  have h1 : R u (D.pair u) := .inl (hu.glue_pair_self σ).symm
  have h2 : R (D.pair u) u := .inl (((hu.glue σ).pair_pair u).symm.trans
    (congrArg (hu.glue σ).pair (hu.glue_pair_self σ)))
  have h3 {x : D.HalfEdge} (hx : D.IsAt u x ∨ D.IsAt (D.pair u) x) :
      Relation.ReflTransGen R u x ∧ Relation.ReflTransGen R x u := by
    rcases hx with hx | hx
    · exact ⟨hrot hx, hrot hx.symm⟩
    · exact ⟨.head h1 (hrot hx), .tail (hrot hx.symm) h2⟩
  have h4 {x : D.HalfEdge} (hx : D.IsAt u x ∨ D.IsAt (D.pair u) x) :
      D.IsAt u (hu.slotPerm σ x) ∨ D.IsAt (D.pair u) (hu.slotPerm σ x) := by
    by_cases hx' : x ∈ range hu.slots
    · obtain ⟨i, rfl⟩ := hx'
      rw [hu.slotPerm_slots]
      exact hu.isAt_slots _
    · rwa [hu.slotPerm_of_notMem σ hx']
  refine hD.of_map hD.1 (hu.slotPerm σ) (fun x hx => ?_)
    (fun x => ⟨.single (.inl (hu.glue_pair σ x).symm), ?_⟩) (hu.slotPerm σ).surjective
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hx
    rwa [hu.slotPerm_of_notMem σ (hu.notMem_range_slots_of_rot_eq (D.rot_eq_of_foot x a ha))]
  · by_cases hx : D.IsAt u x ∨ D.IsAt (D.pair u) x
    · exact (h3 (h4 hx)).2.trans (h3 (h4 (hx.imp isAt_rot.2 isAt_rot.2))).1
    · have hx := not_or.1 hx
      rw [hu.slotPerm_of_not_isAt σ hx.1 hx.2,
        hu.slotPerm_of_not_isAt σ (isAt_rot.not.2 hx.1) (isAt_rot.not.2 hx.2)]
      exact .single (.inr rfl)

/-- A resolution away from an inner edge can be made before or after a permutation of the edges. -/
theorem exists_isSTUResolution_glue {T : UniTrivalentGraph α} {h₀ : D.HalfEdge} {a b : α}
    (hT : D.IsSTUResolution T h₀ a b) (h : D.IsLeg h₀) (h1 : ¬ D.IsAt u (D.pair h₀))
    (h2 : ¬ D.IsAt (D.pair u) (D.pair h₀)) :
    ∃ (t : T.HalfEdge) (ht : T.IsInner t), ∀ σ, (hu.glue σ).IsSTUResolution (ht.glue σ) h₀ a b := by
  obtain ⟨e, he, hr, hc⟩ := hT
  obtain ⟨t, ht⟩ := (hr u).2 ⟨fun e => hu.rot_ne (e ▸ h.rot_self), fun e => h1 (e ▸ .inl rfl)⟩
  have hpair (x : T.HalfEdge) : e (T.pair x) = D.pair (e x) := (hc x).1.symm
  have hrot {x : T.HalfEdge} (hx : D.IsAt u (e x) ∨ D.IsAt (D.pair u) (e x)) :
      e (T.rot x) = D.rot (e x) := by
    have h3 := (hc x).2
    rw [if_neg, if_neg] at h3
    · exact h3.1.symm
    all_goals
      intro h4
      simp only [h4, isAt_rot] at hx
      exact hx.elim h1 h2
  have e1 : e (T.rot t) = D.rot u := by rw [hrot (.inl (.inl ht)), ht]
  have e2 : e (T.rot (T.rot t)) = D.rot (D.rot u) := by rw [hrot (.inl (.inr (.inl e1))), e1]
  have e3 : e (T.pair t) = D.pair u := by rw [hpair, ht]
  have e4 : e (T.rot (T.pair t)) = D.rot (D.pair u) := by rw [hrot (.inr (.inl e3)), e3]
  have e5 : e (T.rot (T.rot (T.pair t))) = D.rot (D.rot (D.pair u)) := by
    rw [hrot (.inr (.inr (.inl e4))), e4]
  have hti : T.IsInner t := by
    constructor
    · exact fun h => hu.rot_ne (by rw [← e1, h, ht])
    · exact fun h => hu.rot_pair_ne (by rw [← e4, h, e3])
    · exact fun h => hu.pair_ne_rot (by rw [← e1, ← h, e3])
    · exact fun h => hu.pair_ne_rot_rot (by rw [← e2, ← h, e3])
  have hslots (i : Fin 4) : e (hti.slots i) = hu.slots i := by
    fin_cases i
    exacts [e1, e2, e4, e5]
  refine ⟨t, hti, fun σ => ?_⟩
  have hperm (x : T.HalfEdge) : hu.slotPerm σ (e x) = e (hti.slotPerm σ x) := by
    by_cases hx : x ∈ range hti.slots
    · obtain ⟨i, rfl⟩ := hx
      rw [hslots, hu.slotPerm_slots, hti.slotPerm_slots, hslots]
    · rw [hti.slotPerm_of_notMem σ hx, hu.slotPerm_of_notMem σ]
      rintro ⟨i, hi⟩
      rw [← hslots] at hi
      exact hx ⟨i, he hi⟩
  have h0 : (hu.glue σ).pair h₀ = D.pair h₀ :=
    hu.glue_pair_of_notMem σ (hu.notMem_range_slots_of_rot_eq h.rot_self)
      (hu.notMem_range_slots_of_not_isAt h1 h2)
  refine ⟨e, he, fun y => ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [h0]
    exact hr y
  · obtain ⟨x, rfl⟩ := (hti.slotPerm σ).surjective x
    rw [← hperm, hu.glue_pair, hti.glue_pair, ← hperm, hpair]
  · rw [h0]
    exact (hc x).2

end IsInner

end General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : LinkPattern 𝓜 M} {k : ℕ} {D : UniTrivalentGraph P.Source} {u : D.HalfEdge}

namespace IsInner

variable (hu : D.IsInner u)

include hu

/-- Permuting the edges takes generators to generators. -/
theorem isGenerator_glue (hD : IsGenerator P k D) (σ : Equiv.Perm (Fin 4)) :
    IsGenerator P k (hu.glue σ) :=
  ⟨hu.isStrict_glue σ hD.1, hD.2.1, hD.2.2⟩

theorem isGenerator_ihxMove (hD : IsGenerator P k D) : IsGenerator P k (D.ihxMove u) :=
  hu.ihxMove_eq_glue ▸ hu.isGenerator_glue hD _

/-- Exchanging the edges at each of the two ends does not change the class. -/
theorem jacobiClass_glue_swap_swap (σ : Equiv.Perm (Fin 4)) :
    jacobiClass k (hu.glue (Equiv.swap 0 1 * (Equiv.swap 2 3 * σ))) =
      jacobiClass k (hu.glue σ) := by
  have h1 := hu.isInner_glue σ
  have h2 := hu.isInner_glue (Equiv.swap 2 3 * σ)
  rw [← hu.glue_glue, ← h2.asMove_eq_glue, jacobiClass_asMove h2.rot_ne, ← hu.glue_glue,
    ← h1.asMove_pair_eq_glue, jacobiClass_asMove h1.rot_pair_ne, neg_neg]

/-- Exchanging the two ends does not change the class. -/
theorem jacobiClass_glue_exchange :
    jacobiClass k (hu.glue (Equiv.swap 0 2 * Equiv.swap 1 3)) = jacobiClass k D := by
  set ρ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hρ
  let e : Equiv.Perm D.HalfEdge := hu.slotPerm ρ * Equiv.swap u (D.pair u)
  have hpair (x : D.HalfEdge) :
      D.pair (Equiv.swap u (D.pair u) x) = Equiv.swap u (D.pair u) (D.pair x) := by
    rw [D.pair_injective.map_swap, D.pair_pair, Equiv.swap_comm]
  have h1 : e u = D.pair u := (congrArg _ (Equiv.swap_apply_left _ _)).trans
    (hu.slotPerm_of_notMem ρ hu.pair_notMem_range_slots)
  have h2 : e (D.pair u) = u := (congrArg _ (Equiv.swap_apply_right _ _)).trans
    (hu.slotPerm_of_notMem ρ hu.self_notMem_range_slots)
  have h3 (i : Fin 4) : e (hu.slots i) = hu.slots (ρ i) :=
    (congrArg _ (Equiv.swap_apply_of_ne_of_ne (fun h => hu.self_notMem_range_slots ⟨i, h⟩)
      fun h => hu.pair_notMem_range_slots ⟨i, h⟩)).trans (hu.slotPerm_slots ρ i)
  have h4 {x : D.HalfEdge} (hx : ¬ D.IsAt u x) (hx' : ¬ D.IsAt (D.pair u) x) : e x = x :=
    (congrArg _ (Equiv.swap_apply_of_ne_of_ne (fun h => hx (.inl h)) fun h => hx' (.inl h))).trans
      (hu.slotPerm_of_not_isAt ρ hx hx')
  have hρ0 : ρ 0 = 2 := by decide
  have hρ1 : ρ 1 = 3 := by decide
  have hρ2 : ρ 2 = 0 := by decide
  have hρ3 : ρ 3 = 1 := by decide
  have hrot (x : D.HalfEdge) : D.rot (e x) = e (D.rot x) := by
    by_cases hx : D.IsAt u x
    · rcases hx with rfl | rfl | rfl
      · exact (congrArg D.rot h1).trans ((h3 0).trans (congrArg hu.slots hρ0)).symm
      · exact (congrArg D.rot ((h3 0).trans (congrArg hu.slots hρ0))).trans
          ((h3 1).trans (congrArg hu.slots hρ1)).symm
      · rw [D.rot_rot_rot, h1]
        exact (congrArg D.rot ((h3 1).trans (congrArg hu.slots hρ1))).trans (D.rot_rot_rot _)
    · by_cases hx' : D.IsAt (D.pair u) x
      · rcases hx' with rfl | rfl | rfl
        · exact (congrArg D.rot h2).trans ((h3 2).trans (congrArg hu.slots hρ2)).symm
        · exact (congrArg D.rot ((h3 2).trans (congrArg hu.slots hρ2))).trans
            ((h3 3).trans (congrArg hu.slots hρ3)).symm
        · rw [D.rot_rot_rot, h2]
          exact (congrArg D.rot ((h3 3).trans (congrArg hu.slots hρ3))).trans (D.rot_rot_rot _)
      · rw [h4 hx hx', h4 (isAt_rot.not.2 hx) (isAt_rot.not.2 hx')]
  have hfoot (x : D.HalfEdge) : D.foot (e x) = D.foot x := by
    by_cases hx : D.rot x = x
    · rw [h4]
      · rintro (rfl | rfl | rfl)
        exacts [hu.rot_ne hx, hu.rot_ne (D.rot_injective hx),
          hu.rot_ne (D.rot_injective (D.rot_injective hx))]
      · rintro (rfl | rfl | rfl)
        exacts [hu.rot_pair_ne hx, hu.rot_pair_ne (D.rot_injective hx),
          hu.rot_pair_ne (D.rot_injective (D.rot_injective hx))]
    · have hnone (y : D.HalfEdge) (hy : D.rot y ≠ y) : D.foot y = none := by
        by_contra hn
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hn
        exact hy (D.rot_eq_of_foot y a ha)
      rw [hnone x hx, hnone]
      rw [hrot]
      exact fun h => hx (e.injective h)
  exact (jacobiClass_eq_of_equiv (D := D) (D' := hu.glue ρ) e fun x =>
    ⟨(hu.glue_pair ρ _).trans (congrArg (hu.slotPerm ρ) (hpair x)), hrot x, hfoot x⟩).symm

end IsInner

end UniTrivalentGraph

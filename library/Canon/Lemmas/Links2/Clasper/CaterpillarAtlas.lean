/-
Atlases of star charts with the incidences of a caterpillar.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Rotate
import Canon.Lemmas.Clasper.Caterpillar
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.Clasper.YTreeCompare

/-!
# Atlases with the incidences of a caterpillar

If the nodes of a surface with an atlas of star charts lie in a row, with the leaf, if there is one,
at the first of them, the surface has after renumbering an atlas with the incidences of a
caterpillar.

## Main definitions and results

* `Clasper.otherPlace`: the place of the other end of the edge at a place.
* `Clasper.IsAtlas.exists_isAtlas_renumber`: renumbering the pieces and the slots of an atlas.
* `Clasper.IsAtlas.exists_isAtlas_catEnds`: the atlas with the incidences of a caterpillar.
-/

open Equiv Function

namespace Clasper

/-! ### The two ends of an edge -/

section Other

variable {nl nd nn ne : ℕ} (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)

/-- The place of the other end of the edge at a place. -/
def otherPlace (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
  ends.symm ((ends x).1, !(ends x).2)

variable {ends} {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}

theorem otherPlace_eq_iff :
    otherPlace ends x = y ↔ (ends y).1 = (ends x).1 ∧ (ends y).2 = !(ends x).2 := by
  rw [otherPlace, ends.symm_apply_eq, eq_comm, Prod.ext_iff]

@[simp]
theorem otherPlace_otherPlace : otherPlace ends (otherPlace ends x) = x := by
  simp [otherPlace]

theorem otherPlace_eq_comm : otherPlace ends x = y ↔ otherPlace ends y = x :=
  ⟨fun h => h ▸ otherPlace_otherPlace, fun h => h ▸ otherPlace_otherPlace⟩

theorem fst_ends_eq_iff : (ends x).1 = (ends y).1 ↔ y = x ∨ y = otherPlace ends x := by
  constructor
  · intro h
    rcases eq_or_ne (ends y).2 (ends x).2 with h' | h'
    · exact .inl (ends.injective (Prod.ext h.symm h'))
    · exact .inr (otherPlace_eq_iff.2 ⟨h.symm, by grind⟩).symm
  · rintro (rfl | rfl)
    · rfl
    · simp [otherPlace]

/-- In a connected surface with nodes the edge at a leaf or a disk-leaf runs to a node. -/
theorem exists_otherPlace_eq (hc : (incidenceGraph ends).Connected) (v₀ : Fin nn)
    (hx : ∀ v, x ≠ .inr (.inr v)) : ∃ v, otherPlace ends x = .inr (.inr v) := by
  by_contra! hv
  have hz : ∀ z, z = x ∨ z = otherPlace ends x → ∀ v, z ≠ .inr (.inr v) := by
    rintro z (rfl | rfl)
    exacts [hx, hv]
  have key : ∀ c, Relation.ReflTransGen (incidenceGraph ends).Adj (endConstituent x) c →
      ∃ z, (z = x ∨ z = otherPlace ends x) ∧ endConstituent z = c := by
    intro c hc
    induction hc with
    | refl => exact ⟨x, .inl rfl, rfl⟩
    | tail _ hadj ih =>
      obtain ⟨z, hzx, rfl⟩ := ih
      obtain ⟨-, y, w, hy, rfl, hyw⟩ := hadj
      obtain rfl : y = z := by
        have := hz z hzx
        rcases z with l | d | v <;> rcases y with l' | d' | v' <;> simp_all [endConstituent]
      refine ⟨w, ?_, rfl⟩
      rcases fst_ends_eq_iff.1 hyw with rfl | rfl <;> rcases hzx with rfl | rfl <;> simp
  obtain ⟨z, hzx, h⟩ := key (.inr (.inr v₀))
    ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hc.preconnected _ _))
  rcases z with l | d | v
  · simp [endConstituent] at h
  · simp [endConstituent] at h
  · exact hz _ hzx v rfl

end Other

/-! ### Renumbering the pieces and the slots -/

section Renumber

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **Renumbering the slots of the nodes** of an atlas of star charts, by any permutations. -/
theorem IsAtlas.exists_isAtlas_slots (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (σ : Fin nn → Perm (Fin 3)) :
    ∃ twist' χ', IsAtlas o γ leaf diskLeaf node edge
      ((sumCongr (.refl _) (sumCongr (.refl _) (prodShear (.refl _) σ))).trans ends) twist' χ' := by
  have key : ∀ (τ : Perm (Fin 3)) k, τ k = τ 0 + if τ 1 = τ 0 + 1 then k else -k := by decide
  have e : (sumCongr (.refl (Fin nl)) (sumCongr (.refl (Fin nd)) (prodShear (.refl _) σ))) =
      (turnPlace (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) fun v =>
        decide (σ v 1 ≠ σ v 0 + 1)))).trans (rotatePlace fun v => σ v 0) := by
    refine Equiv.ext ?_
    rintro (l | d | ⟨v, k⟩)
    · rfl
    · rfl
    · simp [turnPlace, rotatePlace, key (σ v) k]
  rw [e, trans_assoc]
  exact ⟨_, _, (h.rotate _).turn _⟩

/-- **Renumbering all pieces** of an atlas of star charts, and the slots of the nodes: if two places
have the same edge under the incidences `ends'` exactly when the renumbered places have the same
edge, then the renumbered surface has an atlas with the incidences `ends'`. -/
theorem IsAtlas.exists_isAtlas_renumber (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (πl : Perm (Fin nl)) (πd : Perm (Fin nd)) (πn : Perm (Fin nn)) (σ : Fin nn → Perm (Fin 3))
    (he : ∀ x y, (ends' x).1 = (ends' y).1 ↔
      (ends (sumCongr πl (sumCongr πd (prodShear πn σ)) x)).1 =
        (ends (sumCongr πl (sumCongr πd (prodShear πn σ)) y)).1) :
    ∃ (πe : Perm (Fin ne)) (twist' : Fin ne → Bool) (χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M),
      IsAtlas o γ (leaf ∘ πl) (diskLeaf ∘ πd) (node ∘ πn) (edge ∘ πe) ends' twist' χ' := by
  set P := sumCongr πl (sumCongr πd (prodShear πn σ)) with hP
  obtain ⟨t, χ', h'⟩ := h.exists_isAtlas_slots fun v => σ (πn.symm v)
  have hx : ∀ x, (sumCongr (.refl (Fin nl)) (sumCongr (.refl (Fin nd))
      (prodShear (.refl _) fun v => σ (πn.symm v)))) (Sum.map πl (Sum.map πd (Prod.map πn id)) x) =
        P x := by
    rintro (l | d | v) <;> simp [hP]
  let πe : Perm (Fin ne) := Equiv.ofBijective (fun e => (ends (P (ends'.symm (e, false)))).1)
    (Finite.injective_iff_bijective.1 fun e e' h => by simpa using (he _ _).2 h)
  have hπe : ∀ x, πe (ends' x).1 = (ends (P x)).1 := fun x => (he _ _).1 (by simp)
  refine ⟨πe, t ∘ πe, _, h'.relabel πl πd πn ?_ ?_ ?_⟩ <;> simp [hx, hπe, he]

/-- Two different constituents meet a common edge exactly when its two ends lie at them. -/
theorem IsAtlas.exists_edge_inter_nonempty_iff
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn}
    (hc : c ≠ c') :
    (∃ e, (edge e ∩ Sum.elim leaf (Sum.elim diskLeaf node) c).Nonempty ∧
        (edge e ∩ Sum.elim leaf (Sum.elim diskLeaf node) c').Nonempty) ↔
      ∃ x, endConstituent x = c ∧ endConstituent (otherPlace ends x) = c' := by
  simp only [h.edge_inter_nonempty_iff_exists]
  constructor
  · rintro ⟨e, ⟨b, rfl⟩, b', rfl⟩
    have hb : b' = !b := Bool.eq_not_iff.2 fun e => hc (by rw [e])
    exact ⟨_, rfl, by simp [otherPlace, hb]⟩
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨(ends x).1, ⟨(ends x).2, by simp⟩, _, rfl⟩

theorem endConstituent_eq_node_iff {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {v : Fin nn} :
    endConstituent x = .inr (.inr v) ↔ ∃ k, x = .inr (.inr (v, k)) := by
  rcases x with l | d | ⟨w, k⟩ <;> simp [endConstituent]

/-- Two different nodes meet a common edge exactly when an edge joins slots of them. -/
theorem IsAtlas.exists_edge_node_node_iff
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {v w : Fin nn} (hv : v ≠ w) :
    (∃ e, (edge e ∩ node v).Nonempty ∧ (edge e ∩ node w).Nonempty) ↔
      ∃ k k', otherPlace ends (.inr (.inr (v, k))) = .inr (.inr (w, k')) := by
  refine (h.exists_edge_inter_nonempty_iff (c := .inr (.inr v)) (c' := .inr (.inr w))
    (by simpa)).trans ?_
  simp only [endConstituent_eq_node_iff]
  exact ⟨fun ⟨_, ⟨k, rfl⟩, k', e⟩ => ⟨k, k', e⟩, fun ⟨k, k', e⟩ => ⟨_, ⟨k, rfl⟩, k', e⟩⟩

/-- A leaf and a node meet a common edge exactly when an edge joins the leaf to a slot. -/
theorem IsAtlas.exists_edge_leaf_node_iff
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {l : Fin nl} {v : Fin nn} :
    (∃ e, (edge e ∩ leaf l).Nonempty ∧ (edge e ∩ node v).Nonempty) ↔
      ∃ k, otherPlace ends (.inl l) = .inr (.inr (v, k)) := by
  refine (h.exists_edge_inter_nonempty_iff (c := .inl l) (c' := .inr (.inr v)) (by simp)).trans ?_
  simp only [endConstituent_eq_inl_iff, endConstituent_eq_node_iff, exists_eq_left]

end Renumber

/-! ### The places of a caterpillar -/

/-- The slot of the node number `i` of a caterpillar at which it is joined to the next node. -/
def nextSlot (i : ℕ) : Fin 3 := ⟨1 + i % 2, by omega⟩

section Caterpillar

variable {m nl nr : ℕ} {h : nl + nr = 1}

theorem otherPlace_catEnds_eq_iff {x y : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3} :
    otherPlace (catEnds m h) x = y ↔ catEdge m y = catEdge m x ∧ catSide m y = !catSide m x := by
  rw [otherPlace_eq_iff, Fin.ext_iff]
  rfl

/-- The edge at the leaf runs to the slot `0` of the first node. -/
theorem otherPlace_catEnds_leaf {v : Fin m} (hv : (v : ℕ) = 0) (l : Fin nl) :
    otherPlace (catEnds m h) (.inl l) = .inr (.inr (v, 0)) :=
  otherPlace_catEnds_eq_iff.2 ⟨by simp [catEdge, hv], by simp [catSide]⟩

/-- An edge between two nodes joins two consecutive ones. -/
theorem otherPlace_catEnds_node {i j : Fin m} {k k' : Fin 3}
    (hi : otherPlace (catEnds m h) (.inr (.inr (i, k))) = .inr (.inr (j, k'))) :
    (i : ℕ) + 1 = j ∧ k = nextSlot i ∧ k' = 0 ∨ (j : ℕ) + 1 = i ∧ k' = nextSlot j ∧ k = 0 := by
  obtain ⟨h1, h2⟩ := otherPlace_catEnds_eq_iff.1 hi
  have := i.isLt
  have := j.isLt
  simp only [catEdge, catSide] at h1 h2
  simp only [nextSlot, Fin.ext_iff, Fin.val_zero]
  split_ifs at h1 <;> simp_all <;> omega

/-- Slots with prescribed properties that hold at one slot each, and not at the same one. -/
theorem exists_perm_slots {P Q : Fin 3 → Prop} {c : Fin 3} (hc : c ≠ 0)
    (hP : ∀ a a', P a → P a' → a = a') (hQ : ∀ b b', Q b → Q b' → b = b')
    (hPQ : ∀ a, P a → ¬ Q a) :
    ∃ σ : Perm (Fin 3), (∀ a, P a → σ 0 = a) ∧ ∀ b, Q b → σ c = b := by
  have key : ∀ c a b : Fin 3, c ≠ 0 → a ≠ b → ∃ σ : Perm (Fin 3), σ 0 = a ∧ σ c = b := by decide
  have key' : ∀ a : Fin 3, a ≠ a + 1 := by decide
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a ≠ b ∧ (∀ x, P x → a = x) ∧ ∀ x, Q x → b = x := by
    by_cases hP' : ∃ a, P a
    · obtain ⟨a, ha⟩ := hP'
      by_cases hQ' : ∃ b, Q b
      · obtain ⟨b, hb⟩ := hQ'
        exact ⟨a, b, fun e => hPQ a ha (e ▸ hb), fun _ => hP _ _ ha, fun _ => hQ _ _ hb⟩
      · exact ⟨a, a + 1, key' a, fun _ => hP _ _ ha, fun x hx => (hQ' ⟨x, hx⟩).elim⟩
    · by_cases hQ' : ∃ b, Q b
      · obtain ⟨b, hb⟩ := hQ'
        exact ⟨b + 1, b, (key' b).symm, fun x hx => (hP' ⟨x, hx⟩).elim, fun _ => hQ _ _ hb⟩
      · exact ⟨0, 1, by decide, fun x hx => (hP' ⟨x, hx⟩).elim, fun x hx => (hQ' ⟨x, hx⟩).elim⟩
  obtain ⟨σ, rfl, rfl⟩ := key c a b hc hab
  exact ⟨σ, ha, hb⟩

theorem nextSlot_ne_zero (i : ℕ) : nextSlot i ≠ 0 := by
  simp [nextSlot, Fin.ext_iff]

variable {ends : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3 ≃ Fin (2 * m + 1) × Bool}
  {s : Perm (Fin m)}

/-- If the nodes lie in a row, in the order `s`, with the leaf at the first of them, their slots can
be renumbered as in a caterpillar. -/
theorem exists_rowSlots [Subsingleton (Fin nl)]
    (hs : ∀ i j : Fin m, (i : ℕ) + 1 = j →
      ∃ k k', otherPlace ends (.inr (.inr (s i, k))) = .inr (.inr (s j, k')))
    (hl : ∀ l (i : Fin m), (i : ℕ) = 0 → ∃ k, otherPlace ends (.inl l) = .inr (.inr (s i, k))) :
    ∃ σ : Fin m → Perm (Fin 3),
      (∀ i j : Fin m, (i : ℕ) + 1 = j →
        otherPlace ends (.inr (.inr (s i, σ i (nextSlot i)))) = .inr (.inr (s j, σ j 0))) ∧
      ∀ l (i : Fin m), (i : ℕ) = 0 → otherPlace ends (.inl l) = .inr (.inr (s i, σ i 0)) := by
  choose k k' hk using hs
  choose a ha using hl
  have key : ∀ i : Fin m, ∃ σ : Perm (Fin 3),
      (∀ x, ((∃ j hj, x = k' j i hj) ∨ ∃ l hi, x = a l i hi) → σ 0 = x) ∧
        ∀ x, (∃ j hj, x = k i j hj) → σ (nextSlot i) = x := by
    refine fun i => exists_perm_slots (nextSlot_ne_zero i) ?_ ?_ ?_
    · rintro _ _ (⟨j, hj, rfl⟩ | ⟨l, hi, rfl⟩) (⟨j', hj', rfl⟩ | ⟨l', hi', rfl⟩)
      · obtain rfl : j = j' := Fin.ext (by omega)
        rfl
      · omega
      · omega
      · rw [Subsingleton.elim l l']
    · rintro _ _ ⟨j, hj, rfl⟩ ⟨j', hj', rfl⟩
      obtain rfl : j = j' := Fin.ext (by omega)
      rfl
    · rintro _ (⟨j, hj, rfl⟩ | ⟨l, hi, rfl⟩) ⟨j', hj', e⟩
      · have h1 := otherPlace_eq_comm.1 (hk j i hj)
        rw [e, hk i j' hj'] at h1
        have h2 : j' = j := s.injective (by simp_all)
        omega
      · have h1 := otherPlace_eq_comm.1 (ha l i hi)
        rw [e, hk i j' hj'] at h1
        simp at h1
  choose σ hσ hσ' using key
  refine ⟨σ, fun i j hij => ?_, fun l i hi => ?_⟩
  · rw [hσ' i _ ⟨j, hij, rfl⟩, hσ j _ (.inl ⟨i, hij, rfl⟩), hk]
  · rw [hσ i _ (.inr ⟨l, hi, rfl⟩), ha]

/-- **The places of a surface whose nodes lie in a row.**  Let each of the nodes, in the order `s`,
be joined to the next one, the leaf, if there is one, to the first one and the disk-leaves to nodes.
Then the disk-leaves and the slots of the nodes can be renumbered so that the edges join the same
places as in a caterpillar. -/
theorem exists_rowPlaces (hm : 0 < m)
    (hs : ∀ i j : Fin m, (i : ℕ) + 1 = j →
      ∃ k k', otherPlace ends (.inr (.inr (s i, k))) = .inr (.inr (s j, k')))
    (hl : ∀ l (i : Fin m), (i : ℕ) = 0 → ∃ k, otherPlace ends (.inl l) = .inr (.inr (s i, k)))
    (hd : ∀ d, ∃ v, otherPlace ends (.inr (.inl d)) = .inr (.inr v)) :
    ∃ (πd : Perm (Fin (m + 1 + nr))) (σ : Fin m → Perm (Fin 3)), ∀ x,
      otherPlace ends (sumCongr (.refl _) (sumCongr πd (prodShear s σ)) x) =
        sumCongr (.refl _) (sumCongr πd (prodShear s σ)) (otherPlace (catEnds m h) x) := by
  have : Subsingleton (Fin nl) := Fin.subsingleton_iff_le_one.2 (by omega)
  obtain ⟨σ, hσ, hσ'⟩ := exists_rowSlots hs hl
  set S := prodShear s σ
  have hN : ∀ v w, otherPlace (catEnds m h) (.inr (.inr v)) = .inr (.inr w) →
      otherPlace ends (.inr (.inr (S v))) = .inr (.inr (S w)) := by
    rintro ⟨i, k⟩ ⟨j, k'⟩ e
    obtain ⟨hij, rfl, rfl⟩ | ⟨hij, rfl, rfl⟩ := otherPlace_catEnds_node e
    · exact hσ i j hij
    · exact otherPlace_eq_comm.1 (hσ j i hij)
  have hL : ∀ l v, otherPlace (catEnds m h) (.inl l) = .inr (.inr v) →
      otherPlace ends (.inl l) = .inr (.inr (S v)) := by
    intro l v e
    obtain rfl : (⟨0, hm⟩, 0) = v := by
      simpa [otherPlace_catEnds_leaf (v := (⟨0, hm⟩ : Fin m)) rfl] using e
    exact hσ' l _ rfl
  -- the disk-leaf at the corresponding place of the caterpillar
  have key : ∀ d, ∃ d' v, otherPlace ends (.inr (.inl d)) = .inr (.inr (S v)) ∧
      otherPlace (catEnds m h) (.inr (.inl d')) = .inr (.inr v) := by
    intro d
    obtain ⟨v, hv⟩ := hd d
    obtain ⟨v, rfl⟩ := S.surjective v
    rcases hw : otherPlace (catEnds m h) (.inr (.inr v)) with l | d' | w
    · have := hL l v (otherPlace_eq_comm.1 hw)
      rw [← hv] at this
      simpa using congrArg (otherPlace ends) this
    · exact ⟨d', v, hv, otherPlace_eq_comm.1 hw⟩
    · have := hN v w hw
      rw [otherPlace_eq_comm.1 hv] at this
      simp at this
  choose δ v hδ hδ' using key
  have hinj : Injective δ := fun d d' e => by
    have h1 := hδ' d
    rw [e, hδ'] at h1
    have h2 := hδ d
    rw [← Sum.inr_injective (Sum.inr_injective h1), ← hδ] at h2
    simpa using congrArg (otherPlace ends) h2
  let πd := (Equiv.ofBijective δ (Finite.injective_iff_bijective.1 hinj)).symm
  have hD : ∀ d v, otherPlace (catEnds m h) (.inr (.inl d)) = .inr (.inr v) →
      otherPlace ends (.inr (.inl (πd d))) = .inr (.inr (S v)) := by
    intro d v e
    obtain ⟨d, rfl⟩ := πd.symm.surjective d
    rw [apply_symm_apply, hδ]
    have := (hδ' d).symm.trans e
    rw [Sum.inr_injective (Sum.inr_injective this)]
  refine ⟨πd, σ, ?_⟩
  rintro (l | d | v)
  · have e := otherPlace_catEnds_leaf (h := h) (v := (⟨0, hm⟩ : Fin m)) rfl l
    rw [e]
    exact hL l _ e
  · obtain ⟨d, rfl⟩ := πd.symm.surjective d
    rw [show otherPlace (catEnds m h) (.inr (.inl (πd.symm d))) = _ from hδ' d]
    exact hD _ _ (hδ' d)
  · rcases hw : otherPlace (catEnds m h) (.inr (.inr v)) with l | d | w
    · exact otherPlace_eq_comm.1 (hL l v (otherPlace_eq_comm.1 hw))
    · exact otherPlace_eq_comm.1 (hD d v (otherPlace_eq_comm.1 hw))
    · exact hN v w hw

end Caterpillar

/-- Putting a node `v`, which is related to at most one other node, at the beginning of a row. -/
theorem exists_perm_first {m : ℕ} {R : Fin m → Fin m → Prop} (hR : ∀ i j, R i j → R j i)
    {s : Equiv.Perm (Fin m)} (hs : ∀ i j : Fin m, (i : ℕ) + 1 = j → R (s i) (s j)) (v : Fin m)
    (hv : {u | u ≠ v ∧ R v u}.Subsingleton) :
    ∃ s' : Equiv.Perm (Fin m), (∀ i j : Fin m, (i : ℕ) + 1 = j → R (s' i) (s' j)) ∧
      ∀ i : Fin m, (i : ℕ) = 0 → s' i = v := by
  obtain ⟨i, rfl⟩ := s.surjective v
  by_cases h0 : (i : ℕ) = 0
  · exact ⟨s, hs, fun j hj => congrArg s (Fin.ext (by omega))⟩
  by_cases h1 : (i : ℕ) + 1 = m
  · refine ⟨Fin.revPerm.trans s, fun j k h => hR _ _ (hs _ _ ?_), fun j hj =>
      congrArg s (Fin.ext ?_)⟩ <;> simp only [Fin.revPerm_apply, Fin.val_rev] <;> omega
  · obtain ⟨j, hj⟩ : ∃ j : Fin m, (j : ℕ) + 1 = i := ⟨⟨i - 1, by omega⟩, Nat.sub_add_cancel
      (Nat.pos_of_ne_zero h0)⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin m, (i : ℕ) + 1 = k := ⟨⟨i + 1, by omega⟩, rfl⟩
    have hjk : j = k := s.injective (hv ⟨fun e => ?_, hR _ _ (hs j i hj)⟩
      ⟨fun e => ?_, hs i k hk⟩)
    · omega
    · have := s.injective e
      omega
    · have := s.injective e
      omega

section Atlas

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {m nl nr : ℕ} {h : nl + nr = 1}
  {leaf : Fin nl → Set M} {diskLeaf : Fin (m + 1 + nr) → Set M} {node : Fin m → Set M}
  {edge : Fin (2 * m + 1) → Set M}
  {ends : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3 ≃ Fin (2 * m + 1) × Bool}
  {twist : Fin (2 * m + 1) → Bool} {χ : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m → ℝ × ℂ → M}

/-- **Atlases with the incidences of a caterpillar.**  If the nodes of a connected surface with an
atlas of star charts are joined, in the order `s`, each to the next one, and the leaf, if there is
one, to the first one, then the surface has after renumbering an atlas with the incidences of a
caterpillar. -/
theorem IsAtlas.exists_isAtlas_catEnds (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hc : (incidenceGraph ends).Connected) (s : Perm (Fin m))
    (hs : ∀ i j : Fin m, (i : ℕ) + 1 = j →
      ∃ k k', otherPlace ends (.inr (.inr (s i, k))) = .inr (.inr (s j, k')))
    (hl : ∀ l (i : Fin m), (i : ℕ) = 0 → ∃ k, otherPlace ends (.inl l) = .inr (.inr (s i, k))) :
    ∃ (πd : Perm (Fin (m + 1 + nr))) (πe : Perm (Fin (2 * m + 1))) (twist' : Fin (2 * m + 1) → Bool)
      (χ' : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m → ℝ × ℂ → M),
      IsAtlas o γ leaf (diskLeaf ∘ πd) (node ∘ s) (edge ∘ πe) (catEnds m h) twist' χ' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (Fin (2 * 0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨1, hA.exists_isAtlas_renumber (.refl _) 1 s (fun _ => 1)
      fun _ _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  · obtain ⟨πd, σ, hσ⟩ := exists_rowPlaces (h := h) hm hs hl
      fun d => exists_otherPlace_eq hc ⟨0, hm⟩ (by simp)
    exact ⟨πd, hA.exists_isAtlas_renumber (.refl _) πd s σ fun x y => by
      rw [fst_ends_eq_iff, fst_ends_eq_iff, hσ, (Equiv.injective _).eq_iff,
        (Equiv.injective _).eq_iff]⟩

end Atlas

end Clasper

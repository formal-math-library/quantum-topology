/-
Steps round a polygon between webs with integer corners.
-/
import Canon.Lemmas.FloerLinks.FlatMap.ConvexCycle
import Canon.Lemmas.FloerLinks.Reidemeister.LatticePicture
import Canon.Lemmas.FoamCategories.Lasagna.SaddleMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.StepNaturality

/-!
# Polygon steps on the lattice

Two lists of segments with integer ends differ by a turn round a strictly convex polygon when a
criterion holds that is computed.  So do the webs drawn by these lists, and then everything that
the foam of the step needs is computed as well.

## Main definitions

* `Supplements.LatticeStep.IsDrawnBy`: a web of thickness one drawn by a list.
* `Supplements.LatticeStep.IsStep`: the criterion.
* `Supplements.LatticeStep.IsStepMap`: a chain map of such steps.

## Main results

* `Supplements.LatticeStep.IsStep.isPolygonStep`: the step.
* `Supplements.LatticeStep.IsStep.exists_isStepMap`: its chain map.
-/

open GlFoam GlFoam.Witness FoamCat

namespace Supplements.LatticeStep

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {L L' : List ((ℤ × ℤ) × ℤ × ℤ)}
  {P : Fin n → ℤ × ℤ} {C : ℤ × ℤ}

/-- The segments of the web are those of the list, of thickness one. -/
def IsDrawnBy (Γ : PlaneWeb) (L : List ((ℤ × ℤ) × ℤ × ℤ)) : Prop :=
  ∃ σ : Fin Γ.numEdges ≃ Fin L.length, ∀ i, Γ.tail i = intPoint (L.get (σ i)).1 ∧
    Γ.head i = intPoint (L.get (σ i)).2 ∧ Γ.thickness i = 1

/-- The sides of a polygon. -/
def sides (P : Fin n → ℤ × ℤ) : List ((ℤ × ℤ) × ℤ × ℤ) :=
  List.ofFn fun j => (P j, P (j + 1))

/-- The other ends of the segments at a point. -/
def neighbours (L : List ((ℤ × ℤ) × ℤ × ℤ)) (x : ℤ × ℤ) : List (ℤ × ℤ) :=
  (L.filter fun s => s.1 = x).map Prod.snd ++ (L.filter fun s => s.2 = x).map Prod.fst

/-- The second list is the first with one turn round the polygon `P` about the point `C`; segments
meet one another and the polygon as they may, and at most three leave a point. -/
structure IsStep (L L' : List ((ℤ × ℤ) × ℤ × ℤ)) (P : Fin n → ℤ × ℤ) (C : ℤ × ℤ) : Prop where
  /-- The polygon turns left about the point. -/
  turn : ∀ j, 0 < intArea C (P j) (P (j + 1))
  /-- It is convex. -/
  side : ∀ j k, 0 ≤ intArea (P j) (P (j + 1)) (P k)
  /-- It has no straight angle. -/
  corner : ∀ j, 0 < intArea (P j) (P (j + 1)) (P (j - 1))
  /-- Its corners differ. -/
  injective : ∀ j k, P j = P k → j = k
  /-- The lists differ by its sides, up to segments there and back. -/
  step : (L' ++ (L ++ sides P).map Prod.swap).Perm (L'.map Prod.swap ++ (L ++ sides P))
  /-- Segments are the same up to direction or meet in common ends. -/
  meet : ∀ s ∈ L ++ L', ∀ t ∈ L ++ L', (s = t ∨ s = t.swap) ∨
    Apart s.1 s.2 t.1 t.2 ∨ Apart t.1 t.2 s.1 s.2
  /-- A segment is a side or meets the polygon in corners that are its ends. -/
  polygon : ∀ s ∈ L ++ L', (∃ j, s = (P j, P (j + 1)) ∨ s = (P (j + 1), P j)) ∨
    ∃ j, OutsideBox (List.ofFn P) s.1 s.2 ((P (j + 1)).2 - (P j).2) ((P j).1 - (P (j + 1)).1)
      (((P (j + 1)).2 - (P j).2) * (P j).1 + ((P j).1 - (P (j + 1)).1) * (P j).2)
  /-- At most three segments leave a point. -/
  valence : ∀ s ∈ L ++ L', (neighbours (L ++ L') s.1).dedup.length ≤ 3 ∧
    (neighbours (L ++ L') s.2).dedup.length ≤ 3

/-- One for a segment from `p` to `q`, minus one for a segment back. -/
noncomputable def jump (p q : ℝ × ℝ) (s : (ℤ × ℤ) × ℤ × ℤ) : ℤ := by
  classical
  exact (if intPoint s.1 = p ∧ intPoint s.2 = q then 1 else 0) -
    if intPoint s.1 = q ∧ intPoint s.2 = p then 1 else 0

/-- A segment back counts with the other sign. -/
theorem jump_swap (p q : ℝ × ℝ) (s : (ℤ × ℤ) × ℤ × ℤ) : jump p q s.swap = -jump p q s := by
  simp only [jump, Prod.fst_swap, Prod.snd_swap, neg_sub, and_comm]

/-- The flow of a web drawn by a list. -/
theorem IsDrawnBy.netFlow_eq (h : IsDrawnBy Γ L) (p q : ℝ × ℝ) :
    Γ.netFlow p q = (L.map (jump p q)).sum := by
  classical
  obtain ⟨σ, hσ⟩ := h
  simp only [PlaneWeb.netFlow, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [← Fin.sum_univ_fun_getElem, ← σ.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h₁, h₂, h₃⟩ := hσ i
  rw [h₁, h₂, h₃, Nat.cast_one]
  rfl

/-- The flow between points with integer coordinates. -/
theorem sum_jump_intPoint (L : List ((ℤ × ℤ) × ℤ × ℤ)) (x y : ℤ × ℤ) :
    (L.map (jump (intPoint x) (intPoint y))).sum = (L.count (x, y) : ℤ) - L.count (y, x) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    obtain ⟨a, b⟩ := s
    rw [List.map_cons, List.sum_cons, ih, List.count_cons, List.count_cons]
    simp only [jump, intPoint_injective.eq_iff, beq_iff_eq, Prod.mk.injEq]
    split_ifs <;> push_cast <;> ring

/-- The turns round a polygon. -/
theorem polygonTurns_eq (P : Fin n → ℤ × ℤ) (p q : ℝ × ℝ) :
    polygonTurns (fun j => intPoint (P j)) p q = ((sides P).map (jump p q)).sum := by
  rw [sides, List.map_ofFn, List.sum_ofFn]
  simp only [polygonTurns, jump, Function.comp_apply]

namespace IsStep

variable (h : IsStep L L' P C) (h₀ : IsDrawnBy Γ L) (h₁ : IsDrawnBy Γ' L')

include h

/-- The polygon is convex. -/
theorem isConvexFan : IsConvexFan (fun j => intPoint (P j)) (intPoint C) 1 := by
  have cast : ∀ a b c : ℤ × ℤ, det2 (intPoint b - intPoint a) (intPoint c - intPoint a) =
      (intArea a b c : ℝ) := fun a b c => by
    simp [det2, intPoint, intArea]
  refine ⟨fun j => ?_, fun j k => ?_, fun j k e => h.injective j k (intPoint_injective e)⟩
  · rw [one_mul, cast]
    exact_mod_cast h.turn j
  · rw [one_mul, cast]
    exact_mod_cast h.side j k

include h₀ h₁

omit [NeZero n] h in
/-- Every segment of the two webs is in one of the lists. -/
theorem exists_mem (x : Fin Γ.numEdges ⊕ Fin Γ'.numEdges) : ∃ s ∈ L ++ L',
    unionTail Γ Γ' x = intPoint s.1 ∧ unionHead Γ Γ' x = intPoint s.2 := by
  obtain ⟨σ, hσ⟩ := h₀
  obtain ⟨τ, hτ⟩ := h₁
  rcases x with i | i
  · exact ⟨_, List.mem_append_left _ (List.get_mem L (σ i)), (hσ i).1, (hσ i).2.1⟩
  · exact ⟨_, List.mem_append_right _ (List.get_mem L' (τ i)), (hτ i).1, (hτ i).2.1⟩

/-- The webs differ by one turn. -/
theorem netFlow_eq (p q : ℝ × ℝ) : Γ'.netFlow p q =
    Γ.netFlow p q + polygonTurns (fun j => intPoint (P j)) p q := by
  have e := (h.step.map (jump p q)).sum_eq
  rw [h₁.netFlow_eq, h₀.netFlow_eq, polygonTurns_eq]
  have key : ∀ K : List ((ℤ × ℤ) × ℤ × ℤ),
      ((K.map Prod.swap).map (jump p q)).sum = -(K.map (jump p q)).sum := fun K => by
    induction K with
    | nil => simp
    | cons s K ih => simp only [List.map_cons, List.sum_cons, jump_swap, ih]; ring
  simp only [List.map_append, List.sum_append, key] at e
  linarith

/-- At most three segments leave a point. -/
theorem valence_union (p : ℝ × ℝ) : Set.ncard {q | ∃ x,
    (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
      (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3 := by
  by_cases hp : ∃ s ∈ L ++ L', intPoint s.1 = p ∨ intPoint s.2 = p
  · obtain ⟨x, rfl, hx⟩ : ∃ x, intPoint x = p ∧ (neighbours (L ++ L') x).dedup.length ≤ 3 := by
      obtain ⟨s, hs, e | e⟩ := hp
      exacts [⟨_, e, (h.valence s hs).1⟩, ⟨_, e, (h.valence s hs).2⟩]
    refine le_trans (Set.ncard_le_ncard (t := intPoint '' ((neighbours (L ++ L') x).toFinset :
      Set (ℤ × ℤ))) ?_ (Set.toFinite _)) ((Set.ncard_image_le).trans ?_)
    · rintro q ⟨y, hy⟩
      obtain ⟨s, hs, ht, hh⟩ := exists_mem h₀ h₁ y
      rcases hy with ⟨e, rfl⟩ | ⟨rfl, e⟩
      · refine ⟨s.2, ?_, hh.symm⟩
        rw [Finset.mem_coe, List.mem_toFinset, neighbours, List.mem_append]
        exact .inl (List.mem_map_of_mem (List.mem_filter.2
          ⟨hs, decide_eq_true (intPoint_injective (ht.symm.trans e))⟩))
      · refine ⟨s.1, ?_, ht.symm⟩
        rw [Finset.mem_coe, List.mem_toFinset, neighbours, List.mem_append]
        exact .inr (List.mem_map_of_mem (List.mem_filter.2
          ⟨hs, decide_eq_true (intPoint_injective (hh.symm.trans e))⟩))
    · rw [Set.ncard_coe_finset, List.card_toFinset]
      exact hx
  · refine le_trans (le_of_eq ?_) (Nat.zero_le 3)
    convert Set.ncard_empty (ℝ × ℝ)
    refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨y, hy⟩ => hp ?_
    obtain ⟨s, hs, ht, hh⟩ := exists_mem h₀ h₁ y
    rcases hy with ⟨e, -⟩ | ⟨-, e⟩
    exacts [⟨s, hs, .inl (ht.symm.trans e)⟩, ⟨s, hs, .inr (hh.symm.trans e)⟩]

/-- **The step round the polygon.** -/
theorem isPolygonStep : IsPolygonStep Γ Γ' 1 (fun j => intPoint (P j)) (intPoint C) := by
  classical
  refine ⟨one_pos, ⟨1, h.isConvexFan⟩, fun p q => ?_, fun x y => ?_, fun x => ?_,
    h.valence_union h₀ h₁⟩
  · rw [h.netFlow_eq h₀ h₁ p q]
    simp [polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole]
  · obtain ⟨s, hs, e₁, e₂⟩ := exists_mem h₀ h₁ x
    obtain ⟨t, ht, e₃, e₄⟩ := exists_mem h₀ h₁ y
    rw [e₁, e₂, e₃, e₄]
    rcases h.meet s hs t ht with (rfl | rfl) | h' | h'
    · exact .inl rfl
    · exact .inl (Set.pair_comm _ _)
    · exact .inr (segment_meet_of_apart h')
    · refine .inr ?_
      rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  · obtain ⟨s, hs, e₁, e₂⟩ := exists_mem h₀ h₁ x
    rw [e₁, e₂]
    rcases h.polygon s hs with ⟨j, rfl | rfl⟩ | ⟨j, hj⟩
    · exact .inl ⟨j, rfl⟩
    · exact .inl ⟨j, Set.pair_comm _ _⟩
    · have hP : intPoint '' {z | z ∈ List.ofFn P} = Set.range fun j => intPoint (P j) := by
        ext x; simp [List.mem_ofFn]
      exact .inr (hP ▸ hull_inter_segment_of_outside hj)

/-- The step round the cycle of the corners. -/
theorem exists_isCycleStep :
    ∃ left, IsCycleStep Γ Γ' 1 (fun j => intPoint (P j)) left := by
  refine FloerLinks.exists_isCycleStep_of_strict (h.isPolygonStep h₀ h₁) (σ := 1) fun j => ?_
  have e : det2 (intPoint (P (j + 1)) - intPoint (P j)) (intPoint (P (j - 1)) - intPoint (P j)) =
      (intArea (P j) (P (j + 1)) (P (j - 1)) : ℝ) := by
    simp [det2, intPoint, intArea]
  rw [one_mul, e]
  exact_mod_cast h.corner j

omit h h₁ in
/-- The flow of the first web along a side. -/
theorem netFlow_side (j : Fin n) : Γ.netFlow (intPoint (P j)) (intPoint (P (j + 1))) =
    (L.count (P j, P (j + 1)) : ℤ) - L.count (P (j + 1), P j) := by
  rw [h₀.netFlow_eq, sum_jump_intPoint]

/-- If the first list leaves a side free, circles along the polygon have exits. -/
theorem hasExits {j : Fin n}
    (hj : (L.count (P j, P (j + 1)) : ℤ) - L.count (P (j + 1), P j) = 0) :
    HasExits Γ Γ' fun j => intPoint (P j) := by
  have e := netFlow_side h₀ (P := P) j
  have e' := h.netFlow_eq h₀ h₁ (intPoint (P j)) (intPoint (P (j + 1)))
  rw [polygonTurns_side (P := fun j => intPoint (P j))
    (fun j k e => h.injective j k (intPoint_injective e))
    (h.isPolygonStep h₀ h₁).toFlowStep.three_le] at e'
  exact ⟨⟨j, by omega⟩, ⟨j, by omega⟩, ⟨j, .inl (by omega)⟩⟩

end IsStep

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ}

/-- The chain map consists of the maps of foams that fill the polygon with a membrane on which
there are `i` dots. -/
def IsStepMap (P : Fin n → ℤ × ℤ) (C : ℤ × ℤ) (i : ℕ) (F : GradedChainMap N D D' d) : Prop :=
  ∀ r s, ∃ h : IsPolygonStep (D.resolution r) (D'.resolution s) 1 (fun j => intPoint (P j))
    (intPoint C), F.component r s = StateSpace.foamMap N ℤ (FoamBetween.polygonStep h (dotPower i))

/-- **The chain map of a step** between diagrams without crossings. -/
theorem IsStep.exists_isStepMap (h : IsStep L L' P C) (hD : D.numCrossings = 0)
    (hD' : D'.numCrossings = 0) (h₀ : ∀ r, IsDrawnBy (D.resolution r) L)
    (h₁ : ∀ s, IsDrawnBy (D'.resolution s) L') (i : ℕ) {j : Fin n}
    (hj : (L.count (P j, P (j + 1)) : ℤ) - L.count (P (j + 1), P j) = 0)
    (hd : 2 * d = 4 * (i : ℤ) - 2 * ((N : ℤ) - 1) + ∑ k, legWeight N 1
      ((L.count (P (k - 1), P k) : ℤ) - L.count (P k, P (k - 1)))
      ((L.count (P k, P (k + 1)) : ℤ) - L.count (P (k + 1), P k))) :
    ∃ F : GradedChainMap N D D' d, IsStepMap P C i F := by
  obtain ⟨F, hF⟩ := Crossingless.exists_chainMap_of_maps (d := d) hD hD'
    (fun r s => StateSpace.foamMap N ℤ
      (FoamBetween.polygonStep (h.isPolygonStep (h₀ r) (h₁ s)) (dotPower i)))
    fun r s j x hx => by
      obtain ⟨left, hc⟩ := h.exists_isCycleStep (h₀ r) (h₁ s)
      rw [foamMap_polygonStep _ hc _ (h.hasExits (h₀ r) (h₁ s) hj)
        (D.hasIntegralSplitting_resolution N r).isDualWeb
        (D'.hasIntegralSplitting_resolution N s).isDualWeb]
      refine hc.map_mem_part _ _ (e := i)
        (by simpa [dotPower] using (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 1)).pow i) ?_ hx
      rw [hd]
      have e : ∀ k, (D.resolution r).netFlow (intPoint (P (k - 1))) (intPoint (P k)) =
          (L.count (P (k - 1), P k) : ℤ) - L.count (P k, P (k - 1)) := fun k => by
        have := IsStep.netFlow_side (h₀ r) (P := P) (k - 1)
        rwa [sub_add_cancel] at this
      simp only [e, IsStep.netFlow_side (h₀ r)]
      push_cast
      ring
  exact ⟨F, fun r s => ⟨_, hF r s⟩⟩

end Supplements.LatticeStep

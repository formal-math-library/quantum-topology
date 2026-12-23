/-
The hexagon of the lemmas on closed polygons is a stick trefoil.
-/
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.PolygonExamples
import Canon.Lemmas.Diagram.PolygonFamilies
import Canon.Lemmas.Diagram.PolygonRoundingIsotopy
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.ClosedPolygon
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.PiecewiseLinear.PolygonChain
import Canon.Published3.Knot.StickTrefoil

/-!
# The stick trefoil

The hexagon `Knot.stickTrefoil` has a threefold symmetry about the line `x = y = z`.  Seen along
this line it has three crossings, and it draws the standard diagram of the left-handed trefoil.  So
it is a stick trefoil.

## Main results

* `Published3.Links.StickTrefoil.isDiagramOfPolygons_hexagon`: the diagram of the turned hexagon.
* `Published3.Links.StickTrefoil.isStickTrefoil_stickTrefoil`: the hexagon is a stick trefoil.
-/

noncomputable section

open Set Diagram Diagram.PolygonExamples Knot
open scoped Manifold

namespace Published3.Links.StickTrefoil

/-- The linear map `(x, y, z) ↦ (x - z, y - z, x + y + z)`, which makes the line `x = y = z`
vertical. -/
def turn : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0 - p 2, p 1 - p 2, p 0 + p 1 + p 2]
  invFun p := !₂[(2 * p 0 - p 1 + p 2) / 3, (2 * p 1 - p 0 + p 2) / 3, (p 2 - p 0 - p 1) / 3]
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv p := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv p := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The turned hexagon, with the second vertex taken first. -/
def hexagon : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[-1, -1, 1], !₂[2, 1, 0], !₂[0, 1, 1], !₂[-1, -2, 0], !₂[1, 0, 1], !₂[-1, 1, 0]]

/-- The vertices of the turned hexagon are the images of those of the hexagon. -/
theorem hexagon_eq (i : Fin 6) : hexagon i = turn (stickTrefoil (i + 1)) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [hexagon, turn, stickTrefoil] <;> norm_num

/-- Two distinct points of the turned hexagon with the same shadow lie on two of the edges `0`, `2`
and `4`, one at the position `1 / 7` and the other at the position `4 / 7`. -/
theorem hexagon_shadow (i i' : Fin 6) (s s' : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (h0 : polygonPath hexagon (i, s) 0 = polygonPath hexagon (i', s') 0)
    (h1 : polygonPath hexagon (i, s) 1 = polygonPath hexagon (i', s') 1) :
    (i = i' ∧ s = s') ∨
      (i = 0 ∧ s = 1 / 7 ∧ i' = 2 ∧ s' = 4 / 7) ∨ (i = 2 ∧ s = 4 / 7 ∧ i' = 0 ∧ s' = 1 / 7) ∨
      (i = 0 ∧ s = 4 / 7 ∧ i' = 4 ∧ s' = 1 / 7) ∨ (i = 4 ∧ s = 1 / 7 ∧ i' = 0 ∧ s' = 4 / 7) ∨
      (i = 2 ∧ s = 1 / 7 ∧ i' = 4 ∧ s' = 4 / 7) ∨ (i = 4 ∧ s = 4 / 7 ∧ i' = 2 ∧ s' = 1 / 7) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  rw [PolygonWitness.polygonPath_apply, PolygonWitness.polygonPath_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [hexagon] at h0 h1 <;>
    first
    | exact Or.inl ⟨rfl, by linarith⟩
    | exact Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, by linarith, rfl, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, by linarith, rfl, by linarith⟩)))))
    | (exfalso; linarith)

/-- The lower passages at the three crossings of the turned hexagon. -/
abbrev low (c : Fin 3) : (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ :=
  (⟨0, (![2, 0, 4] : Fin 3 → Fin 6) c⟩, 4 / 7)

/-- The higher passages at the three crossings of the turned hexagon. -/
abbrev high (c : Fin 3) : (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ :=
  (⟨0, (![0, 4, 2] : Fin 3 → Fin 6) c⟩, 1 / 7)

/-- Two distinct points of the turned hexagon with the same shadow are the two passages of one of
its three crossings. -/
theorem hexagon_coincidence {p q : (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ}
    (hp : p ∈ univ ×ˢ Ico (0 : ℝ) 1) (hq : q ∈ univ ×ˢ Ico (0 : ℝ) 1) (hne : p ≠ q)
    (h : polygonShadow (polygonPoint (single hexagon) p) =
      polygonShadow (polygonPoint (single hexagon) q)) :
    ∃ c, (p = low c ∧ q = high c) ∨ (p = high c ∧ q = low c) := by
  rw [param_eta p, param_eta q] at hne ⊢
  rcases hexagon_shadow p.1.2 q.1.2 p.2 q.2 hp.2 hq.2 (congrArg Prod.fst h)
    (congrArg Prod.snd h) with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd (by rw [h1, h2]) hne
  · rw [h1, h2, h3, h4]
    exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩

/-- The heights of the two passages at each crossing of the turned hexagon. -/
theorem hexagon_height (c : Fin 3) :
    polygonPoint (single hexagon) (low c) 2 < polygonPoint (single hexagon) (high c) 2 := by
  show polygonPath hexagon (_, 4 / 7) 2 < polygonPath hexagon (_, 1 / 7) 2
  rw [PolygonWitness.polygonPath_apply, PolygonWitness.polygonPath_apply]
  fin_cases c <;> simp [hexagon] <;> norm_num

/-- The two passages at each crossing of the turned hexagon have the same shadow. -/
theorem hexagon_shadow_eq (c : Fin 3) : polygonShadow (polygonPoint (single hexagon) (low c)) =
    polygonShadow (polygonPoint (single hexagon) (high c)) := by
  have h (k : Fin 3) (hk : k ≠ 2) : polygonPath hexagon ((![2, 0, 4] : Fin 3 → Fin 6) c, 4 / 7) k =
      polygonPath hexagon ((![0, 4, 2] : Fin 3 → Fin 6) c, 1 / 7) k := by
    rw [PolygonWitness.polygonPath_apply, PolygonWitness.polygonPath_apply]
    fin_cases c <;> fin_cases k <;> simp [hexagon] at hk ⊢ <;> norm_num
  exact Prod.ext (h 0 (by decide)) (h 1 (by decide))

/-- The turned hexagon is a simple closed polygon. -/
theorem injOn_hexagon : InjOn (polygonPoint (single hexagon)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  intro p hp q hq h
  by_contra hne
  have hz : polygonPoint (single hexagon) p 2 = polygonPoint (single hexagon) q 2 := by rw [h]
  obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hexagon_coincidence hp hq hne (congrArg polygonShadow h)
  · exact (hexagon_height c).ne hz
  · exact (hexagon_height c).ne' hz

/-- At each crossing of the turned hexagon the shadow of the higher edge crosses that of the lower
edge from right to left. -/
theorem hexagon_turn (c : Fin 3) : 0 < polygonTurn (single hexagon) (low c).1 (high c).1 := by
  have h0 : (0 + 1 : Fin 6) = 1 := rfl
  have h2 : (2 + 1 : Fin 6) = 3 := rfl
  have h4 : (4 + 1 : Fin 6) = 5 := rfl
  fin_cases c <;> simp [polygonTurn, hexagon, h0, h2, h4] <;> norm_num

/-- The places of the six passages on the turned hexagon. -/
theorem hexagon_places {j : Fin 1} {s : ℝ}
    (hs : s ∈ polygonPlace '' {p : (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ |
      (∃ c, p = low c ∨ p = high c) ∧ p.1.1 = j}) :
    s = 1 / 7 ∨ s = 4 / 7 ∨ s = 15 / 7 ∨ s = 18 / 7 ∨ s = 29 / 7 ∨ s = 32 / 7 := by
  obtain ⟨p, ⟨⟨c, rfl | rfl⟩, -⟩, rfl⟩ := hs <;> fin_cases c <;> simp [polygonPlace] <;> norm_num

/-- The turned hexagon draws the standard diagram of the left-handed trefoil. -/
theorem isDiagramOfPolygons_hexagon :
    PD.IsDiagramOfPolygons ⟨3, Example.trefoilEdge, Example.trefoilEdge_edge,
      Example.trefoilEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩
      (single hexagon) := by
  refine ⟨injOn_hexagon, low, high, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | x) (y | y) h <;> fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> norm_num at h
  · intro c
    refine ⟨by norm_num, by norm_num, hexagon_shadow_eq c, (hexagon_turn c).ne', ?_⟩
    simpa [PD.oddOver, PD.overOfOdd] using hexagon_height c
  · intro p hp q hq hne h
    exact hexagon_coincidence hp hq hne h
  · have hd : ∀ d : Fin 3 × ZMod 4, dartDirection (single hexagon) low high (fun _ => 1) d =
        if d.2 = 0 ∨ d.2 = 1 then 1 else -1 := fun ⟨c, i⟩ => by
      rw [dartDirection_of_pos _ _ _ _ c i (hexagon_turn c)]
      rfl
    have hdir : ∀ d : Fin 3 × ZMod 4,
        dartDirection (single hexagon) low high (fun _ => 1) (Example.trefoilEdge d) =
          -dartDirection (single hexagon) low high (fun _ => 1) d := fun d => by
      rw [hd, hd]
      revert d
      decide
    have l0 : polygonPlace (low 0) = 18 / 7 := by simp [polygonPlace]; norm_num
    have l1 : polygonPlace (low 1) = 4 / 7 := by simp [polygonPlace]
    have l2 : polygonPlace (low 2) = 32 / 7 := by simp [polygonPlace]; norm_num
    have h0 : polygonPlace (high 0) = 1 / 7 := by simp [polygonPlace]
    have h1 : polygonPlace (high 1) = 29 / 7 := by simp [polygonPlace]; norm_num
    have h2 : polygonPlace (high 2) = 15 / 7 := by simp [polygonPlace]; norm_num
    have hup : ∀ c, (dartDirection (single hexagon) low high (fun _ => 1) (c, 0) = 1 ∧
        dartDirection (single hexagon) low high (fun _ => 1) (c, 1) = 1) ∧
        dartDirection (single hexagon) low high (fun _ => 1) (c, 2) = -1 ∧
        dartDirection (single hexagon) low high (fun _ => 1) (c, 3) = -1 := fun c =>
      ⟨⟨hd _, hd _⟩, hd _, hd _⟩
    rw [forall_dart_iff, forall_fin_three]
    refine ⟨⟨⟨rfl, hdir (0, 0), ?_⟩, ⟨rfl, hdir (0, 1), ?_⟩, ⟨rfl, hdir (0, 2), ?_⟩,
      ⟨rfl, hdir (0, 3), ?_⟩⟩, ⟨⟨rfl, hdir (1, 0), ?_⟩, ⟨rfl, hdir (1, 1), ?_⟩,
      ⟨rfl, hdir (1, 2), ?_⟩, ⟨rfl, hdir (1, 3), ?_⟩⟩, ⟨⟨rfl, hdir (2, 0), ?_⟩,
      ⟨rfl, hdir (2, 1), ?_⟩, ⟨rfl, hdir (2, 2), ?_⟩, ⟨rfl, hdir (2, 3), ?_⟩⟩⟩
    · rw [(hup 0).1.1]
      show IsNextOnCircle _ _ _ (polygonPlace (low 0)) (polygonPlace (high 1))
      rw [l0, h1]
      exact isNextOnCircle_up (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 0).1.2]
      show IsNextOnCircle _ _ _ (polygonPlace (high 0)) (polygonPlace (low 1))
      rw [h0, l1]
      exact isNextOnCircle_up (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 0).2.1]
      show IsNextOnCircle _ _ _ (polygonPlace (low 0)) (polygonPlace (high 2))
      rw [l0, h2]
      exact isNextOnCircle_down (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 0).2.2]
      show IsNextOnCircle _ _ _ (polygonPlace (high 0)) (polygonPlace (low 2))
      rw [h0, l2]
      exact isNextOnCircle_down_wrap (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 1).1.1]
      show IsNextOnCircle _ _ _ (polygonPlace (low 1)) (polygonPlace (high 2))
      rw [l1, h2]
      exact isNextOnCircle_up (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 1).1.2]
      show IsNextOnCircle _ _ _ (polygonPlace (high 1)) (polygonPlace (low 2))
      rw [h1, l2]
      exact isNextOnCircle_up (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 1).2.1]
      show IsNextOnCircle _ _ _ (polygonPlace (low 1)) (polygonPlace (high 0))
      rw [l1, h0]
      exact isNextOnCircle_down (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 1).2.2]
      show IsNextOnCircle _ _ _ (polygonPlace (high 1)) (polygonPlace (low 0))
      rw [h1, l0]
      exact isNextOnCircle_down (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 2).1.1]
      show IsNextOnCircle _ _ _ (polygonPlace (low 2)) (polygonPlace (high 0))
      rw [l2, h0]
      exact isNextOnCircle_up_wrap (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 2).1.2]
      show IsNextOnCircle _ _ _ (polygonPlace (high 2)) (polygonPlace (low 0))
      rw [h2, l0]
      exact isNextOnCircle_up (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 2).2.1]
      show IsNextOnCircle _ _ _ (polygonPlace (low 2)) (polygonPlace (high 1))
      rw [l2, h1]
      exact isNextOnCircle_down (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [(hup 2).2.2]
      show IsNextOnCircle _ _ _ (polygonPlace (high 2)) (polygonPlace (low 1))
      rw [h2, l1]
      exact isNextOnCircle_down (by norm_num) fun s hs => by
        rcases hexagon_places hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · show (0 : ℕ) = _
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact (hj 0).1 (Subsingleton.elim _ _)

/-- The turned hexagon is ambient isotopic to the left-handed trefoil. -/
theorem ambientIsotopic_hexagon :
    AmbientIsotopic (polygonPath hexagon '' (univ ×ˢ Ico (0 : ℝ) 1)) leftTrefoil.carrier := by
  obtain ⟨o, L, hL, hiso⟩ := isDiagramOfPolygons_hexagon.exists_isDiagramOf_ambientIsotopic
  obtain ⟨ε, hε⟩ := hL.exists_reorient _
  obtain ⟨σ, hσ⟩ := hε.equivalent PD.isDiagramOf_trefoilCode_leftTrefoil
  have h := hσ.ambientIsotopic_carrier
  rw [Link.carrier_reindex, Link.carrier_reorient] at h
  exact (polygonCarrier_single hexagon ▸ hiso).trans h

/-- **The stick trefoil.** The hexagon of the lemmas on closed polygons is a stick trefoil. -/
theorem isStickTrefoil_stickTrefoil : IsStickTrefoil stickTrefoil := by
  refine ⟨closedPolygon_stickTrefoil_injOn _ fun _ _ => rfl, ?_⟩
  obtain ⟨φ, hφ⟩ := ambientIsotopic_hexagon.exists_homeomorph
  refine ⟨turn.toContinuousLinearEquiv.toHomeomorph.trans φ, ?_⟩
  rw [← hφ]
  refine (image_comp φ turn _).trans (congrArg (φ '' ·) ?_)
  have h (p : Fin 6 × ℝ) :
      polygonPath hexagon p = turn (polygonPath stickTrefoil (p.1 + 1, p.2)) := by
    rw [← PiecewiseLinear.polygonPath_linear_comp]
    simp only [polygonPath, hexagon_eq]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(p.1 - 1, p.2), ⟨mem_univ _, hp.2⟩, by rw [h, sub_add_cancel]⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨(p.1 + 1, p.2), ⟨mem_univ _, hp.2⟩, rfl⟩, (h p).symm⟩

end Published3.Links.StickTrefoil

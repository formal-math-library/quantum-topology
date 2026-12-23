/-
Dots of a satellite functor of the round circle.
-/
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.CablingTuples
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.NestedRuns

/-!
# Dots on the parallels of a round circle

A satellite functor of the round circle takes a dot on each of `n` parallels, one after another, to
dots on `n` nested circles, which do not vanish.

## Main results

* `FoamCat.exists_comp_map_ne_zero_of_circle`
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {T : FramedTangle 1 [] []}

/-- The mark of a round circle is at its middle level. -/
theorem point_circle (M : TangleMarking T)
    (hT : T.layers = [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])]) :
    M.point 0 = (1, 0) ∨ M.point 0 = (1, 1) := by
  obtain ⟨⟨hne, -, hseg, -⟩, -⟩ := M.isCircuit 0
  cases h : M.path 0 with
  | nil => exact absurd h hne
  | cons s L =>
    obtain ⟨σ, hσ, -⟩ := hseg s (by rw [h]; exact List.mem_cons_self ..)
    rw [TangleMarking.point, h]
    simp only [List.head?_cons, Option.bind_some, hσ, Option.elim]
    obtain ⟨j, m⟩ := s
    rw [hT] at hσ
    rcases j with _ | _ | j <;> rcases m with _ | m <;>
      simp [segmentAt, layerSegments, Piece.cup, Piece.cap, Segment.ofUpward] at hσ
    · exact Or.inr (by rw [← hσ])
    · exact Or.inl (by rw [← hσ])

/-- The tower of the parallels of a round circle. -/
theorem colourTower_circle (M : TangleMarking T)
    (hT : T.layers = [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])])
    (t : Fin 1 → ℤ) (m : Fin 1 → ℕ) : M.colourTower t m = nestedTower (m 0) (-t 0) := by
  have hp : (M.point 0).1 = 1 := by rcases point_circle M hT with h | h <;> rw [h]
  rw [M.colourTower_eq]
  simp [levelTower, levelStages, junctionStage, junctionBalance, layerStage, belowMultiplicities,
    aboveMultiplicities, hT, List.range_succ, junctionWord, map_ofLayer_cableLayer_cup,
    map_ofLayer_cableLayer_cap, levelWord, topSlots, bottomSlots, segmentBase, segmentAt, cableBase,
    layerSegments, Segment.ofUpward, Piece.cup, Piece.cap, Layer.cod, Piece.cod,
    TangleStrand.reverse, parallelStrands, leftCount, oddCrossings, TangleMarking.levelShift, hp,
    nestedTower]
  simp [TowerStage.balanced, nestedCups_eq, nestedCaps_eq, PlanarPiece.crossings,
    Function.comp_def]

/-- The strand of a parallel of a round circle, at its mark. -/
theorem markedStrand_circle (M : TangleMarking T)
    (hT : T.layers = [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])])
    (m : Fin 1 → ℕ) {a : ℕ} (ha : a < m 0) :
    M.markedStrand m 0 a = if M.point 0 = (1, 0) then a else 2 * m 0 - 1 - a := by
  rcases point_circle M hT with h | h <;>
    simp [TangleMarking.markedStrand, h, hT, levelWord, Piece.cup, Layer.cod, Piece.cod,
      TangleStrand.reverse, cableBase]
  omega

/-- The strand of a parallel of a round circle, beside the mark. -/
def circleStrand (M : TangleMarking T) {n : ℕ} (a : Fin n) : Fin (2 * n) :=
  ⟨if M.point 0 = (1, 0) then (a : ℕ) else 2 * n - 1 - a, by
    have := a.isLt
    split_ifs <;> omega⟩

variable {k : Type} [CommRing k]

/-- The map of a dot is the lift of the dot on the strands of its stage. -/
theorem IsDotMap.isLift_strandsDot {n b m p pos : ℕ} {S S' pre post : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b} {h q : ℤ}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (hf : IsDotMap p pos S S' hS hS' f)
    (eS : S = pre ++ ([(h, q, [])] ++ post)) (hl : pre.length = pos)
    (hpre : towerAfter n pre = m) :
    ∃ hp : p < m, IsLift (B := [(h, q, [])]) (B' := [(h, q + 2, [])]) (hB := rfl) (hB' := rfl) pos
      (strandsDot (k := k) ⟨p, hp⟩ h q) f := by
  obtain ⟨pre', post', a, q', hp, eT, eT', hpost, h₁, h₁', hl', rfl⟩ := hf.eq_extend
  obtain ⟨rfl, e, rfl⟩ := cut_stage (eS.symm.trans eT) (hl.trans hl'.symm)
  simp only [Prod.mk.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  subst hpre
  exact ⟨hp, pre, post, rfl, hpost, eT, eT', hl, rfl⟩

section Run

variable {k : Type} [Field k] {n : ℕ} (M : TangleMarking T)
  (hT : T.layers = [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])])
  {Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0}
  (hM : ∀ t m, towerAfter 0 (M.colourTower t m) = 0)
  (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ towerObj k 0 (M.colourTower t m) (hM t m))
  (H : ∀ (t : Fin 1 → ℤ) (m : Fin 1 → ℕ) (a b : ℕ) (hn : a + DottedTLGen.dot.dom + b = m 0), ∃ f,
    IsDotMap (M.markedStrand m 0 a) (junctionPosition (M.point 0).1) (M.colourTower t m)
        (M.colourTower (Function.update t 0 (t 0 - DottedTLGen.dot.degree))
          (Function.update m 0 (a + DottedTLGen.dot.cod + b))) (hM t m) (hM _ _) f ∧
      Φ.map (tupleGen .dot t m 0 a b hn) = (e t m).hom ≫ f ≫ (e _ _).inv)

include H hT

/-- A satellite functor of a round circle takes the dot on a parallel to that on a nested circle. -/
theorem exists_map_dot_circle (s : ℤ) (a : Fin n) :
    ∃ (t' : Fin 1 → ℤ) (m' : Fin 1 → ℕ)
      (φ : powerTuple k (fun _ => s) (fun _ => n) ⟶ powerTuple k t' m')
      (f : towerObj k 0 (M.colourTower (fun _ => s) fun _ => n) (hM _ _) ⟶
        towerObj k 0 (M.colourTower t' m') (hM _ _)), t' = (fun _ => s - 2) ∧ m' = (fun _ => n) ∧
      IsDotMap (circleStrand M a) 2 _ _ _ _ f ∧
        Φ.map φ = (e _ _).hom ≫ f ≫ (e _ _).inv := by
  have ha := a.isLt
  obtain ⟨f, hf, h⟩ := H (fun _ => s) (fun _ => n) a (n - 1 - a) (by
    simp only [DottedTLGen.dom]
    omega)
  refine ⟨_, _, _, f, funext fun i => ?_, funext fun i => ?_, ?_, h⟩
  · obtain rfl := Subsingleton.elim i 0
    exact Function.update_self ..
  · obtain rfl := Subsingleton.elim i 0
    refine (Function.update_self ..).trans ?_
    simp only [DottedTLGen.cod]
    omega
  · rw [markedStrand_circle M hT _ ha] at hf
    rcases point_circle M hT with h | h <;> simpa [h, circleStrand] using hf

/-- So it takes dots on several parallels to dots on nested circles. -/
theorem exists_map_run_circle : ∀ (L : List (Fin n)) (s q : ℤ), q = -s →
    ∃ (s' q' : ℤ)
      (φ : powerTuple k (fun _ => s) (fun _ => n) ⟶ powerTuple k (fun _ => s') fun _ => n)
      (G : strandsArrow k (2 * n) 0 q ⟶ strandsArrow k (2 * n) 0 q')
      (g : towerArrow k 0 (M.colourTower (fun _ => s) fun _ => n) (hM _ _) ⟶
        towerArrow k 0 (M.colourTower (fun _ => s') fun _ => n) (hM _ _)),
      s' = s - 2 * L.length ∧ Φ.map φ = (e _ _).hom ≫ g ≫ (e _ _).inv ∧
        StrandsRun (L.map (circleStrand M)) G ∧
          IsLift (B := [(0, q, [])]) (B' := [(0, q', [])]) (hB := rfl) (hB' := rfl) 2 G g
  | [], s, q, hq => by
    refine ⟨s, q, 𝟙 _, 𝟙 _, 𝟙 _, by simp, ?_, .nil q, ?_⟩
    · refine (Φ.map_id _).trans (((e _ _).hom_inv_id).symm.trans ?_)
      exact congrArg ((e _ _).hom ≫ ·) (Category.id_comp _).symm
    · subst hq
      exact IsLift.id_lift (pre := [(0, 0, []), (0, 0, nestedCups n)])
        (post := [(0, 0, nestedCaps n), (0, 0, [])]) (colourTower_circle M hT _ _)
        (fits_nestedCups n).2 (fits_nestedCaps n).2
  | a :: L, s, q, hq => by
    obtain ⟨_, _, φ, f, rfl, rfl, hf, h⟩ := exists_map_dot_circle M hT hM e H s a
    obtain ⟨s', q', φ', G, g, hs, h', hG, hg⟩ := exists_map_run_circle L (s - 2) (q + 2) (by omega)
    subst hq
    obtain ⟨hp, hf⟩ := hf.isLift_strandsDot (pre := [(0, 0, []), (0, 0, nestedCups n)])
      (post := [(0, 0, nestedCaps n), (0, 0, [])]) (q := -s) (colourTower_circle M hT _ _) rfl
      (fits_nestedCups n).2
    refine ⟨s', q', φ ≫ φ', strandsDot (circleStrand M a) 0 (-s) ≫ G, f ≫ g, ?_, ?_,
      .cons _ hG, hf.comp hg⟩
    · rw [hs, List.length_cons]
      push_cast
      ring
    · rw [Φ.map_comp, h, h']
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact congrArg ((e _ _).hom ≫ ·) (Category.assoc _ _ _).symm

/-- **Dots on all parallels of a round circle do not vanish.** -/
theorem exists_comp_map_ne_zero_of_circle (s : ℤ) (n : ℕ) :
    ∃ (φ : powerTuple k (fun _ => s) (fun _ => n) ⟶ powerTuple k (fun _ => s - 2 * n) fun _ => n)
      (u : (tangleClass k 0).obj (summandKom 0 (ShiftedDotted.emptyShifted k (-s + n))).1 ⟶
        Φ.obj (powerTuple k (fun _ => s) fun _ => n)), u ≫ Φ.map φ ≠ 0 := by
  obtain ⟨s', q', φ, G, g, hs, h, hG, hg⟩ :=
    exists_map_run_circle M hT hM e H (List.finRange n) s (-s) rfl
  rw [List.length_finRange] at hs
  subst hs
  have hL : ((List.finRange n).map (circleStrand M)).Pairwise fun i j : Fin (2 * n) =>
      j ≠ i ∧ (i : ℕ) + j + 1 ≠ 2 * n :=
    List.pairwise_map.2 ((List.nodup_finRange n).imp fun {a b} hab => by
      have := a.isLt
      have := b.isLt
      rw [ne_eq, Fin.ext_iff] at hab ⊢
      simp only [circleStrand]
      split_ifs <;> omega)
  obtain ⟨u, hu⟩ := hG.exists_comp_nestedTower_ne_zero hL (colourTower_circle M hT _ _) hg
  refine ⟨φ, u ≫ (e _ _).inv, fun h0 => hu ?_⟩
  have key : ∀ {A B B' C C' : TangleHomotopyCategory k 0} (u : A ⟶ B) (i : B' ≅ B) (g : B ⟶ C)
      (j : C' ≅ C), (u ≫ i.inv) ≫ i.hom ≫ g ≫ j.inv = 0 → u ≫ g = 0 := fun u i g j h0 => by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc] at h0
    exact Limits.zero_of_comp_mono j.inv h0
  exact key u (e _ _) g (e _ _) (h ▸ h0)

end Run

end FoamCat

end

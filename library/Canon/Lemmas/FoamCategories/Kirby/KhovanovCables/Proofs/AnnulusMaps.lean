/-
The maps of annuli between parallels keep the old parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.AnnulusSpots
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableTowers
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MorseSpots
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Moves

/-!
# The maps of annuli with crossings and points

The movie of an annulus between two parallels of a component passes through the cable with two
parallels more that turn back at the marked point.  There are maps of this movie in which the part
before this tower keeps all old parallels, and the part from there on all parallels.

## Main results

* `FoamCat.TangleMarking.stagesWord_movieTower`, `FoamCat.TangleMarking.stageOffset_movieTower`,
  `FoamCat.TangleMarking.shifts_movieTower`: the tower with the turn.
* `FoamCat.TangleMarking.exists_annulusBirth_keeps`,
  `FoamCat.TangleMarking.exists_annulusDeath_keeps`: the maps.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {k : Type}

/-- A birth, a saddle or a death at a level keeps all parallels. -/
theorem IsMorseMove.exists_keeps_place [CommRing k] {T : FramedTangle r u v}
    {w w' : List PlanarPiece} {S S' : List TowerStage} {hS : towerAfter u.length S = v.length}
    {hS' : towerAfter u.length S' = v.length} {j : ℕ}
    {f : towerObj k u.length S hS ⟶ towerObj k u.length S' hS'} (hf : IsMorseMove (2 * j) w w' f)
    (hl : S.length = 2 * T.layers.length + 1) :
    ∃ F : (castTop hS (towerComplex k u.length S)).1 ⟶ (castTop hS' (towerComplex k u.length S')).1,
      f = (tangleClass k _).map F ∧ ∀ (a : ℕ) (b : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ)
        (c : OldSpot T b),
        Keeps F (towerSpotAt k hS (c.place a μ)) (towerSpotAt k hS' (c.place a μ)) := by
  obtain ⟨F, hF, h₁, h₂⟩ := hf.exists_keeps
  refine ⟨F, hF, fun a b μ c => ?_⟩
  cases c with
  | crossing j' p q x y o hl' U V c =>
    have := (List.getElem?_eq_some_iff.1 hl').1
    exact h₁ (2 * j' + 1) (by omega) (by omega) _
  | point j' s x hx U =>
    have hj := le_length_of_getElem?_levelWord hx
    rcases eq_or_ne j' j with rfl | h
    · exact h₂ _
    · exact h₁ (2 * j') (by omega) (by omega) _

namespace TangleMarking

/-- The tower of a diagram has two stages for each layer and one more. -/
theorem length_addShifts {T : FramedTangle r u v} (M : TangleMarking T)
    (ν : Option (ℤ → ℤ × ℤ)) (q : Fin r → ℤ) {D : List (List (TangleLayer r))}
    (hD : D.length = T.layers.length) (J : ℕ → List PlanarPiece) :
    (M.addShifts q (normalizedTower ν (blockTower D J))).length = 2 * T.layers.length + 1 := by
  set S := D.map fun ls => TowerStage.balanced (ls.map PlanarPiece.ofLayer) with hS
  have e : D.length = S.length := by simp [hS]
  have h := fun (x : ℕ → TowerStage) => sum_map_levels (fun _ => 1) x S
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_range] at h
  rw [addShifts, List.length_mapIdx, normalizedTower, List.length_modifyHead, blockTower, e, h, ← e,
    hD]
  ring

section Words

variable {T : FramedTangle r [] []} (M : TangleMarking T) (t : Fin r → ℤ) {m m' : Fin r → ℕ}
  {i : Fin r} {a : ℕ} (δ : ℤ) (ν : Option (ℤ → ℤ × ℤ)) (hm : m' = Function.update m i (m i + 2))
include hm

/-- The new parallels of the last tower turn back between two parts of the word. -/
theorem exists_stagesWord_movieTower : ∃ v w : List PlanarPiece,
    v.length = cableLevel T.layers (segmentBase T.layers m') (M.point i).1 ∧
      cableWord T.layers (segmentBase T.layers m') = v ++ w ∧
      stagesWord (M.movieTower t m i a δ (M.path i).length ν) =
        v ++ [.cap (markedPlace M m' i a (m i)), .cup (markedPlace M m' i a (m i))] ++ w ∧
      ∀ n, stageOffset (M.movieTower t m i a δ (M.path i).length ν) n =
        stageOffset (M.colourTower t m') n + if n ≤ 2 * (M.point i).1 then 0 else 2 := by
  obtain rfl : m' = addTwo m i := hm
  obtain ⟨pre, post, h, q, hl, -, e, e'⟩ :=
    exists_gap_cut M t m i a δ (p := (M.path i).length) le_rfl
  have K : ∀ n, stagesWord ((M.movieTower t m i a δ (M.path i).length ν).take n) =
      stagesWord ((M.movieTower t m i a δ (M.path i).length).take n) :=
    (M.isHeadShift_movieTower none ν t (m := m) rfl i a δ (M.path i).length).flatMap_word 0
  have hj := (M.exists_point_strand i).1
  have hoff := M.stageOffset_colourTower t (addTwo m i) none hj (Nat.zero_le 1)
  have hw := M.stagesWord_colourTower t (addTwo m i) none
  have happ : ∀ x (R : List TowerStage), stagesWord (pre ++ ([x] ++ R)) =
      stagesWord pre ++ (x.word ++ stagesWord R) := fun x R => by simp [stagesWord]
  refine ⟨stagesWord pre, stagesWord post, ?_, ?_, ?_, fun n => ?_⟩
  · rw [← hoff, stageOffset, e, add_zero, ← hl, List.take_left]
  · rw [← hw, e, happ]
    rfl
  · have h₁ := K (max (M.movieTower t m i a δ (M.path i).length ν).length
      (M.movieTower t m i a δ (M.path i).length).length)
    rw [List.take_of_length_le (le_max_left _ _), List.take_of_length_le (le_max_right _ _), e',
      happ] at h₁
    rw [h₁, List.append_assoc]
  · rw [stageOffset, K, stageOffset, e, e', ← hl]
    split_ifs with hn
    · rw [List.take_append_of_le_length hn, List.take_append_of_le_length hn, add_zero]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hn)
      rw [Nat.add_assoc, List.take_length_add_append, List.take_length_add_append]
      simp only [List.singleton_append, List.take_succ_cons]
      have := happ
      simp only [List.singleton_append] at this
      rw [this, this]
      simp [TowerStage.word]
      omega

/-- **The word of the cable whose new parallels turn back** at the marked point. -/
theorem stagesWord_movieTower (ha : a ≤ m i) {up : Bool}
    (hup : (levelWord [] T.layers (M.point i).1)[(M.point i).2]? = some (some i, up)) :
    let μ := segmentBase T.layers m'
    let l₀ := cableLevel T.layers μ (M.point i).1
    let offset (j s : ℕ) := (((levelWord [] T.layers j).take s).map fun x => cableBase m' x.1).sum
    let p₀ := offset (M.point i).1 (M.point i).2 + if up then a else m' i - 2 - a
    stagesWord (M.movieTower t m i a δ (M.path i).length ν) =
      (cableWord T.layers μ).take l₀ ++ [.cap p₀, .cup p₀] ++ (cableWord T.layers μ).drop l₀ := by
  obtain ⟨v, w, h₁, h₂, h₃, -⟩ := M.exists_stagesWord_movieTower t (a := a) δ ν hm
  have e : markedPlace M m' i a (m i) = (((levelWord [] T.layers (M.point i).1).take
      (M.point i).2).map fun x => cableBase m' x.1).sum + if up then a else m' i - 2 - a := by
    simp [markedPlace, hup, hm, ha]
  intro μ l₀ offset p₀
  rw [h₃, e, h₂, show l₀ = v.length from h₁.symm, List.take_left, List.drop_left]

/-- The number of its pieces below a stage. -/
theorem stageOffset_movieTower {j : ℕ} (hj : j ≤ T.layers.length) :
    stageOffset (M.movieTower t m i a δ (M.path i).length ν) (2 * j) =
        cableLevel T.layers (segmentBase T.layers m') j + (if j ≤ (M.point i).1 then 0 else 2) ∧
      stageOffset (M.movieTower t m i a δ (M.path i).length ν) (2 * j + 1) =
        cableLevel T.layers (segmentBase T.layers m') j + if j < (M.point i).1 then 0 else 2 := by
  obtain ⟨v, w, -, -, -, h⟩ := M.exists_stagesWord_movieTower t (a := a) δ ν hm
  have h₀ := M.stageOffset_colourTower t m' none hj (Nat.zero_le 1)
  have h₁ := M.stageOffset_colourTower t m' none hj le_rfl
  rw [add_zero] at h₀
  rw [h, h, h₀, h₁]
  constructor <;> congr 2 <;> simp

omit hm in
/-- The shifts of this tower in the normalisation that takes the writhe off the quantum degrees. -/
theorem shifts_movieTower (hm : m' = Function.update m i (m i + 2)) :
    stagesHShift (M.movieTower t m i a δ (M.path i).length (some fun w => (0, w))) =
        -(crossingCount (-1) (cabledLayers T.layers (segmentBase T.layers m')).flatten : ℤ) ∧
      stagesQShift (M.movieTower t m i a δ (M.path i).length (some fun w => (0, w))) =
        -(crossingCount (-1) (cabledLayers T.layers (segmentBase T.layers m')).flatten : ℤ) -
          ∑ j, t j + δ := by
  obtain rfl : m' = addTwo m i := hm
  have h : grownMultiplicity T.layers m ((M.path i).take (M.path i).length) =
      segmentBase T.layers (addTwo m i) := by
    rw [List.take_length]
    exact funext (M.segmentBase_path i (by simp [addTwo]) fun c hc => by simp [addTwo, hc])
  obtain ⟨h₁, h₂⟩ := M.shifts_addShifts (fun j => -t j + if j = i then δ else 0)
    (D := cabledLayers T.layers (segmentBase T.layers (addTwo m i))) (by simp) _
  rw [movieTower, annulusTower, h]
  refine ⟨h₁, h₂.trans ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq']
  simp
  ring

end Words

section Maps

variable (k : Type) [Field k] {T : FramedTangle r u v} (M : TangleMarking T) (t : Fin r → ℤ)
  {m m' : Fin r → ℕ} {i : Fin r} {a : ℕ} (ν : Option (ℤ → ℤ × ℤ)) (ha : a ≤ m i)
  (hm : m' = Function.update m i (m i + 2))
  (hX : towerAfter u.length (M.colourTower t m ν) = v.length)
  (hY : towerAfter u.length (M.colourTower t m' ν) = v.length)
include ha

omit hX hY in
/-- The towers of the movie in any normalisation. -/
theorem towerAfter_movieTower_normalised (δ : ℤ) (p : ℕ) :
    towerAfter u.length (M.movieTower t m i a δ p ν) = v.length :=
  (M.isHeadShift_movieTower none ν t rfl i a δ p).towerAfter_eq.trans
    (towerAfter_movieTower M t m i ha δ p)

include hm

/-- **An annulus is born**: to the tower with the turn there is a map that keeps the old parallels,
from there on one that keeps all. -/
theorem exists_annulusBirth_keeps
    (hS : towerAfter u.length (M.movieTower t m i a (-1) (M.path i).length ν) = v.length) :
    ∃ (F : (castTop hX (towerComplex k u.length _)).1 ⟶ (castTop hS (towerComplex k u.length _)).1)
      (G : (castTop hS (towerComplex k u.length _)).1 ⟶ (castTop hY (towerComplex k u.length _)).1),
      M.IsGeneratorMap .cup t t m m' i a hX hY ((tangleClass k _).map (F ≫ G)) ∧
      (∀ c : OldSpot T (cableBase m), Keeps F
        (towerSpotAt k hX (c.place a (segmentBase T.layers m)))
        (towerSpotAt k hS (c.place a (segmentBase T.layers m')))) ∧
      ∀ c : OldSpot T (cableBase m'), Keeps G
        (towerSpotAt k hS (c.place a (segmentBase T.layers m')))
        (towerSpotAt k hY (c.place a (segmentBase T.layers m'))) := by
  obtain rfl : m' = addTwo m i := hm
  have hpos := Nat.mul_pos two_pos (M.point_pos i)
  have h := M.towerAfter_movieTower_normalised t ν ha (-1)
  have K := fun p => M.isHeadShift_movieTower none ν t (m := m) rfl i a (-1) p
  have H := M.isHeadShift_colourTower none ν t (m := m) rfl
  have H' := M.isHeadShift_colourTower none ν t (m := addTwo m i) (w := cableWrithe T.layers m)
    (cableWrithe_congr _ fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [addTwo, Nat.odd_add]
      · simp [addTwo, hj])
  obtain ⟨φ, hφ, F, G, hF, -, hk⟩ := exists_isStretching_isKeptIso M m i k t ha (-1) ν h
  obtain ⟨b, g, hb⟩ := (exists_isMorseMove_circle M t m i k ha (-1) (M.towerAfter_colourTower t m)
    (towerAfter_movieTower M t m i ha (-1) 0)).1 rfl
  obtain ⟨s, g', hs⟩ := (exists_isMorseMove_gap M t m i k ha (-1)
    (M.towerAfter_colourTower t (addTwo m i)) (towerAfter_movieTower M t m i ha (-1) _)).2 rfl
  have hb := hb.headHom H (K 0) (hS₁ := hX) (hS₁' := h 0) hpos
  have hs := hs.headHom (K _) H' (hS₁ := hS) (hS₁' := hY) hpos
  obtain ⟨B, hB, hB'⟩ := hb.exists_keeps_place (T := T) (M.length_addShifts ν _ (by simp) _)
  obtain ⟨C, hC, hC'⟩ := hs.exists_keeps_place (T := T) (M.length_addShifts ν _ (by simp) _)
  refine ⟨B ≫ F, C, ⟨ha, rfl, rfl, h, φ, _, _, ⟨g, hb⟩, hφ, ⟨g', hs⟩, ?_⟩, fun c => ?_,
    fun c => hC' _ _ _ c⟩
  · rw [Functor.map_comp, Functor.map_comp, ← hB, ← hC]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ · ≫ _) hF.symm)
  · exact (hB' _ _ _ c).comp (hk _ _ ⟨c, rfl, rfl⟩).1

/-- **An annulus dies**: to the tower with the turn there is a map that keeps all parallels, from
there on one that keeps the old ones. -/
theorem exists_annulusDeath_keeps
    (hS : towerAfter u.length (M.movieTower t m i a 1 (M.path i).length ν) = v.length) :
    ∃ (F : (castTop hY (towerComplex k u.length _)).1 ⟶ (castTop hS (towerComplex k u.length _)).1)
      (G : (castTop hS (towerComplex k u.length _)).1 ⟶ (castTop hX (towerComplex k u.length _)).1),
      M.IsGeneratorMap .cap t t m' m i a hY hX ((tangleClass k _).map (F ≫ G)) ∧
      (∀ c : OldSpot T (cableBase m'), Keeps F
        (towerSpotAt k hY (c.place a (segmentBase T.layers m')))
        (towerSpotAt k hS (c.place a (segmentBase T.layers m')))) ∧
      ∀ c : OldSpot T (cableBase m), Keeps G
        (towerSpotAt k hS (c.place a (segmentBase T.layers m')))
        (towerSpotAt k hX (c.place a (segmentBase T.layers m))) := by
  obtain rfl : m' = addTwo m i := hm
  have hpos := Nat.mul_pos two_pos (M.point_pos i)
  have h := M.towerAfter_movieTower_normalised t ν ha 1
  have K := fun p => M.isHeadShift_movieTower none ν t (m := m) rfl i a 1 p
  have H := M.isHeadShift_colourTower none ν t (m := m) rfl
  have H' := M.isHeadShift_colourTower none ν t (m := addTwo m i) (w := cableWrithe T.layers m)
    (cableWrithe_congr _ fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [addTwo, Nat.odd_add]
      · simp [addTwo, hj])
  obtain ⟨φ, hφ, F, G, -, hG, hk⟩ := exists_isStretching_isKeptIso M m i k t ha 1 ν h
  obtain ⟨d, g, hd⟩ := (exists_isMorseMove_circle M t m i k ha 1 (M.towerAfter_colourTower t m)
    (towerAfter_movieTower M t m i ha 1 0)).2 rfl
  obtain ⟨s, g', hs⟩ := (exists_isMorseMove_gap M t m i k ha 1
    (M.towerAfter_colourTower t (addTwo m i)) (towerAfter_movieTower M t m i ha 1 _)).1 rfl
  have hd := hd.headHom (K 0) H (hS₁ := h 0) (hS₁' := hX) hpos
  have hs := hs.headHom H' (K _) (hS₁ := hY) (hS₁' := hS) hpos
  obtain ⟨B, hB, hB'⟩ := hd.exists_keeps_place (T := T) (M.length_addShifts ν _ (by simp) _)
  obtain ⟨C, hC, hC'⟩ := hs.exists_keeps_place (T := T) (M.length_addShifts ν _ (by simp) _)
  refine ⟨C, G ≫ B, ⟨ha, rfl, rfl, h, φ, _, _, ⟨g', hs⟩, hφ, ⟨g, hd⟩, ?_⟩, fun c => hC' _ _ _ c,
    fun c => ?_⟩
  · rw [Functor.map_comp, Functor.map_comp, ← hB, ← hC]
    exact congrArg (_ ≫ · ≫ _) hG.symm
  · exact (hk _ _ ⟨c, rfl, rfl⟩).2.comp (hB' _ _ _ c)

end Maps

end TangleMarking

end FoamCat

end

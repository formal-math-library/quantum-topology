import Canon.Lemmas.FoamCategories.Kirby.AnnulusMaps
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.Existence
import Canon.Lemmas.FoamCategories.Kirby.SegmentEnds
import Canon.Lemmas.FoamCategories.Kirby.TowerRows

/-!
# The cables and their maps as a family of values

At the level of the marked point of a component the cable of colours has straight strands, so a
dot has a map there; annuli born and dying have maps by their movies.

## Main results

* `FoamCat.TangleMarking.exists_isDotMap`: the map of a dot exists.
-/

noncomputable section

open CategoryTheory BarNatan

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

namespace TangleMarking

variable (M : TangleMarking T) (t t' : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r)

/-- The marked point is on a strand of its component. -/
theorem exists_point_strand : (M.point i).1 ≤ T.layers.length ∧
    ∃ d, (levelWord u T.layers (M.point i).1)[(M.point i).2]? = some (some i, d) := by
  obtain ⟨⟨hne, -, hpath, -⟩, -⟩ := M.isCircuit i
  have hpos : 0 < (M.path i).length := List.length_pos_iff.2 hne
  obtain ⟨σ, hσ, hc⟩ := hpath _ (List.getElem_mem hpos)
  have hpoint : M.point i = σ.tail := by
    rw [point, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.bind_some, hσ,
      Option.elim_some]
  obtain ⟨l, hl, hs⟩ := segmentAt_eq_some.1 hσ
  have hlen := (List.getElem?_eq_some_iff.1 hl).1
  have key : ∀ (slots : List ℕ) (w : List (TangleStrand r)) (n : ℕ),
      slots.map (fun s => ((layerSegments l (M.path i)[0].1)[s]?).map fun σ => σ.strand.1) =
          w.map (fun x => some x.1) →
        slots[n]? = some (M.path i)[0].2 → ∃ d, w[n]? = some (some i, d) := by
    intro slots w n hw hn
    have h := congrArg (·[n]?) hw
    simp only [List.getElem?_map, hn, Option.map_some, hs, hc] at h
    obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.1 h.symm
    exact ⟨x.2, hx.trans (congrArg some (Prod.ext (Option.some_injective _ hx') rfl))⟩
  rw [hpoint]
  rcases ((isEnd_layerSegments hs).1 σ.tail).1 (Or.inl rfl) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨h₁ ▸ hlen.le, key _ _ _ ?_ h₂⟩
    rw [h₁, (levelWord_eq T.isPath).1 _ l hl]
    exact map_bottomSlots l _
  · refine ⟨h₁ ▸ hlen, key _ _ _ ?_ h₂⟩
    rw [h₁, show levelWord u T.layers ((M.path i)[0].1 + 1) =
      l.cod TangleStrand.reverse PEmpty.elim by simp [levelWord, hl]]
    exact map_topSlots l _

/-- A marked parallel is one of the strands at its level. -/
theorem markedStrand_lt {a : ℕ} (ha : a < m i) : M.markedStrand m i a <
    ((levelWord u T.layers (M.point i).1).map fun x => cableBase m x.1).sum := by
  obtain ⟨-, d, hd⟩ := M.exists_point_strand i
  simp only [markedStrand]
  set w := levelWord u T.layers (M.point i).1
  obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.1 hd
  have h := congrArg (List.map fun x : TangleStrand r => cableBase m x.1)
    (List.take_append_drop (M.point i).2 w).symm
  rw [h, List.map_append, List.sum_append, List.drop_eq_getElem_cons hk, List.map_cons,
    List.sum_cons, hwk]
  rw [hd]
  simp only [Option.elim_some, cableBase]
  cases d <;> simp <;> omega

/-- In a cable of colours the strands below a level have the multiplicities of their components. -/
theorem belowMultiplicities_colours {j : ℕ} (hj : j ≤ T.layers.length) :
    belowMultiplicities u T.layers (cableBase m) (segmentBase T.layers m) j =
      (levelWord u T.layers j).map fun x => cableBase m x.1 := by
  cases j with
  | zero => rfl
  | succ j =>
    have hl : T.layers[j]? = some T.layers[j] := List.getElem?_eq_getElem _
    simp only [belowMultiplicities, levelWord, hl, Option.elim_some]
    have h := congrArg (List.map fun o : Option (Option (Fin r)) => o.elim 0 (cableBase m))
      (map_topSlots (T.layers[j]) j)
    simp only [List.map_map, Function.comp_def, Option.elim_some] at h
    rw [← h]
    refine List.map_congr_left fun s _ => ?_
    simp only [segmentBase, segmentAt, hl, Option.bind_some]
    cases (layerSegments T.layers[j] j)[s]? <;> rfl

/-- In a cable of colours the strands above a level have the multiplicities of their components. -/
theorem aboveMultiplicities_colours {j : ℕ} :
    aboveMultiplicities u T.layers (cableBase m) (segmentBase T.layers m) j =
      (levelWord u T.layers j).map fun x => cableBase m x.1 := by
  cases hl : T.layers[j]? with
  | none => simp [aboveMultiplicities, hl]
  | some l =>
    simp only [aboveMultiplicities, hl, Option.elim_some, (levelWord_eq T.isPath).1 j l hl]
    have h := congrArg (List.map fun o : Option (Option (Fin r)) => o.elim 0 (cableBase m))
      (map_bottomSlots l j)
    simp only [List.map_map, Function.comp_def, Option.elim_some] at h
    rw [← h]
    refine List.map_congr_left fun s _ => ?_
    simp only [segmentBase, segmentAt, hl, Option.bind_some]
    cases (layerSegments l j)[s]? <;> rfl

/-- **A cable of colours has straight strands at every level**, and shifts that differ at one
level alone change that stage alone. -/
theorem exists_colourTower_split (i : Fin r) {L : ℕ} (hL : L ≤ T.layers.length)
    (h : ∀ j, j ≠ L → M.levelShift (fun c => -t c) j = M.levelShift (fun c => -t' c) j) :
    ∃ (pre post : List TowerStage) (c : ℤ), pre.length = 2 * L ∧
      towerAfter u.length pre = ((levelWord u T.layers L).map fun x => cableBase m x.1).sum ∧
      M.colourTower t m = pre ++ (c, c + M.levelShift (fun x => -t x) L, []) :: post ∧
      M.colourTower t' m = pre ++ (c, c + M.levelShift (fun x => -t' x) L, []) :: post := by
  let F (s : Fin r → ℤ) := levelStages u T.layers (cableBase m) (segmentBase T.layers m) 0
    (M.levelShift fun x => -s x)
  have hF : ∀ j, j ≠ L → F t j = F t' j := fun j hj => by
    simp only [F, levelStages, junctionStage, h j hj]
  have hjn : ∀ q, junctionStage u T.layers (cableBase m) (segmentBase T.layers m) 0 q L =
      (junctionBalance T.layers (cableBase m) L,
        junctionBalance T.layers (cableBase m) L + q L, []) := fun q => by
    simp only [junctionStage, belowMultiplicities_colours m hL,
      aboveMultiplicities_colours m]
    rw [junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz]
  have hrange : List.range (T.layers.length + 1) =
      List.range L ++ L :: List.range' (L + 1) (T.layers.length - L) := by
    rw [List.range_eq_range', List.range_eq_range',
      show T.layers.length + 1 = L + (T.layers.length - L + 1) by omega, ← List.range'_append_1,
      List.range'_succ, Nat.zero_add]
  refine ⟨(List.range L).flatMap (F t),
    ((T.layers[L]?).elim [] fun l => [layerStage (segmentBase T.layers m) l L]) ++
      (List.range' (L + 1) (T.layers.length - L)).flatMap (F t),
    junctionBalance T.layers (cableBase m) L, length_flatMap_levelStages _ _ _ _ hL, ?_, ?_, ?_⟩
  · rw [← belowMultiplicities_colours m hL]
    exact towerAfter_levels T.isPath
      (fun s σ hs => Or.inl (by simp [segmentBase, hs])) (i := i) (Nat.zero_le _) rfl hL
  · rw [colourTower_eq, levelTower, hrange]
    simp [List.flatMap_append, levelStages, F, hjn]
  · rw [colourTower_eq, levelTower, hrange]
    have hlow : (List.range L).flatMap (F t) = (List.range L).flatMap (F t') :=
      List.flatMap_congr fun j hj => hF j (by rw [List.mem_range] at hj; omega)
    have hhigh : (List.range' (L + 1) (T.layers.length - L)).flatMap (F t) =
        (List.range' (L + 1) (T.layers.length - L)).flatMap (F t') :=
      List.flatMap_congr fun j hj => hF j (by rw [List.mem_range'_1] at hj; omega)
    rw [hlow, hhigh]
    simp [List.flatMap_append, levelStages, F, hjn]

variable {k : Type} [CommRing k]

/-- **The map of a dot exists.** -/
theorem exists_isDotMap {a : ℕ} (ha : a < m i) (hi : t i - t' i = 2)
    (ho : ∀ j, j ≠ i → t j = t' j)
    (hX : towerAfter u.length (M.colourTower t m) = v.length)
    (hY : towerAfter u.length (M.colourTower t' m) = v.length) :
    ∃ f, IsDotMap (k := k) (M.markedStrand m i a) (2 * (M.point i).1) (M.colourTower t m)
      (M.colourTower t' m) hX hY f := by
  have hsum : ∀ j, M.levelShift (fun c => -t' c) j =
      M.levelShift (fun c => -t c) j + if (M.point i).1 = j then 2 else 0 := fun j => by
    simp only [levelShift]
    rw [show (if (M.point i).1 = j then (2 : ℤ) else 0) =
        ∑ c, if (M.point c).1 = j then (if c = i then 2 else 0) else 0 by
      rw [Finset.sum_eq_single i (fun c _ hc => by simp [hc]) (by simp)]; simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases eq_or_ne c i with rfl | hc
    · split_ifs <;> omega
    · rw [ho c hc]; split_ifs <;> simp
  obtain ⟨pre, post, c, hlen, hw, e, e'⟩ := M.exists_colourTower_split t t' m i
    (M.exists_point_strand i).1 fun j hj => by rw [hsum j, if_neg (Ne.symm hj), add_zero]
  rw [hsum, if_pos rfl, ← add_assoc] at e'
  have h : towerAfter (towerAfter u.length pre)
      ((c, c + M.levelShift (fun x => -t x) (M.point i).1 + 2, []) :: post) =
      towerAfter (towerAfter u.length pre)
        ((c, c + M.levelShift (fun x => -t x) (M.point i).1, []) :: post) := by cases post <;> rfl
  have h' : towerAfter u.length
      (pre ++ (c, c + M.levelShift (fun x => -t x) (M.point i).1 + 2, []) :: post) =
      towerAfter u.length
        (pre ++ (c, c + M.levelShift (fun x => -t x) (M.point i).1, []) :: post) :=
    by rw [← e, ← e', hX, hY]
  exact ⟨_, pre, post, c, _, hw ▸ M.markedStrand_lt m i ha, e, e', h, h', hlen, rfl⟩

end TangleMarking

variable {k : Type} [CommRing k]

/-- A local move multiplied by a unit is one. -/
theorem IsStageMove.smul {n b pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerObj k n S hS ⟶ towerObj k n S' hS'}
    (hf : IsStageMove pos S S' hS hS' f) (c : kˣ) :
    IsStageMove pos S S' hS hS' ((c : k) • f) := by
  obtain ⟨pre, post, x, y, z, x', y', z', eS, eS', hB, h, h', α, g, hpre, hn, hp, hg, rfl⟩ := hf
  refine ⟨pre, post, x, y, z, x', y', z', eS, eS', hB, h, h', α, (c : k) • g, hpre, hn, hp,
    ⟨fun H => hg.false (((H.smul ((c⁻¹ : kˣ) : k)).trans (Homotopy.ofEq (smul_zero _))).trans
      (Homotopy.refl 0) |> fun H' => (Homotopy.ofEq (by simp [smul_smul])).trans H')⟩, ?_⟩
  refine Eq.trans ?_ (congrArg (fun F => eqToHom _ ≫ F ≫ eqToHom _) (α.map_extend pre post hB h h'
    (eS ▸ hS) (eS' ▸ hS') (g := (c : k) • g) (g' := g) (s := (c : k))
    (toHtpy.map_smul _ _))).symm
  exact ((congrArg (eqToHom _ ≫ ·) (Linear.smul_comp _ _ _ _ _ _)).trans
    (Linear.comp_smul _ _ _ _ _ _)).symm

/-- A sequence of moves, not empty, multiplied by a unit is one. -/
theorem IsMoveSequence.smul {n b : ℕ} {pos : ℕ → ℕ} {S : ℕ → List TowerStage} :
    ∀ {t : ℕ} {h₀ : towerAfter n (S 0) = b} {h : towerAfter n (S t) = b}
      {f : towerObj k n (S 0) h₀ ⟶ towerObj k n (S t) h}, 0 < t →
      IsMoveSequence pos S t h₀ h f → ∀ c : kˣ, IsMoveSequence pos S t h₀ h ((c : k) • f)
  | 0, _, _, _, h, _, _ => absurd h (lt_irrefl 0)
  | _ + 1, _, _, _, _, ⟨h, f₁, g, h₁, hg, e⟩, c =>
    ⟨h, f₁, (c : k) • g, h₁, hg.smul c, by rw [e, Linear.comp_smul]⟩

/-- A spanning movie, not empty, multiplied by a unit is one. -/
theorem IsSpanningMovie.smul {n b : ℕ} {pos : ℕ → ℕ} {S : ℕ → List TowerStage} {t : ℕ}
    {h₀ : towerAfter n (S 0) = b} {h : towerAfter n (S t) = b}
    {f : towerObj k n (S 0) h₀ ⟶ towerObj k n (S t) h} (ht : 0 < t)
    (hf : IsSpanningMovie pos S t h₀ h f) (c : kˣ) :
    IsSpanningMovie pos S t h₀ h ((c : k) • f) :=
  ⟨hf.1.smul ht c, fun g hg => by
    obtain ⟨d, rfl⟩ := hf.2 g hg
    exact ⟨d * ↑c⁻¹, by rw [smul_smul, mul_assoc, Units.inv_mul, mul_one]⟩⟩

namespace TangleMarking

variable (M : TangleMarking T) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} {i : Fin r} {a : ℕ}

/-- The map of an annulus born, multiplied by a unit, is one. -/
theorem _root_.FoamCat.IsBirthMovie.smul
    {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {f : towerObj k u.length (M.colourTower t m) hX ⟶ towerObj k u.length (M.colourTower t' m') hY}
    (hf : IsBirthMovie M t t' m m' i a hX hY f) (c : kˣ) :
    IsBirthMovie M t t' m m' i a hX hY ((c : k) • f) := by
  obtain ⟨ha, ht, hm, h₀, hL, f', e₀, eL, hs, rfl⟩ := hf
  exact ⟨ha, ht, hm, h₀, hL, (c : k) • f', e₀, eL,
    hs.smul ((Nat.zero_le 1).trans_lt (M.one_lt_length_path i)) c,
    by simp only [Linear.smul_comp, Linear.comp_smul]⟩

/-- The map of an annulus dying, multiplied by a unit, is one. -/
theorem _root_.FoamCat.IsDeathMovie.smul
    {hY : towerAfter u.length (M.colourTower t m) = v.length}
    {hX : towerAfter u.length (M.colourTower t' m') = v.length}
    {f : towerObj k u.length (M.colourTower t m) hY ⟶ towerObj k u.length (M.colourTower t' m') hX}
    (hf : IsDeathMovie M t t' m m' i a hY hX f) (c : kˣ) :
    IsDeathMovie M t t' m m' i a hY hX ((c : k) • f) := by
  obtain ⟨ha, ht, hm, h₀, hL, f', e₀, eL, hs, rfl⟩ := hf
  exact ⟨ha, ht, hm, h₀, hL, (c : k) • f', e₀, eL,
    hs.smul ((Nat.zero_le 1).trans_lt (M.one_lt_length_path i)) c,
    by simp only [Linear.smul_comp, Linear.comp_smul]⟩

/-- The cable of a tuple of colours as a complex up to homotopy. -/
abbrev cableObj (k : Type) [CommRing k] (t : Fin r → ℤ) (m : Fin r → ℕ) :
    TangleHomotopyCategory k (u.length + v.length) :=
  towerObj k u.length (M.colourTower t m) (M.towerAfter_colourTower t m)

/-- What the map of a generator has to be. -/
def IsGenMap (g : DottedTLGen) (i : Fin r) (a : ℕ) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ)
    (f : M.cableObj k t m ⟶ M.cableObj k t' m') : Prop :=
  match g with
  | .dot => IsDotMap (M.markedStrand m i a) (2 * (M.point i).1)
      (M.colourTower t m) (M.colourTower t' m') _ _ f
  | .cup => IsBirthMovie M t t' m m' i a _ _ f
  | .cap => IsDeathMovie M t t' m m' i a _ _ f

variable [Nontrivial k]

/-- Every generator has a map. -/
theorem exists_isGenMap (g : DottedTLGen) {b : ℕ} (hn : a + g.dom + b = m i)
    (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
    (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) :
    ∃ f, M.IsGenMap (k := k) g i a t t' m m' f := by
  rcases g with ⟨⟩ | _ | _
  · obtain rfl : m = m' := funext fun j => by
      rcases eq_or_ne j i with rfl | h
      exacts [hn.symm.trans hm, (ho j h).2]
    exact M.exists_isDotMap t t' m i (by simp [DottedTLGen.dom] at hn; omega) (by exact hd.symm)
      (fun j hj => (ho j hj).1) _ _
  · simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd
    exact M.exists_isBirthMovie i (by omega) (by omega) (by omega)
      (fun c hc => ⟨(ho c hc).1.symm, (ho c hc).2.symm⟩) _ _
  · simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd
    exact M.exists_isDeathMovie i (by omega) (by omega) (by omega) (fun c hc => ho c hc) _ _

end TangleMarking

end FoamCat

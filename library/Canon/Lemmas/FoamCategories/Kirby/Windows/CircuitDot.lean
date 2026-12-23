/-
A dot carried along the segments of a component.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.LevelDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.StrandTrack

/-!
# Dots along a component

The two degrees that a dot adds at a level can be moved down to the lowest level, level by level,
so that all dots of a state become maps into one tower.  So moved, the dot where a parallel leaves
a junction is the product of the signs of the segments times the dot where it arrives after
them, when it runs straight through the junctions between.  After a whole circuit the signs
cancel and the two dots are equal.

## Main definitions

* `FoamCat.IsLevelPotential`: the moves to the lowest level.
* `FoamCat.junctionPlace`: the place of a parallel at a point of a level.
* `FoamCat.segmentSign`: the sign of the weight crossed by a segment.

## Main results

* `FoamCat.exists_isLevelPotential`: the moves exist and are isomorphisms.
* `FoamCat.IsLevelPotential.segment`: along one segment.
* `FoamCat.slidesPlaces_point`: a strand through a junction.
* `FoamCat.IsLevelPotential.path`: along segments one after the other.
* `FoamCat.IsLevelPotential.eq_of_circuit`: around a component.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {k : Type} [CommRing k] {u : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {P : ℕ → List (ℕ × List PlanarPiece)}
  {q : ℕ → ℤ} {b : ℕ}

/-- The strands above a state, whatever its shifts. -/
theorem towerAfter_stateTower (hst : IsState u ls base μ P) (hbase : base none = 1) :
    towerAfter u.length (stateTower ls base μ P q) = (sideTops (P ls.length)).sum := by
  rw [stateTower, List.range_succ, List.flatMap_append, towerAfter_append,
    towerAfter_stateLevels hst hbase le_rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, stateLevel,
    List.getElem?_eq_none le_rfl, Option.elim_none, towerAfter, stateStage]
  exact (fits_sideWord (hst.fits _ le_rfl)).2

/-- The maps `Φ` move the two degrees of every level to the lowest, step by step. -/
def IsLevelPotential (q : ℕ → ℤ)
    {h : ∀ j, towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b}
    (Φ : ∀ j, towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) (h j) ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q 0)) (h 0)) : Prop :=
  ∀ j l, ls[j]? = some l → ∃ step : towerArrow k u.length _ (h j) ⟶
      towerArrow k u.length _ (h (j + 1)), IsLevelStep q j l step ∧ step ≫ Φ (j + 1) = Φ j

/-- **The moves to the lowest level exist.** -/
theorem exists_isLevelPotential (hst : IsState u ls base μ P) (hbase : base none = 1)
    (hS : towerAfter u.length (stateTower ls base μ P q) = b)
    (h : ∀ j, towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b) :
    ∃ Φ : ∀ j, towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) (h j) ⟶
        towerArrow k u.length (stateTower ls base μ P (bumpShift q 0)) (h 0),
      IsLevelPotential q Φ ∧ Φ 0 = 𝟙 _ ∧ ∀ j ≤ ls.length, IsIso (Φ j) := by
  suffices H : ∀ m ≤ ls.length, ∃ Φ : ∀ j,
      towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) (h j) ⟶
        towerArrow k u.length (stateTower ls base μ P (bumpShift q 0)) (h 0),
      (∀ j l, j < m → ls[j]? = some l → ∃ step : towerArrow k u.length _ (h j) ⟶
        towerArrow k u.length _ (h (j + 1)), IsLevelStep q j l step ∧ step ≫ Φ (j + 1) = Φ j) ∧
      Φ 0 = 𝟙 _ ∧ ∀ j ≤ m, IsIso (Φ j) by
    obtain ⟨Φ, h₁, h₂, h₃⟩ := H ls.length le_rfl
    exact ⟨Φ, fun j l hl => h₁ j l (List.getElem?_eq_some_iff.1 hl).1 hl, h₂, h₃⟩
  intro m
  induction m with
  | zero =>
    refine fun _ => ⟨Function.update 0 0 (𝟙 _), fun j l hj => absurd hj (by omega),
      Function.update_self _ _ _, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [Function.update_self]
    infer_instance
  | succ m ih =>
    intro hm
    obtain ⟨Φ, h₁, h₂, h₃⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨step, hiso, hstep, -⟩ := exists_isLevelStep (k := k) hS hst hbase
      (List.getElem?_eq_getElem (show m < ls.length by omega)) (h m) (h (m + 1))
    refine ⟨Function.update Φ (m + 1) (inv step ≫ Φ m), fun j l hj hl => ?_,
      (Function.update_of_ne (by omega) _ _).trans h₂, fun j hj => ?_⟩
    · rcases Nat.lt_or_ge j m with hjm | hjm
      · obtain ⟨s, hs, e⟩ := h₁ j l hjm hl
        exact ⟨s, hs, by rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
      · obtain rfl : j = m := by omega
        obtain rfl : ls[j] = l :=
          Option.some_injective _ ((List.getElem?_eq_getElem _).symm.trans hl)
        exact ⟨step, hstep, by
          rw [Function.update_self, IsIso.hom_inv_id_assoc, Function.update_of_ne (by omega)]⟩
    · rcases Nat.lt_or_ge j (m + 1) with hjm | hjm
      · rw [Function.update_of_ne (by omega)]
        exact h₃ j (by omega)
      · obtain rfl : j = m + 1 := by omega
        rw [Function.update_self]
        have := h₃ m le_rfl
        infer_instance

/-- The place at the point `Q` of the parallel `a`, counted from the left along the component, on
top of the junction for `above` and below it otherwise. -/
def junctionPlace (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
    (μ : ℕ × ℕ → ℕ) (above : Bool) (Q : ℕ × ℕ) (a : ℕ) : ℕ ⊕ ℕ :=
  let M := if above then aboveMultiplicities u ls base μ Q.1
    else belowMultiplicities u ls base μ Q.1
  let c := (M.take Q.2).sum +
    if ((levelWord u ls Q.1)[Q.2]?).elim true Prod.snd then a else M.getD Q.2 0 - 1 - a
  if above then .inr c else .inl c

/-- The sign of the weight crossed by a segment. -/
abbrev segmentSign (k : Type) [CommRing k] (ls : List (TangleLayer r))
    (B : Option (Fin r) → ℕ) (s : ℕ × ℕ) : k :=
  (-1) ^ crossedWeight ls B s

variable {v : List Bool} {hS : towerAfter u.length (stateTower ls base μ P q) = b}
  (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b)))
  {j t a : ℕ} {l : TangleLayer r} {σ : Segment r}

include hp in
/-- The places at the ends of a segment, seen from the junctions. -/
theorem endPlace_eq (hl : ls[j]? = some l) (hσ : (layerSegments l j)[t]? = some σ) {Q : ℕ × ℕ}
    (hQ : σ.tail = Q ∨ σ.head = Q) :
    endPlace (fun s => μ (j, s)) l j t σ a Q =
      Sum.swap (junctionPlace u ls base μ (decide (Q.1 = j)) Q a) := by
  obtain ⟨Qj, Qi⟩ := Q
  rcases ((isEnd_layerSegments hσ).1 _).1 hQ with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp [endPlace, junctionPlace, aboveMultiplicities, hl, (levelWord_eq hp).1 _ _ hl,
      getElem?_bottomStrand hσ h, slotOffset, List.map_take, List.getD, h]
  · simp [endPlace, junctionPlace, belowMultiplicities, levelWord, hl,
      getElem?_topStrand hσ h, slotOffset, List.map_take, List.getD, h]

variable (hst : IsState u ls base μ P) (hbase : base none = 1)
  {h : ∀ j, towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b}
  {Φ : ∀ j, towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) (h j) ⟶
    towerArrow k u.length (stateTower ls base μ P (bumpShift q 0)) (h 0)}
  (hΦ : IsLevelPotential q Φ)

include hp hst hbase hΦ

/-- **Along a segment**, the dot where it begins is the sign times the dot where it ends. -/
theorem IsLevelPotential.segment {B : Option (Fin r) → ℕ} {s : ℕ × ℕ}
    (hσ : segmentAt ls s = some σ) (ha : a < μ s)
    (hB : ∀ t ρ, segmentAt ls (s.1, t) = some ρ → μ (s.1, t) % 2 = B ρ.strand.1 % 2)
    {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q σ.tail.1)) (h _)}
    {g : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q σ.head.1)) (h _)}
    (hf : IsLevelDot σ.tail.1
      (junctionPlace u ls base μ (decide (σ.tail.1 = s.1)) σ.tail a) f)
    (hg : IsLevelDot σ.head.1
      (junctionPlace u ls base μ (decide (σ.head.1 = s.1)) σ.head a) g) :
    f ≫ Φ σ.tail.1 = segmentSign k ls B s • (g ≫ Φ σ.head.1) := by
  obtain ⟨j, t⟩ := s
  obtain ⟨l, hl, hσ⟩ := segmentAt_eq_some.1 hσ
  have he : ∀ s < segmentCount l, (((layerSegments l j)[s]?).elim [] fun ρ =>
      parallelStrands (μ (j, s)) ρ.strand).length = μ (j, s) := fun s hs =>
    length_layerParallels (μ := μ) (segmentCount_eq l j ▸ hs)
  have hd : SlidesPlaces (wordComplex k ((bottomSlots l).map fun s => μ (j, s)).sum
      (layerWord μ l j)) _ _ (crossedWeight ls B (j, t)) :=
    (slidesPlaces_segment (k := k) (ν := fun s => μ (j, s)) he hσ ha).congr
      (crossedWeight_mod_two hl fun s ρ hρ => hB s ρ (segmentAt_eq_some.2 ⟨l, hl, hρ⟩)).symm
  rw [endPlace_eq (μ := μ) (base := base) hp hl hσ (Or.inl rfl),
    endPlace_eq (μ := μ) (base := base) hp hl hσ (Or.inr rfl)] at hd
  obtain ⟨step, hstep, e⟩ := hΦ j l hl
  have h₁ := ((isEnd_layerSegments hσ).1 σ.tail).1 (Or.inl rfl)
  have h₂ := ((isEnd_layerSegments hσ).1 σ.head).1 (Or.inr rfl)
  clear hσ
  obtain ⟨c₀, ⟨T₁, T₂⟩, ⟨H₁, H₂⟩⟩ := σ
  simp only [Segment.tail, Segment.head] at *
  have sq : segmentSign k ls B (j, t) * segmentSign k ls B (j, t) = 1 := by
    rw [← mul_pow]
    simp
  rcases h₁ with ⟨eT, -⟩ | ⟨eT, -⟩ <;> rcases h₂ with ⟨eH, -⟩ | ⟨eH, -⟩ <;>
    subst eT eH <;>
    simp only [junctionPlace, decide_true, decide_false, if_true,
      show ∀ m : ℕ, (m + 1 = m) = False from fun m => eq_false (by omega),
      Bool.false_eq_true, if_false, Sum.swap_inl, Sum.swap_inr] at hd hf hg ⊢
  · rw [IsLevelDot.eq_smul_turn_below hS hst hbase hl hd hf hg, Linear.smul_comp]
  · rw [← e, ← Category.assoc, hstep hd hf hg, Linear.smul_comp]
  · rw [← e, ← Category.assoc g, hstep hd.symm hg hf, Linear.smul_comp, smul_smul, sq, one_smul]
  · rw [IsLevelDot.eq_smul_turn_above hS hst hbase hl hd hf hg, Linear.smul_comp]

omit hp hΦ hbase

/-- **A strand through a junction**, in the piece of one point. -/
theorem slidesPlaces_point (hj : j ≤ ls.length) {i n x y : ℕ} {w : List PlanarPiece}
    (hi : (P j)[i]? = some (n, w)) (hx : x < n) (hy : strandAfter w x = some y) :
    SlidesPlaces (wordComplex k (sideBottoms (P j)).sum (sideWord (P j)))
      (.inl (((sideBottoms (P j)).take i).sum + x)) (.inr (((sideTops (P j)).take i).sum + y))
      0 := by
  obtain ⟨hlen, e⟩ := List.getElem?_eq_some_iff.1 hi
  have hlt : ((sideBottoms (P j)).take i).sum + x < (sideBottoms (P j)).sum := by
    have hi' : i < (sideBottoms (P j)).length := by simpa [sideBottoms] using hlen
    conv_rhs => rw [← List.take_append_drop i (sideBottoms (P j)), List.sum_append,
      List.drop_eq_getElem_cons hi', List.sum_cons]
    simp only [sideBottoms, List.getElem_map, e]
    omega
  obtain ⟨hy', hd⟩ := dotSlides_strandAfter (k := k) (fits_sideWord (hst.fits j hj)).1 hlt
    (strandAfter_sideWord (hst.fits j hj) (hst.planar j hj) hi hx hy)
  exact ⟨.inl ⟨_, hlt⟩, .inr ⟨_, hy'⟩, rfl, rfl, by rw [pow_zero]; exact hd⟩

include hp hΦ hbase

/-- **Along segments one after the other**: the parallel `A c` of the segment at the position `c`
goes on as `A (c + 1)` through the junction between. -/
theorem IsLevelPotential.path {B : Option (Fin r) → ℕ} {path : List (ℕ × ℕ)}
    {τ : ℕ → Segment r} {A : ℕ → ℕ}
    (hτ : ∀ c (hc : c < path.length), segmentAt ls path[c] = some (τ c) ∧ A c < μ path[c])
    (hB : ∀ s ρ, segmentAt ls s = some ρ → μ s % 2 = B ρ.strand.1 % 2)
    (hj : ∀ c (hc : c + 1 < path.length), (τ c).head = (τ (c + 1)).tail ∧
      SlidesPlaces (wordComplex k (sideBottoms (P (τ c).head.1)).sum (sideWord (P (τ c).head.1)))
        (junctionPlace u ls base μ (decide ((τ c).head.1 = path[c].1)) (τ c).head (A c))
        (junctionPlace u ls base μ (decide ((τ c).head.1 = path[c + 1].1)) (τ c).head
          (A (c + 1))) 0)
    {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q (τ 0).tail.1)) (h _)}
    (hne : 0 < path.length)
    (hf : IsLevelDot (τ 0).tail.1
      (junctionPlace u ls base μ (decide ((τ 0).tail.1 = path[0].1)) (τ 0).tail (A 0)) f) :
    ∀ (c : ℕ) (hc : c < path.length)
      {g : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
        towerArrow k u.length (stateTower ls base μ P (bumpShift q (τ c).head.1)) (h _)},
      IsLevelDot (τ c).head.1
          (junctionPlace u ls base μ (decide ((τ c).head.1 = path[c].1)) (τ c).head (A c)) g →
        f ≫ Φ (τ 0).tail.1 =
          (((path.take (c + 1)).map (segmentSign k ls B)).prod) • (g ≫ Φ (τ c).head.1) := by
  intro c
  induction c with
  | zero =>
    intro hc g hg
    rw [hΦ.segment hp hst hbase (hτ 0 hc).1 (hτ 0 hc).2 (fun t ρ hρ => hB _ ρ hρ) hf hg]
    simp [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem hc]
  | succ c ih =>
    intro hc g hg
    obtain ⟨hσ, hA⟩ := hτ c (Nat.lt_of_succ_lt hc)
    obtain ⟨hσ', hA'⟩ := hτ (c + 1) hc
    obtain ⟨e, hd⟩ := hj c hc
    have hlev : ∀ Q : ℕ × ℕ, (τ (c + 1)).tail = Q → Q.1 ≤ ls.length := fun Q hQ => by
      obtain ⟨l, hl, hs⟩ := segmentAt_eq_some.1 hσ'
      have := (List.getElem?_eq_some_iff.1 hl).1
      rcases ((isEnd_layerSegments hs).1 Q).1 (Or.inl hQ) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    have hle := e ▸ hlev _ rfl
    obtain ⟨z, z', hz, hz', -⟩ := hd.exists_stageDot (h := 0) (q := 0)
      (hw := (fits_sideWord (hst.fits _ hle)).2)
    obtain ⟨g₁, hg₁⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := h (τ c).head.1)
      (j := (τ c).head.1) hst hbase hle z
    obtain ⟨g₂, hg₂⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := h (τ c).head.1)
      (j := (τ c).head.1) hst hbase hle z'
    rw [hz] at hg₁
    rw [hz'] at hg₂
    have e₁ : g₁ = g₂ := by
      simpa using hg₁.eq_smul_junction (hj c hc).2 hg₂
    rw [ih (Nat.lt_of_succ_lt hc) hg₁, e₁]
    clear e₁
    revert g₂
    rw [e]
    intro g₂ hg₂
    rw [hΦ.segment hp hst hbase hσ' hA' (fun t ρ hρ => hB _ ρ hρ) hg₂ hg, smul_smul,
      List.take_succ_eq_append_getElem hc, List.map_append, List.prod_append]
    simp

omit hp hΦ hbase hst

/-- **Around a component**: on one level the two dots that the circuit joins are equal. -/
theorem eq_of_circuit {B : Option (Fin r) → ℕ} {i : Fin r} {T : FramedTangle r u v}
    (hT : T.layers = ls) {path : List (ℕ × ℕ)} (hc : IsCircuit T.layers i path) {J : ℕ}
    [IsIso (Φ J)]
    {f g : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q J)) (h J)}
    (hfg : f ≫ Φ J = ((path.map (segmentSign k ls B)).prod) • (g ≫ Φ J)) : f = g := by
  have hp : ((path.map (segmentSign k ls B)).prod) = (1 : k) := by
    have hz := congrArg (fun z : ℤ => (z : k)) (prod_segmentSign T hc B)
    simp only [Int.cast_one, hT] at hz
    rw [← hz, Int.cast_list_prod, List.map_map]
    simp [Function.comp_def]
  rwa [hp, one_smul, cancel_mono] at hfg

end FoamCat

end

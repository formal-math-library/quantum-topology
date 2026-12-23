/-
The cables of a moved mark are isomorphic, the dots corresponding up to a sign.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkTurn
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowChains
import Canon.Lemmas.FoamCategories.Kirby.Windows.SlideDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloMovie

/-!
# The shift of a moved mark

When a mark moves along one segment, the shift at it is shared anew through the layer of the
segment.  This isomorphism of cables passes the dots of the other components exactly and takes a
dot at the old mark to the sign of the segment times the dot of its parallel at the new one.

## Main results

* `FoamCat.TangleMarking.isPointDot_markedPlace`: a dot of a parallel seen from both sides.
* `FoamCat.TangleMarking.IsMarkTurn.exists_shiftIso`: the isomorphism and the dots.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- A point dot between equal towers. -/
theorem IsPointDot.eqToHom_conj {k : Type} [CommRing k] {n b pos : ℕ} {P : ℕ ⊕ ℕ}
    {S S' U U' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (hf : IsPointDot pos P f) (e : U = S)
    (e' : S' = U') (hU : towerAfter n U = b) (hU' : towerAfter n U' = b) :
    IsPointDot pos P (eqToHom (towerArrow_congr e hU hS) ≫ f ≫
      eqToHom (towerArrow_congr e' hS' hU')) := by
  subst e e'
  simpa using hf

/-- A square between objects given by other names. -/
theorem square_eqToHom_conj {k : Type} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {A B A' B' P Q P' Q' : C} (a : A = P) (b : B = Q) (a' : A' = P') (b' : B' = Q')
    {E : P ⟶ P'} {E₂ : Q ⟶ Q'} {f : A ⟶ B} {f' : A' ⟶ B'} {x : k}
    (h : (eqToHom a.symm ≫ f ≫ eqToHom b) ≫ E₂ = x • (E ≫ eqToHom a'.symm ≫ f' ≫ eqToHom b')) :
    f ≫ eqToHom b ≫ E₂ ≫ eqToHom b'.symm = x • ((eqToHom a ≫ E ≫ eqToHom a'.symm) ≫ f') := by
  subst a b a' b'
  simpa using h

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {k : Type} [CommRing k]

/-- The marked strand of a parallel is its place below the level of the mark. -/
theorem junctionPlace_marked (M : TangleMarking T) (m : Fin r → ℕ) (i : Fin r) (a : ℕ) :
    junctionPlace u T.layers (cableBase m) (segmentBase T.layers m) false (M.point i) a =
      Sum.inl (M.markedStrand m i a) := by
  obtain ⟨hj, d, hd⟩ := M.exists_point_strand i
  simp [junctionPlace, markedStrand, belowMultiplicities_colours m hj, hd, cableBase, List.getD,
    List.map_take]

/-- **A dot of a parallel of a cable of colours**, seen from both sides of its level. -/
theorem isPointDot_markedPlace (M : TangleMarking T) {m : Fin r → ℕ} {i : Fin r} {a : ℕ}
    (ha : a < m i) (above : Bool) {above₀ : Bool} {q q₁ : ℕ → ℤ}
    (e : q₁ = bumpShift q (M.point i).1) {b : ℕ}
    {hS : towerAfter u.length (stateTower T.layers (cableBase m) (segmentBase T.layers m)
      (configPieces u T.layers (cableBase m) (segmentBase T.layers m) fun _ => []) q) = b}
    {hS' : towerAfter u.length (stateTower T.layers (cableBase m) (segmentBase T.layers m)
      (configPieces u T.layers (cableBase m) (segmentBase T.layers m) fun _ => []) q₁) = b}
    {f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS'}
    (hf : IsPointDot (2 * (M.point i).1) (junctionPlace u T.layers (cableBase m)
      (segmentBase T.layers m) above₀ (M.point i) a) f) :
    IsPointDot (2 * (M.point i).1) (junctionPlace u T.layers (cableBase m)
      (segmentBase T.layers m) above (M.point i) a) f := by
  subst e
  have hW := (M.colourTower_eq_state 0 m).2
  obtain ⟨hj, d, hd⟩ := M.exists_point_strand i
  have hA : (belowMultiplicities u T.layers (cableBase m) (segmentBase T.layers m)
      (M.point i).1)[(M.point i).2]? = some (m i) := by
    rw [belowMultiplicities_colours m hj]
    simp [hd, cableBase]
  have hs := slidesPlaces_straightPoint (k := k) hW (Q := M.point i) hj hA rfl ha
  have hw := (fits_sideWord (hW.isState.fits _ hj)).2
  obtain ⟨z, z', hz, hz', -⟩ := hs.exists_stageDot (h := 0) (q := 0) (hw := hw)
  obtain ⟨g, hg⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hW.isState rfl hj z
  obtain ⟨g', hg'⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hW.isState rfl hj z'
  rw [hz] at hg
  rw [hz'] at hg'
  obtain rfl : g = g' := by simpa using hg.eq_smul_junction hs hg'
  obtain rfl : f = g := by
    cases above₀
    exacts [hf.eq hg.isPointDot, hf.eq hg'.isPointDot]
  cases above
  exacts [hg.isPointDot, hg'.isPointDot]

variable {k : Type} [Field k] {M M' : TangleMarking T} {c : Fin r}

/-- **The shift of a moved mark**: an isomorphism of the cables in the window of the step that
takes dots to dots, up to the sign of the segment for the moved mark. -/
theorem IsMarkTurn.exists_shiftIso (h : IsMarkTurn M M' c) (m : Fin r → ℕ) :
    ∃ (δ : kˣ) (e : ∀ t, M.cableObj k t m ≅ M'.cableObj k t m),
      (∀ t, IsWindowIso (2 * M.stepLevel c 0) 3 3
        ((e t).hom : towerArrow k u.length (M.colourTower t m) (M.towerAfter_colourTower t m) ⟶
          towerArrow k u.length (M'.colourTower t m) (M'.towerAfter_colourTower t m))) ∧
      ∀ (i : Fin r) (a : ℕ) (t t' : Fin r → ℤ), a < m i → t i - t' i = 2 →
        (∀ l, l ≠ i → t l = t' l) →
        ∀ (f : M.cableObj k t m ⟶ M.cableObj k t' m)
          (f' : M'.cableObj k t m ⟶ M'.cableObj k t' m),
          IsDotMap (M.markedStrand m i a) (2 * (M.point i).1) (M.colourTower t m)
            (M.colourTower t' m) _ _ f →
          IsDotMap (M'.markedStrand m i a) (2 * (M'.point i).1) (M'.colourTower t m)
            (M'.colourTower t' m) _ _ f' →
          f ≫ (e t').hom = ((if i = c then δ else 1 : kˣ) : k) • ((e t).hom ≫ f') := by
  obtain ⟨s, σ, l, hl, hσ, -, hc, htail, hhead, h₀, h₁⟩ := h.exists_segment
  set j := M.stepLevel c 0
  have hW := (M.colourTower_eq_state 0 m).2
  have hst := hW.isState
  obtain ⟨δ, hδ⟩ : ∃ δ : kˣ, (δ : k) = (-1) ^ crossedWeight T.layers (cableBase m) (j, s) :=
    ⟨(-1) ^ crossedWeight T.layers (cableBase m) (j, s), by simp⟩
  have hδδ : (δ : k) * δ = 1 := by rw [hδ, ← mul_pow]; simp
  -- the cables as states, at all shifts
  have hS : ∀ q : ℕ → ℤ, towerAfter u.length (stateTower T.layers (cableBase m)
      (segmentBase T.layers m)
      (configPieces u T.layers (cableBase m) (segmentBase T.layers m) fun _ => []) q) = v.length :=
    fun q => hW.towerAfter_stateTower T.isPath rfl q
  have ex := fun q q' hout hsum => exists_isLevelShare (k := k) (hS := hS q) (hS' := hS q') hst
    (show cableBase m none = 1 from rfl) hl hout hsum
  choose F hFiso hF hFlift using ex
  let X := fun q => towerArrow k u.length _ (hS q)
  -- the slide along the segment
  have hs : ∀ a < m c, SlidesPlaces (wordComplex k ((bottomSlots l).map fun x =>
      segmentBase T.layers m (j, x)).sum (layerWord (segmentBase T.layers m) l j))
      (Sum.swap (junctionPlace u T.layers (cableBase m) (segmentBase T.layers m)
        (decide ((M.point c).1 = j)) (M.point c) a))
      (Sum.swap (junctionPlace u T.layers (cableBase m) (segmentBase T.layers m)
        (decide ((M'.point c).1 = j)) (M'.point c) a))
      (crossedWeight T.layers (cableBase m) (j, s)) := fun a ha => by
    have he : ∀ x < segmentCount l, (((layerSegments l j)[x]?).elim [] fun ρ =>
        parallelStrands (segmentBase T.layers m (j, x)) ρ.strand).length =
          segmentBase T.layers m (j, x) := fun x hx =>
      length_layerParallels (μ := segmentBase T.layers m) (segmentCount_eq l j ▸ hx)
    have hν : segmentBase T.layers m (j, s) = m c := by
      simp [segmentBase, segmentAt, hl, hσ, hc, cableBase]
    have hd := (slidesPlaces_segment (k := k) (ν := fun x => segmentBase T.layers m (j, x)) he hσ
      (hν.symm ▸ ha)).congr (crossedWeight_mod_two (b := cableBase m) hl fun x ρ hρ => by
        simp [segmentBase, segmentAt, hl, hρ]).symm
    rw [endPlace_eq (μ := segmentBase T.layers m) (base := cableBase m) T.isPath hl hσ (Or.inl rfl),
      endPlace_eq (μ := segmentBase T.layers m) (base := cableBase m) T.isPath hl hσ (Or.inr rfl),
      htail, hhead] at hd
    exact hd
  -- one family of isomorphisms in each direction
  let q := fun t : Fin r → ℤ => M.levelShift fun i => -t i
  let q' := fun t : Fin r → ℤ => M'.levelShift fun i => -t i
  have hout : ∀ t J, J ≠ j → J ≠ j + 1 → q t J = q' t J := fun t => (h.levelShift_window _).1
  have hsum : ∀ t, q t j + q t (j + 1) = q' t j + q' t (j + 1) := fun t =>
    (h.levelShift_window _).2
  have hout' : ∀ t J, J ≠ j → J ≠ j + 1 → q' t J = q t J := fun t J e e' => (hout t J e e').symm
  have := fun t => hFiso (q' t) (q t) (hout' t) (hsum t).symm
  let up : Prop := ¬ ((M.point c).1 = j + 1 ∧ (M'.point c).1 = j)
  let E : ∀ t, X (q t) ⟶ X (q' t) := fun t => if up then F (q t) (q' t) (hout t) (hsum t)
    else inv (F (q' t) (q t) (hout' t) (hsum t).symm)
  have hE : ∀ t, IsWindowIso (2 * j) 3 3 (E t) := fun t => by
    obtain ⟨pre, post, W⟩ := exists_isLayerWindow (hS (q t)) hst rfl hl
    by_cases hup : up
    · obtain ⟨G, hG, hlift⟩ := hFlift (q t) (q' t) (hout t) (hsum t) (W.towerAfter_window _ _)
        (W.towerAfter_window _ _) rfl
      exact ⟨_, _, _, _, _, _, G, rfl, rfl, hG, by simpa [E, hup] using hlift⟩
    · obtain ⟨G, hG, hlift⟩ := hFlift (q' t) (q t) (hout' t) (hsum t).symm
        (W.towerAfter_window _ _) (W.towerAfter_window _ _) rfl
      exact ⟨_, _, _, _, _, _, inv G, rfl, rfl, inferInstance, by
        simpa [E, hup] using hlift.inv⟩
  have hEiso : ∀ t, IsIso (E t) := fun t => by
    obtain ⟨_, _, _, _, _, _, G, -, -, hG, hlift⟩ := hE t
    exact hlift.isIso
  -- the dots
  have dots : ∀ (i : Fin r) (a : ℕ) (t t' : Fin r → ℤ), a < m i → t i - t' i = 2 →
      (∀ x, x ≠ i → t x = t' x) → ∀ (f : X (q t) ⟶ X (q t')) (f' : X (q' t) ⟶ X (q' t')),
      IsPointDot (2 * (M.point i).1) (Sum.inl (M.markedStrand m i a)) f →
      IsPointDot (2 * (M'.point i).1) (Sum.inl (M'.markedStrand m i a)) f' →
      f ≫ E t' = ((if i = c then δ else 1 : kˣ) : k) • (E t ≫ f') := by
    intro i a t t' ha hd ho f f' hf hf'
    have hb : ∀ N : TangleMarking T, (N.levelShift fun x => -t' x) =
        bumpShift (N.levelShift fun x => -t x) (N.point i).1 := fun N => by
      funext J
      have hsumJ : N.levelShift (fun x => -t' x) J - N.levelShift (fun x => -t x) J =
          if (N.point i).1 = J then 2 else 0 := by
        simp only [levelShift, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i (fun x _ hx => by simp [ho x hx]) (by simp)]
        split_ifs <;> omega
      simp only [bumpShift]
      by_cases hJ : J = (N.point i).1
      · subst hJ
        simp only [if_true] at hsumJ ⊢
        omega
      · rw [if_neg hJ]
        rw [if_neg (Ne.symm hJ)] at hsumJ
        omega
    have hLM := (M.exists_point_strand i).1
    rw [← M.junctionPlace_marked] at hf
    rw [← M'.junctionPlace_marked] at hf'
    by_cases hi : i = c
    · subst hi
      rw [if_pos rfl, hδ]
      have hsl := hs a ha
      rcases h₀ with e₀ | e₀ <;> rcases h₁ with e₁ | e₁ <;>
        simp only [e₀, e₁, decide_true, decide_false, Nat.succ_ne_self, if_true, if_false,
          Bool.false_eq_true, junctionPlace, Sum.swap_inl, Sum.swap_inr] at hsl
      · -- both ends below
        have hup : up := fun hh => by omega
        simp only [E, if_pos hup]
        have d₁ := M.isPointDot_markedPlace ha true (hb M) hf
        simp only [junctionPlace, if_true, e₀] at d₁
        obtain ⟨g, hg, rfl⟩ := IsPointDot.exists_turn_below hst rfl hl
          (hb M |>.trans (by rw [e₀])) hsl d₁
        rw [← e₁] at hg
        rw [Linear.smul_comp]
        refine congrArg (_ • ·) ((hF _ _ _ _).pointDot_comm hst rfl hl (hout t) (hsum t)
          (M'.exists_point_strand i).1 (hb M |>.trans (by rw [e₀, e₁])) (hb M') (hF _ _ _ _)
          (x := junctionPlace u T.layers (cableBase m) (segmentBase T.layers m) false
            (M'.point i) a)
          (fun _ => rfl) (fun hh => absurd hh (by omega)) ?_
          (M'.isPointDot_markedPlace ha false (hb M') hf'))
        exact M'.isPointDot_markedPlace ha false (hb M |>.trans (by rw [e₀, e₁]))
          (above₀ := true) (by simpa [junctionPlace] using hg)
      · -- upwards
        have hup : up := fun hh => by omega
        simp only [E, if_pos hup]
        have d₁ := M.isPointDot_markedPlace ha true (hb M) hf
        have d₂ := M'.isPointDot_markedPlace ha false (hb M') hf'
        simp only [junctionPlace, if_true, e₀] at d₁
        simp only [junctionPlace, Bool.false_eq_true, if_false, e₁] at d₂
        exact (hF _ _ _ _).pointDot_pass hst rfl hl (hsum t)
          (hb M |>.trans (by rw [e₀])) (hb M' |>.trans (by rw [e₁])) (hF _ _ _ _) hsl d₁ d₂
      · -- downwards
        have hup : ¬ up := fun hh => hh ⟨e₀, e₁⟩
        simp only [E, if_neg hup]
        have d₁ := M.isPointDot_markedPlace ha false (hb M) hf
        have d₂ := M'.isPointDot_markedPlace ha true (hb M') hf'
        simp only [junctionPlace, Bool.false_eq_true, if_false, e₀] at d₁
        simp only [junctionPlace, if_true, e₁] at d₂
        have key := (hF (q' t) (q t) (hout' t) (hsum t).symm).pointDot_pass hst rfl hl
          (hsum t).symm (hb M' |>.trans (by rw [e₁])) (hb M |>.trans (by rw [e₀]))
          (hF (q' t') (q t') (hout' t') (hsum t').symm) hsl.symm d₂ d₁
        rw [← hδ] at key ⊢
        rw [IsIso.comp_inv_eq, Linear.smul_comp, Category.assoc, key, Linear.comp_smul,
          IsIso.inv_hom_id_assoc, smul_smul, hδδ, one_smul]
      · -- both ends above
        have hup : up := fun hh => by omega
        simp only [E, if_pos hup]
        have d₁ := M.isPointDot_markedPlace ha false (hb M) hf
        simp only [junctionPlace, Bool.false_eq_true, if_false, e₀] at d₁
        obtain ⟨g, hg, rfl⟩ := IsPointDot.exists_turn_above hst rfl hl
          (hb M |>.trans (by rw [e₀])) hsl d₁
        rw [← e₁] at hg
        rw [Linear.smul_comp]
        refine congrArg (_ • ·) ((hF _ _ _ _).pointDot_comm hst rfl hl (hout t) (hsum t)
          (M'.exists_point_strand i).1 (hb M |>.trans (by rw [e₀, e₁])) (hb M') (hF _ _ _ _)
          (x := junctionPlace u T.layers (cableBase m) (segmentBase T.layers m) true (M'.point i) a)
          (fun hh => absurd hh (by omega)) (fun _ => rfl) ?_
          (M'.isPointDot_markedPlace ha true (hb M') hf'))
        exact M'.isPointDot_markedPlace ha true (hb M |>.trans (by rw [e₀, e₁]))
          (above₀ := false) (by simpa [junctionPlace] using hg)
    · rw [if_neg hi, Units.val_one, one_smul]
      have eP := h.point_other hi
      let above := decide ((M.point i).1 = j + 1)
      have d₁ := M.isPointDot_markedPlace ha above (hb M) hf
      have d₂ := M'.isPointDot_markedPlace ha above (hb M') hf'
      rw [eP] at d₂
      have hxL : (M.point i).1 = j → (junctionPlace u T.layers (cableBase m)
          (segmentBase T.layers m) above (M.point i) a).isLeft := fun e => by
        simp [above, junctionPlace, e]
      have hxR : (M.point i).1 = j + 1 → (junctionPlace u T.layers (cableBase m)
          (segmentBase T.layers m) above (M.point i) a).isRight := fun e => by
        simp [above, junctionPlace, e]
      simp only [E]
      split_ifs
      · exact (hF _ _ _ _).pointDot_comm hst rfl hl (hout t) (hsum t) hLM (hb M)
          (by rw [← eP]; exact hb M') (hF _ _ _ _) hxL hxR d₁ d₂
      · have key := (hF (q' t) (q t) (hout' t) (hsum t).symm).pointDot_comm hst rfl hl (hout' t)
          (hsum t).symm hLM (by rw [← eP]; exact hb M') (hb M)
          (hF (q' t') (q t') (hout' t') (hsum t').symm) hxL hxR d₂ d₁
        rw [IsIso.comp_inv_eq, Category.assoc, key, IsIso.inv_hom_id_assoc]
  -- between the towers of colours
  let e₁ := fun t => towerArrow_congr (k := k) (M.colourTower_eq_state t m).1
    (M.towerAfter_colourTower t m) (hS (q t))
  let e₂ := fun t => towerArrow_congr (k := k) (M'.colourTower_eq_state t m).1
    (M'.towerAfter_colourTower t m) (hS (q' t))
  let I : ∀ t, towerArrow k u.length (M.colourTower t m) (M.towerAfter_colourTower t m) ≅
      towerArrow k u.length (M'.colourTower t m) (M'.towerAfter_colourTower t m) := fun t =>
    have := hEiso t
    eqToIso (e₁ t) ≪≫ asIso (E t) ≪≫ eqToIso (e₂ t).symm
  refine ⟨δ, fun t => ⟨(I t).hom, (I t).inv, (I t).hom_inv_id, (I t).inv_hom_id⟩, fun t => ?_,
    fun i a t t' ha hd ho f f' hf hf' => ?_⟩
  · obtain ⟨m₀, c₀, B, B', hB, hB', G, l₁, l₂, hG, hlift⟩ := hE t
    refine ⟨m₀, c₀, B, B', hB, hB', G, l₁, l₂, hG, ?_⟩
    simpa [I, Category.assoc] using (hlift.eqToHom_comp (M.colourTower_eq_state t m).1
      (M.towerAfter_colourTower t m)).comp_eqToHom (M'.colourTower_eq_state t m).1.symm
      (M'.towerAfter_colourTower t m)
  · have key := dots i a t t' ha hd ho _ _
      (hf.isPointDot.eqToHom_conj (M.colourTower_eq_state t m).1.symm
        (M.colourTower_eq_state t' m).1 (hS (q t)) (hS (q t')))
      (hf'.isPointDot.eqToHom_conj (M'.colourTower_eq_state t m).1.symm
        (M'.colourTower_eq_state t' m).1 (hS (q' t)) (hS (q' t')))
    have h := square_eqToHom_conj (k := k) (e₁ t) (e₁ t') (e₂ t) (e₂ t') key
    change f ≫ (I t').hom = _ • (I t).hom ≫ f'
    simp only [I, Iso.trans_hom, eqToIso.hom, asIso_hom]
    exact h

end TangleMarking

end FoamCat

end

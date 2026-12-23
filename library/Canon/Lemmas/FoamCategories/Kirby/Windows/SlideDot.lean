/-
A dot of a parallel at an end of a segment passes a slide in the layer of the segment.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleSeam
import Canon.Lemmas.FoamCategories.Kirby.Windows.ConfigMoves
import Canon.Lemmas.FoamCategories.Kirby.Windows.MarkCircuit
import Canon.Lemmas.FoamCategories.Kirby.Windows.Squares
import Canon.Lemmas.FoamCategories.Kirby.Windows.StaticDots

/-!
# Dots that pass slides up to units

A slide changes one segment of a layer.  A dot of a parallel of another segment at an end inside
the window is, after a move of two degrees between the two levels, a dot outside at the other
end, if the parallel runs straight through there.  Slides and these moves are isomorphisms of free
windows, so the dot passes every slide up to a unit.

## Main results

* `FoamCat.IsStageMove.exists_configLift`: local moves between configurations on their windows.
* `FoamCat.IsWindowChange.exists_lift_of_move`: local moves of a slide are isomorphisms.
* `FoamCat.IsWindowChange.eqUpToUnit_slide_levelDot`: a dot inside the window passes a slide.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece}
  {q q' : ℕ → ℤ} {b m c : ℕ}

/-- **A local move between configurations**, on the windows of their change. -/
theorem IsStageMove.exists_configLift {R : Type} [CommRing R] {s : ℕ × ℕ} {σ : Segment r}
    {l : TangleLayer r} (h : IsWindowChange u ls base s σ ν ν' W W' q q') (hbase : base none = 1)
    (hl : ls[s.1]? = some l) (hm : (belowMultiplicities u ls base ν s.1).sum = m)
    (hb : towerAfter m (configBlock u ls base ν W q l s.1) = c)
    (hb' : towerAfter m (configBlock u ls base ν' W' q' l s.1) = c)
    {h₁ : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = b}
    {h₂ : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W') q') = b}
    {f : towerArrow R u.length (stateTower ls base ν (configPieces u ls base ν W) q) h₁ ⟶
      towerArrow R u.length (stateTower ls base ν' (configPieces u ls base ν' W') q') h₂}
    (hf : IsStageMove (2 * s.1) _ _ h₁ h₂ f) :
    ∃ G : towerArrow R m (configBlock u ls base ν W q l s.1) hb ⟶
        towerArrow R m (configBlock u ls base ν' W' q' l s.1) hb',
      G ≠ 0 ∧ IsLift (2 * s.1) G f := by
  obtain ⟨pre, post, hlen, e₁, e₂, hpre, hcb, -⟩ := h.exists_window hbase hl
  rw [hm] at hpre
  obtain ⟨x, y, z, x', y', z', m', c', hB, hB', G, hG, hlift⟩ := hf.exists_isLift
  have a := hlift
  obtain ⟨A, B, hA, hB₁, eA, eA', hlA, -⟩ := a
  obtain ⟨rfl, i₁⟩ := List.append_inj (eA.symm.trans e₁) (hlA.trans hlen.symm)
  have i₂ := List.append_cancel_left (eA'.symm.trans e₂)
  obtain ⟨i₁, -⟩ := List.append_inj i₁ rfl
  obtain ⟨i₂, -⟩ := List.append_inj i₂ rfl
  simp only [configBlock, List.cons.injEq, and_true] at i₁ i₂
  obtain ⟨rfl, rfl, rfl⟩ := i₁
  obtain ⟨rfl, rfl, rfl⟩ := i₂
  obtain rfl : m = m' := hpre.symm.trans hA
  obtain rfl : c = c' := hb.symm.trans hB
  exact ⟨G, hG, hlift⟩

/-- A free pair with an isomorphism has nonzero isomorphisms. -/
theorem HasFreeHom.ne_zero_of_isIso {a e : ℕ} {X Y : TangleKom k (a + e)}
    (h : HasFreeHom (k := k) X Y) {g : komArrow X ⟶ komArrow Y} (hg : IsIso g) : g ≠ 0 := by
  obtain ⟨g', h₁, h₂⟩ := hg
  exact fun e => one_ne_zero ((h.spanned_by_iso ⟨g, g', h₁, h₂⟩).2 1 ((one_smul k _).trans e))

/-- The place just inside or just outside of a point does not change outside a window. -/
theorem IsWindowChange.junctionPlace_outside {s : ℕ × ℕ} {σ : Segment r}
    (h : IsWindowChange u ls base s σ ν ν' W W' q q') {Q : ℕ × ℕ} (hQ : Q.1 = s.1 ∨ Q.1 = s.1 + 1)
    (a : ℕ) :
    junctionPlace u ls base ν (decide (Q.1 = s.1 + 1)) Q a =
      junctionPlace u ls base ν' (decide (Q.1 = s.1 + 1)) Q a := by
  obtain ⟨e₁, e₂⟩ := h.outside_eq
  obtain ⟨j, P⟩ := Q
  rcases hQ with e | e <;> simp only at e <;> subst e <;> simp [junctionPlace, e₁, e₂]

/-- A place in a slot has room. -/
theorem sum_take_add_lt {L : List ℕ} {i x : ℕ} (hx : x < L.getD i 0) :
    (L.take i).sum + x < L.sum := by
  have hi : i < L.length := by
    by_contra hh
    simp [List.getD, List.getElem?_eq_none (show L.length ≤ i by omega)] at hx
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at hx
  conv_rhs => rw [← List.take_append_drop i L, List.sum_append, List.drop_eq_getElem_cons hi,
    List.sum_cons]
  omega

variable (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b))) (hbase : base none = 1)

include hp hbase

/-- **The dot inside a window is one outside**, up to a unit and an isomorphism of the window, if
the parallel runs straight through the other end of its segment. -/
theorem exists_outerDot (hW : IsConfig u ls base ν W) {j t a : ℕ} {l : TangleLayer r}
    {ρ : Segment r} (hl : ls[j]? = some l) (hρ : (layerSegments l j)[t]? = some ρ)
    (ha : a < ν (j, t)) {Q Q' : ℕ × ℕ}
    (hQQ : ρ.tail = Q ∧ ρ.head = Q' ∨ ρ.tail = Q' ∧ ρ.head = Q) (hQ' : W Q' = [])
    (hm : (belowMultiplicities u ls base ν j).sum = m)
    (hb : ∀ q', towerAfter m (configBlock u ls base ν W q' l j) = c)
    (hS : ∀ q', towerAfter u.length
      (stateTower ls base ν (configPieces u ls base ν W) q') = b)
    {f : towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) q) (hS q) ⟶
      towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) (bumpShift q Q.1))
        (hS _)}
    (hf : IsLevelDot Q.1 (junctionPlace u ls base ν (decide (Q.1 = j)) Q a) f) :
    ∃ (g : towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) q) (hS q) ⟶
        towerArrow k u.length
          (stateTower ls base ν (configPieces u ls base ν W) (bumpShift q Q'.1)) (hS _))
      (X : towerArrow k u.length
          (stateTower ls base ν (configPieces u ls base ν W) (bumpShift q Q'.1)) (hS _) ⟶
        towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) (bumpShift q Q.1))
          (hS _)) (G : towerArrow k m _ (hb (bumpShift q Q'.1)) ⟶
        towerArrow k m _ (hb (bumpShift q Q.1))),
      IsLevelDot Q'.1 (junctionPlace u ls base ν (decide (Q'.1 = j + 1)) Q' a) g ∧
      IsIso G ∧ IsLift (2 * j) G X ∧ EqUpToUnit k f (g ≫ X) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨hend, hne⟩ := isEnd_layerSegments hρ
  have hst := hW.isState
  have hside : ∀ R, ρ.tail = R ∨ ρ.head = R → R.1 = j ∨ R.1 = j + 1 := fun R hR => by
    rcases (hend R).1 hR with ⟨e, -⟩ | ⟨e, -⟩
    exacts [Or.inl e, Or.inr e]
  have hQ₁ := hside Q (by rcases hQQ with ⟨e, -⟩ | ⟨-, e⟩ <;> simp [e])
  have hQe : ρ.tail = Q' ∨ ρ.head = Q' := by rcases hQQ with ⟨-, e⟩ | ⟨e, -⟩ <;> simp [e]
  have hQ₂ := hside Q' hQe
  -- the slide along the segment
  have he : ∀ s < segmentCount ls[j], (((layerSegments ls[j] j)[s]?).elim [] fun ρ =>
      parallelStrands (ν (j, s)) ρ.strand).length = ν (j, s) := fun s hs =>
    length_layerParallels (μ := ν) (segmentCount_eq ls[j] j ▸ hs)
  obtain ⟨e, hd⟩ : ∃ e, SlidesPlaces
      (wordComplex k ((bottomSlots ls[j]).map fun s => ν (j, s)).sum (layerWord ν ls[j] j))
      (Sum.swap (junctionPlace u ls base ν (decide (Q.1 = j)) Q a))
      (Sum.swap (junctionPlace u ls base ν (decide (Q'.1 = j)) Q' a)) e := by
    have h := slidesPlaces_segment (k := k) (ν := fun s => ν (j, s)) he hρ ha
    rw [endPlace_eq (μ := ν) (base := base) hp hl hρ (Or.inl rfl),
      endPlace_eq (μ := ν) (base := base) hp hl hρ (Or.inr rfl)] at h
    rcases hQQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨_, h⟩, ⟨_, h.symm⟩]
  -- the straight point
  have hlev := hW Q'.1 (by omega)
  have hP : Q'.2 < (levelWord u ls Q'.1).length := by
    rcases (hend Q').1 hQe with ⟨e₁, h₁⟩ | ⟨e₁, h₁⟩
    · have := (List.getElem?_eq_some_iff.1 (getElem?_bottomStrand hρ h₁)).1
      rwa [e₁, (levelWord_eq hp).1 j _ hl]
    · have := (List.getElem?_eq_some_iff.1 (getElem?_topStrand hρ h₁)).1
      simpa [e₁, levelWord, hl] using this
  obtain ⟨x, A, B, hx, hA, hB, -, hw⟩ := hlev.getElem hP
  obtain rfl : A = B := by
    rw [hQ'] at hw
    obtain ⟨-, w', -⟩ := hw
    revert w'
    cases x.2 <;> simp [wordAfter, eq_comm]
  have haA : a < A := by
    rcases (hend Q').1 hQe with ⟨e₁, h₁⟩ | ⟨e₁, h₁⟩
    · obtain rfl : ν (j, t) = A := by
        simpa [e₁, aboveMultiplicities, hl, h₁] using hB
      exact ha
    · obtain rfl : ν (j, t) = A := by
        simpa [e₁, belowMultiplicities, hl, h₁] using hA
      exact ha
  have hs : SlidesPlaces
      (wordComplex k (sideBottoms (configPieces u ls base ν W Q'.1)).sum
        (sideWord (configPieces u ls base ν W Q'.1)))
      (junctionPlace u ls base ν (decide (Q'.1 = j)) Q' a)
      (junctionPlace u ls base ν (decide (Q'.1 = j + 1)) Q' a) 0 := by
    have h := slidesPlaces_straightPoint (k := k) hW (Q := Q') (A := A) (by omega) hA hQ' haA
    rcases hQ₂ with e₂ | e₂
    · rw [decide_eq_true e₂, decide_eq_false (show Q'.1 ≠ j + 1 by omega)]
      exact h.symm
    · rw [decide_eq_false (show Q'.1 ≠ j by omega), decide_eq_true e₂]
      exact h
  obtain ⟨z, z', hz, hz', -⟩ := hs.exists_stageDot (h := 0) (q := 0)
    (hw := (fits_sideWord (hst.fits _ (by omega))).2)
  obtain ⟨g, hgi⟩ := exists_isLevelDot (k := k) (hS := hS q) (hS' := hS (bumpShift q Q'.1))
    hst hbase (by omega) z
  obtain ⟨g₂, hgo⟩ := exists_isLevelDot (k := k) (hS := hS q) (hS' := hS (bumpShift q Q'.1))
    hst hbase (by omega) z'
  rw [hz] at hgi
  rw [hz'] at hgo
  obtain rfl : g = g₂ := by simpa using hgi.eq_smul_junction hs hgo
  have hu : IsUnit ((-1 : k) ^ e) := (isUnit_one.neg).pow e
  have hsb : (sideBottoms (configPieces u ls base ν W j)).sum = m :=
    (sum_sideBottoms_config hW hj).trans hm
  obtain ⟨st, -, hstep, hlift⟩ := exists_isLevelStep (k := k) (q := q) (hS q) hst hbase hl
    (hS _) (hS _)
  obtain ⟨G, hG, hlift⟩ : ∃ G : towerArrow k m _ (hb (bumpShift q j)) ⟶
      towerArrow k m _ (hb (bumpShift q (j + 1))), IsIso G ∧ IsLift (2 * j) G st :=
    hlift (hb (bumpShift q j)) (hb (bumpShift q (j + 1))) hsb
  obtain ⟨pre, post, hpre, hpost, eS, eS', hlp, -⟩ := id hlift
  clear hlev hP
  obtain ⟨j₁, P₁⟩ := Q
  obtain ⟨j₂, P₂⟩ := Q'
  simp only at *
  rcases hQ₁ with e₁ | e₁ <;> rcases hQ₂ with e₂ | e₂ <;> replace e₁ := e₁.symm <;>
    replace e₂ := e₂.symm <;> subst e₁ e₂ <;>
    simp only [junctionPlace, decide_true, decide_false, if_true, Nat.succ_ne_self,
      Bool.false_eq_true, if_false, Sum.swap_inl, Sum.swap_inr,
      show ∀ i : ℕ, (i = i + 1) = False from fun i => eq_false (by omega)] at hd hf hgi hgo ⊢
  · refine ⟨g, 𝟙 _, 𝟙 _, hgo, inferInstance, hlp ▸ IsLift.id_lift eS hpre hpost, hu.unit, ?_⟩
    rw [Category.comp_id]
    exact IsLevelDot.eq_smul_turn_below (hS q) hst hbase hl hd hf hgi
  · have := hG
    have : IsIso st := hlift.isIso
    obtain ⟨X, hX⟩ := exists_isLift (hS := hS (bumpShift q (j + 1))) (hS' := hS (bumpShift q j))
      (inv G) eS' eS hpre hpost
    rw [hlp] at hX
    obtain rfl : X = inv st := by
      refine IsIso.eq_inv_of_hom_inv_id ?_
      have h₁ := hlift.comp hX
      rw [IsIso.hom_inv_id] at h₁
      exact h₁.eq (hlp ▸ IsLift.id_lift eS hpre hpost)
    refine ⟨g, inv st, inv G, hgo, inferInstance, hX, hu.unit, ?_⟩
    rw [IsUnit.unit_spec, ← Linear.smul_comp, IsIso.eq_comp_inv]
    exact hstep hd hf hgi
  · refine ⟨g, st, G, hgo, hG, hlift, hu.unit, ?_⟩
    have e' := hstep hd.symm hgi hf
    rw [IsUnit.unit_spec, e', smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · refine ⟨g, 𝟙 _, 𝟙 _, hgo, inferInstance, hlp ▸ IsLift.id_lift eS' hpre hpost, hu.unit, ?_⟩
    rw [Category.comp_id]
    exact IsLevelDot.eq_smul_turn_above (hS q) hst hbase hl hd hf hgi

variable {j t : ℕ} {σ : Segment r} {l : TangleLayer r}
  (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q q) (hl : ls[j]? = some l)
  (hword : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) (W' σ.tail ++ W' σ.head))
  (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
    (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2)

include h hl hword hfree

/-- **A slide is an isomorphism** of its window, whatever the shifts. -/
theorem IsWindowChange.exists_lift_of_move {qa qb : ℕ → ℤ}
    (hout : ∀ i, i ≠ j → i ≠ j + 1 → qa i = qb i) (hsum : qa j + qa (j + 1) = qb j + qb (j + 1))
    (hm : (belowMultiplicities u ls base ν j).sum = m)
    (hb : towerAfter m (configBlock u ls base ν W qa l j) = c)
    (hb' : towerAfter m (configBlock u ls base ν' W' qb l j) = c)
    {h₁ : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) qa) = b}
    {h₂ : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W') qb) = b}
    {F : towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) qa) h₁ ⟶
      towerArrow k u.length (stateTower ls base ν' (configPieces u ls base ν' W') qb) h₂}
    (hF : IsStageMove (2 * j) _ _ h₁ h₂ F) :
    ∃ G : towerArrow k m _ hb ⟶ towerArrow k m _ hb', IsIso G ∧ IsLift (2 * j) G F := by
  have h' : IsWindowChange u ls base (j, t) σ ν ν' W W' qa qb :=
    ⟨h.config, h.config', h.segment, h.words_eq, h.mult_eq, hout⟩
  obtain ⟨G, hG, hlift⟩ := hF.exists_configLift h' hbase hl hm hb hb'
  obtain ⟨i⟩ := nonempty_iso_slideBlock hp h' hl (k := k) hm hb hb' hword hsum
  exact ⟨G, (hasFreeHom_slide hp h' hl hm hb hb' hword hsum hfree).1.isIso_of_ne_zero i hG, hlift⟩

/-- **A dot inside the window passes a slide up to a unit.** -/
theorem IsWindowChange.eqUpToUnit_slide_levelDot {t₀ a : ℕ} {ρ : Segment r}
    (hρ : (layerSegments l j)[t₀]? = some ρ) (hν : ν' (j, t₀) = ν (j, t₀)) (ha : a < ν (j, t₀))
    {Q Q' : ℕ × ℕ} (hQQ : ρ.tail = Q ∧ ρ.head = Q' ∨ ρ.tail = Q' ∧ ρ.head = Q)
    (hQ' : W Q' = []) (hQ'' : W' Q' = []) {q₁ : ℕ → ℤ} (e₁ : q₁ = bumpShift q Q.1)
    (hS : ∀ q', towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q') = b)
    (hS' : ∀ q', towerAfter u.length
      (stateTower ls base ν' (configPieces u ls base ν' W') q') = b)
    {f : towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) q) (hS q) ⟶
      towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) q₁) (hS q₁)}
    {f' : towerArrow k u.length (stateTower ls base ν' (configPieces u ls base ν' W') q) (hS' q) ⟶
      towerArrow k u.length (stateTower ls base ν' (configPieces u ls base ν' W') q₁) (hS' q₁)}
    (hf : IsPointDot (2 * Q.1) (junctionPlace u ls base ν (decide (Q.1 = j)) Q a) f)
    (hf' : IsPointDot (2 * Q.1) (junctionPlace u ls base ν' (decide (Q.1 = j)) Q a) f')
    {F : towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) q) (hS q) ⟶
      towerArrow k u.length (stateTower ls base ν' (configPieces u ls base ν' W') q) (hS' q)}
    {F' : towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) q₁) (hS q₁) ⟶
      towerArrow k u.length (stateTower ls base ν' (configPieces u ls base ν' W') q₁) (hS' q₁)}
    (hF : IsStageMove (2 * j) _ _ (hS q) (hS' q) F)
    (hF' : IsStageMove (2 * j) _ _ (hS q₁) (hS' q₁) F') :
    EqUpToUnit k (f ≫ F') (F ≫ f') := by
  subst e₁
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hl
  have hside : ∀ R, ρ.tail = R ∨ ρ.head = R → R.1 = j ∨ R.1 = j + 1 := fun R hR => by
    rcases ((isEnd_layerSegments hρ).1 R).1 hR with ⟨e, -⟩ | ⟨e, -⟩
    exacts [Or.inl e, Or.inr e]
  have hQ₁ := hside Q (by rcases hQQ with ⟨e, -⟩ | ⟨-, e⟩ <;> simp [e])
  have hQ₂ := hside Q' (by rcases hQQ with ⟨-, e⟩ | ⟨e, -⟩ <;> simp [e])
  -- the windows of both configurations
  set m₀ := (belowMultiplicities u ls base ν j).sum with hm
  set c₀ := (aboveMultiplicities u ls base ν (j + 1)).sum with hc
  have hblocks : ∀ q', towerAfter m₀ (configBlock u ls base ν W q' l j) = c₀ ∧
      towerAfter m₀ (configBlock u ls base ν' W' q' l j) = c₀ := fun q' => by
    obtain ⟨-, -, -, -, -, -, hcb, hcb'⟩ := (⟨h.config, h.config', h.segment, h.words_eq,
      h.mult_eq, fun _ _ _ => rfl⟩ :
      IsWindowChange u ls base (j, t) σ ν ν' W W' q' q').exists_window hbase hl
    exact ⟨hcb, hcb'⟩
  have hb := fun q' => (hblocks q').1
  have hb' := fun q' => (hblocks q').2
  have hm' : (belowMultiplicities u ls base ν' j).sum = m₀ := by rw [hm, h.outside_eq.1]
  have eqdot : ∀ {ν₀ : ℕ × ℕ → ℕ} {W₀ : ℕ × ℕ → List PlanarPiece}
      (hW₀ : IsConfig u ls base ν₀ W₀) (i x) {h₁ h₂}
      {d : towerArrow k u.length (stateTower ls base ν₀ (configPieces u ls base ν₀ W₀) q) h₁ ⟶
        towerArrow k u.length (stateTower ls base ν₀ (configPieces u ls base ν₀ W₀) (bumpShift q i))
          (h₂ : towerAfter u.length _ = b)}, i ≤ ls.length → IsPointDot (2 * i) x d →
      (∃ y : Fin (sideBottoms (configPieces u ls base ν₀ W₀ i)).sum ⊕
        Fin (sideTops (configPieces u ls base ν₀ W₀ i)).sum, Sum.map Fin.val Fin.val y = x) →
      IsLevelDot i x d := by
    intro ν₀ W₀ hW₀ i x h₁ h₂ d hi hd hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨d₀, hd₀⟩ := exists_isLevelDot (k := k) (hS := h₁) (hS' := h₂) hW₀.isState hbase hi y
    rwa [hd.eq hd₀.isPointDot]
  have room : ∀ {ν₀ : ℕ × ℕ → ℕ} {W₀ : ℕ × ℕ → List PlanarPiece},
      IsConfig u ls base ν₀ W₀ → a < ν₀ (j, t₀) →
      ∃ y : Fin (sideBottoms (configPieces u ls base ν₀ W₀ Q.1)).sum ⊕
        Fin (sideTops (configPieces u ls base ν₀ W₀ Q.1)).sum,
        Sum.map Fin.val Fin.val y = junctionPlace u ls base ν₀ (decide (Q.1 = j)) Q a := by
    intro ν₀ W₀ hW₀ ha₀
    have he : ∀ s < segmentCount l, (((layerSegments l j)[s]?).elim [] fun ρ =>
        parallelStrands (ν₀ (j, s)) ρ.strand).length = ν₀ (j, s) := fun s hs =>
      length_layerParallels (μ := ν₀) (segmentCount_eq l j ▸ hs)
    have hQe : ρ.tail = Q ∨ ρ.head = Q := by rcases hQQ with ⟨e, -⟩ | ⟨-, e⟩ <;> simp [e]
    obtain ⟨eA, eB⟩ := exists_junctionPlace (u := u) (base := base) (μ := ν₀) hl hρ hQe ha₀
    rcases hQ₁ with e | e
    · obtain ⟨i, y, hi, rfl, hy⟩ := eA e
      exact ⟨.inr ⟨_, (sum_take_add_lt hy).trans_eq
          (by rw [hW₀.isState.tops_eq _ (by omega), e])⟩, by rw [decide_eq_true e, hi]; rfl⟩
    · obtain ⟨i, y, hi, rfl, hy⟩ := eB e
      exact ⟨.inl ⟨_, (sum_take_add_lt hy).trans_eq
          (by rw [hW₀.isState.bottoms_eq _ (by omega), e])⟩,
        by rw [decide_eq_false (show Q.1 ≠ j by omega), hi]; rfl⟩
  have hf₁ := eqdot h.config _ _ (by omega) hf (room h.config ha)
  have hf₂ := eqdot h.config' _ _ (by omega) hf' (room h.config' (hν.symm ▸ ha))
  obtain ⟨g, X, GX, hg, hGX, hX, hfg⟩ :=
    exists_outerDot hp hbase h.config hl hρ ha hQQ hQ' rfl hb hS hf₁
  obtain ⟨g', X', GX', hg', hGX', hX', hfg'⟩ :=
    exists_outerDot hp hbase h.config' hl hρ (hν.symm ▸ ha) hQQ hQ'' hm' hb' hS' hf₂
  -- a family of slides that passes the dots outside
  obtain ⟨G, hG, hFl⟩ := h.exists_lift_of_move hp hbase hl hword hfree (fun _ _ _ => rfl) rfl rfl
    (hb q) (hb' q) hF
  have hfr := fun qa qb (hout : ∀ i, i ≠ j → i ≠ j + 1 → qa i = qb i)
      (hsum : qa j + qa (j + 1) = qb j + qb (j + 1)) =>
    (hasFreeHom_slide (k := k) hp (⟨h.config, h.config', h.segment, h.words_eq, h.mult_eq, hout⟩ :
      IsWindowChange u ls base (j, t) σ ν ν' W W' qa qb) hl rfl (hb qa) (hb' qb) hword hsum
      hfree).1
  obtain ⟨φ, hφ, -, hdot⟩ := exists_configMoves (k := k) (ι := ℕ → ℤ) (Q := id) (Q' := id)
    (ε := 0) (ε' := 0) (s := (j, t)) hbase hl
    (fun q' => ⟨h.config, h.config', h.segment, h.words_eq, h.mult_eq, fun _ _ _ => rfl⟩)
    (fun q' => (add_zero _).symm) (fun q' => (add_zero _).symm) hS hS' rfl hb hb'
    ((hfr q q (fun _ _ _ => rfl) rfl).ne_zero_of_isIso hG)
  obtain ⟨G₁, hG₁, hφ₁⟩ := h.exists_lift_of_move hp hbase hl hword hfree (fun _ _ _ => rfl) rfl
    rfl (hb q) (hb' q) (hφ q)
  have hFφ : EqUpToUnit k F (φ q) := hFl.eqUpToUnit hφ₁
    ((hfr q q (fun _ _ _ => rfl) rfl).eqUpToUnit
      ((hfr q q (fun _ _ _ => rfl) rfl).ne_zero_of_isIso hG)
      ((hfr q q (fun _ _ _ => rfl) rfl).ne_zero_of_isIso hG₁))
  obtain ⟨G₂, hG₂, hF'₂⟩ := h.exists_lift_of_move hp hbase hl hword hfree (fun _ _ _ => rfl) rfl
    rfl (hb (bumpShift q Q.1)) (hb' _) hF'
  obtain ⟨G₃, hG₃, hφ₃⟩ := h.exists_lift_of_move hp hbase hl hword hfree (fun _ _ _ => rfl) rfl
    rfl (hb (bumpShift q Q'.1)) (hb' _) (hφ _)
  have hout : ∀ i, i ≠ j → i ≠ j + 1 → bumpShift q Q'.1 i = bumpShift q Q.1 i := fun i hi hi' => by
    simp [bumpShift, show i ≠ Q'.1 by omega, show i ≠ Q.1 by omega]
  have hsum : bumpShift q Q'.1 j + bumpShift q Q'.1 (j + 1) =
      bumpShift q Q.1 j + bumpShift q Q.1 (j + 1) := by
    rcases hQ₁ with e | e <;> rcases hQ₂ with e' | e' <;> simp [bumpShift, e, e'] <;> ring
  have hfr' := hfr _ _ hout hsum
  have hXF : EqUpToUnit k (X ≫ F') (φ (bumpShift q Q'.1) ≫ X') :=
    (hX.comp hF'₂).eqUpToUnit (hφ₃.comp hX')
      (hfr'.eqUpToUnit (hfr'.ne_zero_of_isIso (IsIso.comp_isIso' hGX hG₂))
        (hfr'.ne_zero_of_isIso (IsIso.comp_isIso' hG₃ hGX')))
  have hplace := h.junctionPlace_outside hQ₂ a
  have hgd : g ≫ φ (bumpShift q Q'.1) = φ q ≫ g' := by
    refine hdot q _ (2 * Q'.1) _ (by simp; omega) (fun e => ?_) (fun e => ?_) g g' hg.isPointDot
      (by rw [hplace]; exact hg'.isPointDot)
    · simp only at e
      simp [junctionPlace, show Q'.1 ≠ j + 1 by omega]
    · simp only at e
      simp [junctionPlace, show Q'.1 = j + 1 by omega]
  have h₁ := (hfg.comp_right F').trans (.of_eq (Category.assoc g X F'))
  have h₂ := (hXF.comp_left g).trans (.of_eq (by rw [← Category.assoc, hgd, Category.assoc]))
  exact h₁.trans (h₂.trans ((hFφ.symm.comp (EqUpToUnit.refl (g' ≫ X'))).trans
    (hfg'.symm.comp_left F)))

end FoamCat

end

/-
Maps between regions of towers that are spanned by one.
-/
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms
import Canon.Lemmas.FoamCategories.Kirby.SpanningHoms

/-!
# Spanned maps between regions

Two words form a spanned pair of degree `δ` when, for all shifts that fit their crossings and
differ by `δ` in the quantum degree, the classes of maps between their moved brackets are
multiples of one class, not asked to be different from zero.  Spanned pairs pass along isotopy
moves and stay spanned below and above crossings; for planar words it is enough that the disks
without dots have at most the degree `δ + 1`.

## Main definitions

* `FoamCat.HasSpannedHom`, `FoamCat.IsSpannedPair`: maps in one degree spanned by one.

## Main results

* `FoamCat.isSpannedPair_of_smoothing`: planar forms.
* `FoamCat.IsSpannedPair.of_move`, `FoamCat.IsSpannedPair.append_crossings`,
  `FoamCat.IsSpannedPair.prepend_crossings`: the rules.
* `FoamCat.hasSpannedHom_stages`: maps between regions.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n : ℕ}

/-- The classes of maps are multiples of one class. -/
def HasSpannedHom {N : ℕ} (X Y : TangleKom k N) : Prop :=
  ∃ D : toHtpy.obj X.1 ⟶ toHtpy.obj Y.1, ∀ f, ∃ s : k, f = s • D

/-- Spanned classes pass along isomorphisms. -/
theorem HasSpannedHom.of_iso {N : ℕ} {X Y X' Y' : TangleKom k N} (h : HasSpannedHom X Y)
    (i : toHtpy.obj X'.1 ≅ toHtpy.obj X.1) (j : toHtpy.obj Y'.1 ≅ toHtpy.obj Y.1) :
    HasSpannedHom X' Y' := by
  obtain ⟨D, hs⟩ := h
  refine ⟨i.hom ≫ D ≫ j.inv, fun f => ?_⟩
  obtain ⟨s, hs⟩ := hs (i.inv ≫ f ≫ j.hom)
  refine ⟨s, ?_⟩
  calc f = i.hom ≫ (i.inv ≫ f ≫ j.hom) ≫ j.inv := by simp
    _ = s • (i.hom ≫ D ≫ j.inv) := by
      rw [hs, Linear.smul_comp, Linear.comp_smul]

variable (k) in
/-- The classes of maps between the brackets, moved by any shifts that fit the crossings and
differ by the degree `δ`, are multiples of one. -/
def IsSpannedPair (δ : ℤ) (n : ℕ) (w w' : List PlanarPiece) : Prop :=
  ∀ (c : ℕ) (hc : wordAfter n w = c) (hc' : wordAfter n w' = c) (H H' Q Q' : ℤ),
    2 * H + wordCrossings w = 2 * H' + wordCrossings w' → Q - Q' - (H - H') = δ →
      HasSpannedHom ((castTop hc (wordComplex k n w)).shift H Q)
        ((castTop hc' (wordComplex k n w')).shift H' Q')

variable {δ : ℤ} {w w' w₁ w₁' v : List PlanarPiece}

/-- Spanned pairs pass along isotopy moves. -/
theorem IsSpannedPair.of_move (h : IsSpannedPair k δ n w w') (e : IsotopyMove n w₁ w)
    (e' : IsotopyMove n w₁' w') : IsSpannedPair k δ n w₁ w₁' := by
  intro c hc hc' H H' Q Q' hH hQ
  obtain ⟨d, hd, f⟩ := e.exists_isShiftEquiv (k := k)
  obtain ⟨d', hd', f'⟩ := e'.exists_isShiftEquiv (k := k)
  have hcw := e.wordAfter_eq.trans hc
  have hcw' := e'.wordAfter_eq.trans hc'
  obtain ⟨F⟩ := f.shifted hc hcw H Q
  obtain ⟨F'⟩ := f'.shifted hc' hcw' H' Q'
  exact (h c hcw hcw' (H + d) (H' + d') (Q + d) (Q' + d') (by omega) (by omega)).of_iso
    (HomotopyCategory.isoOfHomotopyEquiv F) (HomotopyCategory.isoOfHomotopyEquiv F')

/-- A spanning class stays one below an invertible complex. -/
theorem HasSpannedHom.stackAbove {a b c : ℕ} {P P' : TangleKom k (a + b)}
    (h : HasSpannedHom P P') (C : TangleKom k (b + c)) (C' : TangleKom k (c + b))
    (e : HomotopyEquiv (C'.stack C).1 (straightKom k b).1)
    (e' : HomotopyEquiv (C.stack C').1 (straightKom k c).1) :
    HasSpannedHom (C.stack P) (C.stack P') := by
  obtain ⟨D, hs⟩ := h
  obtain ⟨D, rfl⟩ := toHtpy.map_surjective D
  refine ⟨toHtpy.map (stackHom (𝟙 C.1) D), fun g => ?_⟩
  obtain ⟨f, hf', -⟩ := stackAbove_bijective C C' e e' g
  obtain ⟨s, hs⟩ := hs (toHtpy.map f)
  refine ⟨s, hf'.symm.trans ((map_stackHom_congr (g' := s • D) rfl ?_).trans ?_)⟩
  · rw [hs, Functor.map_smul]
  · rw [stackHom_smul_right, Functor.map_smul]

/-- A spanning class stays one above an invertible complex. -/
theorem HasSpannedHom.stackBelow {a b c : ℕ} {P P' : TangleKom k (b + c)}
    (h : HasSpannedHom P P') (C : TangleKom k (a + b)) (C' : TangleKom k (b + a))
    (e : HomotopyEquiv (C.stack C').1 (straightKom k b).1)
    (e' : HomotopyEquiv (C'.stack C).1 (straightKom k a).1) :
    HasSpannedHom (P.stack C) (P'.stack C) := by
  obtain ⟨D, hs⟩ := h
  obtain ⟨D, rfl⟩ := toHtpy.map_surjective D
  refine ⟨toHtpy.map (stackHom D (𝟙 C.1)), fun g => ?_⟩
  obtain ⟨f, hf', -⟩ := stackBelow_bijective C C' e e' g
  obtain ⟨s, hs⟩ := hs (toHtpy.map f)
  refine ⟨s, hf'.symm.trans ((map_stackHom_congr (f' := s • D) ?_ rfl).trans ?_)⟩
  · rw [hs, Functor.map_smul]
  · rw [stackHom_smul_left, Functor.map_smul]

/-- Spanned pairs stay spanned below crossings. -/
theorem IsSpannedPair.append_crossings (h : IsSpannedPair k δ n w w')
    (hv : IsCrossingWord (wordAfter n w) v) : IsSpannedPair k δ n (w ++ v) (w' ++ v) := by
  intro c hc hc' H H' Q Q' hH hQ
  obtain rfl : c = wordAfter n w := by rw [← hc, wordAfter_append, hv.wordAfter_eq]
  have hb : wordAfter n w' = wordAfter n w := by
    rwa [wordAfter_append, wordAfter_of_crossings _ v fun p hp => ?_] at hc'
    obtain ⟨i, o, -, e⟩ := hv p hp
    exact ⟨i, o, e⟩
  obtain ⟨F⟩ := nonempty_append_crossings (k := k) hv rfl hc H Q
  obtain ⟨F'⟩ := nonempty_append_crossings (k := k) hv hb hc' H' Q'
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_crossingWord (k := k) hv
  exact ((h _ rfl hb H H' Q Q' (by simp only [wordCrossings_append] at hH; omega) hQ).stackAbove
    (crossingWordKom hv) C' e₂ e₁).of_iso F F'

/-- Spanned pairs stay spanned above crossings. -/
theorem IsSpannedPair.prepend_crossings (h : IsSpannedPair k δ n w w') (hv : IsCrossingWord n v) :
    IsSpannedPair k δ n (v ++ w) (v ++ w') := by
  intro c hc hc' H H' Q Q' hH hQ
  have e : ∀ {u : List PlanarPiece}, wordAfter n (v ++ u) = c →
      wordAfter n u = c := fun hu => by
    rwa [wordAfter_append, hv.wordAfter_eq] at hu
  obtain ⟨F⟩ := nonempty_prepend_crossings (k := k) hv (e hc) hc H Q
  obtain ⟨F'⟩ := nonempty_prepend_crossings (k := k) hv (e hc') hc' H' Q'
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_crossingWord (k := k) hv
  exact ((h _ (e hc) (e hc') H H' Q Q' (by simp only [wordCrossings_append] at hH; omega)
    hQ).stackBelow (crossingWordKom hv) C' e₁ e₂).of_iso F F'

/-- **Planar forms**: words that move to planar words below the same crossings form a spanned
pair in every degree at least that of the bare disks of their smoothings less one. -/
theorem isSpannedPair_of_smoothing {b : ℕ} {u u' : List PlanarPiece}
    {D D' : TemperleyLiebB.Diagram n b} {l l' : ℕ} (hv : IsCrossingWord b v)
    (hm : WordMove n w (u ++ v)) (hm' : WordMove n w' (u' ++ v))
    (hu : HasSmoothing k n u D l) (hu' : HasSmoothing k n u' D' l')
    (h : ∀ O O' : Smoothing (n + b), O.toDiagram = D → O.loopCount = l → O'.toDiagram = D' →
      O'.loopCount = l' → (bareDisks O O').deg ≤ δ + 1) :
    IsSpannedPair k δ n w w' := by
  have hub := hu.wordAfter_eq
  refine (IsSpannedPair.append_crossings ?_ (hub ▸ hv)).of_move (.of_wordMove hm)
    (.of_wordMove hm')
  intro c hc hc' H H' Q Q' hH hQ
  obtain rfl : b = c := hub.symm.trans hc
  rw [hu.1, hu'.1] at hH
  obtain rfl : H = H' := by omega
  obtain ⟨O, hO, hl, F⟩ := hu.nonempty_shifted hc
  obtain ⟨O', hO', hl', F'⟩ := hu'.nonempty_shifted hc'
  obtain ⟨G, hG⟩ := exists_spanning_of_deg_le (ShiftedDotted.of k O Q)
    (ShiftedDotted.of k O' Q') (by
      have := h O O' hO hl hO' hl'
      simp only [ShiftedDotted.shift_of, ShiftedDotted.smoothing_of]
      omega)
  refine HasSpannedHom.of_iso ?_ (F H Q).some (F' H Q').some
  refine ⟨toHtpy.map (oneSummandHom H G), fun f => ?_⟩
  obtain ⟨φ, rfl⟩ := (map_oneSummandHom_bijective H).2 f
  obtain ⟨s, rfl⟩ := hG φ
  refine ⟨s, ?_⟩
  rw [← Functor.map_smul]
  exact congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun _ => rfl)

/-- **Maps between regions with a spanned pair of words**: the classes are multiples of one. -/
theorem hasSpannedHom_stages {S S' : List TowerStage} {c : ℕ}
    (hw : IsSpannedPair k δ n (stagesWord S) (stagesWord S'))
    (hb : towerAfter n S = c) (hb' : towerAfter n S' = c)
    (hh : 2 * stagesHShift S + wordCrossings (stagesWord S) =
      2 * stagesHShift S' + wordCrossings (stagesWord S'))
    (hq : stagesQShift S - stagesQShift S' - (stagesHShift S - stagesHShift S') = δ) :
    HasSpannedHom (castTop hb (towerComplex k n S)) (castTop hb' (towerComplex k n S')) := by
  obtain ⟨F⟩ := nonempty_stagesIso (k := k) n S hb ((wordAfter_stagesWord n S).trans hb)
  obtain ⟨F'⟩ := nonempty_stagesIso (k := k) n S' hb' ((wordAfter_stagesWord n S').trans hb')
  exact (hw c _ _ _ _ _ _ hh hq).of_iso (HomotopyCategory.isoOfHomotopyEquiv F)
    (HomotopyCategory.isoOfHomotopyEquiv F')

end FoamCat

end

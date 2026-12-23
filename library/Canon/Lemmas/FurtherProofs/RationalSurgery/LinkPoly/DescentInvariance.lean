/-
The value of an oriented link diagram computed by switching its crossings towards a descending
diagram: invariance under the Reidemeister moves, and the skein relation.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.CircleCard
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.ShadowInduction
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentMoves
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.MarkingIso

/-!
# Invariance of the value computed by switching crossings

For a unit `a` and elements `z`, `δ` of a commutative ring with `z δ = a - a⁻¹`, the value
`LinkPoly.Descent.homflyValue a z δ` of an oriented diagram, computed by switching crossings
towards a descending diagram and evaluating the smoothed diagrams by the same rule, is invariant
under relabellings and under the oriented Reidemeister moves of planar codes, is `1` on the round
circle, and satisfies the skein relation `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`.

The proof is an induction on the number of crossings, which carries the properties
`LinkPoly.Descent.InvariantUpTo`.  At each stage the value computed with a marking is shown not
to depend on the marking (`LinkPoly.Descent.descentValue_marking_indep`), by following the
reduction of a planar code by crossing changes and Reidemeister moves
(`Diagram.PD.IsPlanar.shadow_induction`); the invariance under the moves then follows from the
comparison of the values computed with suitable markings.

## Main statements

* `LinkPoly.Descent.invariantUpTo`: the properties of the value, for the planar codes with any
  number of crossings.
* `LinkPoly.Descent.homflyValue_eq_of_move`, `LinkPoly.Descent.homflyValue_unknot`,
  `LinkPoly.Descent.homflyValue_skein`: the value is invariant under relabellings and oriented
  Reidemeister moves, is `1` on the round circle, and satisfies the skein relation.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD FurtherProofs.RationalSurgery.Diagram.PD

variable {R : Type*} [CommRing R]

/-- The chosen marking is a marking. -/
theorem isMarking_chosenMarking (X : Σ D : PD, D.Orientation) : IsMarking X (chosenMarking X) :=
  Classical.epsilon_spec (exists_isMarking X)

section Marking

variable {a : Rˣ} {z δ : R} {n : ℕ}

/-- The value of a planar code with `n + 1` crossings computed with a marking does not depend
on the marking.  The proof follows the reduction of the code by crossing changes and Reidemeister
moves: a crossing change, a curl, a face with two sides and a triangle each preserve the
independence. -/
theorem descentValue_marking_indep (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (L : InvariantUpTo a z δ n)
    (D : PD) (hD : D.IsPlanar) (hn : D.numCrossings = n + 1) :
    ∀ (o : D.Orientation) (t t' : D.Dart → ℕ), IsMarking ⟨D, o⟩ t → IsMarking ⟨D, o⟩ t' →
      descentValue a z δ (homflyValue a z δ) ⟨D, o⟩ t =
        descentValue a z δ (homflyValue a z δ) ⟨D, o⟩ t' := by
  refine IsPlanar.shadow_induction (E := fun D => ∀ (o : D.Orientation) (t t' : D.Dart → ℕ),
    IsMarking ⟨D, o⟩ t → IsMarking ⟨D, o⟩ t' →
      descentValue a z δ (homflyValue a z δ) ⟨D, o⟩ t =
        descentValue a z δ (homflyValue a z δ) ⟨D, o⟩ t') (n := n + 1) ?_ ?_ ?_ ?_ D hD hn
    (Nat.succ_pos n)
  · -- a crossing change
    intro D c hD hn hE o t t' ht ht'
    have e1 := descentValue_skein L (X := ⟨D, o⟩) hD hn ht c
    have e2 := descentValue_skein L (X := ⟨D, o⟩) hD hn ht' c
    have e3 : descentValue a z δ (homflyValue a z δ) (switched ⟨D, o⟩ c) t =
        descentValue a z δ (homflyValue a z δ) (switched ⟨D, o⟩ c) t' :=
      hE (o.crossingChange c) t t' (isMarking_switched ht c) (isMarking_switched ht' c)
    rw [e1, e2, e3]
  · -- a curl
    intro D d hD hn hd o t t' ht ht'
    obtain ⟨D₀, he, hD₀⟩ := hD.exists_erases_curl hd
    obtain ⟨o₀, hc⟩ := he.exists_erasesCarrying o
    exact (descentValue_curl hδ L _ ⟨D₀, o₀⟩ ⟨D, o⟩ t d rfl hD₀ hD hn ht hd hc).trans
      (descentValue_curl hδ L _ ⟨D₀, o₀⟩ ⟨D, o⟩ t' d rfl hD₀ hD hn ht' hd hc).symm
  · -- a face with two sides
    intro D u v hD hn huv h₁ h₂ hov o t t' ht ht'
    obtain ⟨D₀, he, hD₀⟩ := hD.exists_erases_bigon huv h₁ h₂
    obtain ⟨o₀, hc⟩ := he.exists_erasesCarrying o
    exact (descentValue_bigon hδ L _ ⟨D₀, o₀⟩ ⟨D, o⟩ t u v rfl hD₀ hD hn ht huv h₁ h₂ hov hc).trans
      (descentValue_bigon hδ L _ ⟨D₀, o₀⟩ ⟨D, o⟩ t' u v rfl hD₀ hD hn ht' huv h₁ h₂ hov hc).symm
  · -- a triangle
    intro D u v w hD hn huv hvw huw h₁ h₂ h₃ hleg hE o t t' ht ht'
    obtain ⟨s, hs, es⟩ := descentValue_flip hδ L (X := ⟨D, o⟩) hD hn ht h₁ h₂ h₃ huv hvw huw hleg
    obtain ⟨s', hs', es'⟩ :=
      descentValue_flip hδ L (X := ⟨D, o⟩) hD hn ht' h₁ h₂ h₃ huv hvw huw hleg
    exact es.symm.trans ((hE _ s s' hs hs').trans es')

/-- Every marking of a planar code with `n + 1` crossings gives the value of the code. -/
theorem descentValue_eq_homflyValue (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (L : InvariantUpTo a z δ n)
    {X : Σ D : PD, D.Orientation} (hX : X.1.IsPlanar) (hn : X.1.numCrossings = n + 1)
    {t : X.1.Dart → ℕ} (ht : IsMarking X t) :
    descentValue a z δ (homflyValue a z δ) X t = homflyValue a z δ X := by
  rw [homflyValue_eq]
  exact descentValue_marking_indep hδ L X.1 hX hn X.2 t (chosenMarking X) ht
    (isMarking_chosenMarking X)

/-- The value computed with a marking is carried along a relabelling. -/
theorem descentValue_iso (L : InvariantUpTo a z δ n) :
    ∀ (k : ℕ) (X Y : Σ D : PD, D.Orientation) (e : X.1.Crossing ≃ Y.1.Crossing)
      (r : X.1.Crossing → ZMod 4) (h : X.1.IsIsoVia Y.1 e r) (t : X.1.Dart → ℕ),
      (badSet X t).card = k → X.1.IsPlanar → X.1.numCrossings = n + 1 → IsMarking X t →
      (∀ d, Y.2.out (h.dartEquiv d) = X.2.out d) →
      descentValue a z δ (homflyValue a z δ) Y (t ∘ h.dartEquiv.symm) =
        descentValue a z δ (homflyValue a z δ) X t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X Y e r h t hk hX hn ht hout
    have hY : Y.1.IsPlanar := h.isPlanar_iff.mp hX
    have hYn : Y.1.numCrossings = n + 1 := h.numCrossings_eq.symm.trans hn
    have ht' : IsMarking Y (t ∘ h.dartEquiv.symm) := IsMarking.of_isIsoVia h hout ht
    have hB : ∀ c, IsBad Y (t ∘ h.dartEquiv.symm) (e c) ↔ IsBad X t c :=
      isBad_of_isIsoVia h hout t
    by_cases hex : ∃ c, IsBad X t c
    · obtain ⟨c, hc⟩ := hex
      have e1 := descentValue_skein L hX hn ht c
      have e2 := descentValue_skein L hY hYn ht' (e c)
      have hsign : Y.1.sign Y.2 (e c) = X.1.sign X.2 c := by
        rw [← h.sign_mapOrientation X.2 c]
        refine sign_congr (funext fun d' => ?_) (e c)
        obtain ⟨d, rfl⟩ := h.dartEquiv.surjective d'
        rw [h.mapOrientation_out]
        exact hout d
      have hsm : homflyValue a z δ (smoothed X c) = homflyValue a z δ (smoothed Y (e c)) :=
        L.iso _ _ (IsPlanar.smoothed hX c) (numCrossings_smoothed hn c).le
          (isoCarrying_smoothed_of_isIsoVia h hout c)
      have e3 : descentValue a z δ (homflyValue a z δ) (switched Y (e c))
          (t ∘ h.dartEquiv.symm) =
          descentValue a z δ (homflyValue a z δ) (switched X c) t :=
        ih _ (hk ▸ card_badSet_switched hc) (switched X c) (switched Y (e c)) e r
          (h.crossingChange c) t rfl (isPlanar_switched hX c) hn (isMarking_switched ht c) hout
      rw [e1, e2, hsign, e3, hsm]
    · have hX0 : ∀ c, ¬ IsBad X t c := fun c hc => hex ⟨c, hc⟩
      have hY0 : ∀ c', ¬ IsBad Y (t ∘ h.dartEquiv.symm) c' := fun c' hc' => by
        obtain ⟨c, rfl⟩ := e.surjective c'
        exact hX0 c ((hB c).mp hc')
      rw [descentValue_of_forall_not_isBad a z δ _ X t hX0,
        descentValue_of_forall_not_isBad a z δ _ Y _ hY0, h.numComponents_eq]

end Marking

section Levels

variable {a : Rˣ} {z δ : R}

/-- The codes without crossings. -/
theorem invariantUpTo_zero : InvariantUpTo a z δ 0 where
  marking X _ hXn t _ := by
    have h0 : X.1.numCrossings = 0 := Nat.le_zero.mp hXn
    rw [descentValue_of_forall_not_isBad a z δ _ X t (fun c => (crossing_elim hXn c).elim),
      homflyValue_of_numCrossings_eq_zero a z δ X h0]
  skein X _ hXn c := (crossing_elim hXn c).elim
  iso X Y _ hXn hiso := by
    have h0 : X.1.numCrossings = 0 := Nat.le_zero.mp hXn
    have h0' : Y.1.numCrossings = 0 := hiso.iso.numCrossings_eq.symm.trans h0
    rw [homflyValue_of_numCrossings_eq_zero a z δ X h0,
      homflyValue_of_numCrossings_eq_zero a z δ Y h0', hiso.iso.numComponents_eq]
  curl X Y _ _ hYn d _ _ := (crossing_elim hYn d.1).elim
  bigon X Y _ _ hYn u _ _ _ _ _ _ := (crossing_elim hYn u.1).elim
  flip X _ hXn u _ _ _ _ _ _ _ _ _ := (crossing_elim hXn u.1).elim

/-- From the codes with at most `n` crossings to those with at most `n + 1`. -/
theorem invariantUpTo_succ (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {n : ℕ} (L : InvariantUpTo a z δ n) :
    InvariantUpTo a z δ (n + 1) where
  marking X hX hXn t ht := by
    rcases Nat.lt_or_ge X.1.numCrossings (n + 1) with h | h
    · exact L.marking X hX (Nat.lt_succ_iff.mp h) t ht
    · exact descentValue_eq_homflyValue hδ L hX (le_antisymm hXn h) ht
  skein X hX hXn c := by
    rcases Nat.lt_or_ge X.1.numCrossings (n + 1) with h | h
    · exact L.skein X hX (Nat.lt_succ_iff.mp h) c
    · have hn := le_antisymm hXn h
      have ht := isMarking_chosenMarking X
      rw [← descentValue_eq_homflyValue hδ L hX hn ht,
        ← descentValue_eq_homflyValue hδ L (X := switched X c) (isPlanar_switched hX c) hn
          (isMarking_switched ht c)]
      exact descentValue_skein L hX hn ht c
  iso X Y hX hXn hiso := by
    rcases Nat.lt_or_ge X.1.numCrossings (n + 1) with h | h
    · exact L.iso X Y hX (Nat.lt_succ_iff.mp h) hiso
    · have hn := le_antisymm hXn h
      obtain ⟨e, r, hvia, ho⟩ := hiso.exists_isIsoVia
      have hout : ∀ d, Y.2.out (hvia.dartEquiv d) = X.2.out d := fun d => by
        rw [ho, hvia.mapOrientation_out]
      have ht := isMarking_chosenMarking X
      rw [← descentValue_eq_homflyValue hδ L hX hn ht,
        ← descentValue_eq_homflyValue hδ L (X := Y) (hvia.isPlanar_iff.mp hX)
          (hvia.numCrossings_eq.symm.trans hn) (IsMarking.of_isIsoVia hvia hout ht)]
      exact (descentValue_iso L _ X Y e r hvia _ rfl hX hn ht hout).symm
  curl X Y hX hY hYn d hd he := by
    rcases Nat.lt_or_ge Y.1.numCrossings (n + 1) with h | h
    · exact L.curl X Y hX hY (Nat.lt_succ_iff.mp h) d hd he
    · have hn := le_antisymm hYn h
      have ht := isMarking_chosenMarking Y
      rw [← descentValue_eq_homflyValue hδ L hY hn ht]
      exact (descentValue_curl hδ L _ X Y _ d rfl hX hY hn ht hd he).symm
  bigon X Y hX hY hYn u v huv h₁ h₂ hov he := by
    rcases Nat.lt_or_ge Y.1.numCrossings (n + 1) with h | h
    · exact L.bigon X Y hX hY (Nat.lt_succ_iff.mp h) u v huv h₁ h₂ hov he
    · have hn := le_antisymm hYn h
      have ht := isMarking_chosenMarking Y
      rw [← descentValue_eq_homflyValue hδ L hY hn ht]
      exact (descentValue_bigon hδ L _ X Y _ u v rfl hX hY hn ht huv h₁ h₂ hov he).symm
  flip X hX hXn u v w h₁ h₂ h₃ huv hvw huw hleg := by
    rcases Nat.lt_or_ge X.1.numCrossings (n + 1) with h | h
    · exact L.flip X hX (Nat.lt_succ_iff.mp h) u v w h₁ h₂ h₃ huv hvw huw hleg
    · have hn := le_antisymm hXn h
      have ht := isMarking_chosenMarking X
      obtain ⟨s, hs, es⟩ := descentValue_flip hδ L hX hn ht h₁ h₂ h₃ huv hvw huw hleg
      rw [← descentValue_eq_homflyValue hδ L hX hn ht,
        ← descentValue_eq_homflyValue hδ L (X := flipped X h₁ h₂ h₃)
          ((isPlanar_flipTriangle_iff huv hvw huw h₁ h₂ h₃).mpr hX) hn hs]
      exact es.symm

/-- The properties of the value hold for the planar codes with any number of crossings. -/
theorem invariantUpTo (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) : ∀ n, InvariantUpTo a z δ n
  | 0 => invariantUpTo_zero
  | n + 1 => invariantUpTo_succ hδ (invariantUpTo hδ n)

/-- The value is the same on two planar codes that differ by a relabelling or by one oriented
Reidemeister move. -/
theorem homflyValue_eq_of_move (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (X Y : Σ D : PD, D.Orientation) (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar)
    (h : IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ ∃ τ, IsOrientedMove τ X Y) :
    homflyValue a z δ X = homflyValue a z δ Y := by
  rcases h with hiso | ⟨τ, hτ⟩
  · exact (invariantUpTo hδ _).iso X Y hX le_rfl hiso
  · rcases τ with ⟨ccw, fo⟩ | ⟨par, fp⟩ | ⟨tm, tb, mb⟩
    · obtain ⟨d, hd, -, -, he⟩ := hτ
      exact (invariantUpTo hδ _).curl X Y hX hY le_rfl d hd he
    · obtain ⟨u, v, huv, h₁, h₂, hu, hv, -, -, he⟩ := hτ.addsOrientedBigon
      exact (invariantUpTo hδ _).bigon X Y hX hY le_rfl u v huv h₁ h₂ (by rw [hu, hv]; simp) he
    · obtain ⟨u, v, w, huv, hvw, huw, h₁, h₂, h₃, hu, hw, -, -, -, hiso⟩ :=
        PD.flipsOrientedTriangle_iff.1 hτ
      have hleg : ¬ (X.1.isOver u = X.1.isOver v ∧ X.1.isOver v = X.1.isOver w) := by
        rintro ⟨e1, e2⟩
        rw [e1, e2, hw] at hu
        exact absurd hu (by simp)
      exact ((invariantUpTo hδ _).flip X hX le_rfl u v w h₁ h₂ h₃ huv hvw huw hleg).trans
        ((invariantUpTo hδ _).iso (flipped X h₁ h₂ h₃) Y
          ((isPlanar_flipTriangle_iff huv hvw huw h₁ h₂ h₃).mpr hX) le_rfl hiso)

/-- The value of the round circle, with either direction, is `1`. -/
theorem homflyValue_unknot (X : Σ D : PD, D.Orientation) (h0 : X.1.numCrossings = 0)
    (hl : X.1.loops = 1) : homflyValue a z δ X = 1 := by
  rw [homflyValue_of_numCrossings_eq_zero a z δ X h0,
    numComponents_of_numCrossings_eq_zero X.1 h0, hl, Nat.sub_self, pow_zero]

/-- The value satisfies the skein relation `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` on the skein triples
of planar codes. -/
theorem homflyValue_skein (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (Dp Dm D0 : Σ D : PD, D.Orientation) (hP : Dp.1.IsPlanar) (h : IsSkeinTriple Dp Dm D0) :
    (a : R) * homflyValue a z δ Dp - ((a⁻¹ : Rˣ) : R) * homflyValue a z δ Dm =
      z * homflyValue a z δ D0 := by
  obtain ⟨c, hsign, hM, o', hind, hZ⟩ := h
  have e := (invariantUpTo hδ _).skein Dp hP le_rfl c
  rw [hsign] at e
  have hsm : homflyValue a z δ D0 = homflyValue a z δ (smoothed Dp c) := by
    rw [hZ]
    refine (invariantUpTo hδ _).iso _ _ (hP.resolve c _) le_rfl
      (isoCarrying_of_eq rfl _ _ fun x i => ?_)
    exact ((isInduced_smoothed Dp c).1 (x, i)).trans (hind.1 (x, i)).symm
  rw [hsm, hM, e]
  exact coeff_skein_one a z _ _

end Levels

end Descent

end FurtherProofs.RationalSurgery.LinkPoly

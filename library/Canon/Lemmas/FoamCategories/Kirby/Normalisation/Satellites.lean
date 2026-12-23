/-
Satellite functors in every normalisation.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkIndependence
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Moves
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Twist
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloExistence
import Mathlib.CategoryTheory.EssentialImage

/-!
# Satellite functors in every normalisation

A satellite functor is zero between tuples of colours of different parities, and the writhe of a
cable sees only these.  Shifted straight strands put below its values, as many degrees as the
writhe tells, thus give a satellite functor in any other normalisation.

## Main results

* `FoamCat.LinearInEach.map_eq_zero`: no maps between colours of different parities.
* `FoamCat.isSatelliteFunctor_twist`: the change of the normalisation.
* `FoamCat.exists_isSatelliteFunctor_normalised`,
  `FoamCat.IsSatelliteFunctor.nonempty_iso_normalised`: **every framed tangle has one satellite
  functor** in every normalisation.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

open ShiftedDottedTL

section Parity

variable {k : Type} [CommRing k] {r : ℕ}

/-- The numbers of strands of a tuple of shifted tensor powers. -/
def strandNumbers (X : Fin r → ShiftedDottedTL k) (j : Fin r) : ℕ :=
  (X j).1.1.length

/-- They are the powers. -/
@[simp]
theorem strandNumbers_powerTuple (t : Fin r → ℤ) (m : Fin r → ℕ) :
    strandNumbers (powerTuple k t m) = m :=
  funext fun j => by
    simp [strandNumbers, DottedTL.obj, DottedTL.word, PresentedBicategory.homMk]

/-- A generator keeps the parities. -/
theorem odd_generator_iff {i : Fin r} {m m' : Fin r → ℕ} (g : DottedTLGen) {a b : ℕ}
    (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (ho : ∀ j, j ≠ i → m j = m' j)
    (j : Fin r) : Odd (m j) ↔ Odd (m' j) := by
  rcases eq_or_ne j i with rfl | hj
  · rw [← hn, ← hm]
    rcases g with ⟨⟩ | _ | _ <;> simp [DottedTLGen.dom, DottedTLGen.cod, Nat.odd_add, parity_simps]
  · rw [ho j hj]

/-- **A functor linear in each colour is zero between colours of different parities.** -/
theorem LinearInEach.map_eq_zero {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {Φ : (Fin r → ShiftedDottedTL k) ⥤ C} (hΦ : LinearInEach Φ) {X Y : Fin r → ShiftedDottedTL k}
    (f : X ⟶ Y) (h : ¬ ∀ j, Odd (strandNumbers X j) ↔ Odd (strandNumbers Y j)) : Φ.map f = 0 := by
  classical
  let α : ∀ Z, Φ.obj Z ⟶ Φ.obj Z := fun Z =>
    if ∀ j, Odd (strandNumbers X j) ↔ Odd (strandNumbers Z j) then 𝟙 _ else 0
  have key := natural_of_genAt hΦ hΦ α (fun hn hm hd ho => ?_) f
  · simpa [α, h] using key.symm
  · simp only [α, strandNumbers_powerTuple, odd_generator_iff _ hn hm fun j hj => (ho j hj).2]
    split_ifs <;> simp

end Parity

section Arrows

variable (k : Type) [CommRing k] (a b : ℕ)

/-- Complexes of tangles as complexes up to homotopy. -/
def arrowClass : ((⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩) ⥤ TangleHomotopyCategory k (a + b) where
  obj X := (tangleClass k (a + b)).obj (show TangleKom k (a + b) from X).1
  map f := f

instance : (arrowClass k a b).Full := ⟨fun f => ⟨f, rfl⟩⟩

instance : (arrowClass k a b).Faithful := ⟨id⟩

instance : (arrowClass k a b).Additive := ⟨rfl⟩

instance : (arrowClass k a b).Linear k := ⟨fun _ _ => rfl⟩

/-- Straight strands with the shifts `d` put below. -/
abbrev strandsBelow (d : ℤ × ℤ) : ((⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩) ⥤ ((⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩) :=
  precomp _ (strandsArrow k a d.1 d.2)

instance (d : ℤ × ℤ) : (strandsBelow k a b d).Additive := ⟨TangleBicat.whiskerLeft_add ..⟩

instance (d : ℤ × ℤ) : (strandsBelow k a b d).Linear k :=
  ⟨fun _ _ => TangleBicat.whiskerLeft_smul ..⟩

instance (d : ℤ × ℤ) : (strandsBelow k a b d).Full :=
  ⟨fun {X Y} => (bijective_strands_whiskerLeft d.1 d.2 X Y).2⟩

instance (d : ℤ × ℤ) : (strandsBelow k a b d).Faithful :=
  ⟨fun {X Y} _ _ h => (bijective_strands_whiskerLeft d.1 d.2 X Y).1 h⟩

end Arrows

section Satellite

/-- A map of arrows with straight strands put below, read through their isomorphisms with towers. -/
theorem strandsBelow_eq_headHom {k : Type} [CommRing k] {n b : ℕ} {d d' : ℤ × ℤ} (hd : d = d')
    {S S' S₁ S₁' : List TowerStage} (H : IsHeadShift d.1 d.2 S S₁)
    (H' : IsHeadShift d.1 d.2 S' S₁') (H'' : IsHeadShift d'.1 d'.2 S' S₁')
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b} {hS₁ : towerAfter n S₁ = b}
    {hS₁' : towerAfter n S₁' = b} {X Y : (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩}
    (ε : X ≅ towerArrow k n S hS) (ε' : Y ≅ towerArrow k n S' hS') (f : X ⟶ Y)
    (p : strandsArrow k n d.1 d.2 ≫ Y = strandsArrow k n d'.1 d'.2 ≫ Y) :
    (whiskerLeftIso (strandsArrow k n d.1 d.2) ε ≪≫ (headArrowIso H hS hS₁).symm).inv ≫
        (strandsArrow k n d.1 d.2 ◁ f ≫ eqToHom p) ≫
          (whiskerLeftIso (strandsArrow k n d'.1 d'.2) ε' ≪≫ (headArrowIso H'' hS' hS₁').symm).hom =
      headHom H H' (ε.inv ≫ f ≫ ε'.hom) := by
  subst hd
  simp [headHom_apply]

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {ν ν' : Option (ℤ → ℤ × ℤ)}

/-- The degrees between two normalisations for a tuple of colours. -/
def colourGap (ls : List (TangleLayer r)) (ν ν' : Option (ℤ → ℤ × ℤ))
    (X : Fin r → ShiftedDottedTL k) : ℤ × ℤ :=
  degreeGap ν ν' (cableWrithe ls (strandNumbers X))

/-- **Straight strands put below the values** of a satellite functor give one in another
normalisation. -/
theorem isSatelliteFunctor_twist
    {G : (Fin r → ShiftedDottedTL k) ⥤ ((⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩)}
    (h : IsSatelliteFunctor T (G ⋙ arrowClass k _ _) ν) {s : (Fin r → ShiftedDottedTL k) → ℤ × ℤ}
    (hs : s = colourGap T.layers ν ν')
    (hG : ∀ {X Y : Fin r → ShiftedDottedTL k} (f : X ⟶ Y), s X ≠ s Y → G.map f = 0) :
    IsSatelliteFunctor T (Functor.twist (strandsBelow k _ _) s hG ⋙ arrowClass k _ _) ν' := by
  subst hs
  obtain ⟨hl, M, hM, e, he⟩ := h
  have H : ∀ t m, IsHeadShift (colourGap (k := k) T.layers ν ν' (powerTuple k t m)).1
      (colourGap (k := k) T.layers ν ν' (powerTuple k t m)).2 (M.colourTower t m ν)
      (M.colourTower t m ν') := fun t m =>
    M.isHeadShift_colourTower ν ν' t (by rw [strandNumbers_powerTuple])
  have hM' := fun t m => (H t m).towerAfter_eq.trans (hM t m)
  let ε : ∀ t m, G.obj (powerTuple k t m) ≅ towerArrow k u.length (M.colourTower t m ν) (hM t m) :=
    fun t m => ⟨(e t m).hom, (e t m).inv, (e t m).hom_inv_id, (e t m).inv_hom_id⟩
  refine ⟨fun i X => ?_, M, hM', fun t m => (arrowClass k _ _).mapIso
    (whiskerLeftIso (strandsArrow k _ _ _) (ε t m) ≪≫
      (headArrowIso (H t m) (hM t m) (hM' t m)).symm), fun g t m i a b hn => ?_⟩
  · let L := Prod.sectR X (ShiftedDottedTL k) ⋙ colourInsert i
    have : (L ⋙ G).Additive := ⟨(hl i X).1.map_add⟩
    have : (L ⋙ G).Linear k := ⟨(hl i X).2.map_smul⟩
    let F := Functor.twist (strandsBelow k _ _) (colourGap T.layers ν ν') hG
    obtain ⟨h₁, h₂⟩ : (L ⋙ F).Additive ∧ (L ⋙ F).Linear k := Functor.twist_linear ..
    exact ⟨inferInstanceAs ((L ⋙ F) ⋙ arrowClass k _ _).Additive,
      inferInstanceAs (((L ⋙ F) ⋙ arrowClass k _ _).Linear k)⟩
  · have hw : cableWrithe T.layers m = cableWrithe T.layers (strandNumbers (powerTuple k t m)) := by
      rw [strandNumbers_powerTuple]
    have hw' : cableWrithe T.layers (Function.update m i (a + g.cod + b)) =
        cableWrithe T.layers (strandNumbers (powerTuple k t m)) := by
      rw [strandNumbers_powerTuple]
      exact (cableWrithe_congr _ (odd_generator_iff g hn (by simp) fun j hj => by simp [hj])).symm
    have hd : colourGap (k := k) T.layers ν ν' (powerTuple k t m) =
        colourGap T.layers ν ν' (powerTuple k (Function.update t i (t i - g.degree))
          (Function.update m i (a + g.cod + b))) :=
      congrArg (degreeGap ν ν') (hw'.symm.trans (by rw [strandNumbers_powerTuple]))
    obtain ⟨f, hf, e'⟩ := he g t m i a b hn
    refine ⟨_, hf.headHom hw hw', (Iso.inv_comp_eq _).1 ?_⟩
    refine (congrArg (fun φ => _ ≫ φ ≫ _) (dif_pos hd)).trans ?_
    refine (strandsBelow_eq_headHom hd (H t m) _ (H _ _) (ε t m) (ε _ _) (G.map _) _).trans
      (congrArg _ ((Iso.inv_comp_eq _).2 e'))

variable {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}

/-- Functors isomorphic to a satellite functor are satellite functors. -/
theorem IsSatelliteFunctor.of_iso (h : IsSatelliteFunctor T Φ ν) (α : Φ' ≅ Φ) :
    IsSatelliteFunctor T Φ' ν := by
  obtain ⟨hl, M, hM, e, he⟩ := h
  refine ⟨fun i X => ?_, M, hM, fun t m => α.app _ ≪≫ e t m, fun g t m i a b hn => ?_⟩
  · have := (hl i X).1
    have := (hl i X).2
    have β := Functor.isoWhiskerLeft (Prod.sectR X (ShiftedDottedTL k))
      (Functor.isoWhiskerLeft (colourInsert i) α.symm)
    have := Functor.additive_of_iso β
    exact ⟨this, Functor.linear_of_iso k β⟩
  · obtain ⟨f, hf, e'⟩ := he g t m i a b hn
    exact ⟨f, hf, by simp [e']⟩

/-- The values of a satellite functor are complexes of tangles. -/
theorem IsSatelliteFunctor.exists_arrows (h : IsSatelliteFunctor T Φ ν) (ν') :
    ∃ G : (Fin r → ShiftedDottedTL k) ⥤ ((⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩),
      Nonempty (G ⋙ arrowClass k _ _ ≅ Φ) ∧ ∀ {X Y : Fin r → ShiftedDottedTL k} (f : X ⟶ Y),
        colourGap T.layers ν ν' X ≠ colourGap T.layers ν ν' Y → G.map f = 0 := by
  obtain ⟨M, hM, e, -⟩ := h.2
  have hE : ∀ X, (arrowClass k u.length v.length).essImage (Φ.obj X) := fun X => by
    obtain ⟨t, m, rfl⟩ := exists_eq_powerTuple X
    exact ⟨towerArrow k u.length (M.colourTower t m ν) (hM t m), ⟨(e t m).symm⟩⟩
  have i := Functor.essImage.liftFunctorCompIso Φ (arrowClass k u.length v.length) hE
  exact ⟨_, ⟨i⟩, fun f hf => LinearInEach.map_eq_zero (h.of_iso i).1 f fun hp =>
    hf (congrArg (degreeGap ν ν') (cableWrithe_congr _ hp))⟩

/-- **Every framed tangle has a satellite functor in every normalisation.** -/
theorem exists_isSatelliteFunctor_normalised (k : Type) [Field k] [CharZero k]
    (T : FramedTangle r u v) (ν : Option (ℤ → ℤ × ℤ)) :
    ∃ Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length),
      IsSatelliteFunctor T Φ ν := by
  obtain ⟨Φ, hΦ⟩ := exists_isSatelliteFunctor k T
  obtain ⟨G, ⟨i⟩, hG⟩ := hΦ.exists_arrows ν
  exact ⟨_, isSatelliteFunctor_twist (hΦ.of_iso i) rfl hG⟩

/-- **Isotopic framed tangles have isomorphic satellite functors** in every normalisation. -/
theorem IsSatelliteFunctor.nonempty_iso_normalised [CharZero k] {T' : FramedTangle r u v}
    (h : T.IsFramedIsotopic T') (hΦ : IsSatelliteFunctor T Φ ν)
    (hΦ' : IsSatelliteFunctor T' Φ' ν) : Nonempty (Φ ≅ Φ') := by
  obtain ⟨G, ⟨i⟩, hG⟩ := hΦ.exists_arrows none
  obtain ⟨G', ⟨i'⟩, hG'⟩ := hΦ'.exists_arrows none
  have hs : colourGap (k := k) T'.layers ν none = colourGap T.layers ν none := funext fun X =>
    congrArg (degreeGap ν none) (FramedTangle.IsFramedIsotopic.crossingSum_eq _
      (fun _ _ => and_comm) h).symm
  rw [hs] at hG'
  obtain ⟨e⟩ := (isSatelliteFunctor_twist (hΦ.of_iso i) rfl hG).nonempty_iso h
    (isSatelliteFunctor_twist (hΦ'.of_iso i') hs.symm hG')
  obtain ⟨j⟩ := Functor.nonempty_iso_of_twist _ _ hG hG'
    (Functor.fullyFaithfulCancelRight (arrowClass k _ _) e)
  exact ⟨i.symm ≪≫ Functor.isoWhiskerRight j _ ≪≫ i'⟩

end Satellite

end FoamCat

end

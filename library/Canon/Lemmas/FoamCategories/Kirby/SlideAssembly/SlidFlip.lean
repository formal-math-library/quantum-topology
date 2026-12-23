/-
The maps of a slid cup do not see the direction of the component slid over.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedAnnuli
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidBottom

/-!
# A slid cup and the direction of the component slid over

In the diagram with the component slid over run the other way the towers at the band, the bands
and the saddles between them are the same, and a ring at the straight level, read through a cut of
the cables, is an annulus, so the same ring up to a unit.  A ring of the component beside the mark
next to a band, a ring of the component next to it, the saddle back and the saddles out factor
through those rings at the straight level.  So this composite is the same in both diagrams.

## Main results

* `FoamCat.IsBirthMovie.reverseComponent`: annuli of the other components.
* `FoamCat.TangleMarking.IsBandSite.bandSaddle_reverse`: the saddles between bands.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_levelCup_reverse`: rings at the straight level.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_slidTail`: the composite at the straight level.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_slidTail_reverse`: **it does not see the
  direction**.
* `FoamCat.TangleMarking.exists_slidTop_of_reverse`: **the top square of the slid cup from that
  square in the reversed diagrams**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

/-- **An annulus born on another component** is one in the diagram with `i` run the other way. -/
theorem IsBirthMovie.reverseComponent {M : TangleMarking T} {i c : Fin r} (hc : c ≠ i)
    {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} {a : ℕ}
    {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {hX' : towerAfter u.length ((M.reverseComponent i).colourTower t m) = v.length}
    {hY' : towerAfter u.length ((M.reverseComponent i).colourTower t' m') = v.length}
    {f : towerArrow k u.length _ hX ⟶ towerArrow k u.length _ hY}
    {g : towerArrow k u.length _ hX' ⟶ towerArrow k u.length _ hY'}
    (hf : IsBirthMovie M t t' m m' c a hX hY f)
    (hg : g = eqToHom (towerArrow_congr (TangleMarking.colourTower_reverseComponent i M t m) hX' hX)
      ≫ f ≫ eqToHom
        (towerArrow_congr (TangleMarking.colourTower_reverseComponent i M t' m').symm hY hY')) :
    IsBirthMovie (M.reverseComponent i) t t' m m' c a hX' hY' g := by
  obtain ⟨ha, ht, hm, h₀, hL, f', e₀, eL, hf', hff⟩ := hf
  refine ⟨ha, ht, hm, ?_⟩
  have eB : (M.reverseComponent i).birthTower t t' m m' c a = M.birthTower t t' m m' c a :=
    funext fun p => TangleMarking.birthTower_reverseComponent i M t m t' m' hc a p
  rw [TangleMarking.path_reverseComponent, if_neg hc, eB]
  have key : ∀ {S R : List TowerStage} {hS : towerAfter u.length S = v.length}
      {hR : towerAfter u.length R = v.length} (eS : S = M.colourTower t m)
      (eR : M.colourTower t' m' = R) {g : towerArrow k u.length S hS ⟶ towerArrow k u.length R hR},
      g = eqToHom (towerArrow_congr eS hS hX) ≫ f ≫ eqToHom (towerArrow_congr eR hY hR) →
        ∃ (a : towerObj k u.length S hS = towerObj k u.length _ h₀)
          (b : towerObj k u.length _ hL = towerObj k u.length R hR),
          g = eqToHom a ≫ f' ≫ eqToHom b := by
    rintro S R hS hR rfl rfl g rfl
    exact ⟨e₀, eL, ((Category.id_comp _).trans (Category.comp_id _)).trans hff⟩
  obtain ⟨a', b', hg'⟩ := key (TangleMarking.colourTower_reverseComponent i M t m)
    (TangleMarking.colourTower_reverseComponent i M t' m').symm hg
  exact ⟨h₀, hL, f', a', b', hf', hg'⟩

/-- An isomorphism between objects given by other names. -/
theorem exists_iso_eqToHom {C : Type*} [Category C] {X X' Y Y' : C} (a : X' = X) (b : Y = Y')
    (θ : X ≅ Y) : ∃ θ' : X' ≅ Y', θ'.hom = eqToHom a ≫ θ.hom ≫ eqToHom b :=
  ⟨eqToIso a ≪≫ θ ≪≫ eqToIso b, rfl⟩

/-- Maps through which two conjugate maps agree are conjugate. -/
theorem EqUpToUnit.of_conj {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {X X' Y Y' Z Z' W W' : C} (e : X' = X) (e' : Y' = Y) (E : Z' = Z) (E' : W' = W) (θ : X ≅ Z)
    (θ' : Y ≅ W) {f : X ⟶ Y} {f' : X' ⟶ Y'} {R : Z ⟶ W} {R' : Z' ⟶ W'}
    (low : EqUpToUnit k (f ≫ θ'.hom) (θ.hom ≫ R))
    (low' : EqUpToUnit k (f' ≫ eqToHom e' ≫ θ'.hom ≫ eqToHom E'.symm)
      ((eqToHom e ≫ θ.hom ≫ eqToHom E.symm) ≫ R'))
    (flip : EqUpToUnit k (f ≫ eqToHom e'.symm) (eqToHom e.symm ≫ f')) :
    EqUpToUnit k (R' ≫ eqToHom E') (eqToHom E ≫ R) := by
  subst e e' E E'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at low' flip ⊢
  have key := (low'.symm.trans ((flip.symm.comp_right θ'.hom).trans low)).comp_left θ.inv
  simpa using key

/-- Composites factoring alike through conjugate maps are conjugate. -/
theorem EqUpToUnit.of_tails {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {A A' Z Z' W W' V V' X X' Y Y' : C} (eA : A' = A) (eZ : Z' = Z) (eW : W' = W) (eV : V' = V)
    (eX : X' = X) (eY : Y' = Y) (θ : X ≅ Z) (θ' : Y ≅ W) (θr : X' ≅ Z') (θr' : Y' ≅ W')
    (hθ : θr.hom = eqToHom eX ≫ θ.hom ≫ eqToHom eZ.symm)
    (hθ' : θr'.hom = eqToHom eY ≫ θ'.hom ≫ eqToHom eW.symm) {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : f' = eqToHom eX ≫ f ≫ eqToHom eY.symm) {S : A ⟶ Z} {S' : A' ⟶ Z'}
    {P : A ⟶ V} {P' : A' ⟶ V'} {F : W ⟶ V} {F' : W' ⟶ V'}
    (hS : S' = eqToHom eA ≫ S ≫ eqToHom eZ.symm)
    (tail : EqUpToUnit k P (S ≫ (θ.inv ≫ f ≫ θ'.hom) ≫ F))
    (tail' : EqUpToUnit k P' (S' ≫ (θr.inv ≫ f' ≫ θr'.hom) ≫ F'))
    (low : EqUpToUnit k (F' ≫ eqToHom eV) (eqToHom eW ≫ F)) :
    EqUpToUnit k (P' ≫ eqToHom eV) (eqToHom eA ≫ P) := by
  subst eA eZ eW eV eX eY hS hf
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hθ hθ' tail' low ⊢
  obtain rfl : θr = θ := Iso.ext hθ
  obtain rfl : θr' = θ' := Iso.ext hθ'
  exact tail'.trans (((low.comp_left _).comp_left _).trans tail.symm)

/-- Conjugates compose. -/
theorem eqToHom_conj_trans {C : Type*} [Category C] {A A' B B' D D' : C} (eA : A' = A) (eB : B' = B)
    (eD : D' = D) {f : A ⟶ B} {f' : A' ⟶ B'} {g : B ⟶ D} {g' : B' ⟶ D'}
    (hf : f' = eqToHom eA ≫ f ≫ eqToHom eB.symm) (hg : g' = eqToHom eB ≫ g ≫ eqToHom eD.symm) :
    f' ≫ g' = eqToHom eA ≫ (f ≫ g) ≫ eqToHom eD.symm := by
  subst eA eB eD hf hg
  simp

/-- A square whose sides are conjugates, one of them up to a unit, gives the square. -/
theorem EqUpToUnit.of_square {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {A A' B B' A₁ A₁' B₁ B₁' Q Q' Z Z' D D' X X₁ : C} (eA : A' = A) (eB : B' = B) (eA₁ : A₁' = A₁)
    (eB₁ : B₁' = B₁) (eZ : Z' = Z) (eD : D' = D) {S : A₁ ⟶ D} {S' : A₁' ⟶ D'} {P : A ⟶ B}
    {P' : A' ⟶ B'} (hS : S' = eqToHom eA₁ ≫ S ≫ eqToHom eD.symm)
    (hP : P' = eqToHom eA ≫ P ≫ eqToHom eB.symm) {F : B ⟶ Q} {F' : B' ⟶ Q'} {G : Q ⟶ B₁}
    {G' : Q' ⟶ B₁'} {β : B₁ ⟶ D} {β' : B₁' ⟶ D'} {σ : B₁ ⟶ Z} {σ' : B₁' ⟶ Z'} {Y : Z ⟶ D}
    (hback : β = σ ≫ Y) (hback' : β' = eqToHom eB₁ ≫ β ≫ eqToHom eD.symm)
    (tail : EqUpToUnit k ((F' ≫ G' ≫ σ') ≫ eqToHom eZ) (eqToHom eB ≫ F ≫ G ≫ σ))
    (hσ : σ' = eqToHom eB₁ ≫ σ ≫ eqToHom eZ.symm)
    {η : X ⟶ A} {η' : X₁ ⟶ A₁} {f : X ⟶ X₁}
    (htop : EqUpToUnit k (f ≫ η' ≫ eqToHom eA₁.symm ≫ S')
      (η ≫ eqToHom eA.symm ≫ P' ≫ F' ≫ G' ≫ β')) :
    EqUpToUnit k (f ≫ η' ≫ S) (η ≫ P ≫ F ≫ G ≫ β) := by
  subst eA eB eA₁ eB₁ eZ eD hS hP hback' hσ hback
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at tail htop ⊢
  have key := (tail.comp_right Y).comp_left (η ≫ P)
  simp only [Category.assoc] at key
  exact htop.trans key

namespace TangleMarking.IsBandSite

variable {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r} {a₀ P₀ w : ℕ}

/-- The point beside the mark is the same. -/
theorem besidePlace_reverse (M : TangleMarking T) (i c : Fin r) (P₀ : ℕ) :
    (M.reverseComponent i).besidePlace c P₀ = M.besidePlace c P₀ := by
  simp [besidePlace, point_reverseComponent]

/-- The bands are the same. -/
theorem levelBand_reverse (M : TangleMarking T) (i c : Fin r) (P₀ N w j : ℕ) :
    (M.reverseComponent i).levelBand c P₀ N w j = M.levelBand c P₀ N w j := by
  simp [levelBand, bandStart, point_reverseComponent]

/-- The shifts of the ladder are the same. -/
theorem ladderShift_reverse (M : TangleMarking T) (i : Fin r) (t : Fin r → ℤ) :
    (M.reverseComponent i).ladderShift i t = M.ladderShift i t ∧
      (M.reverseComponent i).ladderShift' i t = M.ladderShift' i t := by
  have e : (M.reverseComponent i).ladderShift i t = M.ladderShift i t :=
    levelShift_reverseComponent i M _
  exact ⟨e, funext fun l => by simp [ladderShift', point_reverseComponent, e]⟩

/-- Places beside the mark are the same, those from the band are counted from the other side. -/
theorem ringPlace_reverse (M : TangleMarking T) (i c : Fin r) (P₀ j a b : ℕ) :
    (M.reverseComponent i).ringPlace c P₀ j a b =
      if c = i then j + a + b - M.ringPlace c P₀ j a b else M.ringPlace c P₀ j a b := by
  simp only [ringPlace, isMirrored, runsUp_reverseComponent]
  rw [point_reverseComponent]
  by_cases hc : c = i
  · subst hc
    simp only [if_true]
    by_cases hp : (M.point c).2 = P₀ <;>
      rcases Bool.eq_false_or_eq_true (M.runsUp (M.point c)) with e | e <;> simp [hp, e]
  · simp [hc]

variable (h : M.IsBandSite m i a₀ P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  {a' : ℕ} (hr : (M.reverseComponent i).IsBandSite m i a' P₀)
  (hwr : ((M.reverseComponent i).siteLevel m i)[(M.reverseComponent i).besidePlace i P₀]? = some w)
  {q q' : ℕ → ℤ}

/-- **The cables of bands are the same.** -/
theorem bandArrow_reverse (N j : ℕ) (g : ℤ) :
    hr.bandArrow hwr k q q' N j g = h.bandArrow hw k q q' N j g :=
  towerArrow_congr (by rw [siteTower_reverseComponent, levelBand_reverse]) _ _

/-- **So are the saddles between them.** -/
theorem bandSaddle_reverse {N N' : ℕ} (e : N = N') {j j' : ℕ} (hj : j ≤ N ∧ j ≤ w)
    (hj' : j' ≤ N ∧ j' ≤ w) {g g' : ℤ} (hg : g - g' = -(((j : ℤ) - j').natAbs : ℤ)) :
    hr.bandSaddle hwr k q q' e j j' g g' ≫
        eqToHom (h.bandArrow_reverse hw hr hwr N' j' g') =
      eqToHom (h.bandArrow_reverse hw hr hwr N j g) ≫ h.bandSaddle hw k q q' e j j' g g' := by
  subst e
  exact IsLift.eq_topClass_congr
    (by simp only [siteStrands, siteLevel_reverseComponent]) (by rw [point_reverseComponent])
    (by rw [siteOffset_reverseComponent, levelBand_reverse])
    (by rw [siteOffset_reverseComponent, levelBand_reverse])
    (by rw [siteTower_reverseComponent, levelBand_reverse])
    (by rw [siteTower_reverseComponent, levelBand_reverse])
    (hr.isLift_bandSaddle hwr (hr.isTopPair_levelBand hwr hj hj' hg))
    (h.isLift_bandSaddle hw (h.isTopPair_levelBand hw hj hj' hg))

variable {g₀ : ℤ}

/-- The saddles between levels, conjugated. -/
theorem bandSaddle_reverse' {N N' : ℕ} (e : N = N') {j j' : ℕ} (hj : j ≤ N ∧ j ≤ w)
    (hj' : j' ≤ N ∧ j' ≤ w) {g g' : ℤ} (hg : g - g' = -(((j : ℤ) - j').natAbs : ℤ)) :
    hr.bandSaddle hwr k q q' e j j' g g' =
      eqToHom (h.bandArrow_reverse hw hr hwr N j g) ≫ h.bandSaddle hw k q q' e j j' g g' ≫
        eqToHom (h.bandArrow_reverse hw hr hwr N' j' g').symm := by
  rw [← reassoc_of% (h.bandSaddle_reverse hw hr hwr e hj hj' hg)]
  simp

include h hw

/-- **The saddle back and the saddles out** are the saddles out and one map at the straight
level. -/
theorem exists_back_out {j n N n' : ℕ} (hj : j < w) {x y s z : ℤ} (hxy : x - y = 1)
    (hys : y - s = (j : ℤ) + 1) (hz : z - s = 2) (hn : n + 1 + j = n' + (j + 1))
    (hN : n' + (j + 1) = N + 0) :
    ∃ X : h.bandLevel hw k q q' g₀ 0 z N ⟶ h.bandLevel hw k q q' g₀ 0 s N,
      h.levelBack hw k q q' g₀ j (n := n') (m' := n + 1) hxy (by omega) ≫
          h.bandSaddle hw k q q' hN (j + 1) 0 (g₀ - y) (g₀ - s) =
        h.bandSaddle hw k q q' (hn.trans hN) j 0 (g₀ - x) (g₀ - z) ≫ X := by
  obtain ⟨c, hc⟩ := h.exists_bandSaddle_back hw (k := k) (q := q) (q' := q') hn hj
    (show j < n + 1 + j by omega) (g := g₀ - x) (g₁ := g₀ - y) (g₂ := g₀ - x + 2) (by omega) rfl
  refine ⟨(c : k) • (h.bandDotAt hw k q q' (N + 0) 0 (g₀ - z) (g₀ - s)
      (M.freeStrand i P₀ (n + 1 + j) w j) +
    h.bandDotAt hw k q q' (N + 0) 0 (g₀ - z) (g₀ - s)
      (M.besideStrand i P₀ (n + 1 + j) w j)), ?_⟩
  show h.bandSaddle hw k q q' hn j (j + 1) (g₀ - x) (g₀ - y) ≫ _ = _
  rw [← h.bandSaddle_comp hw (show n' + (j + 1) = n + 1 + j by omega)
      (show n + 1 + j = N + 0 by omega) (j := j + 1) (j' := j) (j'' := 0) ⟨by omega, hj⟩
      ⟨by omega, hj.le⟩ ⟨by omega, by omega⟩ (Or.inr ⟨by omega, by omega⟩) (g := g₀ - y)
      (g' := g₀ - x + 2) (g'' := g₀ - s) (by omega) (by omega), reassoc_of% hc]
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add]
  rw [h.bandDotAt_saddle hw _ (g' := g₀ - z) rfl (by omega),
    h.bandDotAt_saddle hw _ (g' := g₀ - z) rfl (by omega)]

/-- **Cuts of the cables are cuts in the reversed diagram.** -/
theorem isWindowIso_reverse {t : Fin r → ℤ} {mm : Fin r → ℕ} {n j : ℕ} {g : ℤ}
    {θ : M.colourArrow k t mm ⟶ h.bandArrow hw k q q' n j g}
    (e : (M.reverseComponent i).colourArrow k t mm = M.colourArrow k t mm)
    (E : h.bandArrow hw k q q' n j g = hr.bandArrow hwr k q q' n j g)
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ) :
    IsWindowIso (2 * ((M.reverseComponent i).point i).1) 1 3 (eqToHom e ≫ θ ≫ eqToHom E) := by
  rw [point_reverseComponent]
  exact hθ.conj_eqToHom (colourTower_reverseComponent i M t mm)
    (by rw [siteTower_reverseComponent, levelBand_reverse])
    ((M.reverseComponent i).towerAfter_colourTower t mm)
    ((hr.colour n).towerAfter_siteTower q q' g (hr.isSiteWord_levelBand hwr n j))

variable [CharZero k] {t : Fin r → ℤ} {s : ℤ} (hs : M.IsCutShift i t q q' (g₀ - s))

include hs

section Tail

variable {c : Fin r} (hc : M.point c = ((M.point i).1, M.besidePlace i P₀))
  (hci : c ≠ i) (hmc : m c = w) {m' : Fin r → ℕ} {a₁ w' : ℕ} (ew : w' = w + 2)
  (hm' : m' = Function.update m c w') (h' : M.IsBandSite m' i a₁ P₀)
  (hw' : (M.siteLevel m' i)[M.besidePlace i P₀]? = some w') {N n j : ℕ} {x : ℤ}
  (hN : n + j = N) (hj : j ≤ w) (hx : x - s = j)

omit [CharZero k] hr hwr
include hc hci hmc ew hm' hN hj hx

/-- **A ring beside the mark, a ring next to the band and the saddles out** are the saddles out,
the annulus born and a ring at the straight level. -/
theorem eqUpToUnit_slidTail (hJ : M.IsBandSite (Function.update m i N) c 0 P₀)
    (hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N)
    (E : h.bandLevel hw k q q' g₀ j x n = hJ.bandLevel hwJ k q q' g₀ j x (w - j))
    (E' : hJ.bandLevel hwJ k q q' g₀ j x (w - j + 2) = h'.bandLevel hw' k q q' g₀ j x n)
    {R : hJ.bandLevel hwJ k q q' g₀ j x (w - j) ⟶ hJ.bandLevel hwJ k q q' g₀ j x (w - j + 2)}
    (hR : hJ.IsLevelCup hwJ k q q' g₀ j (M.ringPlace c P₀ j 0 (w - j)) R)
    {mm mm' : Fin r → ℕ} (em : mm = Function.update m i N)
    (em' : mm' = Function.update m' i N)
    (θ : M.colourArrow k t mm ≅ h.bandLevel hw k q q' g₀ 0 s N)
    (θ' : M.colourArrow k t mm' ≅ h'.bandLevel hw' k q q' g₀ 0 s N)
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ.hom)
    (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ'.hom)
    {f₁ : M.colourArrow k t mm ⟶ M.colourArrow k t mm'}
    (hf₁ : IsBirthMovie M t t mm mm' c (M.ringPlace c P₀ 0 j (w - j))
      (M.towerAfter_colourTower t mm) (M.towerAfter_colourTower t mm') f₁)
    {n₁ N₁ : ℕ} (e₁ : n₁ + j = N₁ + 0)
    {F : h'.bandLevel hw' k q q' g₀ j x n ⟶ h'.bandLevel hw' k q q' g₀ j x n₁}
    (hF : h'.IsLevelCup hw' k q q' g₀ j (M.ringPlace i P₀ j 0 n) F)
    {F₀ : h'.bandLevel hw' k q q' g₀ 0 s N ⟶ h'.bandLevel hw' k q q' g₀ 0 s N₁}
    (hF₀ : h'.IsLevelCup hw' k q q' g₀ 0 (M.ringPlace i P₀ 0 j n) F₀) :
    EqUpToUnit k
      ((eqToHom E ≫ R ≫ eqToHom E') ≫ F ≫
        h'.bandSaddle hw' k q q' e₁ j 0 (g₀ - x) (g₀ - s))
      (h.bandSaddle hw k q q' (show n + j = N + 0 by omega) j 0 (g₀ - x) (g₀ - s) ≫
        (θ.inv ≫ f₁ ≫ θ'.hom) ≫ F₀) := by
  subst hN
  obtain ⟨hJ', hwJ', D, D', f, hf, key⟩ := h.exists_slidRing_birth hw hc (k := k) (q := q)
    (q' := q') (N := n + j) (g₀ := g₀) hci hmc ew hm' h' hw' (Nat.le_add_left j n) hj hx
  have cups := h'.eqUpToUnit_levelCup_downs hw' (show j ≤ w' by omega) hx (Nat.zero_add n)
    (Nat.zero_add j) (show j + n = n + j by omega) (show n + j = n + j + 0 by omega) e₁ hF hF₀
  have rings := ((hJ.eqUpToUnit_levelCup hwJ (Nat.le_add_left j n) (Nat.zero_add _) hR hf).comp_left
    (eqToHom E)).comp_right (eqToHom E')
  have bottom := (key hs em em' θ θ' hθ hθ' f₁ hf₁).comp_right (θ'.hom ≫ F₀)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at bottom rings cups ⊢
  have k₁ := cups.comp_left (eqToHom E ≫ R ≫ eqToHom E')
  have k₂ := rings.comp_right
    (h'.bandSaddle hw' k q q' (show n + j = n + j + 0 by omega) j 0 (g₀ - x) (g₀ - s) ≫ F₀)
  simp only [Category.assoc] at k₁ k₂
  exact k₁.trans (k₂.trans bottom)

end Tail

include hr hwr

/-- **A ring at the straight level is the same in both diagrams**, up to a unit, the place
counted from the other side. -/
theorem eqUpToUnit_levelCup_reverse {N N' a b : ℕ} (hb : b = N - a) {m₁ m₂ : Fin r → ℕ}
    (e₁ : m₁ = Function.update m i N) (e₂ : m₂ = Function.update m i N')
    (θ : M.colourArrow k t m₁ ≅ h.bandLevel hw k q q' g₀ 0 s N)
    (θ' : M.colourArrow k t m₂ ≅ h.bandLevel hw k q q' g₀ 0 s N')
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ.hom)
    (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ'.hom)
    {R : h.bandLevel hw k q q' g₀ 0 s N ⟶ h.bandLevel hw k q q' g₀ 0 s N'}
    (hR : h.IsLevelCup hw k q q' g₀ 0 a R)
    {R' : hr.bandLevel hwr k q q' g₀ 0 s N ⟶ hr.bandLevel hwr k q q' g₀ 0 s N'}
    (hR' : hr.IsLevelCup hwr k q q' g₀ 0 b R')
    (E : hr.bandLevel hwr k q q' g₀ 0 s N = h.bandLevel hw k q q' g₀ 0 s N)
    (E' : hr.bandLevel hwr k q q' g₀ 0 s N' = h.bandLevel hw k q q' g₀ 0 s N') :
    EqUpToUnit k (R' ≫ eqToHom E') (eqToHom E ≫ R) := by
  subst e₁ e₂
  obtain ⟨ha, hN', -⟩ := id hR
  have haN : a ≤ N := by omega
  obtain ⟨f, hf⟩ := M.exists_isGenMap (k := k) DottedTLGen.cup (i := i) (a := a) (b := N - a)
    (t := t) (t' := t) (m := Function.update m i N) (m' := Function.update m i N')
    (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.degree]) fun l hl => ⟨rfl, by simp [hl]⟩
  obtain ⟨f', hf'⟩ := (M.reverseComponent i).exists_isGenMap (k := k) DottedTLGen.cup (i := i)
    (a := N - a) (b := a) (t := t) (t' := t) (m := Function.update m i N)
    (m' := Function.update m i N') (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    fun l hl => ⟨rfl, by simp [hl]⟩
  have flip := M.eqUpToUnit_annulusBirth_reverseComponent (i := i) (show N - a =
    Function.update m i N i - a by simp) hf hf'
  have eX : ∀ m₀ : Fin r → ℕ,
      (M.reverseComponent i).colourArrow k t m₀ = M.colourArrow k t m₀ := fun m₀ =>
    towerArrow_congr (colourTower_reverseComponent i M t m₀) _ _
  have hsr : (M.reverseComponent i).IsCutShift i t q q' (g₀ - s) := by
    simpa only [IsCutShift, point_reverseComponent, levelShift_reverseComponent] using hs
  have low := h.eqUpToUnit_levelCup_annulus hw hs hθ hθ' hf hR
  have low' := hr.eqUpToUnit_levelCup_annulus hwr hsr
    (h.isWindowIso_reverse hw hr hwr (eX _) E.symm hθ)
    (h.isWindowIso_reverse hw hr hwr (eX _) E'.symm hθ') hf' (hb ▸ hR')
  exact EqUpToUnit.of_conj (eX _) (eX _) E E' θ θ' low low' flip

section Reversed

variable {c : Fin r} (hc : M.point c = ((M.point i).1, M.besidePlace i P₀))
  (hci : c ≠ i) (hmc : m c = w) {m' : Fin r → ℕ} {a₁ a₁' w' : ℕ} (ew : w' = w + 2)
  (hm' : m' = Function.update m c w') (h' : M.IsBandSite m' i a₁ P₀)
  (hw' : (M.siteLevel m' i)[M.besidePlace i P₀]? = some w')
  (hr' : (M.reverseComponent i).IsBandSite m' i a₁' P₀)
  (hwr' : ((M.reverseComponent i).siteLevel m' i)[(M.reverseComponent i).besidePlace i P₀]? =
    some w')
  {N n j : ℕ} {x : ℤ} (hN : n + j = N) (hj : j ≤ w) (hx : x - s = j)

include hc hci hmc ew hm' hr' hwr' hN hj hx

/-- **The rings next to a band and the saddles out do not see the direction**, up to a unit. -/
theorem eqUpToUnit_slidTail_reverse (hJ : M.IsBandSite (Function.update m i N) c 0 P₀)
    (hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N)
    (E : h.bandLevel hw k q q' g₀ j x n = hJ.bandLevel hwJ k q q' g₀ j x (w - j))
    (E' : hJ.bandLevel hwJ k q q' g₀ j x (w - j + 2) = h'.bandLevel hw' k q q' g₀ j x n)
    {R : hJ.bandLevel hwJ k q q' g₀ j x (w - j) ⟶ hJ.bandLevel hwJ k q q' g₀ j x (w - j + 2)}
    (hR : hJ.IsLevelCup hwJ k q q' g₀ j (M.ringPlace c P₀ j 0 (w - j)) R)
    (hJr : (M.reverseComponent i).IsBandSite (Function.update m i N) c 0 P₀)
    (hwJr : ((M.reverseComponent i).siteLevel (Function.update m i N)
      c)[(M.reverseComponent i).besidePlace c P₀]? = some N)
    (Er : hr.bandLevel hwr k q q' g₀ j x n = hJr.bandLevel hwJr k q q' g₀ j x (w - j))
    (Er' : hJr.bandLevel hwJr k q q' g₀ j x (w - j + 2) = hr'.bandLevel hwr' k q q' g₀ j x n)
    {R' : hJr.bandLevel hwJr k q q' g₀ j x (w - j) ⟶ hJr.bandLevel hwJr k q q' g₀ j x (w - j + 2)}
    (hR' : hJr.IsLevelCup hwJr k q q' g₀ j
      ((M.reverseComponent i).ringPlace c P₀ j 0 (w - j)) R')
    (θ : M.colourArrow k t (Function.update m i N) ≅ h.bandLevel hw k q q' g₀ 0 s N)
    (θ' : M.colourArrow k t (Function.update m' i N) ≅ h'.bandLevel hw' k q q' g₀ 0 s N)
    {n₁ N₁ : ℕ} (e₁ : n₁ + j = N₁ + 0)
    (θ'' : M.colourArrow k t (Function.update m' i N₁) ≅ h'.bandLevel hw' k q q' g₀ 0 s N₁)
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ.hom)
    (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ'.hom)
    (hθ'' : IsWindowIso (2 * (M.point i).1) 1 3 θ''.hom)
    {F : h'.bandLevel hw' k q q' g₀ j x n ⟶ h'.bandLevel hw' k q q' g₀ j x n₁}
    (hF : h'.IsLevelCup hw' k q q' g₀ j (M.ringPlace i P₀ j 0 n) F)
    {F' : hr'.bandLevel hwr' k q q' g₀ j x n ⟶ hr'.bandLevel hwr' k q q' g₀ j x n₁}
    (hF' : hr'.IsLevelCup hwr' k q q' g₀ j ((M.reverseComponent i).ringPlace i P₀ j 0 n) F') :
    EqUpToUnit k
      (((eqToHom Er ≫ R' ≫ eqToHom Er') ≫ F' ≫
        hr'.bandSaddle hwr' k q q' e₁ j 0 (g₀ - x) (g₀ - s)) ≫
          eqToHom (h'.bandArrow_reverse hw' hr' hwr' (N₁ + 0) 0 (g₀ - s)))
      (eqToHom (h.bandArrow_reverse hw hr hwr (n + j) j (g₀ - x)) ≫
        (eqToHom E ≫ R ≫ eqToHom E') ≫ F ≫
          h'.bandSaddle hw' k q q' e₁ j 0 (g₀ - x) (g₀ - s)) := by
  have hn₁ : n + 2 = n₁ := (id hF).choose_spec.choose
  obtain ⟨f, hf⟩ := M.exists_isGenMap (k := k) DottedTLGen.cup (i := c)
    (a := M.ringPlace c P₀ 0 j (w - j)) (b := w - M.ringPlace c P₀ 0 j (w - j))
    (t := t) (t' := t) (m := Function.update m i N) (m' := Function.update m' i N)
    (by simp [DottedTLGen.dom, ringPlace, hci, hmc]; split_ifs <;> omega)
    (by simp [DottedTLGen.cod, ringPlace, hci, hm', ew]; split_ifs <;> omega)
    (by simp [DottedTLGen.degree]) fun l hl => ⟨rfl, by
      rcases eq_or_ne l i with rfl | hli
      · simp
      · simp [hm', hl, hli]⟩
  obtain ⟨F₀, hF₀⟩ := h'.exists_levelCup hw' (k := k) (q := q) (q' := q') (g₀ := g₀) (j := 0)
    (a := j) (b := n) (n := N) (n' := N₁) (t := s) (Nat.zero_le _) (by omega) (by omega)
  obtain ⟨F₀', hF₀'⟩ := hr'.exists_levelCup hwr' (k := k) (q := q) (q' := q') (g₀ := g₀) (j := 0)
    (a := j) (b := n) (n := N) (n' := N₁) (t := s) (Nat.zero_le _) (by omega) (by omega)
  have tail := h.eqUpToUnit_slidTail hw hs hc hci hmc ew hm' h' hw' hN hj hx hJ hwJ E E' hR rfl rfl
    θ θ' hθ hθ' hf e₁ hF hF₀
  have hsr : (M.reverseComponent i).IsCutShift i t q q' (g₀ - s) := by
    simpa only [IsCutShift, point_reverseComponent, levelShift_reverseComponent] using hs
  have eX : ∀ m₀ : Fin r → ℕ,
      (M.reverseComponent i).colourArrow k t m₀ = M.colourArrow k t m₀ := fun m₀ =>
    towerArrow_congr (colourTower_reverseComponent i M t m₀) _ _
  obtain ⟨fr, hg⟩ : ∃ g : (M.reverseComponent i).colourArrow k t (Function.update m i N) ⟶
      (M.reverseComponent i).colourArrow k t (Function.update m' i N),
      g = eqToHom (eX _) ≫ f ≫ eqToHom (eX _).symm := ⟨_, rfl⟩
  have hfr := IsBirthMovie.reverseComponent hci hf (g := fr) hg
  obtain ⟨θr, hθr⟩ : ∃ θr : (M.reverseComponent i).colourArrow k t (Function.update m i N) ≅
      hr.bandLevel hwr k q q' g₀ 0 s N, θr.hom =
      eqToHom (eX _) ≫ θ.hom ≫ eqToHom (h.bandArrow_reverse hw hr hwr _ _ _).symm :=
    exists_iso_eqToHom (eX _) (h.bandArrow_reverse hw hr hwr _ _ _).symm θ
  obtain ⟨θr', hθr'⟩ : ∃ θr : (M.reverseComponent i).colourArrow k t (Function.update m' i N) ≅
      hr'.bandLevel hwr' k q q' g₀ 0 s N, θr.hom =
      eqToHom (eX _) ≫ θ'.hom ≫ eqToHom (h'.bandArrow_reverse hw' hr' hwr' _ _ _).symm :=
    exists_iso_eqToHom (eX _) (h'.bandArrow_reverse hw' hr' hwr' _ _ _).symm θ'
  have hwin : IsWindowIso (2 * ((M.reverseComponent i).point i).1) 1 3 θr.hom := by
    rw [hθr]
    exact h.isWindowIso_reverse hw hr hwr (eX _) _ hθ
  have hwin' : IsWindowIso (2 * ((M.reverseComponent i).point i).1) 1 3 θr'.hom := by
    rw [hθr']
    exact h'.isWindowIso_reverse hw' hr' hwr' (eX _) _ hθ'
  have hcr : (M.reverseComponent i).point c = (((M.reverseComponent i).point i).1,
      (M.reverseComponent i).besidePlace i P₀) := by
    rw [point_reverseComponent, point_reverseComponent, besidePlace_reverse]
    exact hc
  have hfr' : IsBirthMovie (M.reverseComponent i) t t (Function.update m i N)
      (Function.update m' i N) c ((M.reverseComponent i).ringPlace c P₀ 0 j (w - j))
      ((M.reverseComponent i).towerAfter_colourTower t _)
      ((M.reverseComponent i).towerAfter_colourTower t _)
      fr := by
    rw [ringPlace_reverse, if_neg hci]
    exact hfr
  have tail' := hr.eqUpToUnit_slidTail hwr hsr hcr hci hmc ew hm' hr' hwr' hN hj hx hJr hwJr Er Er'
    hR' rfl rfl θr θr' hwin hwin' hfr' e₁ hF' hF₀'
  have low := h'.eqUpToUnit_levelCup_reverse hw' hr' hwr' hs (m₁ := Function.update m' i N)
    (m₂ := Function.update m' i N₁)
    (show (M.reverseComponent i).ringPlace i P₀ 0 j n = N - M.ringPlace i P₀ 0 j n by
      rw [ringPlace_reverse, if_pos rfl]
      omega) rfl rfl θ' θ'' hθ' hθ'' hF₀ hF₀'
    (h'.bandArrow_reverse hw' hr' hwr' _ _ _) (h'.bandArrow_reverse hw' hr' hwr' _ _ _)
  exact EqUpToUnit.of_tails (h.bandArrow_reverse hw hr hwr (n + j) j (g₀ - x))
    (h.bandArrow_reverse hw hr hwr (N + 0) 0 (g₀ - s))
    (h'.bandArrow_reverse hw' hr' hwr' (N + 0) 0 (g₀ - s))
    (h'.bandArrow_reverse hw' hr' hwr' (N₁ + 0) 0 (g₀ - s)) (eX _) (eX _) θ θ' θr θr' hθr hθr' hg
    (h.bandSaddle_reverse' hw hr hwr (show n + j = N + 0 by omega) ⟨by omega, hj⟩
      ⟨Nat.zero_le _, Nat.zero_le _⟩ (by omega)) tail tail' low

/-- **The cup of a band sum and the saddles out**: the square in the reversed diagrams, read
through the same cables, is the square. -/
theorem eqUpToUnit_slidTop_reverse {qr qr' : ℕ → ℤ} (eq : qr = q) (eq' : qr' = q')
    (hJ : M.IsBandSite (Function.update m i N) c 0 P₀)
    (hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N)
    (E : h.bandLevel hw k q q' g₀ j x n = hJ.bandLevel hwJ k q q' g₀ j x (w - j))
    (E' : hJ.bandLevel hwJ k q q' g₀ j x (w - j + 2) = h'.bandLevel hw' k q q' g₀ j x n)
    {R : hJ.bandLevel hwJ k q q' g₀ j x (w - j) ⟶ hJ.bandLevel hwJ k q q' g₀ j x (w - j + 2)}
    (hR : hJ.IsLevelCup hwJ k q q' g₀ j (M.ringPlace c P₀ j 0 (w - j)) R)
    (hJr : (M.reverseComponent i).IsBandSite (Function.update m i N) c 0 P₀)
    (hwJr : ((M.reverseComponent i).siteLevel (Function.update m i N)
      c)[(M.reverseComponent i).besidePlace c P₀]? = some N)
    (Er : hr.bandLevel hwr k qr qr' g₀ j x n = hJr.bandLevel hwJr k qr qr' g₀ j x (w - j))
    (Er' : hJr.bandLevel hwJr k qr qr' g₀ j x (w - j + 2) = hr'.bandLevel hwr' k qr qr' g₀ j x n)
    {R' : hJr.bandLevel hwJr k qr qr' g₀ j x (w - j) ⟶
      hJr.bandLevel hwJr k qr qr' g₀ j x (w - j + 2)}
    (hR' : hJr.IsLevelCup hwJr k qr qr' g₀ j
      ((M.reverseComponent i).ringPlace c P₀ j 0 (w - j)) R')
    {N₁ : ℕ} {y s₀ tw : ℤ} (hxy : x - y = 1) (hs₀ : y - s₀ = (j : ℤ) + 1)
    (htw : x - tw = (j : ℤ) - w) (hN₁ : n + 1 + (j + 1) = N₁)
    (θ : M.colourArrow k t (Function.update m i N) ≅ h.bandLevel hw k q q' g₀ 0 s N)
    (θ' : M.colourArrow k t (Function.update m' i N) ≅ h'.bandLevel hw' k q q' g₀ 0 s N)
    (θ'' : M.colourArrow k t (Function.update m' i N₁) ≅ h'.bandLevel hw' k q q' g₀ 0 s N₁)
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ.hom)
    (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ'.hom)
    (hθ'' : IsWindowIso (2 * (M.point i).1) 1 3 θ''.hom) {n₀ n₀' : ℕ}
    (e₀ : n₀ + w = n + j) (e₀' : n₀' + w' = N₁ + 0)
    {X X' : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩}
    (η : X ⟶ h.bandLevel hw k q q' g₀ w tw n₀) (η' : X' ⟶ h'.bandLevel hw' k q q' g₀ w' tw n₀')
    (f : X ⟶ X')
    (htop : ∀ (eT : h.bandLevel hw k q q' g₀ w tw n₀ = hr.bandLevel hwr k qr qr' g₀ w tw n₀)
        (eT' : h'.bandLevel hw' k q q' g₀ w' tw n₀' = hr'.bandLevel hwr' k qr qr' g₀ w' tw n₀'),
      EqUpToUnit k
      (f ≫ η' ≫ eqToHom eT' ≫
        hr'.bandSaddle hwr' k qr qr' e₀' w' 0 (g₀ - tw) (g₀ - s₀))
      (η ≫ eqToHom eT ≫
        hr.bandSaddle hwr k qr qr' e₀ w j (g₀ - tw) (g₀ - x) ≫
        (eqToHom Er ≫ R' ≫ eqToHom Er') ≫
        hr'.levelGen hwr' k qr qr' g₀ j .cup 0 n (t := x) (s := x) (n := n) (n' := n + 2)
          (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm])
          (ShiftedDottedTL.degree_cup _) ≫
        hr'.levelBack hwr' k qr qr' g₀ j (t := x) (s := y) (n := n + 1) (m' := n + 2) hxy rfl ≫
        hr'.bandSaddle hwr' k qr qr' (show n + 1 + (j + 1) = N₁ + 0 by omega) (j + 1) 0 (g₀ - y)
          (g₀ - s₀))) :
    EqUpToUnit k
      (f ≫ η' ≫ h'.bandSaddle hw' k q q' e₀' w' 0 (g₀ - tw) (g₀ - s₀))
      (η ≫ h.bandSaddle hw k q q' e₀ w j (g₀ - tw) (g₀ - x) ≫
        (eqToHom E ≫ R ≫ eqToHom E') ≫
        h'.levelGen hw' k q q' g₀ j .cup 0 n (t := x) (s := x) (n := n) (n' := n + 2)
          (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm])
          (ShiftedDottedTL.degree_cup _) ≫
        h'.levelBack hw' k q q' g₀ j (t := x) (s := y) (n := n + 1) (m' := n + 2) hxy rfl ≫
        h'.bandSaddle hw' k q q' (show n + 1 + (j + 1) = N₁ + 0 by omega) (j + 1) 0 (g₀ - y)
          (g₀ - s₀)) := by
  subst qr qr'
  replace htop := htop (h.bandArrow_reverse hw hr hwr (n₀ + w) w (g₀ - tw)).symm
    (h'.bandArrow_reverse hw' hr' hwr' (n₀' + w') w' (g₀ - tw)).symm
  obtain ⟨X₁, hX⟩ := h'.exists_back_out hw' (k := k) (q := q) (q' := q') (g₀ := g₀) (j := j)
    (n := n + 1) (n' := n + 1) (N := N₁) (show j < w' by omega) hxy hs₀
    (show s - s₀ = 2 by omega) (by omega) (by omega)
  have tail := h.eqUpToUnit_slidTail_reverse hw hr hwr hs hc hci hmc ew hm' h' hw' hr' hwr' hN hj hx
    hJ hwJ E E' hR hJr hwJr Er Er' hR' θ θ' (show n + 2 + j = N₁ + 0 by omega) θ'' hθ hθ' hθ''
    (h'.isLevelCup_levelGen_cup hw' (show j ≤ w' by omega)
      (show 0 + DottedTLGen.cup.dom + n = n by simp [DottedTLGen.dom])
      (show 0 + DottedTLGen.cup.cod + n = n + 2 by simp [DottedTLGen.cod, Nat.add_comm])
      (ShiftedDottedTL.degree_cup _))
    (hr'.isLevelCup_levelGen_cup hwr' (show j ≤ w' by omega)
      (show 0 + DottedTLGen.cup.dom + n = n by simp [DottedTLGen.dom])
      (show 0 + DottedTLGen.cup.cod + n = n + 2 by simp [DottedTLGen.cod, Nat.add_comm])
      (ShiftedDottedTL.degree_cup _))
  refine EqUpToUnit.of_square (h.bandArrow_reverse hw hr hwr (n₀ + w) w (g₀ - tw))
    (h.bandArrow_reverse hw hr hwr (n + j) j (g₀ - x))
    (h'.bandArrow_reverse hw' hr' hwr' (n₀' + w') w' (g₀ - tw))
    (h'.bandArrow_reverse hw' hr' hwr' (n + 2 + j) j (g₀ - x))
    (h'.bandArrow_reverse hw' hr' hwr' (N₁ + 0) 0 (g₀ - s))
    (h'.bandArrow_reverse hw' hr' hwr' (N₁ + 0) 0 (g₀ - s₀))
    (h'.bandSaddle_reverse' hw' hr' hwr' e₀' ⟨by omega, le_rfl⟩ ⟨Nat.zero_le _, Nat.zero_le _⟩
      (by omega))
    (h.bandSaddle_reverse' hw hr hwr e₀ ⟨by omega, le_rfl⟩ ⟨by omega, hj⟩ (by omega))
    hX ?_ tail
    (h'.bandSaddle_reverse' hw' hr' hwr' (show n + 2 + j = N₁ + 0 by omega) ⟨by omega, by omega⟩
      ⟨Nat.zero_le _, Nat.zero_le _⟩ (by omega)) htop
  have step := h'.bandSaddle_reverse' hw' hr' hwr' (k := k) (q := q) (q' := q')
    (show n + 2 + j = n + 1 + (j + 1) by omega) (j := j) (j' := j + 1) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (g := g₀ - x) (g' := g₀ - y) (by omega)
  have out := h'.bandSaddle_reverse' hw' hr' hwr' (k := k) (q := q) (q' := q')
    (show n + 1 + (j + 1) = N₁ + 0 by omega) (j := j + 1) (j' := 0) ⟨by omega, by omega⟩
    ⟨Nat.zero_le _, Nat.zero_le _⟩ (g := g₀ - y) (g' := g₀ - s₀) (by omega)
  exact eqToHom_conj_trans (h'.bandArrow_reverse hw' hr' hwr' (n + 2 + j) j (g₀ - x))
    (h'.bandArrow_reverse hw' hr' hwr' (n + 1 + (j + 1)) (j + 1) (g₀ - y))
    (h'.bandArrow_reverse hw' hr' hwr' (N₁ + 0) 0 (g₀ - s₀)) step out

end Reversed

end TangleMarking.IsBandSite

namespace TangleMarking

open ShiftedDottedTL (degree_cup)

variable [CharZero k] {n : ℕ} {u v : List Bool} {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)}
  {J : Option (Fin (n + 1))} {M : TangleMarking T} {M' : TangleMarking T'} {P₀ : ℕ}
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))
  (hsiter : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i →
    (M.reverseComponent i).IsBandSite m i a P₀)
  (hwidthr : ∀ m : Fin (n + 1) → ℕ,
    ((M.reverseComponent i).siteLevel m i)[(M.reverseComponent i).besidePlace i P₀]? =
      some (cableBase m J))
  (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ 0 x N)
  (θ₁ : ∀ t μ x N, M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
  (hwin : ∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom)

include hwin

/-- **The cup of the slid component passes the saddles out where it does in the diagram with the
component slid over run the other way**: the top square of a slide from that square there, read
through the same cables. -/
theorem exists_slidTop_of_reverse {j : Fin n} (hJ : some (i.succAbove j) = J)
    (hc : M.point (i.succAbove j) = ((M.point i).1, M.besidePlace i P₀))
    (t : Fin n → ℤ) {t₁ : Fin n → ℤ} (ht : t₁ = t) (μ : Fin n → ℕ) (a b : ℕ)
    (hn : a + DottedTLGen.cup.dom + b = μ j) (m : ℕ)
    (hrev : let μ₁ := Function.update μ j (a + DottedTLGen.cup.cod + b)
      let w := cableBase (i.insertNth 0 μ) J
      let M₂ := M.reverseComponent i
      ∀ f : M'.colourArrow k (i.insertNth (-(m : ℤ)) t) (i.insertNth m μ) ⟶
          M'.colourArrow k (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ₁),
        M'.IsGenMap DottedTLGen.cup (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
          (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
      ∀ (N N₁ p l : ℕ) (hN : m + w = N) (hN₁ : m + cableBase (i.insertNth 0 μ₁) J = N₁)
        (hl : l + p = N) (hl₁ : l + 1 + (p + 1) = N₁),
        p = M₂.ringPlace (i.succAbove j) P₀ 0 a b → p ≤ w →
      ∀ (hJs : M₂.IsBandSite (Function.update (i.insertNth 0 μ) i N) (i.succAbove j) 0 P₀)
        (hwJ : (M₂.siteLevel (Function.update (i.insertNth 0 μ) i N)
          (i.succAbove j))[M₂.besidePlace (i.succAbove j) P₀]? = some N)
        (E : ladderLevel (k := k) hsiter hwidthr t μ p (-(l : ℤ)) l =
          hJs.bandLevel hwJ k (M₂.ladderShift i (i.insertNth 0 t))
            (M₂.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p))
        (E' : hJs.bandLevel hwJ k (M₂.ladderShift i (i.insertNth 0 t))
            (M₂.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p + 2) =
          ladderLevel (k := k) hsiter hwidthr t₁ μ₁ p (-(l : ℤ)) l)
        (R : hJs.bandLevel hwJ k (M₂.ladderShift i (i.insertNth 0 t))
            (M₂.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p) ⟶
          hJs.bandLevel hwJ k (M₂.ladderShift i (i.insertNth 0 t))
            (M₂.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p + 2)),
        hJs.IsLevelCup hwJ k (M₂.ladderShift i (i.insertNth 0 t))
            (M₂.ladderShift' i (i.insertNth 0 t)) 0 p
            (M₂.ringPlace (i.succAbove j) P₀ p 0 (μ j - p)) R →
      ∀ (eT : ladderLevel (k := k) hsite hwidth t μ w (-(m : ℤ)) m =
          ladderLevel (k := k) hsiter hwidthr t μ w (-(m : ℤ)) m)
        (eT₁ : ladderLevel (k := k) hsite hwidth t₁ μ₁ (cableBase (i.insertNth 0 μ₁) J)
            (-(m : ℤ)) m =
          ladderLevel (k := k) hsiter hwidthr t₁ μ₁ (cableBase (i.insertNth 0 μ₁) J) (-(m : ℤ)) m),
        EqUpToUnit k (f ≫ (θ₁ t₁ μ₁ (-(m : ℤ)) m).hom ≫ eqToHom eT₁ ≫
            ladderSaddle hsiter hwidthr t₁ μ₁ m N₁ hN₁)
          ((θ₁ t μ (-(m : ℤ)) m).hom ≫ eqToHom eT ≫
            (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandSaddle (hwidthr _) k
              (M₂.ladderShift i (i.insertNth 0 t)) (M₂.ladderShift' i (i.insertNth 0 t))
              (show m + w = l + p by omega) w p (0 - -(m : ℤ)) (0 - -(l : ℤ)) ≫
            (eqToHom E ≫ R ≫ eqToHom E') ≫
            (hsiter (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).levelGen (hwidthr _) k
              (M₂.ladderShift i (i.insertNth 0 t₁)) (M₂.ladderShift' i (i.insertNth 0 t₁)) 0 p .cup
              0 l (t := -(l : ℤ)) (s := -(l : ℤ)) (n := l) (n' := l + 2)
              (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm])
              (degree_cup _) ≫
            (hsiter (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).levelBack (hwidthr _) k
              (M₂.ladderShift i (i.insertNth 0 t₁)) (M₂.ladderShift' i (i.insertNth 0 t₁)) 0 p
              (t := -(l : ℤ)) (s := -(l : ℤ) - 1) (n := l + 1) (m' := l + 2)
              (sub_sub_cancel _ _) rfl ≫
            ladderOut hsiter hwidthr t₁ μ₁ (p + 1) (-(l : ℤ) - 1) (l + 1) N₁ hl₁)) :
    let μ₁ := Function.update μ j (a + DottedTLGen.cup.cod + b)
    let w := cableBase (i.insertNth 0 μ) J
    ∀ (N N₁ p l : ℕ) (hN : m + w = N) (hN₁ : m + cableBase (i.insertNth 0 μ₁) J = N₁)
      (hl : l + p = N) (hl₁ : l + 1 + (p + 1) = N₁),
      p = M.ringPlace (i.succAbove j) P₀ 0 a b → p ≤ w →
    ∀ (hJs : M.IsBandSite (Function.update (i.insertNth 0 μ) i N) (i.succAbove j) 0 P₀)
      (hwJ : (M.siteLevel (Function.update (i.insertNth 0 μ) i N)
        (i.succAbove j))[M.besidePlace (i.succAbove j) P₀]? = some N)
      (E : ladderLevel (k := k) hsite hwidth t μ p (-(l : ℤ)) l =
        hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p))
      (E' : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p + 2) =
        ladderLevel (k := k) hsite hwidth t₁ μ₁ p (-(l : ℤ)) l)
      (R : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p) ⟶
        hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p + 2)),
      hJs.IsLevelCup hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p
          (M.ringPlace (i.succAbove j) P₀ p 0 (μ j - p)) R →
      ∀ f, M'.IsGenMap DottedTLGen.cup (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
          (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
        ∃ c : kˣ, f ≫ (θ₁ t₁ μ₁ (-(m : ℤ)) m).hom ≫ ladderSaddle hsite hwidth t₁ μ₁ m N₁ hN₁ =
          (c : k) • ((θ₁ t μ (-(m : ℤ)) m).hom ≫
            (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandSaddle (hwidth _) k
              (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
              (show m + w = l + p by omega) w p (0 - -(m : ℤ)) (0 - -(l : ℤ)) ≫
            (eqToHom E ≫ R ≫ eqToHom E') ≫
            (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).levelGen (hwidth _) k
              (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) 0 p .cup
              0 l (t := -(l : ℤ)) (s := -(l : ℤ)) (n := l) (n' := l + 2)
              (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm])
              (degree_cup _) ≫
            (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).levelBack (hwidth _) k
              (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) 0 p
              (t := -(l : ℤ)) (s := -(l : ℤ) - 1) (n := l + 1) (m' := l + 2)
              (sub_sub_cancel _ _) rfl ≫
            ladderOut hsite hwidth t₁ μ₁ (p + 1) (-(l : ℤ) - 1) (l + 1) N₁ hl₁) := by
  subst ht
  intro μ₁ w N N₁ p l hN hN₁ hl hl₁ hp hpw hJs hwJ E E' R hR f hf
  subst hN₁ hl
  have hw : w = μ j := cableBase_insertNth_slid hJ
  have hw₁ : cableBase (i.insertNth 0 μ₁) J = w + 2 := by
    rw [cableBase_insertNth_slid hJ, hw]
    simp only [μ₁, Function.update_self, DottedTLGen.cod, DottedTLGen.dom] at hn ⊢
    omega
  have hm : i.insertNth (α := fun _ => ℕ) 0 μ₁ = Function.update (i.insertNth 0 μ) (i.succAbove j)
      (cableBase (i.insertNth 0 μ₁) J) := by
    rw [cableBase_insertNth_slid hJ]
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨q, rfl⟩
    · simp
    · rcases eq_or_ne q j with rfl | hq
      · simp
      · simp [μ₁, hq]
  have hcr : (M.reverseComponent i).point (i.succAbove j) =
      (((M.reverseComponent i).point i).1, (M.reverseComponent i).besidePlace i P₀) := by
    rw [point_reverseComponent, point_reverseComponent, IsBandSite.besidePlace_reverse]
    exact hc
  have hpr : p = (M.reverseComponent i).ringPlace (i.succAbove j) P₀ 0 a b := by
    rw [IsBandSite.ringPlace_reverse, if_neg (Fin.succAbove_ne i j)]
    exact hp
  have hrev' := hrev f hf (l + p) _ p l hN rfl rfl hl₁ hpr hpw
  clear hrev
  revert E E' R hrev'
  rw [← hw]
  intro E E' R hR hrev'
  obtain ⟨hJr, hwJr, Er, Er', R', hR', -⟩ :=
    (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)).exists_slidRing_birth
      (k := k) (N := l + p) (q := (M.reverseComponent i).ladderShift i (i.insertNth 0 t₁))
      (q' := (M.reverseComponent i).ladderShift' i (i.insertNth 0 t₁)) (g₀ := 0) (j := p)
      (x := -(l : ℤ)) (s := -((l + p : ℕ) : ℤ)) (hwidthr _) hcr (Fin.succAbove_ne i j)
      (by simp [cableBase_insertNth_slid hJ]) hw₁ hm
      (hsiter (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) (hwidthr _)
      (Nat.le_add_left p l) hpw (by push_cast; omega)
  have win : ∀ (x : ℤ) (μ' : Fin n → ℕ) (N' : ℕ) {mm : Fin (n + 1) → ℕ}
      (_ : mm = i.insertNth N' μ')
      (E : M.colourArrow k (i.insertNth x t₁) mm = M.colourArrow k (i.insertNth x t₁)
        (i.insertNth N' μ')),
      IsWindowIso (2 * (M.point i).1) 1 3 (eqToIso E ≪≫ θ₀ t₁ μ' x N').hom := by
    rintro x μ' N' _ rfl E
    simpa using hwin t₁ μ' x N'
  exact (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).eqUpToUnit_slidTop_reverse (hwidth _)
    (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidthr _)
    (s := -((l + p : ℕ) : ℤ)) (isCutShift_insertNth t₁ _) hc (Fin.succAbove_ne i j)
    (by simp [cableBase_insertNth_slid hJ]) hw₁ hm
    (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) (hwidth _)
    (hsiter (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) (hwidthr _) rfl hpw (by omega)
    (IsBandSite.ladderShift_reverse M i _).1 (IsBandSite.ladderShift_reverse M i _).2
    hJs hwJ E E' hR hJr hwJr Er Er' hR' (sub_sub_cancel _ _) (by omega) (by omega) hl₁
    (eqToIso (by rw [Fin.update_insertNth]) ≪≫ θ₀ t₁ μ (-((l + p : ℕ) : ℤ)) (l + p))
    (eqToIso (by rw [Fin.update_insertNth]) ≪≫ θ₀ t₁ μ₁ (-((l + p : ℕ) : ℤ)) (l + p))
    (eqToIso (by rw [Fin.update_insertNth]) ≪≫ θ₀ t₁ μ₁ (-((l + p : ℕ) : ℤ))
      (m + cableBase (i.insertNth 0 μ₁) J)) (win _ _ _ (Fin.update_insertNth ..) _)
    (win _ _ _ (Fin.update_insertNth ..) _) (win _ _ _ (Fin.update_insertNth ..) _)
    _ _ (θ₁ t₁ μ _ m).hom (θ₁ t₁ μ₁ _ m).hom f (hrev' hJr hwJr Er Er' R' hR')

end TangleMarking

end FoamCat

end

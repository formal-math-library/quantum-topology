/-
The maps of a slid cap from those in the diagram with the component slid over run the other way.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidFlip
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCapGen

/-!
# A slid cap and the direction of the component slid over

The levels, the bands and the saddles between them are the same in the diagram with the component
slid over run the other way, and at the straight level a ring closed is an annulus dying, so the
same up to a unit.  So the maps of a cap at the slid component there, read at the same cables, are
such maps here: the caps at the free parallels are then those read there, which at the straight
level are the caps here up to units.

## Main results

* `FoamCat.IsDeathMovie.reverseComponent`: annuli of the other components.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_levelCap_reverse`: rings closed at the straight
  level.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_slidCap_reverse`: those of the component beside.
* `FoamCat.TangleMarking.IsBandSite.exists_slidCapMaps_reverse`: **the maps of a slid cap from
  the reversed diagram**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

/-- **An annulus dying on another component** is one in the diagram with `i` run the other way. -/
theorem IsDeathMovie.reverseComponent {M : TangleMarking T} {i c : Fin r} (hc : c ≠ i)
    {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} {a : ℕ}
    {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {hY' : towerAfter u.length ((M.reverseComponent i).colourTower t' m') = v.length}
    {hX' : towerAfter u.length ((M.reverseComponent i).colourTower t m) = v.length}
    {f : towerArrow k u.length _ hY ⟶ towerArrow k u.length _ hX}
    {g : towerArrow k u.length _ hY' ⟶ towerArrow k u.length _ hX'}
    (hf : IsDeathMovie M t' t m' m c a hY hX f)
    (hg : g = eqToHom (towerArrow_congr (TangleMarking.colourTower_reverseComponent i M t' m') hY'
      hY) ≫ f ≫ eqToHom
        (towerArrow_congr (TangleMarking.colourTower_reverseComponent i M t m).symm hX hX')) :
    IsDeathMovie (M.reverseComponent i) t' t m' m c a hY' hX' g := by
  obtain ⟨ha, ht, hm, h₀, hL, f', e₀, eL, hf', hff⟩ := hf
  refine ⟨ha, ht, hm, ?_⟩
  have eB : (M.reverseComponent i).deathTower t' t m' m c a = M.deathTower t' t m' m c a :=
    funext fun p => TangleMarking.deathTower_reverseComponent i M t m t' m' hc a p
  rw [TangleMarking.path_reverseComponent, if_neg hc, eB]
  have key : ∀ {S R : List TowerStage} {hS : towerAfter u.length S = v.length}
      {hR : towerAfter u.length R = v.length} (eS : S = M.colourTower t' m')
      (eR : M.colourTower t m = R) {g : towerArrow k u.length S hS ⟶ towerArrow k u.length R hR},
      g = eqToHom (towerArrow_congr eS hS hY) ≫ f ≫ eqToHom (towerArrow_congr eR hX hR) →
        ∃ (a : towerObj k u.length S hS = towerObj k u.length _ h₀)
          (b : towerObj k u.length _ hL = towerObj k u.length R hR),
          g = eqToHom a ≫ f' ≫ eqToHom b := by
    rintro S R hS hR rfl rfl g rfl
    exact ⟨e₀, eL, ((Category.id_comp _).trans (Category.comp_id _)).trans hff⟩
  obtain ⟨a', b', hg'⟩ := key (TangleMarking.colourTower_reverseComponent i M t' m')
    (TangleMarking.colourTower_reverseComponent i M t m).symm hg
  exact ⟨h₀, hL, f', a', b', hf', hg'⟩

section Conjugates

variable {C : Type*} [Category C] [Preadditive C] [Linear k C] {A A' B B' D D' Q Q' : C}
  (eA : A' = A) (eB : B' = B) (eD : D' = D)

omit [Preadditive C] [Linear k C] in
/-- A map that is conjugated to another is the conjugate of that back. -/
theorem eqToHom_conj_symm {f : A ⟶ B} {f' : A' ⟶ B'}
    (hf : f' = eqToHom eA ≫ f ≫ eqToHom eB.symm) : f = eqToHom eA.symm ≫ f' ≫ eqToHom eB := by
  subst eA eB hf
  simp

/-- Conjugates of commuting squares commute. -/
theorem exists_smul_conj_square (eQ : Q' = Q) {f : A ⟶ B} {f' : A' ⟶ B'} {g : B ⟶ D}
    {g' : B' ⟶ D'} {f₁ : A ⟶ Q} {f₁' : A' ⟶ Q'} {g₁ : Q ⟶ D} {g₁' : Q' ⟶ D'}
    (hf : f = eqToHom eA.symm ≫ f' ≫ eqToHom eB) (hg : g = eqToHom eB.symm ≫ g' ≫ eqToHom eD)
    (hf₁ : f₁ = eqToHom eA.symm ≫ f₁' ≫ eqToHom eQ)
    (hg₁ : g₁ = eqToHom eQ.symm ≫ g₁' ≫ eqToHom eD)
    (h : ∃ e : kˣ, f' ≫ g' = (e : k) • (f₁' ≫ g₁')) :
    ∃ e : kˣ, f ≫ g = (e : k) • (f₁ ≫ g₁) := by
  subst eA eB eD eQ hf hg hf₁ hg₁
  simpa using h

omit eA eB eD in
/-- Maps equal to conjugate maps read through conjugate identifications are conjugate. -/
theorem EqUpToUnit.of_annuli {X X' Y Y' Z Z' W W' : C} (eX : X' = X) (eY : Y' = Y) (eZ : Z' = Z)
    (eW : W' = W) (θ : X ≅ Z) (θ' : Y ≅ W) (θr : X' ≅ Z') (θr' : Y' ≅ W')
    (hθ : θr.hom = eqToHom eX ≫ θ.hom ≫ eqToHom eZ.symm)
    (hθ' : θr'.hom = eqToHom eY ≫ θ'.hom ≫ eqToHom eW.symm) {f : Y ⟶ X} {f' : Y' ⟶ X'}
    (hf : f' = eqToHom eY ≫ f ≫ eqToHom eX.symm) {P : W ⟶ Z} {P' : W' ⟶ Z'}
    (low : EqUpToUnit k P (θ'.inv ≫ f ≫ θ.hom)) (low' : EqUpToUnit k P' (θr'.inv ≫ f' ≫ θr.hom)) :
    EqUpToUnit k (P' ≫ eqToHom eZ) (eqToHom eW ≫ P) := by
  subst eX eY eZ eW hf
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hθ hθ' low' ⊢
  obtain rfl : θr = θ := Iso.ext hθ
  obtain rfl : θr' = θ' := Iso.ext hθ'
  exact low'.trans low.symm

/-- Conjugates of composites of three maps. -/
theorem exists_smul_conj_triple (eQ : Q' = Q) {f : A ⟶ Q} {f' : A' ⟶ Q'} {f₁ : A ⟶ B}
    {f₁' : A' ⟶ B'} {g : B ⟶ D} {g' : B' ⟶ D'} {g₁ : D ⟶ Q} {g₁' : D' ⟶ Q'}
    (hf₁ : f₁ = eqToHom eA.symm ≫ f₁' ≫ eqToHom eB)
    (hg : g = eqToHom eB.symm ≫ g' ≫ eqToHom eD) (hg₁ : g₁ = eqToHom eD.symm ≫ g₁' ≫ eqToHom eQ)
    (hf : f = eqToHom eA.symm ≫ f' ≫ eqToHom eQ)
    (h : ∃ e : kˣ, f' = (e : k) • (f₁' ≫ g' ≫ g₁')) :
    ∃ e : kˣ, f = (e : k) • (f₁ ≫ g ≫ g₁) := by
  subst eA eB eD eQ hf hf₁ hg hg₁
  simpa using h

omit eA eB eD in
/-- A map read at the same cables after a conjugate is conjugated. -/
theorem EqUpToUnit.of_top {X X' Y Y' Z Z' W : C} (eX : X' = X) (eY : Y' = Y) (eZ : Z' = Z)
    {β : Y ⟶ X} {β' : Y' ⟶ X'} {S : Y ⟶ Z} {S' : Y' ⟶ Z'}
    (hβ : β = eqToHom eY.symm ≫ β' ≫ eqToHom eX)
    (hS : S = eqToHom eY.symm ≫ S' ≫ eqToHom eZ) (E' : X' = W) (E : X = W) (E₂ : Z' = Z)
    {F : W ⟶ Z'} (h : EqUpToUnit k (β' ≫ eqToHom E' ≫ F) S') :
    EqUpToUnit k (β ≫ eqToHom E ≫ F ≫ eqToHom E₂) S := by
  subst eX eY eZ hβ hS E
  simpa using h

end Conjugates

namespace TangleMarking.IsBandSite

open ShiftedDottedTL (degree_cap)

variable {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r} {a₀ a' P₀ w : ℕ}
  (h : M.IsBandSite m i a₀ P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hr : (M.reverseComponent i).IsBandSite m i a' P₀)
  (hwr : ((M.reverseComponent i).siteLevel m i)[(M.reverseComponent i).besidePlace i P₀]? = some w)
  {q q' : ℕ → ℤ} {g₀ : ℤ} [CharZero k] {t : Fin r → ℤ} {s : ℤ}
  (hs : M.IsCutShift i t q q' (g₀ - s))

include h hw hr hwr hs

/-- **A ring closed at the straight level is the same in both diagrams**, up to a unit, the place
counted from the other side. -/
theorem eqUpToUnit_levelCap_reverse {N N' a b : ℕ} (hb : b = N - a)
    {R : h.bandLevel hw k q q' g₀ 0 s N' ⟶ h.bandLevel hw k q q' g₀ 0 s N}
    (hR : h.IsLevelCap hw k q q' g₀ 0 a R)
    {R' : hr.bandLevel hwr k q q' g₀ 0 s N' ⟶ hr.bandLevel hwr k q q' g₀ 0 s N}
    (hR' : hr.IsLevelCap hwr k q q' g₀ 0 b R')
    (E : hr.bandLevel hwr k q q' g₀ 0 s N' = h.bandLevel hw k q q' g₀ 0 s N')
    (E' : hr.bandLevel hwr k q q' g₀ 0 s N = h.bandLevel hw k q q' g₀ 0 s N) :
    EqUpToUnit k (R' ≫ eqToHom E') (eqToHom E ≫ R) := by
  obtain ⟨ha, hN', -⟩ := id hR
  obtain ⟨θf, hθf, -⟩ := h.exists_levelZeroFamily k hw N
  obtain ⟨θg, hθg, -⟩ := h.exists_levelZeroFamily k hw N'
  have := (hθf t q q' (g₀ - s) hs).1
  have := (hθg t q q' (g₀ - s) hs).1
  let θ : M.colourArrow k t (Function.update m i N) ≅ h.bandLevel hw k q q' g₀ 0 s N :=
    asIso (θf t q q' (g₀ - s) hs)
  let θ' : M.colourArrow k t (Function.update m i N') ≅ h.bandLevel hw k q q' g₀ 0 s N' :=
    asIso (θg t q q' (g₀ - s) hs)
  obtain ⟨f, hf⟩ := M.exists_isGenMap (k := k) DottedTLGen.cap (i := i) (a := a) (b := N - a)
    (t := t) (t' := t) (m := Function.update m i N') (m' := Function.update m i N)
    (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.degree]) fun l hl => ⟨rfl, by simp [hl]⟩
  obtain ⟨f', hf'⟩ := (M.reverseComponent i).exists_isGenMap (k := k) DottedTLGen.cap (i := i)
    (a := N - a) (b := a) (t := t) (t' := t) (m := Function.update m i N')
    (m' := Function.update m i N) (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    fun l hl => ⟨rfl, by simp [hl]⟩
  have flip := M.eqUpToUnit_annulusDeath_reverseComponent (i := i) (show N - a =
    Function.update m i N i - a by simp) hf hf'
  have eX : ∀ m₀ : Fin r → ℕ,
      (M.reverseComponent i).colourArrow k t m₀ = M.colourArrow k t m₀ := fun m₀ =>
    towerArrow_congr (colourTower_reverseComponent i M t m₀) _ _
  have hsr : (M.reverseComponent i).IsCutShift i t q q' (g₀ - s) := by
    simpa only [IsCutShift, point_reverseComponent, levelShift_reverseComponent] using hs
  have low := h.eqUpToUnit_levelCap_annulus hw hs (hθf t q q' (g₀ - s) hs).2
    (hθg t q q' (g₀ - s) hs).2 hf hR
  have low' := hr.eqUpToUnit_levelCap_annulus hwr hsr
    (h.isWindowIso_reverse hw hr hwr (eX _) E'.symm (hθf t q q' (g₀ - s) hs).2)
    (h.isWindowIso_reverse hw hr hwr (eX _) E.symm (hθg t q q' (g₀ - s) hs).2) hf' (hb ▸ hR')
  exact EqUpToUnit.of_conj (eX _) (eX _) E E' θ' θ low low' flip

variable {c : Fin r} (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (hci : c ≠ i)
  (hmc : m c = w) {m' : Fin r → ℕ} {a₁ a₁' : ℕ} (hm' : m' = Function.update m c (w + 2))
  (h₁ : M.IsBandSite m' i a₁ P₀)
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i P₀]? = some (w + 2))
  (hr₁ : (M.reverseComponent i).IsBandSite m' i a₁' P₀)
  (hwr₁ : ((M.reverseComponent i).siteLevel m' i)[(M.reverseComponent i).besidePlace i P₀]? =
    some (w + 2))

include hc hci hmc hm' h₁ hw₁ hr₁ hwr₁

omit [CharZero k] in
/-- **A ring of the component beside closed at the straight level** is the same in both
diagrams, up to a unit. -/
theorem eqUpToUnit_slidCap_reverse {p N : ℕ} (hpw : p ≤ w)
    {F : h₁.bandArrow hw₁ k q q' N 0 (g₀ - s) ⟶ h.bandArrow hw k q q' N 0 (g₀ - s)}
    (hF : h.IsSlidCap k hw h₁ hw₁ (c := c) q q' p F)
    {F' : hr₁.bandArrow hwr₁ k q q' N 0 (g₀ - s) ⟶ hr.bandArrow hwr k q q' N 0 (g₀ - s)}
    (hF' : hr.IsSlidCap k hwr hr₁ hwr₁ (c := c) q q' p F') :
    EqUpToUnit k (F' ≫ eqToHom (h.bandArrow_reverse hw hr hwr N 0 (g₀ - s)))
      (eqToHom (h₁.bandArrow_reverse hw₁ hr₁ hwr₁ N 0 (g₀ - s)) ≫ F) := by
  obtain ⟨hJ, hwJ, E, E', R, hR, rfl⟩ := hF
  obtain ⟨hJr, hwJr, Er, Er', R', hR', rfl⟩ := hF'
  obtain ⟨θf, hθf, -⟩ := h.exists_levelZeroFamily k hw N
  obtain ⟨θg, hθg, -⟩ := h₁.exists_levelZeroFamily k hw₁ N
  have := (hθf t q q' (g₀ - s) hs).1
  have := (hθg t q q' (g₀ - s) hs).1
  let θ : M.colourArrow k t (Function.update m i N) ≅ h.bandArrow hw k q q' N 0 (g₀ - s) :=
    asIso (θf t q q' (g₀ - s) hs)
  let θ' : M.colourArrow k t (Function.update m' i N) ≅ h₁.bandArrow hw₁ k q q' N 0 (g₀ - s) :=
    asIso (θg t q q' (g₀ - s) hs)
  have eX : ∀ m₀ : Fin r → ℕ,
      (M.reverseComponent i).colourArrow k t m₀ = M.colourArrow k t m₀ := fun m₀ =>
    towerArrow_congr (colourTower_reverseComponent i M t m₀) _ _
  obtain ⟨f, hf⟩ := M.exists_isGenMap (k := k) DottedTLGen.cap (i := c)
    (a := M.ringPlace c P₀ 0 (p - 0) (w - p)) (b := w - M.ringPlace c P₀ 0 (p - 0) (w - p))
    (t := t) (t' := t) (m := Function.update m' i N) (m' := Function.update m i N)
    (by simp [DottedTLGen.dom, ringPlace, hci, hm']; split_ifs <;> omega)
    (by simp [DottedTLGen.cod, ringPlace, hci, hmc]; split_ifs <;> omega)
    (by simp [DottedTLGen.degree]) fun l hl => ⟨rfl, by
      rcases eq_or_ne l i with rfl | hli
      · simp
      · simp [hm', hl, hli]⟩
  obtain ⟨fr, hg⟩ : ∃ g : (M.reverseComponent i).colourArrow k t (Function.update m' i N) ⟶
      (M.reverseComponent i).colourArrow k t (Function.update m i N),
      g = eqToHom (eX _) ≫ f ≫ eqToHom (eX _).symm := ⟨_, rfl⟩
  have hfr := IsDeathMovie.reverseComponent hci hf (g := fr) hg
  have hsr : (M.reverseComponent i).IsCutShift i t q q' (g₀ - s) := by
    simpa only [IsCutShift, point_reverseComponent, levelShift_reverseComponent] using hs
  obtain ⟨θr, hθr⟩ : ∃ θr : (M.reverseComponent i).colourArrow k t (Function.update m i N) ≅
      hr.bandArrow hwr k q q' N 0 (g₀ - s), θr.hom =
      eqToHom (eX _) ≫ θ.hom ≫ eqToHom (h.bandArrow_reverse hw hr hwr N 0 (g₀ - s)).symm :=
    exists_iso_eqToHom (eX _) (h.bandArrow_reverse hw hr hwr N 0 (g₀ - s)).symm θ
  obtain ⟨θr', hθr'⟩ : ∃ θr : (M.reverseComponent i).colourArrow k t (Function.update m' i N) ≅
      hr₁.bandArrow hwr₁ k q q' N 0 (g₀ - s), θr.hom =
      eqToHom (eX _) ≫ θ'.hom ≫ eqToHom (h₁.bandArrow_reverse hw₁ hr₁ hwr₁ N 0 (g₀ - s)).symm :=
    exists_iso_eqToHom (eX _) (h₁.bandArrow_reverse hw₁ hr₁ hwr₁ N 0 (g₀ - s)).symm θ'
  have hwin : IsWindowIso (2 * ((M.reverseComponent i).point i).1) 1 3 θr.hom := by
    rw [hθr]
    exact h.isWindowIso_reverse hw hr hwr (eX _) _ (hθf t q q' (g₀ - s) hs).2
  have hwin' : IsWindowIso (2 * ((M.reverseComponent i).point i).1) 1 3 θr'.hom := by
    rw [hθr']
    exact h₁.isWindowIso_reverse hw₁ hr₁ hwr₁ (eX _) _ (hθg t q q' (g₀ - s) hs).2
  have hcr : (M.reverseComponent i).point c = (((M.reverseComponent i).point i).1,
      (M.reverseComponent i).besidePlace i P₀) := by
    rw [point_reverseComponent, point_reverseComponent, besidePlace_reverse]
    exact hc
  rw [ringPlace_reverse, if_neg hci] at hR'
  have low := h.eqUpToUnit_slidCap_annulus hw hc hmc hm' h₁ hw₁ hci hJ hwJ hs rfl rfl θ θ'
    (hθf t q q' (g₀ - s) hs).2 (hθg t q q' (g₀ - s) hs).2 hf hR E E'
  have low' := hr.eqUpToUnit_slidCap_annulus hwr hcr hmc hm' hr₁ hwr₁ hci hJr hwJr hsr rfl rfl
    θr θr' hwin hwin' hfr hR' Er Er'
  exact EqUpToUnit.of_annuli _ _ _ _ θ θ' θr θr' hθr hθr' hg low low'

omit hs

/-- **The maps of a cap at the slid component from the reversed diagram**: those there read at the
same cables, with the caps at the free parallels read there; the last saddle back and the ring of
the band sum closed there are the last step. -/
theorem exists_slidCapMaps_reverse {qr qr' : ℕ → ℤ} (eq : qr = q) (eq' : qr' = q') {p : ℕ}
    (hpw : p ≤ w) (g₀ : ℤ) (hcut : ∀ x : ℤ, ∃ τ, M.IsCutShift i τ q q' (g₀ - x)) :
    ∃ (K : ∀ (j : ℕ) (t : ℤ) (n : ℕ),
        h₁.bandLevel hw₁ k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n)
      (S : ∀ (j : ℕ) {t s : ℤ} {n n' : ℕ}, t - s = 1 → n' + 1 = n →
        (h₁.bandLevel hw₁ k q q' g₀ (j + 1) t n ⟶ h.bandLevel hw k q q' g₀ j s n'))
      (G : ∀ (j : ℕ) (t : ℤ) (a b : ℕ) {n l : ℕ}, a + DottedTLGen.cap.dom + b = n →
        a + DottedTLGen.cap.cod + b = l →
        (h₁.bandLevel hw₁ k q q' g₀ j t n ⟶ h₁.bandLevel hw₁ k q q' g₀ j t l)),
      (∀ (t : ℤ) {a b n l : ℕ} (hn : a + DottedTLGen.cap.dom + b = n)
        (hl : a + DottedTLGen.cap.cod + b = l),
        ∃ e : kˣ, G 0 t a b hn hl = (e : k) •
          h₁.levelGen hw₁ k q q' g₀ 0 .cap a b (t := t) (s := t) hn hl (degree_cap t)) ∧
      (∀ j < w + 2, ∀ {t s : ℤ} {a b n n' l l' : ℕ} (ht : t - s = 1) (hn₁ : n + 1 = n')
        (hl₁ : l + 1 = l') (hn : a + DottedTLGen.cap.dom + b = n)
        (hl : a + DottedTLGen.cap.cod + b = l) (hn' : a + 1 + DottedTLGen.cap.dom + b = n')
        (hl' : a + 1 + DottedTLGen.cap.cod + b = l'),
        ∃ e : kˣ, h₁.levelBack hw₁ k q q' g₀ j ht hn₁ ≫ G (j + 1) s a b hn hl =
          (e : k) • (G j t (a + 1) b hn' hl' ≫ h₁.levelBack hw₁ k q q' g₀ j ht hl₁)) ∧
      (∀ t n F, h.IsSlidCap k hw h₁ hw₁ (c := c) q q' p F → EqUpToUnit k (K 0 t n) F) ∧
      (∀ j < p, ∀ {t s : ℤ} {n n' : ℕ} (ht : t - s = 1) (hn : n + 1 = n'),
        ∃ e : kˣ, h₁.levelBack hw₁ k q q' g₀ j ht hn ≫ K (j + 1) s n =
          (e : k) • (K j t n' ≫ h.levelBack hw k q q' g₀ j ht hn)) ∧
      (∀ {t s : ℤ} {n n₁ n' b : ℕ} (ht : t - s = 1) (hn : n' + 1 = n) (hn₁ : n + 1 = n₁)
        (h₂ : 0 + DottedTLGen.cap.dom + b = n₁) (h₃ : 0 + DottedTLGen.cap.cod + b = n'),
        ∃ e : kˣ, S p ht hn = (e : k) • (h₁.levelDown hw₁ k q q' g₀ p ht hn₁ ≫
          G p s 0 b h₂ h₃ ≫ K p s n')) ∧
      (∀ j, p ≤ j → j < w → ∀ {t t₁ s : ℤ} {n l l' : ℕ} (ht : t - t₁ = 1) (hs : t₁ - s = 1)
        (hn : l + 1 = n) (hl : l' + 1 = l),
        ∃ e : kˣ, h₁.levelBack hw₁ k q q' g₀ (j + 1) ht hn ≫ S (j + 1) hs hl =
          (e : k) • (S j ht hn ≫ h.levelBack hw k q q' g₀ j hs hl)) ∧
      ∀ {t s : ℤ} {n n' l : ℕ} (ht : t - s = 1) (hn : n' + 1 = n) (hl : l + 1 = n)
        (E : h₁.bandLevel hw₁ k q q' g₀ (w + 2) s l =
          hr₁.bandArrow hwr₁ k qr qr' (n' + w + 2) (w + 2) (g₀ - s))
        (E' : hr.bandLevel hwr k qr qr' g₀ w s n' = h.bandLevel hw k q q' g₀ w s n')
        {F : hr₁.bandArrow hwr₁ k qr qr' (n' + w + 2) (w + 2) (g₀ - s) ⟶
          hr.bandLevel hwr k qr qr' g₀ w s n'},
        hr.IsBandSumRingDeath k hwr hr₁ hwr₁ (c := c) qr qr' p (n' + w) F →
          EqUpToUnit k
            (h₁.levelBack hw₁ k q q' g₀ (w + 1) ht hl ≫ eqToHom E ≫ F ≫ eqToHom E')
            (S w ht hn) := by
  subst qr qr'
  have hcr : (M.reverseComponent i).point c = (((M.reverseComponent i).point i).1,
      (M.reverseComponent i).besidePlace i P₀) := by
    rw [point_reverseComponent, point_reverseComponent, besidePlace_reverse]
    exact hc
  obtain ⟨K, S, hK₀, hK, hMp, hM, htop⟩ := hr.exists_slidCapMaps hwr hcr hci hmc hm' hr₁ hwr₁
    (k := k) (q := q) (q' := q') hpw g₀
  let eL := fun (j : ℕ) (t : ℤ) (n : ℕ) => h.bandArrow_reverse hw hr hwr (k := k) (q := q)
    (q' := q') (n + j) j (g₀ - t)
  let eL₁ := fun (j : ℕ) (t : ℤ) (n : ℕ) => h₁.bandArrow_reverse hw₁ hr₁ hwr₁ (k := k) (q := q)
    (q' := q') (n + j) j (g₀ - t)
  have back₁ : ∀ (j : ℕ) {t s : ℤ} {n n' : ℕ} (ht : t - s = 1) (hn : n + 1 = n'), j < w + 2 →
      h₁.levelBack hw₁ k q q' g₀ j ht hn = eqToHom (eL₁ j t n').symm ≫
        hr₁.levelBack hwr₁ k q q' g₀ j ht hn ≫ eqToHom (eL₁ (j + 1) s n) :=
    fun j {t s n n'} ht hn hj => eqToHom_conj_symm (eL₁ j t n') (eL₁ (j + 1) s n)
      (h₁.bandSaddle_reverse' hw₁ hr₁ hwr₁ (show n' + j = n + (j + 1) by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
  refine ⟨fun j t n => eqToHom (eL₁ j t n).symm ≫ K j t n ≫ eqToHom (eL j t n),
    fun j {t s n n'} ht hn => eqToHom (eL₁ (j + 1) t n).symm ≫ S j ht hn ≫ eqToHom (eL j s n'),
    fun j t a b {n l} hn hl => eqToHom (eL₁ j t n).symm ≫
      hr₁.levelGen hwr₁ k q q' g₀ j .cap a b (t := t) (s := t) hn hl (degree_cap t) ≫
        eqToHom (eL₁ j t l),
    fun t {a b n l} hn hl => ?_,
    fun j hj {t s a b n n' l l'} ht hn₁ hl₁ hn hl hn' hl' => ?_,
    fun t n F hF => ?_,
    fun j hj {t s n n'} ht hn => ?_,
    fun {t s n n₁ n' b} ht hn hn₁ h₂ h₃ => ?_,
    fun j hpj hjw {t t₁ s n l l'} ht hs hn hl => ?_,
    fun {t s n n' l} ht hn hl E E' {F} hF => ?_⟩
  · obtain ⟨τ, hτ⟩ := hcut t
    have key := (h₁.eqUpToUnit_levelCap_reverse hw₁ hr₁ hwr₁ hτ (a := M.ringPlace i P₀ 0 a b)
      (b := (M.reverseComponent i).ringPlace i P₀ 0 a b) (N := l) (N' := n)
      (by rw [ringPlace_reverse, if_pos rfl]
          simp only [DottedTLGen.cod] at hl
          omega)
      (h₁.isLevelCap_levelGen_cap hw₁ (Nat.zero_le _) hn hl (degree_cap t))
      (hr₁.isLevelCap_levelGen_cap hwr₁ (Nat.zero_le _) hn hl (degree_cap t)) (eL₁ 0 t n)
      (eL₁ 0 t l)).comp_left (eqToHom (eL₁ 0 t n).symm)
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at key
    exact key
  · exact exists_smul_conj_square (eL₁ j t n') (eL₁ (j + 1) s n) (eL₁ (j + 1) s l) (eL₁ j t l')
      (back₁ j ht hn₁ hj) rfl rfl (back₁ j ht hl₁ hj)
      (hr₁.exists_levelCap_back hwr₁ hj ht hn₁ hl₁ hn hl hn' hl')
  · obtain ⟨τ, hτ⟩ := hcut t
    have key := (h.eqUpToUnit_slidCap_reverse hw hr hwr hτ hc hci hmc hm' h₁ hw₁ hr₁ hwr₁
      (N := n + 0) hpw hF (hK₀ t n)).comp_left (eqToHom (eL₁ 0 t n).symm)
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at key
    exact key
  · exact exists_smul_conj_square (eL₁ j t n') (eL₁ (j + 1) s n) (eL (j + 1) s n) (eL j t n')
      (back₁ j ht hn (by omega)) rfl rfl
      (eqToHom_conj_symm (eL j t n') (eL (j + 1) s n)
        (h.bandSaddle_reverse' hw hr hwr (show n' + j = n + (j + 1) by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))) (hK j hj ht hn)
  · simp only [DottedTLGen.cod] at h₃
    exact exists_smul_conj_triple (eL₁ (p + 1) t n) (eL₁ p s n₁) (eL₁ p s n') (eL p s n')
      (eqToHom_conj_symm (eL₁ (p + 1) t n) (eL₁ p s n₁) (h₁.bandSaddle_reverse' hw₁ hr₁ hwr₁
        (show n + (p + 1) = n₁ + p by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)))
      rfl rfl rfl (hMp ht hn hn₁ h₂ (by simpa [DottedTLGen.cod] using h₃))
  · exact exists_smul_conj_square (eL₁ (j + 1) t n) (eL₁ (j + 1 + 1) t₁ l) (eL (j + 1) s l')
      (eL j t₁ l) (back₁ (j + 1) ht hn (by omega)) rfl rfl
      (eqToHom_conj_symm (eL j t₁ l) (eL (j + 1) s l')
        (h.bandSaddle_reverse' hw hr hwr (show l + j = l' + (j + 1) by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))) (hM j hpj hjw ht hs hn hl)
  · exact EqUpToUnit.of_top (eL₁ (w + 1 + 1) s l) (eL₁ (w + 1) t n) (eL w s n')
      (back₁ (w + 1) ht hl (by omega)) rfl
      ((eL₁ (w + 1 + 1) s l).trans E) E E' (htop ht hn hl _ hF)

end TangleMarking.IsBandSite

end FoamCat

end

/-
The cap at the slid component of a band sum passes the map forth, whichever way the band turns.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCapReversed
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCupCases

/-!
# The cap at the slid component in both cases of a band

In a band sum whose push-off runs against the component slid over, the cap at the slid component
is the ring of the band sum closed at the levels of all caps, so it passes the map forth of the
levels.  If the push-off runs along it, the diagrams with that component run the other way are of
the first kind, top cuts carry the cap there, and the maps of the levels may be read there.

## Main definitions

* `FoamCat.BandFrame.HasBandSumRingDeaths`: caps at the slid component are rings of the band sum
  closed.
* `FoamCat.BandFrame.HasCarriedCaps`: top cuts carry them to the reversed diagrams.

## Main results

* `FoamCat.BandFrame.exists_slidCap_of_rings`: **the cap passes the map forth**.
-/

open CategoryTheory CategoryTheory.Limits BarNatan Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat

/-- A ring closed at two identifications, read at two others that carry it. -/
theorem EqUpToUnit.of_carried_inv {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X X' Y Y' L L' R R' Q : C} (eT : L = R) (eT' : L' = R') (θ : X ≅ L)
    (θ' : X' ≅ L') (η : Y ≅ R) (η' : Y' ≅ R') (eR : R = Q) (e : L = Q) (e₁ : R' = L')
    {f : X ⟶ X'} {g : Y ⟶ Y'} {F : Q ⟶ R'}
    (carry : EqUpToUnit k (f ≫ θ'.hom ≫ eqToHom eT' ≫ η'.inv)
      (θ.hom ≫ eqToHom eT ≫ η.inv ≫ g))
    (ring : EqUpToUnit k (eqToHom eR.symm ≫ η.inv ≫ g) (F ≫ η'.inv)) :
    EqUpToUnit k (eqToHom e.symm ≫ θ.inv ≫ f) (F ≫ eqToHom e₁ ≫ θ'.inv) := by
  subst eT eT' eR
  simp only [eqToHom_refl, Category.id_comp] at carry ring ⊢
  have h := ((carry.trans (ring.comp_left θ.hom)).comp_left θ.inv).comp_right (η'.hom ≫ θ'.inv)
  simpa using h

namespace BandFrame

variable {k : Type} [Field k] {n : ℕ} {u v : List Bool}

/-- **Caps at the slid component are rings of the band sum closed** at the levels of all caps, read
through top cuts. -/
def HasBandSumRingDeaths {T T' : FramedTangle (n + 1) u v}
    {i : Fin (n + 1)} {J : Option (Fin (n + 1))} {side flip : Bool} {j₀ d : ℕ}
    {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand (n + 1)}
    {posZ posW placeZ placeY : ℕ}
    (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
    (M : TangleMarking T) (hi : M.point i = (j₀, posW))
    (hJ : ∀ c, J = some c → M.point c = (j₀, posZ)) (k : Type) [Field k] : Prop :=
  ∀ (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a (min posZ posW))
    (hwidth : ∀ m : Fin (n + 1) → ℕ,
      (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some (cableBase m J))
    (θ₁ : ∀ t μ x N, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t)
        (i.insertNth N μ) ≅ TangleMarking.ladderLevel (k := k) hsite hwidth t μ
          (cableBase (i.insertNth 0 μ) J) x N),
    (∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom)) →
  ∀ (j : Fin n), some (i.succAbove j) = J → ∀ (t t₁ : Fin n → ℤ), t₁ = t →
  ∀ (μ : Fin n → ℕ) (a b : ℕ), a + DottedTLGen.cap.dom + b = μ j →
  let μ₁ := Function.update μ j (a + DottedTLGen.cap.cod + b)
  let W := cableBase (i.insertNth 0 μ₁) J
  ∀ (x : ℤ) (m : ℕ)
    (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth m μ) ⟶
      (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t₁) (i.insertNth m μ₁)),
    (F.pushedMarking M hi hJ).IsGenMap DottedTLGen.cap (i.succAbove j) a
      (i.insertNth x t) (i.insertNth x t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
  ∀ (hw₂ : (M.siteLevel (i.insertNth 0 μ) i)[M.besidePlace i (min posZ posW)]? = some (W + 2))
    (e : TangleMarking.ladderLevel (k := k) hsite hwidth t μ
        (cableBase (i.insertNth 0 μ) J) x m =
      (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow hw₂ k
        (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) (m + W + 2)
        (W + 2) (0 - x)),
    ∃ R, (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).IsBandSumRingDeath k (hwidth _)
        (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) hw₂ (c := i.succAbove j)
        (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁))
        (M.ringPlace (i.succAbove j) (min posZ posW) 0 a b) (m + W) R ∧
      EqUpToUnit k (eqToHom e.symm ≫ (θ₁ t μ x m).inv ≫ f) (R ≫ (θ₁ t₁ μ₁ x m).inv)

variable {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand (n + 1)}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a (min posZ posW))
  (hwidth : ∀ m : Fin (n + 1) → ℕ,
    (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some (cableBase m J))

include F hi hJ

variable (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    TangleMarking.ladderLevel (k := k) hsite hwidth t μ 0 x N)
  (θ₁ : ∀ t μ x N, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)

/-- **Caps at the slid component are carried** to those of the band in the reversed diagrams by
top cuts. -/
def HasCarriedCaps : Prop :=
  ∀ (hsiter : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i →
    (M.reverseComponent i).IsBandSite m i a (min posZ posW))
  (hwidthr : ∀ m : Fin (n + 1) → ℕ, ((M.reverseComponent i).siteLevel m i)[
    (M.reverseComponent i).besidePlace i (min posZ posW)]? = some (cableBase m J))
  (θr : ∀ t μ x N, (F.reverseComponent.pushedMarking (M.reverseComponent i)
      ((TangleMarking.point_reverseComponent i M i).trans hi)
      (point_reverse_slid M hJ)).colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    TangleMarking.ladderLevel (k := k) hsiter hwidthr t μ
      (cableBase (i.insertNth 0 μ) J) x N),
  (∀ t μ x N, F.reverseComponent.IsTopCut (M.reverseComponent i)
    ((TangleMarking.point_reverseComponent i M i).trans hi) (point_reverse_slid M hJ)
    (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidthr _) (i.insertNth x t) N
    (eqToHom (by rw [Fin.update_insertNth]) ≫ (θr t μ x N).hom)) →
  ∀ (j : Fin n), some (i.succAbove j) = J → ∀ (t t₁ : Fin n → ℤ), t₁ = t →
  ∀ (μ : Fin n → ℕ) (a b : ℕ), a + DottedTLGen.cap.dom + b = μ j → ∀ (x : ℤ) (m : ℕ),
  let μ₁ := Function.update μ j (a + DottedTLGen.cap.cod + b)
  ∀ (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth m μ) ⟶
      (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t₁) (i.insertNth m μ₁))
    (fr : (F.reverseComponent.pushedMarking (M.reverseComponent i)
        ((TangleMarking.point_reverseComponent i M i).trans hi)
        (point_reverse_slid M hJ)).colourArrow k (i.insertNth x t) (i.insertNth m μ) ⟶
      (F.reverseComponent.pushedMarking (M.reverseComponent i)
        ((TangleMarking.point_reverseComponent i M i).trans hi)
        (point_reverse_slid M hJ)).colourArrow k (i.insertNth x t₁) (i.insertNth m μ₁)),
    (F.pushedMarking M hi hJ).IsGenMap DottedTLGen.cap (i.succAbove j) a
      (i.insertNth x t) (i.insertNth x t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
    (F.reverseComponent.pushedMarking (M.reverseComponent i)
      ((TangleMarking.point_reverseComponent i M i).trans hi)
      (point_reverse_slid M hJ)).IsGenMap DottedTLGen.cap (i.succAbove j) a
      (i.insertNth x t) (i.insertNth x t₁) (i.insertNth m μ) (i.insertNth m μ₁) fr →
  ∀ (eT : TangleMarking.ladderLevel (k := k) hsite hwidth t μ
        (cableBase (i.insertNth 0 μ) J) x m =
      TangleMarking.ladderLevel (k := k) hsiter hwidthr t μ
        (cableBase (i.insertNth 0 μ) J) x m)
    (eT₁ : TangleMarking.ladderLevel (k := k) hsite hwidth t₁ μ₁
        (cableBase (i.insertNth 0 μ₁) J) x m =
      TangleMarking.ladderLevel (k := k) hsiter hwidthr t₁ μ₁
        (cableBase (i.insertNth 0 μ₁) J) x m),
  EqUpToUnit k (f ≫ (θ₁ t₁ μ₁ x m).hom ≫ eqToHom eT₁ ≫ (θr t₁ μ₁ x m).inv)
    ((θ₁ t μ x m).hom ≫ eqToHom eT ≫ (θr t μ x m).inv ≫ fr)

/-- **The cap of the band sum is the ring closed in the reversed diagrams** where it is there and
top cuts carry it. -/
theorem exists_ringDeath_carried
    (hsiter : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i →
      (M.reverseComponent i).IsBandSite m i a (min posZ posW))
    (hwidthr : ∀ m : Fin (n + 1) → ℕ, ((M.reverseComponent i).siteLevel m i)[
      (M.reverseComponent i).besidePlace i (min posZ posW)]? = some (cableBase m J))
    (θr : ∀ t μ x N, (F.reverseComponent.pushedMarking (M.reverseComponent i)
        ((TangleMarking.point_reverseComponent i M i).trans hi)
        (point_reverse_slid M hJ)).colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      TangleMarking.ladderLevel (k := k) hsiter hwidthr t μ
        (cableBase (i.insertNth 0 μ) J) x N)
    (hcutr : ∀ t μ x N, F.reverseComponent.IsTopCut (M.reverseComponent i)
      ((TangleMarking.point_reverseComponent i M i).trans hi) (point_reverse_slid M hJ)
      (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidthr _) (i.insertNth x t) N
      (eqToHom (by rw [Fin.update_insertNth]) ≫ (θr t μ x N).hom))
    (hring : F.reverseComponent.HasBandSumRingDeaths (M.reverseComponent i)
      ((TangleMarking.point_reverseComponent i M i).trans hi) (point_reverse_slid M hJ) k)
    (hcarry : F.HasCarriedCaps M hi hJ hsite hwidth θ₁)
    {j : Fin n} (hj : some (i.succAbove j) = J) (t : Fin n → ℤ) {t₁ : Fin n → ℤ} (ht : t₁ = t)
    (μ : Fin n → ℕ) (a b : ℕ) (hn : a + DottedTLGen.cap.dom + b = μ j) :
    let μ₁ := Function.update μ j (a + DottedTLGen.cap.cod + b)
    let w := cableBase (i.insertNth 0 μ₁) J
    let M₂ := M.reverseComponent i
    ∀ (y : ℤ) (N : ℕ)
      (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth y t) (i.insertNth N μ) ⟶
        (F.pushedMarking M hi hJ).colourArrow k (i.insertNth y t₁) (i.insertNth N μ₁)),
      (F.pushedMarking M hi hJ).IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth y t)
        (i.insertNth y t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
    ∀ (hw₂ : (M₂.siteLevel (i.insertNth 0 μ) i)[M₂.besidePlace i (min posZ posW)]? = some (w + 2))
      (e : TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) y N =
        (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow hw₂ k
          (M₂.ladderShift i (i.insertNth 0 t₁)) (M₂.ladderShift' i (i.insertNth 0 t₁))
          (N + w + 2) (w + 2) (0 - y))
      (e₁ : TangleMarking.ladderLevel (k := k) hsiter hwidthr t₁ μ₁ w y N =
        TangleMarking.ladderLevel (k := k) hsite hwidth t₁ μ₁ w y N),
    ∃ F, (hsiter (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).IsBandSumRingDeath k (hwidthr _)
        (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)) hw₂ (c := i.succAbove j)
        (M₂.ladderShift i (i.insertNth 0 t₁)) (M₂.ladderShift' i (i.insertNth 0 t₁))
        (M₂.ringPlace (i.succAbove j) (min posZ posW) 0 a b) (N + w) F ∧
      EqUpToUnit k (eqToHom e.symm ≫ (θ₁ t μ y N).inv ≫ f)
        (F ≫ eqToHom e₁ ≫ (θ₁ t₁ μ₁ y N).inv) := by
  intro μ₁ w M₂ y N f hf hw₂ e e₁
  obtain ⟨hn', hm', -, ho'⟩ := TangleMarking.genPlace_insertNth (i := i) (t := t)
    DottedTLGen.cap a b hn y N
  obtain ⟨fr, hfr⟩ := (F.reverseComponent.pushedMarking (M.reverseComponent i)
    ((TangleMarking.point_reverseComponent i M i).trans hi)
    (point_reverse_slid M hJ)).exists_isGenMap (k := k) DottedTLGen.cap
    (t := i.insertNth y t) (t' := i.insertNth y t₁) (m := i.insertNth N μ)
    (m' := i.insertNth N μ₁) hn' hm'
    (by subst ht; simp [DottedTLGen.degree]) fun l hl => ⟨by rw [ht], (ho' l hl).2⟩
  have hw : cableBase (i.insertNth 0 μ) J = w + 2 := by
    simp only [DottedTLGen.dom] at hn
    simp only [w, μ₁, TangleMarking.cableBase_insertNth_slid hj, Function.update_self,
      DottedTLGen.cod]
    omega
  subst ht
  have eR : TangleMarking.ladderLevel (k := k) hsiter hwidthr t₁ μ
      (cableBase (i.insertNth 0 μ) J) y N =
      (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow hw₂ k
        (M₂.ladderShift i (i.insertNth 0 t₁)) (M₂.ladderShift' i (i.insertNth 0 t₁))
        (N + w + 2) (w + 2) (0 - y) :=
    towerArrow_congr (by rw [hw, Nat.add_assoc]) _ _
  obtain ⟨R, hR, hθ⟩ := hring hsiter hwidthr θr hcutr j hj t₁ t₁ rfl μ a b hn y N fr hfr hw₂ eR
  exact ⟨R, hR, EqUpToUnit.of_carried_inv (e.trans eR.symm) e₁.symm _ _ _ _ eR e e₁
    (hcarry hsiter hwidthr θr hcutr j hj t₁ t₁ rfl μ a b hn y N f fr hf hfr (e.trans eR.symm)
      e₁.symm) hθ⟩

variable {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
  (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m)
  (e' : ∀ t m, Φ'.obj (powerTuple k t m) ≅ (F.pushedMarking M hi hJ).cableObj k t m)

/-- **The cap at the slid component passes the map forth** of the levels of a slide, for every
band. -/
theorem exists_slidCap_of_rings [CharZero k]
    (hwin : ∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom)
    (hcut : ∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom))
    (hring : flip = false → F.HasBandSumRingDeaths M hi hJ k)
    (hringr : flip = true → F.reverseComponent.HasBandSumRingDeaths (M.reverseComponent i)
      ((TangleMarking.point_reverseComponent i M i).trans hi) (point_reverse_slid M hJ) k)
    (hcarry : flip = true → F.HasCarriedCaps M hi hJ hsite hwidth θ₁)
    (hbot) (htop) (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ') (he : M.IsSatelliteAt Φ e)
    (he' : (F.pushedMarking M hi hJ).IsSatelliteAt Φ' e') {j : Fin n}
    (hj : some (i.succAbove j) = J) (t : Fin n → ℤ) (μ : Fin n → ℕ) (a b : ℕ)
    (hn : a + DottedTLGen.cap.dom + b = μ j) (m : ℕ) :
    let t₁ := Function.update t j (t j - DottedTLGen.cap.degree)
    let μ₁ := Function.update μ j (a + DottedTLGen.cap.cod + b)
    let L := TangleMarking.slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop
    ∃ c : kˣ, (DottedTLGen.cap = DottedTLGen.dot → c = 1) ∧
      ∀ {Z : Ind (TangleHomotopyCategory k (u.length + v.length))}
        (h : ∀ l, (indLine i Φ t₁ μ₁).obj (strandPower k l) ⟶ Z),
      IsStepCocone (indLine i Φ t₁ μ₁) h →
      Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
          ((otherPlaces _ i).map (tupleGen DottedTLGen.cap t μ j a b hn)) ≫
          bandFwd L t₁ μ₁ m) ≫
          h (m + cableBase (i.insertNth 0 μ₁) J) =
        (c : k) • (Ind.yoneda.map (bandFwd L t μ m ≫
          ((insertPowers i Φ).obj (strandPower k (m + cableBase (i.insertNth 0 μ) J))).map
            ((otherPlaces _ i).map (tupleGen DottedTLGen.cap t μ j a b hn))) ≫
              h (m + cableBase (i.insertNth 0 μ) J)) := by
  cases flip with
  | false =>
    exact TangleMarking.exists_slidCap_of_top hsite hwidth e e' θ₀ θ₁ hwin hbot htop hΦ hΦ' he he'
      hj (F.point_slid M hi hJ hj) t μ a b hn m fun y N f hf hw₂ eT =>
        hring rfl hsite hwidth θ₁ hcut j hj t _ (by simp [DottedTLGen.degree]) μ a b hn y N f hf
          hw₂ eT
  | true =>
    have hi₂ : (M.reverseComponent i).point i = (j₀, posW) :=
      (TangleMarking.point_reverseComponent i M i).trans hi
    have hsiter : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i →
        (M.reverseComponent i).IsBandSite m i a (min posZ posW) := fun _ _ ha =>
      F.reverseComponent.isBandSite (M.reverseComponent i) hi₂ ha
    have hwidthr := F.reverseComponent.siteLevel_beside (M.reverseComponent i) hi₂
    obtain ⟨θr, hcutr, -⟩ := F.reverseComponent.exists_topCuts (k := k) (M.reverseComponent i) hi₂
      (point_reverse_slid M hJ) hsiter hwidthr
    exact TangleMarking.exists_slidCap_of_top_reverse hsite hwidth hsiter hwidthr e e' θ₀ θ₁ hwin
      hbot htop hΦ hΦ' he he' hj (F.point_slid M hi hJ hj) t μ a b hn m
      (F.exists_ringDeath_carried M hi hJ hsite hwidth θ₁ hsiter hwidthr θr hcutr
        (hringr rfl) (hcarry rfl) hj t (by simp [DottedTLGen.degree]) μ a b hn)

end BandFrame

end FoamCat

end

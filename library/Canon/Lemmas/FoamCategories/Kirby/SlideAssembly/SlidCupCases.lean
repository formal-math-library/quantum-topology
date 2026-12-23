/-
The cup at the slid component of a band sum passes the map forth, whichever way the band turns.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedMarking
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidFlip
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidTop
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlideEnds

/-!
# The cup at the slid component in both cases of a band

In a band sum whose push-off runs against the component slid over, the cup at the slid component
is the ring of the band sum at the levels of all caps, so it passes the map forth of the levels.
If the push-off runs along it, the diagrams with that component run the other way are of the
first kind.  Read through the two top cuts the cup is the cup there, and the rest of the square
does not see the direction.

## Main definitions

* `FoamCat.BandFrame.HasBandSumRings`: cups at the slid component are rings of the band sum.
* `FoamCat.BandFrame.HasCarriedCups`: top cuts carry them to the reversed diagrams.

## Main results

* `FoamCat.BandFrame.exists_slidTop_of_rings`: **the top square of the cup**, for every band.
* `FoamCat.BandFrame.exists_slidCup_of_rings`: **the cup passes the map forth**.
-/

open CategoryTheory CategoryTheory.Limits BarNatan Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat

/-- A square carried along two identifications. -/
theorem EqUpToUnit.of_carried {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X X' Y Y' L L' R R' Z : C} (eT : L = R) (eT' : L' = R') (θ : X ≅ L) (θ' : X' ≅ L')
    (η : Y ≅ R) (η' : Y' ≅ R') {f : X ⟶ X'} {g : Y ⟶ Y'} {S : R' ⟶ Z} {G : R ⟶ Z}
    (carry : EqUpToUnit k (f ≫ θ'.hom ≫ eqToHom eT' ≫ η'.inv)
      (θ.hom ≫ eqToHom eT ≫ η.inv ≫ g))
    (top : EqUpToUnit k (g ≫ η'.hom ≫ S) (η.hom ≫ G)) :
    EqUpToUnit k (f ≫ θ'.hom ≫ eqToHom eT' ≫ S) (θ.hom ≫ eqToHom eT ≫ G) := by
  have h₁ := carry.comp_right (η'.hom ≫ S)
  have h₂ := top.comp_left (θ.hom ≫ eqToHom eT ≫ η.inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h₁ h₂
  exact h₁.trans h₂

namespace BandFrame

variable {k : Type} [Field k] {n : ℕ} {u v : List Bool}

/-- **Cups at the slid component are rings of the band sum** at the levels of all caps, read
through top cuts. -/
def HasBandSumRings {T T' : FramedTangle (n + 1) u v}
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
  ∀ (μ : Fin n → ℕ) (a b : ℕ), a + DottedTLGen.cup.dom + b = μ j → ∀ (m : ℕ),
  let μ₁ := Function.update μ j (a + DottedTLGen.cup.cod + b)
  let W := cableBase (i.insertNth 0 μ) J
  ∀ f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth (-(m : ℤ)) t) (i.insertNth m μ) ⟶
      (F.pushedMarking M hi hJ).colourArrow k (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ₁),
    (F.pushedMarking M hi hJ).IsGenMap DottedTLGen.cup (i.succAbove j) a
      (i.insertNth (-(m : ℤ)) t) (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ)
      (i.insertNth m μ₁) f →
  ∀ (hw₂ : (M.siteLevel (i.insertNth 0 μ₁) i)[M.besidePlace i (min posZ posW)]? = some (W + 2))
    (e : TangleMarking.ladderLevel (k := k) hsite hwidth t₁ μ₁
        (cableBase (i.insertNth 0 μ₁) J) (-(m : ℤ)) m =
      (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).bandArrow hw₂ k
        (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) (m + W + 2)
        (W + 2) (0 - -(m : ℤ))),
    ∃ R, (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).IsBandSumRing k (hwidth _)
        (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) hw₂ (c := i.succAbove j)
        (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
        (M.ringPlace (i.succAbove j) (min posZ posW) 0 a b) (m + W) R ∧
      EqUpToUnit k (f ≫ (θ₁ t₁ μ₁ (-(m : ℤ)) m).hom ≫ eqToHom e)
        ((θ₁ t μ (-(m : ℤ)) m).hom ≫ R)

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

/-- The mark of the slid component is beside the band. -/
theorem point_slid {j : Fin n} (hj : some (i.succAbove j) = J) :
    M.point (i.succAbove j) = ((M.point i).1, M.besidePlace i (min posZ posW)) := by
  rw [hi, F.besidePlace_eq M hi]
  exact hJ _ hj.symm

omit F hi hJ in
/-- The marks in the reversed diagram. -/
theorem point_reverse_slid (hJ : ∀ c, J = some c → M.point c = (j₀, posZ)) (c : Fin (n + 1))
    (hc : J = some c) : (M.reverseComponent i).point c = (j₀, posZ) :=
  (TangleMarking.point_reverseComponent i M c).trans (hJ c hc)

variable (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    TangleMarking.ladderLevel (k := k) hsite hwidth t μ 0 x N)
  (θ₁ : ∀ t μ x N, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)

/-- **Cups at the slid component are carried** to those of the band in the reversed diagrams by
top cuts. -/
def HasCarriedCups : Prop :=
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
  ∀ (μ : Fin n → ℕ) (a b : ℕ), a + DottedTLGen.cup.dom + b = μ j → ∀ (x : ℤ) (m : ℕ),
  let μ₁ := Function.update μ j (a + DottedTLGen.cup.cod + b)
  ∀ (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth m μ) ⟶
      (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t₁) (i.insertNth m μ₁))
    (fr : (F.reverseComponent.pushedMarking (M.reverseComponent i)
        ((TangleMarking.point_reverseComponent i M i).trans hi)
        (point_reverse_slid M hJ)).colourArrow k (i.insertNth x t) (i.insertNth m μ) ⟶
      (F.reverseComponent.pushedMarking (M.reverseComponent i)
        ((TangleMarking.point_reverseComponent i M i).trans hi)
        (point_reverse_slid M hJ)).colourArrow k (i.insertNth x t₁) (i.insertNth m μ₁)),
    (F.pushedMarking M hi hJ).IsGenMap DottedTLGen.cup (i.succAbove j) a
      (i.insertNth x t) (i.insertNth x t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
    (F.reverseComponent.pushedMarking (M.reverseComponent i)
      ((TangleMarking.point_reverseComponent i M i).trans hi)
      (point_reverse_slid M hJ)).IsGenMap DottedTLGen.cup (i.succAbove j) a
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

/-- **The cup of the band sum at the slid component and the saddles out**, for every band: rings
of the band sum where the push-off runs against the component slid over, and otherwise in the
reversed diagrams, the cups of the two markings being carried to each other by top cuts. -/
theorem exists_slidTop_of_rings [CharZero k]
    (hwin : ∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom)
    (hcut : ∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom))
    (hring : flip = false → F.HasBandSumRings M hi hJ k)
    (hringr : flip = true → F.reverseComponent.HasBandSumRings (M.reverseComponent i)
      ((TangleMarking.point_reverseComponent i M i).trans hi) (point_reverse_slid M hJ) k)
    (hcarry : flip = true → F.HasCarriedCups M hi hJ hsite hwidth θ₁)
    {j : Fin n} (hj : some (i.succAbove j) = J) (t : Fin n → ℤ) {t₁ : Fin n → ℤ} (ht : t₁ = t)
    (μ : Fin n → ℕ) (a b : ℕ) (hn : a + DottedTLGen.cup.dom + b = μ j) (m : ℕ) :
    let μ₁ := Function.update μ j (a + DottedTLGen.cup.cod + b)
    let W := cableBase (i.insertNth 0 μ) J
    let P₀ := min posZ posW
    let M' := F.pushedMarking M hi hJ
    ∀ (N N₁ p l : ℕ) (hN : m + W = N) (hN₁ : m + cableBase (i.insertNth 0 μ₁) J = N₁)
      (hl : l + p = N) (hl₁ : l + 1 + (p + 1) = N₁),
      p = M.ringPlace (i.succAbove j) P₀ 0 a b → p ≤ W →
    ∀ (hJs : M.IsBandSite (Function.update (i.insertNth 0 μ) i N) (i.succAbove j) 0 P₀)
      (hwJ : (M.siteLevel (Function.update (i.insertNth 0 μ) i N)
        (i.succAbove j))[M.besidePlace (i.succAbove j) P₀]? = some N)
      (E : TangleMarking.ladderLevel (k := k) hsite hwidth t μ p (-(l : ℤ)) l =
        hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p))
      (E' : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p + 2) =
        TangleMarking.ladderLevel (k := k) hsite hwidth t₁ μ₁ p (-(l : ℤ)) l)
      (R : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p) ⟶
        hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p + 2)),
      hJs.IsLevelCup hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p
          (M.ringPlace (i.succAbove j) P₀ p 0 (μ j - p)) R →
      ∀ f, M'.IsGenMap DottedTLGen.cup (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
          (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
        ∃ c : kˣ, f ≫ (θ₁ t₁ μ₁ (-(m : ℤ)) m).hom ≫
            TangleMarking.ladderSaddle hsite hwidth t₁ μ₁ m N₁ hN₁ =
          (c : k) • ((θ₁ t μ (-(m : ℤ)) m).hom ≫
            (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandSaddle (hwidth _) k
              (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
              (show m + W = l + p by omega) W p (0 - -(m : ℤ)) (0 - -(l : ℤ)) ≫
            (eqToHom E ≫ R ≫ eqToHom E') ≫
            (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).levelGen (hwidth _) k
              (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) 0 p .cup
              0 l (t := -(l : ℤ)) (s := -(l : ℤ)) (n := l) (n' := l + 2)
              (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm])
              (ShiftedDottedTL.degree_cup _) ≫
            (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).levelBack (hwidth _) k
              (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) 0 p
              (t := -(l : ℤ)) (s := -(l : ℤ) - 1) (n := l + 1) (m' := l + 2)
              (sub_sub_cancel _ _) rfl ≫
            TangleMarking.ladderOut hsite hwidth t₁ μ₁ (p + 1) (-(l : ℤ) - 1) (l + 1) N₁ hl₁) := by
  cases flip with
  | false =>
    exact TangleMarking.exists_slidTop hsite hwidth θ₁ hj (F.point_slid M hi hJ hj) t ht μ a b hn m
      fun f hf hw₂ e => hring rfl hsite hwidth θ₁ hcut j hj t t₁ ht μ a b hn m f hf hw₂ e
  | true =>
    have hi₂ : (M.reverseComponent i).point i = (j₀, posW) :=
      (TangleMarking.point_reverseComponent i M i).trans hi
    have hsiter : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i →
        (M.reverseComponent i).IsBandSite m i a (min posZ posW) := fun _ _ ha =>
      F.reverseComponent.isBandSite (M.reverseComponent i) hi₂ ha
    have hwidthr := F.reverseComponent.siteLevel_beside (M.reverseComponent i) hi₂
    obtain ⟨θr, hcutr, -⟩ := F.reverseComponent.exists_topCuts (k := k) (M.reverseComponent i) hi₂
      (point_reverse_slid M hJ) hsiter hwidthr
    refine TangleMarking.exists_slidTop_of_reverse hsite hwidth hsiter hwidthr θ₀ θ₁ hwin hj
      (F.point_slid M hi hJ hj) t ht μ a b hn m ?_
    intro _ _ _ f hf N N₁ p l hN hN₁ hl hl₁ hp hpw hJs hwJ E E' R hR eT eT₁
    obtain ⟨hn', hm', -, ho'⟩ := TangleMarking.genPlace_insertNth (i := i) (t := t)
      DottedTLGen.cup a b hn (-(m : ℤ)) m
    obtain ⟨fr, hfr⟩ := (F.reverseComponent.pushedMarking (M.reverseComponent i) hi₂
      (point_reverse_slid M hJ)).exists_isGenMap (k := k) DottedTLGen.cup
      (t := i.insertNth (-(m : ℤ)) t) (t' := i.insertNth (-(m : ℤ)) t₁)
      (m := i.insertNth m μ)
      (m' := i.insertNth m (Function.update μ j (a + DottedTLGen.cup.cod + b))) hn' hm'
      (by subst ht; simp [DottedTLGen.degree]) fun l hl => ⟨by rw [ht], (ho' l hl).2⟩
    have top := TangleMarking.exists_slidTop hsiter hwidthr θr hj
      (F.reverseComponent.point_slid (M.reverseComponent i) hi₂ (point_reverse_slid M hJ) hj)
      t ht μ a b hn m
      (fun f hf hw₂ e => hringr rfl hsiter hwidthr θr hcutr j hj t t₁ ht μ a b hn m f hf hw₂ e)
      N N₁ p l hN hN₁ hl hl₁ hp hpw hJs hwJ E E' R hR fr hfr
    exact EqUpToUnit.of_carried eT eT₁ _ _ _ _
      (hcarry rfl hsiter hwidthr θr hcutr j hj t t₁ ht μ a b hn (-(m : ℤ)) m f fr hf hfr eT eT₁)
      top

variable {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
  (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m)
  (e' : ∀ t m, Φ'.obj (powerTuple k t m) ≅ (F.pushedMarking M hi hJ).cableObj k t m)

/-- **The cup at the slid component passes the map forth** of the levels of a slide, for every
band. -/
theorem exists_slidCup_of_rings [CharZero k]
    (hwin : ∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom)
    (hcut : ∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom))
    (hring : flip = false → F.HasBandSumRings M hi hJ k)
    (hringr : flip = true → F.reverseComponent.HasBandSumRings (M.reverseComponent i)
      ((TangleMarking.point_reverseComponent i M i).trans hi) (point_reverse_slid M hJ) k)
    (hcarry : flip = true → F.HasCarriedCups M hi hJ hsite hwidth θ₁)
    (hbot) (htop) (hΦ : LinearInEach Φ) (he : M.IsSatelliteAt Φ e)
    (he' : (F.pushedMarking M hi hJ).IsSatelliteAt Φ' e') {j : Fin n}
    (hj : some (i.succAbove j) = J) (t : Fin n → ℤ) (μ : Fin n → ℕ) (a b : ℕ)
    (hn : a + DottedTLGen.cup.dom + b = μ j) (m : ℕ) :
    let t₁ := Function.update t j (t j - DottedTLGen.cup.degree)
    let μ₁ := Function.update μ j (a + DottedTLGen.cup.cod + b)
    let L := TangleMarking.slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop
    ∃ c : kˣ, (DottedTLGen.cup = DottedTLGen.dot → c = 1) ∧
      ∀ {Z : Ind (TangleHomotopyCategory k (u.length + v.length))}
        (h : ∀ l, (indLine i Φ t₁ μ₁).obj (strandPower k l) ⟶ Z),
      IsStepCocone (indLine i Φ t₁ μ₁) h →
      Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
          ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn)) ≫ bandFwd L t₁ μ₁ m) ≫
          h (m + cableBase (i.insertNth 0 μ₁) J) =
        (c : k) • (Ind.yoneda.map (bandFwd L t μ m ≫
          ((insertPowers i Φ).obj (strandPower k (m + cableBase (i.insertNth 0 μ) J))).map
            ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn))) ≫
              h (m + cableBase (i.insertNth 0 μ) J)) :=
  TangleMarking.exists_slidCup_of_top hsite hwidth e e' θ₀ θ₁ hwin hbot htop hΦ he he' hj
    (F.point_slid M hi hJ hj) t μ a b hn m
    (F.exists_slidTop_of_rings M hi hJ hsite hwidth θ₀ θ₁ hwin hcut hring hringr hcarry hj t
      (by simp [DottedTLGen.degree]) μ a b hn m)

end BandFrame

end FoamCat

end

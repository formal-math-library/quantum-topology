/-
The annuli of the component slid over at the level of all caps.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlideEnds
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayBirth

/-!
# The rings of the top ends of the levels

At the top cuts of all tuples of the other components, the annuli of the component slid over
that are born and die through the band sum are the cups and caps at the level of all caps: the
hypotheses on annuli of the top ends of the levels.

## Main results

* `FoamCat.BandFrame.eqUpToUnit_topCuts_birth`: **births at the top cuts are cups**.
* `FoamCat.BandFrame.eqUpToUnit_topCuts_death`: **deaths at the top cuts are caps**.
-/

open CategoryTheory BarNatan CategoryTheory.Limits Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat.BandFrame

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {u v : List Bool}
  {T T' : FramedTangle (n + 1) u v}
  {i : Fin (n + 1)} {J : Option (Fin (n + 1))} {side flip : Bool} {j₀ d : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand (n + 1)} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a (min posZ posW))
  (hwidth : ∀ m : Fin (n + 1) → ℕ,
    (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some (cableBase m J))

include F hi hJ

/-- **Births at the top cuts are cups**: the hypothesis of the top ends on births. -/
theorem eqUpToUnit_topCuts_birth
    (θ₁ : ∀ t μ x N, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t)
        (i.insertNth N μ) ≅ TangleMarking.ladderLevel (k := k) hsite hwidth t μ
          (cableBase (i.insertNth 0 μ) J) x N)
    (hcut : ∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom))
    (t : Fin n → ℤ) (μ : Fin n → ℕ) {x : ℤ} {N N' a' : ℕ} (ha : a' ≤ N)
    (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth N μ) ⟶
      (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth N' μ))
    (hf : IsBirthMovie (F.pushedMarking M hi hJ) (i.insertNth x t) (i.insertNth x t)
      (i.insertNth N μ) (i.insertNth N' μ) i a'
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) f)
    (R : TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N ⟶
      TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N')
    (hR : (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).IsLevelCup (hwidth _) k
      (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0
      (cableBase (i.insertNth 0 μ) J)
      (bif M.isMirrored i (min posZ posW) then a' else cableBase (i.insertNth 0 μ) J + a')
      (t := x) (n := N) (n' := N') R) :
    EqUpToUnit k (f ≫ (θ₁ t μ x N').hom) ((θ₁ t μ x N).hom ≫ R) := by
  obtain rfl : N + 2 = N' := hR.2.1
  have key : ∀ (m₁ m₂ : Fin (n + 1) → ℕ)
      (_ : Function.update (i.insertNth 0 μ) i N = m₁)
      (_ : Function.update (i.insertNth 0 μ) i (N + 2) = m₂)
      (θ : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) m₁ ≅
        TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
      (θ' : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) m₂ ≅
        TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x
          (N + 2))
      (_ : ∀ e, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
        (i.insertNth x t) N (eqToHom e ≫ θ.hom))
      (_ : ∀ e, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
        (i.insertNth x t) (N + 2) (eqToHom e ≫ θ'.hom))
      (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) m₁ ⟶
        (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) m₂),
      IsBirthMovie (F.pushedMarking M hi hJ) (i.insertNth x t) (i.insertNth x t) m₁ m₂ i a'
        ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
        ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) f →
      EqUpToUnit k (f ≫ θ'.hom) (θ.hom ≫ R) := by
    rintro _ _ rfl rfl θ θ' hθ hθ' f hf
    exact F.eqUpToUnit_annulusBirth M hi hJ _ (hwidth _) ha
      (TangleMarking.isCutShift_insertNth t x) (by simpa using hθ rfl) (by simpa using hθ' rfl)
      hf hR
  exact key _ _ (Fin.update_insertNth ..) (Fin.update_insertNth ..) _ _ (fun _ => hcut t μ x N)
    (fun _ => hcut t μ x _) f hf

/-- **Deaths at the top cuts are caps**: the hypothesis of the top ends on deaths. -/
theorem eqUpToUnit_topCuts_death
    (θ₁ : ∀ t μ x N, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t)
        (i.insertNth N μ) ≅ TangleMarking.ladderLevel (k := k) hsite hwidth t μ
          (cableBase (i.insertNth 0 μ) J) x N)
    (hcut : ∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom))
    (t : Fin n → ℤ) (μ : Fin n → ℕ) {x : ℤ} {N N' a' : ℕ} (ha : a' ≤ N)
    (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth N' μ) ⟶
      (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth N μ))
    (hf : IsDeathMovie (F.pushedMarking M hi hJ) (i.insertNth x t) (i.insertNth x t)
      (i.insertNth N' μ) (i.insertNth N μ) i a'
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) f)
    (R : TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N' ⟶
      TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
    (hR : (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).IsLevelCap (hwidth _) k
      (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0
      (cableBase (i.insertNth 0 μ) J)
      (bif M.isMirrored i (min posZ posW) then a' else cableBase (i.insertNth 0 μ) J + a')
      (t := x) (n := N) (n' := N') R) :
    EqUpToUnit k (f ≫ (θ₁ t μ x N).hom) ((θ₁ t μ x N').hom ≫ R) := by
  obtain rfl : N + 2 = N' := hR.2.1
  have key : ∀ (m₁ m₂ : Fin (n + 1) → ℕ)
      (_ : Function.update (i.insertNth 0 μ) i N = m₁)
      (_ : Function.update (i.insertNth 0 μ) i (N + 2) = m₂)
      (θ : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) m₁ ≅
        TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
      (θ' : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) m₂ ≅
        TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x
          (N + 2))
      (_ : ∀ e, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
        (i.insertNth x t) N (eqToHom e ≫ θ.hom))
      (_ : ∀ e, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
        (i.insertNth x t) (N + 2) (eqToHom e ≫ θ'.hom))
      (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) m₂ ⟶
        (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) m₁),
      IsDeathMovie (F.pushedMarking M hi hJ) (i.insertNth x t) (i.insertNth x t) m₂ m₁ i a'
        ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
        ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) f →
      EqUpToUnit k (f ≫ θ.hom) (θ'.hom ≫ R) := by
    rintro _ _ rfl rfl θ θ' hθ hθ' f hf
    exact F.eqUpToUnit_annulusDeath M hi hJ _ (hwidth _) ha
      (TangleMarking.isCutShift_insertNth t x) (by simpa using hθ' rfl) (by simpa using hθ rfl)
      hf hR
  exact key _ _ (Fin.update_insertNth ..) (Fin.update_insertNth ..) _ _ (fun _ => hcut t μ x N)
    (fun _ => hcut t μ x _) f hf

end FoamCat.BandFrame

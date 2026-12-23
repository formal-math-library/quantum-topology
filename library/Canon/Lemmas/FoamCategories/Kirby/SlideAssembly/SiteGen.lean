/-
The generators on the free parallels of the levels of a band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteLevels
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteJunctions
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteRings

/-!
# Generators at the levels of a band

At a level of a band the free parallels of the component are counted from the band.  A cup there
is a ring born beside the band, a cap a ring closed and a dot the dot at the bottom end of the
parallel.  The place of a ring among all parallels is counted as by the satellite functor, from
the left on an upward strand and from the right on a downward one, so it is the place from the band
shifted by the band, or the place from the other side if the two directions differ.

## Main definitions

* `FoamCat.TangleMarking.parallelStrand`: the strand of a free parallel.
* `FoamCat.TangleMarking.ringPlace`: the place of a ring among all parallels.
* `FoamCat.TangleMarking.IsBandSite.IsLevelCup`, `FoamCat.TangleMarking.IsBandSite.IsLevelCap`:
  the rings at a level.
* `FoamCat.TangleMarking.IsBandSite.levelGen`: a choice of all generators.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  (i : Fin r) (P₀ : ℕ)

/-- The places from the band run against those of the satellite. -/
def isMirrored : Bool := M.runsUp (M.point i) == decide ((M.point i).2 = P₀)

/-- The strand of the free parallel `a`, counted from the band with `j` caps. -/
def parallelStrand (N w j a : ℕ) : ℕ := if (M.point i).2 = P₀ then N - j - 1 - a else w + j + a

/-- The satellite place of a ring at the place `a` from the band, `b` free parallels beyond it. -/
def ringPlace (j a b : ℕ) : ℕ := if M.isMirrored i P₀ then b else j + a

variable {M i P₀}

/-- The parallel next to the band. -/
theorem parallelStrand_zero (N w j : ℕ) :
    M.parallelStrand i P₀ N w j 0 = M.freeStrand i P₀ N w j := by
  simp [parallelStrand, freeStrand]

variable {m : Fin r → ℕ} {a w : ℕ} (h : M.IsBandSite m i a P₀)
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)

include h

/-- The site with any number of parallels of `i` and a place among them. -/
theorem IsBandSite.colourAt (N a' : ℕ) (ha : a' ≤ N) :
    M.IsBandSite (Function.update m i N) i a' P₀ :=
  ⟨by simpa using ha, h.pos, h.lt, h.inRange, h.mark, h.off⟩

include hw

variable (k : Type) [Field k] (q q' : ℕ → ℤ)

/-- **A cup at a level**: a ring born at the satellite place `a'`. -/
def IsBandSite.IsLevelCup (g₀ : ℤ) (j a' : ℕ) {t : ℤ} {n n' : ℕ}
    (f : h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n') : Prop :=
  ∃ (ha : a' ≤ n + j) (_ : n + 2 = n')
    (hβ' : IsPlanarWord (h.colourAt (n + j) a' ha).siteWidth
      (h.colourAt (n + j) a' ha).siteWidth'
      (M.ringWord (Function.update m i (n + j)) i a' P₀ (M.levelBand i P₀ (n + j) w j)))
    (hW : M.IsSiteWord (Function.update (Function.update m i (n + j)) i
        (Function.update m i (n + j) i + 2)) i P₀ (M.levelBand i P₀ (n' + j) w j))
    (e : (h.colourAt (n + j) a' ha).update.siteArrow k q q' (g₀ - t) hW =
      h.bandLevel hw k q q' g₀ j t n')
    (f₀ : _), (h.colourAt (n + j) a' ha).IsRingBirth (h.isSiteWord_levelBand hw (n + j) j) hβ' hW
      f₀ ∧ f = f₀ ≫ eqToHom e

/-- **A cap at a level**: a ring closed at the satellite place `a'`. -/
def IsBandSite.IsLevelCap (g₀ : ℤ) (j a' : ℕ) {t : ℤ} {n n' : ℕ}
    (f : h.bandLevel hw k q q' g₀ j t n' ⟶ h.bandLevel hw k q q' g₀ j t n) : Prop :=
  ∃ (ha : a' ≤ n + j) (_ : n + 2 = n')
    (hβ' : IsPlanarWord (h.colourAt (n + j) a' ha).siteWidth
      (h.colourAt (n + j) a' ha).siteWidth'
      (M.ringWord (Function.update m i (n + j)) i a' P₀ (M.levelBand i P₀ (n + j) w j)))
    (hW : M.IsSiteWord (Function.update (Function.update m i (n + j)) i
        (Function.update m i (n + j) i + 2)) i P₀ (M.levelBand i P₀ (n' + j) w j))
    (e : h.bandLevel hw k q q' g₀ j t n' =
      (h.colourAt (n + j) a' ha).update.siteArrow k q q' (g₀ - t) hW)
    (f₀ : _), (h.colourAt (n + j) a' ha).IsRingDeath (h.isSiteWord_levelBand hw (n + j) j) hβ' hW
      f₀ ∧ f = eqToHom e ≫ f₀

/-- **The generators on the free parallels of a level**: the rings, zero if there are none, and
the dots. -/
def IsBandSite.levelGen (g₀ : ℤ) (j : ℕ) {n n' : ℕ} {t s : ℤ} : ∀ (g : DottedTLGen) (a b : ℕ),
    a + g.dom + b = n → a + g.cod + b = n' → g.degree = t - s →
      (h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j s n')
  | .dot, a, b, hn, hn', hd => by
    obtain rfl : n' = n := by simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hn'; omega
    exact h.bandDotAt hw k q q' (n' + j) j (g₀ - t) (g₀ - s)
      (M.parallelStrand i P₀ (n' + j) w j a)
  | .cup, a, b, hn, hn', hd => by
    obtain rfl : s = t := by simp only [DottedTLGen.degree] at hd; omega
    classical
    exact if H : ∃ f, h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f then H.choose else 0
  | .cap, a, b, hn, hn', hd => by
    obtain rfl : s = t := by simp only [DottedTLGen.degree] at hd; omega
    classical
    exact if H : ∃ f, h.IsLevelCap hw k q q' g₀ j (M.ringPlace i P₀ j a b) f then H.choose else 0

variable {k q q'}

/-- Where there is a ring the cup is one. -/
theorem IsBandSite.isLevelCup_levelGen {g₀ : ℤ} {j a b n n' : ℕ} {t : ℤ}
    (hn : a + DottedTLGen.cup.dom + b = n) (hn' : a + DottedTLGen.cup.cod + b = n')
    (hd : DottedTLGen.cup.degree = t - t)
    (H : ∃ f : h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n',
      h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f) :
    h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b)
      (h.levelGen hw k q q' g₀ j .cup a b hn hn' hd) := by
  simp only [levelGen]
  rw [dif_pos H]
  exact H.choose_spec

/-- Where there is a ring the cap is one. -/
theorem IsBandSite.isLevelCap_levelGen {g₀ : ℤ} {j a b n n' : ℕ} {t : ℤ}
    (hn : a + DottedTLGen.cap.dom + b = n') (hn' : a + DottedTLGen.cap.cod + b = n)
    (hd : DottedTLGen.cap.degree = t - t)
    (H : ∃ f : h.bandLevel hw k q q' g₀ j t n' ⟶ h.bandLevel hw k q q' g₀ j t n,
      h.IsLevelCap hw k q q' g₀ j (M.ringPlace i P₀ j a b) f) :
    h.IsLevelCap hw k q q' g₀ j (M.ringPlace i P₀ j a b)
      (h.levelGen hw k q q' g₀ j .cap a b hn hn' hd) := by
  simp only [levelGen]
  rw [dif_pos H]
  exact H.choose_spec

end FoamCat.TangleMarking

end

/-
Lemmas only: one line on a set of generators for all regular paths and all data.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.ClassCounts

/-!
# One line on a set of generators

On a set of generators closed under classes with a strong domain antichain the signed differentials
with twisted coefficients at any two regular paths of any data are conjugate.  So for one system of
orientations the homology is `ℤ` with a given character at all of them when it is at one.  This does
not see the basepoint, and it goes along correspondences with the same signed counts.

## Main definitions

* `FloerTheory.TwistedInfinity.HasLineOn os χ G q u`: one line on `G`.

## Main results

* `FloerTheory.TwistedInfinity.HasLineOn.of_path`: one regular path is enough.
* `FloerTheory.TwistedInfinity.HasLineOn.of_atPoint`: the basepoint does not matter.
* `FloerTheory.TwistedInfinity.ClassCorrespondence.hasLineOn_iff`: correspondences.
-/

open Set FloerAnalysis
open FloerAnalysis.FlavourLevels (IsClassClosed HasStrongDomainAntichain IsPlusRegular PlusPath)
open scoped ENNReal

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {R : Type*} [CommRing R] {l : ℕ} {D : PointedDiagram}

/-- The homology of the signed differential of the system `os`, twisted by `u` at the points `q`, is
`ℤ` with the character `χ` on the set, at the regular paths of all data. -/
def HasLineOn (os : TamedSystem D) (χ : R →+* ℤ) (G : Set D.Generator) (q : Fin l → D.Surface)
    (u : Fin l → R) : Prop :=
  ∀ (A : AnalyticData D) (J : PlusPath D), IsPlusRegular A J →
    ∀ [Fintype G], HasOneLine χ (signedTwistedMatrix os J q u G)

variable (hk : D.k = 1) {G : Set D.Generator} (hG : IsClassClosed D G)
  (hs : HasStrongDomainAntichain D G) {q : Fin l → D.Surface}
  (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {u : Fin l → R}
  {os : TamedSystem D} {χ : R →+* ℤ}

include hk hG hs hq in
/-- **One regular path is enough** on a set closed under classes with a strong antichain. -/
theorem HasLineOn.of_path {A : AnalyticData D} {J : PlusPath D} (hJ : IsPlusRegular A J)
    (h : ∀ [Fintype G], HasOneLine χ (signedTwistedMatrix os J q u G)) : HasLineOn os χ G q u := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro A' J' hJ' _
  have hpath {B : AnalyticData D} {K K' : PlusPath D} (hK : B.IsPath K) (hK' : B.IsPath K')
      (hr : D.IsMinusRegular 3 K) (hr' : D.IsMinusRegular 3 K')
      (hl : HasOneLine χ (signedTwistedMatrix os K q u G)) :
      HasOneLine χ (signedTwistedMatrix os K' q u G) := by
    obtain ⟨P, hP, hPK⟩ :=
      exists_isUnit_mul_signedTwistedMatrix_of_strong B hk hK hr hK' hr' os hq u hG hs
    exact hl.of_isUnit hP hPK
  exact A.rel_of_two_data A' (fun K => D.IsMinusRegular 3 K)
    (R := fun K K' => HasOneLine χ (signedTwistedMatrix os K q u G) →
      HasOneLine χ (signedTwistedMatrix os K' q u G))
    (fun _ _ _ h h' h₀ => h' (h h₀)) (fun _ _ => hpath) (fun _ _ => hpath)
    (fun B _ => by
      obtain ⟨W, hW, hd, hP⟩ := B.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num)
        ENNReal.ofNat_ne_top
      exact ⟨W, hW, hd, fun K hK => (hP K hK).2⟩) hJ.1 hJ.2 hJ'.1 hJ'.2 h

include hG hs hq in
/-- The basepoint does not matter. -/
theorem HasLineOn.of_atPoint {p : D.Surface}
    {hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)}
    (h : HasLineOn (D := D.atPoint hk hp) os χ G q u) : HasLineOn os χ G q u := by
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨A'⟩ := Diag.nonempty_analyticData (D.atPoint hk hp)
  obtain ⟨B, hB, -, -, -⟩ := A.exists_refinement_union
    { marked := A'.marked
      nearDiagonal := A'.nearDiagonal
      metric := A'.metric
      isData := A'.isData
      meetsEveryRegion := A'.meetsEveryRegion } A'.disjoint_closure
  obtain ⟨J, hJ⟩ := FlavourLevels.exists_isPlusRegular B
  exact .of_path hk hG hs hq hJ
    (h (B.atPoint hk (hB ▸ Or.inr (A'.w_mem ⟨0, hk ▸ one_pos⟩))) J hJ)

/-- **One line along a correspondence**: systems with the same signed counts at some regular paths
have it together. -/
theorem ClassCorrespondence.hasLineOn_iff (hk : D.k = 1) (hG : IsClassClosed D G)
    (hs : HasStrongDomainAntichain D G)
    (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {D' : PointedDiagram}
    (hk' : D'.k = 1) {σ : D.Surface → D'.Surface} (c : ClassCorrespondence D D' σ)
    {G' : Set D'.Generator} (hGG' : ∀ x, x ∈ G ↔ c.gen x ∈ G') {A : AnalyticData D}
    {J : PlusPath D} (hJ : IsPlusRegular A J) {A' : AnalyticData D'} {J' : PlusPath D'}
    (hJ' : IsPlusRegular A' J') {os' : TamedSystem D'} (h : c.HasSameCounts G J J' os os') :
    HasLineOn os' χ G' (σ ∘ q) u ↔ HasLineOn os χ G q u := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := D.finite_generator
  have := D'.finite_generator
  have := Fintype.ofFinite G
  have := Fintype.ofFinite G'
  have hs' := c.hasStrongDomainAntichain hGG' hs
  have key [Fintype G] [Fintype G'] : HasOneLine χ (signedTwistedMatrix os' J' (σ ∘ q) u G') ↔
      HasOneLine χ (signedTwistedMatrix os J q u G) :=
    h.hasOneLine_iff hGG'
      (fun x y =>
        A.finite_disc_of_strong (by norm_num) ENNReal.ofNat_ne_top hk hs hJ.1 hJ.2 x.2 y.2)
      fun x y => A'.finite_disc_of_strong (by norm_num) ENNReal.ofNat_ne_top hk' hs' hJ'.1 hJ'.2
        x.2 y.2
  exact ⟨fun h' => .of_path hk hG hs hq hJ (key.1 (h' A' J' hJ')),
    fun h' => .of_path hk' (c.isClassClosed hGG' hG) hs' (fun i => (c.mem_offCurves_iff _).2 (hq i))
      hJ' (key.2 (h' A J hJ))⟩

end FloerTheory.TwistedInfinity

end

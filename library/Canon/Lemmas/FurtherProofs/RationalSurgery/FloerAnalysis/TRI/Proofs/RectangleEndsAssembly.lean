/-
The ends of the rectangles of four regular families are evenly many.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsIncoming
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleVertexAssembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCountedFinite
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLowerThreshold
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckThreshold
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePerturbedRegular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.RectanglePlumbedFamily

/-!
# Evenly many ends of rectangles

The four regular families are plumbed into one family over rectangles.  At large heights, and
turned at small ones, its rectangles of index at most `0` are regular and none of index `-1` is
there.  A change in between that makes the rest regular leaves finitely many rectangles of index
`-1`, and with gluing at the four vertices the ends of those of index `0` are evenly many
(Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.hasEvenAssociativityEnds_of_regular`: the parity.
-/

open Set Metric Filter Topology HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **Turned regularity below `a`.**  A rectangle of height at most `a` that is regular in the
turned frame of the given family is so for every extension. -/
theorem IsRegularRectangle.extendFamily_turned_of_le {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {σ : ℝ → ℝ}
    {J₀ : RectangleFields S d} {a b : ℝ} {c₁ c₂ c₃ c₄ : Fin d → Circle → S} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hJ₀ : IsRectangleFamily V g P σ J₀) (ha : 0 < a)
    (hcoef : HasRectangleCoefficients c₂ c₃ c₄ c₁ V g (turnedPaths P)
      (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0]))
    (J : PerturbedSpace V g J₀ a b)
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hq0 : 0 < q.1) (hq : q.1 ≤ a)
    (hreg : IsRegularRectangle c₂ c₃ c₄ c₁ p (turnedFamily J₀) (turnPair q)) :
    IsRegularRectangle c₂ c₃ c₄ c₁ p (turnedFamily (extendFamily J₀ J.1)) (turnPair q) := by
  refine hreg.congr_heights hp hp' hJ₀.moved.turned
    (isRectangleFamily_extendFamily hJ₀ ha J).moved.turned hcoef (s := 1) fun t ht w => ?_
  rw [one_mul, sub_nonneg] at ht
  change dualHeight q.1 ≤ t at ht
  refine extendFamily_eq_of_height J (fun hm => ?_) _
  have ht0 : 0 < t := (dualHeight_pos hq0).trans_le ht
  have h1 : Real.exp (-(Real.pi * t)) ≤ Real.exp (-(Real.pi * dualHeight q.1)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h2 : Real.exp (-(Real.pi * dualHeight t)) < Real.exp (-(Real.pi * q.1)) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos, hm.1])
  rw [exp_neg_dualHeight hq0] at h1
  rw [exp_neg_dualHeight ht0] at h2
  linarith

namespace MultiAnalyticData

open _root_.FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (i j l o : Fin N)

variable {p i j l o} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

/-- The parity when every path of the system is nearly symmetric. -/
theorem hasEvenAssociativityEnds_of_paths (hadm : D.IsAdmissible) {Z : Finset D.Surface}
    (hZ : ∀ q ∈ Z, q ∉ ⋃ e, ⋃ c, range (D.curve e c)) (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : Fin N → Fin N → D.PathOn}
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hgood : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b))
    {A : ∀ a b, D.Generator a b → ℚ} (hA : D.IsLevelSystem Z A)
    (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
    (hK₁ : Δ.IsRegularFamily p J i j l K₁) (hK₂ : Δ.IsRegularFamily p J i l o K₂)
    (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄)
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) :
    Δ.HasEvenAssociativityEnds Z A J i j l o K₁ K₂ K₃ K₄ := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hfred : ∀ (T : ℝ) a b c, a < b → b < c → HasTriangleFredholm (range ∘ D.curve a)
      (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c)
      (J a c) T p :=
    fun T a b c hab hbc => Δ.hasTriangleFredholm hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
      (hJ b c) (hJ a c) hp hp' T
  have hindex : ∀ (T : ℝ) a b c, a < b → b < c → HasTriangleFredholmIndex (range ∘ D.curve a)
      (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c)
      (J a c) T p :=
    fun T a b c hab hbc => Δ.hasTriangleFredholmIndex hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
      (hJ b c) (hJ a c) hp hp' T
  have hpos : ∀ a b, a < b → D.HasPositiveDiscs a b (J a b) := fun a b h => (hgood a b h).positive
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨T, hT, g₁, g₂, g₃, g₄, J₀, σ, lo, hi, hlo0, -, hhi, hJ₀, hsmall, hlarge⟩ :=
    Δ.exists_plumbedFamily hJ hK₁.2 hK₂.2 hK₃.2 hK₄.2
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hcoef := Δ.hasRectangleCoefficients hij.ne hjl.ne hlo.ne ![J i j, J j l, J l o, J i o]
    ![fun _ => 0, fun _ => 0, σ, fun _ => 0]
  have hcoef' := Δ.hasRectangleCoefficients hjl.ne hlo.ne hio.ne'
    (turnedPaths ![J i j, J j l, J l o, J i o])
    (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
  obtain ⟨hVo, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C₀, hC₀⟩ := exists_isTamedField_rectangleFamily (G := G) hdiag hg hJ₀ hP hVo (hJ i l)
    (hJ j o) (hJ i j) (hJ j l) (hJ l o) (hJ i o) g₁ g₂ g₃ g₄ hlo0 hhi
    (fun h h0 hh => ⟨(hsmall h h0 hh).1, (hsmall h h0 hh).2.2⟩) fun h hh => (hlarge h hh).2
  obtain ⟨H, hH⟩ := Δ.exists_height_isRegularRectangle g₁ g₂
    (TJ := hi / 2) (fun S hS z hz => by
      simpa using (hlarge (2 * S) (by linarith)).2 z hz) hJ G hadm hij hjl hlo hp hp' hpos
    (hfred T i j l hij hjl) (hfred T i l o hil hlo) (hindex T i j l hij hjl)
    (hindex T i l o hil hlo) hK₁.1 hK₂.1 hJ₀ hcoef hC₀
  obtain ⟨L, hL0, hL⟩ := Δ.exists_height_isRegularRectangle_turned g₃ g₄ hlo0
    (fun h h0 hh => (hsmall h h0 hh).2.2) hJ G hadm hij hjl hlo hp hp' hpos
    (hfred T j l o hjl hlo) (hfred T i j o hij hjo) (hindex T j l o hjl hlo)
    (hindex T i j o hij hjo) hK₃.1 hK₄.1 hJ₀ hcoef' hC₀
  set a := min lo (min L (1 / 10)) with hadef
  set b := max (max hi H) a + 1 with hbdef
  have ha : 0 < a := lt_min hlo0 (lt_min hL0 (by norm_num))
  have hab : a < b := by linarith [le_max_right (max hi H) a]
  have hbH : H ≤ b := by linarith [le_max_left (max hi H) a, le_max_right hi H]
  have hbhi : hi ≤ b := by linarith [le_max_left (max hi H) a, le_max_left hi H]
  obtain ⟨J', hJ'⟩ := Δ.exists_perturbation_isRegularInFrames hij.ne hjl.ne hlo.ne hio.ne hil.ne
    hp hp' hjo.ne hP hJ₀ ha hab.le
  set Jr := extendFamily J₀ J'.1
  have hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr :=
    isRectangleFamily_extendFamily hJ₀ ha J'
  obtain ⟨C, htame⟩ := exists_isTamedField_extendFamily (G := G) hg hdiag hVo hJ₀ hP (hJ i l)
    (hJ j o) g₁ g₂ g₃ g₄ hlo0 hhi (fun h h0 hh => ⟨(hsmall h h0 hh).1, (hsmall h h0 hh).2.2⟩)
    (fun h hh => (hlarge h hh).2) ha J'
  -- below `a`, in the band and from `b` on
  have hall : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), (∀ m, HasRectangleWinding (D.w m) R 0) →
      ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, (q.1 ∈ Ioo a b ∨ μ = 0) ∧
        ((1 / 5 ≤ q.1 ∧
            IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q) ∨
          1 / 5 ≤ dualHeight q.1 ∧ IsRegularRectangle (D.curve j) (D.curve l) (D.curve o)
            (D.curve i) p (turnedFamily Jr) (turnPair q)) := by
    intro x y z v R hR μ hμ hi' q hq
    have hq0 : 0 < q.1 := hq.1
    by_cases hm : q.1 ∈ Ioo a b
    · obtain ⟨h₁, h₂⟩ := hJ' q x.1 y.1 z.1 v.1 hm (isSmoothRectangle_of_mem hq)
      exact ⟨Or.inl hm, (fifth_le_or_fifth_le_dualHeight hq0).imp (fun h => ⟨h, (h₁ h).1⟩)
        fun h => ⟨h, (h₂ h).1⟩⟩
    have hq₀ := (mem_rectangleModuli_extendFamily_iff J' hm).1 hq
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hm
    rcases hm with hle | hge
    · obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 (hle.trans (min_le_right _ _))
      obtain ⟨h0, hr⟩ := hL x y z v R hR μ hμ hi' q hq₀ hle₁
      exact ⟨Or.inr h0, Or.inr ⟨(fifth_le_or_fifth_le_dualHeight hq0).resolve_left (by linarith),
        hr.extendFamily_turned_of_le hp hp' hJ₀ ha hcoef' J' hq0 hle⟩⟩
    · obtain ⟨h0, hr⟩ := hH x y z v R hR μ hμ hi' q hq₀ (hbH.trans hge)
      exact ⟨Or.inr h0, Or.inl ⟨by linarith, hr.extendFamily_of_le hp hp' hJ₀ ha hcoef J' hge⟩⟩
  have hreg : D.HasRegularRectangles p i j l o Jr := fun x y z v R hR μ hμ hi' q hq =>
    (hall x y z v R hR μ hμ hi' q hq).2
  have hband : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), D.IsCountedRectangle Z A (-1) R →
      ∀ q ∈ rectangleModuli Jr R, q.1 ∈ Ioo a b := fun x y z v R hR q hq =>
    (hall x y z v R hR.1 (-1) (by norm_num) hR.2.1 q hq).1.resolve_right (by norm_num)
  have : ∀ c d : D.Generator i j, Finite (D.DiscPoints (J i j) c d) := (hgood i j hij).finite
  have : ∀ c d : D.Generator j l, Finite (D.DiscPoints (J j l) c d) := (hgood j l hjl).finite
  have : ∀ c d : D.Generator l o, Finite (D.DiscPoints (J l o) c d) := (hgood l o hlo).finite
  have : ∀ c d : D.Generator i o, Finite (D.DiscPoints (J i o) c d) := (hgood i o hio).finite
  have hbr : ∀ c d f (hcd : c < d) (hdf : d < f) (K : D.FamilyOn),
      Δ.IsRegularFamily p J c d f K →
      ∀ r s t, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K)
        (i := c) (j := d) (l := f) r s t) := by
    intro c d f hcd hdf K hK
    obtain ⟨-, T', hT', hfam⟩ := id hK
    exact finite_moduliPoints hadm hcd.ne hdf.ne (hcd.trans hdf).ne (hJ c d) (hJ d f) (hJ c f) hfam
      (Δ.hasEvenBreakings_of_regular hcd.ne hdf.ne (hcd.trans hdf).ne hp hp'
        (fun T _ => hfred T c d f hcd hdf) (fun T _ => hindex T c d f hcd hdf) hK (hgood c d hcd)
        (hgood d f hdf) (hgood c f (hcd.trans hdf)))
  have := hbr i j l hij hjl K₁ hK₁
  have := hbr i l o hil hlo K₂ hK₂
  have := hbr j l o hjl hlo K₃ hK₃
  have := hbr i j o hij hjo K₄ hK₄
  have hbounds : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), (∀ m, HasRectangleWinding (D.w m) R 0) →
      ∀ μ, μ ≤ -1 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, q.1 ∈ Icc a b := fun x y z v R hR μ hμ hi' q hq =>
    Ioo_subset_Icc_self ((hall x y z v R hR μ (by omega) hi' q hq).1.resolve_right (by omega))
  refine Δ.hasEvenAssociativityEnds_of_rectangleEnds hadm hij hjl hlo hJr
    (he i j hij.ne).isClosedEmbedding.isEmbedding
    (fun x y z v R hR => Δ.finite_countedRectangleModuli hadm hij hjl hlo hJr hJ G htame ha
      hbounds hZ hA hp hp' hpos hreg hR)
    (fun x y z v b' =>
      Δ.finite_countedRectangleClasses hadm hij hjl hlo hJr hJ G htame ha hbounds x y z v b')
    fun x y z v k hk => ?_
  -- the ends of index zero
  have hframes : ∀ {x y z v} (R : D.RectClass x y z v), D.IsCountedRectangle Z A (-1) R →
      ∀ q ∈ rectangleModuli Jr R,
        IsRegularInFrames (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q :=
    fun R hR q hq => hJ' q _ _ _ _ (hband _ _ _ _ R hR q hq) (isSmoothRectangle_of_mem hq)
  have hdisc : ∀ c d (h : c < d) (r s : D.Generator c d) (φ : D.DiscClass r s),
      IsMaslovIndex (range ∘ D.curve c) (range ∘ D.curve d) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J c d) (torus (range ∘ D.curve c))
        (torus (range ∘ D.curve d)) r.1 s.1 φ,
      TR.IsRegularDisc p (J c d) (torus (range ∘ D.curve c)) (torus (range ∘ D.curve d)) r.1 s.1
        u := fun c d h r s φ hφ u hu => by
    have hne := D.exists_ne_of_index_one h.ne hφ hu
    obtain ⟨-, hW, -, hhol⟩ := id hu
    exact (hgood c d h).regular (hgood c d h).path r s u ⟨hW, hhol⟩ hne
  have hemb : IsEmbedding e := (he i j hij.ne).isClosedEmbedding.isEmbedding
  refine Δ.hasRectangleEnds_of_regular hadm hZ hA hij hjl hlo hp hp' hJ hpos hJr G htame g₁ g₂
    g₃ g₄ (lo := a) (TJ := b / 2) ha (fun S hS z hz => ?_) (fun h h0 hh z hz => ?_)
    (hfred T) (hindex T) hK₁.1 hK₂.1 hK₃.1 hK₄.1 hreg he hk
    (fun x' φ R _ hφ hR hs u hu q hq => by
      subst hs
      exact Δ.isGluedEnd_first hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
        (hframes R hR q hq) hR.2.1 hq hφ hu (hdisc i j hij _ _ φ hφ u hu))
    (fun y' φ R _ hφ hR hs u hu q hq => by
      subst hs
      exact Δ.isGluedEnd_second hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
        (hframes R hR q hq) hR.2.1 hq hφ hu (hdisc j l hjl _ _ φ hφ u hu))
    (fun z' φ R _ hφ hR hs u hu q hq => by
      subst hs
      exact Δ.isGluedEnd_third hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
        (hframes R hR q hq) hR.2.1 hq hφ hu (hdisc l o hlo _ _ φ hφ u hu))
    fun v' φ R _ hφ hR hs u hu q hq => by
      subst hs
      exact Δ.isGluedEnd_last hemb hij.ne hjl.ne hlo.ne hio.ne hP hJr.moved hp hp' hil.ne hjo.ne
        (hframes R hR q hq) hR.2.1 hq hφ hu (hdisc i o hio _ _ φ hφ u hu)
  · rw [show Jr (2 * S, z) = J₀ (2 * S, z) from
      extendFamily_eq_of_height J' (fun hm => by linarith [hm.2]) z]
    simpa using (hlarge (2 * S) (by linarith)).2 z hz
  · rw [show Jr (h, z) = J₀ (h, z) from
      extendFamily_eq_of_height J' (fun hm => by linarith [hm.1]) z]
    exact (hsmall h h0 (hh.trans (min_le_left _ _))).2.2 z hz

/-- **Evenly many ends of rectangles.**  For good paths and four regular families the
associativity ends are evenly many. -/
theorem hasEvenAssociativityEnds_of_regular (hadm : D.IsAdmissible) {Z : Finset D.Surface}
    (hZ : ∀ q ∈ Z, q ∉ ⋃ e, ⋃ c, range (D.curve e c)) (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : Fin N → Fin N → D.PathOn} (hgood : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b))
    {A : ∀ a b, D.Generator a b → ℚ} (hA : D.IsLevelSystem Z A)
    (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
    (hK₁ : Δ.IsRegularFamily p J i j l K₁) (hK₂ : Δ.IsRegularFamily p J i l o K₂)
    (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄)
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) :
    Δ.HasEvenAssociativityEnds Z A J i j l o K₁ K₂ K₃ K₄ := by
  -- only the paths of increasing pairs matter
  obtain ⟨J', e', hJ⟩ : ∃ J' : Fin N → Fin N → D.PathOn, (∀ a b, a < b → J' a b = J a b) ∧
      ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        (J' a b) := by
    refine ⟨fun a b => if a < b then J a b
      else complexStructurePath (SymmetricProductSpace D.Surface D.d), fun a b h => if_pos h,
      fun a b => ?_⟩
    by_cases h : a < b
    · convert (hgood a b h).path using 1; exact if_pos h
    · simpa [h] using Δ.isNearlySymmetricPathFor_complexStructurePath
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have key := Δ.hasEvenAssociativityEnds_of_paths (e := e) hadm hZ hp hp' hJ
    (fun a b h => (e' a b h).symm ▸ hgood a b h) hA hij hjl hlo (K₁ := K₁) (K₂ := K₂) (K₃ := K₃)
    (K₄ := K₄)
  unfold IsRegularFamily HasEvenAssociativityEnds at *
  rw [e' i j hij, e' j l hjl, e' i l hil, e' l o hlo, e' j o hjo, e' i o hio] at key
  exact key hK₁ hK₂ hK₃ hK₄ he

end MultiAnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis

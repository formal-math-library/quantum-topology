/-
The top of a family of circles and a small translate of it is a cycle at every regular path.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.ContinuationMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.NearTranslates
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.HAT.CodeCount
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.INV.SphereHomology
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.BDC.FloerInputs
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.HAT.RealisationOne

/-!
# The top of a small translate

For a family of circles and a small translate of it the hat differential vanishes at every regular
path: it does so at some of them, and two paths have isomorphic complexes.  So the top generator is
a cycle in every multiplicity at every regular path.

## Main results

* `FurtherProofs.FloerNaturality.isAdmissible_of_isWaveTranslate`: the two families together.
* `FurtherProofs.FloerNaturality.hatDifferential_eq_zero_of_isWaveTranslate`: the differential.
* `FurtherProofs.FloerNaturality.count_top_eq_zero`: the top generator.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {R G : Type*} [CommRing R] {L : Set ℤ}
    {c : G → G → ℤ → R} [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- On the level of hat a differential vanishes with its coefficients of multiplicity zero. -/
theorem levelDifferential_hat_eq_zero_iff {R G : Type*} [CommRing R] [Finite G]
    {c : G → G → ℤ → R} :
    levelDifferential c Flavour.hat.levels = 0 ↔ ∀ x y, c x y 0 = 0 := by
  have hfin : ∀ x y, ∀ i ∈ Flavour.hat.levels,
      {k | k ∈ Flavour.hat.levels ∧ c x y (i - k) ≠ 0}.Finite :=
    fun _ _ _ _ => (finite_singleton (0 : ℤ)).subset fun k hk => hk.1
  refine ⟨fun h x y => ?_,
    fun h => Finsupp.lhom_ext fun ⟨x, i, hi⟩ r => Finsupp.ext fun ⟨y, k, hk⟩ => ?_⟩
  · have h1 := levelDifferential_single_apply hfin x ⟨0, rfl⟩ 1 y ⟨0, rfl⟩
    rw [h, one_mul] at h1
    simpa using h1.symm
  · rw [levelDifferential_single_apply hfin]
    obtain rfl : i = 0 := hi
    obtain rfl : k = 0 := hk
    simp [h x y]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {i j l : Fin N} (hjl : j ≠ l) {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}
  (H : IsWaveTranslate D G v v' i j l) (hk : D.k = 1)
include H

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A family of circles and a small translate of it are an admissible pair. -/
theorem isAdmissible_of_isWaveTranslate : (D.pair j l hjl).IsAdmissible := by
  obtain ⟨B, -, hwB, hG, -⟩ := H.marks
  obtain ⟨G', hG', -⟩ := Isotopy.exists_isBandPair_wave (D := D.pair j l hjl)
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hwB hp')⟩ H.lt_one
    H.lt_one' H.ne (fun k => congrArg range (congrFun H.curve_eq k))
    fun k => congrArg range (congrFun H.curve_eq' k)
  obtain ⟨R, -⟩ := hG'.exists_pairRealisation
  exact INV.isAdmissible_of_pairRealisation' R

include hk

/-- **The hat differential vanishes** at every regular path of a family of circles and a small
translate of it. -/
theorem hatDifferential_eq_zero_of_isWaveTranslate {Q : D.PathOn}
    (hQ : Δ.IsRegularPath 3 j l hjl Q) : (D.pair j l hjl).hatDifferential Q = 0 := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have := (D.pair j l hjl).finite_generator
  obtain ⟨B, -, hwB, hG, -⟩ := H.marks
  have hG' : IsBandFamily (range D.w) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hwB hp')⟩
  obtain ⟨G', hG', -⟩ := Isotopy.exists_isBandPair_wave (D := D.pair j l hjl) hG' H.lt_one
    H.lt_one' H.ne (fun k => congrArg range (congrFun H.curve_eq k))
    fun k => congrArg range (congrFun H.curve_eq' k)
  obtain ⟨R, -⟩ := hG'.exists_pairRealisation
  have hadm := isAdmissible_of_isWaveTranslate hjl H
  obtain ⟨P, hP, hPc⟩ := INV.exists_and (Δ.pairData j l hjl).toNearlySymmetricData
    (Δ.holdsForGenericPath_isRegularPath hp hp' hjl)
    (BDC.countsPolygons_of_nice' _ (Δ.pairData j l hjl) R.isNiceDiagram)
  have hP0 : (D.pair j l hjl).hatDifferential P = 0 :=
    hG'.hatDifferential_eq_zero (CodeCells.indexOneDomainsArePolygons' R.isNiceDiagram) hPc
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  let m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  have hiff : ∀ J : D.PathOn, levelDifferential (setCount (D.pair j l hjl) m J univ)
      Flavour.hat.levels = 0 ↔ (D.pair j l hjl).hatDifferential J = 0 := fun J => by
    rw [levelDifferential_hat_eq_zero_iff]
    refine ⟨fun h => Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y =>
      (MinusTriangle.levelCount_zero D.w m J x y).trans (h ⟨x, trivial⟩ ⟨y, trivial⟩)),
      fun h x y => (MinusTriangle.levelCount_zero D.w m J x.1 y.1).symm.trans ?_⟩
    exact DFunLike.congr_fun (LinearMap.congr_fun h _) _
  obtain ⟨S, hS, -⟩ := exists_isLowRegularJoining (Δ.pairData j l hjl) hp hp'
    (isLowRegular_of_isRegularPath hP univ) (isLowRegular_of_isRegularPath hQ univ) hP.path hQ.path
  obtain ⟨g, ⟨hg, -⟩, hbij, -⟩ := hS.exists_bijective_inducesOnHomology hk m hp hp'
    (fun _ _ _ => Iff.rfl) Flavour.hat (hasDomainAntichain_of_isAdmissible hadm univ)
    (fun h => absurd (show (-1 : ℤ) = 0 from h) (by decide))
  rw [← hiff] at hP0 ⊢
  rw [hP0, LinearMap.comp_zero] at hg
  exact LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := hbij.surjective x
    exact (LinearMap.congr_fun hg x).symm

/-- **The top of a small translate is a cycle** in every multiplicity at every regular path. -/
theorem count_top_eq_zero {Q : D.PathOn} (hQ : Δ.IsRegularPath 3 j l hjl Q) {θ : D.Generator j l}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) (m : Fin D.k) (y : D.Generator j l)
    (k : ℤ) : DiscLevels.count (D.curve j) (D.curve l) (D.w m) Q θ y k = 0 := by
  obtain ⟨B, -, hwB, hG, -⟩ := H.marks
  obtain ⟨gr, θ', hθ', hgr, hmax⟩ := exists_top_of_lower_upper (E := D.pair j l hjl) hk
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hwB hp')⟩
    H.lt_one H.lt_one' H.ne H.curve_eq H.curve_eq'
  obtain rfl : θ' = θ := Subtype.ext (hθ'.trans hθ.symm)
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  by_contra hne
  have hne' := hne
  simp only [levelCount] at hne'
  split_ifs at hne' with hn
  · exact absurd rfl hne'
  obtain ⟨φ, hμ, ⟨-, hk'⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne'
  have hd := (hgr _ _ _).1 (hasDegreeDifference_of_class (D := D.pair j l hjl) hk m φ hμ
    ((hk' k).2 rfl))
  have hy : y ≠ θ' := fun e => by subst e; omega
  have := hmax y hy
  obtain rfl : k = 0 := by omega
  refine hne ((MinusTriangle.levelCount_zero D.w m Q θ' y).symm.trans ?_)
  exact DFunLike.congr_fun (LinearMap.congr_fun
    (hatDifferential_eq_zero_of_isWaveTranslate Δ hjl H hk hQ) _) y

end FurtherProofs.FloerNaturality

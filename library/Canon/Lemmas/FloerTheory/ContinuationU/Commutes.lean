/-
The map of a family over the strip commutes with `U`.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerAnalysis.CONT.ContinuationDomain
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps

/-!
# Continuation maps commute with `U`

A strip of a family of nearly symmetric structures does not cross the divisor of the basepoint
negatively, so no strip is counted at a negative multiplicity.  Hence the map of complexes of the
family commutes with `U` in each flavour, also where its sums are not finite: the two composites
then both vanish.  Neither regularity nor admissibility is used (Ozsváth and Szabó, p.49).

## Main results

* `FloerTheory.ContinuationU.continuationCount_eq_zero_of_neg`: no negative multiplicities.
* `FloerTheory.ContinuationU.levelMap_comp_lowerLevel`: the law for coefficients.
* `FloerTheory.ContinuationU.continuationChainMap_comp_lowerLevel`: the map commutes with `U`.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.ContinuationU

section Levels

variable {R : Type*} [CommRing R] {G G' : Type*}

/-- On levels that `U` never leaves, coefficients that vanish for negative multiplicities give a
map that commutes with `U`, whether or not its sums are finite. -/
theorem levelMap_comp_lowerLevel_of_sub_one_mem {L : Set ℤ} (hL : ∀ i ∈ L, i - 1 ∈ L)
    {c : G → G' → ℤ → R} (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    levelMap c L ∘ₗ lowerLevel R G L = lowerLevel R G' L ∘ₗ levelMap c L := by
  classical
  let sh : G' × L → G' × L := fun p => (p.1, ⟨(p.2 : ℤ) - 1, hL _ p.2.2⟩)
  have hsh : Function.Injective sh := fun p q h => Prod.ext (congrArg Prod.fst h :)
    (Subtype.ext (sub_left_injective (congrArg (fun r => (r.2 : ℤ)) h)))
  have hU : ∀ p r, lowerLevel R G' L (Finsupp.single p r) = Finsupp.single (sh p) r := fun p r => by
    simp [lowerLevel, sh, hL _ p.2.2]
  refine Finsupp.lhom_ext' fun ⟨x, i⟩ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, levelMap, lowerLevel,
    Finsupp.linearCombination_single, one_smul, dif_pos (hL _ i.2)]
  set A : G' × L → (G' × L →₀ R) := fun p =>
    Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) with hA
  set B : G' × L → (G' × L →₀ R) := fun p =>
    Finsupp.single p (c x p.1 ((i : ℤ) - 1 - p.2)) with hB
  have hAB : ∀ p, B (sh p) = Finsupp.single (sh p) (c x p.1 ((i : ℤ) - p.2)) := fun p => by
    simp [hB, sh, sub_sub_sub_cancel_right]
  have hsupp : Function.support B = sh '' Function.support A := by
    ext q
    simp only [Function.mem_support, Set.mem_image, hA, ne_eq, Finsupp.single_eq_zero]
    constructor
    · intro hq
      have hq1 : (q.2 : ℤ) + 1 ∈ L ∨ (q.2 : ℤ) + 1 ∉ L := em _
      rcases hq1 with h | h
      · refine ⟨(q.1, ⟨(q.2 : ℤ) + 1, h⟩), ?_, Prod.ext rfl (Subtype.ext (by simp [sh]))⟩
        simpa [hB, sub_sub, add_comm] using hq
      · refine absurd ?_ hq
        simp only [hB, Finsupp.single_eq_zero]
        refine hneg _ _ _ (not_le.1 fun hle => h ?_)
        have hd : ∀ k : ℕ, (i : ℤ) - k ∈ L := fun k => by
          induction k with
          | zero => simp
          | succ k ih => simpa [sub_sub] using hL _ ih
        have := hd ((i : ℤ) - ((q.2 : ℤ) + 1)).toNat
        rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at this
    · rintro ⟨p, hp, rfl⟩
      rwa [hAB, Finsupp.single_eq_zero]
  change (∑ᶠ q, B q) = lowerLevel R G' L (∑ᶠ p, A p)
  by_cases hfin : (Function.support A).Finite
  · rw [finsum_eq_sum_of_support_subset B (s := hfin.toFinset.image sh)
      (by simp [hsupp]), Finset.sum_image hsh.injOn,
      finsum_eq_sum A hfin, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [hAB, hA, hU]
  · rw [finsum_of_infinite_support hfin, map_zero, finsum_of_infinite_support]
    rw [hsupp]
    exact Set.Infinite.image hsh.injOn hfin

/-- **Maps without negative multiplicities commute with `U`** on the levels of every flavour. -/
theorem levelMap_comp_lowerLevel [Finite G'] (f : Flavour) {c : G → G' → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    levelMap c f.levels ∘ₗ lowerLevel R G f.levels =
      lowerLevel R G' f.levels ∘ₗ levelMap c f.levels := by
  by_cases hL : ∀ i ∈ f.levels, i - 1 ∈ f.levels
  · exact levelMap_comp_lowerLevel_of_sub_one_mem hL hneg
  · refine LinearMap.ext fun v => (FlavourLevels.lowerLevel_levelMap f
      (FlavourLevels.isSummable_of_bddBelow hneg ?_) hneg v).symm
    rcases f.levels_eq with h | h | h | h
    · exact h ▸ bddBelow_singleton
    · exact h ▸ bddBelow_Ici
    · exact absurd (fun i hi => by rw [h, mem_Iio] at *; omega) hL
    · exact absurd (fun i _ => h ▸ mem_univ _) hL

end Levels

section Strips

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {J J' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {T : ℝ}
  {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **No strip of a family of nearly symmetric structures has negative multiplicity** at a marked
point, so the count at a negative multiplicity is zero. -/
theorem continuationCount_eq_zero_of_neg (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hB : MeetsEveryRegion a b B) {z : S} (hz : z ∈ B)
    (hK : IsStripFamily a b B V g U J J' T K) (x y : SymmetricProductSpace S d) {n : ℤ}
    (hn : n < 0) : continuationCount a b z K x y n = 0 := by
  obtain ⟨⟨⟨-, hdisj, hVo, -, hBV, -, -⟩, -⟩, -⟩ := (hK.2 0 (left_mem_Icc.2 zero_le_one) 0).1
  have hzoff : z ∈ offCurves a b := by
    rw [offCurves_eq]
    exact Set.disjoint_left.1 hdisj hz
  unfold continuationCount
  refine (congrArg (fun A : Set _ => (A.ncard : ZMod 2))
    (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (by rw [Set.ncard_empty, Nat.cast_zero])
  rintro u ⟨φ, -, hm, -, hW, hφ, hsm, heq⟩
  obtain ⟨f, hf, hf0⟩ := exists_nonneg_isDomain_of_field ha hb hB hVo hBV
    (F := fun w => K (stripCoordinate w) (stripTime w))
    (fun w hw p hp v => ((hK.2 _ (MultiplicityPositive.stripCoordinate_mem_Icc hw) _).1.1.2.2.1 _
      (left_mem_Icc.2 zero_le_one) p hp v))
    hW hφ hsm fun w hw _ => heq w hw
  exact absurd ((hm (f z)).1 ((hf z hzoff _).2 rfl) ▸ hf0 z hzoff) (not_le.2 hn)

end Strips

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- **The map of complexes of a family over the strip commutes with `U`**, in each flavour. -/
theorem continuationChainMap_comp_lowerLevel (D : AnalyticDiagram o) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) Y)
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1)))}
    {J J' : D.StructurePath} {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) :
    continuationChainMap D f s K ∘ₗ lowerLevel (ZMod 2) (D.spinGenerators s) f.levels =
      lowerLevel (ZMod 2) (D.spinGenerators s) f.levels ∘ₗ continuationChainMap D f s K := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have := (finite_generators ha hb hab).to_subtype
  have : Finite D.Generator := this
  have : Finite (D.spinGenerators s) := Subtype.finite
  rw [continuationChainMap_eq_levelMap]
  exact levelMap_comp_lowerLevel f fun x y n hn => continuationCount_eq_zero_of_neg
    (fun k => (isCompact_range (ha.continuous k)).isClosed)
    (fun k => (isCompact_range (hb.continuous k)).isClosed)
    D.meetsEveryRegion D.basepoint_mem_marked hK x.1.1 y.1.1 hn

end FloerTheory.ContinuationU

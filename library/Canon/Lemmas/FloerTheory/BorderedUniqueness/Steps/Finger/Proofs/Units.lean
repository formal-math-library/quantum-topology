/-
Lemmas only: the rigid triangles of generators that bound small regions at the top of two waves,
along families that tend to the complex structure.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.ShiftDomains
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.FingerRegions
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Matched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.CornerUnits

/-!
# One triangle on pairs with wave regions

If related generators of the two diagrams of two waves have, band by band, regions at the top of
the waves that keep a margin from the opposite angle, then along every sequence of triangle
families of any corner size that tends to the complex structure they eventually have one rigid
triangle through the top, and so does some family in every generic set near it.

## Main results

* `FloerTheory.BorderedUniqueness.Finger.eventually_ncard_eq_one_of_waveRegions`: along sequences.
* `FloerTheory.BorderedUniqueness.Finger.exists_nhds_ncard_eq_one_of_waveRegions`: in generic sets.
-/

open Set Function Filter Metric Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve wave topAngle topPoint
  abs_wave_le topPoint_mem)
open FarFloer.Based (BasedDiagram MultiDiagram MultiAnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FarFloer.Signs (HasWaveRegion)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Finger

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}
  {hb : IsDiagramFamily D (bandCurve G v)} {hc : IsDiagramFamily D (bandCurve G v')}
  {hab : CurveFamily.Crosses D.lower (bandCurve G v)}
  {hac : CurveFamily.Crosses D.lower (bandCurve G v')}
  {hbc : CurveFamily.Crosses (bandCurve G v) (bandCurve G v')}
  {h3 : circleSet D.lower ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅}
  {R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop} {ε : ℝ}

/-- The point lies in a band only where a set within the band does. -/
private theorem eq_and_lt_of_subset {K : Set D.Surface} (hG : IsBandFamily K G) {S : Set D.Surface}
    {i : Fin D.d} (hS : S ⊆ G i '' {p | |p.2| < 1 ∧ ε - 1 < Real.cos (p.1 - topAngle G v v' i)})
    {z : D.Surface} (hz : z ∈ S) {j : Fin D.d} {p : ℝ × ℝ} (hp : |p.2| < 1) (e : G j p = z) :
    j = i := by
  obtain ⟨r, ⟨hr, -⟩, hrz⟩ := hS hz
  exact hG.eq_of_apply_eq j i p r hp hr (e.trans hrz.symm)

/-- **Units along sequences.**  Related generators with wave regions in every band have eventually
one rigid triangle through the top along families that tend to the complex structure. -/
theorem eventually_ncard_eq_one_of_waveRegions (hG : IsBandFamily (range D.w ∪ Q) G)
    (hv : |v.1| + |v.2| < 1) (hsum : |v'.1 - v.1| + |v'.2 - v.2| < 1 - (|v.1| + |v.2|))
    (hne : v ≠ v') (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G v))
    (hadm : (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3).IsAdmissible) (hε : 0 < ε)
    (hR : ∀ (x : (withCircles (isDiagramFamily_lower D) hb hab).Generator)
      (y : (withCircles (isDiagramFamily_lower D) hc hac).Generator), R x.1 y.1 →
      ∃ (τ : Equiv.Perm (Fin D.d)) (p p' : Fin D.d → D.Surface),
        x.1 = SymmetricProductSpace.mk p ∧ y.1 = SymmetricProductSpace.mk p' ∧
        ∀ k, HasWaveRegion G D.lower ε v v' k (τ k) (p k) (p' k))
    (Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3))
    (T : ℝ) (hT : 1 ≤ T)
    (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))))
    (L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (hL : ∀ n, IsTriangleFamily (range ∘ D.lower) (range ∘ bandCurve G v) (range ∘ bandCurve G v')
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (L n))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))) :
    ∀ᶠ n in atTop, ∀ (x : (withCircles (isDiagramFamily_lower D) hb hab).Generator)
      (y : (withCircles (isDiagramFamily_lower D) hc hac).Generator), R x.1 y.1 →
      (rigidTriangles (range ∘ D.lower) (range ∘ bandCurve G v) (range ∘ bandCurve G v') D.w
        (L n) x.1 (SymmetricProductSpace.mk (topPoint G v v')) y.1).ncard = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let M : FarFloer.Based.MultiDiagram 3 := withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3
  have := (withCircles (isDiagramFamily_lower D) hb hab).finite_generator
  have := (withCircles (isDiagramFamily_lower D) hc hac).finite_generator
  refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
  by_cases hxy : R x.1 y.1
  swap
  · exact Eventually.of_forall fun _ h => absurd h hxy
  obtain ⟨τ, p, p', hx, hy, hreg⟩ := hR x y hxy
  choose S E Φ Ψ χ hT' hS hΨx hΨy hΨθ using hreg
  have hv' : |v'.1| + |v'.2| < 1 := by
    linarith [abs_sub_abs_le_abs_sub v'.1 v.1, abs_sub_abs_le_abs_sub v'.2 v.2]
  -- a wave meets a region only in the band of the region
  have hband : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| < 1 → ∀ k,
      circleSet (bandCurve G u) ∩ S k ⊆ range (bandCurve G u (τ k)) := by
    rintro u hu k z ⟨hz, hzS⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    obtain ⟨t, ht⟩ := (hG.range_bandCurve u j).le hj
    rwa [← eq_and_lt_of_subset hG (hS k) hzS ((abs_wave_le u t).trans_lt hu) ht]
  have hsecond := hband hv
  have hthird := hband hv'
  have hdisj : Pairwise (onFun Disjoint S) := fun k l hkl => disjoint_left.2 fun z hzk hzl => by
    obtain ⟨r, ⟨hr, -⟩, hrz⟩ := hS k hzk
    exact hkl (τ.injective (eq_and_lt_of_subset hG (hS l) hzl hr hrz))
  have hSc : ∀ k, IsClosed (S k) := fun k => IsCompact.isClosed ((hT' k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hT' k).region.inv_continuousOn)
  set U := ⋃ k, S k with hU
  have hUG : U ⊆ ⋃ j, G j '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - topAngle G v v' j)} :=
    iUnion_subset fun k => (hS k).trans (subset_iUnion_of_subset (τ k) subset_rfl)
  have hUK : Disjoint (range D.w ∪ Q) U := disjoint_right.2 fun z hz => by
    obtain ⟨j, r, ⟨hr, -⟩, rfl⟩ := mem_iUnion.1 (hUG hz)
    exact hG.notMem j r hr
  -- the test points are all points off the regions and the circles
  set P : Set D.Surface := Uᶜ ∩ (⋃ l, ⋃ i, range (M.curve l i))ᶜ
  have hPoff : ∀ z ∈ P, z ∉ ⋃ l, circleSet (M.curve l) := fun z hz => hz.2
  have hPoff₃ : ∀ z ∈ P,
      z ∉ circleSet (M.curve 0) ∪ circleSet (M.curve 1) ∪ circleSet (M.curve 2) := fun z hz h => by
    rcases h with (h | h) | h <;> exact hPoff z hz (mem_iUnion.2 ⟨_, h⟩)
  have hPw : range D.w ⊆ P := by
    rintro _ ⟨i, rfl⟩
    exact ⟨disjoint_left.1 hUK (Or.inl ⟨i, rfl⟩), fun h =>
      (mem_iUnion.1 h).elim fun l hl => M.w_notMem i l hl⟩
  have hPdense : Uᶜ ⊆ closure P :=
    M.dense_compl_curves.open_subset_closure_inter (isClosed_iUnion_of_finite hSc).isOpen_compl
  have hPk : ∀ z ∈ P, ∀ k, z ∉ S k := fun z hz k hk => hz.1 (mem_iUnion.2 ⟨k, hk⟩)
  -- the vertices
  set θ : M.Generator 1 2 := ⟨SymmetricProductSpace.mk (topPoint G v v'),
    ⟨_, fun k => (topPoint_mem hG v v' k).1, rfl⟩, ⟨_, fun k => (topPoint_mem hG v v' k).2, rfl⟩⟩
  have hθ : θ.1 = SymmetricProductSpace.mk fun k => Ψ k (-1) :=
    (FloerAnalysis.Transport.mk_comp_perm (topPoint G v v') τ).symm.trans
      (congrArg _ (funext fun k => (hΨθ k).symm))
  have hx' : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I) :=
    hx.trans (congrArg _ (funext fun k => (hΨx k).symm))
  have hy' : y.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I :=
    hy.trans (congrArg _ (funext fun k => (hΨy k).symm))
  obtain ⟨u, hu, -, -, hzero, -⟩ := HS.exists_translateTriangle (M.isCurveFamily_curve 0)
    (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) τ hT' hdisj
    (fun k z hz h => h.imp (fun h => hsecond k ⟨h, hz⟩) fun h => hthird k ⟨h, hz⟩)
    hx' hθ hy' hPdense hPoff₃ hPk
  have hfree : IsWFreeTriangle D.w (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ M.curve 0))
      (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)) x.1 θ.1 y.1) := fun i r =>
    ⟨fun hr => (existsUnique_isTriangleMultiplicity
        (fun c hc => M.w_notMem i 0 (mem_iUnion.2 ⟨c, hc⟩))
        (fun c hc => M.w_notMem i 1 (mem_iUnion.2 ⟨c, hc⟩))
        (fun c hc => M.w_notMem i 2 (mem_iUnion.2 ⟨c, hc⟩)) _).unique hr (hzero _ (hPw ⟨i, rfl⟩)),
      fun hr => hr ▸ hzero _ (hPw ⟨i, rfl⟩)⟩
  have htest := FarFloer.Signs.exists_between_waves_of_margin hG hv hv' hne
    (M.isCurveFamily_curve 0) hε hUG
  filter_upwards [eventually_ncard_regionTriangle_of_cornerSize Δ
    (show (0 : Fin 3) ≠ 1 by decide) (show (1 : Fin 3) ≠ 2 by decide)
    (show (0 : Fin 3) ≠ 2 by decide) hT hadm (x := x) (y := θ) (v := y) hPw hPoff hJ hL hLlim
    (p := 4) (by norm_num) (by norm_num) (hlim 1) τ hT' hdisj hsecond hthird hx' hθ hy' hPdense
    hPk]
    with n hn _
  exact (congrArg Set.ncard (FarFloer.Based.Signs.rigidTriangles_eq_of_waves (M := M) hG hv hsum
    hne rfl rfl subset_rfl hwit (hUK.mono_left subset_union_right) htest hfree
    (fun z hz hzE => hzero z ⟨hzE, hz⟩) Δ hPw hPoff (disjoint_left.2 fun z hz => hz.1)
    (hL n))).trans hn

/-- **Units in generic sets.**  Near the complex structure some family in every generic set has
one rigid triangle through the top on all related generators. -/
theorem exists_nhds_ncard_eq_one_of_waveRegions (hG : IsBandFamily (range D.w ∪ Q) G)
    (hv : |v.1| + |v.2| < 1) (hsum : |v'.1 - v.1| + |v'.2 - v.2| < 1 - (|v.1| + |v.2|))
    (hne : v ≠ v') (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G v))
    (hadm : (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3).IsAdmissible) (hε : 0 < ε)
    (hR : ∀ (x : (withCircles (isDiagramFamily_lower D) hb hab).Generator)
      (y : (withCircles (isDiagramFamily_lower D) hc hac).Generator), R x.1 y.1 →
      ∃ (τ : Equiv.Perm (Fin D.d)) (p p' : Fin D.d → D.Surface),
        x.1 = SymmetricProductSpace.mk p ∧ y.1 = SymmetricProductSpace.mk p' ∧
        ∀ k, HasWaveRegion G D.lower ε v v' k (τ k) (p k) (p' k))
    (Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ D.lower) (range ∘ bandCurve G v)
            (range ∘ bandCurve G v') Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ (x : (withCircles (isDiagramFamily_lower D) hb hab).Generator)
            (y : (withCircles (isDiagramFamily_lower D) hc hac).Generator), R x.1 y.1 →
            (rigidTriangles (range ∘ D.lower) (range ∘ bandCurve G v) (range ∘ bandCurve G v') D.w
              K x.1 (SymmetricProductSpace.mk (topPoint G v v')) y.1).ncard = 1 := by
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  exact FloerAnalysis.exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 2).1
    fun J hJ hlim L hL hLlim =>
      eventually_ncard_eq_one_of_waveRegions hG hv hsum hne hwit hadm hε hR Δ 1 le_rfl J hJ hlim L
        hL hLlim

end FloerTheory.BorderedUniqueness.Finger

end

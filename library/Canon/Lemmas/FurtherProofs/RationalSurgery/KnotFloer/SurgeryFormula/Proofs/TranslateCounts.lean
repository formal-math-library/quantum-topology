import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TranslateRigidity
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingIdentity
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelCounts

/-
The counts of one level for a triple beside the translates at regular data.
-/

/-!
# The counts of one level beside the translates

Let the middle family of a triple lie beside the translates of a winding frame by some small
wave, so that it misses the segment between the basepoints.  Discs without an edge on the cores
then have one multiplicity at both, and where the periodic domains of the first pair and of the
diagram of the knot vanish the selected classes are rigid.  So at regular data the counts of the
classes of a level have the properties that the map of the level needs as soon as the discs of the
family and the cores have one multiplicity at the basepoints and those of index one are finitely
many, and the second vertex is a cycle.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.eq_of_hasClassMultiplicity`: the discs.
* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.hasCounts_of_regular`: the counts.
-/

open scoped Manifold ContDiff Topology Real ENNReal NNReal
open Set Function Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.WindingFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {T : MultiDiagram 3} {F : WindingFrame T.Surface T.d} {ν : ℝ × ℝ}
  (hT : IsTranslateTriple T F ν)

include hT

/-- The two basepoints lie in one region of the diagram of the first pair. -/
theorem IsTranslateTriple.zPoint_mem_connectedComponentIn :
    F.zPoint ∈ connectedComponentIn (circleSet F.lower ∪ circleSet (T.curve 1))ᶜ F.wPoint := by
  set seg : Set T.Surface := (fun r => F.band F.μ (F.s₀, r)) '' Icc (-(1 / 4) : ℝ) (1 / 4)
  have hseg : IsPreconnected seg := isPreconnected_Icc.image _
    ((F.isBand _).contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hsub : seg ⊆ (circleSet F.lower ∪ circleSet (T.curve 1))ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ h
    have hr' := abs_le.2 hr
    exact h.elim (F.notMem_lower (hr'.trans_lt (by norm_num))) (hT.segment r hr')
  exact hseg.subset_connectedComponentIn ⟨-(1 / 4), by norm_num, rfl⟩ hsub
    ⟨1 / 4, by norm_num, rfl⟩

/-- A class of discs of the first pair has one multiplicity at both basepoints. -/
theorem IsTranslateTriple.eq_of_hasClassMultiplicity {x y : SymmetricProductSpace T.Surface T.d}
    (ψ : WhitneyClass (torus (range ∘ T.curve 0)) (torus (range ∘ T.curve 1)) x y)
    {m k : ℤ}
    (hm : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ T.curve 0) (range ∘ T.curve 1)
      F.wPoint ψ m)
    (hk : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ T.curve 0) (range ∘ T.curve 1)
      F.zPoint ψ k) : k = m := by
  have hset : (⋃ l, range (T.curve 0 l) ∪ range (T.curve 1 l)) =
      circleSet F.lower ∪ circleSet (T.curve 1) := by
    rw [iUnion_union_distrib, ← hT.lower]
    rfl
  have hmem := hT.zPoint_mem_connectedComponentIn
  have hw := connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩
  have hz := connectedComponentIn_subset _ _ hmem
  have hk' := CLS.hasClassMultiplicity_of_mem_connectedComponentIn
    (T.isCurveFamily_curve 0).isClosed_range (T.isCurveFamily_curve 1).isClosed_range
    (by simp only [hset]; exact hw) (by simp only [hset]; exact hmem) hm
  exact (CLS.existsUnique_hasClassMultiplicity
    (fun l h => hz (Or.inl (hT.lower ▸ mem_iUnion.2 ⟨l, h⟩)))
    (fun l h => hz (Or.inr (mem_iUnion.2 ⟨l, h⟩))) ψ).unique hk hk'

/-- **No periodic domain of the first pair at `w`** where there is none at `z`, as the two
basepoints lie in one region of this pair. -/
theorem IsTranslateTriple.periodic_null_first (hTw : ∀ m, T.w m = F.wPoint) (i₀ : Fin T.k)
    (hnullY : ∀ f : T.Surface → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (T.curve 1)) (range fun _ : Fin 1 => F.zPoint) f →
        ∀ u ∉ circleSet F.lower ∪ circleSet (T.curve 1), f u = 0)
    (f : T.Surface → ℤ) (hf : IsPeriodicDomain univ (circleSet (T.curve 0))
      (circleSet (T.curve 1)) (range T.w) f) :
    ∀ u ∉ circleSet (T.curve 0) ∪ circleSet (T.curve 1), f u = 0 := by
  rw [hT.lower] at hf ⊢
  refine hnullY f ⟨hf.1, ?_, hf.2.2⟩
  rintro _ ⟨i, rfl⟩
  exact (DomainBoundary.eq_on_regions_of_isPeriodicDomain hf F.wPoint
    (connectedComponentIn_nonempty_iff.1 ⟨_, hT.zPoint_mem_connectedComponentIn⟩)
    F.zPoint hT.zPoint_mem_connectedComponentIn).trans
      (hf.2.1 _ ⟨i₀, hTw i₀⟩)

omit hT in
/-- The discs of the knot's diagram change the level of the cores by the difference of their
multiplicities at the basepoints. -/
theorem sub_eq_of_core_class [Nonempty T.Surface] {Hb H : Fin T.d → ℝ → ℝ}
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    {a c : Fin T.d → Circle → T.Surface} (ha : a = F.lower) (hc : c = F.core)
    (v' v : ↥(torus (range ∘ a) ∩ torus (range ∘ c)))
    (ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v'.1 v.1) {m k : ℤ}
    (hm : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) F.wPoint ψ m)
    (hk : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) F.zPoint ψ k) :
    k - m = F.coreGrading Hb v'.1 - F.coreGrading Hb v.1 := by
  subst ha hc
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  have hmem : ∀ r : ℝ, |r| < 1 → r ≠ 0 →
      F.band F.μ (F.s₀, r) ∈ offCurves (range ∘ F.lower) (range ∘ F.core) := fun r hr hr0 => by
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨fun l h => F.notMem_lower hr (mem_iUnion.2 ⟨l, h⟩),
      fun l h => F.notMem_core hr hr0 (mem_iUnion.2 ⟨l, h⟩)⟩
  rw [(hg F.zPoint (hmem _ (by norm_num) (by norm_num)) k).1 hk,
    (hg F.wPoint (hmem _ (by norm_num) (by norm_num)) m).1 hm]
  exact sub_eq_of_core_disc hW v'.2 v.2 hg

variable (hTw : ∀ m, T.w m = F.wPoint) [Subsingleton (Fin T.k)] (i₀ : Fin T.k)
  [Nonempty T.Surface] (Δ : MultiAnalyticData T)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace T.Surface T.d,
    TangentSpace 𝓘(ℝ, Fin T.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin T.d → ℂ) x}
  (hJ01 : Δ.IsRegularPath p 0 1 (by decide) (J 0 1))
  (hJ12 : Δ.IsRegularPath p 1 2 (by decide) (J 1 2))
  (hJ02 : Δ.IsRegularPath p 0 2 (by decide) (J 0 2))
  (hfred : ∀ T', 1 ≤ T' → HasTriangleFredholm (range ∘ T.curve 0) (range ∘ T.curve 1)
    (range ∘ T.curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T' p)
  (hindex : ∀ T', 1 ≤ T' → HasTriangleFredholmIndex (range ∘ T.curve 0) (range ∘ T.curve 1)
    (range ∘ T.curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T' p)
  {Jt : ℂ → ∀ x : SymmetricProductSpace T.Surface T.d,
    TangentSpace 𝓘(ℝ, Fin T.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin T.d → ℂ) x}
  (hK : Δ.IsRegularFamily p J 0 1 2 Jt)
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin T.d → ℂ) ∞ (Fin T.d → ℂ)
    fun x : SymmetricProductSpace T.Surface T.d => TangentSpace 𝓘(ℝ, Fin T.d → ℂ) x)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace T.Surface T.d → W}
  (he : ∀ i j, i ≠ j → IsStripTarget (E := Fin T.d → ℂ)
    (torus (range ∘ T.curve j)) (torus (range ∘ T.curve i)) e)
  (hcharts : T.HasBoundedCharts 0 1 2 G e (J 0 1) (J 1 2) (J 0 2) Jt 1)
  (hnullY : ∀ f : T.Surface → ℤ, IsPeriodicDomain univ (circleSet F.lower)
    (circleSet (T.curve 1)) (range fun _ : Fin 1 => F.zPoint) f →
      ∀ u ∉ circleSet F.lower ∪ circleSet (T.curve 1), f u = 0)
  (hnullK : ∀ f : T.Surface → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
    (range fun _ : Fin 1 => F.wPoint) f →
      ∀ u ∉ circleSet F.lower ∪ circleSet F.core, f u = 0)
  {Hb H : Fin T.d → ℝ → ℝ}
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)
  (htheta : ∀ (y y' : T.Generator 1 2)
    (ψ : WhitneyClass (torus (range ∘ T.curve 1)) (torus (range ∘ T.curve 2)) y.1 y'.1) (m k : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ T.curve 1) (range ∘ T.curve 2)
      F.wPoint ψ m →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ T.curve 1) (range ∘ T.curve 2)
      F.zPoint ψ k → k = m)
  (hfin : ∀ y y' : T.Generator 1 2, Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ T.curve 1) (range ∘ T.curve 2) (J 1 2) y.1 y'.1))
  {θ : T.Generator 1 2}
  (hcycle : minusDifferential (range ∘ T.curve 1) (range ∘ T.curve 2)
    (fun _ : Fin 1 => F.wPoint) (J 1 2) (Finsupp.single θ 1) = 0)

include hTw i₀ Δ hp hp' hJ01 hJ12 hJ02 hfred hindex hK he hcharts hnullY hnullK hW htheta hfin
  hcycle

/-- **The counts of one level.** -/
theorem IsTranslateTriple.hasCounts_of_regular (t : ℤ) :
    LevelTriangles.HasCounts (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2)
      F.wPoint F.zPoint (F.coreGrading Hb) t (J 0 1) (J 1 2) (J 0 2) Jt θ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have : Subsingleton (Fin (T.pair 0 1 h01).k) := ‹Subsingleton (Fin T.k)›
  have : Subsingleton (Fin (T.pair 0 2 h02).k) := ‹Subsingleton (Fin T.k)›
  have hrange : range T.w = range fun _ : Fin 1 => F.wPoint := by
    rw [range_const]
    exact eq_singleton_iff_unique_mem.2 ⟨⟨i₀, hTw i₀⟩, fun _ ⟨m, hm⟩ => hm.symm.trans (hTw m)⟩
  have hz : F.zPoint ∉ ⋃ i, familySet T.curve i := hT.notMem_curves_iff.2
    ⟨F.notMem_lower (by norm_num), hT.segment _ (by norm_num),
      F.notMem_core (by norm_num) (by norm_num)⟩
  have hnull01 := hT.periodic_null_first hTw i₀ hnullY
  have hnull02 : ∀ f : T.Surface → ℤ, IsPeriodicDomain univ (circleSet (T.curve 0))
      (circleSet (T.curve 2)) (range T.w) f →
        ∀ u ∉ circleSet (T.curve 0) ∪ circleSet (T.curve 2), f u = 0 := by
    rw [hT.lower, hT.core, hrange]
    exact hnullK
  obtain ⟨M₁, hM₁⟩ := (T.pair 0 1 h01).exists_grading_of_periodic_null i₀ hnull01
  obtain ⟨M₂, hM₂⟩ := (T.pair 0 2 h02).exists_grading_of_periodic_null i₀ hnull02
  have key := LevelTriangles.hasCounts_of_regular Δ (i₀ := i₀) (i := 0) (j := 1) (l := 2)
    h01 h12 h02 hp hp' hJ01 hJ12 hJ02 hfred hindex hK G he hcharts hz
    (A := F.coreGrading Hb) (t := t)
    (fun f hf h0 hn => hT.eq_zero_of_nonneg (fun g hg _ u hu => hnullY g hg u hu.2) hf
      ((hf 0).2.1 _ (hTw i₀ ▸ mem_range_self i₀)) h0 hn)
    (fun x y v ψ ψ' m m' k k' hψ hψ' hm hm' hk hk' he' => ?_)
    (fun x x' ψ _ _ hm hk => hT.eq_of_hasClassMultiplicity ψ (hTw i₀ ▸ hm) hk)
    (fun v' v ψ m k hm hk => sub_eq_of_core_class hW hT.lower hT.core v' v ψ (hTw i₀ ▸ hm) hk)
    (fun y y' ψ m k hm hk => htheta y y' ψ m k (hTw i₀ ▸ hm) hk)
    ⟨fun x x' => (Δ.pairData 0 1 h01).finite_indexOneDiscs_of_isMinusRegular hp hp' hJ01.path
        hJ01.isMinusRegular i₀ hM₁ hnull01 x x', hfin,
      fun v v' => (Δ.pairData 0 2 h02).finite_indexOneDiscs_of_isMinusRegular hp hp' hJ02.path
        hJ02.isMinusRegular i₀ hM₂ hnull02 v v'⟩ (θ := θ)
    (by rwa [show (fun _ : Fin 1 => T.w i₀) = fun _ : Fin 1 => F.wPoint from
      funext fun _ => hTw i₀])
  · rwa [hTw i₀] at key
  · rw [hTw i₀] at hm hm'
    have := hT.degree_eq_of_sub_eq hnullY hTw (x := x) (y := y) (v := v)
      (fun ψ μ n h₁ h₂ => (hM₂ v v ψ μ n h₁ (show IsClassMultiplicity (range ∘ T.curve 0)
        (range ∘ T.curve 2) (T.w i₀) ψ n by rwa [hTw i₀])).trans (sub_self _))
      hψ hψ' hm hm' hk hk' he'
    omega

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.WindingFrame

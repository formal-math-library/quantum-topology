/-
A vertex whose differential counts discs over the basepoint.
-/
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Counts

/-!
# Both lenses counted oddly

With the basepoint moved to the second lens the first one is free, so for a generic path it too has
an odd number of discs.  A generic path with both counts odd makes a vertex on which the middle
crossing has a disc of multiplicity zero to one outer crossing and one of multiplicity one to the
other.

## Main results

* `FloerTheory.GenusOneExample.holdsForGenericPath_odd_pointedClass`: the lens of the first
  basepoint has an odd count.
* `FloerTheory.GenusOneExample.levelCount_pointed`: an odd such lens counts once, at multiplicity one.
* `FloerTheory.GenusOneExample.exists_vertex_both`: a vertex with both counts one.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Complex Filter HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel FloerAnalysis
open FurtherTheory FurtherTheory.TrefoilDiagram

noncomputable section

namespace FloerTheory.GenusOneExample

/-- The class of the lens that holds the first basepoint. -/
abbrev pointedClass : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
    (gen 1).1 (gen 0).1 :=
  lensClass abs_one lens_one_I

/-- Off the second basepoint no non-negative domain of non-positive index is there but zero. -/
theorem hasNoFlatDomainsBelow_zPoint {hz : zPoint ∈ offCurves (range ∘ lowerCurve)
    (range ∘ upperCurve)} (f₀ : AngleTorus → ℤ) :
    FloerAnalysis.Cells.HasNoFlatDomainsBelow (diagramAt zPoint hz) f₀ := by
  intro x y ψ g μ hg hw hpos _ hμ hμ0
  obtain ⟨i, hi⟩ := gen_bijective.2 x
  obtain ⟨j, hj⟩ := gen_bijective.2 y
  change gen i = x at hi
  change gen j = y at hj
  subst hi hj
  have hμ' : μ = height i - height j := by
    exact_mod_cast hμ.trans ((diagramAt zPoint hz).maslovIndex_eq_measures (gen i) (gen j)
      ((isMaslovIndex_iff ψ _).2 rfl) hg).symm
  obtain ⟨h1, h2, -⟩ := domain_markedPoints hg
  have h2' : g zPoint = 0 := hw 0
  have h1' := hpos wPoint (mem_offCurves_of_mem_markedPoints (Or.inl rfl))
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> simp_all [height]
  exact ⟨fun q hq => domain_eq_zero hg hij hq, by rw [hij]⟩

/-- **For a generic path the lens of the first basepoint has an odd number of discs**, for data
of the diagram pointed at the second. -/
theorem holdsForGenericPath_odd_pointedClass
    {hz : zPoint ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve)}
    (A : FloerAnalysis.AnalyticData (diagramAt zPoint hz)) :
    A.HoldsForGenericPath fun J =>
      Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) (gen 1).1 (gen 0).1 pointedClass).ncard := by
  have hs : |(1 : ℝ)| = 1 := abs_one
  obtain ⟨f₀, hf, hf₁, hf₀⟩ := exists_domain_lens hs lens_one_I
  obtain ⟨C, hp, hball⟩ := exists_lensChart hs
  have harc : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → 0 ≤ ξ.re → ξ ∈ NICE.arc (-(π / 2)) (π / 2) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := SineBigon.exists_circlePt_of_re_nonneg
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, ht, congrArg Subtype.val he⟩
  have harc' : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → ξ.re ≤ 0 →
      ξ ∈ NICE.arc (π / 2) (-(π / 2) + 2 * π) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := SineBigon.exists_circlePt_of_re_nonpos
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, by rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring]; exact ht,
      congrArg Subtype.val he⟩
  obtain ⟨M, hM⟩ := NICE.exists_bigonModel (Cells.cellPair diagram) hp (x := (gen 1).1)
    (y := (gen 0).1) (gen 1).2 (gen 0).2 hf hf₁ hf₀ (t₀ := -(π / 2)) (t₁ := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (R := 0) (by simp)
    (by rw [coe_gen, ← lens_neg_I 1, ← coe_circlePt_neg_pi_div_two]
        simp [SymmetricProductSpace.points_mk]
        rfl)
    (by rw [coe_gen, ← lens_one_I, ← coe_circlePt_pi_div_two]
        simp [SymmetricProductSpace.points_mk]
        rfl)
    (i := 0) (j := 0)
    (fun ζ ⟨t, ht, h⟩ => h ▸ lens_mem_lower hs (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht) 0)
    (fun ζ ⟨t, ht, h⟩ => h ▸ lens_mem_upper hs (norm_circlePt t)
      (by rw [re_circlePt]
          exact cos_nonpos_of_mem (show t ∈ Icc (π / 2) (3 * π / 2) from
            ⟨ht.1, by linarith [ht.2]⟩)) 0)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := re_nonneg_of_lens_mem_lower hs (k := 0) (mem_closedBall_zero_iff.1 hξ) h
      exact harc h1 h2)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := re_nonpos_of_lens_mem_upper hs (k := 0) (mem_closedBall_zero_iff.1 hξ) h
      exact harc' h1 h2)
  have := subsingleton_whitneyClass 1 0
  obtain ⟨G, hG, hGd, hP⟩ := FloerCount.holdsForGenericPath_odd_of_bigonModel A (x := gen 1)
    (y := gen 0) hf (fun ψ _ => Subsingleton.elim ψ _) (fun q hq => by
      obtain ⟨h1, h2, h3⟩ := domain_markedPoints hf
      rcases exists_eq_markedPoint hf hq with h | h | h <;> rw [h] <;> simp [h1, h2, h3])
    (fun _ => by
      show f₀ zPoint = 0
      simpa using (domain_markedPoints hf).2.1)
    ((isMaslovIndex_iff _ _).2 rfl) (hasNoFlatDomainsBelow_zPoint f₀) M
    (fun q hq h => hf₁ q hq ((hM ▸ hball) ▸ h))
    (fun q hq h => hf₀ q hq ((hM ▸ hp.image_closedBall) ▸ h))
  exact ⟨G, hG, hGd, fun J hJ => (hP J hJ).2⟩

/-- An odd lens of the first basepoint counts once, at multiplicity one. -/
theorem levelCount_pointed {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    (hJ : Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen 1).1 (gen 0).1 pointedClass).ncard) :
    levelCount SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve) wPoint J
      (gen 1).1 (gen 0).1 1 = 1 := by
  have := subsingleton_whitneyClass 1 0
  rw [levelCount, if_neg (not_lt.2 zero_le_one)]
  refine (finsum_eq_single _ pointedClass
    fun ψ hψ => absurd (Subsingleton.elim ψ _) hψ).trans ?_
  rw [if_pos ⟨(isMaslovIndex_iff _ 1).2 rfl,
    fun μ h => (isMaslovIndex_iff _ μ).1 h,
    fun n => by simp [multiplicity_wPoint_iff]⟩]
  exact (ZMod.natCast_mod _ 2).symm.trans
    ((congrArg (fun m : ℕ => (m : ZMod 2)) (Nat.odd_iff.1 hJ)).trans Nat.cast_one)

/-- **A vertex of the based sphere with both lenses counted once**: for every flavour and
structure a vertex, on finitely many generators, with crossings `x`, `y`, `z` and the count one
from `x` to `y` at multiplicity one and to `z` at multiplicity zero, all counts lying at these
two multiplicities. -/
theorem exists_vertex_both (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier) :
    ∃ (n : FloerVertex basedSphere f s) (x y z : n.diagram.spinGenerators s),
      Finite (n.diagram.spinGenerators s) ∧
      (∀ (p q : n.diagram.spinGenerators s) (m : ℤ), levelCount SymmetricProductSpace.mk
        (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint n.path
          p.1.1 q.1.1 m ≠ 0 → m = 0 ∨ m = 1) ∧
      levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path x.1.1 y.1.1 1 = 1 ∧
      levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path x.1.1 z.1.1 0 = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : 0 < analyticDiagram.genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data analyticDiagram hd
  have hz := mem_offCurves_of_mem_markedPoints (q := zPoint) (Or.inr (Or.inl rfl))
  let A' : FloerAnalysis.AnalyticData (diagramAt zPoint hz) :=
    { marked := analyticDiagram.marked
      nearDiagonal := analyticDiagram.nearDiagonal
      metric := analyticDiagram.metric
      isData := analyticDiagram.exists_isNearlySymmetric.elim fun _ h => h.1
      meetsEveryRegion := analyticDiagram.meetsEveryRegion
      disjoint_closure := analyticDiagram.disjoint_closure
      w_mem := fun _ => show zPoint ∈ analyticData.marked from
        analyticData_marked.symm ▸ Or.inr (Or.inl rfl) }
  have hT : A.HoldsForGenericPath (GenericPaths.IsTransverse
      SymmetricProductSpace.mk (range ∘ analyticDiagram.lower) (range ∘ analyticDiagram.upper)) :=
    FurtherTheory.FloerCount.holdsForGenericPath_regularDiscs A hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (FurtherTheory.FloerCount.hasSmoothDiscs A))
      fun J hreg =>
        isTransverse_of_smoothDiscs (FurtherTheory.FloerCount.hasSmoothDiscs A) hp hp' J hreg
  have hb : wPoint ∈ connectedComponentIn
      (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) wPoint :=
    mem_connectedComponentIn (mem_offCurves_of_mem_markedPoints (Or.inl rfl))
  have hP : analyticDiagram.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk analyticDiagram.nearDiagonal
          analyticDiagram.metric J ∧
        ∀ r ∈ Icc (0 : ℝ) 1, IsNearlySymmetric (range ∘ analyticDiagram.lower)
          (range ∘ analyticDiagram.upper) analyticDiagram.marked analyticDiagram.nearDiagonal
          analyticDiagram.metric (J r) :=
    ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ,
      fun J _ => ⟨J.2.1, fun r hr => (J.2.2 r hr).1⟩⟩
  obtain ⟨J, ⟨⟨⟨hJ, hJU⟩, hJT⟩, -, hodd⟩, hodd'⟩ :=
    AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticBridge.holdsForGenericPath_and_data hd
        (AnalyticBridge.holdsForGenericPath_and_data hd
          (AnalyticBridge.holdsForGenericPath_and_data hd hP hT)
          (holdsForGenericPath_odd_lensClass hb A))
        (holdsForGenericPath_odd_pointedClass A'))
  let n : FloerVertex basedSphere f s :=
    { diagram := analyticDiagram
      path := J
      inclusion_basepoint := rfl
      isAdmissible := isAdmissibleFor f s
      mem_generic := ⟨hJ, ⟨_, isNeighbourhoodFor, hJU⟩, hJT⟩ }
  let g : Fin 3 → n.diagram.spinGenerators s := fun i =>
    ⟨generator i, (Set.ext_iff.1 (spinGenerators_eq_univ s) (generator i)).2 trivial⟩
  have hg : Function.Surjective g := fun p =>
    (generator_bijective.2 p.1).imp fun _ hi => Subtype.ext hi
  refine ⟨n, g 1, g 0, g 2, Finite.of_surjective g hg, fun p q m hm => ?_,
    levelCount_pointed hodd', levelCount_free hodd⟩
  obtain ⟨i, rfl⟩ := hg p
  obtain ⟨j, rfl⟩ := hg q
  by_contra h
  refine hm (levelCount_eq_zero J ?_)
  by_contra hne
  push Not at hne h
  revert hne h
  fin_cases i <;> fin_cases j <;> simp [TrefoilDiagram.height] <;> omega

end FloerTheory.GenusOneExample

end

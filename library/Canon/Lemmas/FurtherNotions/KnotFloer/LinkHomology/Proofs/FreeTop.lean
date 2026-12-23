/-
Lemmas only: free homology over the integers gives the homology modulo two a greatest degree.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.NonVanishing
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.OneGenerator

/-!
# The greatest degree of free homology

When the hat group of a diagram over the integers is free and not zero, some cycle modulo two is no
boundary.  So the homology of the hat complex over the field with two elements is not zero, and it
has a greatest degree.

## Main results

* `FurtherNotions.KnotFloer.exists_isGreatest_classDegrees_of_notMem`: complexes with homology.
* `FurtherNotions.KnotFloer.exists_isGreatest_of_free`: diagrams.
-/

open Set Finsupp HeegaardFloer FloerAnalysis FarFloer FarFloer.Based FurtherNotions.LinkKnotFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

/-- A complex with finitely many generators in which some cycle is no boundary has homology of a
greatest degree. -/
theorem exists_isGreatest_classDegrees_of_notMem {G : Type*} [Finite G] {M : G → ℤ}
    {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (hd : ∀ x, ∀ y ∈ (d (single x 1)).support, M y = M x - 1) {v : G →₀ ZMod 2} (hv : d v = 0)
    (hb : v ∉ LinearMap.range d) : ∃ c, IsGreatest (classDegrees d M) c := by
  classical
  have hne : (classDegrees d M).Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    refine hb ?_
    have hsum : ∑ e ∈ v.support.image M, supportedPart {x | M x = e} v = v := by
      ext x
      rw [Finsupp.finsetSum_apply]
      by_cases hx : x ∈ v.support
      · rw [Finset.sum_eq_single (M x) (fun e _ he => ?_)
          fun h => absurd (Finset.mem_image_of_mem M hx) h, supportedPart_apply, filter_apply]
        · exact if_pos rfl
        · rw [supportedPart_apply, filter_apply]
          exact if_neg he.symm
      · refine (Finset.sum_eq_zero fun e _ => ?_).trans (notMem_support_iff.1 hx).symm
        rw [supportedPart_apply, filter_apply, notMem_support_iff.1 hx, ite_self]
    rw [← hsum]
    refine Submodule.sum_mem _ fun e _ => ?_
    by_contra he
    refine hno.subset (show e ∈ classDegrees d M from ⟨_, supportedPart_mem _ v, ?_, he⟩)
    rw [← SignedKnotFloer.supportedPart_of_homogeneous (f := d) (N := M) (N' := M) (c := -1)
      (fun x y hy => hd x y hy), hv, map_zero]
  obtain ⟨c, hc, hmax⟩ := ((finite_range M).subset fun e he =>
    exists_eq_of_mem_classDegrees he).exists_maximal hne
  exact ⟨c, hc, fun e he => (le_total e c).elim id fun h => hmax he h⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **Free homology over the integers** gives the homology modulo two a greatest degree. -/
theorem exists_isGreatest_of_free {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)
    (hD : D.IsAdmissible) (or : D.Orientations) {M : D.Generator → ℤ}
    (hM : ∀ x y m, (AnalyticBridge.pointed D hd).HasDegreeDifference x y m → M x - M y = m) :
    D.HoldsForGenericPath fun J => Module.Free ℤ (D.integralHomology or J .hat univ) →
      Nontrivial (D.integralHomology or J .hat univ) →
        ∃ c, IsGreatest (classDegrees (IsKnotFilteredComplex.hatDifferential
          SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J) M) c := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : Finite D.Generator := (hatDiagram D hd).finite_generator
  have := Fintype.ofFinite D.Generator
  refine AnalyticBridge.holdsForGenericPath_of_data D hd
    (NearlySymmetricData.HoldsForGenericPath.mono
      (NearlySymmetricData.HoldsForGenericPath.and_isPath
        (SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp'))
          fun J ⟨hr, hJ⟩ hf hn => ?_)
  obtain ⟨e⟩ := nonempty_integralHomology_hat_equiv hd or (J := J)
    (SuturedPaths.finite_hatOrbit (hatData D hd) hp hp' (isAdmissible_hatDiagram D hd hD) hJ hr)
    (Equiv.Set.univ D.Generator)
  rw [hatDifferential_eq_countMap hd hD hp hp' or hJ hr]
  obtain ⟨v, hv, hb⟩ : ∃ v, countMap (ZMod 2) (hatCount hd or J) v = 0 ∧
      ∀ b, countMap (ZMod 2) (hatCount hd or J) b ≠ v := by
    by_contra! hno
    have hs : Subsingleton (CyclesModBoundaries (countMap ℤ (hatCount hd or J))) :=
      subsingleton_of_free (countMap_countMap_int (sum_hatCount_mul_hatCount hd hD hp hp' or hJ hr))
        (Module.Free.of_equiv e.toIntLinearEquiv) hno
    exact not_subsingleton _ (@Equiv.subsingleton _ _ e.toEquiv hs)
  refine exists_isGreatest_classDegrees_of_notMem (G := D.Generator) (fun x y hy => ?_) hv
    fun ⟨b, h⟩ => hb b h
  -- a counted disc avoids the basepoint and has index one
  obtain ⟨t⟩ : Nonempty (SuturedPaths.HatOrbit (D := hatDiagram D hd) J x y) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact mem_support_iff.1 hy ((linearCombination_finsum_single_apply _ x y).trans
      ((congrArg Int.cast (finsum_of_isEmpty _)).trans Int.cast_zero))
  obtain ⟨⟨φ, hw, hμ⟩, -⟩ := t
  have h := hM x y 1 ⟨φ, 1, fun _ => 0, hμ, fun i => (hw i 0).2 rfl, by simp [maslovDifference]⟩
  omega

end FurtherNotions.KnotFloer

end

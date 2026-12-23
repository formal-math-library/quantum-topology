/-
The sutured Floer groups of a diagram do not depend on the path.
-/
import Canon.Lemmas.FloerApplications.Sutured.GenericPathsAnd
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Lemmas.FloerTheory.SuturedJoined.CappedClasses
import Canon.Lemmas.FurtherNotions.SuturedPaths.Weights

/-!
# The groups of a diagram at a regular path

The homology of an admissible balanced diagram, and each of its summands for a `Spin^c` structure,
is the same at generic paths.  It is that of every path whose continuation to a capping is regular
for the hat complex, so it can be read off at one such path (Juhász, *Holomorphic discs and sutured
manifolds*, p.17).

## Main results

* `FurtherNotions.SuturedPaths.holdsForGenericPath_homology_equiv`: the groups of one regular path.
* `FurtherNotions.SuturedPaths.exists_path_homology_equiv`: there is such a path.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer.Based

noncomputable section

namespace FurtherNotions.SuturedPaths

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- The paths with the homology of a given one, for all generators and for those of each `Spin^c`
structure. -/
def HasHomologyOf (or : T.Orientations) (J₀ J : T.Path) : Prop :=
  Nonempty (T.homology J or univ ≃+ T.homology J₀ or univ) ∧
    ∀ s, Nonempty (T.spincHomology J or s ≃+ T.spincHomology J₀ or s)

/-- **Generic paths have the groups of every regular path.**  The path is regular when its
continuation to a capping is regular for the hat complex. -/
theorem holdsForGenericPath_homology_equiv (hD : D.IsAdmissible) (hs : 0 < D.size)
    {K : Set D.Surface} (C : D.Capping K) (hK : IsCompact K)
    (hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions) (or : T.Orientations) {J₀ : T.Path}
    (hr₀ : (cappedDiagram C hs).IsHatRegular 4 (C.pushPath J₀.1)) :
    T.HoldsForGenericPath (HasHomologyOf or J₀) := by
  obtain ⟨o', r, hmul, hw⟩ := exists_weightedSystem C hs hK hV hout or
  obtain ⟨A, hAp, hA, hgen⟩ := exists_cappedData C hK hV hs
  have hp : (2 : ENNReal) < 4 := Orientation.two_lt_four
  have hp' : (4 : ENNReal) ≠ ⊤ := Orientation.four_ne_top
  have key : ∀ J : T.Path, (cappedDiagram C hs).IsHatRegular 4 (C.pushPath J.1) →
      ∀ G : Set D.Generator, (∀ x y : D.Generator,
        (∃ s, D.IsGeneratorSpinc x s ∧ D.IsGeneratorSpinc y s) → (x ∈ G ↔ y ∈ G)) →
        Nonempty (T.homology J or G ≃+ T.homology J₀ or G) := by
    intro J hr G hG
    obtain ⟨e⟩ := nonempty_homology_equiv_weighted C hs or o' r hK hV hout hw J
      (fun _ _ => finite_hatOrbit A hp hp' (isAdmissible_cappedDiagram C hs hD) (hAp J) hr _ _) G
    obtain ⟨e₀⟩ := nonempty_homology_equiv_weighted C hs or o' r hK hV hout hw J₀
      (fun _ _ => finite_hatOrbit A hp hp' (isAdmissible_cappedDiagram C hs hD) (hAp J₀) hr₀ _ _) G
    obtain ⟨u⟩ := nonempty_cyclesModBoundaries_equiv_capped C hs hA o' r hD hp hp'
      (fun _ h => isTamedPath A.toNearlySymmetricData h) hmul (S := C.generatorEquiv '' G)
      (fun x y φ _ => by
        obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective x
        obtain ⟨y, rfl⟩ := C.generatorEquiv.surjective y
        refine (C.generatorEquiv.injective.mem_set_image).trans (Iff.trans (hG x y ?_)
          (C.generatorEquiv.injective.mem_set_image).symm)
        exact FarFloer.Sutured.exists_isGeneratorSpinc_of_capped_class C φ) (hAp J) (hAp J₀) hr hr₀
    exact ⟨(e.trans u.toAddEquiv).trans e₀.symm⟩
  refine hgen _ _ (holdsForGenericPath_isHatRegular A hp hp') fun J J₁ he hr₁ => ?_
  have hr := isHatRegular_congr he hr₁
  refine ⟨key J hr univ fun _ _ _ => Iff.rfl, fun s => key J hr _ fun x y ⟨t, hx, hy⟩ => ?_⟩
  exact ⟨fun h => (D.existsUnique_isGeneratorSpinc x).unique h hx ▸ hy,
    fun h => (D.existsUnique_isGeneratorSpinc y).unique h hy ▸ hx⟩

/-- **The groups at generic paths are those of one path.** -/
theorem exists_path_homology_equiv (hD : D.IsAdmissible) (or : T.Orientations) :
    ∃ J₀ : T.Path, T.HoldsForGenericPath (HasHomologyOf or J₀) := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · obtain ⟨J₀, hJ₀, -⟩ := T.exists_path_eq_I
    have h0 : ∀ (J : T.Path) x y, or.signedCount J.1 x y (D.IsCounted x y) = 0 := fun J x y =>
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg (D.not_isCounted_of_size_eq_zero hs x y φ)
    have hd : ∀ (J : T.Path) G, Nonempty (T.homology J or G ≃+ T.homology ⟨J₀, hJ₀⟩ or G) := by
      intro J G
      have h : or.signedDifferential J.1 D.IsCounted G =
          or.signedDifferential J₀ D.IsCounted G := by
        simp only [CoherentOrientation.signedDifferential, h0, h0 ⟨J₀, hJ₀⟩]
      unfold SurfaceFloerData.homology CoherentOrientation.signedHomology
      rw [h]
      exact ⟨AddEquiv.refl _⟩
    exact ⟨⟨J₀, hJ₀⟩, SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
      ⟨hd J univ, fun s => hd J {x | D.IsGeneratorSpinc x s}⟩⟩
  · obtain ⟨K, hK, hV, hout⟩ := D.exists_compact_inner T
    obtain ⟨C⟩ := D.exists_capping hK
    obtain ⟨A, -, -, hgen⟩ := exists_cappedData C hK hV hs
    have hr : T.HoldsForGenericPath fun J =>
        (cappedDiagram C hs).IsHatRegular 4 (C.pushPath J.1) :=
      hgen _ _ (holdsForGenericPath_isHatRegular A Orientation.two_lt_four Orientation.four_ne_top)
        fun J J₁ he hr₁ => isHatRegular_congr he hr₁
    obtain ⟨J₀, hr₀, -⟩ := hr.exists_and hr
    exact ⟨J₀, holdsForGenericPath_homology_equiv hD hs C hK hV hout or hr₀⟩

end FurtherNotions.SuturedPaths

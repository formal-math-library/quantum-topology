/-
The discs of a generic path of a strongly admissible diagram are balanced.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedSquare
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedTripleModel
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.FurtherNotions.PlusHomology.TwistedSquare

/-!
# Balanced discs at a generic path

For a `Spin^c` structure for which a diagram is strongly admissible, a generic path has finitely
many discs of index one between the generators, and the signs of the broken pairs with one domain
cancel: over the classes that do not cover the surface once by the oriented ends of the moduli
spaces, and over those that do by the vanishing of the signed degeneration count.  So the complex
`CF^∞` with totally twisted coefficients is a complex (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Theorem 4.1 and Lemma 4.14).

## Main results

* `FurtherNotions.PlusHomology.holdsForGenericPath_hasBalancedDiscs`: balanced discs.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FarFloer.Signs.Degeneration
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FurtherNotions.PlusHomology

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {J : D.StructurePath}

omit [CompactSpace M] in
/-- In genus zero there is no disc of index one. -/
theorem isEmpty_disc_of_genus_eq_zero (h0 : ¬ 0 < D.genus + 1 - 1) (x y : D.Generator) :
    IsEmpty (Disc D.lower D.upper J x y) := by
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have hsub : Subsingleton D.SymProduct := by
    have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => absurd i.2 (by omega)⟩
    exact SymmetricProductSpace.isQuotientMap_mk.surjective.subsingleton
  refine ⟨?_⟩
  rintro ⟨φ, O, u, ⟨-, hw, hφ, -⟩, -⟩
  obtain ⟨c, c', hne⟩ :=
    GLUA.exists_ne_of_isMaslovIndex ha hb hab x.2 φ.2 one_ne_zero hw hφ
  exact hne (Subsingleton.elim _ _)

variable {hd : 0 < D.genus + 1 - 1} (hJ : IsRegular D hd J) (or : D.Orientations)

include hJ

omit [CompactSpace M] in
/-- At a regular path the signs of the composable pairs with one domain cancel. -/
theorem finsum_isDomain_eq_zero {x v : D.Generator} {f : D.Surface → ℤ}
    [Finite {t : Composable D.lower D.upper J x v //
      IsDomain (range ∘ D.lower) (range ∘ D.upper) (glue t) f}] :
    ∑ᶠ t : {t : Composable D.lower D.upper J x v //
        IsDomain (range ∘ D.lower) (range ∘ D.upper) (glue t) f},
      discSign or J t.1.2.1 * discSign or J t.1.2.2 = 0 := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have hpairs := hasSignedPairs_of_isMinusRegular (data D hd) rfl hp hp' hJ.1 hJ.2 (fun _ h => h) or
  have hfull := signedFull_eq_zero (D := pointed D hd) rfl (data D hd) hJ.1 hJ.2 (fun _ h => h) or
  by_cases h1 : x = v ∧ ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = 1
  · obtain ⟨rfl, h1⟩ := h1
    refine Eq.trans ?_ ((finsum_full_eq_signedFull (o := or) x).trans (hfull x))
    have hiff : ∀ t : Composable D.lower D.upper J x x,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) (glue t) f ↔
          IsFull D.lower D.upper (glue t) := fun t =>
      ⟨fun h p hp => (h p hp 1).2 (h1 p hp).symm, fun h p hp n =>
        ⟨fun hn => ((existsUnique_mult (glue t) hp).unique hn (h p hp)).trans (h1 p hp).symm,
          fun hn => (hn.trans (h1 p hp)) ▸ h p hp⟩⟩
    exact finsum_eq_of_bijective (Equiv.subtypeEquivRight hiff) (Equiv.bijective _) fun _ => rfl
  refine finsum_eq_zero_of_fibres _ (fun t => glue t.1) fun χ => ?_
  by_cases hχ : IsDomain (range ∘ D.lower) (range ∘ D.upper) χ f ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2
  · refine Eq.trans ?_ ((finsum_glue_eq (o := or) χ).trans (hpairs x v χ hχ.2 fun h => h1
      ⟨h.1, fun p hp => ((hχ.1 p hp 1).1 (h.2 p hp)).symm⟩))
    refine finsum_eq_of_bijective (fun t => ⟨t.1.1, t.2⟩) ⟨?_, ?_⟩ fun t => rfl
    · exact fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    · rintro ⟨t, rfl⟩
      exact ⟨⟨⟨t, hχ.1⟩, rfl⟩, rfl⟩
  · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨⟨t, hn⟩, ht⟩ => hχ ?_⟩ _
    obtain rfl := ht
    exact ⟨hn, (isMaslovIndex_juxtapose ha hb hab x.2 t.1.2 v.2 t.2.1.1.2 t.2.2.1.2 2).2 rfl⟩

omit hJ in
/-- **A generic path has balanced discs** on the generators of a structure for which the diagram is
strongly admissible, whatever the system of orientations. -/
theorem holdsForGenericPath_hasBalancedDiscs {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hadm : D.IsAdmissibleFor .infinity s) :
    D.HoldsForGenericPath fun J => ∀ or : D.Orientations,
      HasBalancedDiscs D.lower D.upper or J D.basepoint (D.spinGenerators s) := by
  have hz := RationalGrading.basepoint_mem_offCurves D
  by_cases hd : 0 < D.genus + 1 - 1
  · refine AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticBridge.holdsForGenericPath_isRegular D hd) fun J hJ or => ?_
    have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hp : (2 : ℝ≥0∞) < 3 := by norm_num
    have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    have : Finite D.Generator := AnalyticBridge.finite_generator D
    obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
    have hS := (data D hd).squareInputs hp hp' hJ.1 hJ.2 rfl hw
    have hclosed : ∀ x ∈ D.spinGenerators s, ∀ y, Disc D.lower D.upper J x y →
        y ∈ D.spinGenerators s := fun x hx y r =>
      (SpinClass.mem_spinGenerators_iff_joined D hx).2 ⟨r.1.1⟩
    have hanti := AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
      (hd := hd) (hadm.1 (show (-1 : ℤ) ∈ Flavour.infinity.levels from trivial))
      (AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s)))
    have hfin : ∀ x ∈ D.spinGenerators s, ∀ y, Finite (Disc D.lower D.upper J x y) := by
      intro x hx y
      rcases isEmpty_or_nonempty (Disc D.lower D.upper J x y) with he | ⟨⟨r⟩⟩
      · infer_instance
      have := DiscLevels.finite_of_exponent_antichain (T := Disc D.lower D.upper J x y)
        (fun t => exponent D.lower D.upper w t.1.1) (hS.finite x y) (fun _ => True)
        fun t t' _ _ => (data D hd).exponent_eq_of_le_of_strong hw hanti hx (hclosed x hx y r)
          t.1.2 t'.1.2 (fun i => hS.nonneg _ _ _ ⟨_, t.2.2⟩ i)
            fun i => hS.nonneg _ _ _ ⟨_, t'.2.2⟩ i
      exact Finite.of_injective (fun t => (⟨t, trivial⟩ : {t : Disc D.lower D.upper J x y // True}))
        fun _ _ h => congrArg Subtype.val h
    refine ⟨hz, hclosed, fun x hx => ?_, ?_, fun x hx v f => ?_⟩
    · have := hfin x hx
      infer_instance
    · rintro x hx y ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ n hn
      exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ.1 hu hz hn
    · have : ∀ y, Finite (Disc D.lower D.upper J x y × Disc D.lower D.upper J y v) := fun y => by
        rcases isEmpty_or_nonempty (Disc D.lower D.upper J x y) with he | ⟨⟨r⟩⟩
        · infer_instance
        have := hfin x hx y
        have := hfin y (hclosed x hx y r) v
        infer_instance
      exact finsum_isDomain_eq_zero hJ or
  · have he := fun (J : D.StructurePath) => isEmpty_disc_of_genus_eq_zero (J := J) hd
    refine ⟨univ, isOpen_univ, mem_univ _, univ, .univ, dense_univ, fun J _ or => ?_⟩
    have : ∀ x, IsEmpty (Σ y, Disc D.lower D.upper J.1 x y) := fun x =>
      ⟨fun t => (he _ x t.1).false t.2⟩
    exact ⟨hz, fun x _ y r => (he _ x y).elim r, fun x _ => inferInstance,
      fun x _ y r => (he _ x y).elim r,
      fun x _ v f => @finsum_of_isEmpty _ _ _ ⟨fun t => (he _ x t.1.1).false t.1.2.1⟩ _⟩

end FurtherNotions.PlusHomology

end

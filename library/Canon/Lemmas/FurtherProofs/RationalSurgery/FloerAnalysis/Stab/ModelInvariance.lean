/-
The model of a stabilised diagram has the hat complex of the diagram for generic paths.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DataChange
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FloerAnalysis.Stab.ContainingData
import Canon.Lemmas.FloerAnalysis.Stab.ModelEquivalence
import Canon.Lemmas.FloerAnalysis.Stab.ModelRegular
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.ModelGradings

/-!
# Invariance for the model of a stabilised diagram

When the point of the connected sum lies in the region of a basepoint, a regular path of suitable
data of a diagram has a split path that is regular for the model and has the same hat complex.
As regular paths of one diagram have equivalent hat complexes, whatever their data, the hat
complexes of the diagram and of its model are equivalent for generic paths (Ozsváth and Szabó,
Theorem 10.1).

The facts on one diagram, that regular paths are generic, have finitely many counted discs and
equivalent hat complexes, are taken as hypotheses.

## Main results

* `FloerAnalysis.Stab.areEquivalent_of_isHatRegular`: independence of the data for one diagram.
* `FloerAnalysis.Stab.areEquivalentForGenericPaths_modelDiagram`: invariance for the model.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Regular paths of two choices of data** have equivalent hat complexes, when this holds for
those of one choice and regular paths are generic. -/
theorem areEquivalent_of_isHatRegular {E : PointedDiagram} {z : Finset E.Surface}
    (hgen : ∀ B : AnalyticData E, B.HoldsForGenericPath (E.IsHatRegular p))
    (hfix : ∀ (B : AnalyticData E)
      (J J' : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)),
      B.IsPath J → B.IsPath J' → E.IsHatRegular p J → E.IsHatRegular p J' →
        AreHatEquivalent E J z E J' z)
    {B B' : AnalyticData E}
    {J J' : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)}
    (hJ : B.IsPath J) (hJr : E.IsHatRegular p J) (hJ' : B'.IsPath J')
    (hJr' : E.IsHatRegular p J') : AreHatEquivalent E J z E J' z :=
  B.rel_of_two_data B' (E.IsHatRegular p)
    (R := fun I I' => AreHatEquivalent E I z E I' z) (fun _ _ _ h h' => h.trans h') (hfix B)
    (hfix B') (fun B'' _ => hgen B'') hJ hJr hJ' hJr'

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- **Invariance for the model**, when the point of the connected sum is in the region of a
basepoint. -/
theorem areEquivalentForGenericPaths_modelDiagram (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : D.IsAdmissible)
    (hreg : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    {z : Finset D.Surface} (hz : Disjoint (c.coord 0).source (z : Set D.Surface))
    {z' : Finset (modelDiagram D c hc hdis).Surface}
    (hz' : (z' : Set (modelDiagram D c hc hdis).Surface) = oldMap c '' z)
    (hzc : ∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i))
    (hgen : ∀ E : PointedDiagram, E.IsAdmissible → ∀ B : AnalyticData E,
      B.HoldsForGenericPath (E.IsHatRegular p))
    (hfix : ∀ E : PointedDiagram, E.IsAdmissible → ∀ (B : AnalyticData E) (w : Finset E.Surface)
      (J J' : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)),
      B.IsPath J → B.IsPath J' → E.IsHatRegular p J → E.IsHatRegular p J' →
        AreHatEquivalent E J w E J' w)
    (hhat : ∀ (B : AnalyticData D)
      (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      B.IsPath J → D.IsHatRegular p J →
        (∀ x y : D.Generator,
          {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
            IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
              IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
              (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite) ∧
        ∀ (x y : D.Generator)
          (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
          IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
            (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 φ).Finite)
    (data : AnalyticData D) (data' : AnalyticData (modelDiagram D c hc hdis)) :
    AreHatEquivalentForGenericPaths data z data' z' := by
  have hstab : PointedDiagram.IsStabilisation D (z : Set D.Surface) (modelDiagram D c hc hdis)
      (z' : Set (modelDiagram D c hc hdis).Surface) :=
    (PointedDiagram.isStabilisation_iff _ _ _ _).2
      ⟨_, hz' ▸ isStabilisation_modelDiagram D c hc hdis hz⟩
  have hD' := hstab.isAdmissible hD
  -- data of the diagram that hold the tuples with a point in the disc, and data of the model
  have hKs : closedBall (0 : ℂ) 1 ⊆ (c.coord 0).target := by
    rw [hc]; exact closedBall_subset_ball (by norm_num)
  have hKsrc : (c.coord 0).symm '' closedBall 0 1 ⊆ (c.coord 0).source := by
    rintro _ ⟨v, hv, rfl⟩
    exact (c.coord 0).map_target (hKs hv)
  obtain ⟨A, -, -, -, hKA, -⟩ := exists_data_containing data
    ((isCompact_closedBall _ _).image_of_continuousOn ((c.coord 0).continuousOn_symm.mono hKs))
    (disjoint_left.2 fun x hx hU => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hU
      exact disjoint_left.1 hdis (hKsrc hx) (Or.inl
        (hj.imp (fun h => mem_iUnion.2 ⟨j, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩)))
  have hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal := fun x ⟨a, ha, haK⟩ =>
    hKA x ⟨a, ha, image_mono ball_subset_closedBall (not_not.1 haK)⟩
  obtain ⟨A', χ, -, -, hχ, hχI, hχ0, hχ1, hpath⟩ := exists_modelData D c hc hdis A hAV
  -- the generic sets and a regular path to split
  have key : ∀ {E : PointedDiagram}, E.IsAdmissible → ∀ B : AnalyticData E,
      B.HoldsForGenericPath fun J => B.IsPath J ∧ E.IsHatRegular p J := fun hE B => by
    obtain ⟨G, hG, hGd, hGP⟩ := hgen _ hE B
    exact ⟨G, hG, hGd, fun J hJ => ⟨J.2.1, hGP J hJ⟩⟩
  obtain ⟨I, ⟨hI, hIr⟩, -⟩ :=
    A.toNearlySymmetricData.exists_of_holdsForGenericPath (key hD A) (key hD A)
  obtain ⟨hcls, horb⟩ := hhat A I hI hIr
  have hsq : D.hatDifferential I ∘ₗ D.hatDifferential I = 0 :=
    (hfix D hD A z I I hI hI hIr hIr).1.1.d_comp_d
  have hmem : newMap c (AngleTorus.mk 1 1) ∈ newMap c '' (range torusLower ∪ range torusUpper) :=
    ⟨torusLower 1, Or.inl (mem_range_self _), rfl⟩
  have hIr' := isHatRegular_model (hc := hc) (hdis := hdis) hp hp' hI
    (isSplitPair_modelData hreg hAV hI hχ hχI hχ0 hχ1)
    (hχ1.filter_mono (nhds_le_nhdsSet hmem)) hIr
  have hlev : ∀ L : (modelDiagram D c hc hdis).Generator → ℤ,
      (modelDiagram D c hc hdis).IsLevel z' L ↔ D.IsLevel z (L ∘ modelGenerator hc hdis) :=
    fun L => by
      have key := isLevel_modelGenerator_iff (hc := hc) (hdis := hdis) z z' hz' hz hzc
        (L ∘ modelGenerator hc hdis)
      rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at key
  refine ⟨_, _, key hD data, key hD' data', fun J J' hJ hJ' => ?_⟩
  refine (areEquivalent_of_isHatRegular (hgen D hD) (fun B => hfix D hD B z) hJ.1 hJ.2 hI
    hIr).trans ((areEquivalent_modelDiagram hreg hAV hI hχ hχI hχ0 hχ1 hcls horb hz hz'
      hasDegreeDifference_modelGenerator_iff hlev
      hsq).trans ?_)
  exact areEquivalent_of_isHatRegular (hgen _ hD') (fun B => hfix _ hD' B z') (hpath I hI) hIr'
    hJ'.1 hJ'.2

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

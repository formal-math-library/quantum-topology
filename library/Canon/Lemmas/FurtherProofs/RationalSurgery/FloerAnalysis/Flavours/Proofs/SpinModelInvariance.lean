/-
The models of a stabilisation keep the counts on stabilised pairs of closed sets.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusModelInvariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.SpinStabilisation

/-!
# The models on labelled generators

The bijection of the generators of a diagram with those of its model adds the crossing of the new
circles, so it carries a closed set onto the set over it along the map of the connected sum.  On
long necks, where the discs of bounded multiplicity are confined, it carries the orbits of index
one and multiplicity at most `N` between members of the set to those between the members over it,
so, as it keeps the relative degrees, the counts on the two sets are equivalent up to `N` by maps
that pass degrees: the invariance of the homology of each
Spin^c structure under stabilisation (Ozsváth and Szabó, Holomorphic disks, Section 10).

## Main results

* `FloerAnalysis.FlavourLevels.exists_model_setCount_eq`: a model with the counts up to `N`.
* `FloerAnalysis.FlavourLevels.hasPlusModelInvarianceOn`: the invariance on closed sets.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels
open FurtherProofs.RationalSurgery
open PointedDiagram Stab

/-- A generator is in a set exactly when the model generator over it is in the stabilised set. -/
theorem IsStabilisedSet.mem_iff_modelGenerator {D : PointedDiagram}
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
    {f : D.Surface → (modelDiagram D c hc hdis).Surface}
    (hf : EqOn f (oldMap c) (c.coord 0).sourceᶜ) {S : Set D.Generator}
    {S' : Set (modelDiagram D c hc hdis).Generator} (h : IsStabilisedSet f S S')
    (x : D.Generator) : x ∈ S ↔ modelGenerator hc hdis x ∈ S' := by
  refine h x _ fun a ha => ?_
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (mem_iUnion_lower_of_mem_points ha)
  rw [coe_modelGenerator_oldMap, hf ((notMem_coord_source D c hdis).1 i t)]
  exact points_gluePoint (e := oldMap c) (x.1, _) ▸
    Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ ha)

/-- **For each `N` a model at a point of the region of the basepoint has, up to `N`, the counts of
the diagram** on every set and the set over it, under a bijection that keeps the degrees. -/
theorem exists_model_setCount_eq {D : PointedDiagram} (hk : D.k = 1) (hD : D.IsAdmissible)
    (N : ℕ) :
    ∃ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (f : OpenPartialHomeomorph D.Surface (modelDiagram D c hc hdis).Surface)
      (m : Fin D.k) (m' : Fin (modelDiagram D c hc hdis).k) (A : AnalyticData D) (J : PlusPath D)
      (A' : AnalyticData (modelDiagram D c hc hdis)) (K : PlusPath (modelDiagram D c hc hdis)),
      IsPlusRegular A J ∧ IsPlusRegular A' K ∧
      c.point 0 ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m) ∧
      IsStabilisationMap D (modelDiagram D c hc hdis) (c.point 0) f ∧
      f '' range D.w = range (modelDiagram D c hc hdis).w ∧
      ∀ (S : Set D.Generator) (S' : Set (modelDiagram D c hc hdis).Generator),
        IsStabilisedSet f S S' → ∃ e : S ≃ S',
          (∀ x y d, setDegree (modelDiagram D c hc hdis) S' (e x) (e y) d ↔ setDegree D S x y d) ∧
          ∀ x y (n : ℤ), 0 ≤ n → n ≤ N →
          setCount (modelDiagram D c hc hdis) m' K S' (e x) (e y) n =
            setCount D m J S x y n := by
  obtain ⟨A, J, m, c, hc, hdis, A', J', hJ, hm, hJ', horb⟩ := exists_model_levelOrbits hk hD N
  obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram D c hc hdis
  obtain ⟨hD', hk'⟩ :=
    admissible_and_k_of_isStabilisationAt hk hD (isStabilisationAt_model hc hdis)
  obtain ⟨K, hK, hcount⟩ := exists_isPlusRegular_setCount_eq hk hD hk' hD'
    (modelGenerator hc hdis) (S := univ) (S' := univ) (fun _ => iff_of_true trivial trivial) m m hJ
    hJ' (fun x _ y _ n _ hn => horb x y n hn)
  refine ⟨c, hc, hdis, f, m, m, A, J, A', K, hJ, hK, hm, hf, ?_, fun S S' hSS' => ?_⟩
  · show f '' range D.w = range (oldMap c ∘ D.w)
    rw [range_comp (oldMap c) D.w]
    exact EqOn.image_eq fun _ ⟨j, hj⟩ => hj ▸ hold ((notMem_coord_source D c hdis).2.2 j)
  · exact ⟨(modelGenerator hc hdis).subtypeEquiv (hSS'.mem_iff_modelGenerator hold),
      fun x y => hasDegreeDifference_modelGenerator_iff x.1 y.1,
      fun x y n h0 hn => hcount ⟨x.1, trivial⟩ ⟨y.1, trivial⟩ n h0 hn⟩

/-- **The models keep the counts on closed sets up to each multiplicity.** -/
theorem hasPlusModelInvarianceOn : HasPlusModelInvarianceOn := by
  intro D hk hD N
  obtain ⟨c, hc, hdis, f, m, m', A, J, A', K, hJ, hK, hm, hf, hw, h⟩ :=
    exists_model_setCount_eq hk hD N
  refine ⟨c, hc, hdis, f, ⟨m, hm⟩, hf, hw, fun S S' hS hS' hSS' A₁ A₂ J₁ J₂ h₁ h₂ i i' => ?_⟩
  obtain ⟨hD', hk'⟩ :=
    admissible_and_k_of_isStabilisationAt hk hD (isStabilisationAt_model hc hdis)
  obtain ⟨e, hd, he⟩ := h S S' hSS'
  have := D.finite_generator
  have := (modelDiagram D c hc hdis).finite_generator
  exact ((arePlusEquivalentOn_refl hk hS (hasDomainAntichain_of_isAdmissible hD S) A₁ A J₁ J h₁
    hJ i m N).trans (.of_eq e hd he) (setCount_of_neg i J₁ S) (setCount_of_neg m J S)
      (setCount_of_neg m' K S')).trans
    (arePlusEquivalentOn_refl hk' hS' (hasDomainAntichain_of_isAdmissible hD' S') A' A₂ K J₂ hK
      h₂ m' i' N) (setCount_of_neg i J₁ S) (setCount_of_neg m' K S') (setCount_of_neg i' J₂ S')

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

end

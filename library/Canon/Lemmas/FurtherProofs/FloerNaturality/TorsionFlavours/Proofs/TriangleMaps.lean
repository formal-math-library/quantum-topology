/-
The triangle maps of a torsion structure come from the minus flavour.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Matching
import Canon.Lemmas.FloerTheory.TriangleChainMaps.GenusZero
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.GenusZero
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionFlavours.Proofs.MinusVertex

/-!
# Triangle maps in every flavour

At a top generator a regular family over the triangle has finitely many rigid triangles when the
flavour has negative levels.  So the counts of triangles have finite support for a structure with
torsion Chern class, and the triangle maps of every flavour are those of the minus flavour, with
the same coefficients.

## Main results

* `FurtherProofs.FloerNaturality.areHomotopic_inFlavour_upper`: changes of the upper circles.
* `FurtherProofs.FloerNaturality.areHomotopic_inFlavour_lower`: changes of the lower circles.
-/

open Set HeegaardFloer FloerAnalysis FloerTheory.TriangleEdges FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles HasFlavour)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}

/-- **The triangles of a change of the upper circles** give coefficients of the flavour. -/
theorem hasFlavour_coefficient_upper
    (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
    (hd : 0 < n.diagram.genus + 1 - 1) {J₂ : n.diagram.StructurePath}
    {θ : ↥(torus (range ∘ n.diagram.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint J₂ θ)
    {K : (triple σ.toTripleData hd).FamilyOn} {T : ℝ}
    (hfam : IsTriangleFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) (range ∘ σ.third)
      σ.marked σ.nearDiagonal σ.metric n.path J₂ σ.output T K) :
    HasFlavour f (σ.coefficient K θ) := by
  have ht := isTransport_upperOutput hd σ
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators
    (BasedDiffeomorphism.pushesForward_id s) ht.1 ht.2.1
  obtain ⟨-, M, d₀, hM, hhom, -, -⟩ := id hθ
  have hcoef : ∀ x v k, σ.coefficient K θ x (e v) k =
      cornerSum (triangles (D := triple σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0 K) θ
        x.1 v.1 k := fun x v k =>
    (finsum_eq_single _ v.1 fun w hw => if_neg fun hvy => hw
      (Subtype.ext (hvy.symm.unique (he v).symm))).trans (if_pos (he v))
  have hneg := fun x q v k => FurtherTheory.TriangleEdges.triangleLevelCount_of_neg
    (tripleData σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0 hfam x q v (n := k)
  have hcs := HasFlavour.cornerSum (f := f) (t := fun (x : n.diagram.spinGenerators s) q
    (v : (upperOutput hd σ).spinGenerators s) => triangles (D := triple σ.toTripleData hd)
      (i := 0) (j := 1) (l := 2) 0 K x.1 q v.1) θ (fun x q v k hk => hneg x.1 q v.1 k hk)
    fun hm x v q hq => FurtherTheory.TriangleEdges.finite_support_upper σ hm hfam x (hhom q hq).1
      (he v)
  refine ⟨fun x y k hk => ?_, fun hm x y => ?_⟩
  · obtain ⟨v, rfl⟩ := e.surjective y
    exact (hcoef x v k).trans (hcs.neg x v k hk)
  · obtain ⟨v, rfl⟩ := e.surjective y
    simp only [hcoef]
    exact hcs.finite hm x v

/-- **The triangles of a change of the lower circles** give coefficients of the flavour. -/
theorem hasFlavour_coefficient_lower
    (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
    (hd : 0 < n.diagram.genus + 1 - 1) {J₂ : n.diagram.StructurePath}
    {θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ n.diagram.lower)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint J₂ θ)
    {K : (triple σ.toTripleData hd).FamilyOn} {T : ℝ}
    (hfam : IsTriangleFamily (range ∘ σ.third) (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
      σ.marked σ.nearDiagonal σ.metric J₂ n.path σ.output T K) :
    HasFlavour f (σ.coefficient K θ) := by
  have ht := isTransport_lowerOutput hd σ
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators
    (BasedDiffeomorphism.pushesForward_id s) ht.1 ht.2.1
  obtain ⟨-, M, d₀, hM, hhom, -, -⟩ := id hθ
  have hcoef : ∀ x v k, σ.coefficient K θ x (e v) k =
      cornerSum (fun x q v => triangles (D := triple σ.toTripleData hd) (i := 2) (j := 0) (l := 1)
        0 K q x v) θ x.1 v.1 k := fun x v k =>
    (finsum_eq_single _ v.1 fun w hw => if_neg fun hvy => hw
      (Subtype.ext (hvy.symm.unique (he v).symm))).trans (if_pos (he v))
  have hneg := fun q x v k => FurtherTheory.TriangleEdges.triangleLevelCount_of_neg
    (tripleData σ.toTripleData hd) (i := 2) (j := 0) (l := 1) 0 hfam q x v (n := k)
  have hcs := HasFlavour.cornerSum (f := f) (t := fun (x : n.diagram.spinGenerators s) q
    (v : (lowerOutput hd σ).spinGenerators s) => triangles (D := triple σ.toTripleData hd)
      (i := 2) (j := 0) (l := 1) 0 K q x.1 v.1) θ (fun x q v k hk => hneg q x.1 v.1 k hk)
    fun hm x v q hq => FurtherTheory.TriangleEdges.finite_support_lower σ hm hfam x (hhom q hq).1
      (he v)
  refine ⟨fun x y k hk => ?_, fun hm x y => ?_⟩
  · obtain ⟨v, rfl⟩ := e.surjective y
    exact (hcoef x v k).trans (hcs.neg x v k hk)
  · obtain ⟨v, rfl⟩ := e.surjective y
    simp only [hcoef]
    exact hcs.finite hm x v

variable (ht : HasTorsionChernClass X.orientation s)

/-- **Triangle maps of the upper circles** are those of the minus flavour. -/
theorem areHomotopic_inFlavour_upper
    {σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {ψ : (minusVertex ht n).Chains →ₗ[ZMod 2] (minusVertex ht n').Chains}
    (hφ : IsUpperChainMap n n' σ φ)
    (hψ : IsUpperChainMap (minusVertex ht n) (minusVertex ht n') (minusUpper ht σ) ψ) :
    n.AreHomotopic n' φ (inFlavour f ψ) := by
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | hpos
  · exact areHomotopic_inFlavour_of_levelMap ht (hasFiniteSupport_pointCoefficient _)
      ((FloerTheory.TriangleChainMaps.isUpperChainMap_iff σ h0 φ).1 hφ)
      ((FloerTheory.TriangleChainMaps.isUpperChainMap_iff (minusUpper ht σ) h0 ψ).1 hψ)
  have hd : 0 < n.diagram.genus + 1 - 1 := by omega
  have : CompactSpace n.diagram.Surface := (triple σ.toTripleData hd).isOfType.compactSpace
  obtain ⟨F, hF⟩ := (tripleData σ.toTripleData hd).exists_isNearlySymmetric
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, hall⟩, -, hall'⟩ := (hφ.and_of_compactSpace hψ).exists_path
  obtain ⟨K, hK, hK', T, hfam⟩ := exists_of_holdsForGeneric (holdsForGenericTriangleFamily_and
    ⟨F, hF 0 1⟩ ⟨F, hF 1 2⟩ (hall θ hθ) (holdsForGenericTriangleFamily_and ⟨F, hF 0 1⟩ ⟨F, hF 1 2⟩
      (hall' θ hθ) (Q := fun K => ∃ T, IsTriangleFamily (range ∘ n.diagram.lower)
        (range ∘ n.diagram.upper) (range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric n.path J₂
        σ.output T K) fun T hT =>
          ⟨(hall θ hθ T hT).1, univ, .univ, dense_univ, fun K _ => ⟨T, K.2⟩⟩))
  exact areHomotopic_inFlavour_of_levelMap ht (c := σ.coefficient K θ)
    (hasFiniteSupport_of_hasFlavour (hasFlavour_coefficient_upper (minusUpper ht σ) hd hθ hfam))
    hK hK'

/-- **Triangle maps of the lower circles** are those of the minus flavour. -/
theorem areHomotopic_inFlavour_lower
    {σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {ψ : (minusVertex ht n).Chains →ₗ[ZMod 2] (minusVertex ht n').Chains}
    (hφ : IsLowerChainMap n n' σ φ)
    (hψ : IsLowerChainMap (minusVertex ht n) (minusVertex ht n') (minusLower ht σ) ψ) :
    n.AreHomotopic n' φ (inFlavour f ψ) := by
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | hpos
  · exact areHomotopic_inFlavour_of_levelMap ht (hasFiniteSupport_pointCoefficient _)
      ((FloerTheory.TriangleChainMaps.isLowerChainMap_iff σ h0 φ).1 hφ)
      ((FloerTheory.TriangleChainMaps.isLowerChainMap_iff (minusLower ht σ) h0 ψ).1 hψ)
  have hd : 0 < n.diagram.genus + 1 - 1 := by omega
  have : CompactSpace n.diagram.Surface := (triple σ.toTripleData hd).isOfType.compactSpace
  obtain ⟨F, hF⟩ := (tripleData σ.toTripleData hd).exists_isNearlySymmetric
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, hall⟩, -, hall'⟩ := (hφ.and_of_compactSpace hψ).exists_path
  obtain ⟨K, hK, hK', T, hfam⟩ := exists_of_holdsForGeneric (holdsForGenericTriangleFamily_and
    ⟨F, hF 2 0⟩ ⟨F, hF 0 1⟩ (hall θ hθ) (holdsForGenericTriangleFamily_and ⟨F, hF 2 0⟩ ⟨F, hF 0 1⟩
      (hall' θ hθ) (Q := fun K => ∃ T, IsTriangleFamily (range ∘ σ.third)
        (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) σ.marked σ.nearDiagonal σ.metric J₂
        n.path σ.output T K) fun T hT =>
          ⟨(hall θ hθ T hT).1, univ, .univ, dense_univ, fun K _ => ⟨T, K.2⟩⟩))
  exact areHomotopic_inFlavour_of_levelMap ht (c := σ.coefficient K θ)
    (hasFiniteSupport_of_hasFlavour (hasFlavour_coefficient_lower (minusLower ht σ) hd hθ hfam))
    hK hK'

end FurtherProofs.FloerNaturality

end

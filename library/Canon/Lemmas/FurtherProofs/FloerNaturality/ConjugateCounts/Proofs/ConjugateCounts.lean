/-
Lemmas only: conjugation carries triangle maps to triangle maps.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Matching
import Canon.Lemmas.HeegaardFloer.Conjugation.LongNeck
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.ConjugateTriple
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.GenusZero
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.StepHomotopy
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# Conjugation and triangle maps

The conjugate of a family over the triangle has the conjugate paths at the vertices only in the
limit.  Its count is still homotopic to that of generic families of the conjugate change of circles.
So conjugation carries a triangle map of the upper circles to one of the lower circles, and
conversely.

## Main results

* `FurtherProofs.FloerNaturality.isLowerChainMap_conjugate`: changes of the upper circles.
* `FurtherProofs.FloerNaturality.isUpperChainMap_conjugate`: changes of the lower circles.
-/

open Set Function HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FloerTheory.TriangleEdges
  FurtherTheory.TriangleEdges
open FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour}
  {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier} {n m : FloerVertex X f s}
  (hs : SmoothEulerStructure.conj s = s')

include hs in
/-- The generators of a structure correspond to those of its conjugate on the conjugate diagram. -/
theorem mem_spinGenerators_of_conjugate {D : AnalyticDiagram X.orientation} {x : D.Generator}
    {x' : (conjugateDiagram D).Generator} (hx' : x' ∈ (conjugateDiagram D).spinGenerators s')
    (h : symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) x.1 = x'.1) :
    x ∈ D.spinGenerators s := by
  rw [← mem_spinGenerators_conjugate_iff, hs]
  exact (Subtype.ext h : conjugateGenerator D x = x') ▸ hx'

section Upper

variable (σ : UpperTriangleStep f s n.diagram n.path m.diagram m.path)

/-- The generators of the output pair of a change of the upper circles and of its conjugate. -/
theorem mem_upperOutput_of_conjugate (hd : 0 < n.diagram.genus + 1 - 1)
    {v : (upperOutput hd σ).Generator}
    {v' : (lowerOutput (E := conjugateDiagram n.diagram) hd (conjugateUpper hs σ)).Generator}
    (hv' : v' ∈
      (lowerOutput (E := conjugateDiagram n.diagram) hd (conjugateUpper hs σ)).spinGenerators s')
    (h : symHomeomorph (conjugateHomeomorph n.diagram) (n.diagram.genus + 1 - 1) v.1 = v'.1) :
    v ∈ (upperOutput hd σ).spinGenerators s :=
  mem_spinGenerators_of_conjugate hs (D := upperOutput hd σ) (x' := v') hv' h

/-- At a path of the second pair that is regular along with its conjugate, the conjugates of the
triangles of a regular family are homotopic to those of every regular family of the conjugate
change. -/
theorem areHomotopic_conjugate_upper (hd : 0 < n.diagram.genus + 1 - 1)
    [Fact (1 ≤ (3 : ℝ≥0∞))] {L : Fin 3 → Fin 3 → n.diagram.StructurePath} (e₁ : L 0 1 = n.path)
    (e₂ : L 0 2 = σ.output)
    (hJ₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) (L 1 2))
    (hJ₂' : (tripleData σ.toTripleData.conjugate hd).IsRegularPath 3 2 0 (by decide)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) (L 1 2)))
    {θ : ↥(torus (range ∘ n.diagram.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint (L 1 2) θ)
    {K : (triple σ.toTripleData hd).FamilyOn}
    (hK : (tripleData σ.toTripleData hd).IsRegularFamily 3 L 0 1 2 K)
    {K' : (triple σ.toTripleData.conjugate hd).FamilyOn}
    (hK' : (tripleData σ.toTripleData.conjugate hd).IsRegularFamily 3
      (fun a b => conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram)
        (L (Equiv.swap 0 1 b) (Equiv.swap 0 1 a))) 2 0 1 K') :
    (conjugateVertex hs n).AreHomotopic (conjugateVertex hs m)
      (levelMap ((conjugateUpper hs σ).coefficient K'
        (σ.toTripleData.isConjugateCurves_upper.chainMap _ θ)) f.levels)
      (levelMap ((conjugateUpper hs σ).coefficient
        (conjTriangleFamily (isAntiBiholomorphic_conjugateHomeomorph n.diagram) K)
        (σ.toTripleData.isConjugateCurves_upper.chainMap _ θ)) f.levels) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hh := isAntiBiholomorphic_conjugateHomeomorph n.diagram
  have H := σ.toTripleData.isConjugateCurves_upper
  have hθ' : IsTopGenerator (range ∘ σ.toTripleData.conjugate.third)
      (range ∘ (conjugateDiagram n.diagram).lower) (conjugateDiagram n.diagram).basepoint
      (conjPath hh (L 1 2)) (H.chainMap _ θ) :=
    isTopGenerator_conj H n.diagram.basepoint hJ₂.path.1 hJ₂'.path.1
      (intertwinesConjugate_conjPath hh _) hθ
  obtain ⟨hJab, hJac⟩ := FurtherTheory.TriangleEdges.isRegularPath_upper σ hd n.mem_generic
    m.mem_generic
  have ht := isTransport_upperOutput hd σ
  have hpush := BasedDiffeomorphism.pushesForward_id s
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators hpush ht.1 ht.2.1
  have hcount := isTriangleCount_conjTriangleFamily σ.toTripleData hd (i := 0) (j := 1) (l := 2)
    (i' := 2) (j' := 0) (l' := 1) (fun k => range_comp (conjugateHomeomorph n.diagram) (σ.third k))
    (fun k => range_comp (conjugateHomeomorph n.diagram) (n.diagram.upper k))
    (fun k => range_comp (conjugateHomeomorph n.diagram) (n.diagram.lower k)) hp hp' (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (J := L)
    (by rw [e₁]; exact hJab) hJ₂ (by rw [e₂]; exact hJac)
    (J' := fun a b => conjPath hh (L (Equiv.swap 0 1 b) (Equiv.swap 0 1 a)))
    rfl rfl rfl (G₁ := n.diagram.spinGenerators s)
    (G₂ := {q | IsTorsionGenerator (range ∘ n.diagram.upper) (range ∘ σ.third)
      n.diagram.basepoint q})
    (G₃ := (upperOutput hd σ).spinGenerators s)
    (fun x hx q hq v hv => hasTriangleAntichain_upper σ hd ⟨x, hx⟩ hq (he ⟨v, hv⟩))
    (HeegaardFloer.isClassClosed_spinGenerators' hd s)
    (FurtherTheory.TriangleEdges.isClassClosed_torsion
      ((triple σ.toTripleData hd).pair 1 2 (by decide)) 0)
    (HeegaardFloer.isClassClosed_spinGenerators' (D := upperOutput hd σ) hd s) hK
    (G₁' := {q | IsTorsionGenerator (range ∘ σ.toTripleData.conjugate.third)
      (range ∘ (conjugateDiagram n.diagram).lower) (conjugateDiagram n.diagram).basepoint q})
    (G₂' := (conjugateDiagram n.diagram).spinGenerators s')
    (G₃' := (lowerOutput (E := conjugateDiagram n.diagram) hd
      (conjugateUpper hs σ)).spinGenerators s')
    (fun y y' hy' h => (isTorsionGenerator_iff H n.diagram.basepoint y).1
      ((Subtype.ext h : H.generatorEquiv y = y') ▸ hy'))
    (fun x x' hx' h => mem_spinGenerators_of_conjugate hs (x' := x') hx' h)
    (fun v v' hv' h => mem_upperOutput_of_conjugate hs σ hd (v' := v') hv' h)
  exact areHomotopic_lower (n := conjugateVertex hs n) (m := conjugateVertex hs m)
    (conjugateUpper hs σ) hd (L := fun a b => conjPath hh (L (Equiv.swap 0 1 b) (Equiv.swap 0 1 a)))
    (congrArg (conjPath hh) e₁) (congrArg (conjPath hh) e₂) hJ₂' hθ'
    (fun b => ⟨K', hK', fun _ _ _ _ _ _ _ _ => rfl⟩) hcount

/-- With circles, conjugation carries triangle maps of the upper circles to those of the lower. -/
theorem isLowerChainMap_conjugate_of_pos (hd : 0 < n.diagram.genus + 1 - 1)
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} (hφ : IsUpperChainMap n m σ φ) :
    IsLowerChainMap (conjugateVertex hs n) (conjugateVertex hs m) (conjugateUpper hs σ)
      (conjugateMap hs φ) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : CompactSpace n.diagram.Surface := (triple σ.toTripleData hd).isOfType.compactSpace
  have hh := isAntiBiholomorphic_conjugateHomeomorph n.diagram
  have H := σ.toTripleData.isConjugateCurves_upper
  obtain ⟨F, hF⟩ := (tripleData σ.toTripleData hd).exists_isNearlySymmetric
  have hreg : HeegaardFloer.HoldsForGenericPath (a := range ∘ n.diagram.upper)
      (b := range ∘ σ.third) (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric) ⟨F, hF 1 2⟩
      ((tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide)) :=
    (tripleData σ.toTripleData hd).holdsForGenericPath_isRegularPath hp hp' (by decide)
  have hreg' := (σ.toTripleData.isConjugateTriple_image n.diagram.upper
    σ.third).symm.holdsForGenericPath (e₁ := ⟨F, hF 1 2⟩)
      (P' := fun J₂ => (tripleData σ.toTripleData.conjugate hd).IsRegularPath 3 2 0 (by decide)
        (conjPath hh J₂)) (fun J' _ hJ' => (conjPath_symm_conjPath hh.symm J').symm ▸ hJ')
      ((tripleData σ.toTripleData.conjugate hd).holdsForGenericPath_isRegularPath hp hp'
        (i := 2) (j := 0) (by decide))
  refine (σ.toTripleData.isConjugateTriple_image n.diagram.upper σ.third).holdsForGenericPath
    (fun J₂ _ hJ => ?_) (hφ.and_of_compactSpace (hreg.and_of_compactSpace hreg'))
  obtain ⟨⟨⟨θ₀, hθ₀⟩, hall⟩, r, r'⟩ := hJ
  have hint := intertwinesConjugate_conjPath hh J₂
  refine ⟨⟨_, isTopGenerator_conj H n.diagram.basepoint r.path.1 r'.path.1 hint hθ₀⟩,
    fun θ' hθ' => ?_⟩
  obtain ⟨θ, rfl⟩ := (H.chainMap (Iic (0 : ℤ))).surjective θ'
  have hθ : IsTopGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint J₂ θ :=
    (congrArg₂ (fun z t => IsTopGenerator _ _ z J₂ t)
      ((conjugateHomeomorph n.diagram).symm_apply_apply n.diagram.basepoint)
      (H.symm.chainMap_symm_chainMap _ θ)).mp
      (isTopGenerator_conj H.symm _ r'.path.1 r.path.1 hint.symm hθ')
  obtain ⟨hJab, hJac⟩ := FurtherTheory.TriangleEdges.isRegularPath_upper σ hd n.mem_generic
    m.mem_generic
  obtain ⟨hJab', hJac'⟩ := FurtherTheory.TriangleEdges.isRegularPath_lower (conjugateUpper hs σ) hd
    (conjugateVertex hs n).mem_generic (conjugateVertex hs m).mem_generic
  let L : Fin 3 → Fin 3 → n.diagram.StructurePath :=
    ![![n.path, n.path, σ.output], ![J₂, J₂, J₂], ![J₂, J₂, J₂]]
  -- a regular family that gives the map
  obtain ⟨K, hKφ, hK⟩ := exists_of_holdsForGeneric (holdsForGenericTriangleFamily_and
    ⟨F, hF 0 1⟩ ⟨F, hF 1 2⟩ (hall θ hθ) (holdsForGeneric_isRegularFamily
      (tripleData σ.toTripleData hd) (J := L) (i := 0) (j := 1) (l := 2) hp hp' (by decide)
      (by decide) (by decide) hJab.path r.path hJac.path))
  replace hKφ : n.AreHomotopic m φ (levelMap (σ.coefficient K θ) f.levels) := hKφ
  have hφK := areHomotopic_conjugateMap hs hKφ
  rw [conjugateMap_levelMap hs fun x y x' y' hx hy i => coefficient_conjugateUpper hs
    (sq_eq_neg_of_isTriangleFamily hK.2.choose_spec.2) hx hy σ θ i] at hφK
  intro T hT
  obtain ⟨hex, U, hU, hUd, hUK⟩ := holdsForGeneric_isRegularFamily
    (tripleData σ.toTripleData.conjugate hd)
    (J := fun a b => conjPath hh (L (Equiv.swap 0 1 b) (Equiv.swap 0 1 a))) (i := 2) (j := 0)
    (l := 1) hp hp' (by decide) (by decide) (by decide) r'.path hJab'.path hJac'.path T hT
  exact ⟨hex, U, hU, hUd, fun K' hK' => hφK.trans
    (areHomotopic_conjugate_upper hs σ hd (L := L) rfl rfl r r' hθ hK (hUK K' hK')).symm⟩

/-- **Conjugation carries triangle maps of changes of the upper circles** to those of the conjugate
changes of the lower circles. -/
theorem isLowerChainMap_conjugate {φ : n.Chains →ₗ[ZMod 2] m.Chains}
    (hφ : IsUpperChainMap n m σ φ) :
    IsLowerChainMap (conjugateVertex hs n) (conjugateVertex hs m) (conjugateUpper hs σ)
      (conjugateMap hs φ) :=
  (Nat.eq_zero_or_pos n.diagram.genus).elim
    (isLowerChainMap_conjugate_of_genus_eq_zero hs σ · hφ)
    (isLowerChainMap_conjugate_of_pos hs σ · hφ)

end Upper

section Lower

variable (σ : LowerTriangleStep f s n.diagram n.path m.diagram m.path)

/-- The generators of the output pair of a change of the lower circles and of its conjugate. -/
theorem mem_lowerOutput_of_conjugate (hd : 0 < n.diagram.genus + 1 - 1)
    {v : (lowerOutput hd σ).Generator}
    {v' : (upperOutput (E := conjugateDiagram n.diagram) hd (conjugateLower hs σ)).Generator}
    (hv' : v' ∈
      (upperOutput (E := conjugateDiagram n.diagram) hd (conjugateLower hs σ)).spinGenerators s')
    (h : symHomeomorph (conjugateHomeomorph n.diagram) (n.diagram.genus + 1 - 1) v.1 = v'.1) :
    v ∈ (lowerOutput hd σ).spinGenerators s :=
  mem_spinGenerators_of_conjugate hs (D := lowerOutput hd σ) (x' := v') hv' h

/-- At a path of the first pair that is regular along with its conjugate, the conjugates of the
triangles of a regular family are homotopic to those of every regular family of the conjugate
change. -/
theorem areHomotopic_conjugate_lower (hd : 0 < n.diagram.genus + 1 - 1)
    [Fact (1 ≤ (3 : ℝ≥0∞))] {L : Fin 3 → Fin 3 → n.diagram.StructurePath} (e₁ : L 0 1 = n.path)
    (e₂ : L 2 1 = σ.output)
    (hJ₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 2 0 (by decide) (L 2 0))
    (hJ₂' : (tripleData σ.toTripleData.conjugate hd).IsRegularPath 3 1 2 (by decide)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) (L 2 0)))
    {θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ n.diagram.lower)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint (L 2 0) θ)
    {K : (triple σ.toTripleData hd).FamilyOn}
    (hK : (tripleData σ.toTripleData hd).IsRegularFamily 3 L 2 0 1 K)
    {K' : (triple σ.toTripleData.conjugate hd).FamilyOn}
    (hK' : (tripleData σ.toTripleData.conjugate hd).IsRegularFamily 3
      (fun a b => conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram)
        (L (Equiv.swap 0 1 b) (Equiv.swap 0 1 a))) 0 1 2 K') :
    (conjugateVertex hs n).AreHomotopic (conjugateVertex hs m)
      (levelMap ((conjugateLower hs σ).coefficient K'
        (σ.toTripleData.isConjugateCurves_third_lower.chainMap _ θ)) f.levels)
      (levelMap ((conjugateLower hs σ).coefficient
        (conjTriangleFamily (isAntiBiholomorphic_conjugateHomeomorph n.diagram) K)
        (σ.toTripleData.isConjugateCurves_third_lower.chainMap _ θ)) f.levels) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hh := isAntiBiholomorphic_conjugateHomeomorph n.diagram
  have H := σ.toTripleData.isConjugateCurves_third_lower
  have hθ' : IsTopGenerator (range ∘ (conjugateDiagram n.diagram).upper)
      (range ∘ σ.toTripleData.conjugate.third) (conjugateDiagram n.diagram).basepoint
      (conjPath hh (L 2 0)) (H.chainMap _ θ) :=
    isTopGenerator_conj H n.diagram.basepoint hJ₂.path.1 hJ₂'.path.1
      (intertwinesConjugate_conjPath hh _) hθ
  obtain ⟨hJab, hJac⟩ := FurtherTheory.TriangleEdges.isRegularPath_lower σ hd n.mem_generic
    m.mem_generic
  have ht := isTransport_lowerOutput hd σ
  have hpush := BasedDiffeomorphism.pushesForward_id s
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators hpush ht.1 ht.2.1
  have hcount := isTriangleCount_conjTriangleFamily σ.toTripleData hd (i := 2) (j := 0) (l := 1)
    (i' := 0) (j' := 1) (l' := 2)
    (fun k => range_comp (conjugateHomeomorph n.diagram) (n.diagram.upper k))
    (fun k => range_comp (conjugateHomeomorph n.diagram) (n.diagram.lower k))
    (fun k => range_comp (conjugateHomeomorph n.diagram) (σ.third k)) hp hp' (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (J := L) hJ₂
    (by rw [e₁]; exact hJab) (by rw [e₂]; exact hJac)
    (J' := fun a b => conjPath hh (L (Equiv.swap 0 1 b) (Equiv.swap 0 1 a))) rfl rfl rfl
    (G₁ := {q | IsTorsionGenerator (range ∘ σ.third) (range ∘ n.diagram.lower)
      n.diagram.basepoint q})
    (G₂ := n.diagram.spinGenerators s) (G₃ := (lowerOutput hd σ).spinGenerators s)
    (fun q hq x hx v hv => hasTriangleAntichain_lower σ hd ⟨x, hx⟩ hq (he ⟨v, hv⟩))
    (FurtherTheory.TriangleEdges.isClassClosed_torsion
      ((triple σ.toTripleData hd).pair 2 0 (by decide)) 0)
    (HeegaardFloer.isClassClosed_spinGenerators' hd s)
    (HeegaardFloer.isClassClosed_spinGenerators' (D := lowerOutput hd σ) hd s) hK
    (G₁' := (conjugateDiagram n.diagram).spinGenerators s')
    (G₂' := {q | IsTorsionGenerator (range ∘ (conjugateDiagram n.diagram).upper)
      (range ∘ σ.toTripleData.conjugate.third) (conjugateDiagram n.diagram).basepoint q})
    (G₃' := (upperOutput (E := conjugateDiagram n.diagram) hd
      (conjugateLower hs σ)).spinGenerators s')
    (fun x x' hx' h => mem_spinGenerators_of_conjugate hs (x' := x') hx' h)
    (fun y y' hy' h => (isTorsionGenerator_iff H n.diagram.basepoint y).1
      ((Subtype.ext h : H.generatorEquiv y = y') ▸ hy'))
    (fun v v' hv' h => mem_lowerOutput_of_conjugate hs σ hd (v' := v') hv' h)
  exact areHomotopic_upper (n := conjugateVertex hs n) (m := conjugateVertex hs m)
    (conjugateLower hs σ) hd (L := fun a b => conjPath hh (L (Equiv.swap 0 1 b) (Equiv.swap 0 1 a)))
    (congrArg (conjPath hh) e₁) (congrArg (conjPath hh) e₂) hJ₂' hθ'
    (fun b => ⟨K', hK', fun _ _ _ _ _ _ _ _ => rfl⟩) hcount

/-- With circles, conjugation carries triangle maps of the lower circles to those of the upper. -/
theorem isUpperChainMap_conjugate_of_pos (hd : 0 < n.diagram.genus + 1 - 1)
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} (hφ : IsLowerChainMap n m σ φ) :
    IsUpperChainMap (conjugateVertex hs n) (conjugateVertex hs m) (conjugateLower hs σ)
      (conjugateMap hs φ) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : CompactSpace n.diagram.Surface := (triple σ.toTripleData hd).isOfType.compactSpace
  have hh := isAntiBiholomorphic_conjugateHomeomorph n.diagram
  have H := σ.toTripleData.isConjugateCurves_third_lower
  obtain ⟨F, hF⟩ := (tripleData σ.toTripleData hd).exists_isNearlySymmetric
  have hreg : HeegaardFloer.HoldsForGenericPath (a := range ∘ σ.third)
      (b := range ∘ n.diagram.lower) (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
      ⟨F, hF 2 0⟩ ((tripleData σ.toTripleData hd).IsRegularPath 3 2 0 (by decide)) :=
    (tripleData σ.toTripleData hd).holdsForGenericPath_isRegularPath hp hp' (by decide)
  have hreg' := (σ.toTripleData.isConjugateTriple_image σ.third
    n.diagram.lower).symm.holdsForGenericPath (e₁ := ⟨F, hF 2 0⟩)
      (P' := fun J₂ => (tripleData σ.toTripleData.conjugate hd).IsRegularPath 3 1 2 (by decide)
        (conjPath hh J₂)) (fun J' _ hJ' => (conjPath_symm_conjPath hh.symm J').symm ▸ hJ')
      ((tripleData σ.toTripleData.conjugate hd).holdsForGenericPath_isRegularPath hp hp'
        (i := 1) (j := 2) (by decide))
  refine (σ.toTripleData.isConjugateTriple_image σ.third n.diagram.lower).holdsForGenericPath
    (fun J₂ _ hJ => ?_) (hφ.and_of_compactSpace (hreg.and_of_compactSpace hreg'))
  obtain ⟨⟨⟨θ₀, hθ₀⟩, hall⟩, r, r'⟩ := hJ
  have hint := intertwinesConjugate_conjPath hh J₂
  refine ⟨⟨_, isTopGenerator_conj H n.diagram.basepoint r.path.1 r'.path.1 hint hθ₀⟩,
    fun θ' hθ' => ?_⟩
  obtain ⟨θ, rfl⟩ := (H.chainMap (Iic (0 : ℤ))).surjective θ'
  have hθ : IsTopGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint J₂ θ :=
    (congrArg₂ (fun z t => IsTopGenerator _ _ z J₂ t)
      ((conjugateHomeomorph n.diagram).symm_apply_apply n.diagram.basepoint)
      (H.symm.chainMap_symm_chainMap _ θ)).mp
      (isTopGenerator_conj H.symm _ r'.path.1 r.path.1 hint.symm hθ')
  obtain ⟨hJab, hJac⟩ := FurtherTheory.TriangleEdges.isRegularPath_lower σ hd n.mem_generic
    m.mem_generic
  obtain ⟨hJab', hJac'⟩ := FurtherTheory.TriangleEdges.isRegularPath_upper (conjugateLower hs σ) hd
    (conjugateVertex hs n).mem_generic (conjugateVertex hs m).mem_generic
  let L : Fin 3 → Fin 3 → n.diagram.StructurePath :=
    ![![n.path, n.path, n.path], ![n.path, n.path, n.path], ![J₂, σ.output, J₂]]
  -- a regular family that gives the map
  obtain ⟨K, hKφ, hK⟩ := exists_of_holdsForGeneric (holdsForGenericTriangleFamily_and
    ⟨F, hF 2 0⟩ ⟨F, hF 0 1⟩ (hall θ hθ) (holdsForGeneric_isRegularFamily
      (tripleData σ.toTripleData hd) (J := L) (i := 2) (j := 0) (l := 1) hp hp' (by decide)
      (by decide) (by decide) r.path hJab.path hJac.path))
  replace hKφ : n.AreHomotopic m φ (levelMap (σ.coefficient K θ) f.levels) := hKφ
  have hφK := areHomotopic_conjugateMap hs hKφ
  rw [conjugateMap_levelMap hs fun x y x' y' hx hy i => coefficient_conjugateLower hs
    (sq_eq_neg_of_isTriangleFamily hK.2.choose_spec.2) hx hy σ θ i] at hφK
  intro T hT
  obtain ⟨hex, U, hU, hUd, hUK⟩ := holdsForGeneric_isRegularFamily
    (tripleData σ.toTripleData.conjugate hd)
    (J := fun a b => conjPath hh (L (Equiv.swap 0 1 b) (Equiv.swap 0 1 a))) (i := 0) (j := 1)
    (l := 2) hp hp' (by decide) (by decide) (by decide) hJab'.path r'.path hJac'.path T hT
  exact ⟨hex, U, hU, hUd, fun K' hK' => hφK.trans
    (areHomotopic_conjugate_lower hs σ hd (L := L) rfl rfl r r' hθ hK (hUK K' hK')).symm⟩

/-- **Conjugation carries triangle maps of changes of the lower circles** to those of the conjugate
changes of the upper circles. -/
theorem isUpperChainMap_conjugate {φ : n.Chains →ₗ[ZMod 2] m.Chains}
    (hφ : IsLowerChainMap n m σ φ) :
    IsUpperChainMap (conjugateVertex hs n) (conjugateVertex hs m) (conjugateLower hs σ)
      (conjugateMap hs φ) :=
  (Nat.eq_zero_or_pos n.diagram.genus).elim
    (isUpperChainMap_conjugate_of_genus_eq_zero hs σ · hφ)
    (isUpperChainMap_conjugate_of_pos hs σ · hφ)

end Lower

end FurtherProofs.FloerNaturality

end

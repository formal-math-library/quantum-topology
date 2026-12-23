/-
Lemmas only: counts of triangles with the same paths at the vertices give homotopic maps of a step.
-/
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepChainMap
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepChainMapLower
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.ClassFinite
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.CornerChain
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.StepCoefficients
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.GenericPaths.VertexComplex
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# Homotopic counts of a change of circles

The complex at a vertex of naturality has coefficients of its flavour, and a map that differs from
an equivariant chain map by a homotopy is one.  So two families of structures whose triangles are,
up to each multiplicity, counted by regular families with the same regular paths at the vertices
give homotopic maps of a change of circles, for every representative of the top generator.

## Main results

* `FurtherProofs.FloerNaturality.areHomotopic_upper`: changes of the upper circles.
* `FurtherProofs.FloerNaturality.areHomotopic_lower`: changes of the lower circles.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerTheory.TriangleEdges
  FurtherTheory.TriangleEdges
open FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles HasFlavour)
open FloerAnalysis.FlavourLevels (restrictCoeff)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n m : FloerVertex X f s}

/-- The differential of the complex at a vertex has coefficients of the flavour. -/
theorem hasFlavour_vertex (n : FloerVertex X f s) :
    HasFlavour f fun x y : n.diagram.spinGenerators s =>
      levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path x.1.1 y.1.1 where
  neg x y k hk := if_pos hk
  finite hm x y := by
    by_cases hd : 0 < n.diagram.genus + 1 - 1
    · exact (AnalyticBridge.hasFiniteSupport_count
        (FloerTheory.GenericPaths.isRegular_of_mem hd n.mem_generic) (n.isAdmissible.1 hm)
        (AnalyticBridge.hasIndexPairing _ (subset_refl _))).finite x y
    · exact finite_empty.subset fun k hk =>
        hk (FloerTheory.GenericPaths.count_eq_zero_of_genus_eq_zero' hd _ x y k)

/-- A map that differs from an equivariant chain map by an equivariant homotopy is homotopic to
it. -/
theorem areHomotopic_of_sub_eq {φ ψ H : n.Chains →ₗ[ZMod 2] m.Chains}
    (hφ : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential φ)
    (hH : H ∘ₗ n.chainU = m.chainU ∘ₗ H)
    (h : ψ - φ = m.chainDifferential ∘ₗ H + H ∘ₗ n.chainDifferential) :
    n.AreHomotopic m ψ φ := by
  have hn := LinearMap.congr_fun (FloerTheory.GenericPaths.chainDifferential_mul_self' n)
  have hm := LinearMap.congr_fun (FloerTheory.GenericPaths.chainDifferential_mul_self' m)
  have hnU := LinearMap.congr_fun (FloerTheory.GenericPaths.chainU_mul_chainDifferential' n)
  have hmU := LinearMap.congr_fun (FloerTheory.GenericPaths.chainU_mul_chainDifferential' m)
  have hψ : ∀ v, ψ v = m.chainDifferential (H v) + H (n.chainDifferential v) + φ v := fun v =>
    sub_eq_iff_eq_add.1 (LinearMap.congr_fun h v)
  have h₁ := LinearMap.congr_fun hφ.1
  have h₂ := LinearMap.congr_fun hφ.2
  have h₃ := LinearMap.congr_fun hH
  simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    at hn hm hnU hmU h₁ h₂ h₃
  refine ⟨⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩, hφ, H, hH, h⟩
  · simp only [LinearMap.comp_apply, hψ, map_add, h₁, h₃, hmU, ← hnU]
  · simp only [LinearMap.comp_apply, hψ, map_add, h₂, hn, hm, map_zero, add_zero, zero_add]

section Upper

variable (σ : UpperTriangleStep f s n.diagram n.path m.diagram m.path)
  (hd : 0 < n.diagram.genus + 1 - 1) [Fact (1 ≤ (3 : ℝ≥0∞))]
  {L : Fin 3 → Fin 3 → (triple σ.toTripleData hd).PathOn} (e₁ : L 0 1 = n.path)
  (e₂ : L 0 2 = σ.output)
  (hJ₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) (L 1 2))
  {θ : ↥(torus (range ∘ n.diagram.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint (L 1 2) θ)

include e₁ e₂ hJ₂ hθ

/-- The counts of a family are homotopic to those of a regular one. -/
theorem areHomotopic_upper_of_regular {K K₀ : (triple σ.toTripleData hd).FamilyOn}
    (hK : IsTriangleCount (i := 0) (j := 1) (l := 2) (tripleData σ.toTripleData hd) 3 0 L
      (n.diagram.spinGenerators s)
      {q | IsTorsionGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint q}
      ((upperOutput hd σ).spinGenerators s) (triangles 0 K))
    (hK₀ : (tripleData σ.toTripleData hd).IsRegularFamily 3 L 0 1 2 K₀) :
    n.AreHomotopic m (levelMap (σ.coefficient K θ) f.levels)
      (levelMap (σ.coefficient K₀ θ) f.levels) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨hreg, T, hT, hfam⟩ := id hK₀
  rw [e₁, e₂] at hfam
  have hchain := FurtherTheory.TriangleEdges.chainMap_upper hd σ n.isAdmissible m.isAdmissible
    n.mem_generic m.mem_generic hJ₂ hθ hreg hT hfam
  have hφ : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential
      (levelMap (σ.coefficient K₀ θ) f.levels) := ⟨hchain.2, hchain.1⟩
  have ht := isTransport_upperOutput hd σ
  have hpush := BasedDiffeomorphism.pushesForward_id s
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators hpush ht.1 ht.2.1
  by_cases hne : Nonempty (n.diagram.spinGenerators s) ∧
    Nonempty ((upperOutput hd σ).spinGenerators s)
  swap
  · have : σ.coefficient K θ = σ.coefficient K₀ θ := funext₂ fun x y =>
      absurd ⟨⟨x⟩, ⟨e.symm y⟩⟩ hne
    rw [this]
    exact hφ.homotopic
  obtain ⟨⟨x₀⟩, ⟨v₀⟩⟩ := hne
  obtain ⟨hJab, hJac⟩ := FurtherTheory.TriangleEdges.isRegularPath_upper σ hd n.mem_generic
    m.mem_generic
  obtain ⟨-, M, d₀, hM, hhom, hcyc, -⟩ := id hθ
  have hadm₂ : (upperOutput hd σ).IsAdmissibleFor f s :=
    (FurtherTheory.TriangleEdges.isImageDiagram_id_symm ht.1).isAdmissibleFor hpush m.isAdmissible
  have hanti : ∀ x ∈ n.diagram.spinGenerators s, ∀ q ∈ {q : (triple σ.toTripleData hd).Generator
      1 2 | IsTorsionGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint q},
      ∀ v ∈ (upperOutput hd σ).spinGenerators s,
      FurtherTheory.TriangleLevels.HasTriangleAntichain (D := triple σ.toTripleData hd) (i := 0)
        (j := 1) (l := 2) ∅ x q v := fun x hx q hq v hv =>
    hasTriangleAntichain_upper σ hd ⟨x, hx⟩ hq (he ⟨v, hv⟩)
  have : Finite ↥(torus (range ∘ n.diagram.upper) ∩ torus (range ∘ σ.third)) :=
    ((triple σ.toTripleData hd).pair 1 2 (by decide)).finite_generator
  have hrow := sum_count_eq_zero (α := n.diagram.upper) (β := σ.third)
    ((triple σ.toTripleData hd).isCurveFamily_curve 1)
    ((triple σ.toTripleData hd).isCurveFamily_curve 2)
    ((triple σ.toTripleData hd).transverse 1 2 (by decide))
    (((triple σ.toTripleData hd).pair 1 2 (by decide)).w_notMem 0) hM
    (fun p hp => (hhom p hp).1) hcyc
  have h := hK.areHomotopicCoefficients_right (f := f)
    (fun b => ⟨K₀, hK₀, fun _ _ _ _ _ _ _ _ => rfl⟩) hp hp' rfl (by decide) (by decide)
    (by decide) (by rw [e₁]; exact hJab) hJ₂ (by rw [e₂]; exact hJac)
    (FurtherTheory.TriangleEdges.hasDomainAntichain_spinGenerators hd n.isAdmissible)
    (HeegaardFloer.isClassClosed_spinGenerators' hd s)
    (hasDomainAntichain_middle_upper σ x₀ v₀ _)
    (FurtherTheory.TriangleEdges.isClassClosed_torsion
      ((triple σ.toTripleData hd).pair 1 2 (by decide)) 0)
    (FurtherTheory.TriangleEdges.hasDomainAntichain_spinGenerators (E := upperOutput hd σ) hd hadm₂)
    (HeegaardFloer.isClassClosed_spinGenerators' (D := upperOutput hd σ) hd s) hanti θ
    (fun q hq => (hhom q hq).1) hrow fun hm x hx q hq v hv =>
      finite_classes_upper hd hm σ ⟨x, hx⟩ (hhom q hq).1 (he ⟨v, hv⟩) (-1)
  rw [e₁, e₂] at h
  have hcoef : ∀ x v k, σ.coefficient K₀ θ x (e v) k =
      cornerSum (triangles (D := triple σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0 K₀) θ
        x.1 v.1 k := fun x v k =>
    (finsum_eq_single _ v.1 fun w hw => if_neg fun hvy => hw
      (Subtype.ext (hvy.symm.unique (he v).symm))).trans (if_pos (he v))
  have hfl : HasFlavour f (σ.coefficient K₀ θ) := by
    have hneg := fun x q v k => FurtherTheory.TriangleEdges.triangleLevelCount_of_neg
      (tripleData σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0 hfam x q v (n := k)
    have hcs := HasFlavour.cornerSum (f := f) (t := fun (x : n.diagram.spinGenerators s) q
      (v : (upperOutput hd σ).spinGenerators s) => triangles (D := triple σ.toTripleData hd)
        (i := 0) (j := 1) (l := 2) 0 K₀ x.1 q v.1) θ (fun x q v k hk => hneg x.1 q v.1 k hk)
      fun hm x v q hq => FurtherTheory.TriangleEdges.finite_support_upper σ hm hfam x (hhom q hq).1
        (he v)
    refine ⟨fun x y k hk => ?_, fun hm x y => ?_⟩
    · obtain ⟨v, rfl⟩ := e.surjective y
      exact (hcoef x v k).trans (hcs.neg x v k hk)
    · obtain ⟨v, rfl⟩ := e.surjective y
      simp only [hcoef]
      exact hcs.finite hm x v
  have := AnalyticBridge.finite_generator n.diagram
  have := AnalyticBridge.finite_generator m.diagram
  obtain ⟨H, hHU, hH⟩ := (areHomotopicCoefficients_upper hd σ m.mem_generic.1.1 h).exists_sub_eq hfl
    (hasFlavour_vertex n) (hasFlavour_vertex m)
  exact areHomotopic_of_sub_eq hφ hHU hH

/-- **Counts of a change of the upper circles are homotopic** when they are, up to each
multiplicity, those of regular families with the same regular paths at the vertices. -/
theorem areHomotopic_upper {K K' : (triple σ.toTripleData hd).FamilyOn}
    (hK : IsTriangleCount (i := 0) (j := 1) (l := 2) (tripleData σ.toTripleData hd) 3 0 L
      (n.diagram.spinGenerators s)
      {q | IsTorsionGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint q}
      ((upperOutput hd σ).spinGenerators s) (triangles 0 K))
    (hK' : IsTriangleCount (i := 0) (j := 1) (l := 2) (tripleData σ.toTripleData hd) 3 0 L
      (n.diagram.spinGenerators s)
      {q | IsTorsionGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint q}
      ((upperOutput hd σ).spinGenerators s) (triangles 0 K')) :
    n.AreHomotopic m (levelMap (σ.coefficient K θ) f.levels)
      (levelMap (σ.coefficient K' θ) f.levels) := by
  obtain ⟨K₀, hK₀, -⟩ := hK 0
  exact (areHomotopic_upper_of_regular σ hd e₁ e₂ hJ₂ hθ hK hK₀).trans
    (areHomotopic_upper_of_regular σ hd e₁ e₂ hJ₂ hθ hK' hK₀).symm

end Upper

section Lower

variable (σ : LowerTriangleStep f s n.diagram n.path m.diagram m.path)
  (hd : 0 < n.diagram.genus + 1 - 1) [Fact (1 ≤ (3 : ℝ≥0∞))]
  {L : Fin 3 → Fin 3 → (triple σ.toTripleData hd).PathOn} (e₁ : L 0 1 = n.path)
  (e₂ : L 2 1 = σ.output)
  (hJ₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 2 0 (by decide) (L 2 0))
  {θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ n.diagram.lower)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint (L 2 0) θ)

include e₁ e₂ hJ₂ hθ

/-- The counts of a family are homotopic to those of a regular one. -/
theorem areHomotopic_lower_of_regular {K K₀ : (triple σ.toTripleData hd).FamilyOn}
    (hK : IsTriangleCount (i := 2) (j := 0) (l := 1) (tripleData σ.toTripleData hd) 3 0 L
      {q | IsTorsionGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint q}
      (n.diagram.spinGenerators s) ((lowerOutput hd σ).spinGenerators s) (triangles 0 K))
    (hK₀ : (tripleData σ.toTripleData hd).IsRegularFamily 3 L 2 0 1 K₀) :
    n.AreHomotopic m (levelMap (σ.coefficient K θ) f.levels)
      (levelMap (σ.coefficient K₀ θ) f.levels) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨hreg, T, hT, hfam⟩ := id hK₀
  rw [e₁, e₂] at hfam
  have hchain := FurtherTheory.TriangleEdges.chainMap_lower hd σ n.isAdmissible m.isAdmissible
    n.mem_generic m.mem_generic hJ₂ hθ hreg hT hfam
  have hφ : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential
      (levelMap (σ.coefficient K₀ θ) f.levels) := ⟨hchain.2, hchain.1⟩
  have ht := isTransport_lowerOutput hd σ
  have hpush := BasedDiffeomorphism.pushesForward_id s
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators hpush ht.1 ht.2.1
  by_cases hne : Nonempty (n.diagram.spinGenerators s) ∧
    Nonempty ((lowerOutput hd σ).spinGenerators s)
  swap
  · have : σ.coefficient K θ = σ.coefficient K₀ θ := funext₂ fun x y =>
      absurd ⟨⟨x⟩, ⟨e.symm y⟩⟩ hne
    rw [this]
    exact hφ.homotopic
  obtain ⟨⟨x₀⟩, ⟨v₀⟩⟩ := hne
  obtain ⟨hJab, hJac⟩ := FurtherTheory.TriangleEdges.isRegularPath_lower σ hd n.mem_generic
    m.mem_generic
  obtain ⟨-, M, d₀, hM, hhom, hcyc, -⟩ := id hθ
  have hadm₂ : (lowerOutput hd σ).IsAdmissibleFor f s :=
    (FurtherTheory.TriangleEdges.isImageDiagram_id_symm ht.1).isAdmissibleFor hpush m.isAdmissible
  have hanti : ∀ q ∈ {q : (triple σ.toTripleData hd).Generator 2 0 |
      IsTorsionGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint q},
      ∀ x ∈ n.diagram.spinGenerators s, ∀ v ∈ (lowerOutput hd σ).spinGenerators s,
      FurtherTheory.TriangleLevels.HasTriangleAntichain (D := triple σ.toTripleData hd) (i := 2)
        (j := 0) (l := 1) ∅ q x v := fun q hq x hx v hv =>
    hasTriangleAntichain_lower σ hd ⟨x, hx⟩ hq (he ⟨v, hv⟩)
  have : Finite ↥(torus (range ∘ σ.third) ∩ torus (range ∘ n.diagram.lower)) :=
    ((triple σ.toTripleData hd).pair 2 0 (by decide)).finite_generator
  have hrow := sum_count_eq_zero (α := σ.third) (β := n.diagram.lower)
    ((triple σ.toTripleData hd).isCurveFamily_curve 2)
    ((triple σ.toTripleData hd).isCurveFamily_curve 0)
    ((triple σ.toTripleData hd).transverse 2 0 (by decide))
    (((triple σ.toTripleData hd).pair 2 0 (by decide)).w_notMem 0) hM
    (fun p hp => (hhom p hp).1) hcyc
  have h := hK.areHomotopicCoefficients_left (f := f)
    (fun b => ⟨K₀, hK₀, fun _ _ _ _ _ _ _ _ => rfl⟩) hp hp' rfl (by decide) (by decide)
    (by decide) hJ₂ (by rw [e₁]; exact hJab)
    (by rw [e₂]; exact hJac) (hasDomainAntichain_middle_lower σ x₀ v₀ _)
    (FurtherTheory.TriangleEdges.isClassClosed_torsion
      ((triple σ.toTripleData hd).pair 2 0 (by decide)) 0)
    (FurtherTheory.TriangleEdges.hasDomainAntichain_spinGenerators hd n.isAdmissible)
    (HeegaardFloer.isClassClosed_spinGenerators' hd s)
    (FurtherTheory.TriangleEdges.hasDomainAntichain_spinGenerators (E := lowerOutput hd σ) hd hadm₂)
    (HeegaardFloer.isClassClosed_spinGenerators' (D := lowerOutput hd σ) hd s) hanti θ
    (fun q hq => (hhom q hq).1) hrow fun hm q hq x hx v hv =>
      finite_classes_lower hd hm σ ⟨x, hx⟩ (hhom q hq).1 (he ⟨v, hv⟩) (-1)
  rw [e₁, e₂] at h
  have hcoef : ∀ x v k, σ.coefficient K₀ θ x (e v) k =
      cornerSum (fun x q v => triangles (D := triple σ.toTripleData hd) (i := 2) (j := 0) (l := 1)
        0 K₀ q x v) θ x.1 v.1 k := fun x v k =>
    (finsum_eq_single _ v.1 fun w hw => if_neg fun hvy => hw
      (Subtype.ext (hvy.symm.unique (he v).symm))).trans (if_pos (he v))
  have hfl : HasFlavour f (σ.coefficient K₀ θ) := by
    have hneg := fun q x v k => FurtherTheory.TriangleEdges.triangleLevelCount_of_neg
      (tripleData σ.toTripleData hd) (i := 2) (j := 0) (l := 1) 0 hfam q x v (n := k)
    have hcs := HasFlavour.cornerSum (f := f) (t := fun (x : n.diagram.spinGenerators s) q
      (v : (lowerOutput hd σ).spinGenerators s) => triangles (D := triple σ.toTripleData hd)
        (i := 2) (j := 0) (l := 1) 0 K₀ q x.1 v.1) θ (fun x q v k hk => hneg q x.1 v.1 k hk)
      fun hm x v q hq => FurtherTheory.TriangleEdges.finite_support_lower σ hm hfam x (hhom q hq).1
        (he v)
    refine ⟨fun x y k hk => ?_, fun hm x y => ?_⟩
    · obtain ⟨v, rfl⟩ := e.surjective y
      exact (hcoef x v k).trans (hcs.neg x v k hk)
    · obtain ⟨v, rfl⟩ := e.surjective y
      simp only [hcoef]
      exact hcs.finite hm x v
  have := AnalyticBridge.finite_generator n.diagram
  have := AnalyticBridge.finite_generator m.diagram
  obtain ⟨H, hHU, hH⟩ := (areHomotopicCoefficients_lower hd σ m.mem_generic.1.1 h).exists_sub_eq hfl
    (hasFlavour_vertex n) (hasFlavour_vertex m)
  exact areHomotopic_of_sub_eq hφ hHU hH

/-- **Counts of a change of the lower circles are homotopic** when they are, up to each
multiplicity, those of regular families with the same regular paths at the vertices. -/
theorem areHomotopic_lower {K K' : (triple σ.toTripleData hd).FamilyOn}
    (hK : IsTriangleCount (i := 2) (j := 0) (l := 1) (tripleData σ.toTripleData hd) 3 0 L
      {q | IsTorsionGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint q}
      (n.diagram.spinGenerators s) ((lowerOutput hd σ).spinGenerators s) (triangles 0 K))
    (hK' : IsTriangleCount (i := 2) (j := 0) (l := 1) (tripleData σ.toTripleData hd) 3 0 L
      {q | IsTorsionGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint q}
      (n.diagram.spinGenerators s) ((lowerOutput hd σ).spinGenerators s) (triangles 0 K')) :
    n.AreHomotopic m (levelMap (σ.coefficient K θ) f.levels)
      (levelMap (σ.coefficient K' θ) f.levels) := by
  obtain ⟨K₀, hK₀, -⟩ := hK 0
  exact (areHomotopic_lower_of_regular σ hd e₁ e₂ hJ₂ hθ hK hK₀).trans
    (areHomotopic_lower_of_regular σ hd e₁ e₂ hJ₂ hθ hK' hK₀).symm

end Lower

end FurtherProofs.FloerNaturality

end

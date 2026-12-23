/-
Deformations of analytic data in which the complex structure of the surface moves by an isotopy.
-/
import Canon.FloerAnalysis.Naturality.Deformation
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.NearlySymmetricTransport

/-!
# Deformations that move the complex structure

A diagram with analytic data and a diffeomorphism `f` of its surface that fixes the circles and
the basepoint give a second record of the same embedded diagram, whose inclusion is the first one
after `f`; its complex structure on the embedded surface is another one unless `f` is
holomorphic.  For a family of such diffeomorphisms that starts at the identity, and that induces
diffeomorphisms of the symmetric product which carry the complex structure into the neighbourhood,
the family that stays at the complex structure is a deformation from the first record to the
second.

## Main results

* `FloerTheory.MovingStructure.twistedDiagram`: the second record.
* `FloerTheory.MovingStructure.isImageDiagram_twisted`: it is the same embedded diagram.
* `FloerTheory.MovingStructure.isGenericDeformation_twisted`: the deformation.
* `FloerTheory.MovingStructure.isJoinedByDeformation_twisted`: the two records are joined.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.MovingStructure

section Diagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A map `f` of the surface fixes the circles and the basepoint of the diagram, and the inclusion
after `f` is a complex structure on the Heegaard surface. -/
structure IsTwist (D : AnalyticDiagram o) (f : D.Surface → D.Surface) : Prop where
  /-- The inclusion after the map is a complex structure on the Heegaard surface. -/
  complexStructure :
    IsSurfaceComplexStructure o D.genus D.lowerBody D.upperBody (D.inclusion ∘ f)
  /-- The lower circles are fixed. -/
  lower : ∀ i, f ∘ D.lower i = D.lower i
  /-- The upper circles are fixed. -/
  upper : ∀ i, f ∘ D.upper i = D.upper i
  /-- The basepoint is fixed. -/
  basepoint : f D.basepoint = D.basepoint

/-- The record of the same embedded diagram whose inclusion is that of `D` after `f`. -/
abbrev twistedDiagram (D : AnalyticDiagram o) (f : D.Surface → D.Surface) (hf : IsTwist D f) :
    AnalyticDiagram o :=
  { D with
    inclusion := D.inclusion ∘ f
    isDiagram := by
      have hl : (fun i => (D.inclusion ∘ f) ∘ D.lower i) = fun i => D.inclusion ∘ D.lower i :=
        funext fun i => congrArg (D.inclusion ∘ ·) (hf.lower i)
      have hu : (fun i => (D.inclusion ∘ f) ∘ D.upper i) = fun i => D.inclusion ∘ D.upper i :=
        funext fun i => congrArg (D.inclusion ∘ ·) (hf.upper i)
      rw [hl, hu, show (fun _ : Fin 1 => (D.inclusion ∘ f) D.basepoint) =
        fun _ => D.inclusion D.basepoint from funext fun _ => congrArg D.inclusion hf.basepoint]
      exact ⟨D.isDiagram.isPointed, hf.complexStructure, D.isDiagram.lower_isSmoothEmbedding,
        D.isDiagram.upper_isSmoothEmbedding, D.isDiagram.exists_crossing⟩ }

/-- The twist by the identity gives back the diagram, with every map of its symmetric product. -/
theorem sigma_twistedDiagram_id (D : AnalyticDiagram o) (f : D.Surface → D.Surface)
    (hf : IsTwist D f) (F : D.SymProduct → D.SymProduct) (h : f = id) :
    (⟨twistedDiagram D f hf, F⟩ :
      (C : AnalyticDiagram o) × (D.SymProduct → C.SymProduct)) = ⟨D, F⟩ := by
  subst h
  rfl

end Diagram

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- The twisted record is the same embedded diagram, by the inverse of the twist. -/
theorem isImageDiagram_twisted {f : D.Surface → D.Surface} (hf : IsTwist D f)
    (e : D.Surface ≃ₜ D.Surface) (he : ∀ p, f (e p) = p) :
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D (twistedDiagram D f hf) e := by
  refine ⟨rfl, Set.image_id _, Set.image_id _, funext fun p => congrArg D.inclusion (he p), ?_,
    ?_, ?_⟩
  · exact congrArg Set.range (funext fun i => (Set.image_id _).trans (congrArg Set.range
      (congrArg (D.inclusion ∘ ·) (hf.lower i)).symm))
  · exact congrArg Set.range (funext fun i => (Set.image_id _).trans (congrArg Set.range
      (congrArg (D.inclusion ∘ ·) (hf.upper i)).symm))
  · have hinj : Function.Injective f := fun p q h => by
      rw [← e.apply_symm_apply p, ← e.apply_symm_apply q, he, he] at h
      exact e.symm.injective h
    exact hinj ((he _).trans hf.basepoint.symm)

variable (ψ : ℝ → D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hψ : ∀ a, IsTwist D (ψ a))
  (Φ : ℝ → D.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ),
    𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯ D.SymProduct)

/-- The field that the diffeomorphism of the symmetric product makes of the complex structure. -/
def movedStructure (a : ℝ) : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct :=
  NearlySymmetricTransport.transport (Φ a) (complexStructurePath D.SymProduct) 0

variable {ψ Φ}

include hψ in
/-- **A deformation that moves the complex structure.**  Let `ψ a` fix the circles and the
basepoint and start at the identity, with derivatives continuous in `a`; let `Φ a` be the map of
symmetric products of `(ψ a)⁻¹`, carry the complex structure into the set `U a`, a neighbourhood
for the twisted record, and let the family that stays at the complex structure be regular.  Then
this family is a generic deformation from `D` to the twist by `ψ 1`, along `a = λ(t)` for a
smooth step `λ` from `0` to `1`. -/
theorem isGenericDeformation_twisted
    (hzero : ⇑(ψ 0) = id) (hΦzero : ⇑(Φ 0) = id)
    (hcont : Continuous fun q : ℝ × TangentBundle 𝓘(ℝ, ℂ) D.Surface =>
      tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ q.1) q.2)
    (hcont' : Continuous fun q : ℝ × TangentBundle 𝓘(ℝ, ℂ) D.Surface =>
      tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ q.1).symm q.2)
    (hcarries : ∀ a x, Carries (⇑(ψ a).symm) x (Φ a x))
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hU : GenericPaths.IsNeighbourhoodFor D U)
    (hN : ∀ a, movedStructure Φ a ∈ U ∧ IsNearlySymmetric (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.marked D.nearDiagonal D.metric (movedStructure Φ a))
    (hreg : IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      fun r _ => complexStructurePath D.SymProduct r) :
    IsGenericDeformation D (complexStructurePath D.SymProduct)
      (twistedDiagram D (ψ 1) (hψ 1)) (fun _ => movedStructure Φ 1) 1
      (fun t => twistedDiagram D (ψ (Real.smoothTransition t)) (hψ _))
      (fun t => Φ (Real.smoothTransition t)) (Φ 1)
      fun r _ => complexStructurePath D.SymProduct r := by
  have hcarry : ∀ a (r : ℝ), CarriesField (C := twistedDiagram D (ψ a) (hψ a)) (Φ a)
      (complexStructurePath D.SymProduct r) (movedStructure Φ a) := fun a r x v =>
    NearlySymmetricTransport.intertwines_transport (Φ a) (complexStructurePath D.SymProduct) 0 x v
  have hat : ∀ a b, a = b →
      (⟨twistedDiagram D (ψ a) (hψ a), Φ a⟩ :
        (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct)) =
        ⟨twistedDiagram D (ψ b) (hψ b), Φ b⟩ := fun a b h => by
    subst h
    rfl
  refine ⟨⟨fun _ => U, fun _ => hU, ⟨fun _ _ _ p v => ?_, ?_⟩, fun t ht => ⟨?_, fun _ _ => rfl⟩,
    fun t ht => ⟨?_, fun r _ => hcarry 1 r⟩, fun t => ⇑(ψ (Real.smoothTransition t)).symm,
    fun t => ⟨(ψ _).symm.toHomeomorph, rfl,
      isImageDiagram_twisted (hψ _) _ (fun p => (ψ _).apply_symm_apply p)⟩,
    ⟨fun _ => id, fun t => ⟨(Φ _).contMDiff, (Φ _).toEquiv.bijective,
        fun x => ⟨ModuliTransport.mfderiv_injective _ x, ModuliTransport.mfderiv_surjective _ x⟩,
        fun x => hcarries _ x, fun _ _ => rfl, fun _ => Iff.rfl⟩,
      continuous_snd, contMDiffOn_snd⟩,
    ?_, fun t r _ => ⟨_, (hN _).1, (hN _).2, hcarry _ r⟩⟩, hreg⟩
  · exact (ComplexStructurePath.isAlmostComplexPath_smul_I (E := Fin (D.genus + 1 - 1) → ℂ)
      (X := D.SymProduct)).1 0 ⟨le_rfl, zero_le_one⟩ p v
  · exact ((ComplexStructurePath.contMDiff_tangent_smul_I (E := Fin (D.genus + 1 - 1) → ℂ)
      (X := D.SymProduct)).comp contMDiff_snd).contMDiffOn
  · exact ((hat _ 0 (Real.smoothTransition.zero_of_nonpos (by linarith))).trans
      (sigma_twistedDiagram_id D _ _ _ hzero)).trans
      (congrArg (fun F : D.SymProduct → D.SymProduct => (⟨D, F⟩ :
        (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct))) hΦzero)
  · exact hat _ 1 (Real.smoothTransition.one_of_one_le ht.le)
  · have hi : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ D.inclusion := D.isDiagram.complexStructure.contMDiff
    have hl : Continuous fun q : ℝ × TangentBundle 𝓘(ℝ, ℂ) D.Surface =>
        (Real.smoothTransition q.1, q.2) :=
      (Real.smoothTransition.continuous.comp continuous_fst).prodMk continuous_snd
    refine ((hi.continuous_tangentMap (by simp)).comp (hcont.comp
      ((Real.smoothTransition.continuous.comp continuous_fst).prodMk
        ((ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ)
          (X := D.Surface)).continuous.comp (hcont'.comp hl))))).congr fun q => ?_
    obtain ⟨t, x, w⟩ := q
    set a := Real.smoothTransition t
    refine Bundle.TotalSpace.ext (congrArg D.inclusion ((ψ a).apply_symm_apply x)) (heq_of_eq ?_)
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ a) ((ψ a).symm x) :=
      (ψ a).mdifferentiable (by simp) _
    exact (DFunLike.congr_fun (mfderiv_comp ((ψ a).symm x)
      (hi.mdifferentiable (by simp) _) hd) _).symm

include hψ in
/-- Under the same hypotheses the two records are joined by a generic deformation. -/
theorem isJoinedByDeformation_twisted
    (hzero : ⇑(ψ 0) = id) (hΦzero : ⇑(Φ 0) = id)
    (hcont : Continuous fun q : ℝ × TangentBundle 𝓘(ℝ, ℂ) D.Surface =>
      tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ q.1) q.2)
    (hcont' : Continuous fun q : ℝ × TangentBundle 𝓘(ℝ, ℂ) D.Surface =>
      tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ q.1).symm q.2)
    (hcarries : ∀ a x, Carries (⇑(ψ a).symm) x (Φ a x))
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hU : GenericPaths.IsNeighbourhoodFor D U)
    (hN : ∀ a, movedStructure Φ a ∈ U ∧ IsNearlySymmetric (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.marked D.nearDiagonal D.metric (movedStructure Φ a))
    (hreg : IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      fun r _ => complexStructurePath D.SymProduct r) :
    IsJoinedByDeformation D (complexStructurePath D.SymProduct)
      (twistedDiagram D (ψ 1) (hψ 1)) (fun _ => movedStructure Φ 1) :=
  ⟨_, _, _, _, _, isGenericDeformation_twisted hψ hzero hΦzero hcont hcont' hcarries hU hN
    hreg⟩

end FloerTheory.MovingStructure

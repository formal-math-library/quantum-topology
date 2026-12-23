/-
A deformation edge between two records of the diagram of genus zero with other marked points.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FloerTheory.Naturality.ContinuationGenusZero
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# A change of the analytic data

The diagram of genus zero of the three-sphere with one and with two marked points are two vertices
of one embedded diagram.  The family that stays at the one structure of the point deforms the
first data to the second, and its one strip makes the edge carry the identity, a map that is not
zero.

## Main results

* `FloerTheory.NaturalitySystem.exists_deformation_edge`: the edge and its map.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis
open StabilisationExample (baseSphere)
open SphereVertices (frameClass twoMarked)

noncomputable section

namespace FloerTheory.NaturalitySystem

/-- **A deformation edge**: between two different vertices of the sphere, on one embedded diagram
with other marked points, there is a change of data, which has an isomorphism as its map. -/
theorem exists_deformation_edge :
    ∃ (n n' : FloerVertex baseSphere Flavour.minus frameClass)
      (joined : IsJoinedByDeformation n.diagram n.path n'.diagram n'.path)
      (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) (v : n.floerGroup),
      n ≠ n' ∧ v ≠ 0 ∧ (ElementaryMove.deformation n n' joined).IsMap m.toLinearMap ∧
        IsMoveComposite n n' m := by
  classical
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero SphereDiagram.analyticDiagram rfl
  have : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  have : PreconnectedSpace twoMarked.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  let n : FloerVertex baseSphere Flavour.minus frameClass :=
    ⟨SphereDiagram.analyticDiagram, J, rfl,
      SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩
  let n' : FloerVertex baseSphere Flavour.minus frameClass :=
    ⟨twoMarked, J, rfl, SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _,
      (GenericPaths.eq_of_genus_eq_zero twoMarked rfl).symm ▸ hJ.1⟩
  have hne : n ≠ n' := fun h => by
    have hm : ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ)).image
        SphereDiagram.embed = ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)).image
        SphereDiagram.embed :=
      (congrArg (fun k : FloerVertex baseSphere Flavour.minus frameClass =>
        k.diagram.inclusion '' k.diagram.marked) h).symm
    obtain ⟨z, hz, e⟩ := hm.le ⟨OnePoint.infty, Or.inr rfl, rfl⟩
    rw [SphereDiagram.isEmbedding_embed.injective e] at hz
    exact OnePoint.infty_ne_coe (0 : ℂ) hz
  let P : ℝ → (C : AnalyticDiagram baseSphere.orientation) ×
      (n.diagram.Surface → C.Surface) × (n.diagram.SymProduct → C.SymProduct) :=
    fun t => if t < 1 then ⟨n.diagram, id, id⟩ else ⟨n'.diagram, id, id⟩
  have hP : ∀ t, P t = ⟨n.diagram, id, id⟩ ∨ P t = ⟨n'.diagram, id, id⟩ := fun t => by
    by_cases ht : t < 1
    · exact Or.inl (if_pos ht)
    · exact Or.inr (if_neg ht)
  let K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct :=
    fun r _ => n.path r
  have hd : n.diagram.genus + 1 - 1 = 0 := rfl
  have hN : ∀ t, ∃ U, GenericPaths.IsNeighbourhoodFor (P t).1 U ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∃ N ∈ U,
      IsNearlySymmetric (range ∘ (P t).1.lower) (range ∘ (P t).1.upper) (P t).1.marked
          (P t).1.nearDiagonal (P t).1.metric N ∧
        CarriesField (P t).2.2 (K r t) N := by
    intro t
    rcases hP t with h | h <;> rw [h]
    · obtain ⟨U, hU, hJU⟩ := n.mem_generic.2.1
      obtain ⟨J₀, hdata, -⟩ := n.diagram.exists_isNearlySymmetric
      exact ⟨U, hU, fun r hr => ⟨n.path r, hJU r hr,
        ⟨hdata, isNearlySymmetricPathFor_const n.mem_generic.1 hr⟩,
        fun x v => by erw [mfderiv_id]; rfl⟩⟩
    · obtain ⟨U, hU, hJU⟩ := n'.mem_generic.2.1
      obtain ⟨J₀, hdata, -⟩ := n'.diagram.exists_isNearlySymmetric
      exact ⟨U, hU, fun r hr => ⟨n'.path r, hJU r hr,
        ⟨hdata, isNearlySymmetricPathFor_const n'.mem_generic.1 hr⟩,
        fun x v => by erw [mfderiv_id]; rfl⟩⟩
  choose U hU hUN using hN
  have hgen : IsGenericDeformation n.diagram n.path n'.diagram n'.path 1 (fun t => (P t).1)
      (fun t => (P t).2.2) id K := by
    refine ⟨⟨U, hU, ContinuationEdge.isAlmostComplexFamily_of_eq_zero hd _, fun t ht =>
      ⟨?_, fun _ _ => rfl⟩, fun t ht => ⟨?_, fun r _ x v => by erw [mfderiv_id]; rfl⟩,
      fun t => (P t).2.1, fun t => ?_, ⟨fun _ => id, fun t => ?_, continuous_snd,
        contMDiffOn_snd⟩, ?_, hUN⟩, ContinuationEdge.isRegularStripFamily_of_eq_zero hd _ _ _⟩
    · show (⟨(P t).1, (P t).2.2⟩ :
        (C : AnalyticDiagram baseSphere.orientation) × (n.diagram.SymProduct → C.SymProduct)) = _
      rw [show P t = _ from if_pos (lt_trans ht (by norm_num))]
    · show (⟨(P t).1, (P t).2.2⟩ :
        (C : AnalyticDiagram baseSphere.orientation) × (n.diagram.SymProduct → C.SymProduct)) = _
      rw [show P t = _ from if_neg (not_lt.2 ht.le)]
    · suffices ∀ p : (C : AnalyticDiagram baseSphere.orientation) ×
          (n.diagram.Surface → C.Surface) × (n.diagram.SymProduct → C.SymProduct),
          p = ⟨n.diagram, id, id⟩ ∨ p = ⟨n'.diagram, id, id⟩ →
          ∃ e : n.diagram.Surface ≃ₜ p.1.Surface, ⇑e = p.2.1 ∧
            IsImageDiagram (Diffeomorph.refl (𝓡 3) baseSphere.carrier ∞) n.diagram p.1 e from
        this (P t) (hP t)
      rintro p (rfl | rfl) <;>
        exact ⟨Homeomorph.refl _, rfl, rfl, image_id _, image_id _, rfl,
          congrArg range (funext fun _ => image_id _),
          congrArg range (funext fun _ => image_id _), rfl⟩
    · suffices ∀ p : (C : AnalyticDiagram baseSphere.orientation) ×
          (n.diagram.Surface → C.Surface) × (n.diagram.SymProduct → C.SymProduct),
          p = ⟨n.diagram, id, id⟩ ∨ p = ⟨n'.diagram, id, id⟩ →
          ContMDiff 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
              𝓘(ℝ, Fin (p.1.genus + 1 - 1) → ℂ) ∞ p.2.2 ∧
            Function.Bijective p.2.2 ∧
            (∀ x, Function.Bijective (mfderiv 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
              𝓘(ℝ, Fin (p.1.genus + 1 - 1) → ℂ) p.2.2 x)) ∧
            (∀ x, Carries p.2.1 x (p.2.2 x)) ∧
            (∀ x ∈ torus (range ∘ n.diagram.lower) ∪ torus (range ∘ n.diagram.upper), id x = x) ∧
            ∀ x, id x ∈ pointDivisor _ n.diagram.basepoint ↔
              x ∈ pointDivisor _ n.diagram.basepoint from
        this (P t) (hP t)
      rintro p (rfl | rfl) <;>
        exact ⟨contMDiff_id, Function.bijective_id,
          fun x => by erw [mfderiv_id]; exact Function.bijective_id,
          fun x => (carries_id_iff _ _).2 rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩
    · have hi : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ n.diagram.inclusion :=
        n.diagram.isDiagram.complexStructure.contMDiff
      refine ((hi.continuous_tangentMap (by simp)).comp
        (ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ)
          (X := n.diagram.Surface)).continuous).comp continuous_snd |>.congr fun q => ?_
      suffices ∀ p : (C : AnalyticDiagram baseSphere.orientation) ×
          (n.diagram.Surface → C.Surface) × (n.diagram.SymProduct → C.SymProduct),
          p = ⟨n.diagram, id, id⟩ ∨ p = ⟨n'.diagram, id, id⟩ → _ =
            (⟨n.diagram.inclusion q.2.1, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) p.1.inclusion (p.2.1 q.2.1)
              (Complex.I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p.2.1 q.2.1 q.2.2))⟩ :
              TangentBundle (𝓡 3) baseSphere.carrier) from
        this (P q.1) (hP q.1)
      rintro p (rfl | rfl) <;>
        · show _ = (⟨_, _⟩ : TangentBundle (𝓡 3) baseSphere.carrier)
          erw [mfderiv_id]
          rfl
  have hjoin : IsJoinedByDeformation n.diagram n.path n'.diagram n'.path := ⟨1, _, _, id, K, hgen⟩
  have hchain : deformationChainMap Flavour.minus frameClass (D := n.diagram) (D' := n'.diagram)
      id K = levelMap (pointCoefficient fun (x y : n.diagram.spinGenerators frameClass) =>
        Carries id x.1.1 y.1.1) Flavour.minus.levels := by
    unfold deformationChainMap
    congr 1
    funext x y k
    show (∑ᶠ x' ∈ id ⁻¹' {y.1.1}, continuationCount _ _ _ K x.1.1 x' k) = _
    rw [preimage_id, finsum_mem_singleton]
    refine (ContinuationEdge.continuationCount_of_eq_zero hd _ _ _ K _ _ k).trans ?_
    have hsub := SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
    have hxy : Carries id x.1.1 y.1.1 := (carries_id_iff _ _).2 (hsub.elim _ _)
    rcases eq_or_ne k 0 with rfl | hk
    · exact (if_pos rfl).trans (if_pos ⟨rfl, hxy⟩).symm
    · exact (if_neg hk).trans (if_neg fun h => hk h.1).symm
  obtain ⟨v, hv⟩ := SphereVertices.exists_ne_zero J
  have hmap : (ElementaryMove.deformation n n' hjoin).IsMap
      (LinearEquiv.refl (ZMod 2)[X] n.floerGroup).toLinearMap :=
    ⟨1, _, _, id, K, hgen, by
      rw [hchain]
      exact SphereVertices.inducesOnHomology_carries_id (D := n.diagram)
        (n.diagram.spinGenerators frameClass) _ _⟩
  exact ⟨n, n', hjoin, LinearEquiv.refl _ _, v, hne, hv, hmap, .move _ _ hmap⟩

end FloerTheory.NaturalitySystem

end

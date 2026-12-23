/-
The genus of the closed surface on one side of the sutures.
-/
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.GaugeAnalysis.Closure.EndMap
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Surface.TypeBoundaryCollar
import Canon.Lemmas.Surface.TypeEuler

/-!
# The genus of the surface on one side

The surface on the side `P` is closed, connected and orientable, and its Euler characteristic is
that of `P` and that of the body together.  So the surfaces on the two sides of a balanced
sutured manifold are diffeomorphic, by a map that may be asked to fix a point of the body.

## Main results

* `GaugeAnalysis.Closure.EndSurface.exists_isOfType`: the type of the surface.
* `GaugeAnalysis.Closure.exists_diffeomorph_endSurface`: the two surfaces are diffeomorphic.
-/

open Set Function Filter Topology AlgebraicTopology
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {ε : ℝ} {P : Set M} {d : Discs g γ.numAnnuli}
  {K : BoundaryCollar M}

namespace EndSurface

variable (E : EndSurface γ ε P d)

/-- The Euler characteristic of the surface is that of the side and that of the body
together. -/
theorem eulerCharacteristic_eq (hP : γ.IsSide ε P) :
    eulerCharacteristic E.S = eulerCharacteristic P + (2 - 2 * g - γ.numAnnuli) := by
  have hT := d.isOfType_body
  have : CompactSpace d.body := hT.compactSpace
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  obtain ⟨c₁, hc₁, hc₁0⟩ := hP.exists_collar
  obtain ⟨c₂, hc₂, hc₂0⟩ := hT.exists_collar_of_boundary_eq d.rim d.isEmbedding_rim
    d.pairwise_disjoint_rim d.boundary_body
  obtain ⟨n₁, f₁⟩ := hP.exists_isHomologyFinite
  obtain ⟨⟨n₂, f₂⟩, hχ⟩ := hT.eulerCharacteristic_eq_of_compact
  obtain ⟨f, hf⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := PUnit.{1}))
  obtain ⟨f₃, hχ₃⟩ :=
    (f.of_homeomorph (Homeomorph.prodPUnit Circle)).fin_prod γ.numAnnuli
  rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.prodPUnit Circle), hf, mul_zero] at hχ₃
  let e : P → (𝓡∂ 3).boundary M := fun x => ⟨x, hP.subset_boundary x.2⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  let j₁ : P → E.S := fun x => E.ofSide (e x)
  let j₂ : d.body → E.S := fun y => E.kB y
  have hj₁ : Continuous j₁ :=
    (E.continuousOn_ofSide hP).comp_continuous he fun x => x.2
  have h := eulerCharacteristic_add_of_collars hc₁ hc₂ (j₁ := j₁) (j₂ := j₂) hj₁
    E.continuousOn_kB.domRestrict
    (fun x x' h => Subtype.ext (congrArg (Subtype.val : (𝓡∂ 3).boundary M → M)
      (E.injOn_ofSide hP (x₁ := e x) (x₂ := e x') x.2 x'.2 h)))
    (fun y y' h => Subtype.ext (E.injOn_kB (d.body_subset_punctured y.2)
      (d.body_subset_punctured y'.2) h)) ?_ (fun a b => ?_) f₁ f₂ f₃
  · rw [hχ₃, add_zero] at h
    rw [h, hχ]
  · refine eq_univ_of_forall fun w => ?_
    rcases E.exists_ofSide_or_body hP w with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩
    · exact .inl ⟨⟨y, hy⟩, rfl⟩
    · exact .inr ⟨⟨q, hq⟩, rfl⟩
  · constructor
    · intro h
      obtain ⟨i, z, hy, hq⟩ := (E.ofSide_eq_kB_iff hP (y := e a) a.2 b.2).1 h
      refine ⟨(i, z), Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [hc₁0]
        exact (congrArg Subtype.val hy).symm
      · rw [hc₂0]
        exact hq.symm
    · rintro ⟨⟨i, z⟩, rfl, rfl⟩
      show E.ofSide (e _) = E.kB _
      rw [hc₂0, Discs.coe_rim, ← E.ofSide_edge]
      exact congrArg E.ofSide (Subtype.ext (hc₁0 i z))

/-- The surface is closed of the genus that its Euler characteristic gives. -/
theorem exists_isOfType (B : Bulk K γ d) (hP : γ.IsSide ε P)
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) :
    ∃ g' : ℕ, Surface.IsOfType E.S g' 0 0 ∧
      (2 - 2 * g' : ℤ) = eulerCharacteristic P + (2 - 2 * g - γ.numAnnuli) := by
  have := E.compactSpace hP
  have := E.connectedSpace hP hb
  obtain ⟨oS⟩ := nonempty_orientation_endSurface E B hP
  have : IsManifold (𝓡∂ (1 + 1)) ∞ (Manifold.OverHalfSpace 2 E.S) :=
    Manifold.OverHalfSpace.instIsManifold 2 E.S
  let W : BordismB (BordismB.ClosedOrientedManifold.empty 1)
      (BordismB.ClosedOrientedManifold.empty 1) :=
    BordismB.ofClosed (Manifold.OverHalfSpace 2 E.S) (Manifold.OverHalfSpace.orientation 2 oS)
  have : ConnectedSpace W.carrier :=
    inferInstanceAs (ConnectedSpace (Manifold.OverHalfSpace 2 E.S))
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  have h := (BordismB.isOfType_carrier_of_connectedSpace W
    (ConnectedComponents.mk x)).of_homeomorph
      (Manifold.OverHalfSpace.diffeomorph 2 E.S ∞).toHomeomorph.symm
  have : IsEmpty (ConnectedComponents (BordismB.ClosedOrientedManifold.empty 1).carrier) :=
    ⟨fun c => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact isEmptyElim x⟩
  simp only [Fintype.card_eq_zero, add_zero] at h
  refine ⟨_, h, ?_⟩
  rw [← E.eulerCharacteristic_eq hP, h.eulerCharacteristic_eq_of_compact.2]
  simp

end EndSurface

/-- **The surfaces on the two sides are diffeomorphic** when the sides have one Euler
characteristic, by a map which fixes a given point of the body and carries one given orientation
to the other. -/
theorem exists_diffeomorph_endSurface {ε' : ℝ} {P' : Set M} (B : Bulk K γ d)
    (E : EndSurface γ ε P d) (E' : EndSurface γ ε' P' d)
    (hP : γ.IsSide ε P) (hP' : γ.IsSide ε' P')
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    (hχ : eulerCharacteristic P = eulerCharacteristic P') (q : Surface.standard g)
    (o₁ : Manifold.Orientation (𝓡 2) E.S) (o₂ : Manifold.Orientation (𝓡 2) E'.S) :
    ∃ h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S, h (E.kB q) = E'.kB q ∧ o₁.Preserves o₂ h := by
  obtain ⟨g₁, h₁, e₁⟩ := E.exists_isOfType B hP hb
  obtain ⟨g₂, h₂, e₂⟩ := E'.exists_isOfType B hP' hb
  obtain rfl : g₁ = g₂ := by omega
  obtain ⟨h, ho⟩ := Surface.exists_diffeomorph_of_isOfType o₁ o₂ h₁ h₂
  have := E'.compactSpace hP'
  have := E'.connectedSpace hP' hb
  obtain ⟨φ, hφ, -, hφo, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected (I := 𝓡 2)
    isOpen_univ isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
    (mem_univ (h (E.kB q))) (mem_univ (E'.kB q))
  exact ⟨h.trans φ, hφ, ho.diffeomorph_trans (hφo o₂)⟩

end GaugeAnalysis.Closure

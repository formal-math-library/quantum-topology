/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.FaceDegree
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.OrientationSign
import Canon.Lemmas.FurtherTheorems.PennerBundle.Orientation

/-!
# Oriented atlases and orientations in singular homology

The inverses of the charts of an oriented atlas of a connected surface all have one degree for an
orientation of the surface in singular homology.  So a homeomorphism that preserves the orientation
preserves orientation in the charts of the atlas.

## Main results

* `FurtherTheorems.PennerBundle.isOrientationPreservingAt_of_preservesOn`: homeomorphisms that preserve
  the orientation, in the charts.
* `FurtherTheorems.PennerBundle.positiveCharts_congr_of_preservesOn`: they keep the orientation of an
  ideal triangulation.
-/

open AlgebraicTopology Set Metric Topology TopManifold GarsideBaxter.DonaldsonThomas FurtherTheory

universe u

namespace FurtherTheorems.PennerBundle

variable {S : Type u} [TopologicalSpace S]

/-- Points in plane charts are interior points. -/
theorem mem_manifoldInterior_of_chart {e : OpenPartialHomeomorph S ℂ} {x : S} (hx : x ∈ e.source) :
    x ∈ manifoldInterior 2 S := fun {_} =>
  notMem_boundary_of_mem_source
    (e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph)
    (x := x) (by simpa using hx)

variable {ν : ∀ c : ULift.{u} ℂ, homologyAlong ℤ ({c} : Set (ULift.{u} ℂ)) 2}
  {μ : ∀ x : ↥(manifoldInterior 2 S), homologyAlong ℤ ({x} : Set ↥(manifoldInterior 2 S)) 2}

/-- A chart whose inverse has the degree `a` preserves the orientation of a parametrised piece of
the surface exactly when the piece has the degree `a`. -/
theorem eq_iff_isOrientationPreservingAt_chart [T1Space S]
    (hsign : ∀ (g : ℂ → ℂ) {U : Set (ULift.{u} ℂ)}, IsOpen U → ∀ (G : U → ULift.{u} ℂ)
      (hc : Continuous G) (hi : Function.Injective G),
      (∀ v, (G v).down = g (v : ULift.{u} ℂ).down) →
      ∀ (v : U) (α : homologyAlong ℤ ({v} : Set U) 2),
        (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective v 2).hom α
            = ν v →
          (IsOrientationPreservingAt g (v : ULift.{u} ℂ).down →
            (homologyAlong.map ℤ G hc hi v 2).hom α = ν (G v)) ∧
          (¬IsOrientationPreservingAt g (v : ULift.{u} ℂ).down →
            (homologyAlong.map ℤ G hc hi v 2).hom α = -ν (G v)))
    (hνgen : ∀ z, Submodule.span ℤ {ν z} = ⊤) (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤)
    {e : OpenPartialHomeomorph S ℂ} {q Q : ULift.{u} ℂ → ↥(manifoldInterior 2 S)}
    {V W : Set (ULift.{u} ℂ)} {a c : ℤ} (hV : IsOpen V) (hq : IsOpenEmbedding (V.domRestrict q))
    (hqe : ∀ z ∈ V, (q z : S) = e.symm z.down) (ha : HasDegree ν μ q V a) (hW : IsOpen W)
    (hc : HasDegree ν μ Q W c) {z : ULift.{u} ℂ} (hz : z ∈ W) (hze : (Q z : S) ∈ e.source)
    (hzV : (⟨e (Q z)⟩ : ULift.{u} ℂ) ∈ V) :
    c = a ↔ IsOrientationPreservingAt (fun w => e (Q ⟨w⟩)) z.down := by
  obtain ⟨hQc, hQi, -⟩ := id hc
  set K : ULift.{u} ℂ → ULift.{u} ℂ := fun z => ⟨e (Q z)⟩
  have hQ : ContinuousOn (fun z => (Q z : S)) W :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hQc)
  set W₁ := W ∩ (fun z => (Q z : S)) ⁻¹' e.source
  have hW₁ : IsOpen W₁ := hQ.isOpen_inter_preimage hW e.open_source
  have hK : ContinuousOn K W₁ := continuous_uliftUp.comp_continuousOn
    (e.continuousOn.comp (hQ.mono inter_subset_left) fun z hz => hz.2)
  set W₂ := W₁ ∩ K ⁻¹' V
  exact HasDegree.eq_iff_isOrientationPreservingAt hsign ha (hc.mono (V' := W₂) fun z hz => hz.1.1)
    hgen hV hq hνgen (hK.isOpen_inter_preimage hW₁ hV) (g := fun w => e (Q ⟨w⟩))
    (fun v => ⟨K v, v.2.2⟩) (((hK.mono inter_subset_left).domRestrict).subtype_mk _)
    (fun x y h => Subtype.ext (Subtype.mk.inj (hQi (a₁ := ⟨x, x.2.1.1⟩) (a₂ := ⟨y, y.2.1.1⟩)
      (Subtype.ext (e.injOn x.2.1.2 y.2.1.2
        (congrArg (fun v : V => (v : ULift.{u} ℂ).down) h))))))
    (fun _ => rfl) (fun v => Subtype.ext ((e.left_inv v.2.1.2).symm.trans (hqe _ v.2.2).symm))
    ⟨z, ⟨hz, hze⟩, hzV⟩

/-- The inverse of a chart has a degree near every point. -/
theorem exists_hasDegree_chart [T1Space S] [RegularSpace S] (o : TopManifold.Orientation 2 S)
    (hν : IsLocallyConsistent ℤ 2 ν) (hint : ∀ x, x ∈ manifoldInterior 2 S)
    (e : OpenPartialHomeomorph S ℂ) {x : S} (hx : x ∈ e.source) :
    ∃ (V : Set (ULift.{u} ℂ)) (a : ℤ), IsOpen V ∧ ⟨e x⟩ ∈ V ∧
      IsOpenEmbedding (V.domRestrict fun z => (⟨e.symm z.down, hint _⟩ : manifoldInterior 2 S)) ∧
      HasDegree ν (fun x => (o.toFun x).val) (fun z => ⟨e.symm z.down, hint _⟩) V a := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 (e.open_target.preimage continuous_uliftDown)
    (⟨e x⟩ : ULift.{u} ℂ) (e.map_source hx)
  set E : OpenPartialHomeomorph (ULift.{u} ℂ) S :=
    Homeomorph.ulift.toOpenPartialHomeomorph.trans e.symm
  have hE : ball (⟨e x⟩ : ULift.{u} ℂ) r ⊆ E.source := fun z hz => ⟨trivial, hrV hz⟩
  have hemb := E.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion hE (isOpen_ball.preimage continuous_subtype_val))
  have hval : IsOpenEmbedding (Subtype.val : manifoldInterior 2 S → S) :=
    (eq_univ_of_forall hint ▸ isOpen_univ :
      IsOpen (manifoldInterior 2 S)).isOpenEmbedding_subtypeVal
  have hq := IsOpenEmbedding.of_comp (fun z : ball (⟨e x⟩ : ULift.{u} ℂ) r =>
    (⟨e.symm z.1.down, hint _⟩ : manifoldInterior 2 S)) hval hemb
  obtain ⟨a, ha⟩ := exists_hasDegree
    (q := fun z => (⟨e.symm z.down, hint _⟩ : manifoldInterior 2 S)) hν
    (isLocallyConsistent_orientation o) (fun x => (o.toFun x).span_eq_top) isOpen_ball
    (convex_ball _ _).isPreconnected hq
  exact ⟨_, a, isOpen_ball, mem_ball_self hr, hq, ha⟩

/-- **Orientations in singular homology and oriented atlases.**  A homeomorphism of a connected
surface that preserves an orientation in singular homology preserves orientation in the charts of
every oriented atlas. -/
theorem isOrientationPreservingAt_of_preservesOn [T1Space S] [RegularSpace S] [PreconnectedSpace S]
    {A : Set (OpenPartialHomeomorph S ℂ)} (hA : IsOrientedAtlas A) {o : TopManifold.Orientation 2 S}
    {m : S ≃ₜ S} (hm : o.PreservesOn o m univ) {e e' : OpenPartialHomeomorph S ℂ} (he : e ∈ A)
    (he' : e' ∈ A) {x : S} (hx : x ∈ e.source) (hx' : m x ∈ e'.source) :
    IsOrientationPreservingAt (e' ∘ m ∘ e.symm) (e x) := by
  obtain ⟨ν, hνc, hνgen, hνsign⟩ := exists_planeFamily.{u}
  have hint : ∀ x : S, x ∈ manifoldInterior 2 S := fun x =>
    let ⟨_, _, hx⟩ := hA.1 x
    mem_manifoldInterior_of_chart hx
  have hμgen : ∀ x, Submodule.span ℤ {(o.toFun x).val} = ⊤ := fun x => (o.toFun x).span_eq_top
  choose V a hV hxV hemb ha using fun e : OpenPartialHomeomorph S ℂ => fun x (hx : x ∈ e.source) =>
    exists_hasDegree_chart o hνc hint e hx
  -- charts around one point have one degree there
  have hcomp : ∀ e ∈ A, ∀ x (hx : x ∈ e.source), ∀ e' ∈ A, ∀ y (hy : y ∈ e'.source),
      y ∈ e.source → ⟨e y⟩ ∈ V e x hx → a e' y hy = a e x hx := by
    intro e he x hx e' he' y hy hy' hV'
    have hyy : e'.symm (e' y) = y := e'.left_inv hy
    refine (eq_iff_isOrientationPreservingAt_chart hνsign hνgen hμgen (hV e x hx) (hemb e x hx)
      (fun _ _ => rfl) (ha e x hx) (hV e' y hy) (ha e' y hy) (hxV e' y hy) ?_ ?_).2
        (hA.2 e' he' e he y ⟨hy, hy'⟩)
    · simpa [hyy] using hy'
    · simpa [hyy] using hV'
  -- the degree is locally constant
  choose c hcA hc using hA.1
  have hconst : IsLocallyConstant fun x => a (c x) x (hc x) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [((c x).isOpen_inter_preimage
        ((hV (c x) x (hc x)).preimage continuous_uliftUp)).mem_nhds ⟨hc x, hxV (c x) x (hc x)⟩]
        with y hy
      exact hcomp _ (hcA x) x (hc x) _ (hcA y) y (hc y) hy.1 hy.2
  have hdeg : a e x hx = a e' (m x) hx' :=
    ((hcomp e he x hx _ (hcA x) x (hc x) hx (hxV e x hx)).symm.trans
      (hconst.apply_eq_of_preconnectedSpace x (m x))).trans
        (hcomp e' he' (m x) hx' _ (hcA _) _ (hc _) hx' (hxV e' _ hx'))
  obtain ⟨m₀, hmc, hmi, hmm, hmμ⟩ := exists_map_interior_of_preservesOn hm
  have hQ : HasDegree ν (fun x => (o.toFun x).val) (fun z => m₀ ⟨e.symm z.down, hint _⟩)
      (V e x hx) (a e x hx) := by
    obtain ⟨hc, hi, h⟩ := ha e x hx
    refine ⟨hmc.comp hc, hmi.comp hi, fun v α hα => ?_⟩
    refine ((homologyAlong.map_map ℤ _ hc hi m₀ hmc hmi v 2 α).symm).trans ?_
    rw [h v α hα, map_zsmul, hmμ]
    rfl
  have hxx : e.symm (e x) = x := e.left_inv hx
  have h := (eq_iff_isOrientationPreservingAt_chart hνsign hνgen hμgen (hV e' _ hx') (hemb e' _ hx')
    (fun _ _ => rfl) (ha e' _ hx') (hV e x hx) hQ (hxV e x hx) (by simpa [hmm, hxx] using hx')
    (by simpa [hmm, hxx] using hxV e' _ hx')).1 hdeg
  simpa [hmm, Function.comp_def] using h

/-- **The orientation of the image of a triangulation** under a homeomorphism that preserves an
orientation in singular homology. -/
theorem positiveCharts_congr_of_preservesOn {Sbar F E : Type*} [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) {o : TopManifold.Orientation 2 S} {m : S ≃ₜ S}
    (hm : o.PreservesOn o m univ) : positiveCharts (T.congr m) = positiveCharts T := by
  have := hS.isOfType.connectedSpace
  obtain ⟨_, _, -, -, -, -, ⟨ε⟩⟩ := hS.isOfType
  have := ε.isEmbedding.t1Space
  have := ε.isEmbedding.isInducing.regularSpace
  exact positiveCharts_congr hS T m fun e he e' he' x hx hx' =>
    isOrientationPreservingAt_of_preservesOn (isOrientedAtlas_positiveCharts hS T) hm he he' hx hx'

end FurtherTheorems.PennerBundle

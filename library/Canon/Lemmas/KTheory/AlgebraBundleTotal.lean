/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.KTheory.Basic
import Canon.KTheory.CliffordTwisting

/-!
# The vector bundle underlying a bundle of algebras

A bundle of graded complex algebras, given by an atlas of trivialisations, is a complex vector
bundle: its total space has the final topology for the inverse charts.

## Main definitions

* `KTheory.GradedAlgebraBundle.toVectorBundle`: the vector bundle of the fibres.

## Main results

* `KTheory.GradedAlgebraBundle.continuous_fiberMap`: fibrewise linear maps with continuous matrices
  are continuous.
-/

noncomputable section

open Bundle Topology

namespace KTheory.GradedAlgebraBundle

variable {S : Type} [TopologicalSpace S] (A : GradedAlgebraBundle S)

/-- A family of linear maps of coordinate spaces that is continuous on the basis vectors is jointly
continuous. -/
theorem continuous_linearMap_apply {T : Type} [TopologicalSpace T] {m n : ℕ}
    {M : T → (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)} (h : ∀ v, Continuous fun t => M t v) :
    Continuous fun q : T × (Fin m → ℂ) => M q.1 q.2 := by
  have e : ∀ q : T × (Fin m → ℂ), M q.1 q.2 = ∑ i, q.2 i • M q.1 (Pi.single i 1) := fun q => by
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin m)).sum_repr q.2, map_sum]
    simp
  simp only [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).smul ((h _).comp continuous_fst)

/-- The coordinates of the fibres over the domain of a chart. -/
def coords (c : A.Chart) (s : S) (hs : s ∈ A.dom c) :
    (A.fiber s).carrier ≃ₗ[ℂ] (Fin (Module.finrank ℂ (A.model c).carrier) → ℂ) :=
  haveI := A.finite_model c
  (A.triv c s hs).toLinearEquiv.trans (Module.finBasis ℂ (A.model c).carrier).equivFun

/-- The changes of coordinates are continuous. -/
theorem continuous_coords_change (c c' : A.Chart)
    (v : Fin (Module.finrank ℂ (A.model c).carrier) → ℂ) :
    Continuous fun s : ↥(A.dom c ∩ A.dom c') =>
      A.coords c' s s.2.2 ((A.coords c s s.2.1).symm v) := by
  have := A.finite_model c
  have := A.finite_model c'
  exact continuous_pi fun i => A.continuous_transition c c'
    ((Module.finBasis ℂ (A.model c).carrier).equivFun.symm v)
    ((Module.finBasis ℂ (A.model c').carrier).coord i)

/-- The vector with given coordinates over a point of the domain of a chart. -/
def point (c : A.Chart) (q : A.dom c × (Fin (Module.finrank ℂ (A.model c).carrier) → ℂ)) :
    TotalSpace ℂ fun s => (A.fiber s).carrier :=
  ⟨q.1, (A.coords c q.1 q.1.2).symm q.2⟩

/-- The final topology for the inverse charts. -/
@[instance_reducible]
def totalTopology : TopologicalSpace (TotalSpace ℂ fun s => (A.fiber s).carrier) :=
  ⨆ c, .coinduced (A.point c) inferInstance

section

attribute [local instance] totalTopology

/-- The inverse charts are continuous. -/
theorem continuous_point (c : A.Chart) : Continuous (A.point c) :=
  continuous_iff_coinduced_le.2
    (le_iSup (fun c => TopologicalSpace.coinduced (A.point c) inferInstance) c)

/-- A map out of the total space is continuous if it is so in the charts. -/
theorem continuous_dom_iff {Z : Type*} [TopologicalSpace Z]
    {f : TotalSpace ℂ (fun s => (A.fiber s).carrier) → Z} :
    Continuous f ↔ ∀ c, Continuous (f ∘ A.point c) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

/-- The projection is continuous. -/
theorem continuous_total_proj :
    Continuous fun p : TotalSpace ℂ (fun s => (A.fiber s).carrier) => p.proj :=
  A.continuous_dom_iff.2 fun _ => continuous_subtype_val.comp continuous_fst

/-- The charts are continuous. -/
theorem continuous_chart (c : A.Chart) :
    Continuous fun p : {p : TotalSpace ℂ (fun s => (A.fiber s).carrier) // p.proj ∈ A.dom c} =>
      A.coords c p.1.proj p.2 p.1.snd := by
  refine continuous_def.2 fun V hV => isOpen_induced_iff.2
    ⟨{p | ∃ h : p.proj ∈ A.dom c, A.coords c p.proj h p.snd ∈ V}, ?_, ?_⟩
  · refine isOpen_iSup_iff.2 fun c' => isOpen_coinduced.2 ?_
    let W : Set (A.dom c' × (Fin (Module.finrank ℂ (A.model c').carrier) → ℂ)) :=
      {q | (q.1 : S) ∈ A.dom c}
    have hW : IsOpen W := (A.isOpen_dom c).preimage (continuous_subtype_val.comp continuous_fst)
    let M : ↥(A.dom c' ∩ A.dom c) → (Fin (Module.finrank ℂ (A.model c').carrier) → ℂ) →ₗ[ℂ]
        (Fin (Module.finrank ℂ (A.model c).carrier) → ℂ) := fun s =>
      (A.coords c s s.2.2).toLinearMap ∘ₗ (A.coords c' s s.2.1).symm.toLinearMap
    let g : W → ↥(A.dom c' ∩ A.dom c) × (Fin (Module.finrank ℂ (A.model c').carrier) → ℂ) :=
      fun q => (⟨q.1.1, q.1.1.2, q.2⟩, q.1.2)
    have hg : Continuous g :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
        _).prodMk (continuous_snd.comp continuous_subtype_val)
    have hM : Continuous fun q : W => M (g q).1 (g q).2 :=
      (continuous_linearMap_apply (M := M) (A.continuous_coords_change c' c)).comp hg
    convert hW.isOpenMap_subtype_val _ (hV.preimage hM) using 1
    ext q
    constructor
    · rintro ⟨h, hq⟩
      exact ⟨⟨q, h⟩, hq, rfl⟩
    · rintro ⟨⟨q, h⟩, hq, rfl⟩
      exact ⟨h, hq⟩
  · ext p
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨p.2, h⟩⟩

open Classical in
/-- **The vector bundle underlying a bundle of algebras.** -/
def toVectorBundle : ComplexVectorBundle S where
  E s := (A.fiber s).carrier
  continuous_proj := A.continuous_total_proj
  locallyTrivial x := by
    obtain ⟨c, hx⟩ := A.exists_mem_dom x
    refine ⟨Fin (Module.finrank ℂ (A.model c).carrier) → ℂ, inferInstance, inferInstance,
      inferInstance, A.dom c, fun y => if h : y ∈ A.dom c then (A.coords c y h).toLinearMap else 0,
      fun y => if h : y ∈ A.dom c then (A.coords c y h).symm.toLinearMap else 0, A.isOpen_dom c, hx,
      fun y hy v => by simp [hy], fun y hy w => by simp [hy], ?_, ?_⟩
    · refine continuousOn_iff_continuous_domRestrict.2
        (((A.continuous_total_proj.comp continuous_subtype_val).prodMk
          (A.continuous_chart c)).congr fun p => ?_)
      have hp : p.1.proj ∈ A.dom c := p.2
      simp [Set.domRestrict, hp]
    · have hq : Continuous fun q : ↥(A.dom c ×ˢ (Set.univ :
          Set (Fin (Module.finrank ℂ (A.model c).carrier) → ℂ))) =>
          ((⟨q.1.1, q.2.1⟩ : A.dom c), q.1.2) :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      refine continuousOn_iff_continuous_domRestrict.2
        (((A.continuous_point c).comp hq).congr fun q => ?_)
      have h : q.1.1 ∈ A.dom c := q.2.1
      simp [Set.domRestrict, point, h]

end

/-- The inverse charts of the vector bundle are continuous. -/
theorem continuous_toVectorBundle_point (c : A.Chart) :
    Continuous (Y := TotalSpace ℂ A.toVectorBundle.E) (A.point c) :=
  A.continuous_point c

/-- The charts of the vector bundle are continuous. -/
theorem continuous_toVectorBundle_chart (c : A.Chart) :
    Continuous fun p : {p : TotalSpace ℂ A.toVectorBundle.E // p.proj ∈ A.dom c} =>
      A.coords c p.1.proj p.2 p.1.snd :=
  A.continuous_chart c

/-- **Fibrewise linear maps with continuous matrices are continuous.** -/
theorem continuous_fiberMap {U : Set S}
    (g : ∀ s : U, (A.fiber s).carrier →ₗ[ℂ] (A.fiber s).carrier)
    (hg : ∀ c (a : (A.model c).carrier) (f : (A.model c).carrier →ₗ[ℂ] ℂ),
      Continuous fun s : ↥(U ∩ A.dom c) =>
        f (A.triv c s s.2.2 (g ⟨s, s.2.1⟩ ((A.triv c s s.2.2).symm a)))) :
    Continuous fun p : {p : TotalSpace ℂ A.toVectorBundle.E // p.proj ∈ U} =>
      (⟨p.1.proj, g ⟨_, p.2⟩ p.1.snd⟩ : TotalSpace ℂ A.toVectorBundle.E) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨c, hc⟩ := A.exists_mem_dom y.1.proj
  have := A.finite_model c
  let O : Set {p : TotalSpace ℂ A.toVectorBundle.E // p.proj ∈ U} := {p | p.1.proj ∈ A.dom c}
  have hO : IsOpen O := (A.isOpen_dom c).preimage
    (A.toVectorBundle.continuous_proj.comp continuous_subtype_val)
  let M : ↥(U ∩ A.dom c) → (Fin (Module.finrank ℂ (A.model c).carrier) → ℂ) →ₗ[ℂ]
      (Fin (Module.finrank ℂ (A.model c).carrier) → ℂ) := fun s =>
    (A.coords c s s.2.2).toLinearMap ∘ₗ g ⟨s, s.2.1⟩ ∘ₗ (A.coords c s s.2.2).symm.toLinearMap
  have hM : ∀ v, Continuous fun s => M s v := fun v => continuous_pi fun i =>
    hg c ((Module.finBasis ℂ (A.model c).carrier).equivFun.symm v)
      ((Module.finBasis ℂ (A.model c).carrier).coord i)
  have hproj : Continuous fun p : O => p.1.1.proj :=
    A.toVectorBundle.continuous_proj.comp (continuous_subtype_val.comp continuous_subtype_val)
  let i : O → {p : TotalSpace ℂ A.toVectorBundle.E // p.proj ∈ A.dom c} := fun p => ⟨p.1.1, p.2⟩
  have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hcoord : Continuous fun p : O => A.coords c (i p).1.proj (i p).2 (i p).1.snd :=
    (A.continuous_toVectorBundle_chart c).comp hi
  let k : O → ↥(U ∩ A.dom c) × (Fin (Module.finrank ℂ (A.model c).carrier) → ℂ) := fun p =>
    (⟨p.1.1.proj, p.1.2, p.2⟩, A.coords c p.1.1.proj p.2 p.1.1.snd)
  have hk : Continuous k := (hproj.subtype_mk _).prodMk hcoord
  have h1 : Continuous fun p : O => M (k p).1 (k p).2 := (continuous_linearMap_apply hM).comp hk
  let k' : O → A.dom c × (Fin (Module.finrank ℂ (A.model c).carrier) → ℂ) := fun p =>
    (⟨p.1.1.proj, p.2⟩, M (k p).1 (k p).2)
  have hk' : Continuous k' := (hproj.subtype_mk _).prodMk h1
  have h2 : Continuous (Y := TotalSpace ℂ A.toVectorBundle.E) fun p : O => A.point c (k' p) :=
    (A.continuous_toVectorBundle_point c).comp hk'
  have h3 : ContinuousOn (fun p : {p : TotalSpace ℂ A.toVectorBundle.E // p.proj ∈ U} =>
      (⟨p.1.proj, g ⟨_, p.2⟩ p.1.snd⟩ : TotalSpace ℂ A.toVectorBundle.E)) O :=
    continuousOn_iff_continuous_domRestrict.2 (h2.congr fun p =>
      congrArg (TotalSpace.mk _) (((A.coords c p.1.1.proj p.2).symm_apply_apply _).trans
        (congrArg (g ⟨p.1.1.proj, p.1.2⟩) ((A.coords c p.1.1.proj p.2).symm_apply_apply _))))
  exact h3.continuousAt (hO.mem_nhds hc)

end KTheory.GradedAlgebraBundle

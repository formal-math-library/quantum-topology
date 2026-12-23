/-
Hyperbolic structures with a developing map in the two forms.
-/
import Canon.Bridge.Proofs.Hyperbolic.Developing
import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Lemmas.Hyperbolic.DevelopingPairFamilies

/-!
# Developing maps and holonomies

`Canon.HyperbolicDevelopingPair Δ` is a hyperbolic structure on the orbit space of a group `Δ` of
isometries of hyperbolic 3-space, given by its developing map and its holonomy alone.  The official
`Hyperbolic.DevelopingPair` holds an atlas of charts as well, which need not be maximal.  The
structures of the first kind are the official ones with a maximal atlas, for the same developing
map and the same holonomy, and every official atlas is part of exactly one maximal atlas.

## Main definitions

* `Published2.Links.HyperbolicStructures.developingPairEquiv S`: the correspondence.

## Main statements

* `Published2.Links.HyperbolicStructures.exists_completeStructure`: it covers every group that has a
  structure of the first kind.
* `Published2.Links.HyperbolicStructures.existsUnique_isMaximal`: the maximal atlas.
-/

open Set Topology Filter
open Hyperbolic (UpperHalfSpace CompleteStructure HyperbolicStructure DevelopingPair otherGroup
  otherGroupEquiv isometryGroupEquiv devCharts)

noncomputable section

namespace Published2.Links.HyperbolicStructures

/-- The atlas of a hyperbolic structure is maximal: it contains every chart that differs from each
of its charts, near each common point, by an isometry. -/
def IsMaximal {X : Type*} [TopologicalSpace X] (H : HyperbolicStructure X) : Prop :=
  ∀ φ : OpenPartialHomeomorph X UpperHalfSpace, (∀ ψ ∈ H.atlas, ∀ x ∈ φ.source ∩ ψ.source,
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, φ y = g (ψ y)) → φ ∈ H.atlas

section General

variable {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The developing map of an official developing pair is a local homeomorphism. -/
theorem isLocalHomeomorph_dev (P : DevelopingPair e) : IsLocalHomeomorph P.dev := by
  refine IsLocalHomeomorph.mk _ fun p => ?_
  obtain ⟨c, hp, hc⟩ := P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph p
  obtain ⟨φ, hφ, hpφ⟩ := P.exists_mem_atlas (e.symm (Quotient.mk _ p))
  obtain ⟨g, hg⟩ := P.dev_eventuallyEq φ hφ p hpφ
  obtain ⟨s, hs, hso, hps⟩ := eventually_nhds_iff.1 hg
  have hcq : ∀ q, e.symm (Quotient.mk _ q) = c q := fun q => congrFun hc q
  refine ⟨((c.trans φ).trans g.toHomeomorph.toOpenPartialHomeomorph).restrOpen s hso, ?_, ?_⟩
  · simpa [hp, hps, ← hcq] using hpφ
  · intro q hq
    rw [hs q hq.2, hcq]
    rfl

/-- The charts of an official developing pair are charts that its developing map induces. -/
theorem atlas_subset_devCharts (P : DevelopingPair e) :
    P.atlas ⊆ devCharts (fun p : E => e.symm (Quotient.mk _ p)) P.dev := by
  intro φ hφ p hp
  obtain ⟨g, hg⟩ := P.dev_eventuallyEq φ hφ p hp
  exact ⟨g.symm, hg.mono fun q hq => by rw [hq, IsometryEquiv.symm_apply_apply]⟩

/-- The atlas of an official developing pair is maximal exactly if it consists of all the charts
that the developing map induces. -/
theorem isMaximal_iff (P : DevelopingPair e) :
    IsMaximal P.toHyperbolicStructure ↔
      P.atlas = devCharts (fun p : E => e.symm (Quotient.mk _ p)) P.dev := by
  have hπ := P.isQuotientCoveringMap_proj
  refine ⟨fun h => (atlas_subset_devCharts P).antisymm fun φ hφ => h φ fun ψ hψ x hx => ?_,
    fun h φ hφ => ?_⟩
  · exact DevelopingPair.compatible_devCharts hπ P.dev ψ (atlas_subset_devCharts P hψ) φ hφ x
      hx.symm
  · rw [h] at hφ ⊢
    refine Hyperbolic.mem_devCharts_of_forall hπ.continuous (fun x => ?_) hφ
    rw [← h]
    exact P.exists_mem_atlas x

end General

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- An official developing pair for a complete structure as a structure of the proofs: the
developing map and the holonomy are the same in the coordinates of the second model. -/
def toOther (P : DevelopingPair S.homeomorph) :
    Canon.HyperbolicDevelopingPair (otherGroup S.Γ) where
  developingMap q := UpperHalfSpace.toOther (P.dev (UpperHalfSpace.toOther.symm q))
  holonomy := (isometryGroupEquiv.toMonoidHom.comp P.hol).comp
    (otherGroupEquiv S.Γ).symm.toMonoidHom
  isUniformizingGroup := S.isUniformizingGroup.congr S.otherHomeomorph
  isLocalHomeomorph := (UpperHalfSpace.toOther.toHomeomorph.isLocalHomeomorph.comp
    (isLocalHomeomorph_dev P)).comp UpperHalfSpace.toOther.symm.toHomeomorph.isLocalHomeomorph
  map_smul δ q := by
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    have hγ : otherGroupEquiv S.Γ γ • UpperHalfSpace.toOther p = UpperHalfSpace.toOther (γ • p) :=
      Hyperbolic.otherGroupEquiv_smul γ p
    simp only [hγ, IsometryEquiv.symm_apply_apply, P.dev_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, Hyperbolic.isometryGroupEquiv_apply]

/-- The developing map and the holonomy of an official developing pair are those of the structure of
the proofs that it gives. -/
theorem ofOther_toOther (P : DevelopingPair S.homeomorph) :
    (DevelopingPair.ofOther S (toOther S P)).dev = P.dev ∧
      (DevelopingPair.ofOther S (toOther S P)).hol = P.hol := by
  refine ⟨funext fun p => ?_, MonoidHom.ext fun γ => ?_⟩
  · rw [DevelopingPair.ofOther_dev]
    exact (IsometryEquiv.symm_apply_apply _ _).trans
      (congrArg P.dev (IsometryEquiv.symm_apply_apply _ p))
  · rw [DevelopingPair.ofOther_hol]
    exact (MulEquiv.symm_apply_apply _ _).trans
      (congrArg P.hol ((otherGroupEquiv S.Γ).symm_apply_apply γ))

/-- The official structures with a maximal atlas and a developing map, for a space with a complete
structure `S`, are the structures of the proofs for the group of `S`: the developing map and the
holonomy are the same. -/
def developingPairEquiv :
    {P : DevelopingPair S.homeomorph // IsMaximal P.toHyperbolicStructure} ≃
      Canon.HyperbolicDevelopingPair (otherGroup S.Γ) where
  toFun P := toOther S P.1
  invFun D := ⟨DevelopingPair.ofOther S D, (isMaximal_iff _).2 rfl⟩
  left_inv P := by
    obtain ⟨hdev, hhol⟩ := ofOther_toOther S P.1
    refine Subtype.ext (DevelopingPair.eq_of_atlas_eq_of_dev_eq_of_hol_eq ?_ hdev hhol)
    rw [(isMaximal_iff _).1 P.2, ← hdev]
    rfl
  right_inv D := by
    have hdev : (toOther S (DevelopingPair.ofOther S D)).developingMap = D.developingMap :=
      funext fun q => by simp [toOther]
    have hhol : (toOther S (DevelopingPair.ofOther S D)).holonomy = D.holonomy :=
      MonoidHom.ext fun δ => (isometryGroupEquiv.apply_symm_apply _).trans
        (congrArg D.holonomy ((otherGroupEquiv S.Γ).apply_symm_apply δ))
    cases D
    simp only [toOther] at hdev hhol ⊢
    congr

/-- Every official developing pair is part of exactly one with a maximal atlas, the same developing
map and the same holonomy. -/
theorem existsUnique_isMaximal (P : DevelopingPair S.homeomorph) :
    ∃! Q : DevelopingPair S.homeomorph, IsMaximal Q.toHyperbolicStructure ∧ P.atlas ⊆ Q.atlas ∧
      Q.dev = P.dev ∧ Q.hol = P.hol := by
  obtain ⟨hdev, hhol⟩ := ofOther_toOther S P
  refine ⟨DevelopingPair.ofOther S (toOther S P), ⟨(isMaximal_iff _).2 rfl, ?_, hdev, hhol⟩, ?_⟩
  · exact (atlas_subset_devCharts P).trans_eq (congrArg _ hdev.symm)
  · rintro Q ⟨hQ, -, hQd, hQh⟩
    refine DevelopingPair.eq_of_atlas_eq_of_dev_eq_of_hol_eq ?_ (hQd.trans hdev.symm)
      (hQh.trans hhol.symm)
    rw [(isMaximal_iff _).1 hQ, hQd, ← hdev]
    rfl

/-- A group of isometries that has a structure of the proofs is the group of a complete structure on
its orbit space, so that the correspondence covers all structures of the proofs. -/
theorem exists_completeStructure
    {Δ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}
    (D : Canon.HyperbolicDevelopingPair Δ) :
    ∃ S : CompleteStructure (MulAction.orbitRel.Quotient Δ Canon.UpperHalfSpace3),
      otherGroup S.Γ = Δ :=
  CompleteStructure.exists_otherGroup_eq D.isUniformizingGroup

end Published2.Links.HyperbolicStructures

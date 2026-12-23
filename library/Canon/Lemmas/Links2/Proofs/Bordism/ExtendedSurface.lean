import Canon.Lemmas.Links2.Proofs.Bordism.InteriorCupForm
import Canon.Lemmas.Links2.Proofs.Bordism.SupportedClasses
import Canon.Lemmas.Links2.Proofs.SingularHomology.ClopenPart
import Canon.Lemmas.LinearAlgebra.LagrangianTransport
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorPart
import Canon.Published2.ExtendedCorner.Surface

/-!
# Extended surfaces with boundary

A surface between closed oriented 1-manifolds with a Lagrangian subspace is
`Published2.ExtendedSurfaceBordism` officially.  The proofs only use the surfaces where every
component has a Lagrangian subspace of its own, `Canon.SignatureBordism`: they ask in addition that
the subspace splits over every decomposition of the surface into two unions of components.  So their
type is in bijection with the official extended surfaces that are componentwise, and on a surface
with several components there may be further official ones.

## Main results

* `Published2.Links.Bordism.isLagrangian_officialSubspace_iff`: the same subspaces are Lagrangian.
* `Published2.Links.Bordism.isComponentwise_officialSubspace_iff`: the condition that the proofs add
  says that the extended surface is componentwise.
* `Published2.Links.Bordism.extendedSurfaceEquiv`: the bijection.  It keeps the surface and, by
  `Published2.Links.Bordism.map_lagrangian_extendedSurfaceEquiv`, the Lagrangian subspace.
-/

open AlgebraicTopology Set
open BordismB.ClosedOrientedManifold (ofOther)

noncomputable section

namespace Published2.Links.Bordism

variable {X Y : Canon.ClosedOrientedManifold 1}

/-- A surface has discrete components. -/
theorem discreteTopology_connectedComponents (W : Canon.Bordism X Y) :
    DiscreteTopology (ConnectedComponents W.carrier) := by
  have : LocallyConnectedSpace W.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) (official W).carrier
  infer_instance

/-- Unions of components are open and closed. -/
theorem isClopen_preimage_mk (W : Canon.Bordism X Y) (F : Set (ConnectedComponents W.carrier)) :
    IsClopen (ConnectedComponents.mk ⁻¹' F) :=
  have := discreteTopology_connectedComponents W
  (isClopen_discrete F).preimage ConnectedComponents.continuous_coe

/-- The part of a class over the empty set is zero. -/
theorem clopenPart_of_forall_notMem {Z : Type} [TopologicalSpace Z] {s : Set Z} (hs : IsClopen s)
    (h : ∀ x, x ∉ s) (u : Canon.RealFirstCohomology Z) : Canon.clopenPart hs u = 0 :=
  AddMonoidHom.ext fun z =>
    (congrArg u (ClopenPart.homologyPart_eq_zero hs h z)).trans (map_zero u)

section Components

variable (A : Canon.SignatureBordism X Y)

/-- A class of the Lagrangian that lives on finitely many components is a sum of classes of the
Lagrangian that live on one component each. -/
theorem mem_iSup_of_mem_supportedClasses (F : Finset (ConnectedComponents A.bordism.carrier)) :
    ∀ u ∈ A.lagrangian, u ∈ A.bordism.supportedClasses (ConnectedComponents.mk ⁻¹' F) →
      u ∈ ⨆ c : ConnectedComponents A.bordism.carrier,
        A.lagrangian ⊓ A.bordism.supportedClasses (ConnectedComponents.mk ⁻¹' {c}) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro u _ hu
    have hc := isClopen_preimage_mk A.bordism (∅ : Finset (ConnectedComponents A.bordism.carrier))
    have h0 := clopenPart_of_forall_notMem hc (fun x hx => Finset.notMem_empty _ hx) u.1
    have h1 : Canon.clopenPart hc.compl u.1 = 0 := Canon.clopenPart_eq_zero hc.compl hu
    have h := Canon.clopenPart_add_clopenPart_compl hc u.1
    rw [h0, h1, add_zero] at h
    rw [show u = 0 from Subtype.ext h.symm]
    exact zero_mem _
  | insert c F hc ih =>
    intro u hu hu'
    have hF := isClopen_preimage_mk A.bordism F
    have hcF := isClopen_preimage_mk A.bordism (insert c F : Finset _)
    have h1 := isClopen_preimage_mk A.bordism {c}
    have hsum : u = A.bordism.interiorPart h1 u + A.bordism.interiorPart h1.compl u :=
      Subtype.ext (Canon.clopenPart_add_clopenPart_compl h1 u.1).symm
    rw [hsum]
    refine add_mem (Submodule.mem_iSup_of_mem c ⟨A.interiorPart_mem h1 u hu, ?_⟩)
      (ih _ (A.interiorPart_mem h1.compl u hu) ?_)
    · rw [SetLike.mem_coe, Canon.Bordism.supportedClasses_eq_range h1]
      exact LinearMap.mem_range_self _ _
    · rw [Canon.Bordism.supportedClasses_eq_range hcF,
        (Canon.Bordism.isPart_interiorPart hcF).mem_range] at hu'
      refine Canon.Bordism.supportedClasses_mono (h1.compl.inter hcF) hF ?_ ?_
      · rintro x ⟨hx, hx'⟩
        exact (Finset.mem_insert.1 hx').resolve_left hx
      · rw [Canon.Bordism.supportedClasses_eq_range (h1.compl.inter hcF), ← hu',
          Canon.Bordism.interiorPart_interiorPart]
        exact LinearMap.mem_range_self _ _

/-- A Lagrangian subspace splits over every decomposition into two unions of components exactly when
it is the sum of its parts for the single components. -/
theorem le_split_iff {W : Canon.Bordism X Y} {L : Submodule ℝ W.interiorCohomology}
    (hL : Canon.IsLagrangian (V := W.interiorCohomology) W.interiorCupForm L) :
    (∀ s, IsClopen s → L ≤ (L ⊓ W.supportedClasses s) ⊔ (L ⊓ W.supportedClasses sᶜ)) ↔
      L = ⨆ c : ConnectedComponents W.carrier,
        L ⊓ W.supportedClasses (ConnectedComponents.mk ⁻¹' {c}) := by
  constructor
  · intro h
    refine le_antisymm (fun u hu => ?_) (iSup_le fun c => inf_le_left)
    have := discreteTopology_connectedComponents W
    have : Finite (ConnectedComponents W.carrier) := finite_of_compact_of_discrete
    have := Fintype.ofFinite (ConnectedComponents W.carrier)
    have hs := isClopen_preimage_mk W (Finset.univ : Finset (ConnectedComponents W.carrier))
    refine mem_iSup_of_mem_supportedClasses ⟨W, L, hL, h⟩ Finset.univ u hu ?_
    rw [Canon.Bordism.supportedClasses_eq_range hs,
      (Canon.Bordism.isPart_interiorPart hs).mem_range]
    have h' := Canon.clopenPart_add_clopenPart_compl hs u.1
    rw [clopenPart_of_forall_notMem hs.compl (fun x hx => hx (Finset.mem_univ _)), add_zero] at h'
    exact Subtype.ext h'
  · intro h s hs
    nth_rewrite 1 [h]
    refine iSup_le fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hc := isClopen_preimage_mk W {(x : ConnectedComponents W.carrier)}
    by_cases hx : x ∈ s
    · refine le_sup_of_le_left (inf_le_inf_left _ (Canon.Bordism.supportedClasses_mono hc hs ?_))
      rw [connectedComponents_preimage_singleton]
      exact hs.connectedComponent_subset hx
    · refine le_sup_of_le_right (inf_le_inf_left _
        (Canon.Bordism.supportedClasses_mono hc hs.compl ?_))
      rw [connectedComponents_preimage_singleton]
      exact hs.compl.connectedComponent_subset hx

end Components

section Transport

variable (W : Canon.Bordism X Y)

/-- A subspace of the classes of the proofs that vanish on the boundary, as a subspace of the
official first real cohomology. -/
def officialSubspace (L : Submodule ℝ W.interiorCohomology) :
    Submodule ℝ (singularCohomologyB ℝ (official W).carrier ℝ 1) :=
  (L.map (interiorCohomologyEquiv W).symm.toLinearMap).map
    (Published2.Bordism.interiorCohomology (official W) 1).subtype

variable {W}

/-- The natural isomorphism of first real cohomology carries the official subspace back. -/
theorem map_officialSubspace (L : Submodule ℝ W.interiorCohomology) :
    (officialSubspace W L).map (otherRealCohomologyEquiv W.carrier).toLinearMap =
      L.map W.interiorCohomology.subtype := by
  have h (u : W.interiorCohomology) :=
    congrArg Subtype.val ((interiorCohomologyEquiv W).apply_symm_apply u)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    exact ⟨u, hu, (h u).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, h u⟩

/-- **Lagrangian subspaces agree.**  A subspace of the classes that vanish on the boundary makes the
surface an official extended surface exactly when it is its own orthogonal. -/
theorem isLagrangian_officialSubspace_iff (L : Submodule ℝ W.interiorCohomology) :
    (officialSubspace W L ≤ Published2.Bordism.interiorCohomology (official W) 1 ∧
      (Published2.Bordism.interiorCupForm (official W)).IsLagrangianB
        ((officialSubspace W L).submoduleOf _)) ↔
      Canon.IsLagrangian (V := W.interiorCohomology) W.interiorCupForm L := by
  have hle : officialSubspace W L ≤ Published2.Bordism.interiorCohomology (official W) 1 := by
    rintro _ ⟨a, -, rfl⟩
    exact a.2
  refine (and_iff_right hle).trans ?_
  rw [Submodule.submoduleOf, officialSubspace, Submodule.comap_map_eq_of_injective
    (Submodule.injective_subtype _)]
  refine (LinearMap.BilinForm.isLagrangianB_map_equiv_iff (interiorCohomologyEquiv W).symm
    (β := -W.interiorCupForm) (fun a b => ?_) L).trans ?_
  · rw [interiorCupForm_official, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  · refine Iff.trans ?_ (LinearMap.BilinForm.IsAlt.isLagrangian_iff_orthogonal_eq
      (V := W.interiorCohomology) (L := L) W.interiorCupForm_isAlt)
    simp [LinearMap.BilinForm.IsLagrangianB]

/-- **The condition of the proofs.**  A Lagrangian subspace splits over every decomposition of the
surface into two unions of components exactly when the official extended surface is
componentwise. -/
theorem isComponentwise_officialSubspace_iff {L : Submodule ℝ W.interiorCohomology}
    (hL : Canon.IsLagrangian (V := W.interiorCohomology) W.interiorCupForm L) :
    ExtendedSurfaceBordism.IsComponentwise ⟨official W, officialSubspace W L,
        (isLagrangian_officialSubspace_iff L).2 hL⟩ ↔
      ∀ s, IsClopen s → L ≤ (L ⊓ W.supportedClasses s) ⊔ (L ⊓ W.supportedClasses sᶜ) := by
  refine Iff.trans ?_ (le_split_iff hL).symm
  have hinj := Submodule.map_injective_of_injective (otherRealCohomologyEquiv W.carrier).injective
  refine Iff.trans (hinj.eq_iff (a := officialSubspace W L)).symm ?_
  refine Iff.trans (Eq.congr (map_officialSubspace L) ?_)
    (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff
  refine (Submodule.map_iSup _ _).trans
    (Eq.trans (iSup_congr fun c => ?_) (Submodule.map_iSup _ _).symm)
  rw [Submodule.map_inf _ (Submodule.injective_subtype _)]
  refine (Submodule.map_inf _ (otherRealCohomologyEquiv W.carrier).injective).trans ?_
  exact congrArg₂ (· ⊓ ·) (map_officialSubspace L) (map_supportedClasses W _)

/-- Every subspace of official classes that vanish on the boundary is one of the proofs. -/
theorem exists_officialSubspace_eq
    {L : Submodule ℝ (singularCohomologyB ℝ (official W).carrier ℝ 1)}
    (hL : L ≤ Published2.Bordism.interiorCohomology (official W) 1) :
    ∃ L', officialSubspace W L' = L := by
  refine ⟨(L.submoduleOf (Published2.Bordism.interiorCohomology (official W) 1)).map
    (interiorCohomologyEquiv W).toLinearMap, ?_⟩
  refine (congrArg (Submodule.map _) ?_).trans (Submodule.map_comap_subtype _ _ |>.trans
    (inf_eq_right.2 hL))
  refine le_antisymm ?_ fun u hu => ?_
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ((interiorCohomologyEquiv W).symm_apply_apply u).symm ▸ hu
  · exact ⟨_, ⟨u, hu, rfl⟩, (interiorCohomologyEquiv W).symm_apply_apply u⟩

variable (W) in
/-- Different subspaces of the proofs give different official subspaces. -/
theorem officialSubspace_injective : Function.Injective (officialSubspace W) :=
  (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).comp
    (Submodule.map_injective_of_injective (interiorCohomologyEquiv W).symm.injective)

end Transport

variable (X Y) in
/-- **Extended surfaces with boundary.**  The surfaces of the proofs with a componentwise Lagrangian
subspace are in bijection with the official ones that are componentwise. -/
def extendedSurfaceEquiv : Canon.SignatureBordism X Y ≃
    {S : ExtendedSurfaceBordism (ofOther X) (ofOther Y) // S.IsComponentwise} :=
  Equiv.ofBijective
    (fun A => ⟨_, (isComponentwise_officialSubspace_iff A.isLagrangian).2 A.le_split⟩) <| by
    constructor
    · rintro ⟨W, L, h₁, h₂⟩ ⟨W', L', h₁', h₂'⟩ h
      have h := congrArg Subtype.val h
      obtain rfl := officialEquiv.injective (congrArg ExtendedSurfaceBordism.surface h)
      obtain rfl := officialSubspace_injective W (eq_of_heq (ExtendedSurfaceBordism.mk.inj h).2)
      rfl
    · rintro ⟨⟨S, L, hL⟩, h⟩
      obtain ⟨W, rfl⟩ := officialEquiv.surjective S
      obtain ⟨L, rfl⟩ := exists_officialSubspace_eq hL.1
      have hL' := (isLagrangian_officialSubspace_iff L).1 hL
      exact ⟨⟨W, L, hL', (isComponentwise_officialSubspace_iff hL').1 h⟩, rfl⟩

/-- The bijection keeps the surface. -/
theorem extendedSurfaceEquiv_surface (A : Canon.SignatureBordism X Y) :
    (extendedSurfaceEquiv X Y A).1.surface = official A.bordism :=
  rfl

/-- The bijection keeps the Lagrangian subspace, along the natural isomorphism of the two first real
cohomologies. -/
theorem map_lagrangian_extendedSurfaceEquiv (A : Canon.SignatureBordism X Y) :
    (extendedSurfaceEquiv X Y A).1.lagrangian.map
        (otherRealCohomologyEquiv A.bordism.carrier).toLinearMap =
      A.lagrangian.map A.bordism.interiorCohomology.subtype :=
  map_officialSubspace A.lagrangian

end Published2.Links.Bordism

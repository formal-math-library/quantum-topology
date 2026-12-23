/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Checks.Surface.Proofs.MarkedIsotopy
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Families

/-!
# Isotopies of closed surfaces with marked points

A diffeomorphism of a closed oriented surface that is homotopic to the identity relative to finitely
many points, through maps that keep their complement, is smoothly isotopic to the identity relative
to the points.  So isotopic X-homeomorphisms of surfaces are the two ends of a smooth cylinder.

## Main results

* `HQFT.exists_move_of_homotopy`: the smooth isotopy.
* `HQFT.XManifold.XHomeomorph.Isotopic.exists_cylinder`: the cylinder.
-/

open Set Function Topology TopologicalSpace StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace HQFT

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {o : Manifold.Orientation (𝓡 2) M} {P : Set M} {f : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M}

/-- A diffeomorphism that is homotopic to the identity relative to marked points is isotopic to it
on each component. -/
theorem exists_move_component (hP : P.Finite) (hf : o.Preserves o f)
    (G : (ContinuousMap.id M).HomotopyRel ⟨f, f.continuous⟩ P) (hG : ∀ t, ∀ x ∉ P, G (t, x) ∉ P)
    (x : M) : ∃ F : Move (𝓡 2) ℝ M, (∀ y ∈ connectedComponent x, F.toFun (0, y) = y ∧
      F.toFun (1, y) = f y) ∧ (∀ t, ∀ y ∈ P, F.toFun (t, y) ∈ P) ∧
        ∀ t, ∀ y ∉ connectedComponent x, F.toFun (t, y) = y := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  let C : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hmem (t : unitInterval) (y : M) : connectedComponent y = connectedComponent (G (t, y)) :=
    connectedComponent_eq ((isPreconnected_range (f := fun s : unitInterval => G (s, y))
      (by fun_prop)).subset_connectedComponent ⟨0, G.apply_zero y⟩ ⟨t, rfl⟩)
  have hiff {y z : M} (h : connectedComponent y = connectedComponent z) : y ∈ C ↔ z ∈ C := by
    change y ∈ connectedComponent x ↔ z ∈ connectedComponent x
    rw [← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem, h]
  have hfC (y : M) : f y ∈ C ↔ y ∈ C := (hiff ((hmem 1 y).trans (by rw [G.apply_one]; rfl))).symm
  have himg : f '' C = C := Subset.antisymm (image_subset_iff.2 fun y => (hfC y).2) fun y hy =>
    ⟨f.symm y, (hfC _).1 (by rwa [f.apply_symm_apply]), f.apply_symm_apply y⟩
  obtain ⟨k, hk⟩ := Manifold.exists_diffeomorph_opens (I := 𝓡 2) (J := 𝓡 2) (n := ∞) (j := f)
    (V := C) (U := C) (fun y _ => f.isLocalDiffeomorph y) f.injective.injOn himg
  obtain ⟨g, hg⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent o x
  have hfP (y : M) (hy : y ∈ P) : f y = y := (G.fst_eq_snd hy).symm
  have hkC : k.toHomeomorph ∈ Surface.diffeoGroup (o.restrictOpens C) (Subtype.val ⁻¹' P) := by
    refine ⟨⟨⟨k.contMDiff, k.symm.contMDiff, ?_⟩, ?_⟩, ?_⟩
    · exact Manifold.Orientation.preserves_restrictOpens_of_comp hk
        (fun v => k.mdifferentiable (by simp) v) (fun v _ => f.mdifferentiable (by simp) v)
        fun v _ => hf v
    · intro y hy
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    · exact (image_congr fun y hy => Subtype.ext ((hk y).trans (hfP y hy))).trans (image_id _)
  obtain ⟨F, hF, hFs, hF0, hF1⟩ :=
    (Checks.MarkedIsotopy.smoothIsotopicThrough_one_of_closed_of_marked (I := 𝓡 2) (S := C) hg
      (hP.preimage Subtype.val_injective.injOn) hkC
      ⟨⟨⟨fun q => ⟨G (q.1, q.2), (hiff (hmem q.1 q.2)).1 q.2.2⟩, by fun_prop⟩,
        fun y => Subtype.ext (G.apply_zero _),
        fun y => Subtype.ext ((G.apply_one _).trans (hk y).symm)⟩,
        fun t y hy => Subtype.ext (G.eq_fst t hy)⟩ fun t y hy => hG t y hy).symm
  let θ (t : ℝ) : C ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ C :=
    ⟨(F t).toEquiv, (hF t).1.1.1, (hF t).1.1.2.1⟩
  have := hg.compactSpace
  let N : Move (𝓡 2) ℝ C :=
    { toFun := fun q => F q.1 q.2
      invFun := fun q => (F q.1).symm q.2
      contMDiff_toFun := hFs
      contMDiff_invFun := fun q => Manifold.contMDiffAt_symm_family (θ := θ) hFs
        BoundarylessManifold.isInteriorPoint
      left_inv := fun t => (F t).symm_apply_apply
      right_inv := fun t => (F t).apply_symm_apply
      exists_support := ⟨univ, isCompact_univ, fun _ y hy => (hy (mem_univ y)).elim⟩ }
  obtain ⟨K, hK, hK', -⟩ := Move.exists_implant (I := 𝓡 2) Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val C) N
  have hout (t : ℝ) (y : M) (hy : y ∉ C) : K.toFun (t, y) = y :=
    hK' t y (by simpa using hy)
  refine ⟨K, fun y hy => ⟨?_, ?_⟩, fun t y hy => ?_, hout⟩
  · exact (hK 0 ⟨y, hy⟩).trans (congrArg (fun h : C ≃ₜ C => (h ⟨y, hy⟩ : M)) hF0)
  · exact (hK 1 ⟨y, hy⟩).trans
      ((congrArg (fun h : C ≃ₜ C => (h ⟨y, hy⟩ : M)) hF1).trans (hk ⟨y, hy⟩))
  · by_cases h : y ∈ C
    · exact (hK t ⟨y, h⟩).symm ▸ (hF t).2.subset ⟨⟨y, h⟩, hy, rfl⟩
    · rwa [hout t y h]

/-- **A smooth isotopy from a homotopy.**  A diffeomorphism of a closed surface that is homotopic to
the identity relative to finitely many points is smoothly isotopic to it relative to them, if the
homotopy keeps the complement of the points. -/
theorem exists_move_of_homotopy (hP : P.Finite) (hf : o.Preserves o f)
    (G : (ContinuousMap.id M).HomotopyRel ⟨f, f.continuous⟩ P)
    (hG : ∀ t, ∀ x ∉ P, G (t, x) ∉ P) :
    ∃ F : Move (𝓡 2) ℝ M, (∀ y, F.toFun (0, y) = y) ∧ (∀ y, F.toFun (1, y) = f y) ∧
      ∀ t, ∀ y ∈ P, F.toFun (t, y) = y := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have : Finite (ConnectedComponents M) := inferInstance
  let r (c : ConnectedComponents M) : M := c.exists_rep.choose
  have hr (c : ConnectedComponents M) : ConnectedComponents.mk (r c) = c := c.exists_rep.choose_spec
  choose K hK hKP hKo using fun c => exists_move_component hP hf G hG (r c)
  obtain ⟨F, hF, -⟩ := StatementNotions.OpenModuli.exists_move_of_disjoint
    (R := fun c => connectedComponent (r c)) (fun c d h => connectedComponent_disjoint fun e =>
      h (by rw [← hr c, ← hr d, ConnectedComponents.coe_eq_coe.2 e])) K hKo
  have hmem (y : M) : y ∈ connectedComponent (r y) := ConnectedComponents.coe_eq_coe'.1 (hr y).symm
  have h0 (y : M) : F.toFun (0, y) = y := (hF _ 0 y (hmem y)).trans (hK _ y (hmem y)).1
  refine ⟨F, h0, fun y => (hF _ 1 y (hmem y)).trans (hK _ y (hmem y)).2, fun t y hy => ?_⟩
  exact (isPreconnected_univ.constant_of_mapsTo hP.isDiscrete (f := fun s => F.toFun (s, y))
    (F.contMDiff_toFun.continuous.comp (by fun_prop)).continuousOn
    (fun s _ => (congrArg (· ∈ P) (hF _ s y (hmem y))).mpr (hKP _ s y hy)) (mem_univ t)
    (mem_univ 0)).trans (h0 y)

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- A closed manifold has finitely many base points. -/
theorem PointedClosedManifold.finite_basepoints {n : ℕ} (N : PointedClosedManifold n) :
    N.basepoints.Finite := by
  have : LocallyConnectedSpace N.M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) N.M
  have : Finite N.basepoints := Finite.of_injective
    (fun p : N.basepoints => ConnectedComponents.mk (p : N.M)) fun p q h => Subtype.ext
      ((N.existsUnique_basepoint p).unique ⟨p.2, mem_connectedComponent⟩
        ⟨q.2, ConnectedComponents.coe_eq_coe'.1 h.symm⟩)
  exact toFinite _

/-- **The cylinder of an isotopy.**  Isotopic X-homeomorphisms of surfaces are the two ends of a
product structure on the cylinder. -/
theorem XManifold.XHomeomorph.Isotopic.exists_cylinder {M N : XManifold.{0} X x 2}
    {f g : M.XHomeomorph N} (h : f.Isotopic g) :
    ∃ C : M.Cylinder N.cylinderCobordism, C.base₀ = f ∧ C.base₁ = g := by
  obtain ⟨F, hF, h0, h1, hs⟩ := h
  let k : M.XHomeomorph M := g.trans f.symm
  have hmem (m : M.M) (t : Icc (0 : ℝ) 1) : F (m, t) ∈ N.basepoints ↔ m ∈ M.basepoints := by
    obtain ⟨e, he⟩ := hs t
    rw [← he, ← e.image_basepoints]
    exact e.toDiffeomorph.injective.mem_set_image
  have hconst (m : M.M) (hm : m ∈ M.basepoints) (t : Icc (0 : ℝ) 1) :
      F (m, t) = f.toDiffeomorph m :=
    (isPreconnected_univ.constant_of_mapsTo N.finite_basepoints.isDiscrete
      (f := fun t => F (m, t)) (by fun_prop) (fun t _ => (hmem m t).2 hm) (mem_univ t)
      (mem_univ 0)).trans (h0 m)
  obtain ⟨K, hK0, hK1, hK⟩ := exists_move_of_homotopy (f := k.toDiffeomorph)
    (o := M.orientation.toOrientation) M.finite_basepoints
    (fun m => (ManifoldOrientation.preservesAt_toOrientation_iff _ _ m).2 (k.isPreserving m))
    ⟨⟨⟨fun q => f.toDiffeomorph.symm (F (q.2, q.1)), by fun_prop⟩,
      fun m => (congrArg _ (h0 m)).trans (f.toDiffeomorph.symm_apply_apply m),
      fun m => congrArg _ (h1 m)⟩,
      fun t m hm => (congrArg _ (hconst m hm t)).trans (f.toDiffeomorph.symm_apply_apply m)⟩
    fun t m hm h => hm ((hmem m t).1
      (f.image_basepoints ▸ ⟨_, h, f.toDiffeomorph.apply_symm_apply _⟩))
  have hc : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtypeVal_Icc
  let e : (M.M × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), (𝓡 2).prod (𝓡∂ 1)⟯ (N.M × Icc (0 : ℝ) 1) :=
    { toFun := fun q => (f.toDiffeomorph (K.toFun (q.2, q.1)), q.2)
      invFun := fun q => (K.invFun (q.2, f.toDiffeomorph.symm q.1), q.2)
      left_inv := fun q => by simp [K.left_inv]
      right_inv := fun q => by simp [K.right_inv]
      contMDiff_toFun := (f.toDiffeomorph.contMDiff.comp (K.contMDiff_toFun.comp
        ((hc.comp contMDiff_snd).prodMk contMDiff_fst))).prodMk contMDiff_snd
      contMDiff_invFun := (K.contMDiff_invFun.comp ((hc.comp contMDiff_snd).prodMk
        (f.toDiffeomorph.symm.contMDiff.comp contMDiff_fst))).prodMk contMDiff_snd }
  refine ⟨⟨e.trans N.cylinderData.toDiffeomorph, f, g, fun m => ?_, fun m => ?_, fun p hp t => ?_⟩,
    rfl, rfl⟩
  · exact congrArg (fun m => N.slice ⊥ (f.toDiffeomorph m)) (hK0 m)
  · exact congrArg (N.slice ⊤) ((congrArg f.toDiffeomorph (hK1 m)).trans
      (f.toDiffeomorph.apply_symm_apply _))
  · exact (congrArg (fun m => N.charMap (f.toDiffeomorph m)) (hK t p hp)).trans
      (N.charMap_basepoint _ (f.image_basepoints ▸ mem_image_of_mem _ hp))

end HQFT

end

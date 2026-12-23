/-
The operators of links in a cylinder and the mapping cylinders in a theory with framed links.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.Bordism.SignatureCollarShrink
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.Skein.ComponentCountUnion

/-!
# Links in a cylinder are moved by the mapping cylinders

Let `Z` be a theory with framed links and let `f` be an orientation-preserving diffeomorphism of
closed oriented surfaces.  A framed link `L` in the cylinder over the first surface has an
operator on its state space, and so has the image `L'` of `L` under `id × f` on the state space of
the second.  The map of the mapping cylinder of `f`, with any weight, carries the one operator to
the other.

Both composites are the map of one extended bordism with a link in it, the cylinder over the
first surface with its outgoing end read through `f`.

## Main results

* `FurtherNotions.CylinderAction.exists_isGluing_cylinder_keep`: a cylinder is glued in front of a
  bordism so that a subset away from the incoming end stays where it is.
* `FurtherNotions.CylinderAction.linkMap_comp_map_mappingCylinder`: the mapping cylinder of `f`
  carries the operator of `L` to the operator of `L'`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Manifold Set

noncomputable section

namespace FurtherNotions.CylinderAction

/-- A closed set which misses the end of a compact collar misses the collar up to some height. -/
theorem exists_forall_collar_notMem {F W : Type*} [TopologicalSpace F] [CompactSpace F]
    [TopologicalSpace W] {c : EuclideanHalfSpace 1 × F → W} (hc : Continuous c) {L : Set W}
    (hL : IsClosed L) (h0 : ∀ y, c (halfLineMk 0, y) ∉ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × F, halfLineCoord q.1 < ε → c q ∉ L := by
  obtain ⟨U, V, hU, -, h0U, hV, hUV⟩ := generalized_tube_lemma (s := {halfLineMk 0})
    isCompact_singleton (t := (univ : Set F)) isCompact_univ (hL.isOpen_compl.preimage hc) (by
      rintro ⟨a, y⟩ ⟨ha, -⟩
      obtain rfl : a = halfLineMk 0 := ha
      exact h0 y)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage continuous_halfLineMk) 0 (h0U rfl)
  refine ⟨ε, hε, fun q hq => hUV ⟨?_, hV (mem_univ _)⟩⟩
  rw [← halfLineMk_coord q.1]
  exact hball (by simpa [Real.dist_eq, abs_of_nonneg (halfLineCoord_nonneg _)] using hq)

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A cylinder can be glued in front of a bordism so that the bordism is the gluing and a given
subset away from its incoming end stays where it is. -/
theorem exists_isGluing_cylinder_keep (W : BordismB M N) {L : Set W.carrier}
    (hL : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, halfLineCoord q.1 < ε →
      W.inCollar q ∉ L) :
    ∃ (j₁ : (cylinder M).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
      IsGluing (cylinder M) W W j₁ j₂ ∧ j₂ '' L = L := by
  obtain ⟨ε, hε, hc⟩ := hL
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id one_pos
  have hg := isGluing_cylinder_left (W.shrinkInCollar hε) (cylinder M) (cylinderDiffeomorph M)
    (fun _ => rfl) (fun _ => rfl) hβ Φ hmono hΦ0 fun t ht => hΦR t (by linarith)
  have hsame : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < δ →
      (W.shrinkInCollar hε).inCollar p = W.inCollar p :=
    ⟨ε / 4, by linarith, fun p hp => shrunkCollar_of_lt hε hp⟩
  refine ⟨_, _, (hg.of_equiv_source (W₂' := W) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) hsame
    ⟨1, one_pos, fun _ _ => rfl⟩).of_equiv_target (X' := W) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) hsame ⟨1, one_pos, fun _ _ => rfl⟩, ?_⟩
  refine (image_congr fun w hw => ?_).trans (image_id L)
  refine collarTwist_of_notMem_range (fun ⟨q, hq⟩ => ?_) Φ
  exact hc (halfLineMap (SmoothReparam.shrink ε) q.1, q.2)
    (halfLineCoord_halfLineMap_shrink_lt hε q.1) (hq ▸ hw)

/-- A framed link in a bordism stays away from the incoming end. -/
theorem exists_forall_inCollar_notMem {W : BordismB M N}
    (L : Skein.FramedLink (𝓡∂ (m + 1)) W.carrier) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, halfLineCoord q.1 < ε →
      W.inCollar q ∉ (L : Set W.carrier) := by
  have := L.t2Space
  obtain ⟨n, C, -, hC, -, hLC, -⟩ := L.exists_pieces
  refine exists_forall_collar_notMem W.isLocalDiffeomorph_inCollar.contMDiff.continuous
    (hLC ▸ (isCompact_iUnion hC).isClosed) fun y hy => ?_
  have hb : W.inCollar (halfLineMk 0, y) ∈ (𝓡∂ (m + 1)).boundary W.carrier :=
    W.boundary_eq ▸ Or.inl ⟨_, by simp [halfLineMk], rfl⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (Skein.FramedLink.isInteriorPoint_of_mem hy) hb

/-- A framed link in a bordism stays away from the outgoing end. -/
theorem exists_forall_outCollar_notMem {W : BordismB M N}
    (L : Skein.FramedLink (𝓡∂ (m + 1)) W.carrier) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × N.carrier, halfLineCoord q.1 < ε →
      W.outCollar q ∉ (L : Set W.carrier) := by
  have := L.t2Space
  obtain ⟨n, C, -, hC, -, hLC, -⟩ := L.exists_pieces
  refine exists_forall_collar_notMem W.isLocalDiffeomorph_outCollar.contMDiff.continuous
    (hLC ▸ (isCompact_iUnion hC).isClosed) fun y hy => ?_
  have hb : W.outCollar (halfLineMk 0, y) ∈ (𝓡∂ (m + 1)).boundary W.carrier :=
    W.boundary_eq ▸ Or.inr ⟨_, by simp [halfLineMk], rfl⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (Skein.FramedLink.isInteriorPoint_of_mem hy) hb

section CylinderMap

variable (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)

/-- The diffeomorphism `id × f` of the cylinders. -/
def cylinderMap : (cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (cylinder N).carrier :=
  (cylinderDiffeomorph M).trans
    (((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr f).trans (cylinderDiffeomorph N).symm)

/-- The map `id × f` moves the incoming collar by `f`. -/
theorem cylinderMap_inCollar (q : EuclideanHalfSpace 1 × M.carrier) :
    cylinderMap f ((cylinder M).inCollar q) = (cylinder N).inCollar (q.1, f q.2) :=
  rfl

/-- The map `id × f` moves the outgoing collar by `f`. -/
theorem cylinderMap_outCollar (q : EuclideanHalfSpace 1 × M.carrier) :
    cylinderMap f ((cylinder M).outCollar q) = (cylinder N).outCollar (q.1, f q.2) :=
  rfl

/-- The map `id × f` preserves orientation if `f` does. -/
theorem preserves_cylinderMap (hf : M.orientation.Preserves N.orientation f) :
    (cylinder M).orientation.Preserves (cylinder N).orientation (cylinderMap f) :=
  (preserves_cylinderDiffeomorph M).diffeomorph_trans (g := ((Diffeomorph.refl (𝓡∂ 1)
    (Icc (0 : ℝ) 1) ∞).prodCongr f).trans (cylinderDiffeomorph N).symm)
    (((Manifold.Orientation.Preserves.id (Manifold.Orientation.icc 0 1)).prodMap hf
      mdifferentiable_id (f.mdifferentiable (by simp))).diffeomorph_trans
        (f := (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr f)
        (preserves_cylinderDiffeomorph_symm N))

end CylinderMap

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-- **The mapping cylinders move the links.**  In a theory with framed links, the map of the
mapping cylinder of a diffeomorphism `f`, with any weight, carries the operator of a framed link
`L` in the cylinder over the first surface to the operator of its image `L'` under `id × f`. -/
theorem linkMap_comp_map_mappingCylinder (Z : ExtendedLinkTQFT V) {S T : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) (n : ℤ)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) (cylinder S.surface).carrier)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) (cylinder T.surface).carrier)
    (hL : (L' : Set (cylinder T.surface).carrier) = cylinderMap f '' L) :
    Z.linkMap (ExtendedBordismB.cylinder T.surface T.isLagrangian T.isLagrangian) L' ∘ₗ
        Z.map { ExtendedBordismB.mappingCylinder f hf with weight := n } =
      Z.map { ExtendedBordismB.mappingCylinder f hf with weight := n } ∘ₗ
        Z.linkMap (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) L := by
  -- the link `L'` in the mapping cylinder
  obtain ⟨j₁, j₂, hj, hjL⟩ := exists_isGluing_cylinder_keep (cylinder T.surface)
    (exists_forall_inCollar_notMem L')
  obtain ⟨B, hB, hT⟩ := T.isLagrangian
  have hpull : (cylinder T.surface).pullLagrangian T.lagrangian = T.lagrangian :=
    map_comap_map_outEnd_cylinder _ T.lagrangian
  have hjL' : (L' : Set (cylinder T.surface).carrier) = j₁ '' ∅ ∪ j₂ '' L' := by
    rw [image_empty, empty_union, hjL]
  have h₁ := Z.linkMap_gluing { ExtendedBordismB.mappingCylinder f hf with weight := n } ∅
    (ExtendedBordismB.cylinder T.surface T.isLagrangian T.isLagrangian) L'
    { ExtendedBordismB.mappingCylinder f hf with weight := n } L' j₁ j₂
    ⟨hj.relabelIn f hf, B, hB, by
      show n = n + 0 - B.maslovIndexB _ T.lagrangian
        ((cylinder T.surface).pullLagrangian T.lagrangian)
      rw [hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem B hT.1
        fun x _ y hy hxy => by simpa using T.lagrangian.sub_mem hxy hy]
      simp⟩ hjL'
  -- the link `L` in the cylinder read through `f` at its outgoing end
  obtain ⟨ε, hε, h⟩ := exists_forall_outCollar_notMem L
  obtain ⟨i₁, i₂, hi, hiL⟩ := exists_isGluing_cylinder_of_product
    ((cylinder S.surface).relabelOut f hf) (L := (L : Set (cylinder S.surface).carrier)) (C := ∅)
    ⟨ε, hε, fun q hq => iff_of_false (h (q.1, f.symm q.2) hq) id⟩
  have hpush : (cylinder S.surface).pushLagrangian S.lagrangian = S.lagrangian :=
    map_comap_map_inEnd_cylinder _ S.lagrangian
  obtain ⟨B', hB', hS⟩ := S.isLagrangian
  have hiL' : (L : Set (cylinder S.surface).carrier) =
      i₁ '' (L : Set (cylinder S.surface).carrier) ∪ i₂ '' ∅ := by
    refine hiL.symm.trans (congrArg (i₁ '' (L : Set (cylinder S.surface).carrier) ∪ ·) ?_)
    exact congrArg (i₂ '' ·) (eq_empty_of_forall_notMem fun _ h => h)
  have h₂ := Z.linkMap_gluing
    (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) L
    { ExtendedBordismB.mappingCylinder f hf with weight := n } ∅
    (⟨(cylinder S.surface).relabelOut f hf, n⟩ : ExtendedBordismB S T) L i₁ i₂
    ⟨(IsGluing.relabelOut_left_iff f hf).1 hi, B', hB', by
      show n = 0 + n - B'.maslovIndexB
        ((cylinder S.surface).pushLagrangian S.lagrangian) S.lagrangian _
      rw [hpush, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem B' hS.1
        fun x hx _ _ _ => hx]
      simp⟩ hiL'
  rw [← Z.linkMap_empty, ← h₁, ← h₂]
  -- the two bordisms with links are diffeomorphic
  refine (Z.linkMap_congr (⟨(cylinder S.surface).relabelOut f hf, n⟩ : ExtendedBordismB S T)
    { ExtendedBordismB.mappingCylinder f hf with weight := n } L L' (cylinderMap f)
    (preserves_cylinderMap f hf) ⟨1, one_pos, fun q _ => cylinderMap_inCollar f q⟩
    ⟨1, one_pos, fun q _ => ?_⟩ rfl hL).symm
  refine (cylinderMap_outCollar f (q.1, f.symm q.2)).trans ?_
  rw [f.apply_symm_apply]
  rfl

end FurtherNotions.CylinderAction

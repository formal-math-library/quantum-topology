import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Families
import Canon.Lemmas.Links2.Proofs.EmbeddingSpace.PlaneSign
import Canon.Published2.EmbeddingSpace

/-!
# Families of discs in the half plane

The proofs consider the families of disjoint discs in the half plane that are embedded with the
right orientation, numbered by a discrete space `K`. The half plane is itself a disc, by the Cayley
transform. So these families are the orientation-preserving embeddings of the disjoint union of
discs, numbered by `K`, in the unit disc, and their space is the official space of embeddings. The
selection of some of the discs and the substitution of families of discs in each disc of a family
are the official ones.

## Main definitions and results

* `Published2.Links.EmbeddingSpace.halfPlaneHomeomorph`: the homeomorphism of the two spaces.
* `Published2.Links.EmbeddingSpace.halfPlaneHomeomorph_select`: it respects the selection.
* `Published2.Links.EmbeddingSpace.halfPlaneHomeomorph_substitute`: it respects the substitution.
-/

open Canon Complex Filter Metric Set Topology FactorizationHomology.Bridge HalfPlane
open Manifold (Orientation)

noncomputable section

namespace Published2.Links.EmbeddingSpace

/-- The open unit disc of the real plane. -/
def unitDisc : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩

/-- The standard orientation of the disc. -/
abbrev discOrientation := (Orientation.euclidean 2).restrictOpens unitDisc

/-- The open unit disc of the complex plane in real coordinates. -/
def realDisc : PlaneDisc ≃ₜ unitDisc :=
  orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp [unitDisc]

/-- A continuous map on the disc is continuous there after its extension to the plane. -/
theorem continuousOn_discToPlane {M : Type*} [TopologicalSpace M] {f : PlaneDisc → M}
    (hf : Continuous f) : ContinuousOn (discToPlane f) (ball 0 1) :=
  continuousOn_iff_continuous_domRestrict.2 (hf.congr fun w => (discToPlane_coe f w).symm)

/-- The extension to the plane is continuous near each point of the disc. -/
theorem eventually_continuousAt_discToPlane {M : Type*} [TopologicalSpace M] {f : PlaneDisc → M}
    (hf : Continuous f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∀ᶠ w in 𝓝 z, ContinuousAt (discToPlane f) w :=
  (isOpen_ball.eventually_mem hz).mono fun _ hw =>
    (continuousOn_discToPlane hf).continuousAt (isOpen_ball.mem_nhds hw)

variable {K L : Type} [TopologicalSpace K] [TopologicalSpace L]

/-- A point of the disc has the coordinates of the complex number that it stands for. -/
theorem repr_realDisc_symm (x : unitDisc) :
    orthonormalBasisOneI.repr (realDisc.symm x : ℂ) = x :=
  congrArg Subtype.val (realDisc.apply_symm_apply x)

/-- A positively embedded family of discs in the half plane is an orientation-preserving embedding
of discs in the disc. -/
theorem isOrientedEmbedding (e : Emb K) :
    IsOrientedEmbedding (K := K) discOrientation discOrientation
      fun p => realDisc (toDisc (e.1 (p.1, realDisc.symm p.2))) := by
  refine ⟨(realDisc.isOpenEmbedding.comp toDisc.isOpenEmbedding).comp (e.2.1.comp
    ((Homeomorph.refl K).prodCongr realDisc.symm).isOpenEmbedding), fun k f y hf hs => ?_⟩
  have h := isPlaneOrientationPreservingAt_toDisc_comp (e.2.2 k _ (realDisc.symm (f y)).2)
  rw [isPlaneOrientationPreservingAt_iff, repr_realDisc_symm] at h
  · refine (Published2.EmbeddingSpace.hasLocalSign_comp (f := fun z => f z)
      (continuous_subtype_val.continuousAt.comp hf) hs h).congr (.of_forall fun z => ?_)
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ← repr_realDisc_symm (f z),
      LinearIsometryEquiv.symm_apply_apply, discToPlane_coe]
    rfl
  · exact (eventually_continuousAt_discToPlane (by fun_prop) (realDisc.symm (f y)).2).mono
      fun w hw => (continuous_subtype_val.comp toDisc.continuous).continuousAt.comp hw

/-- The discs of an orientation-preserving embedding are positively embedded in the half plane. -/
theorem isPositiveAt (e : EmbeddingSpace K discOrientation discOrientation) (i : K) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : orientation.IsPositiveAt
      (discToPlane fun w => toDisc.symm (realDisc.symm (e.1 (i, realDisc w)))) z := by
  let f (x : EuclideanSpace ℝ (Fin 2)) : unitDisc :=
    discToPlane realDisc (orthonormalBasisOneI.repr.symm x)
  let F (w : ℂ) : ℂ := realDisc.symm (e.1 (i, discToPlane realDisc w))
  have hd := eventually_continuousAt_discToPlane realDisc.continuous hz
  have hF : ∀ᶠ w in 𝓝 z, ContinuousAt F w := hd.mono fun w hw => by
    have : Continuous fun x => (realDisc.symm (e.1 (i, x)) : ℂ) := by fun_prop
    exact this.continuousAt.comp hw
  have hs : (Orientation.euclidean 2).HasLocalSign (fun x => f x)
      (orthonormalBasisOneI.repr z) 1 := by
    refine (Published2.EmbeddingSpace.hasLocalSign_id _).congr ?_
    filter_upwards [isOpen_ball.mem_nhds (realDisc ⟨z, hz⟩).2] with x hx
    have h : orthonormalBasisOneI.repr.symm x = realDisc.symm ⟨x, hx⟩ :=
      (LinearIsometryEquiv.symm_apply_eq _).2 (repr_realDisc_symm ⟨x, hx⟩).symm
    change x = (discToPlane realDisc (orthonormalBasisOneI.repr.symm x)).1
    rw [h, discToPlane_coe, Homeomorph.apply_symm_apply]
  have hf : ContinuousAt f (orthonormalBasisOneI.repr z) := by
    refine ContinuousAt.comp (g := discToPlane realDisc) ?_
      orthonormalBasisOneI.repr.symm.continuous.continuousAt
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hd.self_of_nhds
  have h : IsPlaneOrientationPreservingAt F z := by
    rw [isPlaneOrientationPreservingAt_iff hF]
    refine Orientation.HasLocalSign.congr (e.2.2 i f _ hf hs) (.of_forall fun x => ?_)
    exact (repr_realDisc_symm _).symm
  refine ((whole.2.2 0 (F z) (realDisc.symm _).2).comp h hF.self_of_nhds
    (isOpen_ball.mem_nhds (realDisc.symm _).2) ?_ ?_).congr (.of_forall fun w => ?_)
  · exact continuousOn_discToPlane toDisc.symm.continuous
  · intro v hv w hw h
    have := toDisc.symm.injective ((discToPlane_coe _ ⟨v, hv⟩).symm.trans
      (h.trans (discToPlane_coe _ ⟨w, hw⟩)))
    exact congrArg Subtype.val this
  · refine (discToPlane_coe _ (realDisc.symm _)).trans ?_
    unfold discToPlane
    split_ifs <;> rfl

/-- **Families of discs in the half plane.**  The space of the positively embedded families of discs
in the half plane, numbered by `K`, is the official space of the orientation-preserving embeddings
of discs, numbered by `K`, in the disc with which the half plane is identified. -/
def halfPlaneHomeomorph (K : Type) [TopologicalSpace K] :
    Emb K ≃ₜ EmbeddingSpace K discOrientation discOrientation where
  toFun e := ⟨⟨fun p => realDisc (toDisc (e.1 (p.1, realDisc.symm p.2))), by fun_prop⟩,
    isOrientedEmbedding e⟩
  invFun e := ⟨⟨fun p => toDisc.symm (realDisc.symm (e.1 (p.1, realDisc p.2))), by fun_prop⟩,
    (toDisc.symm.isOpenEmbedding.comp realDisc.symm.isOpenEmbedding).comp
      (e.2.1.comp ((Homeomorph.refl K).prodCongr realDisc).isOpenEmbedding),
    fun i _ hz => isPositiveAt e i hz⟩
  left_inv e := Subtype.ext <| by ext p; simp
  right_inv e := Subtype.ext <| by ext p; simp
  continuous_toFun := .subtype_mk
    ((ContinuousMap.continuous_postcomp ⟨fun x => realDisc (toDisc x), by fun_prop⟩).comp
      ((ContinuousMap.continuous_precomp ⟨fun p : K × unitDisc => (p.1, realDisc.symm p.2),
        by fun_prop⟩).comp continuous_subtype_val)) _
  continuous_invFun := .subtype_mk
    ((ContinuousMap.continuous_postcomp ⟨fun x => toDisc.symm (realDisc.symm x), by fun_prop⟩).comp
      ((ContinuousMap.continuous_precomp ⟨fun p : K × PlaneDisc => (p.1, realDisc p.2),
        by fun_prop⟩).comp continuous_subtype_val)) _

/-- The disc numbered `k` of the official embedding. -/
theorem halfPlaneHomeomorph_apply (e : Emb K) (k : K) (z : unitDisc) :
    (halfPlaneHomeomorph K e).1 (k, z) = realDisc (toDisc (e.1 (k, realDisc.symm z))) := rfl

variable [DiscreteTopology K] [DiscreteTopology L]

/-- **Selected discs.**  The selection of the discs that an injective map `u` picks out is the
official one. -/
theorem halfPlaneHomeomorph_select (u : L ↪ K) (e : Emb K) :
    halfPlaneHomeomorph L (Emb.select u u.injective e) =
      EmbeddingSpace.select u (halfPlaneHomeomorph K e) := rfl

/-- **Substituted discs.**  The substitution of families of discs in all discs of a family is the
official one. -/
theorem halfPlaneHomeomorph_substitute {J : K → Type} [∀ k, TopologicalSpace (J k)]
    [∀ k, DiscreteTopology (J k)] (e : Emb K) (g : ∀ k, Emb (J k)) :
    halfPlaneHomeomorph _ (Emb.substitute (e, g)) = EmbeddingSpace.substitute
      (halfPlaneHomeomorph K e, fun k => halfPlaneHomeomorph (J k) (g k)) := by
  refine Subtype.ext (ContinuousMap.ext fun ⟨⟨k, j⟩, z⟩ => ?_)
  change _ = realDisc (toDisc (e.1 (k, realDisc.symm (realDisc _))))
  rw [Homeomorph.symm_apply_apply]
  rfl

end Published2.Links.EmbeddingSpace

end

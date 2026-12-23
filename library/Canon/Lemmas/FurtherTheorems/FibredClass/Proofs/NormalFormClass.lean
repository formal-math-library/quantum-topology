/-
The classes of the first returns of a surface diffeomorphism in normal form.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.Checks.Surface.Proofs.ReducibleClasses
import Canon.Lemmas.Manifold.Orientation.HomeomorphOpens
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.NormalForm
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Surface.HomeoModExamples
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Closed

/-!
# The classes of the first returns

A homeomorphism in normal form permutes the pieces between its curves. If it preserves orientation,
the first return to each piece has a mapping class, which is not reducible.

## Main results

* `FurtherTheorems.FibredClass.IsReduced.exists_not_isReducibleClass`: the piece in charts over the
  plane, with the class of the first return.
-/

open scoped Manifold ContDiff
open Set Surface BordismPresentation.Markings

namespace FurtherTheorems.FibredClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The powers of a homeomorphism preserving orientation preserve it. -/
theorem exists_homeomorphPreserves_iterate {o : Manifold.Orientation (𝓡∂ 2) S} {p : S ≃ₜ S}
    (hp : o.HomeomorphPreserves o p) (k : ℕ) :
    ∃ q : S ≃ₜ S, o.HomeomorphPreserves o q ∧ ∀ x, q x = p^[k] x := by
  induction k with
  | zero => exact ⟨.refl S, o.homeomorphPreserves_id, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨q, hq, hqk⟩ := ih
    exact ⟨p.trans q, hp.trans_of_isInteriorPoint hq fun x hx =>
      (Brouwer.image_interior_of_homeomorph (𝓡∂ 2) (𝓡∂ 2) p).subset (mem_image_of_mem p hx),
      fun x => hqk (p x)⟩

variable [T2Space S] [CompactSpace S] {g n m : ℕ} {γ : Fin m → ℝ → S}

/-- **The class of a first return.**  Let a homeomorphism `p` in normal form preserve the
orientation of the surface, and let `ψ` be its first return to the piece `R`.  The piece is an
oriented punctured surface of negative Euler characteristic, and the class of `ψ` is not
reducible. -/
theorem IsReduced.exists_not_isReducibleClass {p : S ≃ₜ S} (h : IsReduced γ p)
    (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (hp : o.HomeomorphPreserves o p) {R : Set S}
    (hR : IsCutComponent (𝓡∂ 2) (range fun i => range (γ i)) R) {k : ℕ} (hk : 0 < k)
    (hmin : ∀ j, 0 < j → j < k → p^[j] '' R ≠ R) {ψ : R ≃ₜ R} (hψ : ∀ x, (ψ x : S) = p^[k] x) :
    ∃ (a b : ℕ) (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) T)
      (_ : IsManifold (𝓡 2) ∞ T) (oT : Manifold.Orientation (𝓡 2) T) (ι : T → standard a)
      (e : R ≃ₜ T) (φ : homeoGroup oT (∅ : Set T)), IsPuncturedSurface ι a b ∧ 2 < 2 * a + b ∧
        (∀ x, φ.1 (e x) = e (ψ x)) ∧ ¬ IsReducibleClass (HomeoMod.mk φ) := by
  have hcomp : p^[k] ∘ Subtype.val = Subtype.val ∘ ψ := funext fun x => (hψ x).symm
  have hkR : p^[k] '' R = R := by
    rw [← Subtype.range_coe (s := R), ← range_comp, hcomp, ψ.surjective.range_comp]
  obtain ⟨q, hq, hqk⟩ := exists_homeomorphPreserves_iterate hp k
  obtain ⟨a, b, hab, hχ⟩ := h.isPantsSystem.exists_isOfType o hS hgn hR
  obtain ⟨ι, hι⟩ := hab.exists_isPuncturedSurface
  -- the piece in charts over the plane
  let U : TopologicalSpace.Opens S := ⟨R, isOpen_of_isCutComponent_of_finite h.isPantsSystem.finite
    (fun c hc => (h.isPantsSystem.isInnerCurve c hc).isSimpleClosedCurve) hR⟩
  have : BoundarylessManifold (𝓡∂ 2) U := ⟨fun x => by
    obtain ⟨y, -, hy⟩ := hR
    refine ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (by_contra fun hx => ?_)
    exact connectedComponentIn_subset _ _ (hy.subset x.2)
      (.inl (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 hx))⟩
  obtain ⟨T, _, _, _, oT, Φ, hΦ⟩ :=
    (o.restrictOpens U).exists_overEuclidean finrank_euclideanSpace_fin
  let e : R ≃ₜ T := Φ.toHomeomorph
  have : T2Space T := e.t2Space
  have he : (o.restrictOpens U).HomeomorphPreserves oT e :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => Φ.mdifferentiable (by simp) x) fun x _ => hΦ x
  -- the first return there
  have hφ : oT.HomeomorphPreserves oT (e.symm.trans (ψ.trans e)) :=
    (he.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
      |>.trans_of_isInteriorPoint ((hq.restrictOpens (U := U) (V := U) fun x =>
        (hψ x).trans (hqk x).symm).trans_of_isInteriorPoint he
          fun _ _ => BoundarylessManifold.isInteriorPoint)
        fun _ _ => BoundarylessManifold.isInteriorPoint
  refine ⟨a, b, T, inferInstance, inferInstance, inferInstance, oT, ι ∘ e.symm, e,
    ⟨_, HomeoExamples.mem_homeoGroup_of hφ (image_empty _)⟩, ?_, hχ,
    fun x => congrArg (fun y => e (ψ y)) (e.symm_apply_apply x), ?_⟩
  · exact ⟨hι.1, hι.2.1.comp e.symm.isOpenEmbedding, by
      rw [e.symm.surjective.range_comp]
      exact hι.2.2⟩
  · rintro ⟨φ, hφ, 𝒞, h𝒞, hiso⟩
    obtain ⟨_, ⟨C, hC, rfl⟩, hCE⟩ :=
      h.irreducible R hR k hk hkR hmin _ (h𝒞.image_homeomorph e.symm)
    obtain ⟨D, hD, hCD⟩ := h𝒞.exists_isotopicB φ.1 hiso hC
    have h1 := ((Checks.ReducibleClasses.isotopicB_image (HomeoMod.mk_eq_mk_iff.1 hφ.symm) C).trans
      hCD).image e.symm
    refine hCE _ ⟨D, hD, rfl⟩ ?_
    rw [← image_comp p^[k], hcomp, image_comp, preimage_image_eq _ Subtype.val_injective]
    convert h1 using 1
    rw [← image_comp, ← image_comp]
    exact congrArg (image · C) (funext fun x => (e.symm_apply_apply _).symm)

end FurtherTheorems.FibredClass

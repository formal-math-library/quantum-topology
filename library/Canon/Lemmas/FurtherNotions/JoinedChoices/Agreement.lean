/-
Agreement of diagrams up to the complex structure is an equivalence relation.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.TupleCharts
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Records of one embedded diagram

Two diagrams that agree up to the complex structure are records of one embedded diagram.  The
identity between their surfaces is determined and smooth, and that between the tuples of distinct
points is a local diffeomorphism.  Agreement is symmetric and transitive.

## Main definition

* `FurtherNotions.identityDiffeo`: the identity of the embedded surface as a diffeomorphism.

## Main results

* `FurtherNotions.agreeUpToStructure_symm` and `FurtherNotions.agreeUpToStructure_trans`.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherNotions

variable {X : BasedThreeManifold} {D E E' : AnalyticDiagram X.orientation}
  {h : D.Surface ≃ₜ E.Surface} {k : E.Surface ≃ₜ E'.Surface} {F : D.SymProduct → E.SymProduct}
  {G : E.SymProduct → E'.SymProduct}

/-- The identity of the embedded surface is determined. -/
theorem eq_of_isImageDiagram {h' : D.Surface ≃ₜ E.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h)
    (hh' : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h') : h = h' :=
  Homeomorph.ext fun p => E.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hh.2.2.2.1 p).trans (congrFun hh'.2.2.2.1 p).symm)

/-- The surface of a diagram is smoothly embedded. -/
theorem isSmoothEmbedding_surface (D : AnalyticDiagram X.orientation) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ D.inclusion := by
  have hC := D.isDiagram.complexStructure
  have := INV.compactSpace_surface D.isDiagram
  exact (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hC.contMDiff, hC.isEmbedding.injective, hC.injective_mfderiv⟩

/-- The identity between the surfaces of two records of one embedded diagram. -/
@[simps! toEquiv]
def identityDiffeo (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h) :
    D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface where
  toEquiv := h.toEquiv
  contMDiff_toFun := MOV.contMDiff_of_smoothEmbedding_comp (isSmoothEmbedding_surface E)
    ((show E.inclusion ∘ h = D.inclusion from hI.2.2.2.1) ▸
      (isSmoothEmbedding_surface D).contMDiff)
  contMDiff_invFun := MOV.contMDiff_of_smoothEmbedding_comp (isSmoothEmbedding_surface D)
    ((show D.inclusion ∘ h.symm = E.inclusion from funext fun x =>
      (congrFun (show E.inclusion ∘ h = D.inclusion from hI.2.2.2.1) (h.symm x)).symm.trans
        (congrArg E.inclusion (h.apply_symm_apply x))) ▸ (isSmoothEmbedding_surface E).contMDiff)

/-- The identity of the tuples of distinct points is a local diffeomorphism, which keeps their
points distinct. -/
theorem isLocalDiffeomorphAt_of_agree (hA : AgreeUpToStructure D E h F) {x : D.SymProduct}
    (hx : x ∉ repeatedTuples D.Surface (D.genus + 1 - 1)) :
    F x ∉ repeatedTuples E.Surface (E.genus + 1 - 1) ∧ IsLocalDiffeomorphAt
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) ∞ F x := by
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  obtain rfl : F = SymmetricProductSpace.map h := funext fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact (hA.2.1 _).unique ⟨p, Equiv.refl _, rfl, (SymmetricProductSpace.map_mk _ _).symm⟩
  refine ⟨?_, FurtherTheory.FloerNaturality.isLocalDiffeomorphAt_map (identityDiffeo hA.1) hx⟩
  rintro ⟨q, hq, hqx⟩
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  rw [SymmetricProductSpace.map_mk, SymmetricProductSpace.mk_eq_mk_iff] at hqx
  obtain ⟨σ, hσ⟩ := hqx
  exact hx ⟨p, fun hp => hq ((σ.injective_comp q).1 (hσ ▸ h.injective.comp hp)), rfl⟩

/-- The identity of the embedded surface and that of its tuples of distinct points are local
diffeomorphisms. -/
theorem isLocalDiffeomorph_of_agree (hA : AgreeUpToStructure D E h F) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h ∧
      IsLocalDiffeomorphOn 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) ∞ F
        (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ :=
  ⟨(identityDiffeo hA.1).isLocalDiffeomorph, fun x => (isLocalDiffeomorphAt_of_agree hA x.2).2⟩

/-- **Agreement up to the complex structure is transitive.** -/
theorem agreeUpToStructure_trans (hA : AgreeUpToStructure D E h F)
    (hB : AgreeUpToStructure E E' k G) : AgreeUpToStructure D E' (h.trans k) (G ∘ F) := by
  refine ⟨?_, fun x => (hA.2.1 x).trans (hB.2.1 (F x)), ?_, ?_, fun p v w => ?_⟩
  · have h0 := hA.1
    have k0 := hB.1
    simp only [IsImageDiagram, Diffeomorph.coe_refl, image_id, Function.id_comp] at h0 k0 ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h0
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k0
    refine ⟨k1.trans h1, h2.trans k2, h3.trans k3, ?_, h5.trans k5, h6.trans k6,
      (congrArg k h7).trans k7⟩
    rw [← h4, ← k4]
    rfl
  · rw [← hB.2.2.1, ← hA.2.2.1, ← image_comp]
    rfl
  · rw [preimage_comp, hB.2.2.2.1, hA.2.2.2.1]
  · have hc : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (k ∘ h) p : ℂ →L[ℝ] ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (h p) : ℂ →L[ℝ] ℂ).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p) :=
      mfderiv_comp p ((identityDiffeo hB.1).mdifferentiable (by simp) (h p))
        ((identityDiffeo hA.1).mdifferentiable (by simp) p)
    exact (congrArg (fun L : ℂ →L[ℝ] ℂ =>
      E'.metric.inner (k (h p)) (Complex.I * L v : ℂ) (L w : ℂ)) hc).trans
        ((hB.2.2.2.2 (h p) _ _).trans (hA.2.2.2.2 p v w))

/-- **Agreement up to the complex structure is symmetric.** -/
theorem agreeUpToStructure_symm (hA : AgreeUpToStructure D E h F) :
    ∃ F' : E.SymProduct → D.SymProduct, AgreeUpToStructure E D h.symm F' := by
  have h0 := hA.1
  simp only [IsImageDiagram, Diffeomorph.coe_refl, image_id, Function.id_comp] at h0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h0
  have hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) E D h.symm := by
    simp only [IsImageDiagram, Diffeomorph.coe_refl, image_id, Function.id_comp]
    refine ⟨h1.symm, h2.symm, h3.symm, ?_, h5.symm, h6.symm, by rw [← h7, h.symm_apply_apply]⟩
    rw [← h4]
    exact funext fun x => congrArg E.inclusion (h.apply_symm_apply x)
  have hm : ∀ (q : E.Surface) (v w : ℂ),
      D.metric.inner (h.symm q)
          (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm q v))
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm q w) =
        E.metric.inner q (Complex.I * v) w := fun q v w => by
    have key : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (h.symm q)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm q v)) = v := fun v => by
      have hc := mfderiv_comp q (g := h) (f := h.symm)
        ((identityDiffeo hA.1).mdifferentiable (by simp) (h.symm q))
        ((identityDiffeo hA.1).symm.mdifferentiable (by simp) q)
      rw [show (h : D.Surface → E.Surface) ∘ h.symm = id from funext h.apply_symm_apply,
        mfderiv_id] at hc
      exact (DFunLike.congr_fun hc v).symm
    have h8 := hA.2.2.2.2 (h.symm q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm q v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm q w)
    rw [key, key] at h8
    have h9 : ∀ q', q' = q → E.metric.inner q' (Complex.I * v : ℂ) (w : ℂ) =
        E.metric.inner q (Complex.I * v : ℂ) (w : ℂ) := by
      rintro _ rfl
      rfl
    exact h8.symm.trans (h9 _ (h.apply_symm_apply q))
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  obtain rfl : F = SymmetricProductSpace.map h := funext fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact (hA.2.1 _).unique ⟨p, Equiv.refl _, rfl, (SymmetricProductSpace.map_mk _ _).symm⟩
  refine ⟨SymmetricProductSpace.map h.symm, hI, fun x => ?_, ?_, ?_, hm⟩
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (SymmetricProductSpace.map_mk _ _).symm⟩
  · rw [← hA.2.2.1, ← image_comp, h.symm_comp_self, image_id]
  · rw [← hA.2.2.2.1, ← preimage_comp]
    convert preimage_id
    refine funext fun x => ?_
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    simp only [comp_apply, SymmetricProductSpace.map_mk, id]
    exact congrArg _ (funext fun i => h.apply_symm_apply (p i))

end FurtherNotions

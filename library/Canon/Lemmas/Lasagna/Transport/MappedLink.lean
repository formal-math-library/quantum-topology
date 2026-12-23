/-
Smooth embeddings carry framed links to framed links.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward

/-!
# Images of framed links

The image of a framed link under a diffeomorphism, or under an injective map with injective
differentials, is a framed link.

## Main results

* `Lasagna.OrientedFramedLink.exists_isMappedTo_of_injOn`: the image under an injective map that is
  defined near the link.
* `Lasagna.OrientedFramedLink.exists_isMappedTo`: the image under a diffeomorphism.
* `Lasagna.OrientedFramedLink.IsMappedTo.comp_iff`: the image under a composite.
-/

open scoped Manifold ContDiff
open Bundle Function Set

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M']

section

variable {f : M → M'} {K : OrientedFramedLink I M} {K₁ K₂ : OrientedFramedLink I' M'}

/-- The identity carries a link to itself. -/
theorem OrientedFramedLink.isMappedTo_refl (K : OrientedFramedLink I M) :
    K.IsMappedTo (Diffeomorph.refl I M ∞) K := by
  rw [IsMappedTo, Diffeomorph.coe_refl, tangentMap_id, image_id, image_id]
  exact ⟨rfl, rfl⟩

/-- A link has only one image under a map. -/
theorem OrientedFramedLink.IsMappedTo.unique (h₁ : K.IsMappedTo f K₁) (h₂ : K.IsMappedTo f K₂) :
    K₁ = K₂ :=
  OrientedFramedLink.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M'']
  [ChartedSpace H'' M''] [IsManifold I'' ∞ M''] {K₃ : OrientedFramedLink I'' M''}

/-- A composite carries a link where its second map carries the image under the first. -/
theorem OrientedFramedLink.IsMappedTo.comp_iff {g : M' → M''} (h : K.IsMappedTo f K₁)
    (hf : MDifferentiable I I' f) (hg : ∀ x, MDifferentiableAt I' I'' g (f x)) :
    K.IsMappedTo (g ∘ f) K₃ ↔ K₁.IsMappedTo g K₃ := by
  have e : tangentMap I I'' (g ∘ f) = tangentMap I' I'' g ∘ tangentMap I I' f :=
    funext fun v => tangentMap_comp_at v (hg v.proj) (hf v.proj)
  rw [IsMappedTo, IsMappedTo, e, image_comp, image_comp, h.1, h.2]

/-- A composite of diffeomorphisms carries a link to the image of its image. -/
theorem OrientedFramedLink.IsMappedTo.diffeomorph_trans {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {g : M' ≃ₘ^∞⟮I', I''⟯ M''} (h : K.IsMappedTo f K₁) (h' : K₁.IsMappedTo g K₃) :
    K.IsMappedTo (f.trans g) K₃ :=
  (h.comp_iff (f.mdifferentiable (by simp)) fun _ => g.mdifferentiable (by simp) _).2 h'

end

variable [T2Space M']

/-- **Images of framed links.**  A map that is smooth on an open set around a framed link, and
injective there with injective differential, carries it to a framed link. -/
theorem OrientedFramedLink.exists_isMappedTo_of_injOn (K : OrientedFramedLink I M) {f : M → M'}
    {U : Set M} (hU : IsOpen U) (hK : K.carrier ⊆ U) (hf : ContMDiffOn I I' ∞ f U)
    (hinj : InjOn f U) (hd : ∀ x ∈ U, Injective (mfderiv I I' f x)) :
    ∃ K' : OrientedFramedLink I' M', K.IsMappedTo f K' := by
  obtain ⟨n, L, ν, hν, hνper, hνp, hνt, hT, hF⟩ := K.exists_parametrization'
  have hLU : ∀ i t, L i t ∈ U := fun i t =>
    hK ⟨_, by rw [hT]; exact ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  have hfd : ∀ x ∈ U, MDifferentiableAt I I' f x := fun x hx =>
    (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hv : ∀ i t (a : ℝ), tangentMap I I' f ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) I (L i) t (1 : ℝ)⟩ =
      ⟨f (L i t), a • mfderiv 𝓘(ℝ, ℝ) I' (fun s => f (L i s)) t (1 : ℝ)⟩ := fun i t a => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv I I' f (L i t) (a • mfderiv 𝓘(ℝ, ℝ) I (L i) t (1 : ℝ)) =
      a • mfderiv 𝓘(ℝ, ℝ) I' (f ∘ L i) t (1 : ℝ)
    rw [map_smul, mfderiv_comp t (hfd _ (hLU i t)) ((L.contMDiff i).mdifferentiable (by simp) t)]
    rfl
  have ht : ContMDiffOn I.tangent I'.tangent ∞ (tangentMap I I' f) (TotalSpace.proj ⁻¹' U) :=
    (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).congr fun q hq =>
      (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ hq) (hfd _ hq)).symm
  refine ⟨{
    tangents := tangentMap I I' f '' K.tangents
    framing := tangentMap I I' f '' K.framing
    exists_parametrization' := ⟨n, {
        toFun := fun i t => f (L i t)
        contMDiff' := fun i => hf.comp_contMDiff (L.contMDiff i) (hLU i)
        periodic' := fun i t => congrArg f (L.periodic i t)
        mfderiv_ne_zero' := fun i t h => L.mfderiv_ne_zero i t ?_
        injective' := fun i j s t h => L.injective (hinj (hLU i s) (hLU j t) h) },
      fun i t => tangentMap I I' f (ν i t),
      fun i => ht.comp_contMDiff (hν i) fun t => by
        show (ν i t).proj ∈ U
        rw [hνp]
        exact hLU i t,
      fun i t => congrArg (tangentMap I I' f) (hνper i t), fun i t => congrArg f (hνp i t),
      fun i t c h => ?_, ?_, ?_⟩ }, rfl, rfl⟩
  · refine ContinuousLinearMap.ext fun v => hd _ (hLU i t) ?_
    have e := mfderiv_comp t (hfd _ (hLU i t)) ((L.contMDiff i).mdifferentiable (by simp) t)
    exact (DFunLike.congr_fun (e.symm.trans h) v).trans (map_zero _).symm
  · change tangentMap I I' f (ν i t) = _ at h
    have h' := h.trans (hv i t c).symm
    refine hνt i t c ?_
    have hp := hνp i t
    generalize ν i t = w at h' hp
    obtain ⟨y, b⟩ := w
    obtain rfl : y = L i t := hp
    exact congrArg (Bundle.TotalSpace.mk _)
      (hd _ (hLU i t) (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h').2))
  · rw [hT]
    ext v
    constructor
    · rintro ⟨w, ⟨i, t, a, ha, rfl⟩, rfl⟩
      exact ⟨i, t, a, ha, hv i t a⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨_, ⟨i, t, a, ha, rfl⟩, hv i t a⟩
  · rw [hF]
    ext v
    constructor
    · rintro ⟨w, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, rfl⟩

/-- A link is carried by a diffeomorphism to a link. -/
theorem OrientedFramedLink.exists_isMappedTo (K : OrientedFramedLink I M) (g : M ≃ₘ^∞⟮I, I'⟯ M') :
    ∃ K' : OrientedFramedLink I' M', K.IsMappedTo g K' :=
  K.exists_isMappedTo_of_injOn isOpen_univ (subset_univ _) g.contMDiff.contMDiffOn
    g.injective.injOn fun x _ => (g.mfderivToContinuousLinearEquiv (by simp) x).injective

end Lasagna

end

/-
Diffeomorphisms near a compact set whose complement is a ball extend over the manifold.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CompactChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SpaceEnd

/-!
# Extension over a ball

If the complements of two compact sets in a compact 3-manifold are images of Euclidean space, a
diffeomorphism between neighbourhoods of the sets which carries one to the other agrees near the
first with a diffeomorphism of the manifold.

## Main results

* `FurtherProofs.KuperbergFramed.exists_diffeomorph_eqOn_nhdsSet`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

/-- **Extension over a ball.** A local diffeomorphism near a compact set which is injective on it
extends over the manifold if the complements of the set and of its image are images of Euclidean
space. -/
theorem exists_diffeomorph_eqOn_nhdsSet {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Set M} {θ θ' : EuclideanSpace ℝ (Fin 3) → M} {f : M → M}
    (hθ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ θ) (hθi : Injective θ) (hθK : range θ = Kᶜ)
    (hθ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ θ') (hθi' : Injective θ') (hθK' : range θ' = (f '' K)ᶜ)
    (hf : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hfK : InjOn f K) :
    ∃ T : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, ∀ᶠ x in 𝓝ˢ K, T x = f x := by
  have hKc : IsOpen Kᶜ := hθK ▸ hθ.isOpen_range
  have hK : IsCompact K := (isOpen_compl_iff.1 hKc).isCompact
  have : Nonempty M := ⟨θ 0⟩
  obtain ⟨Φ, hKΦ, -, hΦf, hΦ, hΦ'⟩ := exists_openPartialHomeomorph_of_isCompact hK isOpen_univ
    (subset_univ K) hfK hf
  obtain ⟨e, he, het, heθ, hes, hes'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    isOpen_univ hθi.injOn fun x _ => hθ x
  obtain ⟨e', he', het', heθ', hes₁, hes₁'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    isOpen_univ hθi'.injOn fun x _ => hθ' x
  rw [image_univ, hθK] at het
  rw [image_univ, hθK'] at het'
  have hlow : ∀ x ∈ Φ.source, x ∉ K → f x ∉ f '' K := by
    rintro x hx hxK ⟨y, hy, hyx⟩
    exact hxK (Φ.injOn (hKΦ hy) hx (by rwa [hΦf]) ▸ hy)
  have hθe : ∀ x ∉ K, θ (e.symm x) = x := fun x hx => heθ ▸ e.right_inv (het ▸ hx)
  have hθe' : ∀ x ∉ f '' K, θ' (e'.symm x) = x := fun x hx => heθ' ▸ e'.right_inv (het' ▸ hx)
  have heθs : ∀ v, e.symm (θ v) = v := fun v => by
    have := e.left_inv (x := v) (he ▸ mem_univ v)
    rwa [heθ] at this
  have heθs' : ∀ v, e'.symm (θ' v) = v := fun v => by
    have := e'.left_inv (x := v) (he' ▸ mem_univ v)
    rwa [heθ'] at this
  have hθn : ∀ v, θ v ∉ K := fun v => hθK.subset (mem_range_self v)
  have hθn' : ∀ v, θ' v ∉ f '' K := fun v => hθK'.subset (mem_range_self v)
  -- closed sets off the compact set are compact in the ball
  have hcomp : ∀ W : Set M, IsOpen W → K ⊆ W → IsCompact (θ ⁻¹' Wᶜ) := fun W hW hKW => by
    have h1 : θ ⁻¹' Wᶜ = e.symm '' Wᶜ := by
      ext v
      refine ⟨fun hv => ⟨θ v, hv, heθs v⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      rwa [mem_preimage, hθe x fun h => hx (hKW h)]
    rw [h1]
    exact hW.isClosed_compl.isCompact.image_of_continuousOn
      (hes'.continuousOn.mono (het ▸ compl_subset_compl.2 hKW))
  let g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    e.trans (Φ.trans e'.symm)
  have hg : ∀ v, g v = e'.symm (f (θ v)) := fun v => by simp [g, heθ, hΦf]
  have hgs : ∀ v, θ v ∈ Φ.source → v ∈ g.source := fun v hv => by
    simp only [g, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, heθ, hΦf, het', he]
    exact ⟨mem_univ _, hv, hlow _ hv (hθn v)⟩
  have hgd : ContDiffOn ℝ ∞ g g.source := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hes₁'.comp (hΦ.comp (hes.mono fun v hv => hv.1) fun v hv => hv.2.1) fun v hv => hv.2.2
  have hgd' : ContDiffOn ℝ ∞ g.symm g.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hes'.comp (hΦ'.comp (hes₁.mono fun v hv => hv.1.1) fun v hv => hv.1.2) fun v hv => hv.2
  have hinf : Tendsto g (cocompact (EuclideanSpace ℝ (Fin 3)))
      (cocompact (EuclideanSpace ℝ (Fin 3))) := fun s hs => by
    obtain ⟨L, hL, hLs⟩ := mem_cocompact.1 hs
    have hW : IsOpen (Φ.source ∩ f ⁻¹' (θ' '' L)ᶜ) := hΦf ▸ Φ.isOpen_inter_preimage
      (hL.image hθ'.contMDiff.continuous).isClosed.isOpen_compl
    refine mem_cocompact.2 ⟨_, hcomp _ hW fun x hx => ⟨hKΦ hx, ?_⟩, fun v hv => hLs fun hvL => ?_⟩
    · rintro ⟨v, -, hv⟩
      exact hθn' v (hv ▸ mem_image_of_mem f hx)
    · have h1 := not_not.1 hv
      exact h1.2 ⟨g v, hvL, by rw [hg, hθe' _ (hlow _ h1.1 (hθn v))]⟩
  obtain ⟨H, L, hL, hHg⟩ := exists_diffeomorph_eqOn_exterior_space hgd hgd'
    (hcomp _ Φ.open_source hKΦ) (fun v hv => hgs v (not_not.1 hv)) hinf
  classical
  let T : M → M := fun x => if x ∈ K then f x else θ' (H (e.symm x))
  have hTK : ∀ x ∈ K, T x = f x := fun x hx => if_pos hx
  have hTK' : ∀ x ∉ K, T x = θ' (H (e.symm x)) := fun x hx => if_neg hx
  have hTf : ∀ᶠ x in 𝓝ˢ K, T x = f x := by
    filter_upwards [Φ.open_source.mem_nhdsSet.2 hKΦ,
      (hL.image hθ.contMDiff.continuous).isClosed.isOpen_compl.mem_nhdsSet.2 (by
        rintro x hx ⟨v, -, rfl⟩
        exact hθn v hx)] with x hx hxL
    by_cases hxK : x ∈ K
    · exact hTK x hxK
    · rw [hTK' x hxK, hHg _ fun h => hxL ⟨_, h, hθe x hxK⟩, hg, hθe x hxK, hθe' _ (hlow x hx hxK)]
  have hTl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ T := fun x => by
    by_cases hxK : x ∈ K
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hf x hxK)
        (EventuallyEq.symm (mem_nhdsSet_iff_forall.1 hTf x hxK))
    · have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e.symm x :=
        Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn e.symm hes' hes (het.superset hxK)
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((h1.comp _ _ (H.isLocalDiffeomorph _)).comp _ _ (hθ' _))
        (eventually_of_mem (hKc.mem_nhds hxK) fun y hy => (hTK' y hy).symm)
  have hTb : Bijective T := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
      · exact hfK hx hy (by rwa [hTK x hx, hTK y hy] at hxy)
      · rw [hTK x hx, hTK' y hy] at hxy
        exact absurd (hxy ▸ mem_image_of_mem f hx) (hθn' _)
      · rw [hTK' x hx, hTK y hy] at hxy
        exact absurd (hxy ▸ mem_image_of_mem f hy) (hθn' _)
      · rw [hTK' x hx, hTK' y hy] at hxy
        rw [← hθe x hx, H.injective (hθi' hxy), hθe y hy]
    · by_cases hy : y ∈ f '' K
      · obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, hTK x hx⟩
      · exact ⟨θ (H.symm (e'.symm y)), by
          rw [hTK' _ (hθn _), heθs, H.apply_symm_apply, hθe' y hy]⟩
  exact ⟨hTl.diffeomorphOfBijective hTb, hTf⟩

end FurtherProofs.KuperbergFramed

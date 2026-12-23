/-
Isotopies of a piece of a surface as isotopies of the surface.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# Isotopies carried along a piece

An isotopy supported in a compact subset of the source of smooth coordinates between two surfaces
gives one of the second surface supported in the image, which reads as the first there.  An
isotopy of the surface moves circles off the points it fixes.

## Main results

* `FloerTheory.BorderedUniqueness.Glue.exists_ambientIsotopy_image`: the carried isotopy.
* `FloerTheory.BorderedUniqueness.Glue.isSmoothCircleIsotopy_of_ambient`: the moved circles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.BorderedUniqueness.Glue

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [T2Space Y]

/-- **An isotopy of compact support in a piece is one of the surface.** -/
theorem exists_ambientIsotopy_image (e : OpenPartialHomeomorph X Y)
    (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target) {L : Set X} (hL : IsCompact L)
    (hLe : L ⊆ e.source) (A : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) :
    ∃ B : AmbientIsotopy 𝓘(ℝ, ℂ) (e '' L)ᶜ, ∀ t, ∀ x ∈ e.source,
      A.map t x ∈ e.source ∧ B.map t (e x) = e (A.map t x) := by
  classical
  have hsrc : ∀ (C : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) t, ∀ x ∈ e.source, C.map t x ∈ e.source :=
    fun C t x hx => by
      by_cases hCx : C.map t x ∈ L
      · exact hLe hCx
      · have h : C.map t x = x := (C.map t).injective (C.map_eq_self t _ hCx)
        rwa [h]
  set push : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ → ℝ → Y → Y := fun C t p =>
    if p ∈ e.target then e (C.map t (e.symm p)) else p with hpush
  have hclosed : IsClosed (e '' L) :=
    (hL.image_of_continuousOn (e.continuousOn.mono hLe)).isClosed
  have hout : ∀ C t, ∀ p ∉ e '' L, push C t p = p := fun C t p hp => by
    by_cases hpt : p ∈ e.target
    · simp only [hpush, if_pos hpt]
      rw [C.map_eq_self t _ fun h => hp ⟨_, h, e.right_inv hpt⟩, e.right_inv hpt]
    · simp only [hpush, if_neg hpt]
  have hsm : ∀ C, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × Y => push C q.1 q.2 := fun C q => by
    by_cases hq : q.2 ∈ e.target
    · have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × Y => e (C.map q.1 (e.symm q.2))) q :=
        (he.contMDiffAt (e.open_source.mem_nhds (hsrc C q.1 _ (e.map_target hq)))).comp q
          ((C.contMDiff_map _).comp q (f := fun q : ℝ × Y => (q.1, e.symm q.2))
            (contMDiffAt_fst.prodMk ((he'.contMDiffAt (e.open_target.mem_nhds hq)).comp q
              contMDiffAt_snd)))
      exact hmap.congr_of_eventuallyEq (eventually_of_mem
        ((e.open_target.preimage continuous_snd).mem_nhds hq) fun r hr => if_pos hr)
    · have hqL : q.2 ∉ e '' L := fun ⟨x, hx, hxq⟩ => hq (hxq ▸ e.map_source (hLe hx))
      exact contMDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
        ((hclosed.isOpen_compl.preimage continuous_snd).mem_nhds hqL) fun r hr => hout C r.1 r.2 hr)
  have hinv : ∀ (C D : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) t, (∀ x, D.map t (C.map t x) = x) →
      ∀ p, push D t (push C t p) = p := fun C D t h p => by
    by_cases hp : p ∈ e.target
    · simp only [hpush, if_pos hp, if_pos (e.map_source (hsrc C t _ (e.map_target hp)))]
      rw [e.left_inv (hsrc C t _ (e.map_target hp)), h, e.right_inv hp]
    · simp only [hpush, if_neg hp]
  have hslice : ∀ C t, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (push C t) := fun C t =>
    (hsm C).comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  let B : AmbientIsotopy 𝓘(ℝ, ℂ) (e '' L)ᶜ :=
    { map := fun t =>
        { toFun := push A t
          invFun := push A.inv t
          left_inv := hinv A A.inv t fun x => A.inv_map t x
          right_inv := hinv A.inv A t fun x => (A.map t).apply_symm_apply x
          contMDiff_toFun := hslice A t
          contMDiff_invFun := hslice A.inv t }
      contMDiff_map := hsm A
      contMDiff_symm := hsm A.inv
      map_zero := fun p => by
        show push A 0 p = p
        by_cases hp : p ∈ e.target
        · simp only [hpush, if_pos hp, A.map_zero, e.right_inv hp]
        · simp only [hpush, if_neg hp]
      map_eq_self := fun t p hp => hout A t p hp }
  refine ⟨B, fun t x hx => ⟨hsrc A t x hx, ?_⟩⟩
  show push A t (e x) = e (A.map t x)
  simp only [hpush, if_pos (e.map_source hx), e.left_inv hx]

section Ambient

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {Z : Set S} {c : Fin n → Circle → S}

/-- Circles off the fixed set of an isotopy of the surface are moved off it. -/
theorem isSmoothCircleIsotopy_of_ambient (A : AmbientIsotopy 𝓘(ℝ, ℂ) Z)
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hZ : Disjoint Z (circleSet c)) :
    IsSmoothCircleIsotopy Z c fun i => A.map 1 ∘ c i := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  refine ⟨fun i p => A.map p.1 (c i p.2), fun i => A.contMDiff_map.comp
    (contMDiff_fst.prodMk ((hc i).contMDiff.comp contMDiff_snd)),
    congrArg range (funext fun i => by simp [A.map_zero, Function.comp_apply]), rfl,
    fun t _ => ⟨fun i => ⟨(hc i).diffeomorph_comp (A.map t), disjoint_left.2 ?_⟩,
      fun i j hij => ?_⟩⟩
  · rintro _ ⟨u, rfl⟩ hu
    exact disjoint_left.1 hZ ((A.map t).injective (A.map_eq_self t _ hu) ▸ hu)
      (mem_iUnion.2 ⟨i, u, rfl⟩)
  · show Disjoint (range (A.map t ∘ c i)) (range (A.map t ∘ c j))
    simp only [range_comp]
    exact disjoint_image_of_injective (A.map t).injective (hd hij)

end Ambient

end FloerTheory.BorderedUniqueness.Glue

end

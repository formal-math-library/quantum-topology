/-
Smooth surfaces in a manifold times the unit interval: products, locality and images.
-/
import Canon.Knot.SaddleCobordism
import Canon.Lemmas.Knot.SaddleCobordism.LinkProduct

/-!
# Smooth surfaces in a slab

## Main results

* `Knot.isSlabSurface_carrier_prod`: the product of a link with `[0, 1]` is a smooth surface in the
  slab.
* `Knot.IsSlabSurface.of_locally`: being a smooth surface in the slab is a local property.
* `Knot.IsSlabSurface.image`: open smooth embeddings of the ambient manifold carry smooth surfaces
  in the slab to smooth surfaces in the slab.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The product of a link with the interval `[0, 1]` is a smooth surface in the slab. -/
theorem isSlabSurface_carrier_prod (L : Link I M n) :
    IsSlabSurface I (L.carrier ×ˢ Icc (0 : ℝ) 1) := by
  refine ⟨prod_mono (subset_univ _) Subset.rfl, ?_⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨W, hWo, hs, hinj, hsm, him, htr, hop⟩ :=
    L.exists_prodChart i s isOpen_univ (mem_univ _) t
  refine ⟨W, _, hWo, ⟨(s, t), hs, rfl⟩, hinj, hsm, him, fun q hq _ => htr q hq, fun W' h h' => ?_⟩
  obtain ⟨U, hU, -, e⟩ := hop W' h h'
  exact ⟨U, hU, e⟩

/-- A subset of the slab that agrees near each of its points with a smooth surface in the slab is
a smooth surface in the slab. -/
theorem IsSlabSurface.of_locally {S : Set (M × ℝ)} (hS : S ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    (h : ∀ p ∈ S, ∃ (O : Set (M × ℝ)) (S' : Set (M × ℝ)),
      IsOpen O ∧ p ∈ O ∧ IsSlabSurface I S' ∧ S ∩ O = S' ∩ O) : IsSlabSurface I S := by
  refine ⟨hS, fun p hp => ?_⟩
  obtain ⟨O, S', hO, hpO, hS', e⟩ := h p hp
  have hp' : p ∈ S' := ((Set.ext_iff.1 e p).1 ⟨hp, hpO⟩).1
  obtain ⟨W, ψ, hWo, ⟨q, hq, rfl⟩, hinj, hsm, him, htr, hop⟩ := hS'.2 p hp'
  refine ⟨W ∩ ψ ⁻¹' O, ψ, hsm.continuousOn.isOpen_inter_preimage hWo hO,
    ⟨q, ⟨hq, hpO⟩, rfl⟩, hinj.mono inter_subset_left, hsm.mono inter_subset_left,
    fun q hq => him q hq.1, fun q hq => htr q hq.1, fun W' h' ho => ?_⟩
  obtain ⟨U, hU, eU⟩ := hop W' (h'.trans inter_subset_left) ho
  refine ⟨U ∩ O, hU.inter hO, ?_⟩
  rw [← inter_assoc, inter_right_comm, e, inter_right_comm, ← eU]
  refine (inter_eq_left.2 ?_).symm
  rintro _ ⟨⟨q, hq, rfl⟩, -⟩
  exact (h' hq).2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- An open smooth embedding with injective differential carries a smooth surface in the slab to
a smooth surface in the slab, applied at every height. -/
theorem IsSlabSurface.image {S : Set (M × ℝ)} (h : IsSlabSurface I S) {g : M → M'}
    (hg : Topology.IsOpenEmbedding g) (hs : ContMDiff I I' ∞ g)
    (hd : ∀ x, Function.Injective (mfderiv I I' g x)) :
    IsSlabSurface I' (Prod.map g id '' S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact mk_mem_prod (mem_univ _) (h.1 hp).2
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨W, ψ, hWo, ⟨q, hq, rfl⟩, hinj, hsm, him, htr, hop⟩ := h.2 p hp
  have hgi : Function.Injective (Prod.map g (id : ℝ → ℝ)) :=
    hg.injective.prodMap Function.injective_id
  have hsm' : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map g (id : ℝ → ℝ)) :=
    hs.prodMap contMDiff_id
  refine ⟨W, Prod.map g id ∘ ψ, hWo, ⟨q, hq, rfl⟩, fun a ha b hb e => hinj ha hb (hgi e),
    hsm'.comp_contMDiffOn hsm, fun a ha => ?_, fun a ha => htr a ha, fun W' h' ho => ?_⟩
  · have hψ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ψ a :=
      (hsm.contMDiffAt (hWo.mem_nhds ha)).mdifferentiableAt (by simp)
    intro x y e
    rw [mfderiv_comp a (hsm'.mdifferentiable (by simp) _) hψ,
      mfderiv_prodMap (hs.mdifferentiable (by simp) _) mdifferentiableAt_id, mfderiv_id] at e
    refine him a ha (Prod.ext (hd _ (congrArg Prod.fst e)) ?_)
    exact (congrArg Prod.snd e :)
  · obtain ⟨U, hU, e⟩ := hop W' h' ho
    refine ⟨Prod.map g id '' U, hg.isOpenMap.prodMap IsOpenMap.id _ hU, ?_⟩
    rw [← image_inter hgi, ← e, image_inter hgi, image_comp]
    ext ⟨y, t⟩
    constructor
    · rintro ⟨hy, -, ht⟩
      refine ⟨hy, ?_⟩
      obtain ⟨a, -, ea⟩ := hy
      exact ⟨a, mk_mem_prod (mem_univ _) (by rw [← congrArg Prod.snd ea] at ht; exact ht), ea⟩
    · rintro ⟨hy, a, ⟨-, ha⟩, ea⟩
      exact ⟨hy, mem_univ _, by rw [← congrArg Prod.snd ea]; exact ha⟩

end Knot

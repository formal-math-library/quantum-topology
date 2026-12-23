/-
The pull-back of an orientation along a local homeomorphism.
-/
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.ChartSign

/-!
# Pull-backs of orientations

Let `p : N → M` be a local homeomorphism and let `O` be an orientation of `M` on chains
(`AlgebraicTopology.IsOrientation`).  The *pull-back* of `O` is the orientation of `N`
represented at a point `y` by the chains which are homologous, relative to the complement of
`y`, to a chain carried by an open set around `y` on which `p` is injective and whose image
represents `O` at `p y`.  This orients the covering spaces and the open subsets of an oriented
manifold, and transports orientations along homeomorphisms.

## Main definitions

* `AlgebraicTopology.pullbackOrientation p O`: the pull-back of `O` along `p`.

## Main results

* `AlgebraicTopology.IsOrientation.pullback`: the pull-back along a local homeomorphism is an
  orientation.
* `AlgebraicTopology.mapsOrientation_pullbackOrientation_of_forall`: a criterion for a map to
  carry a pull-back to a pull-back.
* `AlgebraicTopology.mapsOrientation_pullbackOrientation_of_comp_eq`: a map of `N` over `M`, for
  instance a deck transformation of a covering, carries the pull-back to itself.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology
open FurtherProofs.RationalSurgery

variable {N M : Type} [TopologicalSpace N] [TopologicalSpace M] {n : ℕ}

/-- **Excision at a point, for a map which is injective near the point.**  Let `p` be a local
homeomorphism to a space with closed points, injective on the open set `V`.  A chain carried by
`V` whose image is homologous to zero relative to the complement of `p y`, for a point `y` of
`V`, is homologous to zero relative to the complement of `y`. -/
theorem homologousRel_compl_singleton_of_singularChainPush [T1Space M] {p : C(N, M)}
    (hp : IsLocalHomeomorph p) {V : Set N} (hV : IsOpen V) (hinj : Set.InjOn p V) {y : N}
    (hy : y ∈ V) {c : singularChain N n} (hc : c ∈ singularChainsIn N V n)
    (h : HomologousRel {p y}ᶜ (singularChainPush n p c) 0) : HomologousRel {y}ᶜ c 0 := by
  obtain ⟨d, rfl⟩ := hc
  change HomologousRel {p y}ᶜ
    (singularChainPush n p (singularChainPush n ((ContinuousMap.id N).restrict V) d)) 0 at h
  change HomologousRel {y}ᶜ (singularChainPush n ((ContinuousMap.id N).restrict V) d) 0
  rw [← singularChainPush_comp] at h
  -- the restriction of `p` to `V` is an open embedding
  have hf : Topology.IsOpenEmbedding (p.comp ((ContinuousMap.id N).restrict V)) :=
    (hp.comp hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      (Set.injOn_iff_injective.1 hinj)
  have himg : (p.comp ((ContinuousMap.id N).restrict V)) '' {(⟨y, hy⟩ : V)} = {p y} :=
    Set.image_singleton
  have h1 : HomologousRel ({(⟨y, hy⟩ : V)}ᶜ : Set V) d 0 := by
    refine homologousRel_compl_of_singularChainPush hf ?_ ?_
    · rw [himg]
      exact isClosed_singleton
    · rw [himg]
      exact h
  have h2 := h1.singularChainPush_compl (f := (ContinuousMap.id N).restrict V)
    Subtype.val_injective
  rw [map_zero] at h2
  have himg' : ((ContinuousMap.id N).restrict V) '' {(⟨y, hy⟩ : V)} = {y} := Set.image_singleton
  rwa [himg'] at h2

/-- The **pull-back of the orientation `O`** along the continuous map `p`: a chain `z` represents
it at the point `y` when `z` is homologous, relative to the complement of `y`, to a chain which
is carried by an open set around `y` on which `p` is injective and whose image under `p`
represents `O` at `p y`.  It is an orientation when `p` is a local homeomorphism. -/
def pullbackOrientation (p : C(N, M)) (O : singularChain M n → M → Prop) :
    singularChain N n → N → Prop :=
  fun z y => ∃ V : Set N, IsOpen V ∧ y ∈ V ∧ Set.InjOn p V ∧ ∃ z' ∈ singularChainsIn N V n,
    HomologousRel {y}ᶜ z z' ∧ O (singularChainPush n p z') (p y)

variable {O : singularChain M n → M → Prop}

/-- **The pull-back of an orientation along a local homeomorphism is an orientation.** -/
theorem IsOrientation.pullback [T1Space M] {p : C(N, M)} (hp : IsLocalHomeomorph p)
    (hO : IsOrientation O) : IsOrientation (pullbackOrientation p O) := fun y₀ => by
  obtain ⟨φ, hy₀, hpφ⟩ := hp y₀
  have hφ : ∀ y, φ y = p y := fun y => (congrFun hpφ y).symm
  obtain ⟨e, hx₀, he⟩ := hO (p y₀)
  -- the chart of `N`: the local inverse of `p`, followed by the chart of `M`
  refine ⟨φ.trans e, ?_, fun y hy z => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hy₀, by rw [Set.mem_preimage, hφ]; exact hx₀⟩
  have hye : p y ∈ e.source := by
    have h := hy
    rw [OpenPartialHomeomorph.trans_source] at h
    have h2 := h.2
    rwa [Set.mem_preimage, hφ] at h2
  have hcy : (φ.trans e) y = e (p y) := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hφ]
  have hinj : Set.InjOn p (φ.trans e).source := fun a ha b hb hab =>
    φ.injOn ha.1 hb.1 (by rw [hφ, hφ, hab])
  -- small simplices of the chart inside a given neighbourhood of `y`
  have hS : ∀ V : Set N, IsOpen V → y ∈ V → ∃ τ ∈ singularChainsIn N (V ∩ (φ.trans e).source) n,
      IsOrientationCycleAt (⇑(φ.trans e)) τ y ∧ O (singularChainPush n p τ) (p y) := by
    intro V hV hyV
    have hDo : IsOpen ((φ.trans e).target ∩ (φ.trans e).symm ⁻¹' V) :=
      (φ.trans e).isOpen_inter_preimage_symm hV
    have hpD : (φ.trans e) y ∈ (φ.trans e).target ∩ (φ.trans e).symm ⁻¹' V :=
      ⟨(φ.trans e).map_source hy, by rw [Set.mem_preimage, (φ.trans e).left_inv hy]; exact hyV⟩
    obtain ⟨a, b, Nn, ha, hb, hdet, -, hpN, hN, -⟩ :=
      exists_affine_simplex_mem_nhds (hDo.mem_nhds hpD)
    obtain ⟨t₀, ht₀, h₀⟩ := hN _ hpN
    have ha₁ : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ (φ.trans e).target :=
      fun t => (ha t).1
    have ha₂ : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ e.target :=
      fun t => (ha₁ t).1
    -- the image of the simplex is the simplex of the chart of `M`
    have hkey : ∀ q ∈ (φ.trans e).target, p ((φ.trans e).symm q) = e.symm q := fun q hq => by
      rw [← hφ]
      exact φ.right_inv hq.2
    have heq : singularChainPush n p
        (Finsupp.single (affineSimplexOn (φ.trans e).continuousOn_symm a ha₁) (1 : ℤ)) =
        Finsupp.single (affineSimplexOn e.continuousOn_symm a ha₂) 1 := by
      rw [singularChainPush_single]
      refine congrArg (fun σ => Finsupp.single σ (1 : ℤ)) ?_
      refine Eq.trans (b := SingularSimplex.ofMap
        (p.comp ⟨fun t => (φ.trans e).symm (SingularSimplex.affine a t),
          (φ.trans e).continuousOn_symm.comp_continuous (SingularSimplex.affine a).continuous
            ha₁⟩)) rfl ?_
      exact congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => hkey _ (ha₁ t))
    refine ⟨Finsupp.single (affineSimplexOn (φ.trans e).continuousOn_symm a ha₁) 1, ?_, ?_, ?_⟩
    · refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
      exact ⟨(ha t).2, (φ.trans e).map_target (ha₁ t)⟩
    · exact ⟨φ.trans e, a, ha₁, t₀, b, hy, fun _ _ => rfl, ht₀, h₀, hb, hdet,
        HomologousRel.refl _ _⟩
    · rw [heq, he (p y) hye]
      exact ⟨e, a, ha₂, t₀, b, hye, fun _ _ => rfl, ht₀, h₀.trans hcy, hb, hdet,
        HomologousRel.refl _ _⟩
  constructor
  · rintro ⟨V, hV, hyV, hVinj, z', hz'V, hzz', hOz'⟩
    obtain ⟨τ, hτV, hτ, hOτ⟩ := hS V hV hyV
    have h1 : HomologousRel {p y}ᶜ (singularChainPush n p (τ - z')) 0 := by
      rw [map_sub]
      exact (hO.homologousRel hOz' hOτ).sub_zero
    have h2 := homologousRel_compl_singleton_of_singularChainPush hp hV hVinj hyV
      (Submodule.sub_mem _ (singularChainsIn_mono Set.inter_subset_left n hτV) hz'V) h1
    exact hτ.of_homologousRel (hzz'.trans (HomologousRel.of_sub h2)).symm
  · intro hz
    obtain ⟨τ, hτV, hτ, hOτ⟩ := hS Set.univ isOpen_univ (Set.mem_univ y)
    exact ⟨(φ.trans e).source, (φ.trans e).open_source, hy, hinj, τ,
      singularChainsIn_mono Set.inter_subset_right n hτV, hz.homologousRel hτ, hOτ⟩

/-! ### Maps between pull-backs -/

section Maps

variable {N' M' : Type} [TopologicalSpace N'] [TopologicalSpace M']
  {O' : singularChain M' n → M' → Prop}

/-- **Maps between pull-backs.**  Let `g : N → N'` be an injective open continuous map, and let
`p : N → M` and `p' : N' → M'` be continuous maps such that `p' ∘ g` separates the points which
`p` separates.  If the image under `p' ∘ g` of every chain whose image under `p` represents `O`
represents `O'`, at the corresponding points, then `g` carries the pull-back of `O` along `p` to
the pull-back of `O'` along `p'`. -/
theorem mapsOrientation_pullbackOrientation_of_forall {g : C(N, N')}
    (hg : Function.Injective g) (hgo : IsOpenMap g) {p : C(N, M)} {p' : C(N', M')}
    (hinj : ∀ x x', p' (g x) = p' (g x') → p x = p x')
    (hOO' : ∀ z y, O (singularChainPush n p z) (p y) →
      O' (singularChainPush n p' (singularChainPush n g z)) (p' (g y))) :
    MapsOrientation g (pullbackOrientation p O) (pullbackOrientation p' O') := by
  rintro z y ⟨V, hV, hyV, hVinj, z', hz'V, hzz', hOz'⟩
  refine ⟨g '' V, hgo V hV, Set.mem_image_of_mem g hyV, ?_, singularChainPush n g z',
    singularChainPush_mem_singularChainsIn n g (fun x hx => Set.mem_image_of_mem g hx) hz'V, ?_,
    hOO' z' y hOz'⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hVinj ha hb (hinj a b hab)]
  · have h := hzz'.singularChainPush_compl hg
    rwa [Set.image_singleton] at h

/-- **Maps over the base keep the pull-back.**  An injective open continuous map `g : N → N'`
with `p' ∘ g = p`, for instance a deck transformation of a covering `p = p'`, carries the
pull-back of `O` along `p` to the pull-back of `O` along `p'`. -/
theorem mapsOrientation_pullbackOrientation_of_comp_eq {g : C(N, N')}
    (hg : Function.Injective g) (hgo : IsOpenMap g) {p : C(N, M)} {p' : C(N', M)}
    (hpg : ∀ x, p' (g x) = p x) :
    MapsOrientation g (pullbackOrientation p O) (pullbackOrientation p' O) := by
  have hcomp : p'.comp g = p := ContinuousMap.ext hpg
  refine mapsOrientation_pullbackOrientation_of_forall hg hgo
    (fun x x' h => by rwa [hpg, hpg] at h) fun z y h => ?_
  rw [← singularChainPush_comp, hcomp, hpg]
  exact h

end Maps

end FurtherProofs.RationalSurgery.AlgebraicTopology

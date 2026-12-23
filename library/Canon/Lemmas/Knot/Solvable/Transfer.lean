/-
Surfaces in a space carried to another space along an open piece.
-/
import Canon.TopManifold.FramedSurface
import Canon.Knot.Solvable
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Images of surfaces

Let `f : W → W'` restrict to an open embedding of an open set `U`.  The images of surfaces in `U`
are surfaces of the same kinds.

* `TopManifold.IsFramedSurface.image`, `TopManifold.IsFramedDerivedSurface.image`: framed surfaces
  and
  their depths.
* `TopManifold.MeetOnceTransversely.image`, `TopManifold.MeetInPairs.image`: their intersections.
* `AlgebraicTopology.IsSurfaceClass.image`: the class carried by the image.
-/

open CategoryTheory Topology Set

universe u

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a surface under a map which embeds it carries the image of its class. -/
theorem IsSurfaceClass.image {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass S α) (f : C(X, Y)) (hf : IsEmbedding (S.domRestrict f)) :
    IsSurfaceClass (f '' S) ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom α) := by
  obtain ⟨hT2, hc, k, σ, ε, hemb, hS, hint, hedge, z, hz, hα⟩ := h
  let e : S ≃ₜ ↥(f '' S) := hf.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict f S))
  have hinj : InjOn f S := injOn_iff_injective.2 hf.injective
  have hsub : ∀ i x, σ i x ∈ S := fun i x => hS ▸ mem_iUnion.2 ⟨i, mem_range_self x⟩
  have hdisj : ∀ {A B : Set X}, A ⊆ S → B ⊆ S → Disjoint A B → Disjoint (f '' A) (f '' B) := by
    rintro A B hA hB hAB
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.1 hAB ha (hinj (hA ha) (hB hb) hab.symm ▸ hb)
  refine ⟨e.t2Space, exists_planeChart_of_homeomorph e hc, k, fun i => f.comp (σ i), ε,
    fun i => hf.comp ((hemb i).codRestrict S (hsub i)), ?_, ?_, ?_,
    (HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) 2).hom z, ?_, ?_⟩
  · rw [← hS, image_iUnion]
    exact iUnion_congr fun i => range_comp f (σ i)
  · intro i j hij
    simp only [ContinuousMap.coe_comp, image_comp, range_comp]
    exact hdisj (image_subset_iff.2 fun x _ =>
        hsub i x) (range_subset_iff.2 (hsub j)) (hint i j hij)
  · intro i j a b
    rcases hedge i j a b with h | h
    · left
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, h]
    · right
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
      simp only [ContinuousMap.coe_comp, image_comp, range_comp] at h ⊢
      exact hdisj (image_subset_iff.2 fun x _ => hsub i x)
        (image_subset_iff.2 fun x _ => hsub j x) h
  · have h1 := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [h1, hz, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_simplexChain]
  · have h1 := congrArg (fun g => g.hom z) (HomologicalComplex.homologyπ_naturality
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [← hα]
    exact h1.symm

end AlgebraicTopology

namespace TopManifold

variable {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W'] {S T U : Set W}

/-- The image of a framed surface in an open set under a map which embeds the open set as one. -/
theorem IsFramedSurface.image {N : ∀ x : W, Subgroup (FundamentalGroup W x)}
    {N' : ∀ y : W', Subgroup (FundamentalGroup W' y)} (h : IsFramedSurface N S) (f : C(W, W'))
    (hU : IsOpen U) (hSU : S ⊆ U) (hf : IsOpenEmbedding (U.domRestrict f))
    (hN : ∀ x ∈ S, (N x).map (FundamentalGroup.map f x) ≤ N' (f x)) :
    IsFramedSurface N' (f '' S) := by
  obtain ⟨⟨g, hg⟩, ⟨ν, hν, hν0⟩, hπ⟩ := h
  have : CompactSpace S := hg.compactSpace
  have hfS : IsEmbedding (S.domRestrict f) :=
    hf.isEmbedding.comp (IsEmbedding.inclusion hSU)
  let e : S ≃ₜ ↥(f '' S) := hfS.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict f S))
  refine ⟨⟨g, hg.of_homeomorph e⟩, ?_, ?_⟩
  · -- a tube so thin that it lies in `U`
    obtain ⟨A, B, -, hB, hA, h0, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := S))
      (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 2)))) (hU.preimage hν.continuous)
      (by rintro ⟨s, v⟩ ⟨-, rfl⟩; show ν (s, 0) ∈ U; rw [hν0]; exact hSU s.2)
    obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB 0 (h0 rfl)
    let θ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r
    have hθ : IsOpenEmbedding θ := θ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
    have hθB : ∀ v, θ v ∈ B := fun v => hrB (by
      have hv := θ.map_source (x := v) (by simp [θ])
      rwa [OpenPartialHomeomorph.univBall_target _ hr] at hv)
    let μ : ↥(f '' S) × EuclideanSpace ℝ (Fin 2) → W := fun p => ν (e.symm p.1, θ p.2)
    have hμ : IsOpenEmbedding μ := hν.comp (e.symm.isOpenEmbedding.prodMap hθ)
    have hμU : ∀ p, μ p ∈ U := fun p => hAB ⟨hA (mem_univ _), hθB p.2⟩
    refine ⟨fun p => f (μ p), ?_, fun s => ?_⟩
    · exact hf.comp (IsOpenEmbedding.of_comp (codRestrict μ U hμU) hU.isOpenEmbedding_subtypeVal hμ)
    · show f (ν (e.symm s, θ 0)) = s
      rw [OpenPartialHomeomorph.univBall_apply_zero, hν0]
      exact congrArg Subtype.val (e.apply_symm_apply s)
  · intro x'
    obtain ⟨s, rfl⟩ := e.surjective x'
    rintro p ⟨q, rfl⟩
    -- the loop comes from the surface
    let q' : FundamentalGroup S (e.symm (e s)) :=
        FundamentalGroup.map (e.symm : C(↥(f '' S), S)) _ q
    refine hN s s.2
      ⟨_, hπ s ⟨FundamentalGroup.fromPath ((FundamentalGroup.toPath q').cast
        (e.symm_apply_apply s).symm (e.symm_apply_apply s).symm), rfl⟩, ?_⟩
    induction q using Quotient.ind with
    | _ γ =>
      refine congrArg (Quotient.mk _) (Path.ext (funext fun t => ?_))
      exact congrArg Subtype.val (e.apply_symm_apply (γ t))

/-- The depth of a surface does not drop under a map which embeds an open set around it. -/
theorem IsFramedDerivedSurface.image {n : ℕ} (h : IsFramedDerivedSurface n S) (f : C(W, W'))
    (hU : IsOpen U) (hSU : S ⊆ U) (hf : IsOpenEmbedding (U.domRestrict f)) :
    IsFramedDerivedSurface n (f '' S) :=
  IsFramedSurface.image h f hU hSU hf fun x _ =>
    map_derivedSeries_le_derivedSeries (FundamentalGroup.map f x) n

/-- Images of surfaces meeting once transversely in the open set meet once transversely. -/
theorem MeetOnceTransversely.image (h : MeetOnceTransversely S T) (f : C(W, W')) (hU : IsOpen U)
    (hSU : S ⊆ U) (hTU : T ⊆ U) (hf : IsOpenEmbedding (U.domRestrict f)) :
    MeetOnceTransversely (f '' S) (f '' T) := by
  obtain ⟨p, hp, Φ, hpΦ, hΦS, hΦT⟩ := h
  have hinj : InjOn f U := injOn_iff_injective.2 hf.injective
  have hpU : p ∈ U := hSU (hp.ge rfl).1
  have : Nonempty U := ⟨⟨p, hpU⟩⟩
  let ι : OpenPartialHomeomorph U W := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let κ : OpenPartialHomeomorph U W' := hf.toOpenPartialHomeomorph _
  let Ψ : OpenPartialHomeomorph W' (EuclideanSpace ℝ (Fin 4)) := κ.symm.trans (ι.trans Φ)
  have hκ : ∀ x (hx : x ∈ U), κ.symm (f x) = ⟨x, hx⟩ := fun x hx =>
    hf.toOpenPartialHomeomorph_left_inv (U.domRestrict f) (x := ⟨x, hx⟩)
  have hΨs : ∀ x, x ∈ U → x ∈ Φ.source → f x ∈ Ψ.source := fun x hx hs => by
    simp [Ψ, κ, ι, hκ x hx, hs]
    exact ⟨x, hx, rfl⟩
  have key : ∀ A : Set W, A ⊆ U → ∀ P : Set (EuclideanSpace ℝ (Fin 4)),
      Φ '' (Φ.source ∩ A) = Φ.target ∩ P → Ψ '' (Ψ.source ∩ f '' A) = Ψ.target ∩ P := by
    intro A hA P hAP
    have hΨt : ∀ y, y ∈ Ψ.target ↔ y ∈ Φ.target ∧ Φ.symm y ∈ U := by
      intro y
      simp [Ψ, κ, ι]
    have hΨv : ∀ x, x ∈ U → Ψ (f x) = Φ x := fun x hx => by
      show Φ (Subtype.val (κ.symm (f x))) = _
      rw [hκ x hx]
    ext y
    constructor
    · rintro ⟨_, ⟨hs, a, ha, rfl⟩, rfl⟩
      rw [hΨv a (hA ha)]
      have hs' : a ∈ Φ.source := by
        have e : κ.symm (f a) = ⟨a, hA ha⟩ := hκ a (hA ha)
        simp [Ψ, κ, ι] at hs
        have := hs.2
        rwa [e] at this
      refine ⟨(hΨt _).2 ⟨Φ.map_source hs', by rw [Φ.left_inv hs']; exact hA ha⟩, ?_⟩
      exact (hAP.le ⟨a, ⟨hs', ha⟩, rfl⟩).2
    · rintro ⟨hy, hyP⟩
      obtain ⟨hy', hyU⟩ := (hΨt y).1 hy
      obtain ⟨a, ⟨hs, ha⟩, rfl⟩ := hAP.ge ⟨hy', hyP⟩
      exact ⟨f a, ⟨hΨs a (hA ha) hs, mem_image_of_mem f ha⟩, hΨv a (hA ha)⟩
  refine ⟨f p, ?_, Ψ, hΨs p hpU hpΦ, key S hSU _ hΦS, key T hTU _ hΦT⟩
  rw [← hinj.image_inter hSU hTU, hp, image_singleton]

/-- A family meeting in pairs in the open set goes to one. -/
theorem MeetInPairs.image {ι : Type*} {S : ι ⊕ ι → Set W} (h : MeetInPairs S) (f : C(W, W'))
    (hU : IsOpen U) (hSU : ∀ s, S s ⊆ U) (hf : IsOpenEmbedding (U.domRestrict f)) :
    MeetInPairs fun s => f '' S s := by
  refine ⟨fun i => (h.1 i).image f hU (hSU _) (hSU _) hf, fun s t hst hsw => ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty,
    ← (injOn_iff_injective.2 hf.injective).image_inter (hSU s) (hSU t), (h.2 s t hst hsw).inter_eq,
    image_empty]

end TopManifold

end

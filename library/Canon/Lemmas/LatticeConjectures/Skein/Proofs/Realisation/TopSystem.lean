/-
Topological charts that exhaust a cellulated space.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.System

/-!
# Topological cell systems

The topological form of a cell system, with the margins that are needed to make it smooth: the
chart is defined on a neighbourhood of a compact set that contains it and the outer annuli of the
tubes, each slab on a taller domain that agrees with the chart from the radius `1 / 2` on, and the
balls are topological.

## Main definitions

* `LatticeConjectures.Skein.slabWide`: the taller domain of a slab.
* `LatticeConjectures.Skein.IsTopCellSystem`: the topological cell systems.

## Main results

* `LatticeConjectures.Skein.IsTopCellSystem.map`: they go along homeomorphisms.
-/

open CombinatorialMapB Set Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {X : Type*} [TopologicalSpace X] {P ι : Type*}

/-- The taller domain of a slab. -/
def slabWide : Set (ℝ × ℝ × ℝ) :=
  {p | planarNorm p < 3 ∧ p.2.2 ∈ Ioo (-(3 / 2)) (3 / 2)}

/-- A slab lies in its taller domain. -/
theorem slabDom_subset_slabWide : slabDom ⊆ slabWide := fun _ hp =>
  ⟨hp.1, Ioo_subset_Ioo (by norm_num) (by norm_num) hp.2⟩

/-- The taller domain of a slab is open. -/
theorem isOpen_slabWide : IsOpen slabWide :=
  (isOpen_lt continuous_planarNorm continuous_const).inter
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))

variable {Γ : CombinatorialMapB D V E F}

/-- A topological cell system of the space `X` for the thickened graph `G`: the chart `j` on `N`,
of which `Ω` is the part that is kept and `K` a compact part, the slabs and the balls. -/
structure IsTopCellSystem (G : ThickGraph Γ) (tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (N K Ω : Set (ℝ × ℝ × ℝ)) (j : ℝ × ℝ × ℝ → X) (slab : P → ℝ × ℝ × ℝ → X)
    (ball : ι → ℝ × ℝ × ℝ → X) : Prop where
  isOpen_nhd : IsOpen N
  nhd_subset : N ⊆ G.region
  isCompact_part : IsCompact K
  part_subset : K ⊆ N
  isOpen_kept : IsOpen Ω
  kept_subset : Ω ⊆ K
  core_subset : G.core ⊆ Ω
  tube_positive : ∀ p, IsPositiveMap (tube p) {q ∈ slabWide | 1 / 2 < planarNorm q}
  tube_mem : ∀ p, ∀ q ∈ slabWide, 1 / 2 < planarNorm q → tube p q ∈ N
  tube_part : ∀ p, ∀ q ∈ slabWide, 3 / 4 ≤ planarNorm q → tube p q ∈ K
  tube_kept : ∀ p, ∀ q ∈ slabDom, 1 < planarNorm q → tube p q ∈ Ω
  tube_core : ∀ p, ∀ q ∈ slabDom, 1 < planarNorm q → tube p q ∉ G.core
  chart_isOpenEmbedding : IsOpenEmbedding (N.domRestrict j)
  slab_isOpenEmbedding : ∀ p, IsOpenEmbedding (slabWide.domRestrict (slab p))
  slab_disjoint : Pairwise fun p p' => Disjoint (slab p '' slabWide) (slab p' '' slabWide)
  slab_annulus : ∀ p, ∀ q ∈ slabWide, 1 / 2 < planarNorm q → slab p q = j (tube p q)
  slab_inner : ∀ p, Disjoint (slab p '' {q ∈ slabWide | planarNorm q ≤ 1}) (j '' Ω)
  ball_isOpenEmbedding : ∀ i, IsOpenEmbedding (ball i)
  ball_disjoint : Pairwise fun i i' => Disjoint (range (ball i)) (range (ball i'))
  ball_core : ∀ i, Disjoint (range (ball i)) (j '' G.core)
  covered : ∀ y, y ∈ thinPart j Ω slab ∨ ∃ i, y ∈ ball i '' {q | spaceNorm q ≤ 1}

omit [TopologicalSpace X] in
/-- The thin part goes along any map. -/
theorem image_thinPart {X' : Type*} (h : X → X') (j : ℝ × ℝ × ℝ → X) (Ω : Set (ℝ × ℝ × ℝ))
    (slab : P → ℝ × ℝ × ℝ → X) :
    h '' thinPart j Ω slab = thinPart (h ∘ j) Ω fun p => h ∘ slab p := by
  simp only [thinPart, image_union, image_iUnion, image_comp]

/-- A topological cell system goes along a homeomorphism. -/
theorem IsTopCellSystem.map {G : ThickGraph Γ} {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {N K Ω : Set (ℝ × ℝ × ℝ)} {j : ℝ × ℝ × ℝ → X} {slab : P → ℝ × ℝ × ℝ → X}
    {ball : ι → ℝ × ℝ × ℝ → X} (hs : IsTopCellSystem G tube N K Ω j slab ball)
    {X' : Type*} [TopologicalSpace X'] (h : X ≃ₜ X') :
    IsTopCellSystem G tube N K Ω (h ∘ j) (fun p => h ∘ slab p) fun i => h ∘ ball i where
  isOpen_nhd := hs.isOpen_nhd
  nhd_subset := hs.nhd_subset
  isCompact_part := hs.isCompact_part
  part_subset := hs.part_subset
  isOpen_kept := hs.isOpen_kept
  kept_subset := hs.kept_subset
  core_subset := hs.core_subset
  tube_positive := hs.tube_positive
  tube_mem := hs.tube_mem
  tube_part := hs.tube_part
  tube_kept := hs.tube_kept
  tube_core := hs.tube_core
  chart_isOpenEmbedding := h.isOpenEmbedding.comp hs.chart_isOpenEmbedding
  slab_isOpenEmbedding p := h.isOpenEmbedding.comp (hs.slab_isOpenEmbedding p)
  slab_disjoint p p' hne := by
    simpa only [image_comp] using disjoint_image_of_injective h.injective (hs.slab_disjoint hne)
  slab_annulus p q hq hr := congrArg h (hs.slab_annulus p q hq hr)
  slab_inner p := by
    simpa only [image_comp] using disjoint_image_of_injective h.injective (hs.slab_inner p)
  ball_isOpenEmbedding i := h.isOpenEmbedding.comp (hs.ball_isOpenEmbedding i)
  ball_disjoint i i' hne := by
    simpa only [range_comp] using disjoint_image_of_injective h.injective (hs.ball_disjoint hne)
  ball_core i := by
    simpa only [range_comp, image_comp] using
      disjoint_image_of_injective h.injective (hs.ball_core i)
  covered y := by
    rw [← image_thinPart]
    refine (hs.covered (h.symm y)).imp (fun hy => ⟨_, hy, h.apply_symm_apply y⟩) ?_
    rintro ⟨i, q, hq, he⟩
    exact ⟨i, q, hq, by rw [Function.comp_apply, he, h.apply_symm_apply]⟩

end LatticeConjectures.Skein

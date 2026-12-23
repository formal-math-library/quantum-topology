/-
The cell system of the reflected curves.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Oriented
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Reach
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Compression
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Retail
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.SlabTube

/-!
# The cell system of the reflected curves

From topological systems of curves and reflected curves that follow the band models, a smooth
oriented manifold that is homeomorphic to the cellulated space has, after a reflection, a cell
system on the collar body with the tubes of the slabs, and every graph of it moves into the core.

## Main results

* `LatticeConjectures.Skein.exists_reflected_cellSystem`: the cell system.
* `LatticeConjectures.Skein.IsCellSystem.exists_isLooseIsotopic_core_collarBody`: the moves.
-/

open CategoryTheory CombinatorialMapB Set RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {P : Type*} [Finite P]

omit [Finite P] in
/-- The tube of a slab is a chart of space where the slab continues it. -/
theorem ThickGraph.isSpaceChart_slabTube (G : ThickGraph Γ) (L : PlaquetteCurves Γ P) (p : P) :
    IsSpaceChart spaceManifoldOrientation (G.slabTube L p)
      {q ∈ slabDom | 1 < planarNorm q} :=
  ((ThickGraph.isPositiveMap_slabTube p).isSpaceChart (((isOpen_lt continuous_planarNorm
    continuous_const).inter (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))).inter
    (isOpen_lt continuous_const continuous_planarNorm))).mono
    (isOpen_slabDom.inter (isOpen_lt continuous_const continuous_planarNorm))
    fun _ hq => ⟨slabDom_subset_slabWide hq.1, lt_trans (by norm_num) hq.2⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The cell system after a reflection**, with chosen first legs and tails. -/
theorem exists_reflected_cellSystem {L : PlaquetteCurves Γ P}
    (h : M ≃ₜ (L.cellulatedSpace : Type u)) (o : Manifold.Orientation (𝓡 3) M)
    (hmid : ∀ e, ∃ top, L.mid e top ≠ 0)
    (htwin : ∀ G : ThickGraph Γ, ∃ (ι : Type u) (N K : Set (ℝ × ℝ × ℝ))
      (j : ℝ × ℝ × ℝ → (L.cellulatedSpace : Type u))
      (slab : P → ℝ × ℝ × ℝ → (L.cellulatedSpace : Type u))
      (ball : ι → ℝ × ℝ × ℝ → (L.cellulatedSpace : Type u)),
      Finite ι ∧ IsTopCellSystem G (G.slabTube L) N K G.collarBody j slab ball ∧
        ∀ e, ∀ q ∈ middleBox, j (G.bandMap e q) = L.bandModel hmid G.tail e q)
    (htwin' : ∀ (σ : V → Bool) (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d))
      (G : ThickGraph (Reflection.map Γ σ)), ∃ (ι : Type u) (N K : Set (ℝ × ℝ × ℝ))
      (j : ℝ × ℝ × ℝ → ((Reflection.curves σ L hσ).cellulatedSpace : Type u))
      (slab : P → ℝ × ℝ × ℝ → ((Reflection.curves σ L hσ).cellulatedSpace : Type u))
      (ball : ι → ℝ × ℝ × ℝ → ((Reflection.curves σ L hσ).cellulatedSpace : Type u)),
      Finite ι ∧ IsTopCellSystem G (G.slabTube (Reflection.curves σ L hσ)) N K G.collarBody
          j slab ball ∧
        ∀ e, ∀ q ∈ middleBox, j (G.bandMap e q) =
          (Reflection.curves σ L hσ).bandModel hmid G.tail e q)
    (base : ∀ σ : V → Bool, (∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) → V → D)
    (hbase : ∀ σ hσ v, (Reflection.map Γ σ).vert (base σ hσ v) = v)
    (tail : ∀ σ : V → Bool, (∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) → E → D)
    (htail : ∀ σ hσ e, (Reflection.map Γ σ).edge (tail σ hσ e) = e) :
    ∃ (σ : V → Bool) (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d))
      (G : ThickGraph (Reflection.map Γ σ)) (ι : Type u) (_ : Finite ι)
      (chart : ℝ × ℝ × ℝ → M) (slab : P → ℝ × ℝ × ℝ → M) (ball : ι → ℝ × ℝ × ℝ → M),
      G.base = base σ hσ ∧ G.tail = tail σ hσ ∧
        IsCellSystem o G (G.slabTube (Reflection.curves σ L hσ)) G.collarBody chart slab ball := by
  obtain ⟨G⟩ := ThickGraph.nonempty L.trivalent
  obtain ⟨ι, N, K, j, slab, ball, -, hs, hmodel⟩ := htwin G
  obtain ⟨σ, hσ, hsys⟩ := exists_reflection h o hs hmid hmodel
  obtain ⟨G', hG'b, hG'⟩ := ThickGraph.exists_base_tail_eq (Γ := Reflection.map Γ σ)
    (Reflection.isTrivalent_map Γ σ L.trivalent) (base σ hσ) (hbase σ hσ) (tail σ hσ) (htail σ hσ)
  obtain ⟨ι', N', K', j', slab', ball', hfin, hs', hmodel'⟩ := htwin' σ hσ G'
  obtain ⟨chart, slab'', ball'', hcell⟩ := hsys hs'
    (fun _ hy => ThickGraph.exists_isPreconnected_bodyAt (by norm_num) hy)
    hmodel'
  exact ⟨σ, hσ, G', ι', hfin, chart, slab'', ball'', hG'b, hG', hcell⟩

variable {o : Manifold.Orientation (𝓡 3) M} {C : Type w} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {ι : Type*} [Finite ι] {G : ThickGraph Γ}
  {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {chart : ℝ × ℝ × ℝ → M} {slab : P → ℝ × ℝ × ℝ → M}
  {ball : ι → ℝ × ℝ × ℝ → M}

/-- **Every graph moves into the core** of a cell system on the collar body. -/
theorem IsCellSystem.exists_isLooseIsotopic_core_collarBody
    (hs : IsCellSystem o G tube G.collarBody chart slab ball) (hΓ : Γ.IsTrivalent)
    (T : InManifold C o) :
    ∃ T₀ : InManifold C o, T₀.support ⊆ chart '' G.core ∧ IsLooseIsotopic univ T T₀ :=
  hs.exists_isLooseIsotopic_core_univ
    ((G.isEmbeddingFamily_compress (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)).mono
      hs.chart_isSpaceChart.isOpen hs.subset_region)
    (fun t _ => ThickGraph.mapsTo_compress_bodyAt (by norm_num) (by norm_num) (by norm_num) t)
    ((G.mapsTo_compress_one hΓ (by norm_num) le_rfl).mono_left hs.subset_region) T

end LatticeConjectures.Skein

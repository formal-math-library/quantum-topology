import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.Main
import Canon.Lemmas.Links2.Proofs.WRT.LollipopColourings

/-!
# Skeins of coloured lollipop trees

The official skein of a coloured banded graph, `Skein.StripGraph.IsColouredSkein`, lies in the skein
module of the thickened surface.  The proofs compute in the skein space of the standard handlebody
with the vectors `Canon.BHMVPlanar.treeVector` of coloured binary trees and the vectors
`Canon.BHMVPlanar.lollipopVector` of coloured paths.  The official skein of a lollipop tree of genus
at least two with a small colouring has the vector of its coloured tree.  Coloured paths are the
coloured trees of the bracketing `((∘ ∘) ∘) ⋯ ∘`, the only bracketing for genus two.

## Main results

* `Published2.Links.Lollipop.exists_transferVector_eq_treeVector`: skeins of lollipop trees have the
  vectors of coloured trees.
* `Published2.Links.Lollipop.lollipopVector_eq_treeVector`: the vector of a coloured path is that of
  a coloured tree.
* `Published2.Links.Lollipop.exists_transferVector_eq_lollipopVector`: skeins of lollipop trees of
  genus two have the vectors of coloured paths.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Published2.Links.Lollipop

open Canon (ColourTree)
open Canon.BHMVPlanar (LollipopPath TreeColouring planarRegion transferVector treeVector
  lollipopVector)
open Canon.TL (truncatedCG stableStrands)

/-! ### Trees -/

section Tree

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- At every vertex a small colouring satisfies the conditions under which the coloured graph has a
skein. -/
theorem isVertexColour_of_mem (hG : WRT.IsClosedLollipopShape G loop) {p : ℕ} {σ : Fin nE → ℕ}
    (hσ : σ ∈ WRT.lollipopColourings G loop p) (v : Fin nV) : WRT.IsVertexColour G σ v := by
  classical
  by_cases hv : ∃ j, v = G.ends (loop j) false
  · obtain ⟨j, rfl⟩ := hv
    obtain ⟨c, hc, hle, -⟩ := hσ.1 j
    exact WRT.isVertexColour_loop hG (hc ▸ even_two_mul c) (by omega)
  · push Not at hv
    have h := WRT.isVertexColour_halfStickColouring hG hσ v
    have heq : ∀ h ∈ G.halfEdges v, WRT.halfStickColouring G loop σ h.1 = σ h.1 := fun h hh =>
      WRT.halfStickColouring_of_notMem σ (WRT.notMem_range_of_vertex hG hv hh)
    rw [WRT.IsVertexColour, Finset.sum_congr rfl heq] at h
    exact ⟨fun k hk => heq k hk ▸ h.1 k hk, h.2⟩

/-- **Skeins of lollipop trees have the vectors of coloured trees.**  Let `G` be an official
lollipop tree of genus `g ≥ 2` without univalent vertices in the oriented surface `F`, let
`p = 2 m + 1` and let `A` be a primitive `2 p`-th root of unity.  There are an orientation
preserving diffeomorphism `ψ` of `F` onto the planar region with `g` holes, a bracketing `τ` of `g`
leaves and a bijection `E` of the official small colourings with the coloured trees of `τ`, with the
same colours of loops and sticks up to the order `π`, such that for every small colouring `σ` the
official skein of the coloured graph, carried to the standard handlebody by `ψ`, is the vector
`treeVector` of the coloured tree `E σ`. -/
theorem exists_transferVector_eq_treeVector (o : Manifold.Orientation (𝓡 2) F)
    (hG : WRT.IsLollipopTree G loop) (hg : 2 ≤ g) (hc : ∀ v, (G.halfEdges v).card ≠ 1) {m : ℕ}
    (hm : 1 ≤ m) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {δ : ℂ}
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0) :
    ∃ (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)
      (hψ : Canon.IsOrientationPreserving o.toOther
        (Canon.Skein.Torus.planeManifoldOrientation.restrict (planarRegion g)) ψ)
      (τ : Canon.Bracketing) (π : Fin g ≃ Fin g)
      (E : WRT.lollipopColourings G loop (2 * m + 1) ≃ TreeColouring τ m g),
      τ.size = g ∧
      (∀ σ, (∀ t : Fin g, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t))) ∧
        ∀ t : Fin g, (E σ).1.2.leafColour t = WRT.stickColour G loop σ.1 (π t)) ∧
      ∀ (σ : WRT.lollipopColourings G loop (2 * m + 1))
        (y : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A),
        G.IsColouredSkein o A σ.1 y →
          transferVector ψ o hψ A y = treeVector A hδ0 (E σ).1.1 (E σ).1.2 := by
  classical
  have hG' := hG.closed hc
  obtain ⟨ψ, hψ, slot, L, R, π, X, Y, η, τ, rev, G', hI, hL, hR, hLR, hLu, hRu, hπ, hends, hrev₀,
    -, hup, hd, hiff⟩ := Canon.BHMVPlanar.exists_drawnGraph hg hG' o
  obtain ⟨E, hE⟩ := hI.exists_treeColourings hG'.2.2 hm rfl hL hR hLR hπ
  have hsize : (Canon.Bracketing.node L.shape R.shape).size = g := by
    have := congrArg List.length hπ
    rw [List.length_append, List.length_ofFn] at this
    rwa [Canon.Bracketing.size, Canon.EdgeTree.size_shape, Canon.EdgeTree.size_shape]
  refine ⟨ψ, hψ, _, π, E, hsize, fun σ => ⟨(hE σ).1, (hE σ).2.2⟩, fun σ y hy => ?_⟩
  have hv := isVertexColour_of_mem hG'.2.2 σ.2
  have hΔ : ∀ e, ∀ j : ℕ, j < σ.1 e →
      IsUnit ((Polynomial.Chebyshev.S ℂ j).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
    intro e j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    obtain ⟨-, -, hu, -⟩ := Canon.BHMVPlanar.qInt_chebyshevS_gramMatrix_ne_zero hm hA
      (δ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (by ring)
    have := WRT.add_two_le_of_mem_lollipopColourings hG'.2.2 σ.2 e
    exact isUnit_iff_ne_zero.2 (hu j hj0 (by omega))
  -- reversing edges keeps the colours at a vertex
  have hhalf : ∀ v, ∑ h ∈ G'.halfEdges v, σ.1 h.1 = ∑ h ∈ G.halfEdges v, σ.1 h.1 := fun v =>
    Finset.sum_nbij' (fun h => (h.1, xor h.2 (rev h.1))) (fun h => (h.1, xor h.2 (rev h.1)))
      (fun h hh => by simpa [Skein.StripGraph.halfEdges, hends, Bool.xor_assoc] using hh)
      (fun h hh => by simpa [Skein.StripGraph.halfEdges, hends, Bool.xor_assoc] using hh)
      (fun h _ => by simp) (fun h _ => by simp) (fun h _ => rfl)
  rw [Canon.BHMVPlanar.transferVector_eq_sum_rootState o ψ hψ (by omega) hI hends hL hR hLR hLu hRu
    hrev₀ hup hπ hd A (hδ.trans (by ring)) hδ0 (fun v h hh => by
      rw [hhalf]
      exact (hv v).1 (h.1, xor h.2 (rev h.1))
        (by simpa [Skein.StripGraph.halfEdges, hends] using hh))
    (fun v => (hhalf v).symm ▸ (hv v).2)
    ((hiff A σ.1 (fun v => (hv v).1) (fun v => (hv v).2) hΔ y).2 hy)]
  obtain ⟨hloop, htree, -⟩ := hE σ
  have hmem := (E σ).2
  rw [htree] at hmem ⊢
  simp only [← hloop]
  refine Canon.BHMVPlanar.sum_smul_rowVector_rootState hm hA hδ hδ0 hI hL hR hLR π hπ σ.1 _ hloop
    (Canon.Bracketing.mem_colourings.1 hmem.1).2.2.1 fun t => ?_
  have := hmem.2 t t.isLt
  rwa [Canon.BHMVPlanar.loopsExt, dif_pos t.isLt] at this

end Tree

/-! ### Rows -/

variable {m n : ℕ} {A : ℂˣ} {δ : ℂ}

/-- The tree of forks of a coloured row is the path of forks with the same colours. -/
theorem treeFork_rowTree {q : ℂˣ} {k : ℕ} (hδ : δ = -Canon.qInt q 2)
    (hq : ∀ d : ℕ, 0 < d → d < k + 2 → Canon.qInt q d ≠ 0) {c s : ℕ → ℕ} (h0 : c 0 = 0) :
    ∀ {n}, (∀ t ≤ n, truncatedCG k (c t) (s t) (c (t + 1)) = 1) →
      (stableStrands δ).treeFork q (rowTree c s n) = (stableStrands δ).forkPath q s c (n + 1)
  | 0, h => by
    obtain ⟨x, y, z, hx, hy, hz, hk⟩ := Canon.TL.exists_vertex (h 0 le_rfl)
    rw [Nat.zero_add] at hz
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
    rw [rowTree, Canon.StrandShift.treeFork, Canon.StrandShift.forkPath, Canon.StrandShift.forkPath,
      one_mul, Canon.StrandShift.forkOf_eq q _ hx hy hz, Canon.StrandShift.fork_eq q _ hx hy hz, h0]
    obtain rfl : z = s 0 := by omega
    obtain h1 : c 1 = s 0 := by omega
    rw [h1]
    simp [(stableStrands δ).projection_mul_self hδ hq (show s 0 < k + 2 by omega)]
  | n + 1, h => by
    obtain ⟨x, y, z, hx, hy, hz, hk⟩ := Canon.TL.exists_vertex (h (n + 1) le_rfl)
    rw [rowTree, Canon.StrandShift.treeFork, treeFork_rowTree hδ hq h0 fun t ht => h t (by omega),
      (isAdmissible_rowTree h0 fun t ht => h t (by omega)).2, ColourTree.root,
      Canon.StrandShift.treeFork, Canon.StrandShift.forkOf_eq q _ hx hy hz, mul_assoc,
      (stableStrands δ).sh_projection_mul_fork hδ hq hx hy (by omega),
      ← Canon.StrandShift.forkOf_eq q _ hx hy hz]
    rfl

/-- **Coloured paths are coloured rows.**  The vector `lollipopVector` of a coloured path of `n + 1`
loops is the vector `treeVector` of the coloured tree of the bracketing `((∘ ∘) ∘) ⋯ ∘` with the
same colours. -/
theorem lollipopVector_eq_treeVector (hm : 1 ≤ m)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
    (hδ0 : δ ≠ 0) (x : LollipopPath (2 * m - 1) m (n + 1)) :
    lollipopVector A hδ0 x = treeVector A hδ0 x.1.1 (rowTree x.colours x.sticks n) := by
  obtain ⟨hδq, hq, -, -⟩ := Canon.BHMVPlanar.qInt_chebyshevS_gramMatrix_ne_zero hm hA hδ
  have hc : ∀ t ≤ n, truncatedCG (2 * m - 1) (x.colours t) (x.sticks t) (x.colours (t + 1)) = 1 :=
    fun t ht => x.truncatedCG_colours (Nat.lt_succ_of_le ht)
  rw [lollipopVector, treeVector, treeFork_rowTree hδq hq x.colours_zero hc,
    (Canon.TL.stickForks_congr fun t ht => leafColour_rowTree _ _ _ t (Nat.le_of_lt_succ ht)).1,
    show Canon.BHMVPlanar.loopsExt x.1.1 = x.loops from rfl,
    Canon.TL.stickForks_mul_forkPath hδq x.colours_zero (fun t ht => x.truncatedCG_sticks ht)
      fun t ht => x.truncatedCG_colours ht]

/-- A bracketing has a leaf. -/
private theorem size_pos : ∀ τ : Canon.Bracketing, 0 < τ.size
  | .leaf => Nat.one_pos
  | .node l _ => Nat.add_pos_left (size_pos l) _

/-- A bracketing of two leaves is a row. -/
theorem eq_row_of_size_eq_two : ∀ {τ : Canon.Bracketing}, τ.size = 2 → τ = row 1
  | .leaf, h => absurd h (by decide)
  | .node .leaf .leaf, _ => rfl
  | .node .leaf (.node l r), h => by
    have := size_pos l
    have := size_pos r
    simp only [Canon.Bracketing.size] at h
    omega
  | .node (.node l l') r, h => by
    have := size_pos l
    have := size_pos l'
    have := size_pos r
    simp only [Canon.Bracketing.size] at h
    omega

/-- **Skeins of lollipop trees of genus two have the vectors of coloured paths.**  Let `G` be an
official lollipop tree of genus two without univalent vertices in the oriented surface `F`, let
`p = 2 m + 1` and let `A` be a primitive `2 p`-th root of unity.  There are an orientation
preserving diffeomorphism `ψ` of `F` onto the planar region with two holes and a bijection `E` of
the official small colourings with the coloured paths of the proofs, with the same colours of loops
and sticks up to the order `π`, such that for every small colouring `σ` the official skein of the
coloured graph, carried to the standard handlebody by `ψ`, is the vector `lollipopVector` of the
path `E σ`. -/
theorem exists_transferVector_eq_lollipopVector {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ}
    {G : Skein.StripGraph F nV nE} {loop : Fin 2 → Fin nE} (o : Manifold.Orientation (𝓡 2) F)
    (hG : WRT.IsLollipopTree G loop) (hc : ∀ v, (G.halfEdges v).card ≠ 1) (hm : 1 ≤ m)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
    (hδ0 : δ ≠ 0) :
    ∃ (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion 2)
      (hψ : Canon.IsOrientationPreserving o.toOther
        (Canon.Skein.Torus.planeManifoldOrientation.restrict (planarRegion 2)) ψ)
      (π : Fin 2 ≃ Fin 2)
      (E : WRT.lollipopColourings G loop (2 * m + 1) ≃ LollipopPath (2 * m - 1) m 2),
      (∀ σ, (∀ t, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t))) ∧
        ∀ t, ((E σ).1.2.1 t : ℕ) = WRT.stickColour G loop σ.1 (π t)) ∧
      ∀ (σ : WRT.lollipopColourings G loop (2 * m + 1))
        (y : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A),
        G.IsColouredSkein o A σ.1 y → transferVector ψ o hψ A y = lollipopVector A hδ0 (E σ) := by
  obtain ⟨ψ, hψ, τ, π, E, hτ, hE, h⟩ :=
    exists_transferVector_eq_treeVector o hG le_rfl hc hm hA hδ hδ0
  obtain rfl := eq_row_of_size_eq_two hτ
  obtain ⟨P, hP⟩ := exists_lollipopPath_equiv m 1
  refine ⟨ψ, hψ, π, E.trans P.symm, fun σ => ?_, fun σ y hy => ?_⟩ <;>
    obtain ⟨h1, h2⟩ := hP (P.symm (E σ)) <;> rw [P.apply_symm_apply] at h1 h2
  · obtain ⟨e1, e2⟩ := hE σ
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [← e1, h1]
      rfl
    · rw [← e2, h2, leafColour_rowTree _ _ _ _ (Nat.le_of_lt_succ t.isLt), LollipopPath.sticks,
        dif_pos t.isLt]
      rfl
  · rw [h σ y hy, h1, h2]
    exact (lollipopVector_eq_treeVector hm hA hδ hδ0 _).symm

end Published2.Links.Lollipop

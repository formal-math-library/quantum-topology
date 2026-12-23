import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.Main

/-!
# Graph-like elements of lollipop trees

The official graph-like element of a small colouring `σ` of a lollipop tree,
`WRT.IsGraphLikeElement`, is a skein of the thickened disc with holes.  The proofs compute with the
vectors `Canon.BHMVPlanar.treeGraphVector` of coloured trees in the skein space of the standard
handlebody.  The disc with holes is carried onto the planar region of the standard handlebody so
that the graph-like element of every small colouring becomes the vector of its coloured tree,
divided by the power of `1 - A²` that the official definition prescribes.

## Main results

* `Published2.Links.Lollipop.exists_transferVector_eq_treeGraphVector`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Published2.Links.Lollipop

open Canon.BHMVPlanar (planarRegion transferVector treeGraphVector TreeColouring stateMul
  loopVector)

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- **Graph-like elements have the vectors of coloured trees.**  Let `G` be an official lollipop
tree of genus `g` without univalent vertices in the oriented surface `F`, let `p = 2 m + 1` and let
`A` be a primitive `2 p`-th root of unity.  There are an orientation preserving diffeomorphism `ψ`
of `F` onto the planar region with `g` holes, a bracketing `τ` of `g` leaves and a bijection `E` of
the official small colourings with the coloured trees of `τ`, with the same colours of loops and
sticks up to the order `π`, such that for every small colouring `σ` the official graph-like element
of `σ`, carried to the standard handlebody by `ψ`, is the vector `treeGraphVector` of the coloured
tree `E σ` divided by `(1 - A²) ^ e`, where `e` is the exponent of the tree. -/
theorem exists_transferVector_eq_treeGraphVector (o : Manifold.Orientation (𝓡 2) F)
    (hG : WRT.IsLollipopTree G loop) (hc : ∀ v, (G.halfEdges v).card ≠ 1) {m : ℕ} (hm : 1 ≤ m)
    {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {δ : ℂ}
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
        (x : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A),
        WRT.IsGraphLikeElement G loop o A σ.1 x →
          transferVector ψ o hψ A x =
            ((1 - (A : ℂ) ^ 2) ^ (E σ).exponent)⁻¹ • treeGraphVector A hδ0 (E σ) := by
  obtain ⟨ψ, hψ, τ, π, E, hτ, hE, hloop, hhalf⟩ :=
    WRT.hasStandardModel_of_isLollipopTree (o := o) (hG.closed hc) hm hA hδ hδ0
  refine ⟨ψ, hψ, τ, π, E, hτ, hE, fun σ x hx => ?_⟩
  obtain ⟨-, z, y, hz, hy, he⟩ := hx
  obtain ⟨h1, h2⟩ := hE σ
  set n := fun i => σ.1 (loop i) - WRT.stickColour G loop σ.1 i / 2
  set T : Fin g → Module.End ℂ (Canon.bhmvStateSpace ℂ A [g]) :=
    fun i => stateMul g ℂ A (loopVector A hδ0 (π.symm i)) + (2 : ℂ) • 1
  rw [he, map_smul, List.ofFn_eq_map, WRT.apply_prod_pow_mul (transferVector ψ o hψ A)
    (Canon.BHMVPlanar.transferVector_mul ψ o hψ A) _ T z (fun i => by rw [hloop i _ (hz i)]) n y,
    hhalf σ y hy, smul_smul]
  -- the factors in the order of the leaves
  have hperm : ((List.finRange g).map fun i => T i ^ n i).prod =
      (List.ofFn fun t : Fin g => (stateMul g ℂ A (loopVector A hδ0 t) + (2 : ℂ) • 1) ^
        (((E σ).1.1 t : ℕ) - (E σ).1.2.leafColour t / 2)).prod := by
    have hfun : (fun t : Fin g => (stateMul g ℂ A (loopVector A hδ0 t) + (2 : ℂ) • 1) ^
        (((E σ).1.1 t : ℕ) - (E σ).1.2.leafColour t / 2)) = (fun i => T i ^ n i) ∘ π :=
      funext fun t => by simp only [T, n, Function.comp_apply, π.symm_apply_apply, h1, h2]
    rw [hfun, List.ofFn_eq_map, ← List.map_map]
    refine (List.Perm.map _ (List.perm_of_nodup_nodup_toFinset_eq
      ((List.nodup_finRange g).map π.injective) (List.nodup_finRange g)
        (by ext i; simp [π.surjective i])).symm).prod_eq' ?_
    refine List.Pairwise.map _ (fun a b h => h) (List.pairwise_of_forall fun a b => ?_)
    exact (((Canon.BHMVPlanar.commute_stateMul_loopVector (hδ.trans (by ring)) hδ0 _ _).add_left
      ((Commute.one_left _).smul_left _)).add_right
        ((Commute.one_right _).smul_right _)).pow_pow _ _
  have hsum : ∑ t : Fin g, (((E σ).1.1 t : ℕ) - (E σ).1.2.leafColour t / 2) = ∑ i, n i := by
    simp only [h1, h2]
    exact Equiv.sum_comp π n
  have hstick : ∑ t : Fin g, (E σ).1.2.leafColour t / 2 =
      ∑ i, WRT.stickColour G loop σ.1 i / 2 := by
    simp only [h2]
    exact Equiv.sum_comp π fun i => WRT.stickColour G loop σ.1 i / 2
  rw [hperm, treeGraphVector]
  congr 1
  rw [WRT.lollipopFactor, TreeColouring.exponent, hsum, hstick, ← Fin.sum_univ_def, inv_pow,
    inv_pow, ← mul_inv, ← pow_add, add_comm]

end Published2.Links.Lollipop

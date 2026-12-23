/-
Every trisection can be stabilised in each of the three ways.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.LocalReplace
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Trisection
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.ImplantIsotopy

/-!
# Existence of stabilisations

A small negative chart of a trisection of genus one of the 4-sphere lies in a stereographic chart,
so the disc theorem of four-space carries the stereographic chart to it.  The complement of its
centre is then a copy of four-space, and reading the trisection there gives blocks to put in the
place of the sector blocks of a chart of any other trisection.

## Main results

* `HandleCalculus.exists_complementEmbedding_of_range_subset`: the embedding of four-space.
* `HandleCalculus.IsLocallyTrisected.exists_sumData_single`: sums of each of the three kinds.
-/

open Set Function Metric Filter Manifold Module Topology
open scoped Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

/-- A negative chart of the sphere which misses the antipode of its centre gives an embedding of
`ℝ⁴` onto the complement of the centre which is the chart after the inversion near infinity. -/
theorem exists_complementEmbedding_of_range_subset
    {ψ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hψ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ψ) (hinj : Injective ψ)
    (hr : range ψ ⊆ {-ψ 0}ᶜ)
    (ho : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Reverses
      (Manifold.sphereOrientation 4) ψ) :
    ∃ K : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ K ∧ Injective K ∧ range K = {ψ 0}ᶜ ∧
      ∀ z, 1 < ‖z‖ → K z = ψ (inv₄ z) := by
  obtain ⟨σ, κ, hσ, hσi, hσo, hσ0, hσr, hκ, hκi, hκr, hσκ⟩ := exists_matched_sphereBalls (ψ 0)
  let L := invFun σ
  have hL : ∀ z, L (σ z) = z := leftInverse_invFun hσi
  have hψσ : ∀ z, σ (L (ψ z)) = ψ z := fun z =>
    invFun_eq (hσr.symm.subset (hr (mem_range_self z)))
  have hLd : ∀ z, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ L (σ z) := fun z =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hσ z)
      ((Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞).isLocalDiffeomorph z)
      (Eventually.of_forall hL)
  have hLo : ∀ z, (-Manifold.sphereOrientation 4).PreservesAt
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation) L (σ z) := fun z =>
    Manifold.Orientation.PreservesAt.of_comp_right (hσo z)
      ((Manifold.Orientation.preservesAt_id _ z).congr_of_eventuallyEq
        (Eventually.of_forall fun w => (hL w).symm))
      ((hLd z).contMDiffAt.mdifferentiableAt (by simp))
      ((hσ z).contMDiffAt.mdifferentiableAt (by simp))
  let f := L ∘ ψ
  have hfd : ∀ z, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f z := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hψ z) (hψσ z ▸ hLd (L (ψ z)))
  have hfs : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 fun z => (hfd z).contMDiffAt
  have hfdet : 0 < (fderiv ℝ f 0).det :=
    det_pos_of_preservesAt_ofModel <| (hψσ 0 ▸ hLo (L (ψ 0))).comp (ho 0)
      ((hψσ 0 ▸ hLd (L (ψ 0))).contMDiffAt.mdifferentiableAt (by simp))
      ((hψ 0).contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨Θ, hΘ, hΘf⟩ := Manifold.exists_supportedFamily_eqOn_ball isOpen_univ (subset_univ _)
    hfs.contDiffOn (fun a _ b _ e => hinj (by rw [← hψσ a, ← hψσ b]; exact congrArg σ e))
    (fun z _ => by
      have h := (hfd z).mfderivToContinuousLinearEquiv (by simp) |>.bijective
      rw [← mfderiv_eq_fderiv]
      exact h) hfdet
  obtain ⟨C, hC, -, hid⟩ := hΘ.2.2.2
  obtain ⟨G, -, -, hG⟩ := Manifold.exists_diffeomorph_implantOn (Manifold.sphereOrientation 4)
    (q := σ) isOpen_univ (fun p _ => hσ p) hσi.injOn
    (CompactFamily.IsIsotopy.mk hΘ.1 hΘ.2.1 hC hid hΘ.bijective hΘ.det_fderiv_pos)
    (subset_univ C)
  have hGψ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, G (σ x) = ψ x := fun x hx => by
    rw [hG x (mem_univ x), (eventually_nhdsSet_iff_forall.1 hΘf x hx).self_of_nhds]
    exact hψσ x
  refine ⟨G ∘ κ, fun x => IsLocalDiffeomorphAt.comp _ _ (hκ x) (G.isLocalDiffeomorph _),
    G.injective.comp hκi, ?_, fun z hz => ?_⟩
  · rw [range_comp, hκr, image_compl_eq (f := ⇑G) G.bijective, image_singleton,
      (congrArg G hσ0).symm.trans (hGψ 0 (mem_closedBall_self zero_le_one))]
  · rw [comp_apply, hσκ z (norm_pos_iff.1 (zero_lt_one.trans hz)), hGψ]
    rw [mem_closedBall_zero_iff, norm_inv₄, div_le_one (zero_lt_one.trans hz)]
    exact hz.le

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

/-- **Every locally trisected triple has a stabilisation of each kind.** -/
theorem IsLocallyTrisected.exists_sumData_single {T : Fin 3 → Set M} (hT : IsLocallyTrisected T)
    (o : Manifold.Orientation (𝓡 4) M) (i : Fin 3) :
    ∃ T₀ T' φ ψ j j₀, IsTrisection 1 (Pi.single i 1) T₀ ∧
      IsSumData o (Manifold.sphereOrientation 4) T T₀ T' φ ψ j j₀ := by
  obtain ⟨T₀, -, h₀, -⟩ := Stabilising.exists_isTrisection_single i
  obtain ⟨x, hx⟩ := hT.isConnected.nonempty
  obtain ⟨φ, hφ, -, -, hφo⟩ := hT.exists_chart_subset o stdOrientation hx univ_mem
  obtain ⟨y, hy⟩ := h₀.isLocallyTrisected.isConnected.nonempty
  obtain ⟨ψ, hψ, hψy, hψr, hψo⟩ := h₀.isLocallyTrisected.exists_chart_subset
    (-Manifold.sphereOrientation 4) stdOrientation hy (O := {-y}ᶜ)
    (isOpen_compl_singleton.mem_nhds fun e => ne_neg_of_mem_unit_sphere ℝ y e)
  obtain ⟨K, hK, hKi, hKr, hKψ⟩ := exists_complementEmbedding_of_range_subset hψ.2.1
    hψ.1.injective (hψy ▸ hψr) hψo
  obtain ⟨j, j₀, hd, -, -⟩ := exists_sumData_localReplace hφ hψ hφo hψo hK hKi hKr hKψ
  exact ⟨T₀, _, φ, ψ, j, j₀, h₀, hd⟩

/-- **Every locally trisected triple has a stabilisation.** -/
theorem IsLocallyTrisected.exists_isStabilisation {T : Fin 3 → Set M} (hT : IsLocallyTrisected T)
    (o : Manifold.Orientation (𝓡 4) M) : ∃ T', IsStabilisation o T T' := by
  obtain ⟨T₀, T', φ, ψ, j, j₀, h₀, hd⟩ := hT.exists_sumData_single o 0
  exact ⟨T', isStabilisation_iff.2 ⟨0, T₀, φ, ψ, j, j₀, h₀, hd⟩⟩

end HandleCalculus

import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.BalancedSymplectic
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Points

/-!
# Balanced functions over a Kostant slice

The Kostant slice is an affine space of the dimension of the rank, all centralisers of its points
have this dimension, and it contains a regular semisimple point.

## Main results

* `FurtherTheory.GinzburgKazhdan.nonempty_sliceCoordinates`: coordinates on the slice.
* `FurtherTheory.GinzburgKazhdan.finrank_centraliser`: the dimension of the centralisers.
* `FurtherTheory.GinzburgKazhdan.isGenericallySymplecticNormalVariety_of_finiteType`: the varieties
  of Ginzburg and Kazhdan are normal and generically symplectic.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)

include hehf in
/-- The centraliser of the lowering element has the dimension of the rank. -/
theorem finrank_ker_ad_lowering : finrank ℂ (LinearMap.ker (ad ℂ G.LieAlg f)) = rank ℂ G.LieAlg :=
  (finrank_ker_ad_eq (L := G.LieAlg) hehf.1).trans hehf.2

variable [IsSemisimple ℂ G.LieAlg]

/-- The Kostant slice has as many coordinates as the rank. -/
theorem nonempty_sliceCoordinates :
    Nonempty (SliceCoordinates (kostantSlice hehf) (rank ℂ G.LieAlg)) := by
  let v := finBasisOfFinrankEq ℂ _ (finrank_ker_ad_lowering hehf)
  let κ := LinearMap.BilinForm.toDual _ (IsKilling.killingForm_nondegenerate ℂ G.LieAlg)
  choose l hl using fun j ↦ (v.coord j).exists_extend
  refine ⟨⟨κ e, fun i ↦ κ (v i), fun j ↦ κ.symm (l j), fun i j ↦ ?_, fun s ↦ ?_⟩⟩
  · have h1 : κ (v i) (κ.symm (l j)) = κ (κ.symm (l j)) (v i) :=
      LieModule.traceForm_comm ℂ G.LieAlg G.LieAlg _ _
    rw [h1, κ.apply_symm_apply]
    refine (LinearMap.congr_fun (hl j) (v i)).trans ?_
    rw [v.coord_apply, v.repr_self, Finsupp.single_apply]
  · rw [GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨v.repr ⟨w, hw⟩, (map_add κ e w).trans (congrArg _ ?_)⟩
      have h1 := congrArg (κ.toLinearMap ∘ₗ Submodule.subtype _) (v.sum_repr ⟨w, hw⟩)
      simp only [map_sum, map_smul] at h1
      exact h1.symm
    · rintro ⟨x, rfl⟩
      refine ⟨(∑ i, x i • v i : LinearMap.ker (ad ℂ G.LieAlg f)), (∑ i, x i • v i : _).2, ?_⟩
      refine Eq.trans ?_ (map_add κ _ _).symm
      simp

/-- The centralisers of the points of the slice have the dimension of the rank. -/
theorem finrank_centraliser {s : Module.Dual ℂ G.LieAlg} (hs : s ∈ kostantSlice hehf) :
    finrank ℂ (centraliser s) = rank ℂ G.LieAlg := by
  obtain ⟨p, hp⟩ : ∃ p, killingForm ℂ G.LieAlg p = s :=
    (LinearMap.BilinForm.toDual _ (IsKilling.killingForm_nondegenerate ℂ G.LieAlg)).surjective s
  have hker : centraliser s = LinearMap.ker (ad ℂ G.LieAlg p) := by
    ext z
    rw [LinearMap.mem_ker, ad_apply, mem_centraliser, ← hp]
    refine ⟨fun hz ↦ (IsKilling.killingForm_nondegenerate ℂ G.LieAlg).1 _ fun y ↦ ?_, fun hz y ↦ ?_⟩
    · rw [LieModule.traceForm_apply_lie_apply, hz]
    · rw [← LieModule.traceForm_apply_lie_apply, hz, map_zero, LinearMap.zero_apply]
  have hdisj : Disjoint (centraliser s) (LinearMap.range (ad ℂ G.LieAlg f)) := by
    rw [Submodule.disjoint_def]
    rintro _ hz ⟨u, rfl⟩
    exact lie_eq_zero_of_mem_kostantSlice hehf hs fun w ↦ hz _
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  have h2 := LinearMap.finrank_range_add_finrank_ker (ad ℂ G.LieAlg f)
  have h3 := rank_le_finrank_ker_ad ℂ p
  rw [finrank_ker_ad_lowering hehf] at h2
  rw [hker] at h1 ⊢
  omega

variable [ConnectedSpace (PrimeSpectrum G.functions)] [Algebra.Smooth ℂ G.functions]
  {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]

/-- **The varieties of Ginzburg and Kazhdan** are normal and generically symplectic, of the expected
dimension, if they are of finite type. -/
theorem isGenericallySymplecticNormalVariety_of_finiteType
    [Algebra.FiniteType ℂ (balancedFunctions (kostantSlice hehf) α)]
    {P : PoissonAlgebra ℂ (balancedFunctions (kostantSlice hehf) α)}
    {μ : α → G.LieAlg →ₗ[ℂ] balancedFunctions (kostantSlice hehf) α}
    (hμ : ∀ a ξ g s, (μ a ξ).1 g s = s.1 (lieAdjointRepresentation ℂ G.functions (g a)⁻¹ ξ))
    (hlie : ∀ a ξ η, μ a ⁅ξ, η⁆ = P.bracket (μ a ξ) (μ a η))
    (hbracket : ∀ a ξ F s, (P.bracket (μ a ξ) F).1 1 s = -legDerivative ξ a F.1 1 s) :
    P.IsGenericallySymplecticNormalVariety ∧
      ringKrullDim (balancedFunctions (kostantSlice hehf) α) +
          (Fintype.card α * rank ℂ G.LieAlg : ℕ) =
        (Fintype.card α * finrank ℂ G.LieAlg + 2 * rank ℂ G.LieAlg : ℕ) := by
  obtain ⟨C⟩ := nonempty_sliceCoordinates hehf
  exact isGenericallySymplecticNormalVariety_balancedFunctions hμ hlie hbracket C
    (fun s ↦ finrank_centraliser hehf) (isRegular_add_of_isSl2Triple hehf.1 hehf.2)
    ((GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf).2 ⟨f, lie_self f, rfl⟩)

end FurtherTheory.GinzburgKazhdan

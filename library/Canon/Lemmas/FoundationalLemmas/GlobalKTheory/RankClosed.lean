import Canon.AlgebraicTopology.KTheory.Global.Connective.RankFiltration

/-!
# The rank is lower semicontinuous

On a compact piece of configurations the total dimension cannot drop in the limit of the
nonbasepoint members: near a configuration the same labels stay finite and a linearly independent
family in the span of its members stays linearly independent after projection.  So every subspace
`ku[m]` is closed in `ku`, and a configuration is a limit only of configurations of rank at least
as large.
-/

open scoped OnePoint InnerProductSpace
open Topology Set

noncomputable section

namespace FoundationalLemmas.GlobalKTheory

open _root_.GlobalKTheory

variable {n : ℕ}

/-- The parameters of a piece whose configuration has rank above `m` form an open set. -/
theorem isOpen_setOf_lt_totalDim_point (i m : ℕ) :
    IsOpen {p : Config.Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i |
      m < totalDim (p.point ∞)} := by
  classical
  refine isOpen_iff_mem_nhds.2 fun p₀ (hp₀ : m < totalDim (p₀.point ∞)) => ?_
  set S : Finset (Fin i) := Finset.univ.filter fun l => p₀.1 l ≠ ∞ with hS
  set M : Submodule ℂ (Fock n) := ⨆ a, (p₀.point ∞).space a with hM
  have hfin : FiniteDimensional ℂ M := (p₀.point ∞).finiteDimensional_iSup
  set b := Module.finBasis ℂ M
  set x : Fin (m + 1) → Fock n :=
    fun l => (b (Fin.castLE (show m + 1 ≤ Module.finrank ℂ M from hp₀) l) : Fock n) with hx
  have hxli : LinearIndependent ℂ x :=
    (b.linearIndependent.comp _ (Fin.castLE_injective _)).map' M.subtype (Submodule.ker_subtype M)
  set y : Config.Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i → Fin (m + 1) → Fock n :=
    fun p l => ∑ a ∈ S, p.config.projection (some a) (x l) with hy
  have hy₀ : y p₀ = x := by
    funext l
    have key : ∀ z ∈ M, ∑ a ∈ S, p₀.config.projection (some a) z = z := by
      intro z hz
      induction hz using Submodule.iSup_induction' with
      | mem c z hz =>
        by_cases hc : c = ∞
        · subst hc
          rw [(p₀.point ∞).space_basepoint, Submodule.mem_bot] at hz
          simp [hz]
        change z ∈ (LabelledConfiguration.mk' ∞ p₀.1 p₀.config).space c at hz
        rw [Config.space_mk' _ _ hc, iSup_subtype'] at hz
        induction hz using Submodule.iSup_induction' with
        | mem a z hz =>
          rw [Finset.sum_eq_single a.1]
          · exact Config.projection_self _ _ hz
          · intro a' _ hne
            refine Config.projection_eq _ _ (Submodule.zero_mem _) fun w hw => ?_
            rw [sub_zero]
            exact (p₀.config.pairwise_isOrtho
              fun e => hne (Option.some.inj e).symm).inner_eq hz hw
          · exact fun h => absurd
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => hc (a.2.symm.trans e)⟩) h
        | zero => simp
        | add u v _ _ hu hv => simp only [map_add, Finset.sum_add_distrib, hu, hv]
      | zero => simp
      | add u v _ _ hu hv => simp only [map_add, Finset.sum_add_distrib, hu, hv]
    exact key _ (b _).2
  have hyc : Continuous y := continuous_pi fun l => continuous_finsetSum _ fun a _ =>
    (Config.Param.continuous_projection (some a)).clm_apply continuous_const
  have hopen : IsOpen ({p : Config.Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i |
      ∀ a ∈ S, p.1 a ≠ ∞} ∩ y ⁻¹' {f | LinearIndependent ℂ f}) := by
    refine IsOpen.inter ?_ (isOpen_setOfPred_linearIndependent.preimage hyc)
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun a _ =>
      isOpen_ne.preimage ((continuous_apply a).comp continuous_fst)
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨fun a ha => (Finset.mem_filter.1 ha).2, ?_⟩) ?_
  · show LinearIndependent ℂ (y p₀)
    rw [hy₀]
    exact hxli
  rintro p ⟨hlab, hli⟩
  show m < totalDim (p.point ∞)
  have hle : Submodule.span ℂ (Set.range (y p)) ≤ ⨆ a, (p.point ∞).space a := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    refine Submodule.sum_mem _ fun a ha => Submodule.mem_iSup_of_mem (p.1 a) ?_
    show _ ∈ (LabelledConfiguration.mk' ∞ p.1 p.config).space (p.1 a)
    rw [Config.space_mk' _ _ (hlab a ha)]
    exact le_iSup₂ (f := fun b (_ : p.1 b = p.1 a) => p.config.space (some b)) a rfl
      (Config.projection_mem _ _ _)
  have := (p.point ∞).finiteDimensional_iSup
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h1
  exact h1

/-- The configurations of total dimension at most `m` form a closed set. -/
theorem isClosed_setOf_totalDim_le (m : ℕ) : IsClosed {E : Level n | totalDim E ≤ m} := by
  refine isOpen_compl_iff.1 ((isCompactColimit_level n).isOpen_of _ fun i => ?_)
  have := Config.Param.compactSpace (K := OnePoint (Fin n → ℝ)) (Fock.degreeLE n i) i
  have hc : Continuous (Set.rangeFactorization
      fun p : Config.Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i => p.point ∞) :=
    (Config.Param.continuous_point ∞ _).subtype_mk _
  have hq := hc.isClosedMap.isQuotientMap hc rangeFactorization_surjective
  refine hq.isOpen_preimage.1 ?_
  convert isOpen_setOf_lt_totalDim_point (n := n) i m using 1
  ext p
  exact not_le (a := totalDim (p.point ∞)) (b := m)

/-- Every term of the rank filtration is closed at every level. -/
theorem isClosed_kuRankFiltration_level (m n : ℕ) :
    IsClosed (X := Level n) (kuRankFiltration.level m n) :=
  isClosed_setOf_totalDim_le m

end FoundationalLemmas.GlobalKTheory

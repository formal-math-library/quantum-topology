/-
A discrete faithful representation in `PSL(2, ℝ)` of a closed surface group is cocompact.
-/
import Canon.Lemmas.GarsideBaxter.Fuchsian.PlaneQuotient
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation
import Canon.Lemmas.Surface.GroupSecondHomology
import Canon.Lemmas.Teichmuller.Fuchsian
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# Discrete faithful representations of closed surface groups are cocompact

A torsion-free discrete subgroup of `PSL(2, ℝ)` acts freely and properly discontinuously on the
upper half-plane.  If it carries a two-cycle of non-zero value, as the group of a closed surface of
positive genus does, its orbit space is compact, and so is its coset space in `SL(2, ℝ)`: every
matrix differs from a lift of an element of the group by an element of one compact set.

## Main results

* `GarsideBaxter.Fuchsian.exists_isCompact_cover_of_cycle`
* `GarsideBaxter.Fuchsian.exists_isCompact_cover_of_surface`
-/

open scoped MatrixGroups UpperHalfPlane Topology
open Set groupHomology Matrix

noncomputable section

namespace GarsideBaxter.Fuchsian

/-- The preimage in `SL(2, ℝ)` of a discrete subgroup of `PSL(2, ℝ)` is discrete. -/
theorem discreteTopology_comap_mk (H : Subgroup PSL(2, ℝ)) [DiscreteTopology H] :
    DiscreteTopology (H.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))) := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  obtain ⟨U, hU, hU1⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set H))
  have : NeZero (max (Fintype.card (Fin 2)) 1) := ⟨by simp⟩
  have hZ : Finite (Subgroup.center SL(2, ℝ)) :=
    Finite.of_equiv _ Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity.toEquiv.symm
  have hfin : ((Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) \ {1}).Finite :=
    (Set.toFinite _).sdiff
  refine isOpen_induced_iff.2 ⟨QuotientGroup.mk ⁻¹' U ∩
    ((Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) \ {1})ᶜ,
    (hU.preimage continuous_quot_mk).inter hfin.isClosed.isOpen_compl, Set.ext fun γ => ?_⟩
  constructor
  · rintro ⟨hγU, hγ⟩
    have h1 : (⟨QuotientGroup.mk γ.1, γ.2⟩ : H) ∈ ({1} : Set H) := hU1 ▸ hγU
    refine Subtype.ext ?_
    by_contra hne
    exact hγ ⟨(QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val h1), hne⟩
  · rintro rfl
    refine ⟨?_, fun h => h.2 rfl⟩
    have h1 : (1 : H) ∈ (Subtype.val ⁻¹' U : Set H) := hU1.symm ▸ Set.mem_singleton (1 : H)
    exact h1

variable {G : Type} [Group G]

/-- **Cocompactness from second homology.**  A discrete faithful representation in `PSL(2, ℝ)`
of a torsion-free group with a two-cycle of non-zero value is cocompact. -/
theorem exists_isCompact_cover_of_cycle [IsMulTorsionFree G] (ρ : G →* PSL(2, ℝ))
    (hρ : Function.Injective ρ) (hd : DiscreteTopology ρ.range)
    (z : cycles₂ (Rep.trivial ℤ G ℤ)) (A B : G →* Multiplicative ℤ)
    (hz : homPairing A B z.1 ≠ 0) :
    ∃ C : Set SL(2, ℝ), IsCompact C ∧ ∀ e : SL(2, ℝ), ∃ (γ : G) (M c : SL(2, ℝ)),
      c ∈ C ∧ (M : PSL(2, ℝ)) = ρ γ ∧ e = M * c := by
  let Γ := ρ.range.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  have : DiscreteTopology Γ := discreteTopology_comap_mk ρ.range
  let : MulAction G ℍ := MulAction.compHom ℍ (ProjectiveSpecialLinearGroup.toPGL.comp ρ)
  -- a matrix over an element of the group moves the half-plane as the element does
  have hsmul : ∀ (g : G) (M : SL(2, ℝ)) (w : ℍ), (M : PSL(2, ℝ)) = ρ g → g • w = M • w := by
    intro g M w hM
    show ProjectiveSpecialLinearGroup.toPGL (ρ g) • w = _
    rw [← hM]
    exact UpperHalfPlane.pglMk_smul _ w
  have hlift : ∀ g : G, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) = ρ g := fun g =>
    QuotientGroup.mk_surjective (ρ g)
  choose L hL using hlift
  have : ContinuousConstSMul G ℍ := ⟨fun g => by
    simpa only [hsmul g (L g) _ (hL g)] using continuous_const_smul (L g)⟩
  have : ProperlyDiscontinuousSMul G ℍ := ⟨fun {K K'} hK hK' => by
    let l : G → Γ := fun g => ⟨L g, g, (hL g).symm⟩
    refine Finite.of_finite_image (f := l)
      ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hK').subset ?_)
      fun a _ b _ hab => hρ ((hL a).symm.trans
        ((congrArg (fun m : Γ => (m.1 : PSL(2, ℝ))) hab).trans (hL b)))
    rintro _ ⟨g, ⟨w, ⟨u, hu, rfl⟩, hw⟩, rfl⟩
    exact ⟨g • u, ⟨u, hu, (hsmul g (L g) u (hL g)).symm⟩, hw⟩⟩
  have : IsCancelSMul G ℍ := isCancelSMul_iff_eq_one_of_smul_eq.2 fun g w hgw => by
    obtain ⟨n, hn, hpow⟩ := Teichmuller.exists_pow_eq_one_of_fix Γ (L g) ⟨g, (hL g).symm⟩ w
      ((hsmul g (L g) w (hL g)).symm.trans hgw)
    refine (pow_eq_one_iff_left hn).1 (hρ ?_)
    rw [map_pow, ← hL, map_one, ← QuotientGroup.mk_pow, hpow, QuotientGroup.mk_one]
  obtain ⟨K, hK, hKall⟩ := exists_isCompact_forall_exists_smul_mem z A B hz
  refine ⟨(fun e : SL(2, ℝ) => e • UpperHalfPlane.I) ⁻¹' K,
    UpperHalfPlane.isProperMap_smul_I.isCompact_preimage hK, fun e => ?_⟩
  obtain ⟨g, hg⟩ := hKall (e • UpperHalfPlane.I)
  refine ⟨g⁻¹, (L g)⁻¹, L g * e, ?_, ?_, (inv_mul_cancel_left _ _).symm⟩
  · rw [mem_preimage, mul_smul, ← hsmul g (L g) _ (hL g)]
    exact hg
  · rw [QuotientGroup.mk_inv, hL, map_inv]

/-- **Discrete faithful representations of closed surface groups are cocompact.** -/
theorem exists_isCompact_cover_of_surface {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x₀ : S)
    [IsMulTorsionFree (FundamentalGroup S x₀)] (ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ))
    (hρ : Function.Injective ρ₀) (hd : DiscreteTopology ρ₀.range) :
    ∃ C : Set SL(2, ℝ), IsCompact C ∧ ∀ e : SL(2, ℝ),
      ∃ (γ : FundamentalGroup S x₀) (M c : SL(2, ℝ)),
        c ∈ C ∧ (M : PSL(2, ℝ)) = ρ₀ γ ∧ e = M * c := by
  obtain ⟨e⟩ := HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  have : IsMulTorsionFree (PresentedGroup {Surface.surfaceRelator g}) :=
    e.symm.injective.isMulTorsionFree e.symm.toMonoidHom
  obtain ⟨z, A, B, -, hz, -⟩ := Surface.exists_cycle_homPairing_eq_one hg
  have hr : (ρ₀.comp e.symm.toMonoidHom).range = ρ₀.range :=
    MonoidHom.range_comp _ _ |>.trans (by
      rw [MonoidHom.range_eq_top.2 e.symm.surjective, ← MonoidHom.range_eq_map])
  obtain ⟨C, hC, hcov⟩ := exists_isCompact_cover_of_cycle (ρ₀.comp e.symm.toMonoidHom)
    (hρ.comp e.symm.injective) (hr ▸ hd) z A B (hz ▸ one_ne_zero)
  exact ⟨C, hC, fun a => let ⟨γ, M, c, hc, hM, ha⟩ := hcov a; ⟨e.symm γ, M, c, hc, hM, ha⟩⟩

end GarsideBaxter.Fuchsian

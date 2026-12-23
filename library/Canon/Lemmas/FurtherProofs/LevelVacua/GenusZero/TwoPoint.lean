/-
The vacua of a simple Lie algebra at two points of a surface of genus zero.
-/
import Canon.Lemmas.ConformalBlock.GenusZero.TwoPoint
import Canon.Lemmas.FurtherProofs.LevelVacua.Coordinates

/-!
# Two points in genus zero

The vacua at two points of a compact connected Riemann surface without holomorphic forms are the
invariant pairings of the two modules: the mode `m` on one side is minus the transpose of the mode
`-m` on the other.  They vanish unless the weights are dual, and then they form a line.

## Main results

* `LevelVacua.eq_dual_of_pairing_ne_zero`, `exists_invariantPairing`: the invariant pairings.
* `LevelVacua.eq_bot_of_two`, `nonempty_equiv_of_two`: the vacua at two points.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData} {w w' : D.Label}

/-- An invariant pairing of two modules vanishes once it kills the highest vector of the first. -/
theorem pairing_eq_zero {T : D.module w' →ₗ[ℂ] Module.Dual ℂ (D.module w)}
    (hT : ∀ m x u' u, T (modeMap (D.rep w') m x u') u = -T u' (modeMap (D.rep w) (-m) x u))
    (h : T (D.highestVector w') = 0) : T = 0 :=
  LinearMap.ker_eq_top.1 <| (D.isIntegrable w').gen _ h fun x _ hu =>
    apply_mem_of_mode_mem (D.isSmoothModule_rep w') (fun m x u' hu' => LinearMap.ext fun u => by
      rw [LinearMap.mem_ker] at hu'
      exact (hT m x u' u).trans (by rw [hu', LinearMap.zero_apply, neg_zero, LinearMap.zero_apply]))
      x hu

variable (D w) in
/-- There is an invariant pairing with the module of the dual weight, and every other one has a
multiple of its value at the highest vector. -/
theorem exists_pairing_forall :
    ∃ T₀ : D.module (D.dual w) →ₗ[ℂ] Module.Dual ℂ (D.module w), T₀ ≠ 0 ∧
      (∀ m x u' u, T₀ (modeMap (D.rep (D.dual w)) m x u') u =
        -T₀ u' (modeMap (D.rep w) (-m) x u)) ∧
      ∀ (w' : D.Label) (T : D.module w' →ₗ[ℂ] Module.Dual ℂ (D.module w)),
        (∀ m x u' u, T (modeMap (D.rep w') m x u') u = -T u' (modeMap (D.rep w) (-m) x u)) →
        ∃ r : ℂ, r • T₀ (D.highestVector (D.dual w)) = T (D.highestVector w') ∧
          (r ≠ 0 → w' = D.dual w) := by
  obtain ⟨G, e, -, -, -, hspan, he⟩ := D.exists_pairing w
  have hne : D.highestVector (D.dual w) ≠ 0 := (D.isIntegrable _).ne_zero
  refine ⟨G.boundedDual.subtype ∘ₗ e.toLinearMap, fun h => hne <| e.map_eq_zero_iff.1 <|
    Subtype.ext <| LinearMap.congr_fun h _, he, fun w' T hT => ?_⟩
  have hv := D.isIntegrable w'
  have hkill : ∀ m : ℤ, 0 < m → ∀ x, modeMap (D.rep w') m x (D.highestVector w') = 0 :=
    fun m hm x => hv.pos _ x fun k hk => HahnSeries.coeff_single_of_ne (by omega)
  have hlev : T (D.highestVector w') ∈ G.dualLevel 0 := fun d hd u hu => by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [G.level_neg d hd, Submodule.mem_bot] at hu
      rw [hu, map_zero]
    · refine ((hspan d hd).trans (iSup₂_le fun k hk => Submodule.map₂_le.2 fun x _ u _ => ?_) :
        G.level d ≤ LinearMap.ker (T (D.highestVector w'))) hu
      have h := hT k x (D.highestVector w') u
      rw [hkill k hk, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero] at h
      exact h
  obtain ⟨χ, hχ⟩ := e.surjective ⟨T (D.highestVector w'), G.dualLevel_le 0 hlev⟩
  have hχT : (e χ : Module.Dual ℂ (D.module w)) = T (D.highestVector w') := by rw [hχ]
  have hmode : ∀ m x (c : ℂ), modeMap (D.rep w') m x (D.highestVector w') =
      c • D.highestVector w' → modeMap (D.rep (D.dual w)) m x χ = c • χ := fun m x c hc =>
    e.injective <| Subtype.ext <| LinearMap.ext fun u => by
      rw [he, hχT, ← hT, hc, map_smul, map_smul, Submodule.coe_smul, hχT]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 <| D.mem_span_highestVector (D.dual w) (u := χ)
    fun o => by
      have h := hv.e_apply o
      cases o <;> exact (hmode _ _ 0 (h.trans (zero_smul ℂ _).symm)).trans (zero_smul ℂ _)
  refine ⟨r, ?_, fun hr0 => Subtype.ext <| funext fun i => ?_⟩
  · rw [← hχT, ← hr, map_smul]
    rfl
  · have h : (w'.1 i : ℂ) • χ = ((D.dual w).1 i : ℂ) • χ := (hmode 0 _ _ (hv.weight i)).symm.trans
      (by rw [← hr, map_smul, smul_comm]; exact congrArg _ ((D.isIntegrable _).weight i))
    exact_mod_cast smul_left_injective ℂ (hr ▸ smul_ne_zero hr0 hne) h

/-- **Modules of weights which are not dual have no invariant pairing.** -/
theorem eq_dual_of_pairing_ne_zero {T : D.module w' →ₗ[ℂ] Module.Dual ℂ (D.module w)}
    (hT : ∀ m x u' u, T (modeMap (D.rep w') m x u') u = -T u' (modeMap (D.rep w) (-m) x u))
    (hne : T ≠ 0) : w' = D.dual w := by
  obtain ⟨T₀, -, -, h⟩ := exists_pairing_forall D w
  obtain ⟨r, hr, h⟩ := h w' T hT
  exact h fun h0 => hne <| pairing_eq_zero hT <| by rw [← hr, h0, zero_smul]

/-- **Modules of dual weights have one invariant pairing up to scale.** -/
theorem exists_invariantPairing (h : w' = D.dual w) :
    ∃ T₀ : D.module w' →ₗ[ℂ] Module.Dual ℂ (D.module w), T₀ ≠ 0 ∧
      (∀ m x u' u, T₀ (modeMap (D.rep w') m x u') u = -T₀ u' (modeMap (D.rep w) (-m) x u)) ∧
      ∀ T : D.module w' →ₗ[ℂ] Module.Dual ℂ (D.module w),
        (∀ m x u' u, T (modeMap (D.rep w') m x u') u = -T u' (modeMap (D.rep w) (-m) x u)) →
        ∃ r : ℂ, T = r • T₀ := by
  subst h
  obtain ⟨T₀, h0, hinv, h⟩ := exists_pairing_forall D w
  refine ⟨T₀, h0, hinv, fun T hT => ?_⟩
  obtain ⟨r, hr, -⟩ := h _ T hT
  refine ⟨r, sub_eq_zero.1 <| pairing_eq_zero (fun m x u' u => ?_) ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, hT m x u' u, hinv m x u' u, smul_neg,
      neg_sub, neg_sub_neg]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, hr, sub_self]

variable (D) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
  (hX : RiemannSurface.holomorphicOneForms X = ⊥) (P : InsertionData X (Option ι))
  (lab : Option ι → D.Label)

include hX

/-- **Two points in genus zero, weights which are not dual**: there are no vacua. -/
theorem eq_bot_of_two (hne : lab none ≠ D.dual (lab (some default))) :
    conformalBlocks P (fun j => D.rep (lab j)) = ⊥ := by
  obtain ⟨L, hL⟩ := exists_conformalBlocks_equiv_pairing hX P (fun j => D.rep (lab j))
    fun j => exists_intertwiner D _
  exact (Submodule.eq_bot_iff _).2 fun ψ hψ => L.map_eq_zero_iff.1 <| by_contra fun h =>
    hne (eq_dual_of_pairing_ne_zero ((hL ψ).1 hψ) h)

/-- **Two points in genus zero, dual weights**: the vacua form a line. -/
theorem nonempty_equiv_of_two (heq : lab none = D.dual (lab (some default))) :
    Nonempty (conformalBlocks P (fun j => D.rep (lab j)) ≃ₗ[ℂ] ℂ) := by
  obtain ⟨L, hL⟩ := exists_conformalBlocks_equiv_pairing hX P (fun j => D.rep (lab j))
    fun j => exists_intertwiner D _
  obtain ⟨T₀, hT₀, hinv, huniq⟩ := exists_invariantPairing heq
  have hblocks : conformalBlocks P (fun j => D.rep (lab j)) = ℂ ∙ L.symm T₀ := by
    refine le_antisymm (fun ψ hψ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · obtain ⟨r, hr⟩ := huniq _ ((hL ψ).1 hψ)
      exact Submodule.mem_span_singleton.2 ⟨r, L.injective (by simp [hr])⟩
    · exact (hL _).2 (by simpa using hinv)
  have hne : L.symm T₀ ≠ 0 := fun h => hT₀ (L.symm.map_eq_zero_iff.1 h)
  exact ⟨(LinearEquiv.ofEq _ _ hblocks).trans (LinearEquiv.toSpanNonzeroSingleton ℂ _ _ hne).symm⟩

end LevelVacua

end

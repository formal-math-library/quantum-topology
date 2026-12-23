/-
Isotopies of a surface pushed along a collar.
-/
import Canon.Lemmas.FurtherNotions.CompressionBody.Attachment
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing an isotopy along a collar

Let an open part of the product of a surface `Y` and the interval be embedded openly in a manifold
`W`.  An isotopy of `Y` supported in a compact set over which this part contains the upper half of
the product is carried out on `W`, the time running from the middle level to the top.

## Main results

* `FurtherNotions.exists_push`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) W]

/-- An isotopy of a surface: diffeomorphisms, smooth in time with their inverses, from the
identity, that move no point outside the set `L`. -/
structure IsIsotopyOn (L : Set Y) (D : ℝ → Y ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) : Prop where
  /-- Smoothness. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => D p.1 p.2
  /-- Smoothness of the inverses. -/
  contMDiff_symm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => (D p.1).symm p.2
  /-- The start. -/
  apply_zero : ∀ x, D 0 x = x
  /-- The support. -/
  apply_of_notMem : ∀ s, ∀ x ∉ L, D s x = x

/-- One isotopy after the other. -/
theorem IsIsotopyOn.comp {L L' : Set Y} {D D' : ℝ → Y ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y}
    (h : IsIsotopyOn L D) (h' : IsIsotopyOn L' D') :
    IsIsotopyOn (L ∪ L') fun t => (D t).trans (D' t) where
  contMDiff := h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff)
  contMDiff_symm := h.contMDiff_symm.comp (contMDiff_fst.prodMk h'.contMDiff_symm)
  apply_zero x := by simp [h.apply_zero, h'.apply_zero]
  apply_of_notMem s x hx := by
    rw [Diffeomorph.coe_trans, comp_apply, h.apply_of_notMem s x fun h => hx (Or.inl h),
      h'.apply_of_notMem s x fun h => hx (Or.inr h)]

/-- The time at a level: none below the middle, one near the top. -/
def pushTime (t : I) : ℝ := Real.smoothTransition (4 * t - 2)

/-- No time has passed below the middle. -/
theorem pushTime_of_le {t : I} (h : (t : ℝ) ≤ 1 / 2) : pushTime t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- All the time has passed near the top. -/
theorem pushTime_of_ge {t : I} (h : 3 / 4 ≤ (t : ℝ)) : pushTime t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The isotopy carried out on the product with the interval. -/
def levelPush {L : Set Y} {D : ℝ → Y ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y} (hD : IsIsotopyOn L D) :
    (Y × I) ≃ₘ⟮productModel, productModel⟯ (Y × I) where
  toFun p := (D (pushTime p.2) p.1, p.2)
  invFun p := ((D (pushTime p.2)).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := by
    have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ pushTime :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp
          contMDiff_subtypeVal_Icc
    exact (hD.contMDiff.comp ((h.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd
  contMDiff_invFun := by
    have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ pushTime :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp
          contMDiff_subtypeVal_Icc
    exact (hD.contMDiff_symm.comp ((h.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk
      contMDiff_snd

variable {L : Set Y} {D : ℝ → Y ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y}

/-- An isotopy keeps its support. -/
theorem IsIsotopyOn.mapsTo (hD : IsIsotopyOn L D) (s : ℝ) : MapsTo (D s) L L := fun x hx => by
  by_contra h
  have h1 := (D s).injective (hD.apply_of_notMem s _ h)
  exact h (h1.symm ▸ hx)

/-- Below the middle and off the support nothing moves. -/
theorem levelPush_of_notMem (hD : IsIsotopyOn L D) {p : Y × I}
    (hp : p ∉ L ×ˢ {t : I | 1 / 2 ≤ (t : ℝ)}) : levelPush hD p = p := by
  refine Prod.ext ?_ rfl
  show D (pushTime p.2) p.1 = p.1
  by_cases h : p.1 ∈ L
  · rw [pushTime_of_le (not_le.1 fun h' => hp ⟨h, h'⟩).le, hD.apply_zero]
  · exact hD.apply_of_notMem _ _ h

/-- **An isotopy pushed along a collar.** -/
theorem exists_push [T2Space W] {O : Set (Y × I)} (hO : IsOpen O) {E : Y × I → W}
    (hE : ∀ p ∈ O, IsLocalDiffeomorphAt productModel productModel ∞ E p) (hEi : InjOn E O)
    (hL : IsCompact L)
    (hLO : L ×ˢ {t : I | 1 / 2 ≤ (t : ℝ)} ⊆ O) (hD : IsIsotopyOn L D) :
    ∃ G : W ≃ₘ⟮productModel, productModel⟯ W, (∀ p ∈ O, G (E p) = E (levelPush hD p)) ∧
      ∀ m ∉ E '' (L ×ˢ {t : I | 1 / 2 ≤ (t : ℝ)}), G m = m := by
  classical
  set C : Set (Y × I) := L ×ˢ {t : I | 1 / 2 ≤ (t : ℝ)} with hCdef
  set g := levelPush hD
  have hgC : ∀ p, p ∈ C → g p ∈ C := fun p hp => ⟨hD.mapsTo _ hp.1, hp.2⟩
  have hgO : ∀ p, p ∈ O → g p ∈ O := fun p hp => by
    by_cases h : p ∈ C
    · exact hLO (hgC p h)
    · rwa [levelPush_of_notMem hD h]
  have hgO' : ∀ p, g p ∈ O → p ∈ O := fun p hp => by
    by_cases h : p ∈ C
    · exact hLO h
    · rwa [levelPush_of_notMem hD h] at hp
  have hC : IsCompact (E '' C) := by
    have hc : IsCompact C := hL.prod
      (isClosed_le continuous_const continuous_subtype_val).isCompact
    exact hc.image_of_continuousOn fun p hp =>
      (hE p (hLO hp)).contMDiffAt.continuousAt.continuousWithinAt
  set G : W → W := fun m => if h : ∃ p ∈ O, E p = m then E (g h.choose) else m with hG
  have hGE : ∀ p ∈ O, G (E p) = E (g p) := fun p hp => by
    have h : ∃ q ∈ O, E q = E p := ⟨p, hp, rfl⟩
    simp only [hG, dif_pos h]
    rw [hEi h.choose_spec.1 hp h.choose_spec.2]
  have hGid : ∀ m ∉ E '' C, G m = m := fun m hm => by
    by_cases h : ∃ p ∈ O, E p = m
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hGE p hp, levelPush_of_notMem hD fun h => hm (mem_image_of_mem E h)]
    · exact dif_neg h
  have hloc : IsLocalDiffeomorph productModel productModel ∞ G := fun m => by
    by_cases h : ∃ p ∈ O, E p = m
    · obtain ⟨p, hp, rfl⟩ := h
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hE p hp)
        ((g.isLocalDiffeomorph p).comp productModel W (hE _ (hgO p hp)))
        (eventually_of_mem (hO.mem_nhds hp) hGE)
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl productModel W ∞).isLocalDiffeomorph m) ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds
        (show m ∈ (E '' C)ᶜ from fun ⟨p, hp, e⟩ => h ⟨p, hLO hp, e⟩)] with n hn
      exact (hGid n hn).symm
  have hbij : Bijective G := by
    refine ⟨fun m n hmn => ?_, fun m => ?_⟩
    · by_cases hm : ∃ p ∈ O, E p = m <;> by_cases hn : ∃ p ∈ O, E p = n
      · obtain ⟨p, hp, rfl⟩ := hm
        obtain ⟨r, hr, rfl⟩ := hn
        rw [hGE p hp, hGE r hr] at hmn
        rw [g.injective (hEi (hgO p hp) (hgO r hr) hmn)]
      · obtain ⟨p, hp, rfl⟩ := hm
        rw [hGE p hp, show G n = n from dif_neg hn] at hmn
        exact absurd ⟨_, hgO p hp, hmn⟩ hn
      · obtain ⟨r, hr, rfl⟩ := hn
        rw [hGE r hr, show G m = m from dif_neg hm] at hmn
        exact absurd ⟨_, hgO r hr, hmn.symm⟩ hm
      · rwa [show G m = m from dif_neg hm, show G n = n from dif_neg hn] at hmn
    · by_cases hm : ∃ p ∈ O, E p = m
      · obtain ⟨p, hp, rfl⟩ := hm
        obtain ⟨r, rfl⟩ := g.surjective p
        exact ⟨E r, hGE r (hgO' r hp)⟩
      · exact ⟨m, dif_neg hm⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, hGE, hGid⟩

end FurtherNotions

end

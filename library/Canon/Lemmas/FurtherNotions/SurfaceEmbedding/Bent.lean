/-
Embedded ribbon graphs over a surface changed near an unattached base of a ribbon.
-/
import Canon.Lemmas.FurtherNotions.SurfaceEmbedding.Basic

/-!
# A ribbon changed near an unattached base

A ribbon of an embedded ribbon graph over a surface can be changed near an unattached base, as long
as it stays embedded and framed there and in a set that the rest of the graph does not meet.

## Main results

* `FurtherNotions.SurfaceEmbedding.IsEmbedding.bent`: the changed graph is embedded.
-/

open FurtherNotions FurtherNotions.SurfaceDeformation
open Set CategoryTheory MonoidalCategory Function Bundle TopologicalSpace RibbonGraphB
open RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.SurfaceEmbedding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {Γ : RibbonGraphB}
  {x : Γ.Colouring C} {γ : Fin Γ.ribbons → ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
  {κ : Fin Γ.coupons → ℝ × ℝ → M × ℝ}

/-- **A ribbon changed near an unattached base.** Let the ribbon `r₀` of an embedded ribbon graph
have an unattached base at its end `e₀`.  A framed curve `γ'` that is this ribbon at the distance
`w₁` from the end and at the end itself can take its place, if near the end it is embedded and
framed and stays in a set `N` that meets the graph near this end only. -/
theorem IsEmbedding.bent (h : IsEmbedding U A B x γ ν κ) {r₀ : Fin Γ.ribbons} {e₀ : Bool}
    (hfree : Γ.IsFree (r₀, e₀)) {γ' : ℝ → M × ℝ} {ν' : ℝ → ℝ × ℝ × ℝ}
    (hγ' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s => (γ' s).1) ∧ ContDiff ℝ ∞ fun s => (γ' s).2)
    (hν' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨(γ' s).1, ((ν' s).1, (ν' s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧
        ContDiff ℝ ∞ fun s => (ν' s).2.2)
    {w₁ w₀ : ℝ} (hw : w₁ < w₀) (hw₀ : w₀ < 1) {N : Set (M × ℝ)}
    (hN : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r s ∈ N → r = r₀ ∧ |s - level e₀| < w₀)
    (hNc : ∀ c, ∀ q ∈ unitSquare, κ c q ∉ N)
    (hγe : γ' (level e₀) = γ r₀ (level e₀)) (hνe : ν' (level e₀) = ν r₀ (level e₀))
    (hfar : ∀ s, w₁ ≤ |s - level e₀| → γ' s = γ r₀ s ∧ ν' s = ν r₀ s)
    (hinj : InjOn γ' {s | s ∈ Icc (0 : ℝ) 1 ∧ |s - level e₀| < w₀})
    (hN' : ∀ s ∈ Icc (0 : ℝ) 1, |s - level e₀| ≤ w₁ → γ' s ∈ N)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, |s - level e₀| ≤ w₁ → s ≠ level e₀ →
      (γ' s).1 ∈ U ∧ (γ' s).2 ∈ Ioo (0 : ℝ) 1)
    (hind : ∀ s ∈ Icc (0 : ℝ) 1, |s - level e₀| ≤ w₁ →
      LinearIndependent ℝ ![spaceDeriv γ' s 1, ν' s]) :
    IsEmbedding U A B x (update γ r₀ γ') (update ν r₀ ν') κ := by
  set δ : Fin Γ.ribbons → ℝ → M × ℝ := update γ r₀ γ' with hδ
  set μ : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ := update ν r₀ ν' with hμ
  have hδ₀ : δ r₀ = γ' := update_self _ _ _
  have hμ₀ : μ r₀ = ν' := update_self _ _ _
  have hδ₁ (r) (hr : r ≠ r₀) : δ r = γ r := update_of_ne hr _ _
  have hμ₁ (r) (hr : r ≠ r₀) : μ r = ν r := update_of_ne hr _ _
  -- away from the end nothing has changed
  have hold (r) (s : ℝ) (h : r = r₀ → w₁ ≤ |s - level e₀|) : δ r s = γ r s ∧ μ r s = ν r s := by
    by_cases hr : r = r₀
    · subst hr
      rw [hδ₀, hμ₀]
      exact hfar s (h rfl)
    · rw [hδ₁ r hr, hμ₁ r hr]
      exact ⟨rfl, rfl⟩
  have hgerm (r) (s : ℝ) (h : r = r₀ → w₁ < |s - level e₀|) :
      δ r =ᶠ[𝓝 s] γ r ∧ μ r =ᶠ[𝓝 s] ν r := by
    have hev : ∀ᶠ y in 𝓝 s, r = r₀ → w₁ ≤ |y - level e₀| := by
      by_cases hr : r = r₀
      · exact (((continuous_abs.comp (continuous_sub_right (level e₀))).tendsto s).eventually
          (lt_mem_nhds (h hr))).mono fun y hy _ => (show w₁ < |y - level e₀| from hy).le
      · exact Filter.Eventually.of_forall fun y hy => absurd hy hr
    exact ⟨hev.mono fun y hy => (hold r y hy).1, hev.mono fun y hy => (hold r y hy).2⟩
  have hend (e : Bool) (he : e ≠ e₀) : w₁ < |level e - level e₀| := by
    have : |level e - level e₀| = 1 := by
      cases e <;> cases e₀ <;> simp [level] at he ⊢
    rw [this]
    exact hw.trans hw₀
  have hends (b : Fin Γ.ribbons × Bool) (hb : b ≠ (r₀, e₀)) :
      δ b.1 =ᶠ[𝓝 (level b.2)] γ b.1 ∧ μ b.1 =ᶠ[𝓝 (level b.2)] ν b.1 :=
    hgerm b.1 _ fun hr => hend b.2 fun he => hb (Prod.ext hr he)
  have hlevel (b : Fin Γ.ribbons × Bool) :
      δ b.1 (level b.2) = γ b.1 (level b.2) ∧ μ b.1 (level b.2) = ν b.1 (level b.2) := by
    by_cases hb : b = (r₀, e₀)
    · subst hb
      rw [hδ₀, hμ₀]
      exact ⟨hγe, hνe⟩
    · exact ⟨(hends b hb).1.eq_of_nhds, (hends b hb).2.eq_of_nhds⟩
  refine ⟨fun r => ?_, fun r => ?_, h.plaque_contMDiff, fun r s hs => ?_, h.plaque_immersion,
    h.plaque_upward, fun r hr => ?_, ?_, h.plaque_injective, fun r c s q hs hq heq => ?_,
    fun c top => ?_, fun top a ha => ?_, fun b hb => ?_, fun r s hs hf => ?_, h.plaque_mem⟩
  · by_cases hr : r = r₀
    · subst hr
      rw [hδ₀]
      exact hγ'
    · rw [hδ₁ r hr]
      exact h.strand_contMDiff r
  · by_cases hr : r = r₀
    · subst hr
      rw [hδ₀, hμ₀]
      exact hν'
    · rw [hδ₁ r hr, hμ₁ r hr]
      exact h.framing_contMDiff r
  · by_cases h1 : r = r₀ ∧ |s - level e₀| ≤ w₁
    · obtain ⟨rfl, h1⟩ := h1
      rw [hδ₀, hμ₀]
      exact hind s hs h1
    · obtain ⟨h2, h3⟩ := hgerm r s fun hr => not_le.1 fun h' => h1 ⟨hr, h'⟩
      rw [spaceDeriv_congr h2, h3.eq_of_nhds]
      exact h.framing_independent r s hs
  · have hne : r ≠ r₀ := by
      rintro rfl
      exact absurd hfree.1 (by simp [hr])
    rw [hδ₁ r hne, hμ₁ r hne]
    exact h.annular_periodic r hr
  · -- distinct parameters give distinct points
    have key (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hsw : |s - level e₀| ≤ w₁) (r') (s' : ℝ)
        (hs' : s' ∈ Icc (0 : ℝ) 1) (heq : δ r₀ s = δ r' s') : r₀ = r' ∧ s = s' := by
      have hin : δ r' s' ∈ N := by
        rw [← heq, hδ₀]
        exact hN' s hs hsw
      have hr : r' = r₀ ∧ |s' - level e₀| < w₀ := by
        by_cases h' : r' = r₀ ∧ |s' - level e₀| ≤ w₁
        · exact ⟨h'.1, h'.2.trans_lt hw⟩
        · refine hN r' s' hs' ?_
          rwa [← (hold r' s' fun hr => (not_le.1 fun h'' => h' ⟨hr, h''⟩).le).1]
      obtain ⟨rfl, hw'⟩ := hr
      rw [hδ₀] at heq
      exact ⟨rfl, hinj ⟨hs, hsw.trans_lt hw⟩ ⟨hs', hw'⟩ heq⟩
    intro r r' s s' hs hs' heq
    by_cases h1 : r = r₀ ∧ |s - level e₀| ≤ w₁
    · obtain ⟨rfl, h1⟩ := h1
      obtain ⟨h2, h3⟩ := key s hs h1 r' s' hs' heq
      exact ⟨h2, Or.inl h3⟩
    by_cases h2 : r' = r₀ ∧ |s' - level e₀| ≤ w₁
    · obtain ⟨rfl, h2⟩ := h2
      obtain ⟨h3, h4⟩ := key s' hs' h2 r s hs heq.symm
      exact ⟨h3.symm, Or.inl h4.symm⟩
    rw [(hold r s fun hr => (not_le.1 fun h' => h1 ⟨hr, h'⟩).le).1,
      (hold r' s' fun hr => (not_le.1 fun h' => h2 ⟨hr, h'⟩).le).1] at heq
    exact h.strand_injective r r' s s' hs hs' heq
  · by_cases h1 : r = r₀ ∧ |s - level e₀| ≤ w₁
    · obtain ⟨rfl, h1⟩ := h1
      refine absurd ?_ (hNc c q hq)
      rw [← heq, hδ₀]
      exact hN' s hs h1
    · rw [(hold r s fun hr => (not_le.1 fun h' => h1 ⟨hr, h'⟩).le).1] at heq
      exact h.strand_plaque r c s q hs hq heq
  · obtain ⟨xs, h1, h2, h3⟩ := h.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    obtain ⟨h4, h5⟩ := hends b fun hb => hfree.2 c top (hb ▸ (List.of_mem_zip hbx).1)
    exact isSurfaceLegAt_congr (h3.2 hbx) h4 h5.eq_of_nhds
  · obtain ⟨b, hb, heq⟩ := h.boundary_covered top a ha
    exact ⟨b, hb, (hlevel b).1.trans heq⟩
  · obtain ⟨top, a, ha, h1, h2, h3, h4⟩ := h.free_end b hb
    exact ⟨top, a, ha, h1, h2, (hlevel b).1.trans h3, (hlevel b).2.trans h4⟩
  · by_cases h1 : r = r₀ ∧ |s - level e₀| ≤ w₁
    · obtain ⟨rfl, h1⟩ := h1
      rw [hδ₀]
      exact hmem s hs h1 (hf e₀ hfree)
    · rw [(hold r s fun hr => (not_le.1 fun h' => h1 ⟨hr, h'⟩).le).1]
      exact h.strand_mem r s hs hf

/-! ### An unattached base along an isotopy -/

section

variable {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
  {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ} [T2Space M]

/-- An unattached base stays at one point of the bottom or the top along an isotopy, with one
framing. -/
theorem exists_free_end_of_family (hs : IsSmoothFamily univ γ ν κ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, IsEmbedding U A B x (fun r s => γ r (t, s)) (fun r s => ν r (t, s))
      fun c q => κ c (t, q))
    {b : Fin Γ.ribbons × Bool} (hb : Γ.IsFree b) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, ∀ t ∈ Icc (0 : ℝ) 1,
      γ b.1 (t, level b.2) = (a.1.proj, level top) ∧
        ν b.1 (t, level b.2) = ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0) := by
  set F : Set (M × ℝ) := ⋃ top : Bool,
    (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool => ((a.1.proj, level top) : M × ℝ)) ''
      (if top then B else A).pts with hF
  have hfin : F.Finite := finite_iUnion fun top => Set.Finite.image _ (if top then B else A).finite
  have hmaps : MapsTo (fun t => γ b.1 (t, level b.2)) (Icc 0 1) F := by
    intro t ht
    obtain ⟨top, a, ha, -, -, h, -⟩ := (hE t ht).free_end b hb
    exact mem_iUnion.2 ⟨top, a, ha, h.symm⟩
  have hc : Continuous fun t : ℝ => γ b.1 (t, level b.2) :=
    (continuous_strand_of_family hs b.1).comp (continuous_id.prodMk continuous_const)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨top, a, ha, -, -, h1, h2⟩ := (hE 0 h0).free_end b hb
  refine ⟨top, a, ha, fun t ht => ?_⟩
  have h3 : γ b.1 (t, level b.2) = (a.1.proj, level top) :=
    (isPreconnected_Icc.constant_of_mapsTo hfin.isDiscrete hc.continuousOn hmaps ht h0).trans h1
  obtain ⟨top', a', ha', -, -, h4, h5⟩ := (hE t ht).free_end b hb
  have h6 := h4.symm.trans h3
  obtain rfl := level_injective (congrArg Prod.snd h6)
  obtain rfl := SurfaceBoundary.position_injective _ a' ha' a ha (congrArg Prod.fst h6)
  exact ⟨h3, h5⟩

/-- The point of an unattached base has a neighbourhood that meets the graphs of an isotopy only
near this base. -/
theorem exists_base_neighbourhood (hs : IsSmoothFamily univ γ ν κ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, IsEmbedding U A B x (fun r s => γ r (t, s)) (fun r s => ν r (t, s))
      fun c q => κ c (t, q))
    {r : Fin Γ.ribbons} {e top : Bool} (hb : Γ.IsFree (r, e)) {y : M × ℝ} (hy : y.2 = level top)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, γ r (t, level e) = y) {w : ℝ} (hw : 0 < w) :
    ∃ N : Set (M × ℝ), IsOpen N ∧ y ∈ N ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ r', ∀ s ∈ Icc (0 : ℝ) 1, γ r' (t, s) ∈ N → r' = r ∧ |s - level e| < w) ∧
        ∀ c, ∀ q ∈ unitSquare, κ c (t, q) ∉ N := by
  set I : Fin Γ.ribbons → Set (ℝ × ℝ) := fun r' =>
    (Icc 0 1 ×ˢ Icc 0 1) ∩ {p | r' = r → w ≤ |p.2 - level e|} with hI
  have hIc (r') : IsCompact (I r') := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    by_cases h : r' = r
    · simp only [h, forall_const]
      exact isClosed_le continuous_const (continuous_snd.sub continuous_const).abs
    · simp [h]
  have hK : IsCompact ((⋃ r', γ r' '' I r') ∪ ⋃ c, κ c '' (Icc 0 1 ×ˢ unitSquare)) :=
    (isCompact_iUnion fun r' => (hIc r').image (continuous_strand_of_family hs r')).union
      (isCompact_iUnion fun c => (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
        (continuous_plaque_of_family hs c))
  refine ⟨_, hK.isClosed.isOpen_compl, ?_, fun t ht => ⟨fun r' s hs' h => ?_, fun c q hq h => ?_⟩⟩
  · rintro (h | h)
    · obtain ⟨r', ⟨t, s⟩, ⟨⟨ht, hs'⟩, hw'⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨h1, h2⟩ := (hE t ht).strand_injective r' r s (level e) hs' (level_mem_Icc e)
        (h.trans (hend t ht).symm)
      rcases h2 with h2 | ⟨h2, -⟩
      · have := hw' h1
        simp only [h2, sub_self, abs_zero] at this
        exact absurd this (not_le.2 hw)
      · subst h1
        exact absurd (hb.1.symm.trans h2) (by simp)
    · obtain ⟨c, ⟨t, q⟩, ⟨ht, hq⟩, h⟩ := mem_iUnion.1 h
      have h1 := ((hE t ht).plaque_mem c q hq).2
      have h2 : (κ c (t, q)).2 = level top := (congrArg Prod.snd h).trans hy
      exact level_notMem_openUnit top (h2 ▸ h1)
  · by_contra hcon
    refine h (Or.inl (mem_iUnion.2 ⟨r', (t, s), ⟨⟨ht, hs'⟩, fun hr => ?_⟩, rfl⟩))
    exact not_lt.1 fun h1 => hcon ⟨hr, h1⟩
  · exact h (Or.inr (mem_iUnion.2 ⟨c, (t, q), ⟨ht, hq⟩, rfl⟩))

end

end FurtherNotions.SurfaceEmbedding

end

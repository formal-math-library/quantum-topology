/-
Points of a link moved off the middle sphere of a neck.
-/
import Canon.Lemmas.Manifold.CarriedIsotopy
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.LinkNecks

/-!
# Sliding along a neck

A link runs through a neck along an axis.  An isotopy along the neck preserves the link and moves
finitely many points off the middle sphere.

## Main results

* `FurtherNotions.KnotFloer.IsLinkNecks.exists_slide`.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

/-- An isotopy of the standard neck along the time moves any sphere to the middle. -/
private theorem exists_neckIsotopy {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1) :
    ∃ ψ : ℝ → (ℝ × S2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × S2),
      Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 2)) ψ ∧
      (∀ t q, (ψ t q).2 = q.2 ∧ (q.1 ∈ Ioo (-1 : ℝ) 1 → (ψ t q).1 ∈ Ioo (-1 : ℝ) 1)) ∧
      (∃ C, IsClosed C ∧ C ⊆ Ioo (-1 : ℝ) 1 ×ˢ univ ∧ ∀ t, ∀ q ∉ C, ψ t q = q) ∧
      ∀ v, ψ 1 (s₀, v) = (0, v) := by
  obtain ⟨Θ, hΘ, h1⟩ := Manifold.exists_isSupportedFamily_apply_eq (E := ℝ) isOpen_Ioo
    isPreconnected_Ioo hs₀ (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by simp)
  obtain ⟨hs, h0, ⟨Θ', hs', hinv⟩, C, hC, hCI, hΘC⟩ := id hΘ
  have hc : ∀ {Φ : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (uncurry Φ) → ∀ t,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Φ t) := fun h t =>
    (h.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  let φ (t : ℝ) : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := Θ t
      invFun := Θ' t
      left_inv := fun x => (hinv t x).1
      right_inv := fun x => (hinv t x).2
      contMDiff_toFun := hc hs t
      contMDiff_invFun := hc hs' t }
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => φ p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hs.contMDiff
  have hfix : ∀ t, ∀ q ∉ C ×ˢ (univ : Set S2), (Θ t q.1, q.2) = q := fun t q hq =>
    Prod.ext (hΘC t _ fun h => hq ⟨h, mem_univ _⟩) rfl
  exact ⟨fun t => (φ t).prodCongr (Diffeomorph.refl _ _ _),
    ⟨(hφ.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd), Diffeomorph.ext fun q => Prod.ext (h0 q.1) rfl, C ×ˢ univ,
      hC.prod isCompact_univ, hfix⟩,
    fun t q => ⟨rfl, fun hq => hΘ.mapsTo t hq⟩,
    ⟨C ×ˢ univ, hC.isClosed.prod isClosed_univ, prod_mono_left hCI, hfix⟩,
    fun v => Prod.ext h1 rfl⟩

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace V3 N] {i : N → M} {G : Unit → ℝ × S2 → N} {b : Unit → Bool → V3 → M} {l l' : ℕ}
  {L : Knot.Link (𝓡 3) M l} {L' : Knot.Link (𝓡 3) N l'}

/-- **Finitely many points are moved off the middle sphere** of a neck by an isotopy that preserves
the link. -/
theorem IsLinkNecks.exists_slide (h : IsLinkNecks i G b L L') {F : Set N} (hF : F.Finite) :
    ∃ Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Manifold.IsCompactlySupportedIsotopy (𝓡 3) Φ ∧
      (∀ t x, Φ t x ∈ L'.carrier ↔ x ∈ L'.carrier) ∧ ∀ x ∈ F, Φ 1 x ∉ middles G := by
  let W : Set (ℝ × S2) := Ioo (-1) 1 ×ˢ univ
  have hGi : InjOn (G ()) W := fun q hq q' hq' e => (h.eq_of_neck_eq () () q q' hq.1 hq'.1 e).2
  obtain ⟨s₀, hs₀, hsF⟩ : ∃ s₀ ∈ Ioo (-1 : ℝ) 1, ∀ v, G () (s₀, v) ∉ F := by
    have hfin : (W ∩ G () ⁻¹' F).Finite :=
      .of_finite_image (hF.subset (image_subset_iff.2 inter_subset_right))
        (hGi.mono inter_subset_left)
    obtain ⟨s₀, hs₀, hsF⟩ := (Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).exists_notMem_finite
      (hfin.image Prod.fst)
    exact ⟨s₀, hs₀, fun v hv => hsF ⟨(s₀, v), ⟨⟨hs₀, mem_univ _⟩, hv⟩, rfl⟩⟩
  obtain ⟨ψ, hψ, hψ₂, ⟨C, hC, hCW, hψC⟩, hψ₀⟩ := exists_neckIsotopy hs₀
  obtain ⟨Φ, hΦ, hΦW, hΦo⟩ := hψ.exists_carried (q := G ()) (isOpen_Ioo.prod isOpen_univ)
    (fun z hz => h.isLocalDiffeomorphAt_neck () z hz.1) hGi hC hCW hψC
  refine ⟨Φ, hΦ, fun t x => ?_, fun x hx hm => ?_⟩
  · by_cases hx : x ∈ G () '' W
    · obtain ⟨⟨s, v⟩, hq, rfl⟩ := hx
      obtain ⟨h₁, h₂⟩ := hψ₂ t (s, v)
      rw [hΦW t _ hq, ← Prod.mk.eta (p := ψ t (s, v)), h₁, h.neck_mem_carrier_iff (h₂ hq.1),
        h.neck_mem_carrier_iff hq.1]
    · rw [hΦo t x fun z hz e => (hx ⟨z, hz, e⟩).elim]
  · obtain ⟨⟨⟩, ⟨t, v⟩, ⟨rfl, -⟩, e⟩ := mem_iUnion.1 hm
    rw [← hψ₀ v, ← hΦW 1 _ ⟨hs₀, mem_univ _⟩] at e
    exact hsF v ((Φ 1).injective e ▸ hx)

end FurtherNotions.KnotFloer

/-
Smooth framings of the ribbons of a path of diagrams.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.FamilyFraming
import Canon.Lemmas.RibbonGraph.Surface.Generic.Path

/-!
# Framings of paths of diagrams

The curves of a path of diagrams over a surface (`RibbonGraphB.IsDiagramPath`) have no framings.
There are framings of all the ribbons which depend smoothly on the time and make the path a family
of ribbon diagrams: normals which are on the front side of a coupon at an attached base, constant
near a free base and periodic along an annulus.

## Main results

* `Published2.Links.RibbonGraph.exists_pathFraming`: the framings.
-/

open Set Filter Function TopologicalSpace RibbonGraphB FurtherNotions.SurfaceDeformation
open Published2.Links.SkeinCategory
open scoped ContDiff Topology Manifold

noncomputable section

namespace Published2.Links.RibbonGraph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {Γ : RibbonGraphB} {U : Opens M} {γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ}
  {κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The partial derivatives of an immersed square are independent. -/
theorem linearIndependent_of_injective_spaceDeriv {k : ℝ × ℝ → M × ℝ} {q : ℝ × ℝ}
    (h : Injective (spaceDeriv k q)) :
    LinearIndependent ℝ ![spaceDeriv k q (1, 0), spaceDeriv k q (0, 1)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [← spaceDeriv_add_smul, ← zero_smul ℝ (spaceDeriv k q 0), ← spaceDeriv_smul] at hab
  simpa [Prod.ext_iff] using h hab

/-- Near an end of a ribbon that is no annulus, a path of diagrams has smooth normals that are a
framing there. -/
theorem exists_endFraming [T2Space M] (h : IsDiagramPath Γ U γ κ) {r : Fin Γ.ribbons}
    (hr : Γ.annular r = false) (e : Bool) :
    ∃ W : ℝ × ℝ → ℝ × ℝ × ℝ, (∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (t, level e),
        IsSmoothAlongAt (fun z : ℝ × ℝ => γ z.1 r z.2) W univ z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![spaceDeriv (γ t r) (level e) 1, W (t, level e)]) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ c top, (r, e) ∈ Γ.legs c top → ∀ x ∈ Ioo (0 : ℝ) 1,
        γ t r (level e) = κ t c (x, level top) →
          0 < det3 (spaceDeriv (κ t c) (x, level top) (1, 0))
            (spaceDeriv (κ t c) (x, level top) (0, 1)) (W (t, level e))) ∧
      (Γ.IsFree (r, e) → ∀ t ∈ Icc (0 : ℝ) 1, W (t, level e) = (1, 0, 0) ∧
        ∀ᶠ s in 𝓝[Icc 0 1] (level e), W (t, s) = (1, 0, 0)) := by
  have hf := h.strand_contMDiff r
  by_cases hfree : Γ.IsFree (r, e)
  · obtain ⟨top, m, -, hm⟩ := h.free_end (r, e) hfree
    obtain ⟨W, hW⟩ := exists_isSmoothAlongAt_const (contMDiff_space_iff.1 hf).1 m (1, 0, 0)
    have hm1 : ∀ t ∈ Icc (0 : ℝ) 1, (γ t r (level e)).1 = m := fun t ht =>
      congrArg Prod.fst (hm t ht).1
    refine ⟨W, fun t ht => (hW (t, level e) (hm1 t ht)).1, fun t ht => ?_,
      fun t _ c top hl => absurd hl (hfree.2 c top), fun _ t ht =>
        ⟨(hW (t, level e) (hm1 t ht)).2, ?_⟩⟩
    · have h1 : (spaceDeriv (γ t r) (level e) 1).2.2 ≠ 0 := by
        change fderiv ℝ (fun s => (γ t r s).2) (level e) 1 ≠ 0
        rw [fderiv_apply_one_eq_deriv]
        exact (hm t ht).2
      rw [(hW (t, level e) (hm1 t ht)).2]
      refine (LinearIndependent.pair_iff' fun h0 => h1 (by rw [h0]; rfl)).2 fun k hk => ?_
      have h2 : k * (spaceDeriv (γ t r) (level e) 1).2.2 = 0 := congrArg (fun v => v.2.2) hk
      rw [(mul_eq_zero.1 h2).resolve_right h1, zero_smul] at hk
      exact zero_ne_one (congrArg Prod.fst hk)
    · filter_upwards [h.vertical_end (r, e) hfree t ht] with s hs
      exact (hW (t, s) (hs.trans (hm1 t ht))).2
  · obtain ⟨c, top, hl⟩ : ∃ c top, (r, e) ∈ Γ.legs c top := by
      by_contra hcon
      exact hfree ⟨hr, fun c top hl => hcon ⟨c, top, hl⟩⟩
    choose! x hx hxe hxd using fun t (ht : t ∈ Icc (0 : ℝ) 1) => h.leg t ht c top (r, e) hl
    have huniq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c' top', ∀ y ∈ Icc (0 : ℝ) 1,
        γ t r (level e) = κ t c' (y, level top') → c' = c ∧ top' = top ∧ y = x t := by
      intro t ht c' top' y hy hxy
      obtain ⟨h1, h2⟩ := h.plaque_injective t ht c' c (y, level top') ⟨hy, level_mem_Icc _⟩
        (x t, level top) ⟨Ioo_subset_Icc_self (hx t ht), level_mem_Icc _⟩
        (hxy.symm.trans (hxe t ht))
      exact ⟨h1, level_injective (congrArg Prod.snd h2), congrArg Prod.fst h2⟩
    have hk := h.plaque_contMDiff c
    have hkd : ∀ t q v, spaceDeriv (κ t c) q v =
        spaceDeriv (fun z : ℝ × ℝ × ℝ => κ z.1 c z.2) (t, q) (0, v) := fun t q v =>
      spaceDeriv_slice (g := fun z : ℝ × ℝ × ℝ => κ z.1 c z.2) hk t q v
    have hi : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![spaceDeriv (κ t c) (x t, level top) (1, 0), spaceDeriv (κ t c) (x t, level top) (0, 1)] :=
      fun t ht => linearIndependent_of_injective_spaceDeriv (h.plaque_immersion t ht c _
        ⟨Ioo_subset_Icc_self (hx t ht), level_mem_Icc _⟩)
    obtain ⟨W, hW, hpos⟩ := exists_isSmoothAlongAt_front hf hk (l := level e) (l' := level top)
      (x := x) (fun t ht => ⟨Ioo_subset_Icc_self (hx t ht), hxe t ht⟩)
      (fun t ht y hy hxy => (huniq t ht c top y hy hxy).2.2) fun t ht => by
        simpa only [hkd] using hi t ht
    simp only [← hkd] at hpos
    refine ⟨W, fun t _ => Eventually.of_forall hW, fun t ht => ?_,
      fun t ht c' top' _ y hy hxy => ?_, fun h' => absurd h' hfree⟩
    · obtain ⟨a, d, -, had⟩ := hxd t ht
      refine (LinearIndependent.pair_iff'
        (h.velocity_ne t ht r _ (level_mem_Icc e))).2 fun k hk => (hpos t ht).ne' ?_
      have h1 : outward e * outward e = 1 := by cases e <;> norm_num [outward]
      have h2 : W (t, level e) = (-(k * outward e) * a) •
          spaceDeriv (κ t c) (x t, level top) (1, 0) + (-(k * outward e) * (d * outward top)) •
            spaceDeriv (κ t c) (x t, level top) (0, 1) := by
        rw [mul_smul, mul_smul, ← smul_add, ← had, smul_smul, ← hk]
        congr 1
        linear_combination (-k) * h1
      rw [h2, det3_combination]
    · obtain ⟨rfl, rfl, rfl⟩ := huniq t ht c' top' y (Ioo_subset_Icc_self hy) hxy
      exact hpos t ht

/-- **The ribbons of a path of diagrams have smooth framings.** -/
theorem exists_pathFraming [T2Space M] (h : IsDiagramPath Γ U γ κ) (r : Fin Γ.ribbons) :
    ∃ ν : ℝ × ℝ → ℝ × ℝ × ℝ, (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ,
        IsSmoothAlongAt (fun z : ℝ × ℝ => γ z.1 r z.2) ν (Icc 0 1 ×ˢ univ) z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![spaceDeriv (γ t r) s 1, ν (t, s)]) ∧
      (Γ.annular r = true → ∀ t ∈ Icc (0 : ℝ) 1, Periodic (fun s => ν (t, s)) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ e c top, (r, e) ∈ Γ.legs c top → ∀ x ∈ Ioo (0 : ℝ) 1,
        γ t r (level e) = κ t c (x, level top) →
          0 < det3 (spaceDeriv (κ t c) (x, level top) (1, 0))
            (spaceDeriv (κ t c) (x, level top) (0, 1)) (ν (t, level e))) ∧
      ∀ e, Γ.IsFree (r, e) → ∀ t ∈ Icc (0 : ℝ) 1, ν (t, level e) = (1, 0, 0) ∧
        ∀ᶠ s in 𝓝[Icc 0 1] (level e), ν (t, s) = (1, 0, 0) := by
  have hf := h.strand_contMDiff r
  have hd : ∀ t s, spaceDeriv (γ t r) s 1 =
      spaceDeriv (fun z : ℝ × ℝ => γ z.1 r z.2) (t, s) (0, 1) := fun t s =>
    spaceDeriv_slice (g := fun z : ℝ × ℝ => γ z.1 r z.2) hf t s 1
  have ha : ∀ z, IsSmoothAlongAt (fun z : ℝ × ℝ => γ z.1 r z.2)
      (fun z => spaceDeriv (fun z : ℝ × ℝ => γ z.1 r z.2) z (0, 1)) univ z := fun z =>
    isSmoothAlongAt_spaceDeriv hf (0, 1)
  have h0 : ∀ z ∈ unitSquare, spaceDeriv (fun z : ℝ × ℝ => γ z.1 r z.2) z (0, 1) ≠ 0 :=
    fun z hz => by
      rw [← hd z.1 z.2]
      exact h.velocity_ne z.1 hz.1 r z.2 hz.2
  cases hr : Γ.annular r
  · choose W hWs hWi hWl hWf using exists_endFraming h hr
    obtain ⟨n, hn, hni, δ, hδ, hnW⟩ := exists_isSmoothAlongAt_independent
      (contMDiff_space_iff.1 hf).1 ha h0 hWs fun e t ht => by
        rw [← hd]
        exact hWi e t ht
    have hnW' : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, n (t, level e) = W e (t, level e) := fun e t ht =>
      hnW e t ht _ (by simpa using hδ.le)
    refine ⟨n, fun z _ => ?_, fun t ht s hs => ?_, fun h' => Bool.noConfusion h',
      fun t ht e c top hl x hx hxe => ?_, fun e he t ht => ⟨?_, ?_⟩⟩
    · exact ⟨(hn z).1.mono (subset_univ _), (hn z).2.mono (subset_univ _)⟩
    · rw [hd]
      exact hni (t, s) ⟨ht, hs⟩
    · rw [hnW' e t ht]
      exact hWl e t ht c top hl x hx hxe
    · rw [hnW' e t ht]
      exact (hWf e he t ht).1
    · have h1 : ∀ᶠ s in 𝓝 (level e), |s - level e| < δ :=
        (continuous_id.sub continuous_const).abs.continuousAt.eventually
          (eventually_lt_nhds (by simpa using hδ))
      filter_upwards [(hWf e he t ht).2, nhdsWithin_le_nhds h1] with s hs hs'
      exact (hnW e t ht s hs'.le).trans hs
  · have hper := fun t ht => h.annular_periodic t ht r hr
    obtain ⟨ν, hν, hνp, hνi⟩ := exists_periodic_framing hf ha h0 hper fun t ht s => by
      simp only [← hd]
      have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (γ t r) :=
        hf.comp (contDiff_const.prodMk contDiff_id).contMDiff
      have h1 := spaceDeriv_comp (P := γ t r) (g := fun y => y + 1) (x := s)
        (hg.mdifferentiableAt (by simp)) ((hasFDerivAt_id s).add_const 1) 1
      rw [show (fun y => γ t r (y + 1)) = γ t r from funext (hper t ht)] at h1
      exact h1.symm
    refine ⟨ν, hν, fun t ht s hs => ?_, fun _ => hνp,
      fun t ht e c top hl => absurd hl (Γ.annular_not_leg r e c top hr),
      fun e he => absurd (he.1.symm.trans hr) Bool.false_ne_true⟩
    rw [hd]
    exact hνi (t, s) ⟨ht, hs⟩

end Published2.Links.RibbonGraph

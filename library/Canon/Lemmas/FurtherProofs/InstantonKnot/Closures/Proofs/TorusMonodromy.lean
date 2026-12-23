/-
The monodromy of an oriented mapping torus preserves the orientation of the fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KeepsSign
import Canon.Lemmas.TorusBundle.Existence

/-!
# The monodromy of topological mapping tori

Two mapping tori of one space differ by cutting along the fibre and gluing again.  So a mapping
torus of a homeomorphism of a surface is the product with the circle, cut and glued again, and if it
is an oriented manifold then the homeomorphism preserves the orientation of the surface.

## Main results

* `InstantonKnot.exists_isReglued_of_isPresentation`: the regluing.
* `InstantonKnot.homeomorphPreserves_of_isPresentation`: the orientation.
-/

open Set Topology Filter Function
open scoped Manifold ContDiff
open MappingTorusB (IsPresentation)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Topology

variable {S M N : Type*} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace N]
  {φ ψ : S ≃ₜ S} {q : S × ℝ → M} {r : S × ℝ → N}

/-- The heights between `-1` and `0` are a fundamental domain of a mapping torus. -/
theorem bijective_of_isPresentation (h : IsPresentation φ q) :
    Bijective fun x : {x : S × ℝ // x.2 ∈ Ico (0 : ℝ) (0 + 1)} => q (x.1.1, -x.1.2) :=
  ⟨(h.inv.injOn_Ico 0).injective, fun m =>
    let ⟨x, hx, hm⟩ := (h.inv.image_Ico 0).superset (mem_univ m)
    ⟨⟨x, hx⟩, hm⟩⟩

/-- A thin part of a mapping torus is a collar of the fibre. -/
theorem isOpenEmbedding_squeeze (h : IsPresentation φ q) :
    IsOpenEmbedding fun p : S × ℝ => q (p.1, squeeze (1 / 2) p.2) := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : IsOpenMap (Prod.map id (squeeze (1 / 2)) : S × ℝ → S × ℝ) :=
    IsOpenMap.id.prodMap (isLocalDiffeomorph_squeeze h0).isLocalHomeomorph.isOpenMap
  have h2 : Continuous (squeeze (1 / 2)) := (isLocalDiffeomorph_squeeze h0).contMDiff.continuous
  refine .of_continuous_injective_isOpenMap (h.continuous.comp (by fun_prop)) (fun x y hxy => ?_)
    (h.isOpenMap.comp h1)
  have hm := squeeze_mem h0
  have h3 := Prod.mk.inj (h.injOn_Ico (-1 / 2) (x₁ := (x.1, squeeze (1 / 2) x.2))
    (x₂ := (y.1, squeeze (1 / 2) y.2)) ⟨by linarith [(hm x.2).1], by linarith [(hm x.2).2]⟩
      ⟨by linarith [(hm y.2).1], by linarith [(hm y.2).2]⟩ hxy)
  exact Prod.ext h3.1 ((strictMono_squeeze h0).injective h3.2)

/-- A map of mapping tori which respects the heights between `-1` and `0` is continuous off the
fibre of height `0`. -/
theorem continuousAt_of_isPresentation (hq : IsPresentation φ q) (hr : Continuous r) {Ψ : M → N}
    (hΨ : ∀ p, ∀ t ∈ Ioc (-1 : ℝ) 0, Ψ (q (p, t)) = r (p, t)) {y : M}
    (hy : y ∉ range fun p => q (p, 0)) : ContinuousAt Ψ y := by
  obtain ⟨⟨p, t⟩, ht, rfl⟩ := (hq.image_Ico (-1)).superset (mem_univ y)
  have h1 : t ≠ -1 := by
    rintro rfl
    exact hy ⟨φ p, by simpa using hq.apply_apply_add_one p (-1)⟩
  have h2 : t ∈ Ioo (-1 : ℝ) 0 := ⟨lt_of_le_of_ne ht.1 h1.symm, by simpa using ht.2⟩
  refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) (hq.isOpenMap.nhds_le (p, t))
  rw [hΨ p t (Ioo_subset_Ioc_self h2)]
  refine (hr.tendsto (p, t)).congr' ?_
  filter_upwards [continuous_snd.continuousAt (Ioo_mem_nhds h2.1 h2.2)] with x hx
  exact (hΨ x.1 x.2 (Ioo_subset_Ioc_self hx)).symm

/-- **Two mapping tori of one space differ by a regluing.** -/
theorem exists_isReglued_of_isPresentation (hq : IsPresentation φ q) (hr : IsPresentation ψ r) :
    ∃ Ψ : M ≃ N, IsReglued (fun p => q (p.1, squeeze (1 / 2) p.2))
      (fun p => r (p.1, squeeze (1 / 2) p.2)) (φ.symm.trans ψ) Ψ := by
  let Ψ : M ≃ N := (Equiv.ofBijective _ (bijective_of_isPresentation hq)).symm.trans
    (Equiv.ofBijective _ (bijective_of_isPresentation hr))
  have hΨ : ∀ p, ∀ t ∈ Ioc (-1 : ℝ) 0, Ψ (q (p, t)) = r (p, t) := fun p t ht => by
    have h1 := Equiv.ofBijective_symm_apply_apply _ (bijective_of_isPresentation hq)
      ⟨(p, -t), neg_nonneg.2 ht.2, by linarith [ht.1]⟩
    simp only [neg_neg] at h1
    simp only [Ψ, Equiv.trans_apply, h1, Equiv.ofBijective_apply, neg_neg]
  have hΨ' : ∀ p, ∀ t ∈ Ioc (-1 : ℝ) 0, Ψ.symm (r (p, t)) = q (p, t) := fun p t ht => by
    rw [← hΨ p t ht, Equiv.symm_apply_apply]
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hm := squeeze_mem h0
  have hs := strictMono_squeeze h0
  refine ⟨Ψ, isOpenEmbedding_squeeze hq, isOpenEmbedding_squeeze hr, fun p t ht => hΨ _ _
    ⟨by linarith [(hm t).1], squeeze_zero (1 / 2) ▸ hs.monotone ht⟩, fun p t ht => ?_,
    fun y hy => continuousAt_of_isPresentation hq hr.continuous hΨ (by simpa using hy),
    fun z hz => continuousAt_of_isPresentation hr hq.continuous hΨ' (by simpa using hz)⟩
  have h1 : 0 < squeeze (1 / 2) t := squeeze_zero (1 / 2) ▸ hs ht
  have h2 := hq.apply_apply_add_one (φ.symm p) (squeeze (1 / 2) t - 1)
  have h3 := hr.apply_apply_add_one (φ.symm p) (squeeze (1 / 2) t - 1)
  rw [sub_add_cancel] at h2 h3
  rw [φ.apply_symm_apply] at h2
  exact (congrArg Ψ h2).trans ((hΨ _ _ ⟨by linarith, by linarith [(hm t).2]⟩).trans h3.symm)

end Topology

/-- **The monodromy of an oriented mapping torus preserves the orientation of the fibre.** -/
theorem homeomorphPreserves_of_isPresentation {S Y : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
    [ConnectedSpace S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (oS : Manifold.Orientation (𝓡 2) S) (oY : Manifold.Orientation (𝓡 3) Y)
    {φ : S ≃ₜ S} {q : S × ℝ → Y} (hq : IsPresentation φ q) : oS.HomeomorphPreserves oS φ := by
  obtain ⟨N, r, hr⟩ := Manifold3.exists_closedOrientedManifold_isMappingTorus (d := 2) (by simp)
    oS (f := Diffeomorph.refl (𝓡 2) S ∞) (.id oS)
  obtain ⟨Ψ, h⟩ := exists_isReglued_of_isPresentation hr.isPresentation hq
  have hp := hr.isPresentation
  have hA : (range fun p => r (p, squeeze (1 / 2) 0))ᶜ = r '' (univ ×ˢ Ioo 0 1) := by
    rw [squeeze_zero]
    ext y
    constructor
    · intro hy
      obtain ⟨⟨p, t⟩, ht, rfl⟩ := (hp.image_Ico 0).superset (mem_univ y)
      refine ⟨(p, t), ⟨trivial, lt_of_le_of_ne ht.1 ?_, by simpa using ht.2⟩, rfl⟩
      rintro rfl
      exact hy ⟨p, rfl⟩
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ ⟨p', h'⟩
      exact ht.1.ne (Prod.mk.inj (hp.injOn_Ico 0 (x₁ := (p', 0)) (by simp)
        ⟨ht.1.le, by simpa using ht.2⟩ h')).2
  have hAo : IsOpen (r '' (univ ×ˢ Ioo 0 1)) := hp.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  obtain ⟨y, hy⟩ : (r '' (univ ×ˢ Ioo 0 1)).Nonempty := by simp
  rw [← hA] at hAo hy
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 3) N.carrier, KeepsSignAt o oY Ψ y := by
    obtain ⟨c, rfl | rfl, hc⟩ := exists_signAt (o := N.orientation) (o' := oY) (by norm_num) hAo
      (fun z hz => (h.continuousAt z hz).continuousWithinAt) Ψ.injective.injOn hy
    · exact ⟨N.orientation, fun f U w b hU hf hi hw hfw hb => by
        simpa using hc f U w b hU hf hi hw hfw hb⟩
    · refine ⟨-N.orientation, fun f U w b hU hf hi hw hfw hb => ?_⟩
      have h1 := hb.neg
      rw [Manifold.Orientation.neg_neg] at h1
      simpa using hc f U w (-b) hU hf hi hw hfw h1
  exact h.homeomorphPreserves_of_isPreconnected oS (hA ▸ (isPreconnected_univ.prod
    isPreconnected_Ioo).image _ hp.continuous.continuousOn) hy ho

end FurtherProofs.InstantonKnot

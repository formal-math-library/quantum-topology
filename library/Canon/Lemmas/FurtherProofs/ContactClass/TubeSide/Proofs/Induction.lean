/-
The upper body of a splitting off a tube has a low height.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.WeakBody
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.TamingProduct
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.CutBody
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.ExactCut
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.HandleHeight
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.MeridianSlab
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.ProductHeight
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Shell

/-!
# Weak compression bodies have low heights

If the side `0 ≤ h` of a surface about the tube of a knot is, off the tube, a weak compression body
with smooth circles, then some function rises through it from the tube to the surface and has only
low critical points: the circles bound smooth slabs, the body cut along them is a product, and the
function of the product is extended over the slabs.

## Main results

* `FurtherProofs.ContactClass.exists_isLowHeight_of_isWeakCompressionBody`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

open Canon Canon.Chartwise BorderedFloer FloerTheory.BorderedUniqueness FloerAnalysis
  GaugeAnalysis.KnotExterior DualCore

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}

/-- **The induction over the circles.** -/
theorem exists_isLowHeight_of_isWeakCompressionBody
    [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior] [IsManifold (𝓡∂ 3) ∞ ↥T.exterior]
    {φ : ℝ × ℝ → ↥T.exterior} (hφ : IsBorderedStructure ((𝓡∂ 3).boundary ↥T.exterior) φ)
    (hφT : ∀ x, (φ x : X.carrier) = tubeTorus T x) {n : ℕ} {h : X.carrier → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hkh : ∀ x, levelFn T x ≤ 0 → 0 < h x) {a : Fin n → Circle → ↥T.exterior}
    {l : Fin 2 → Circle → ↥T.exterior} (ha : ∀ i, IsTwoSidedCircle h fun u => (a i u : X.carrier))
    (hW : IsWeakCompressionBody ((𝓡∂ 3).boundary ↥T.exterior) φ n {x | 0 ≤ h x} {x | h x = 0} a l)
    {j : ↥T.exterior → EuclideanSpace ℝ (Fin 3)} (hj : ContinuousOn j {x | 0 ≤ h x})
    (hj' : InjOn j {x | 0 ≤ h x}) : ∃ f, IsLowHeight (levelFn T) h f := by
  have hk := contMDiff_levelFn T
  have hkreg : ∀ x, levelFn T x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFn T) x ≠ 0 := fun x hx h0 => by
    obtain ⟨v, hv⟩ := surjective_mfderiv_levelFn T hx (1 : ℝ)
    rw [h0] at hv
    exact zero_ne_one (α := ℝ) hv
  have hbd : ∀ y : ↥T.exterior, y ∈ (𝓡∂ 3).boundary ↥T.exterior ↔ levelFn T y = 0 := fun y => by
    rw [← hφ.range_eq, mem_range_iff_of_tubeTorus hφT, levelFn_eq_zero_iff]
    simp [Knot.Tube.boundaryTorus, eq_comm]
  induction n generalizing h with
  | zero =>
    obtain ⟨P, hP⟩ := exists_product_of_injOn hφ hW hj hj'
    obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_of_isTameCompressionBody hφ hP
    let ι : ↥{x : ↥T.exterior | 0 ≤ h x} ≃ₜ {x | 0 ≤ levelFn T x ∧ 0 ≤ h x} :=
      { toFun := fun y => ⟨y.1, (mem_exterior_iff T _).1 y.1.2, y.2⟩
        invFun := fun y => ⟨⟨y.1, (mem_exterior_iff T _).2 y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact exists_isLowHeight_of_product hk hkreg hh hreg hkh (Ψ.trans ι)
      (fun p => (hbd _).symm.trans (hΨ p).1) fun p => (hΨ p).2
  | succ n ih =>
    obtain ⟨F, hFW, hF⟩ := hW.exists_disc 0
    have hγ : ∀ {γ : Circle → ↥T.exterior}, IsEmbedding γ →
        IsClosed (range fun u => (γ u : X.carrier)) := fun hγ =>
      (isCompact_range (continuous_subtype_val.comp hγ.continuous)).isClosed
    have hdisj : ∀ {γ γ' : Circle → ↥T.exterior}, Disjoint (range γ) (range γ') →
        ∀ u v, (γ u : X.carrier) ≠ γ' v := fun hd u v huv =>
      disjoint_left.1 hd (mem_range_self u) ⟨v, Subtype.ext huv.symm⟩
    let C : Set X.carrier := (⋃ i : Fin n, range fun u => (a i.succ u : X.carrier)) ∪
      ⋃ s, range fun u => (l s u : X.carrier)
    have hC : IsClosed C :=
      (isClosed_iUnion_of_finite fun i => hγ (hW.curve_isEmbedding.1 _).1).union
        (isClosed_iUnion_of_finite fun s => hγ (hW.curve_isEmbedding.2 s).1)
    obtain ⟨e, he, hek, heC, hea⟩ := (ha 0).exists_isMeridianChart hk hkreg hh hreg hkh
      (F := fun z => (F z : X.carrier)) (by fun_prop)
      (fun z => ⟨(mem_exterior_iff T _).1 (F z).2, hFW (mem_range_self z)⟩)
      (fun z u hzu => congrArg Subtype.val (hF z u hzu)) hC.isOpen_compl (by
        rintro _ ⟨u, rfl⟩ (hu | hu)
        · obtain ⟨i, v, hv⟩ := mem_iUnion.1 hu
          exact hdisj (hW.curve_disjoint.1 (Fin.succ_ne_zero i)) v u hv
        · obtain ⟨s, v, hv⟩ := mem_iUnion.1 hu
          exact hdisj (hW.curve_disjoint.2.1 0 s) u v hv.symm)
    obtain ⟨τ, hτ, hsub⟩ := exists_slab_subset e.open_source he.disc_subset
    replace hsub := hsub τ le_rfl
    obtain ⟨h₁, hcut, hex⟩ := exists_exact_cut hh hreg he hτ hsub
    have hS : IsCompact (e '' slab τ) :=
      (isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hsub)
    have hkS : ∀ x, levelFn T x ≤ 0 → x ∉ e '' slab τ := by
      rintro _ hx ⟨p, hp, rfl⟩
      exact (hek _ (e.map_source (hsub hp))).not_ge hx
    have hk₁ : ∀ x, levelFn T x ≤ 0 → 0 < h₁ x := fun x hx =>
      (hcut.pos_iff x (hkS x hx)).2 (hkh x hx)
    have hle : ∀ x, 0 ≤ h₁ x → 0 ≤ h x := fun x hx => by
      by_cases hxS : x ∈ e '' slab τ
      · obtain ⟨p, hp, rfl⟩ := hxS
        have hm : 0 ≤ handleModel τ p := hx.eq_or_lt.elim
          (fun h0 => ((hcut.eq_zero_iff_chart p (hsub hp)).1 h0.symm).ge)
          fun h0 => ((hcut.pos_iff_chart p (hsub hp)).1 h0).le
        have h1 : ‖p.1‖ ≤ 1 := by nlinarith [handleModel_le τ p, norm_nonneg p.1]
        exact h1.eq_or_lt.elim (fun h1 => ((he.eq_zero_iff p (hsub hp)).2 h1).ge)
          fun h1 => ((he.pos_iff p (hsub hp)).2 h1).le
      · exact hx.eq_or_lt.elim (fun h0 => ((hcut.eq_zero_iff x hxS).1 h0.symm).ge)
          fun h0 => ((hcut.pos_iff x hxS).1 h0).le
    have hrim : ∀ p ∈ e.source, ‖p.1‖ = 1 → (∀ i u, e p ≠ a (Fin.succ i) u) ∧ ∀ s u, e p ≠ l s u :=
      fun p hp hp1 => ⟨fun i u hu => heC p hp hp1 (.inl (mem_iUnion.2 ⟨i, u, hu.symm⟩)),
        fun s u hu => heC p hp hp1 (.inr (mem_iUnion.2 ⟨s, u, hu.symm⟩))⟩
    obtain ⟨f, hf⟩ := ih hcut.contMDiff hcut.regular hk₁ (fun i => (ha i.succ).congr hS.isClosed
      (fun u => by
        rintro ⟨p, hp, hpu⟩
        refine (hrim p (hsub hp) ((he.eq_zero_iff p (hsub hp)).1 ?_)).1 i u hpu
        rw [hpu]
        exact (hW.curve_isEmbedding.1 i.succ).2 (mem_range_self u)) fun x hx =>
          (hcut.eq_zero_iff x hx).2)
      (isWeakCompressionBody_of_isHandleCut hφ hW he hcut
        (fun x hx => ⟨⟨x, (mem_exterior_iff T _).2 (hek x hx).le⟩, rfl,
          fun hb => (hek x hx).ne' ((hbd _).1 hb)⟩) hea (fun i u p hp hp1 => (hrim p hp hp1).1 i u)
        fun s u p hp hp1 => (hrim p hp hp1).2 s u)
      (hj.mono fun x hx => hle _ hx) (hj'.mono fun x hx => hle _ hx)
    exact IsLowHeight.exists_of_isHandleCut hk hh hreg he hcut hex hk₁ hf

end FurtherProofs.ContactClass

end

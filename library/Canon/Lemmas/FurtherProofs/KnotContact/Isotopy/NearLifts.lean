/-
Lifts of diffeomorphisms near the identity, and limits that do not depend on a parameter.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Composite
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.SmoothCalculus

/-!
# Lifts of diffeomorphisms near the identity

The cotangent lifts of diffeomorphisms that tend to the identity nearly keep the lengths of all
covectors.  A structure may be seen at any scale, so functions of a length depend on a scale that
need not converge.  If it can be taken from a compact set and does not matter in the limit, they
converge.

## Main results

* `KnotContact.eventually_norm_cotangentLift`: the lengths of covectors.
* `KnotContact.IsSmoothLimit.comp_param`: limits that do not depend on a parameter.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace KnotContact

open Compactness

/-- The lifts of diffeomorphisms near the identity nearly keep the lengths of covectors. -/
theorem eventually_norm_cotangentLift {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {R : ℝ}
    (hR : ∀ n q, R ≤ ‖q‖ → φ n q = q) (h : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id)
    {a b : ℝ} (ha : a < 1) (hb : 1 < b) : ∀ᶠ n in atTop, ∀ x : Phase, x.2 ≠ 0 →
      a * ‖x.2‖ < ‖(cotangentLift (φ n) x).2‖ ∧ ‖(cotangentLift (φ n) x).2‖ < b * ‖x.2‖ := by
  have hK : IsCompact (closedBall (0 : Space) R ×ˢ sphere (0 : Space) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have h1 := (tendstoSmoothlyOn_cotangentLift h).tendstoLocallyUniformlyOn
  rw [inter_univ] at h1
  have h2 := eventually_forall_of_isCompact hK
    (p := fun n x => ‖(cotangentLift (φ n) x).2‖ ∈ Ioo a b) fun x hx =>
      (((tendsto_prod_nhdsWithin h1 continuousOn_id (mem_univ x)).mono_left
        (prod_mono le_rfl (nhdsWithin_mono x (subset_univ _)))).snd_nhds.norm).eventually
          (Ioo_mem_nhds (by simpa [mem_sphere_zero_iff_norm.1 hx.2])
            (by simpa [mem_sphere_zero_iff_norm.1 hx.2]))
  filter_upwards [h2] with n hn x hx
  have hr := norm_pos_iff.2 hx
  rcases le_or_gt ‖x.1‖ R with h3 | h3
  · have h4 := hn (scaleFibre ‖x.2‖⁻¹ x) ⟨by simpa [scaleFibre] using h3,
      by simp [scaleFibre, norm_smul, hr.ne']⟩
    rw [cotangentLift_scaleFibre, scaleFibre, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul,
      mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr] at h4
    exact h4
  · have h4 : φ n =ᶠ[𝓝 x.1] id := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h3)] with q hq using
        hR n q hq.le
    rw [(cotangentLift_eventuallyEq h4).eq_of_nhds]
    exact ⟨mul_lt_of_lt_one_left hr ha, lt_mul_of_one_lt_left hr hb⟩

/-- Functions of a parameter in a compact set that does not matter in the limit. -/
theorem IsSmoothLimit.comp_param {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {A : Set E}
    {B : Set F} {f : ℕ → E → F} {f₀ : E → F} (hf : IsSmoothLimit A f f₀) {H : ℝ → F → G}
    {U Q : Set ℝ} (hU : IsOpen U) (hB : IsOpen B)
    (hH : ContDiffOn ℝ ∞ (fun y : ℝ × F => H y.1 y.2) (U ×ˢ B)) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hm : ∀ n, MapsTo (f n) A B) (hm₀ : MapsTo f₀ A B) {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Q) {g : E → G}
    (hg : ∀ t ∈ Q, ∀ x ∈ A, H t (f₀ x) = g x) :
    IsSmoothLimit A (fun n x => H (s n) (f n x)) g := by
  have hHt (t : ℝ) (ht : t ∈ Q) : ContDiffOn ℝ ∞ (H t) B :=
    hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => ⟨hQU ht, hy⟩
  have hgA : ContDiffOn ℝ ∞ g A := ((hHt _ (hs 0)).comp hf.contDiffOn_lim hm₀).congr fun x hx =>
    (hg _ (hs 0) x hx).symm
  refine ⟨hf.isOpen, fun n => (hHt _ (hs n)).comp (hf.contDiffOn n) (hm n), hgA,
    (tendstoSmoothlyOn_iff hf.isOpen hgA).2 fun x hx k => tendsto_of_subseq_tendsto fun y hy => ?_⟩
  obtain ⟨t, ht, φ, hφ, hlim⟩ := hQ.tendsto_subseq fun i => hs (y i).1
  have hy' := hy.comp hφ.tendsto_atTop
  have h1 : IsSmoothLimit B (fun i => H (s (y (φ i)).1)) (H t) :=
    ⟨hB, fun i => hHt _ (hs _), hHt t ht, tendstoSmoothlyOn_family hU hB hH (hQU ht) hlim⟩
  have h2 : IsSmoothLimit A (fun i => f (y (φ i)).1) f₀ :=
    ⟨hf.isOpen, fun i => hf.contDiffOn _, hf.contDiffOn_lim, hf.tendsto.comp (tendsto_fst.comp hy')⟩
  have h3 := h1.comp h2 (fun i => hm _) hm₀
  have h4 := ((tendstoSmoothlyOn_iff hf.isOpen h3.contDiffOn_lim).1 h3.tendsto x hx k).comp
    (tendsto_id.prodMk (tendsto_snd.comp hy'))
  rw [iteratedFDerivWithin_congr (hg t ht) hx] at h4
  exact ⟨φ, h4⟩

end KnotContact

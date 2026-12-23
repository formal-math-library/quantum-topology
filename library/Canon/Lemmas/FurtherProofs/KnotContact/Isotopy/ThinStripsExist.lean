/-
Thin strips of cobordisms near the trivial one exist.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.CobordismEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.FramedCylinder
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.JoinedCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LimitTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearbyChords
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Framed

/-!
# Thin strips exist

A cobordism near the trivial one has a holomorphic strip from each chord above to the near chord
below, if the chord of the limit is nondegenerate: near the cylinder over this chord there is a map
that is nearly holomorphic and has the right ends, and near this map there is a holomorphic one.

## Main result

* `KnotContact.IsNearTrivial.eventually_exists_isStrip`: the strips.
-/

open Set Filter Topology Bornology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)} {R : ℝ}
  {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {f : ℕ → Phase → ℝ} {κ : ℕ → ℝ}
  {𝒯 : Set Target} {c : LinkChord K₀ p₀} {c₀ : ∀ n, LinkChord (K n) (p n)}
  {c₁ : ∀ n, LinkChord (K' n) (p' n)}

/-- Near the origin the dilations near infinity are the identity. -/
private theorem dilation_eq {q : Fin 0 × Fin 2 ⊕ Unit → ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (Gluing.discMotion (Fin.elim0 : Fin 0 → ℝ) 1 1).map q z = z := by
  have h : Gluing.bump 0 1 z = 1 :=
    Real.smoothTransition.one_of_one_le (by simp; linarith)
  simp [Gluing.discMotion, Gluing.Motion.ofFields, h]

/-- The strips over chords of the limit on whose cone all cobordisms are targets. -/
private theorem IsNearTrivial.eventually_exists_isStrip_of_isLimitFamily (h : IsNearTrivial C R J₀)
    (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) (hK : KnotTendsto K K₀)
    (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀))
    (h₀ : ∀ s, K₀ 0 s ≠ p₀) (hJ : ∀ n, IsCylindrical (J n)) (hJ' : ∀ n, IsCylindrical (J' n))
    (hJ₀ : IsCylindrical J₀) (hc : c.IsNondegenerate)
    (hs₀ : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl₀ : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length))
    (hs₁ : Tendsto (fun n => (c₁ n).start) atTop (𝓝 c.start))
    (hl₁ : Tendsto (fun n => (c₁ n).length) atTop (𝓝 c.length)) :
    ∀ᶠ n in atTop, ∃ D : (C n).Disc, D.IsStrip (c₁ n) (c₀ n) := by
  have hL := isLagrangianCone_union h₀
  obtain ⟨N, hN⟩ := exists_isRetraction K₀ h₀
  obtain ⟨δ₀, hδ₀, h1⟩ := Gluing.exists_isInvertible_cylinder hJ₀ h₀ hN hc
  have hδ := half_pos hδ₀
  obtain ⟨k, B, M, hadm, hinv⟩ := h1 (δ₀ / 2) ⟨hδ, half_lt_self hδ₀⟩
  obtain ⟨B', hB⟩ := c.exists_isBoundedMap hJ₀ h₀
  obtain ⟨r, u, hr, hu, huL, hends, -, hnear, hdef⟩ :=
    h.exists_joined hC h₀ hN hJ hJ' hJ₀ hs₀ hl₀ hs₁ hl₁ (δ₀ / 2)
  have hB' : IsBoundedMap (conormalCone K₀ ∪ fibreCone p₀) {0} (max B B')
      fun z => c.cylinder false (halfLog z) := ⟨hB.contDiffOn, hB.fibre_ne_zero,
    fun z hz => (hB.norm_le z hz).trans (le_max_right _ _),
    fun z hz => (hB.gradient_le z hz).trans (le_max_right _ _), hB.boundary⟩
  have h2 := Gluing.eventually_exists_curve_of_scaled hδ hC.isFamily hL hN hC.mem hC.mem_limit
    hC.tendsto Gluing.isMotion_dilation (by simp) hB' (hadm.mono le_rfl (le_max_left _ _)) hinv
    (by simpa using hu) (by simpa using huL) (by
      simpa [ScaledHalfPlane.scale_singleton] using hnear) hdef (η := 1 / 4) (by norm_num)
  filter_upwards [h2, hends, hnear 1 one_pos, hc.eventually_isNondegenerate hK hp h₀ hs₀ hl₀,
    hc.eventually_isNondegenerate hK' hp' h₀ hs₁ hl₁]
    with n ⟨v, q, hv, hq, hvu, h3, h4⟩ hends hn hnd₀ hnd₁
  set m := (Gluing.discMotion (Fin.elim0 : Fin 0 → ℝ) 1 1).map q
  have hp₀ (s : ℝ) : K n 0 s ≠ p n := by
    rw [← hC.map_knot, ← hC.map_point]
    exact (φ n).injective.ne (h₀ s)
  have hv' : IsCurve (C n).acs (conormalCone (K n) ∪ fibreCone (p n)) upperHalf {0}ᶜ
      (cotangentLift (φ n) ∘ v) := by
    refine (isCurve_pullBack_iff (φ n) uniqueDiffOn_upperHalf).1 ?_
    rw [preimage_union, preimage_cotangentLift_conormalCone _ (hC.map_knot n),
      preimage_cotangentLift_fibreCone _ (hC.map_point n)]
    have h5 : {z | ∀ a : ℝ, (a : ℂ) ∈ ({0} : Finset ℂ) → z ≠ m a} = {0}ᶜ := by
      ext z
      simp [m, dilation_eq]
    exact h5 ▸ hv
  have hbound {z : ℂ} (hz : z ∈ upperHalf ∧ z ≠ 0) :
      ‖(v (m z)).1‖ ≤ B' + 2 ∧ ‖(u n z).1‖ ≤ B' + 2 := by
    obtain ⟨s, -, h5⟩ := hn z hz.1 hz.2
    have hz' : z ∈ upperHalf \ (({0} : Finset ℂ) : Set ℂ) := by simpa using hz
    have h6 := (Gluing.relDist_le_jetDist (norm_nonneg z)).trans h5
    have h7 := hvu z hz'
    have h8 := hB.norm_le z hz'
    have h9 : ‖(u n z).1 - (c.cylinder false (halfLog z)).1‖ ≤ 1 :=
      (le_add_of_nonneg_right (by positivity)).trans h6
    have h10 : ‖(v (m z)).1 - (u n z).1‖ ≤ 1 / 4 :=
      (le_add_of_nonneg_right (by positivity)).trans h7
    have h11 := norm_sub_norm_le (u n z).1 (c.cylinder false (halfLog z)).1
    have h12 := norm_sub_norm_le (v (m z)).1 (u n z).1
    constructor <;> linarith
  have hlift (ψ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {l : Filter ℂ}
      (hl : ∀ᶠ z in l, z ∈ upperHalf ∧ z ≠ 0)
      (h5 : Tendsto (fun z => relDist (v (m z)) (u n z)) l (𝓝 0)) :
      Tendsto (fun z => relDist (cotangentLift ψ (v (m z))) (cotangentLift ψ (u n z))) l (𝓝 0) := by
    obtain ⟨A, -, hA⟩ := exists_relDist_cotangentLift_le ψ (B' + 2)
    exact squeeze_zero' (.of_forall fun z => relDist_nonneg _ _)
      (hl.mono fun z hz => hA _ _ (hbound hz).1 (hbound hz).2) (by simpa using h5.const_mul A)
  obtain ⟨R₁, hR₁⟩ := Gluing.isMotion_dilation.affine_top
  obtain ⟨a, ha, hma⟩ := hR₁ q hq
  refine (C n).exists_isStrip (hJ n) (hJ' n) hp₀ hnd₁ hnd₀ ha hv' ?_ ?_
  · have h5 : Tendsto (fun z => relDist (v (m z)) (u n z)) (𝓝[upperHalf \ {0}] 0) (𝓝 0) := by
      simpa using h3 0 (by simp)
    refine (hlift (φ n) self_mem_nhdsWithin h5).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0 one_pos)]
      with z hz hz1
    rw [mem_closedBall_zero_iff] at hz1
    rw [(hends z hz.1 hz.2).1 hz1, show m z = z from dilation_eq hz1]
    rfl
  · have hl : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ∈ upperHalf ∧ z ≠ 0 :=
      (eventually_inf_principal.2 (.of_forall fun _ => id)).and
        ((eventually_ne_cobounded 0).filter_mono inf_le_left)
    refine (hlift ((φ n).trans (C n).map) hl h4).congr' ?_
    filter_upwards [hl, (tendsto_norm_cobounded_atTop.eventually_ge_atTop (max r R₁)).filter_mono
      inf_le_left] with z hz hz1
    rw [cotangentLift_comp, Function.comp_apply, Function.comp_apply,
      show m z = a * z from hma z hz.1 ((le_max_right _ _).trans hz1),
      (hends z hz.1 hz.2).2 ((le_max_left _ _).trans hz1), Cobordism.upperCylinder,
      cotangentLift_apply_symm]
    rfl

/-- **There is a strip** from a chord above to a chord below that is near it. -/
theorem IsNearTrivial.eventually_exists_isStrip (h : IsNearTrivial C R J₀) (hK : KnotTendsto K K₀)
    (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀))
    (h₀ : ∀ s, K₀ 0 s ≠ p₀) (hJ : ∀ n, IsCylindrical (J n)) (hJ' : ∀ n, IsCylindrical (J' n))
    (hJ₀ : IsCylindrical J₀) (hc : c.IsNondegenerate)
    (hs₀ : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl₀ : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length))
    (hs₁ : Tendsto (fun n => (c₁ n).start) atTop (𝓝 c.start))
    (hl₁ : Tendsto (fun n => (c₁ n).length) atTop (𝓝 c.length)) :
    ∀ᶠ n in atTop, ∃ D : (C n).Disc, D.IsStrip (c₁ n) (c₀ n) := by
  obtain ⟨N, φ, f, κ, 𝒯, hC⟩ := h.exists_isLimitFamily hK hp h₀ hJ hJ' hJ₀
  have hN := tendsto_add_atTop_nat N
  rw [← map_add_atTop_eq_nat N, eventually_map]
  exact (h.comp_add N).eventually_exists_isStrip_of_isLimitFamily hC
    (fun m V hV => hN.eventually (hK m V hV)) (fun m V hV => hN.eventually (hK' m V hV))
    (hp.comp hN) (hp'.comp hN) h₀ (fun _ => hJ _) (fun _ => hJ' _) hJ₀ hc (hs₀.comp hN)
    (hl₀.comp hN) (hs₁.comp hN) (hl₁.comp hN)

end KnotContact

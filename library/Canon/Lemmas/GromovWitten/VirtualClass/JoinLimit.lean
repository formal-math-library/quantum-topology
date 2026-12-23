/-
Limits of polar maps from near maps of stable curves.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CoreDiscs
import Canon.Lemmas.GromovWitten.VirtualClass.Roots
import Canon.Lemmas.GromovWitten.VirtualClass.SplitSpheres

/-!
# Limits of functions joined with spheres

Polar maps tend to a polar map when near maps of their curves are, on rings round the poles, close
to the identity in the parameters of the roots.  For polar maps that are functions on stable curves
joined with spheres it is enough to have such maps of the stable curves.

## Main results

* `GromovWitten.PolarMap.IsLimit.of_discs`: limits of polar maps.
* `GromovWitten.IsPolarJoin.isLimit_of_maps`: limits of functions joined with spheres.
-/

open Set Function Filter Topology Metric OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ} {α : Type*} {l : Filter α}

namespace PolarMap

/-- The disc of a root lies in every open and closed set that contains its pole. -/
theorem IsRoots.image_subset {P : PolarMap μ} {R : ℝ} {D : Fin n → ℂ → P.curve.carrier}
    (hD : P.IsRoots R D) {A : Set P.curve.carrier} (hA : IsClopen A) {k : Fin n}
    (hk : P.curve.mark k ∈ A) : D k '' rootDisc (μ k) R ⊆ A := by
  obtain hR | hR := le_or_gt R 0
  · rintro _ ⟨u, hu, -⟩
    exact absurd (lt_of_lt_of_le hu hR) (pow_nonneg (norm_nonneg _) _).not_gt
  have h0 : (0 : ℂ) ∈ rootDisc (μ k) R := by
    rw [rootDisc, mem_ofPred, norm_zero, zero_pow (P.order_pos k).ne']
    exact hR
  refine IsPreconnected.subset_isClopen ?_ hA ⟨_, ⟨0, h0, rfl⟩, by rwa [hD.apply_zero]⟩
  refine IsPreconnected.image ?_ _ fun u hu =>
    (hD.isLocalDiffeomorphAt k u hu).contMDiffAt.continuousAt.continuousWithinAt
  rw [rootDisc_eq_ball (P.order_pos k).ne' hR.le]
  exact (convex_ball _ _).isPreconnected

/-- **Polar maps tend to a polar map** when their curves do so by maps that carry poles to poles,
are holomorphic on rings round them and tend, in the parameters of the roots, to the identity
there. -/
theorem IsLimit.of_discs {R₁ R₂ R : ℝ} (h1 : 0 < R₁) (h2 : R₁ < R₂) (h3 : R₂ < R) {P₀ : PolarMap μ}
    {D₀ : Fin n → ℂ → P₀.curve.carrier} (hD₀ : P₀.IsRoots R D₀) {P : α → PolarMap μ}
    {D : ∀ a, Fin n → ℂ → (P a).curve.carrier} (hD : ∀ᶠ a in l, (P a).IsRoots R (D a))
    {z : Fin P₀.curve.nodes × Bool → OpenPartialHomeomorph P₀.curve.carrier ℂ}
    (hz : IsCoordinateSystem P₀.curve.branch z)
    (H : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ a in l, ∃ h,
      (P a).curve.unmarked.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε h ∧
      (∀ i, h (P₀.curve.mark i) = (P a).curve.mark i) ∧
      ∀ i, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (rootDisc (μ i) R₂ \ rootDisc (μ i) R₁) ∧
        ∀ u ∈ rootDisc (μ i) R₂ \ rootDisc (μ i) R₁, ‖g u - u‖ ≤ ε ∧ h (D₀ i u) = D a i (g u)) :
    P₀.IsLimit l R₁ D₀ P D := by
  have hμ : ∀ i, μ i ≠ 0 := fun i => (P₀.order_pos i).ne'
  have hR₂ : 0 < R₂ := h1.trans h2
  let b : ℝ → Fin n → ℝ := fun ρ i => ρ ^ ((μ i : ℝ)⁻¹)
  have hb : ∀ {ρ : ℝ} i, 0 ≤ ρ → rootDisc (μ i) ρ = ball 0 (b ρ i) := fun i hρ =>
    rootDisc_eq_ball (hμ i) hρ
  have hbm : ∀ {ρ ρ' : ℝ} i, 0 ≤ ρ → ρ < ρ' → b ρ i < b ρ' i := fun i hρ hρρ =>
    Real.rpow_lt_rpow hρ hρρ (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (hμ i))))
  have hsub : ∀ i, closedBall (0 : ℂ) (b R₂ i) ⊆ rootDisc (μ i) R := fun i => by
    rw [hb i (hR₂.trans h3).le]
    exact closedBall_subset_ball (hbm i hR₂.le h3)
  have hsub' : ∀ i, ball (0 : ℂ) (b R₂ i) ⊆ rootDisc (μ i) R := fun i =>
    ball_subset_closedBall.trans (hsub i)
  have hring : ∀ i, {u : ℂ | b R₁ i < ‖u‖ ∧ ‖u‖ < b R₂ i} ⊆
      rootDisc (μ i) R₂ \ rootDisc (μ i) R₁ := fun i u hu => by
    rw [hb i h1.le, hb i hR₂.le]
    exact ⟨mem_ball_zero_iff.2 hu.2, fun h => (mem_ball_zero_iff.1 h).not_gt hu.1⟩
  have hn : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i k, Disjoint (D₀ i '' ball 0 (b R₂ i))
      ((z k).symm '' closedBall 0 r) := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    have hc : IsClosed (D₀ i '' closedBall 0 (b R₂ i)) :=
      ((isCompact_closedBall _ _).image_of_continuousOn fun u hu =>
        (hD₀.isLocalDiffeomorphAt i u (hsub i hu)).contMDiffAt.continuousAt.continuousWithinAt
          ).isClosed
    refine (hz.eventually_subset (s := k) (hc.isOpen_compl.mem_nhds ?_)).mono fun r hr =>
      disjoint_left.2 fun x hx hxr => hr hxr (image_mono ball_subset_closedBall hx)
    rintro ⟨u, hu, he⟩
    refine hD₀.toFun_branch k ?_
    rw [← he, hD₀.toFun_apply i u (hsub i hu), sphereInv_sphereInv, coe_pow_mem_sphereDisc]
    exact hsub i hu
  refine ⟨z, hz, ?_⟩
  filter_upwards [H, hn, Ioc_mem_nhdsGT one_pos] with r hr hrn hr1 ε hε
  have hcl : closedBall (0 : ℂ) r ⊆ closedBall 0 1 := closedBall_subset_closedBall hr1.2
  obtain ⟨δ, hδ, hδC⟩ := NodalCurve.exists_exact_of_discs hr1.1
    (fun σ => hcl.trans (hz.1 σ).2.2.2)
    (fun σ τ hστ => (hz.2 hστ).mono (image_mono hcl) (image_mono hcl)) (D₀ := D₀)
    (fun i => Real.rpow_pos_of_pos h1 _) (fun i => hbm i h1.le h2)
    (fun i u hu => hD₀.isLocalDiffeomorphAt i u (hsub' i hu))
    (fun i => (hD₀.injOn i).mono (hsub' i))
    (fun i j hij => (hD₀.disjoint hij).mono (image_mono (hsub' i)) (image_mono (hsub' j)))
    hrn hε
  filter_upwards [hr (min ε δ) (lt_min hε hδ), hD] with a ⟨h, hh, hm, hg⟩ hDa
  obtain ⟨h', h4, h5, -⟩ := hδC (P a).curve h (D a) (hh.mono (min_le_left _ _))
    (fun i u hu => hDa.isLocalDiffeomorphAt i u (hsub' i hu))
    (fun i => (hDa.injOn i).mono (hsub' i))
    (fun i => by rw [hDa.apply_zero, hD₀.apply_zero, hm]) fun i => by
      obtain ⟨g, hgd, hgh⟩ := hg i
      exact ⟨g, hgd.mono (hring i), fun u hu hu' => ⟨(hgh u (hring i ⟨hu, hu'⟩)).1.trans
        (min_le_right _ _), (hgh u (hring i ⟨hu, hu'⟩)).2⟩⟩
  refine ⟨h', h4, fun i u hu => h5 i u ?_⟩
  rw [hb i h1.le] at hu
  exact (mem_ball_zero_iff.1 hu).le

end PolarMap

/-- **Functions joined with spheres tend to one**, as polar maps, when near maps of the curves carry
marks to marks and are, in the parameters of the roots, near the identity on rings round the
poles.  At a mark `k` where a sphere splits off in the limit, the point `w` of the sphere is
compared with the point with the coordinate `τ a k / w` at the mark. -/
theorem IsPolarJoin.isLimit_of_maps {C₀ : StableNodalCurve g n}
    {x₀ : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f₀ : C₀.carrier → ℂ} {P₀ : PolarMap μ} {t₀ : Fin n → ℂ}
    {i₀ : C₀.carrier → P₀.curve.carrier} {j₀ : Fin n → OnePoint ℂ → P₀.curve.carrier}
    (h₀ : IsPolarJoin C₀ x₀ f₀ P₀ t₀ i₀ j₀)
    {C : α → StableNodalCurve g n} {x : α → ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
    {f : ∀ a, (C a).carrier → ℂ} {P : α → PolarMap μ} {t : α → Fin n → ℂ}
    {i : ∀ a, (C a).carrier → (P a).curve.carrier}
    {j : ∀ a, Fin n → OnePoint ℂ → (P a).curve.carrier}
    (h : ∀ a, IsPolarJoin (C a) (x a) (f a) (P a) (t a) (i a) (j a))
    (hx : ∀ᶠ a in l, ∀ k, (x a k).1 = 0 → (x₀ k).1 = 0)
    {R₁ R₂ R : ℝ} (h1 : 0 < R₁) (h2 : R₁ < R₂) (h3 : R₂ < R) {D₀ : Fin n → ℂ → P₀.curve.carrier}
    (hD₀ : P₀.IsRoots R D₀) {D : ∀ a, Fin n → ℂ → (P a).curve.carrier}
    (hD : ∀ a, (P a).IsRoots R (D a))
    {z : (Fin C₀.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C₀.carrier ℂ}
    (hz : IsCoordinateSystem (StableMappingClass.Moduli.specialPoint C₀) z)
    {τ : α → Fin n → ℂ} (hτ : ∀ k, (x₀ k).1 = 0 → Tendsto (fun a => τ a k) l (𝓝 0))
    (hτ0 : ∀ a k, τ a k = 0 ↔ (x a k).1 = 0)
    (H : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ ε > 0, ∀ᶠ a in l, ∃ h : C₀.carrier → (C a).carrier,
      (toNodalCurve (C a)).unmarked.IsNearlyWithinBy
        (Sum.elim (fun p => z (.inl p)) Fin.elim0) r ε h ∧
      (∀ k, h (C₀.mark k) = (C a).mark k) ∧
      (∀ k, (x₀ k).1 = 0 → ∀ u ∈ ball (0 : ℂ) 1,
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h ((z (.inr k)).symm u)) ∧
      ∀ k, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (rootDisc (μ k) R₂ \ rootDisc (μ k) R₁) ∧
        ∀ u ∈ rootDisc (μ k) R₂ \ rootDisc (μ k) R₁, ‖g u - u‖ ≤ ε ∧
          ((x₀ k).1 ≠ 0 → ∀ y, i₀ y = D₀ k u → i a (h y) = D a k (g u)) ∧
          ((x₀ k).1 = 0 → ∀ y, j₀ k y = D₀ k u → (if (x a k).1 = 0 then j a k y else
            i a (h ((z (.inr k)).symm (τ a k * chartInfty y)))) = D a k (g u))) :
    P₀.IsLimit l R₁ D₀ P D := by
  obtain ⟨z', hz', hjoin⟩ := h₀.exists_isNearlyWithinBy (w := fun p => z (.inl p))
    (m := fun k => z (.inr k)) (by
      have he : Injective (Sum.map id Subtype.val :
          (Fin C₀.nodes × Bool) ⊕ {k // (x₀ k).1 = 0} → (Fin C₀.nodes × Bool) ⊕ Fin n) :=
        Sum.map_injective.2 ⟨injective_id, Subtype.val_injective⟩
      constructor
      · rintro (p | k)
        exacts [hz.1 (.inl p), hz.1 (.inr k)]
      · rintro (p | k) (q | l) hne
        · exact hz.2 fun h => hne (he h)
        · exact hz.2 fun h => hne (he h)
        · exact hz.2 fun h => hne (he h)
        · exact hz.2 fun h => hne (he h))
  refine PolarMap.IsLimit.of_discs h1 h2 h3 hD₀ (.of_forall hD) hz' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr ε hε
  have hτr : ∀ᶠ a in l, ∀ k, (x₀ k).1 = 0 → ‖τ a k‖ < r ^ 2 := eventually_all.2 fun k => by
    by_cases hk : (x₀ k).1 = 0
    · filter_upwards [(hτ k hk).norm.eventually_lt_const
        (show ‖(0 : ℂ)‖ < r ^ 2 by rw [norm_zero]; exact pow_pos hr.1 2)] with a ha _ using ha
    · exact .of_forall fun a h => absurd h hk
  filter_upwards [H r hr ε hε, hx, hτr] with a ⟨q, hq, hqm, hqd, hqg⟩ hxa hτa
  obtain ⟨Q, hQ, hQi, hQj⟩ := hjoin (C a) (x a) (f a) (P a) (t a) (i a) (j a) (h a) hxa r
    ⟨hr.1, by linarith [hr.2]⟩ ε q hq (fun k => ⟨hqm k, hqd k k.2⟩) (fun k => τ a k)
    fun k => ⟨hτ0 a k, hτa k k.2⟩
  refine ⟨Q, hQ, fun k => ?_, fun k => ?_⟩
  · by_cases hk : (x₀ k).1 = 0
    · rw [h₀.mark_sphere k hk, hQj ⟨k, hk⟩]
      split_ifs with hτk
      · rw [(h a).mark_sphere k ((hτ0 a k).1 hτk)]
      · have h4 := (hz.1 (.inr k)).2
        have h5 : chartInfty (∞ : OnePoint ℂ) = 0 := by simp [chartInfty_apply]
        have h6 : (z (.inr k)).symm 0 = C₀.mark k := by
          rw [← h4.2.1]
          exact (z (.inr k)).left_inv h4.1
        rw [(h a).mark_curve k fun h => hτk ((hτ0 a k).2 h), h5, mul_zero, h6, hqm]
    · rw [h₀.mark_curve k hk, hQi, hqm, (h a).mark_curve k fun h => hk (hxa k h)]
  · obtain ⟨g, hg, hgu⟩ := hqg k
    refine ⟨g, hg, fun u hu => ⟨(hgu u hu).1, ?_⟩⟩
    have huR : u ∈ rootDisc (μ k) R := lt_trans (b := R₂) hu.1 h3
    by_cases hk : (x₀ k).1 = 0
    · have hcl : IsClopen (range (j₀ k)) :=
        ⟨(isCompact_range (h₀.sphere k hk).2.continuous).isClosed, (h₀.sphere k hk).2.isOpen_range⟩
      obtain ⟨y, hy⟩ := hD₀.image_subset hcl ⟨∞, (h₀.mark_sphere k hk).symm⟩ ⟨u, huR, rfl⟩
      rw [← (hgu u hu).2.2 hk y hy, ← hy, hQj ⟨k, hk⟩]
      exact if_congr (hτ0 a k) rfl rfl
    · have : CompactSpace C₀.carrier := C₀.compactSpace
      have hcl : IsClopen (range i₀) :=
        ⟨(isCompact_range h₀.curve.2.continuous).isClosed, h₀.curve.2.isOpen_range⟩
      obtain ⟨y, hy⟩ := hD₀.image_subset hcl ⟨_, (h₀.mark_curve k hk).symm⟩ ⟨u, huR, rfl⟩
      rw [← (hgu u hu).2.1 hk y hy, ← hy, hQi]

end GromovWitten

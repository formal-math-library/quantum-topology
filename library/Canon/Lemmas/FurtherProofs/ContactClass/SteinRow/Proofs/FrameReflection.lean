/-
The surface of a book has a reflection in its middle page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.PlacedFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FibreFunction
import Canon.Lemmas.Schoenflies.Smooth.Orientation.DetFderivPos

/-!
# The reflection of the surface of a book

The surface of the tube with tunnels is turned by the pages.  A point whose angle is `c` away from
the middle page is turned back through twice this angle while it may lie on a tunnel, and beyond so
that the page of the parallel is fixed.  So the two parts between the middle page and the page of
the parallel are interchanged, and they have the same Euler characteristic.

## Main results

* `FurtherProofs.ContactClass.BookFrame.exists_reflection`: the reflection.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_isBandAngle`: the angle of the pages on the
  band of the meridian.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy Manifold3.TunnelFilling FarFloer.LensSpace

noncomputable section

namespace FurtherProofs.ContactClass

/-- **A reflection of an arc** that is the opposite in its middle. -/
theorem exists_arcReflection {s : ℝ} (hs : s ∈ Ioo (π / 2) (3 * π / 2)) :
    ∃ ν : ℝ → ℝ, Continuous ν ∧ (∀ c, |c| ≤ π / 2 → ν c = -c) ∧
      (∀ c ∈ Icc (π / 2) s, ν c ∈ Icc (s - 2 * π) (-(π / 2))) ∧
      (∀ c ∈ Icc (s - 2 * π) (-(π / 2)), ν c ∈ Icc (π / 2) s) ∧
      (∀ c ∈ Icc (s - 2 * π) s, ν (ν c) = c) ∧ ν s = s - 2 * π := by
  obtain ⟨h1, h2⟩ := hs
  have hp : 0 < s - π / 2 := sub_pos.2 h1
  have hq : 0 < 3 * π / 2 - s := sub_pos.2 h2
  set k := (3 * π / 2 - s) / (s - π / 2) with hk
  have hk0 : 0 < k := div_pos hq hp
  have hkp : k * (s - π / 2) = 3 * π / 2 - s := div_mul_cancel₀ _ hp.ne'
  have hkq : k⁻¹ * (3 * π / 2 - s) = s - π / 2 := by
    rw [← hkp, ← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul]
  set ν : ℝ → ℝ := fun c => -c - (k - 1) * max (c - π / 2) 0 + (k⁻¹ - 1) * max (-(π / 2) - c) 0
    with hν
  have e0 : ∀ c, |c| ≤ π / 2 → ν c = -c := fun c hc => by
    have := abs_le.1 hc
    simp only [hν]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have e1 : ∀ c, π / 2 ≤ c → ν c = -(π / 2) - k * (c - π / 2) := fun c hc => by
    simp only [hν]
    rw [max_eq_left (sub_nonneg.2 hc), max_eq_right (by linarith [Real.pi_pos])]
    ring
  have e2 : ∀ c, c ≤ -(π / 2) → ν c = π / 2 + k⁻¹ * (-(π / 2) - c) := fun c hc => by
    simp only [hν]
    rw [max_eq_right (by linarith [Real.pi_pos]), max_eq_left (sub_nonneg.2 hc)]
    ring
  have m1 : ∀ c ∈ Icc (π / 2) s, ν c ∈ Icc (s - 2 * π) (-(π / 2)) := fun c hc => by
    rw [e1 c hc.1]
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2 (π / 2)) hk0.le
    have := mul_nonneg hk0.le (sub_nonneg.2 hc.1)
    exact ⟨by linarith, sub_le_self _ this⟩
  have m2 : ∀ c ∈ Icc (s - 2 * π) (-(π / 2)), ν c ∈ Icc (π / 2) s := fun c hc => by
    rw [e2 c hc.2]
    have := mul_le_mul_of_nonneg_left
      (show -(π / 2) - c ≤ 3 * π / 2 - s by linarith [hc.1]) (inv_pos.2 hk0).le
    have := mul_nonneg (inv_pos.2 hk0).le (sub_nonneg.2 hc.2)
    exact ⟨le_add_of_nonneg_right this, by linarith⟩
  refine ⟨ν, by fun_prop, e0, m1, m2, fun c hc => ?_, by rw [e1 s h1.le]; linarith⟩
  rcases le_total |c| (π / 2) with h | h
  · rw [e0 c h, e0 (-c) (by rwa [abs_neg]), neg_neg]
  rcases le_abs'.1 h with h | h
  · rw [e1 _ (m2 c ⟨hc.1, h⟩).1, e2 c h]
    field_simp
    ring
  · rw [e2 _ (m1 c ⟨h, hc.2⟩).2, e1 c h]
    field_simp
    ring

/-- A point of a tunnel reflected in the page. -/
def tunnelMirror (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-q 0, q 1, q 2]

/-- The sides of the tunnels are symmetric in the page. -/
theorem tunnelMirror_mem_tunnelSide {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ tunnelSide) :
    tunnelMirror q ∈ tunnelSide := by
  simpa [tunnelSide, modelDefect, tunnelMirror] using hq

/-- The feet of the tunnels are symmetric in the page. -/
theorem tunnelMirror_mem_tunnelFeet {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ tunnelFeet) :
    tunnelMirror q ∈ tunnelFeet := by
  simpa [tunnelFeet, tunnelMirror] using hq

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} (B : BookFrame S)

namespace BookFrame

/-- The surface is embedded. -/
theorem injective_inclusion : Injective B.inclusion := fun _ _ e =>
  B.toLevel.injective (congrArg Prod.fst (B.isCollar.injective e))

/-- The points of the surface are those of the torus off the feet of the tunnels and those of the
sides of the tunnels. -/
theorem range_inclusion : range B.inclusion = ((backTube B.tube).boundaryTorus 0 \
    ⋃ i, B.tunnel i '' tunnelFeet) ∪ ⋃ i, B.tunnel i '' tunnelSide := by
  rw [← frontier_tunnelBody
    ((closedTube_backTube B.tube).symm ▸ B.isPageTunnels.isTunnelCharts), ← B.isCollar.range_level]
  exact B.toLevel.surjective.range_comp _

/-- A point of the surface lies on the torus off the feet of the tunnels or on the side of one. -/
theorem exists_inclusion_eq (p : B.Surface) :
    ((∃ a s : ℝ, B.inclusion p = backTube B.tube 0 (a, (Circle.exp s : ℂ))) ∧
      B.inclusion p ∉ ⋃ i, B.tunnel i '' tunnelFeet) ∨
      ∃ i v, v ∈ tunnelSide ∧ B.inclusion p = B.tunnel i v := by
  rcases (B.range_inclusion ▸ mem_range_self p :) with ⟨⟨⟨a, w⟩, ⟨-, hw⟩, he⟩, hf⟩ | h
  · obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨w, mem_sphere_zero_iff_norm.2 (by simpa using hw)⟩
    exact Or.inl ⟨⟨a, s, by rw [hs]; exact he.symm⟩, hf⟩
  · obtain ⟨i, v, hv, he⟩ := mem_iUnion.1 h
    exact Or.inr ⟨i, v, hv, he.symm⟩

/-- The turn reflects the points of the tunnels. -/
theorem turn_tunnel (i : Fin B.number) (q : EuclideanSpace ℝ (Fin 3)) :
    B.turn (-(2 * Real.arctan (q 0))) (B.tunnel i q) = B.tunnel i (tunnelMirror q) := by
  simp only [pageTunnel, tunnelMirror, ← B.isPageTunnels.turn_add]
  congr 2
  simp [Real.arctan_neg]
  ring

/-- The turn on the torus. -/
theorem turn_torus (u a s : ℝ) : B.turn u (backTube B.tube 0 (a, (Circle.exp s : ℂ))) =
    backTube B.tube 0 (a, (Circle.exp (s - u) : ℂ)) := by
  rw [backTube_apply, backTube_apply, B.isPageTunnels.turn_tube _ _ _ (by simp), mul_neg,
    ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, ← Circle.exp_neg,
    ← Circle.coe_mul, ← Circle.exp_add, neg_sub, sub_eq_add_neg]

/-- **The reflection moves the surface into itself**: a point of the angle `c` is turned to the
angle `ν c`. -/
theorem exists_inclusion_eq_turn {s : ℝ} (hs : s ∈ Ioo (π / 2) π) {A : X.carrier → Circle}
    (hAT : ∀ a t : ℝ, A (backTube B.tube 0 (a, (Circle.exp t : ℂ))) = Circle.exp t)
    (hAφ : ∀ i v, A (B.tunnel i v) = Circle.exp (-Real.arctan (v 0))) {ν : ℝ → ℝ}
    (h0 : ∀ c, |c| ≤ π / 2 → ν c = -c) (hν : MapsTo ν (Icc (s - 2 * π) s) (Icc (s - 2 * π) s))
    (hνν : ∀ c ∈ Icc (s - 2 * π) s, ν (ν c) = c) {p : B.Surface} {c : ℝ}
    (hc : c ∈ Icc (s - 2 * π) s) (hp : A (B.inclusion p) = Circle.exp c) :
    ∃ q, B.inclusion q = B.turn (c - ν c) (B.inclusion p) := by
  have key : ∀ (v : EuclideanSpace ℝ (Fin 3)) (c' : ℝ), c' ∈ Icc (s - 2 * π) s →
      Circle.exp c' = Circle.exp (-Real.arctan (v 0)) → c' = -Real.arctan (v 0) := by
    intro v c' hc' h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    have h1 := Real.arctan_lt_pi_div_two (v 0)
    have h2 := Real.neg_pi_div_two_lt_arctan (v 0)
    obtain ⟨h3, h4⟩ := hc'
    obtain ⟨h5, h6⟩ := hs
    have h7 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h8 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
    have h7' : k < 1 := by exact_mod_cast h7
    have h8' : -1 < k := by exact_mod_cast h8
    obtain rfl : k = 0 := by omega
    simpa using hk
  have habs : ∀ v : EuclideanSpace ℝ (Fin 3), |-Real.arctan (v 0)| ≤ π / 2 := fun v =>
    abs_le.2 ⟨neg_le_neg (Real.arctan_lt_pi_div_two (v 0)).le,
      neg_le.2 (Real.neg_pi_div_two_lt_arctan (v 0)).le⟩
  rw [← mem_range, range_inclusion]
  rcases B.exists_inclusion_eq p with ⟨⟨a, t, he⟩, hf⟩ | ⟨i, v, hv, he⟩
  · have htc : Circle.exp t = Circle.exp c := by rw [← hp, he, hAT]
    rw [htc] at he
    have hq : B.turn (c - ν c) (B.inclusion p) =
        backTube B.tube 0 (a, (Circle.exp (ν c) : ℂ)) := by
      rw [he, turn_torus, sub_sub_cancel]
    refine Or.inl ⟨hq ▸ ⟨_, ⟨mem_univ _, by simp⟩, rfl⟩, fun h => hf ?_⟩
    obtain ⟨i, v, hv, h⟩ := mem_iUnion.1 h
    have h1 := key v (ν c) (hν hc) (by rw [← hAφ i v, h, hq, hAT])
    have h2 : c = Real.arctan (v 0) := by
      rw [← hνν c hc, h1, h0 _ (habs v), neg_neg]
    refine mem_iUnion.2 ⟨i, tunnelMirror v, tunnelMirror_mem_tunnelFeet hv, ?_⟩
    rw [← turn_tunnel, h, ← B.isPageTunnels.turn_add, h1, ← h2]
    convert B.isPageTunnels.isPageTurn.2.1 _ using 2
    ring_nf
  · obtain rfl := key v c hc (by rw [← hp, he, hAφ])
    refine Or.inr (mem_iUnion.2 ⟨i, tunnelMirror v, tunnelMirror_mem_tunnelSide hv, ?_⟩)
    rw [← turn_tunnel, he, h0 _ (habs v)]
    congr 2
    ring

/-- A full turn fixes the points of the surface on the page of the parallel. -/
theorem turn_eq_self {s : ℝ} (hs : s ∈ Ioo (π / 2) π) {A : X.carrier → Circle}
    (hAφ : ∀ i v, A (B.tunnel i v) = Circle.exp (-Real.arctan (v 0))) {p : B.Surface}
    (hp : A (B.inclusion p) = Circle.exp s) {u : ℝ} (hu : Circle.exp u = 1) :
    B.turn u (B.inclusion p) = B.inclusion p := by
  rcases B.exists_inclusion_eq p with ⟨⟨a, t, he⟩, -⟩ | ⟨i, v, -, he⟩
  · rw [he, turn_torus, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hu, inv_one, mul_one]
  · rw [he, hAφ] at hp
    have h1 := congrArg (fun u : Circle => (u : ℂ).re) hp
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg] at h1
    have h2 := Real.cos_arctan_pos (v 0)
    have h3 := Real.cos_neg_of_pi_div_two_lt_of_lt hs.1
        (lt_add_of_lt_of_nonneg hs.2 (div_nonneg Real.pi_pos.le zero_le_two))
    linarith

/-- **A reflection of the surface** in the middle page and the page of the parallel, that
interchanges the two sides. -/
theorem exists_reflection (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) {s : ℝ}
    (hs : s ∈ Ioo (π / 2) π) {A : C(B.Surface, Circle)}
    (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) :
    ∃ r : B.Surface ≃ₜ B.Surface, (∀ p, A p = 1 → r p = p) ∧
      (∀ p, A p = Circle.exp s → r p = p) ∧ ∀ p, A p ≠ 1 → A p ≠ Circle.exp s →
        (coreLevel (2 * π) (A (r p)) < s ↔ s < coreLevel (2 * π) (A p)) := by
  have := X.t2Space
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have hπ := Real.pi_pos
  have hs1 := hs.1
  have hs2 := hs.2
  have hs' : s ∈ Ioo (π / 2) (3 * π / 2) := ⟨hs.1, by linarith⟩
  obtain ⟨ν, hνc, h0, h1, h2, hνν, hνs⟩ := exists_arcReflection hs'
  obtain ⟨A₀, hA₀, -, hA₀T, hA₀φ⟩ := exists_backAngle B.isPageTunnels hρ
  have hAA : ∀ p, A₀ (B.inclusion p) = A p := fun p =>
    Circle.ext ((hA₀ _ (B.isCollar.mem_complement _)).trans (hA p).symm)
  have hν : MapsTo ν (Icc (s - 2 * π) s) (Icc (s - 2 * π) s) := fun c hc => by
    rcases le_total |c| (π / 2) with h | h
    · rw [h0 c h]
      have := abs_le.1 h
      exact ⟨by linarith, (neg_le.2 this.1).trans hs1.le⟩
    · rcases le_abs'.1 h with h | h
      · exact Icc_subset_Icc (by linarith) le_rfl (h2 c ⟨hc.1, h⟩)
      · exact Icc_subset_Icc le_rfl (by linarith) (h1 c ⟨h, hc.2⟩)
  have hcl : ∀ p, coreLevel s (A p) ∈ Icc (s - 2 * π) s := fun p =>
    Ico_subset_Icc_self (coreLevel_mem s (A p))
  choose r hr using fun p => B.exists_inclusion_eq_turn hs hA₀T hA₀φ h0 hν hνν (hcl p)
    ((hAA p).trans (exp_coreLevel s (A p)).symm)
  have hsm : s ∈ Icc (s - 2 * π) s := ⟨by linarith, le_rfl⟩
  have hexp : Circle.exp (s - 2 * π) = Circle.exp s := by
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.exp_two_pi, inv_one, mul_one]
  -- the formula holds for both angles of the page of the parallel
  have hrc : ∀ p, ∀ c ∈ Icc (s - 2 * π) s, A p = Circle.exp c →
      B.inclusion (r p) = B.turn (c - ν c) (B.inclusion p) := fun p c hc hp => by
    rw [hr p]
    rcases hc.2.lt_or_eq with h | rfl
    · rw [hp, coreLevel_exp ⟨hc.1, h⟩]
    · have hAp : A₀ (B.inclusion p) = Circle.exp c := (hAA p).trans hp
      rw [hp, ← hexp, coreLevel_exp ⟨le_rfl, by linarith⟩, ← hνs, hνν c hsm,
        B.turn_eq_self hs hA₀φ hAp, B.turn_eq_self hs hA₀φ hAp]
      · rw [hνs, sub_sub_cancel, Circle.exp_two_pi]
      · rw [hνs, sub_sub_cancel_left, Circle.exp_neg, Circle.exp_two_pi, inv_one]
  have hAr : ∀ p, ∀ c ∈ Icc (s - 2 * π) s, A p = Circle.exp c → A (r p) = Circle.exp (ν c) :=
    fun p c hc hp => by
      refine Circle.ext ?_
      have h3 := B.isPageTunnels.isPageTurn.2.2.2 (c - ν c) (B.inclusion p)
        (B.isCollar.mem_complement _)
      rw [hA, hrc p c hc hp, h3, map_mul, ← mul_neg, ← hA, hp, ← Circle.coe_inv_eq_conj,
        ← Circle.exp_neg, ← Circle.coe_mul, ← Circle.exp_add]
      congr 2
      exact eq_sub_iff_add_eq.1 (neg_sub _ _)
  have hrr : Involutive r := fun p => B.injective_inclusion (by
    rw [hrc (r p) _ (hν (hcl p)) (hAr p _ (hcl p) (exp_coreLevel s (A p)).symm), hr p,
      ← B.isPageTunnels.turn_add, hνν _ (hcl p), sub_add_sub_cancel, sub_self]
    exact B.isPageTunnels.isPageTurn.2.1 _)
  have hι : Continuous B.inclusion := (B.isCollar.isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const)).comp B.toLevel.continuous
  have hcont : Continuous r := by
    let Q : Set (B.Surface × Icc (s - 2 * π) s) := {a | A a.1 = Circle.exp a.2}
    have hQ : CompactSpace Q := isCompact_iff_compactSpace.1 (isClosed_eq
      (A.continuous.comp continuous_fst)
      (Circle.exp.continuous.comp (continuous_subtype_val.comp continuous_snd))).isCompact
    have hq : Topology.IsQuotientMap fun a : Q => a.1.1 := .of_surjective_continuous
      (fun p => ⟨⟨(p, ⟨_, hcl p⟩), (exp_coreLevel s (A p)).symm⟩, rfl⟩)
      (continuous_fst.comp continuous_subtype_val)
    rw [hq.continuous_iff, (hι.isClosedEmbedding B.injective_inclusion).isInducing.continuous_iff]
    have h4 : B.inclusion ∘ r ∘ (fun a : Q => a.1.1) =
        fun a : Q => B.turn (a.1.2 - ν a.1.2) (B.inclusion a.1.1) :=
      funext fun a => hrc _ _ a.1.2.2 a.2
    have h5 : Continuous fun a : Q => (a.1.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    rw [h4]
    exact B.isPageTunnels.isPageTurn.1.comp ((h5.sub (hνc.comp h5)).prodMk
      (hι.comp (continuous_fst.comp continuous_subtype_val)))
  refine ⟨⟨⟨r, r, hrr, hrr⟩, hcont, hcont⟩, fun p hp => ?_, fun p hp => ?_, fun p hp hp' => ?_⟩
  · refine B.injective_inclusion ((hrc p 0 ⟨by linarith, by linarith⟩ (by simpa using hp)).trans ?_)
    rw [h0 0 (by simpa using by positivity), neg_zero, sub_zero]
    exact B.isPageTunnels.isPageTurn.2.1 _
  · refine B.injective_inclusion ((hrc p s hsm hp).trans
      (B.turn_eq_self hs hA₀φ ((hAA p).trans hp) ?_))
    rw [hνs, sub_sub_cancel, Circle.exp_two_pi]
  · have hside : ∀ q, ∀ c ∈ Ioo (s - 2 * π) s, c ≠ 0 → A q = Circle.exp c →
        (coreLevel (2 * π) (A q) < s ↔ 0 < c) ∧ (s < coreLevel (2 * π) (A q) ↔ c < 0) := by
      intro q c hc hc0 hq
      rcases hc0.lt_or_gt with h | h
      · rw [hq, ← Circle.periodic_exp c, coreLevel_exp ⟨by linarith [hc.1], sub_neg.1
          (sub_lt_iff_lt_add.2 (add_lt_add_of_lt_of_le h le_rfl))⟩]
        exact ⟨⟨fun h' => by linarith [hc.1], fun h' => by linarith⟩,
          ⟨fun _ => h, fun _ => sub_lt_iff_lt_add.1 hc.1⟩⟩
      · rw [hq, coreLevel_exp
          ⟨sub_le_iff_le_add.2 (le_add_of_nonneg_left h.le), by linarith [hc.2]⟩]
        exact ⟨⟨fun _ => h, fun _ => hc.2⟩, ⟨fun h' => by linarith [hc.2], fun h' => by linarith⟩⟩
    obtain ⟨c, hcm, hpc⟩ : ∃ c ∈ Ico (s - 2 * π) s, A p = Circle.exp c :=
      ⟨_, coreLevel_mem s (A p), (exp_coreLevel s (A p)).symm⟩
    have hcm' : c ∈ Icc (s - 2 * π) s := Ico_subset_Icc_self hcm
    have hc1 : c ≠ s - 2 * π := fun h => hp' (by rw [hpc, h, hexp])
    have hc0 : c ≠ 0 := fun h => hp (by rw [hpc, h, Circle.exp_zero])
    have hνc1 : ν c ≠ s := fun h => hc1 (by rw [← hνν c hcm', h, hνs])
    have hνc2 : ν c ≠ s - 2 * π := fun h => hcm.2.ne (by rw [← hνν c hcm', h, ← hνs, hνν s hsm])
    have hνm := hν hcm'
    have hsg : (0 < ν c ↔ c < 0) ∧ ν c ≠ 0 := by
      rcases le_total |c| (π / 2) with h | h
      · rw [h0 c h]
        exact ⟨neg_pos, neg_ne_zero.2 hc0⟩
      · rcases le_abs'.1 h with h | h
        · have := (h2 c ⟨hcm.1, h⟩).1
          exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, by linarith⟩
        · have := (h1 c ⟨h, hcm.2.le⟩).2
          exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, by linarith⟩
    rw [(hside p c ⟨lt_of_le_of_ne hcm.1 hc1.symm, hcm.2⟩ hc0 hpc).2, ← hsg.1]
    exact (hside (r p) (ν c) ⟨lt_of_le_of_ne hνm.1 hνc2.symm, lt_of_le_of_ne hνm.2 hνc1⟩ hsg.2
      (hAr p c hcm' hpc)).1

variable {B} {F : WindingFrame B.Surface (B.number + 1)}

/-- **The angle in the band** of a frame. -/
theorem IsFrame.exists_isBandAngle (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hF : B.IsFrame F) {A : C(B.Surface, Circle)}
    (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) : ∃ σ, IsBandAngle F A σ := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  obtain ⟨A₀, hA₀, -, hA₀T, hA₀φ⟩ := exists_backAngle B.isPageTunnels hρ
  have hAA : ∀ p, A p = A₀ (B.inclusion p) := fun p =>
    Circle.ext ((hA p).trans (hA₀ _ (B.isCollar.mem_complement _)).symm)
  refine ⟨σ, hT.contDiff_angle.continuous, hT.angle_add_two_pi, hT.angle_zero, fun p hp => ?_,
    fun p => ⟨fun h => ?_, ?_⟩⟩
  · rw [hAA, hT.level_band p hp, hA₀T]
  · have hs := B.isUpperBands.angle_mem
    rw [← hF.s₀_eq] at hs
    rw [hAA] at h
    rcases B.exists_inclusion_eq p with ⟨⟨a, s, he⟩, -⟩ | ⟨i, v, -, he⟩
    · rw [he, hA₀T] at h
      obtain ⟨u, hu⟩ := hT.level_long.ge ⟨a, rfl⟩
      refine ⟨u, B.injective_inclusion ?_⟩
      rw [he, h]
      exact hu
    · rw [he, hA₀φ] at h
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
      have h1 := Real.arctan_lt_pi_div_two (v 0)
      have h2 := Real.neg_pi_div_two_lt_arctan (v 0)
      have h3 : (k : ℝ) < 0 := by nlinarith [hs.1, hs.2]
      have h4 : (-1 : ℝ) < k := by nlinarith [hs.1, hs.2]
      have h3' : k < 0 := by exact_mod_cast h3
      have h4' : -1 < k := by exact_mod_cast h4
      omega
  · rintro ⟨u, rfl⟩
    obtain ⟨a, ha⟩ := hT.level_long.le ⟨u, rfl⟩
    rw [hAA]
    exact (congrArg A₀ ha.symm).trans (hA₀T a _)

end BookFrame

end FurtherProofs.ContactClass

end

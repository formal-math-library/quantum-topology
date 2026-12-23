/-
Loops of a horizontal arc in the unit ball become loops over a disc.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Conjugation
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.DiscLoops
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.RadialScale
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Sheared
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TailArc

/-!
# Loops of a horizontal arc in the ball

Shrinking the ball and shearing along a general direction turns a loop of a horizontal arc in the
unit ball, the rest outside standing still, into a loop over a disc: of the projection only the
shrunk arc and short monotone tails at its ends come into the disc.

## Main results

* `FloerLinks.SphereLoops.exists_tail`, `exists_pushed`, `exists_slant`: the choices.
* `FloerLinks.SphereLoops.map_eq_id_of_horizontal`: values that forget loops over a disc forget
  these loops.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Knot Set CategoryTheory Real Knot.RegularProjection

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L L' : Link (𝓡 3) E₃ n} {i : Fin n} {a b : ℝ}

/-- The square of the length of a smooth curve and its derivative. -/
theorem hasDerivAt_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (θ : ℝ) :
    HasDerivAt (fun θ => ‖γ θ‖ ^ 2) (2 * ⟪γ θ, deriv γ θ⟫) θ :=
  ((hγ.differentiable (by simp)) θ).hasDerivAt.norm_sq

/-- The image of the compact range of parameters of a link between two bounds, all other
components taken whole. -/
theorem isCompact_image_params (L : Link (𝓡 3) E₃ n) (i : Fin n) (u v : ℝ) :
    IsCompact ((L i '' Icc u v) ∪ ⋃ j ∈ {j | j ≠ i}, L j '' Icc 0 (2 * π)) :=
  (isCompact_Icc.image (L.contDiff i).continuous).union
    ((Set.toFinite _).isCompact_biUnion fun j _ =>
      isCompact_Icc.image (L.contDiff j).continuous)

/-- A point of another component is in that image. -/
theorem mem_image_params_of_ne (L : Link (𝓡 3) E₃ n) {i j : Fin n} (u v : ℝ) (hj : j ≠ i)
    (θ : ℝ) : L j θ ∈ (L i '' Icc u v) ∪ ⋃ k ∈ {k | k ≠ i}, L k '' Icc 0 (2 * π) := by
  have hm := toIcoMod_mem_Ico two_pi_pos 0 θ
  rw [zero_add] at hm
  refine .inr (mem_iUnion₂.2 ⟨j, hj, toIcoMod two_pi_pos 0 θ, ⟨hm.1, hm.2.le⟩, ?_⟩)
  rw [toIcoMod, zsmul_eq_mul]
  exact (L.periodic j).sub_int_mul_eq _

/-- Every point of the link is a point at a parameter off the arc or inside it, moved alike by an
isotopy. -/
theorem exists_param_offArc (f : Link.Isotopy L L') (i : Fin n) (a b : ℝ) (j : Fin n)
    (θ : ℝ) :
    ∃ θ', (OffArc i a b j θ' ∨ j = i ∧ θ' ∈ Ioo a b) ∧ L j θ = L j θ' ∧
      ∀ t, f.toFun t j θ = f.toFun t j θ' := by
  set θ' := toIocMod two_pi_pos a θ with hθ'
  have hm := toIocMod_mem_Ioc two_pi_pos a θ
  have he : ∀ K : Link (𝓡 3) E₃ n, K j θ = K j θ' := fun K => by
    rw [hθ', toIocMod, zsmul_eq_mul]
    exact ((K.periodic j).sub_int_mul_eq _).symm
  refine ⟨θ', ?_, he L, fun t => he _⟩
  by_cases hj : j = i
  · rcases lt_or_ge θ' b with h | h
    · exact .inr ⟨hj, hm.1, h⟩
    · exact .inl (.inr ⟨h, hm.2⟩)
  · exact .inl (.inl hj)

/-- The places of the arc during an isotopy. -/
def arcPlaces (f : Link.Isotopy L L') (i : Fin n) (a b : ℝ) : Set E₃ :=
  (fun p : ℝ × ℝ => f.toFun p.1 i p.2) '' (Icc 0 1 ×ˢ Icc a b)

/-- All places of the arc at all times are among those. -/
theorem mem_arcPlaces (f : Link.Isotopy L L') {θ : ℝ} (hθ : θ ∈ Icc a b) (t : ℝ) :
    f.toFun t i θ ∈ arcPlaces f i a b := by
  obtain ⟨ε₀, hε₀, h₀⟩ := f.start'
  obtain ⟨ε₁, hε₁, h₁⟩ := f.finish'
  rcases lt_or_ge t 0 with ht | ht
  · refine ⟨(0, θ), ⟨⟨le_rfl, zero_le_one⟩, hθ⟩, ?_⟩
    show f.toFun 0 i θ = f.toFun t i θ
    rw [h₀ 0 hε₀, h₀ t (by linarith)]
  rcases le_or_gt t 1 with ht' | ht'
  · exact ⟨(t, θ), ⟨⟨ht, ht'⟩, hθ⟩, rfl⟩
  · refine ⟨(1, θ), ⟨⟨zero_le_one, le_rfl⟩, hθ⟩, ?_⟩
    show f.toFun 1 i θ = f.toFun t i θ
    rw [h₁ t (by linarith)]

/-- The factor of the scaling as a function of the raised square of the norm. -/
def profileFactor (ε η u : ℝ) : ℝ :=
  (1 - (1 - ε) * (1 - smoothTransition ((u - 1) / η))) ^ 2

/-- It is positive, nondecreasing and smooth. -/
theorem profileFactor_facts {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) :
    (∀ u, 0 < profileFactor ε η u) ∧ Differentiable ℝ (profileFactor ε η) ∧
      ∀ u, 0 ≤ deriv (profileFactor ε η) u := by
  have hpos : ∀ u, 0 < 1 - (1 - ε) * (1 - smoothTransition ((u - 1) / η)) := fun u => by
    nlinarith [smoothTransition.nonneg ((u - 1) / η), smoothTransition.le_one ((u - 1) / η)]
  have hmono : Monotone (profileFactor ε η) := fun u v huv => by
    refine pow_le_pow_left₀ (hpos u).le (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (smoothTransition.monotone ?_) 1) (by linarith)) 1) 2
    gcongr
  have hs : ContDiff ℝ 1 (profileFactor ε η) :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
      (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const η))))).pow 2
  exact ⟨fun u => pow_pos (hpos u) 2, hs.differentiable (by simp), fun u => hmono.deriv_nonneg⟩

/-- The ends of a ball arc are on the sphere and the arc between them in the closed ball. -/
theorem IsBallArc.norm_closed (h : IsBallArc L i a b) :
    ‖L i a‖ = 1 ∧ ‖L i b‖ = 1 ∧ ∀ θ ∈ Icc a b, ‖L i θ‖ ≤ 1 := by
  have hclos : closure (Ioo a b) ⊆ {θ | ‖L i θ‖ ≤ 1} :=
    closure_minimal (fun θ hθ => (h.inside θ hθ).le)
      (isClosed_le (L.contDiff i).continuous.norm continuous_const)
  rw [closure_Ioo h.lt.ne] at hclos
  refine ⟨le_antisymm (hclos ⟨le_rfl, h.lt.le⟩) ?_, le_antisymm (hclos ⟨h.lt.le, le_rfl⟩)
    (h.outside i b (.inr ⟨le_rfl, h.lt_period.le⟩)), hclos⟩
  rw [← L.periodic i a]
  exact h.outside i _ (.inr ⟨h.lt_period.le, le_rfl⟩)

/-- Short tails beside a ball arc, along which the distance from the centre grows. -/
structure IsTail (L : Link (𝓡 3) E₃ n) (i : Fin n) (a b δ : ℝ) : Prop where
  pos : 0 < δ
  gap : 3 * δ ≤ a + 2 * π - b
  falls : ∀ θ ∈ Icc (a - δ) a, ⟪L i θ, deriv (L i) θ⟫ < 0
  rises : ∀ θ ∈ Icc b (b + δ), 0 < ⟪L i θ, deriv (L i) θ⟫

/-- A ball arc has tails. -/
theorem exists_tail (h : IsBallArc L i a b) : ∃ δ, IsTail L i a b δ := by
  have hc : Continuous fun θ => ⟪L i θ, deriv (L i) θ⟫ :=
    (L.contDiff i).continuous.inner ((L.contDiff i).continuous_deriv (by simp))
  obtain ⟨δ, hδ, hle, h₁, h₂⟩ := exists_endWindow
    (hc.continuousAt.eventually_lt continuousAt_const (real_inner_comm (L i a) _ ▸ h.enters))
    (continuousAt_const.eventually_lt hc.continuousAt (real_inner_comm (L i b) _ ▸ h.leaves))
    (δ₀ := (a + 2 * π - b) / 3) (by linarith [h.lt_period])
  exact ⟨δ, hδ, by linarith, h₁, h₂⟩

/-- The square of the distance falls along the first tail and rises along the second. -/
theorem IsTail.monotone {δ : ℝ} (h : IsTail L i a b δ) :
    StrictAntiOn (fun θ => ‖L i θ‖ ^ 2) (Icc (a - δ) a) ∧
      StrictMonoOn (fun θ => ‖L i θ‖ ^ 2) (Icc b (b + δ)) := by
  have hq := hasDerivAt_norm_sq (L.contDiff i)
  refine ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun θ _ => (hq θ).continuousAt.continuousWithinAt) fun θ hθ => ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun θ _ => (hq θ).continuousAt.continuousWithinAt) fun θ hθ => ?_⟩
  · rw [(hq θ).deriv]
    linarith [h.falls θ (interior_subset hθ)]
  · rw [(hq θ).deriv]
    linarith [h.rises θ (interior_subset hθ)]

/-- The raised square of the distance: unchanged on the places of the arc and on the halves of the
tails, and more than one by a fixed amount at all points away from the tails. -/
theorem exists_pushed (h : IsBallArc L i a b) {δ : ℝ} (ht : IsTail L i a b δ)
    (f : Link.Isotopy L L) (hf : FixesOffArc f i a b)
    (hin : ∀ t, ∀ θ ∈ Ioo a b, ‖f.toFun t i θ‖ < 1) :
    ∃ (N : E₃ → ℝ) (κ : ℝ), 0 < κ ∧ ContDiff ℝ ∞ N ∧ (∀ x, ‖x‖ ^ 2 ≤ N x) ∧
      (∀ x, 1 < N x → 0 ≤ fderiv ℝ N x x) ∧
      (∀ x ∈ arcPlaces f i a b, N x = ‖x‖ ^ 2) ∧
      (∀ θ ∈ Icc (a - δ / 2) a ∪ Icc b (b + δ / 2), N (L i θ) = ‖L i θ‖ ^ 2) ∧
      ∀ j θ, (j ≠ i ∨ θ ∈ Icc (b + δ) (a + 2 * π - δ)) → 1 + κ ≤ N (L j θ) := by
  have hδ := ht.pos
  have hgap := ht.gap
  have hper := h.lt_period
  have hab := h.lt
  set A := arcPlaces f i a b ∪ (L i '' Icc (a - δ / 2) a ∪ L i '' Icc b (b + δ / 2))
  set K := (L i '' Icc (b + δ) (a + 2 * π - δ)) ∪ ⋃ j ∈ {j | j ≠ i}, L j '' Icc 0 (2 * π)
  have hA : IsCompact A :=
    ((isCompact_Icc.prod isCompact_Icc).image (f.contDiff_apply i).continuous).union
      ((isCompact_Icc.image (L.contDiff i).continuous).union
        (isCompact_Icc.image (L.contDiff i).continuous))
  have hdisj : Disjoint K A := by
    refine disjoint_left.2 fun x hxK hxA => ?_
    obtain ⟨j, θ, hθ, rfl⟩ : ∃ j θ, (j ≠ i ∨ θ ∈ Icc (b + δ) (a + 2 * π - δ)) ∧ L j θ = x := by
      rcases hxK with ⟨θ, hθ, rfl⟩ | hxK
      · exact ⟨i, θ, .inr hθ, rfl⟩
      · obtain ⟨j, hj, θ, -, rfl⟩ := mem_iUnion₂.1 hxK
        exact ⟨j, θ, .inl hj, rfl⟩
    have key : ∀ φ ∈ Icc (a - δ / 2) (b + δ / 2), L j θ ≠ L i φ := fun φ hφ e => by
      obtain ⟨hji, k, hk⟩ := L.injective e
      rcases hθ with hj | hθ
      · exact hj hji
      have hlo : ((0 : ℤ) : ℝ) < k := by
        push_cast
        nlinarith [hθ.1, hφ.2, pi_pos]
      have hhi : (k : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        nlinarith [hθ.2, hφ.1, pi_pos]
      rw [Int.cast_lt] at hlo hhi
      omega
    have hoff : OffArc i a b j θ :=
      hθ.imp id fun hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rcases hxA with ⟨⟨t, φ⟩, ⟨-, hφ⟩, e⟩ | ⟨φ, hφ, e⟩ | ⟨φ, hφ, e⟩
    · rcases hφ.1.eq_or_lt with rfl | hlo
      · refine key a ⟨by linarith, by linarith⟩ (e.symm.trans ?_)
        show f.toFun t i a = L i a
        rw [← L.periodic i a, ← (f.toFun t).periodic i a]
        exact hf t i _ (.inr ⟨hper.le, le_rfl⟩)
      rcases hφ.2.eq_or_lt with rfl | hhi
      · exact key φ ⟨by linarith, by linarith⟩
          (e.symm.trans (hf t i φ (.inr ⟨le_rfl, hper.le⟩)))
      · exact (hin t φ ⟨hlo, hhi⟩).not_ge ((h.outside j θ hoff).trans_eq (congrArg norm e).symm)
    · exact key φ ⟨hφ.1, by linarith [hφ.2]⟩ e.symm
    · exact key φ ⟨by linarith [hφ.1], hφ.2⟩ e.symm
  obtain ⟨N, κ, hκ, hN, hNge, hNA, hNK, hNx⟩ :=
    exists_pushedNorm (isCompact_image_params L i _ _) hA hdisj
  refine ⟨N, κ, hκ, hN, hNge, hNx, fun x hx => hNA x (.inl hx),
    fun θ hθ => hNA _ (.inr (hθ.imp (mem_image_of_mem _) (mem_image_of_mem _))), fun j θ hθ => ?_⟩
  have hmem : L j θ ∈ K := by
    by_cases hji : j = i
    · subst hji
      exact .inl ⟨θ, hθ.resolve_left (not_not.2 rfl), rfl⟩
    · exact mem_image_params_of_ne L _ _ hji θ
  have := h.outside j θ (hθ.imp id fun hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  nlinarith [hNK _ hmem]

/-- Along the horizontal arc a slanted projection is the vertical one and keeps the distance. -/
theorem slantProj_arc (w : E₃) (hz : ∀ θ ∈ Icc a b, L i θ 2 = 0) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    slantProj w (L i θ) = Diagram.vertProj (L i θ) ∧
      ‖slantProj w (L i θ)‖ = ‖L i θ‖ := by
  have h := slantProj_of_horizontal w (hz θ hθ)
  refine ⟨h, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
  rw [h, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_three, hz θ hθ]
  simp [Diagram.vertProj]

/-- The vertical projection has no double point on a horizontal arc. -/
theorem injOn_vertProj_arc (h : IsBallArc L i a b) (hz : ∀ θ ∈ Icc a b, L i θ 2 = 0) :
    InjOn (fun θ => Diagram.vertProj (L i θ)) (Icc a b) := fun θ hθ φ hφ e => by
  have e' : L i θ = L i φ := by
    ext m
    fin_cases m
    · simpa [Diagram.vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
    · simpa [Diagram.vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
    · simpa using (hz θ hθ).trans (hz φ hφ).symm
  obtain ⟨-, k, hk⟩ := L.injective e'
  have hlo : ((-1 : ℤ) : ℝ) < k := by
    push_cast
    nlinarith [hθ.1, hθ.2, hφ.1, hφ.2, pi_pos, h.lt_period]
  have hhi : (k : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast
    nlinarith [hθ.1, hθ.2, hφ.1, hφ.2, pi_pos, h.lt_period]
  rw [Int.cast_lt] at hlo hhi
  obtain rfl : k = 0 := by omega
  simpa [sub_eq_zero] using hk

/-- The places off the arc stay away from the origin under a projection that sends none to it. -/
theorem exists_far (h : IsBallArc L i a b) {w : E₃}
    (hw : ∀ j θ, L j θ ≠ 0 → slantProj w (L j θ) ≠ 0) :
    ∃ m > 0, ∀ j θ, OffArc i a b j θ → m ≤ ‖slantProj w (L j θ)‖ := by
  set K := (L i '' Icc b (a + 2 * π)) ∪ ⋃ j ∈ {j | j ≠ i}, L j '' Icc 0 (2 * π)
  have hmem : ∀ j θ, OffArc i a b j θ → L j θ ∈ K := fun j θ hoff => by
    by_cases hji : j = i
    · subst hji
      exact .inl ⟨θ, hoff.resolve_left (not_not.2 rfl), rfl⟩
    · exact mem_image_params_of_ne L _ _ hji θ
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_image_params L i b (a + 2 * π)).exists_isMinOn
    ⟨L i b, hmem i b (.inr ⟨le_rfl, h.lt_period.le⟩)⟩ (slantProj w).continuous.norm.continuousOn
  refine ⟨_, norm_pos_iff.2 ?_, fun j θ hoff => hmin (hmem j θ hoff)⟩
  obtain ⟨j, θ, hoff, rfl⟩ : ∃ j θ, OffArc i a b j θ ∧ L j θ = x₀ := by
    rcases hx₀ with ⟨θ, hθ, rfl⟩ | hx₀
    · exact ⟨i, θ, .inr hθ, rfl⟩
    · obtain ⟨j, hj, θ, -, rfl⟩ := mem_iUnion₂.1 hx₀
      exact ⟨j, θ, .inl hj, rfl⟩
  refine hw j θ fun e => ?_
  have := h.outside j θ hoff
  rw [e, norm_zero] at this
  linarith

/-- Short parts of the tails along which the slanted projection moves away, in directions that
differ between the two. -/
theorem exists_slantTail (h : IsBallArc L i a b) (hz : ∀ θ ∈ Icc a b, L i θ 2 = 0) (w : E₃)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, δ' ≤ δ ∧
      (∀ θ ∈ Icc (a - δ') a, ⟪slantProj w (L i θ), slantProj w (deriv (L i) θ)⟫ < 0) ∧
      (∀ θ ∈ Icc b (b + δ'), 0 < ⟪slantProj w (L i θ), slantProj w (deriv (L i) θ)⟫) ∧
      ∀ θ ∈ Icc (a - δ') a, ∀ φ ∈ Icc b (b + δ'), ∀ c : ℝ, 0 < c →
        slantProj w (L i φ) ≠ c • slantProj w (L i θ) := by
  set P := slantProj w
  obtain ⟨hna, hnb, -⟩ := h.norm_closed
  have hPa : ‖P (L i a)‖ = 1 := (slantProj_arc w hz ⟨le_rfl, h.lt.le⟩).2.trans hna
  have hPb : ‖P (L i b)‖ = 1 := (slantProj_arc w hz ⟨h.lt.le, le_rfl⟩).2.trans hnb
  have hPL : ContDiff ℝ ∞ fun θ => P (L i θ) := P.contDiff.comp (L.contDiff i)
  have hd : ∀ θ, deriv (fun θ => P (L i θ)) θ = P (deriv (L i) θ) := fun θ =>
    (P.hasFDerivAt.comp_hasDerivAt θ ((L.contDiff i).differentiable (by simp) θ).hasDerivAt).deriv
  have hend : ∀ θ ∈ Icc a b, ⟪P (L i θ), P (deriv (L i) θ)⟫ = ⟪L i θ, deriv (L i) θ⟫ :=
    fun θ hθ => by
    have hsq : ∀ φ ∈ Icc a b, ‖P (L i φ)‖ ^ 2 = ‖L i φ‖ ^ 2 := fun φ hφ => by
      rw [(slantProj_arc w hz hφ).2]
    have := UniqueDiffWithinAt.eq_deriv (Icc a b) (uniqueDiffOn_Icc h.lt θ hθ)
      (hasDerivAt_norm_sq hPL θ).hasDerivWithinAt
      ((hasDerivAt_norm_sq (L.contDiff i) θ).hasDerivWithinAt.congr hsq (hsq θ hθ))
    rw [hd] at this
    linarith
  have hga : ⟪P (L i a), P (deriv (L i) a)⟫ < 0 := by
    rw [hend a ⟨le_rfl, h.lt.le⟩, real_inner_comm]
    exact h.enters
  have hgb : 0 < ⟪P (L i b), P (deriv (L i) b)⟫ := by
    rw [hend b ⟨h.lt.le, le_rfl⟩, real_inner_comm]
    exact h.leaves
  have hc : Continuous fun θ => ⟪P (L i θ), P (deriv (L i) θ)⟫ :=
    hPL.continuous.inner (P.continuous.comp ((L.contDiff i).continuous_deriv (by simp)))
  set dir : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => ‖P (L i θ)‖⁻¹ • P (L i θ)
  have hcd : ∀ θ, ‖P (L i θ)‖ = 1 → ContinuousAt dir θ := fun θ hθ =>
    (hPL.continuous.norm.continuousAt.inv₀ (by rw [hθ]; norm_num)).smul
      hPL.continuous.continuousAt
  have hne : dir a ≠ dir b := fun e => h.lt.ne <|
    injOn_vertProj_arc h hz ⟨le_rfl, h.lt.le⟩ ⟨h.lt.le, le_rfl⟩ <| by
      simp only [dir, hPa, hPb, inv_one, one_smul] at e
      rw [(slantProj_arc w hz ⟨le_rfl, h.lt.le⟩).1, (slantProj_arc w hz ⟨h.lt.le, le_rfl⟩).1] at e
      exact e
  have hd0 := half_pos (dist_pos.2 hne)
  obtain ⟨δ', hδ', hle, h₁, h₂⟩ := exists_endWindow
    ((hc.continuousAt.eventually_lt continuousAt_const hga).and
      ((hcd a hPa).eventually (Metric.ball_mem_nhds _ hd0)))
    ((continuousAt_const.eventually_lt hc.continuousAt hgb).and
      ((hcd b hPb).eventually (Metric.ball_mem_nhds _ hd0))) hδ
  refine ⟨δ', hδ', hle, fun θ hθ => (h₁ θ hθ).1, fun θ hθ => (h₂ θ hθ).1,
    fun θ hθ φ hφ c hc e => ?_⟩
  have e' : dir φ = dir θ := by
    simp only [dir]
    rw [e, norm_smul, norm_of_nonneg hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  have d₁ : dist (dir θ) (dir a) < _ := (h₁ θ hθ).2
  have d₂ : dist (dir φ) (dir b) < _ := (h₂ φ hφ).2
  rw [e'] at d₂
  rw [dist_comm] at d₁
  linarith [dist_triangle (dir a) (dir θ) (dir b)]

/-- A scaled and sheared link with monotone slanted tails has the arc over the disc. -/
theorem exists_isDiscArc_scaled (h : IsBallArc L i a b) (hz : ∀ θ ∈ Icc a b, L i θ 2 = 0)
    {w : E₃} {N : E₃ → ℝ} {M : Link (𝓡 3) E₃ n} {δ' ε η R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η) (hεR : ε < R) (hδ' : 0 < δ') (hgap : b + δ' ≤ a + 2 * π - δ')
    (hM : ∀ j θ, Diagram.vertProj (M j θ) =
      scaleFactor ε η N 1 (L j θ) • slantProj w (L j θ))
    (hNarc : ∀ θ ∈ Icc a b, N (L i θ) ≤ 1)
    (hNtail : ∀ θ ∈ Icc (a - δ') a ∪ Icc b (b + δ'), N (L i θ) = ‖L i θ‖ ^ 2)
    (hfar : ∀ j θ, (j ≠ i ∨ θ ∈ Icc (b + δ') (a + 2 * π - δ')) →
      1 + η ≤ N (L j θ) ∧ R < ‖slantProj w (L j θ)‖)
    (hqa : ∀ θ ∈ Icc (a - δ') a, ⟪L i θ, deriv (L i) θ⟫ < 0)
    (hqb : ∀ θ ∈ Icc b (b + δ'), 0 < ⟪L i θ, deriv (L i) θ⟫)
    (hga : ∀ θ ∈ Icc (a - δ') a, ⟪slantProj w (L i θ), slantProj w (deriv (L i) θ)⟫ < 0)
    (hgb : ∀ θ ∈ Icc b (b + δ'), 0 < ⟪slantProj w (L i θ), slantProj w (deriv (L i) θ)⟫)
    (hdir : ∀ θ ∈ Icc (a - δ') a, ∀ φ ∈ Icc b (b + δ'), ∀ c : ℝ, 0 < c →
      slantProj w (L i φ) ≠ c • slantProj w (L i θ)) :
    ∃ i a b, IsDiscArc M R i a b := by
  obtain ⟨hna, hnb, hclos⟩ := h.norm_closed
  set P := slantProj w
  have hS := scaleFactor_pos (η := η) (N := N) hε hε1 1
  have hnorm : ∀ j θ, ‖Diagram.vertProj (M j θ)‖ =
      scaleFactor ε η N 1 (L j θ) * ‖P (L j θ)‖ := fun j θ => by
    rw [hM, norm_smul, norm_of_nonneg (hS _).le]
  have harc : ∀ θ ∈ Icc a b, Diagram.vertProj (M i θ) = ε • Diagram.vertProj (L i θ) ∧
      ‖Diagram.vertProj (M i θ)‖ = ε * ‖L i θ‖ := fun θ hθ => by
    rw [hnorm, hM, scaleFactor_one_of_le hη (hNarc θ hθ), (slantProj_arc w hz hθ).2,
      (slantProj_arc w hz hθ).1]
    exact ⟨rfl, rfl⟩
  obtain ⟨hFpos, hFd, hF'⟩ := profileFactor_facts hε hε1 hη
  set F := profileFactor ε η
  set H' : ℝ → ℝ := fun θ =>
    deriv F (‖L i θ‖ ^ 2) * (2 * ⟪L i θ, deriv (L i) θ⟫) * ‖P (L i θ)‖ ^ 2 +
      F (‖L i θ‖ ^ 2) * (2 * ⟪P (L i θ), P (deriv (L i) θ)⟫)
  have hderiv : ∀ θ, (∀ᶠ φ in 𝓝 θ, φ ∈ Icc (a - δ') a ∪ Icc b (b + δ')) →
      2 * ⟪Diagram.vertProj (deriv (M i) θ), Diagram.vertProj (M i θ)⟫ = H' θ := fun θ he => by
    have h₁ : HasDerivAt (fun φ => ‖Diagram.vertProj (M i φ)‖ ^ 2)
        (2 * ⟪Diagram.vertProj (M i θ), Diagram.vertProj (deriv (M i) θ)⟫) θ :=
      (Diagram.vertProjL.hasFDerivAt.comp_hasDerivAt θ
        ((M.contDiff i).differentiable (by simp) θ).hasDerivAt).norm_sq
    have h₂ : HasDerivAt (fun φ => F (‖L i φ‖ ^ 2) * ‖P (L i φ)‖ ^ 2) (H' θ) θ :=
      ((hFd _).hasDerivAt.comp θ (hasDerivAt_norm_sq (L.contDiff i) θ)).mul
        (P.hasFDerivAt.comp_hasDerivAt θ
          ((L.contDiff i).differentiable (by simp) θ).hasDerivAt).norm_sq
    rw [real_inner_comm]
    refine h₁.unique (h₂.congr_of_eventuallyEq (he.mono fun φ hφ => ?_))
    show ‖Diagram.vertProj (M i φ)‖ ^ 2 = F (‖L i φ‖ ^ 2) * _
    rw [hnorm, mul_pow, scaleFactor_one, hNtail φ hφ]
    rfl
  refine exists_isDiscArc h.lt hδ' hgap hε.le hεR
    (fun θ hθ => (harc θ hθ).2.trans_le (mul_le_of_le_one_right hε.le (hclos θ hθ)))
    (by rw [(harc a ⟨le_rfl, h.lt.le⟩).2, hna, mul_one])
    (by rw [(harc b ⟨h.lt.le, le_rfl⟩).2, hnb, mul_one])
    (fun j θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ φ hφ e => ?_)
    fun θ hθ φ hφ e => ?_
  · rw [hnorm, scaleFactor_one_of_ge hη (hfar j θ hθ).1, one_mul]
    exact (hfar j θ hθ).2
  · have hI := Ioo_subset_Icc_self hθ
    have e := hderiv θ (Filter.eventually_of_mem (Icc_mem_nhds hθ.1 hθ.2) fun φ hφ => .inl hφ)
    have h₂ := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (hF' (‖L i θ‖ ^ 2)) (show 2 * ⟪L i θ, deriv (L i) θ⟫ ≤ 0 by linarith [hqa θ hI]))
        (sq_nonneg ‖P (L i θ)‖)
    have h₃ := mul_neg_of_pos_of_neg (hFpos (‖L i θ‖ ^ 2))
      (show 2 * ⟪P (L i θ), P (deriv (L i) θ)⟫ < 0 by linarith [hga θ hI])
    linarith
  · have hI := Ioo_subset_Icc_self hθ
    have e := hderiv θ (Filter.eventually_of_mem (Icc_mem_nhds hθ.1 hθ.2) fun φ hφ => .inr hφ)
    have h₂ := mul_nonneg (mul_nonneg (hF' (‖L i θ‖ ^ 2))
      (show 0 ≤ 2 * ⟪L i θ, deriv (L i) θ⟫ by linarith [hqb θ hI])) (sq_nonneg ‖P (L i θ)‖)
    have h₃ := mul_pos (hFpos (‖L i θ‖ ^ 2))
      (show 0 < 2 * ⟪P (L i θ), P (deriv (L i) θ)⟫ by linarith [hgb θ hI])
    linarith
  · replace e : Diagram.vertProj (M i θ) = Diagram.vertProj (M i φ) := e
    rw [(harc θ hθ).1, (harc φ hφ).1] at e
    exact injOn_vertProj_arc h hz hθ hφ (smul_right_injective _ hε.ne' e)
  · rw [hM, hM] at e
    refine hdir θ (Ico_subset_Icc_self hθ) φ (Ioc_subset_Icc_self hφ)
      ((scaleFactor ε η N 1 (L i φ))⁻¹ * scaleFactor ε η N 1 (L i θ))
      (mul_pos (inv_pos.2 (hS _)) (hS _)) ?_
    rw [mul_smul, e, inv_smul_smul₀ (hS _).ne']

variable {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- **Loops of a horizontal arc in the ball are forgotten where loops over discs are.** -/
theorem map_eq_id_of_horizontal (hΨ : HasDiscLoops Ψ) (h : IsBallArc L i a b)
    (hz : ∀ θ ∈ Icc a b, L i θ 2 = 0) (f : Link.Isotopy L L) (hf : FixesOffArc f i a b)
    (hin : ∀ t, ∀ θ ∈ Ioo a b, ‖f.toFun t i θ‖ < 1) : Ψ.map f = 𝟙 _ := by
  obtain ⟨hna, hnb, hclos⟩ := h.norm_closed
  obtain ⟨δ, ht⟩ := exists_tail h
  obtain ⟨hanti, hmono⟩ := ht.monotone
  have hδ := ht.pos
  have hgap := ht.gap
  obtain ⟨N, κ, hκ, hN, hNge, hNx, hNA, hNT, hNK⟩ := exists_pushed h ht f hf hin
  have hε2 : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 2) ∧ (1 : ℝ) / (k + 2) ≤ 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩
  have hη1 : ∀ l : ℕ, (0 : ℝ) < 1 / (l + 1) := fun l => by positivity
  -- the direction, chosen for all factors and widths at once
  obtain ⟨w, hw, hw0, hwreg⟩ := exists_regular_shear L fun kl : ℕ × ℕ =>
    (radialMotion hN (hη1 kl.2) (hε2 kl.1).1 (hε2 kl.1).2 hNx).move L 1
  set P := slantProj w
  obtain ⟨δ', hδ', hδ'δ, hga, hgb, hdir⟩ := exists_slantTail h hz w (half_pos hδ)
  -- the width
  have hqpa : 1 < ‖L i (a - δ')‖ ^ 2 := by
    simpa [hna] using hanti (show a - δ' ∈ Icc (a - δ) a from ⟨by linarith, by linarith⟩)
      ⟨by linarith, le_rfl⟩ (by linarith)
  have hqpb : 1 < ‖L i (b + δ')‖ ^ 2 := by
    simpa [hnb] using hmono ⟨le_rfl, by linarith⟩
      (show b + δ' ∈ Icc b (b + δ) from ⟨by linarith, by linarith⟩) (by linarith)
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt
    (lt_min hκ (lt_min (sub_pos.2 hqpa) (sub_pos.2 hqpb)))
  simp only [lt_min_iff] at hl
  -- the radius
  obtain ⟨m, hm0, hm⟩ := exists_far h hw0
  set c : ℝ := ‖P‖ + 1
  have hc1 : 1 ≤ c := by linarith [norm_nonneg P]
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < m / (2 * c) by positivity)
  set ε : ℝ := 1 / (k + 2) with hε
  obtain ⟨hε0, hε1⟩ : 0 < ε ∧ ε ≤ 1 := hε2 k
  have hεm : 2 * ε * c < m := by
    have : ε < m / (2 * c) := lt_of_le_of_lt (by rw [hε]; gcongr; norm_num) hk
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  set η : ℝ := 1 / (l + 1)
  set G := radialMotion hN (hη1 l) hε0 hε1 hNx
  set G' := shearMotion w hw
  have hεR : ε < 2 * ε * c := by nlinarith
  refine map_eq_id_of_movedLoop Ψ G (radialMotion_zero _ _ _ _ _) f
    (map_eq_id_of_movedLoop Ψ G' (shearMotion_zero w hw) _
      (hΨ _ _ (2 * ε * c) ⟨hwreg (k, l), ?_, ε * c, by nlinarith, fun t j θ hne => ?_⟩))
  · refine exists_isDiscArc_scaled h hz (w := w) (N := N) hε0 hε1 (hη1 l) hεR hδ' (by linarith)
      (fun j θ => ?_) (fun θ hθ => ?_) (fun θ hθ => hNT θ ?_) (fun j θ hθ => ?_)
      (fun θ hθ => ht.falls θ ⟨by linarith [hθ.1], hθ.2⟩)
      (fun θ hθ => ht.rises θ ⟨hθ.1, by linarith [hθ.2]⟩) hga hgb hdir
    · show Diagram.vertProj (shear w 1 (scaleFactor ε η N 1 (L j θ) • L j θ)) = _
      rw [← slantProj_apply, map_smul]
    · obtain ⟨ε', hε', hs⟩ := f.start'
      have hmem := mem_arcPlaces (i := i) f hθ 0
      rw [hs 0 hε'] at hmem
      rw [hNA _ hmem]
      exact pow_le_one₀ (norm_nonneg _) (hclos θ hθ)
    · exact hθ.imp (fun hθ => ⟨by linarith [hθ.1], hθ.2⟩) fun hθ => ⟨hθ.1, by linarith [hθ.2]⟩
    · have hoff : OffArc i a b j θ :=
        hθ.imp id fun hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      refine ⟨?_, hεm.trans_le (hm j θ hoff)⟩
      by_cases hji : j = i
      · subst hji
        replace hθ := hθ.resolve_left (not_not.2 rfl)
        rcases lt_or_ge θ (b + δ) with h₁ | h₁
        · have := hmono.monotoneOn (show b + δ' ∈ Icc b (b + δ) from ⟨by linarith, by linarith⟩)
            ⟨by linarith [hθ.1], h₁.le⟩ hθ.1
          linarith [hNge (L j θ)]
        rcases lt_or_ge (a + 2 * π - δ) θ with h₂ | h₂
        · have hqs : L j (θ - 2 * π) = L j θ := by
            rw [← L.periodic j (θ - 2 * π), sub_add_cancel]
          have := hanti.antitoneOn (a := θ - 2 * π) (b := a - δ')
            ⟨by linarith, by linarith [hθ.2]⟩ ⟨by linarith, by linarith⟩ (by linarith [hθ.2])
          simp only [hqs] at this
          linarith [hNge (L j θ)]
        · linarith [hNK j θ (.inr ⟨h₁, h₂⟩)]
      · linarith [hNK j θ (.inl hji)]
  · -- what moves stays over a smaller disc
    obtain ⟨θ', hcase, eL, ef⟩ := exists_param_offArc f i a b j θ
    have hne' : f.toFun t j θ' ≠ L j θ' := fun e => hne <| by
      show G'.toFun 1 (G.toFun 1 (f.toFun t j θ)) = G'.toFun 1 (G.toFun 1 (L j θ))
      rw [ef, eL, e]
    obtain ⟨rfl, hθ'⟩ := hcase.resolve_left fun hoff => hne' (hf t j θ' hoff)
    have hsmall : ∀ x ∈ arcPlaces f j a b, ‖x‖ < 1 →
        ‖Diagram.vertProj (G'.toFun 1 (G.toFun 1 x))‖ ≤ ε * c := fun x hx hx1 => by
      show ‖Diagram.vertProj (shear w 1 (scaleFactor ε η N 1 x • x))‖ ≤ _
      rw [← slantProj_apply, scaleFactor_one_of_le (hη1 l)
        ((hNA x hx).trans_le (pow_le_one₀ (norm_nonneg _) hx1.le)), map_smul, norm_smul,
        norm_of_nonneg hε0.le]
      exact mul_le_mul_of_nonneg_left
        ((P.le_opNorm x).trans (by nlinarith [norm_nonneg P, norm_nonneg x])) hε0.le
    refine ⟨?_, ?_⟩
    · show ‖Diagram.vertProj (G'.toFun 1 (G.toFun 1 (L j θ)))‖ ≤ _
      rw [eL]
      obtain ⟨ε', hε', hs⟩ := f.start'
      have hmem := mem_arcPlaces (i := j) f (Ioo_subset_Icc_self hθ') 0
      rw [hs 0 hε'] at hmem
      exact hsmall _ hmem (h.inside θ' hθ')
    · show ‖Diagram.vertProj (G'.toFun 1 (G.toFun 1 (f.toFun t j θ)))‖ ≤ _
      rw [ef]
      exact hsmall _ (mem_arcPlaces f (Ioo_subset_Icc_self hθ') t) (hin t θ' hθ')

end FloerLinks.SphereLoops

end

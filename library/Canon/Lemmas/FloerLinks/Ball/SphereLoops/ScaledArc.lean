/-
Loops of an arc outside the unit ball are scaled until the arc crosses the sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.IsotopySegment
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Interface
import Canon.Lemmas.Knot.Perturbation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Outer arcs that cross the sphere

A loop of links moves one arc outside the unit ball, and everything else rests in the ball.  The
arc may touch the sphere at its ends.  Multiplying its component by a factor that is greater than
one on the arc and less than one off it makes the arc cross the sphere.  For factors close to one
the loop stays a loop of links, as links over a compact set of parameters are stable, and the
values of isotopies forget it exactly when they forget the scaled loop.

## Main definitions and results

* `FloerLinks.SphereLoops.MovesOuterArc`: loops of an arc outside a set.
* `FloerLinks.SphereLoops.eventually_exists_link`: families of closed curves that are links over
  a compact set of parameters are links near it.
* `FloerLinks.SphereLoops.map_eq_id_of_square`: two opposite sides of a square of links are
  forgotten together if the other two agree.
* `FloerLinks.SphereLoops.MovesOuterArc.exists_scaled`: the scaled loop.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Knot Set CategoryTheory Metric Filter

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L L' : Link (𝓡 3) E₃ n} {f : Link.Isotopy L L} {i : Fin n} {a b : ℝ}

/-- The loop moves one arc outside the set `B`, and everything else rests in `B`. -/
structure MovesOuterArc (B : Set E₃) (f : Link.Isotopy L L) (i : Fin n) (a b : ℝ) : Prop where
  lt : a < b
  lt_period : b < a + 2 * Real.pi
  finish : f.toFun 1 = L
  outside : ∀ t, ∀ θ ∈ Ioo a b, f.toFun t i θ ∉ B
  inside : ∀ j θ, OffArc i a b j θ → L j θ ∈ B
  fixes : FixesOffArc f i a b

/-- **Smooth families of closed curves that are links over a compact set of parameters are links
near it.** -/
theorem eventually_exists_link {K : Set ℝ} (hK : IsCompact K) {γ : ℝ × ℝ → Fin n → ℝ → E₃}
    (hγ : ∀ j, ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => γ x.1 j x.2)
    (hper : ∀ q j, Function.Periodic (γ q j) (2 * Real.pi))
    (h0 : ∀ t ∈ K, ∃ M : Link (𝓡 3) E₃ n, ∀ j θ, M j θ = γ (0, t) j θ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, ∃ M : Link (𝓡 3) E₃ n, ∀ j θ, M j θ = γ (s, t) j θ := by
  refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
  obtain ⟨M, hM⟩ := h0 t ht
  obtain ⟨ε, hε, h⟩ := M.exists_pos_forall_isotopic_add
  -- continuous families of closed curves that vanish at one parameter are small near it
  have hsmall : ∀ {g : ℝ × ℝ → Fin n → ℝ → E₃},
      (∀ j, Continuous fun x : (ℝ × ℝ) × ℝ => g x.1 j x.2) →
      (∀ q j, Function.Periodic (g q j) (2 * Real.pi)) → (∀ j θ, g (0, t) j θ = 0) →
      ∀ᶠ q in 𝓝 ((0 : ℝ), t), ∀ j θ, ‖g q j θ‖ ≤ ε := fun {g} hg hp hz => by
    have : ∀ᶠ q in 𝓝 ((0 : ℝ), t), ∀ j, ∀ θ ∈ Icc 0 (2 * Real.pi), ‖g q j θ‖ < ε :=
      eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ =>
        (hg j).norm.continuousAt.eventually_lt continuousAt_const (by simpa [hz] using hε)
    filter_upwards [this] with q hq j θ
    obtain ⟨u, hu, e⟩ := (hp q j).exists_mem_Ico₀ Real.two_pi_pos θ
    exact e ▸ (hq j u (Ico_subset_Icc_self hu)).le
  let p : ℝ × ℝ → Fin n → ℝ → E₃ := fun q j θ => γ q j θ - γ (0, t) j θ
  have hp : ∀ j, ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => p x.1 j x.2 := fun j =>
    (hγ j).sub ((hγ j).comp (contDiff_const.prodMk contDiff_snd))
  have hpp : ∀ q j, Function.Periodic (p q j) (2 * Real.pi) := fun q j => (hper q j).sub (hper _ j)
  have hp' : ∀ q j θ, deriv (p q j) θ =
      fderiv ℝ (fun x : (ℝ × ℝ) × ℝ => p x.1 j x.2) (q, θ) (0, 1) := fun q j θ =>
    ((((hp j).differentiable (by simp) (q, θ)).hasFDerivAt.comp θ
      (hasFDerivAt_prodMk_right q θ)).hasDerivAt).deriv
  filter_upwards [hsmall (fun j => (hp j).continuous) hpp fun j θ => sub_self _,
    hsmall (g := fun q j => deriv (p q j))
      (fun j => by
        simp only [hp']
        exact ((hp j).continuous_fderiv (by simp)).clm_apply continuous_const)
      (fun q j => Perturbation.periodic_deriv (hpp q j)) fun j θ => by simp [p]] with q h1 h2
  obtain ⟨M', hM', -⟩ := h (p q) (fun j => (hp j).comp (contDiff_const.prodMk contDiff_id)) (hpp q)
    h1 h2
  exact ⟨M', fun j θ => by rw [hM', hM]; exact add_sub_cancel _ _⟩

variable {C : Type*} [Category C] {Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C}

/-- **The value one passes across a square of links** whose other two sides agree. -/
theorem map_eq_id_of_square {Q : ℝ × ℝ → Link (𝓡 3) E₃ n} (hQ : Link.IsLinkFamily Q)
    (f : Link.Isotopy L L) (hf : ∀ t, Q (0, t) = f.toFun t) (g : Link.Isotopy L' L')
    (hg : ∀ t, Q (1, t) = g.toFun t) (hs : ∀ s, Q (s, 1) = Q (s, 0)) (hid : Ψ.map g = 𝟙 _) :
    Ψ.map f = 𝟙 _ := by
  have h0 : ∀ {N : Link (𝓡 3) E₃ n} (h : Link.Isotopy N N), h.toFun 0 = N := fun h => by
    obtain ⟨ε, hε, hs⟩ := h.start'
    exact hs 0 hε
  have q00 : Q (0, 0) = L := (hf 0).trans (h0 f)
  have q10 : Q (1, 0) = L' := (hg 0).trans (h0 g)
  have q01 : Q (0, 1) = L := (hs 0).trans q00
  have q11 : Q (1, 1) = L' := (hs 1).trans q10
  have left : Ψ.segTo hQ (0, 0) (0, 1) q00 q01 = Ψ.map f := by
    rw [Ball.map_eq_segTo f (h0 f) ((hf 1).symm.trans q01)]
    exact Ψ.segTo_congr _ _ (fun s => by simp [hf]) _ _ _ _
  have right : Ψ.segTo hQ (1, 0) (1, 1) q10 q11 = 𝟙 _ := by
    rw [← hid, Ball.map_eq_segTo g (h0 g) ((hg 1).symm.trans q11)]
    exact Ψ.segTo_congr _ _ (fun s => by simp [hg]) _ _ _ _
  have ends : Ψ.segTo hQ (0, 1) (1, 1) q01 q11 = Ψ.segTo hQ (0, 0) (1, 0) q00 q10 :=
    Ψ.segTo_congr _ _ (fun s => by simp [hs]) _ _ _ _
  have e := (Ψ.segTo_comp hQ q00 q01 q11).trans (Ψ.segTo_comp hQ q00 q10 q11).symm
  rw [left, right, ends, Category.comp_id] at e
  have e' := congrArg (· ≫ Ψ.segTo hQ (1, 0) (0, 0) q10 q00) e
  simpa [Category.assoc, Ψ.segTo_comp hQ q00 q10 q00, Ψ.segTo_self] using e'

/-- The factor `1 + s ρ`, where the function `ρ` of the parameter is positive on the arc and not
off it. -/
def arcFactor (a b s θ : ℝ) : ℝ :=
  1 + s * (Real.cos (θ - (a + b) / 2) - Real.cos ((b - a) / 2))

theorem one_lt_arcFactor (hb : b < a + 2 * Real.pi) {s θ : ℝ} (hs : 0 < s)
    (hθ : θ ∈ Ioo a b) : 1 < arcFactor a b s θ := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (θ - (a + b) / 2))
    (by linarith : (b - a) / 2 ≤ Real.pi) (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  rw [Real.cos_abs] at h
  exact lt_add_of_pos_right 1 (mul_pos hs (sub_pos.2 h))

theorem arcFactor_le_one (hab : a < b) {s θ : ℝ} (hs : 0 ≤ s)
    (hθ : θ ∈ Icc b (a + 2 * Real.pi)) : arcFactor a b s θ ≤ 1 := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (θ - (a + b) / 2 - Real.pi))
    (by linarith : Real.pi - (b - a) / 2 ≤ Real.pi)
    (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  rw [Real.cos_abs, Real.cos_sub_pi, Real.cos_pi_sub, neg_le_neg_iff] at h
  have := mul_nonneg hs (sub_nonneg.2 h)
  unfold arcFactor
  linarith

theorem arcFactor_pos {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 2) (θ : ℝ) : 0 < arcFactor a b s θ := by
  have h1 := Real.neg_one_le_cos (θ - (a + b) / 2)
  have h2 := Real.cos_le_one ((b - a) / 2)
  unfold arcFactor
  nlinarith

theorem contDiff_arcFactor : ContDiff ℝ ∞ fun x : ℝ × ℝ => arcFactor a b x.1 x.2 := by
  unfold arcFactor
  fun_prop

theorem arcFactor_start (s : ℝ) : arcFactor a b s a = 1 := by
  rw [arcFactor, ← Real.cos_neg, show -(a - (a + b) / 2) = (b - a) / 2 by ring]
  simp

theorem arcFactor_finish (s : ℝ) : arcFactor a b s b = 1 := by
  rw [arcFactor, show b - (a + b) / 2 = (b - a) / 2 by ring]
  simp

theorem hasDerivAt_arcFactor (s θ : ℝ) :
    HasDerivAt (arcFactor a b s) (-(s * Real.sin (θ - (a + b) / 2))) θ := by
  have h := (((hasDerivAt_id θ).sub_const ((a + b) / 2)).cos.sub_const
    (Real.cos ((b - a) / 2))).const_mul s |>.const_add 1
  exact h.congr_deriv (by simp)

/-- **A loop of an outer arc of the unit ball is scaled to one that crosses the sphere** at both
ends of the arc. -/
theorem MovesOuterArc.exists_scaled (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)
    (h : MovesOuterArc (closedBall 0 1) f i a b) :
    ∃ (M : Link (𝓡 3) E₃ n) (g : Link.Isotopy M M), MovesOuterArc (closedBall 0 1) g i a b ∧
      (∀ j θ, ∃ r : ℝ, 0 < r ∧ M j θ = r • L j θ) ∧
      0 < ⟪deriv (M i) a, M i a⟫ ∧ ⟪deriv (M i) b, M i b⟫ < 0 ∧
      (Ψ.map g = 𝟙 _ → Ψ.map f = 𝟙 _) := by
  obtain ⟨hab, hb, hf1, hout, hin, hfix⟩ := h
  simp only [mem_closedBall_zero_iff, not_le] at hout hin
  obtain ⟨ε₀, hε₀, hstart⟩ := f.start'
  obtain ⟨ε₁, hε₁, hfinish⟩ := f.finish'
  have hf0 : f.toFun 0 = L := hstart 0 hε₀
  let γ : ℝ × ℝ → Fin n → ℝ → E₃ := fun q j θ =>
    (if j = i then arcFactor a b q.1 θ else 1) • f.toFun q.2 j θ
  have hγ : ∀ j, ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => γ x.1 j x.2 := fun j => by
    have h := f.contMDiff' j
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    have h1 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => if j = i then arcFactor a b x.1.1 x.2 else 1 := by
      split_ifs
      exacts [contDiff_arcFactor.comp (f := fun x : (ℝ × ℝ) × ℝ => (x.1.1, x.2)) (by fun_prop),
        contDiff_const]
    exact h1.smul ((contMDiff_iff_contDiff.1 h).comp (f := fun x : (ℝ × ℝ) × ℝ => (x.1.2, x.2))
      (by fun_prop))
  have hper : ∀ q j, Function.Periodic (γ q j) (2 * Real.pi) := fun q j θ => by
    have h1 : arcFactor a b q.1 (θ + 2 * Real.pi) = arcFactor a b q.1 θ := by
      rw [arcFactor, add_sub_right_comm, Real.cos_add_two_pi, arcFactor]
    simp only [γ, h1, (f.toFun q.2).periodic j θ]
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ M : Link (𝓡 3) E₃ n, ∀ j θ, M j θ = γ (0, t) j θ := fun t _ =>
    ⟨f.toFun t, fun j θ => by simp [γ, arcFactor]⟩
  obtain ⟨ε, hε, hlink⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_exists_link isCompact_Icc hγ hper h0)
  obtain ⟨s₀, hs₀, hs₀ε, hs₀2⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < ε ∧ s₀ < 1 / 2 :=
    ⟨min (ε / 2) (1 / 4), by positivity, (min_le_left _ _).trans_lt (half_lt_self hε),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  -- the square of links between the loop and the scaled one
  have hall : ∀ q : ℝ × ℝ, ∃ M : Link (𝓡 3) E₃ n, ∀ j θ,
      M j θ = γ (s₀ * Real.smoothTransition q.1, q.2) j θ := fun q => by
    have hσ : dist (s₀ * Real.smoothTransition q.1) 0 < ε := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs₀.le
        (Real.smoothTransition.nonneg _))]
      exact (mul_le_of_le_one_right hs₀.le (Real.smoothTransition.le_one _)).trans_lt hs₀ε
    obtain ⟨t, ht, e⟩ : ∃ t ∈ Icc (0 : ℝ) 1, f.toFun q.2 = f.toFun t := by
      rcases lt_or_ge q.2 0 with h | h
      · exact ⟨0, by simp, by rw [hstart _ (h.trans hε₀), hf0]⟩
      rcases lt_or_ge 1 q.2 with h' | h'
      exacts [⟨1, by simp, hfinish _ (by linarith)⟩, ⟨q.2, ⟨h, h'⟩, rfl⟩]
    obtain ⟨M, hM⟩ := hlink hσ t ht
    exact ⟨M, fun j θ => by rw [hM]; simp only [γ, e]⟩
  choose Q hQ using hall
  have hQf : Link.IsLinkFamily Q := fun j => by
    have h : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => Q x.1 j x.2 := by
      simp only [hQ]
      exact (hγ j).comp (f := fun x : (ℝ × ℝ) × ℝ =>
        ((s₀ * Real.smoothTransition x.1.1, x.1.2), x.2))
        (((contDiff_const.mul (Real.smoothTransition.contDiff.comp
          (contDiff_fst.comp contDiff_fst))).prodMk (contDiff_snd.comp contDiff_fst)).prodMk
          contDiff_snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contMDiff
  have hQe : ∀ s t t', f.toFun t = f.toFun t' → Q (s, t) = Q (s, t') := fun s t t' e =>
    Link.ext fun j θ => by rw [hQ, hQ]; simp only [γ, e]
  let g : Link.Isotopy (Q (1, 0)) (Q (1, 0)) :=
    { toFun := fun t => Q (1, t)
      contMDiff' := hQf.comp (φ := fun t : ℝ => ((1 : ℝ), t)) (contDiff_const.prodMk contDiff_id)
      start' := ⟨ε₀, hε₀, fun t ht => hQe _ _ _ (by rw [hstart t ht, hf0])⟩
      finish' := ⟨ε₁, hε₁, fun t ht => hQe _ _ _ (hfinish t ht)⟩
      isReparametrization' := by
        rw [hQe 1 1 0 (by rw [hf1, hf0])]
        exact (Link.Isotopy.refl _).isReparametrization' }
  have hg : ∀ t θ, Q (1, t) i θ = arcFactor a b s₀ θ • f.toFun t i θ := fun t θ => by
    simp [hQ, γ]
  have hg' : ∀ t j θ, j ≠ i → Q (1, t) j θ = f.toFun t j θ := fun t j θ hj => by
    simp [hQ, γ, hj]
  have hpos := arcFactor_pos (a := a) (b := b) hs₀.le hs₀2
  -- the ends of the arc lie on the sphere, which it does not enter there
  have hclosed : ∀ θ ∈ Icc a b, 1 ≤ ‖L i θ‖ := by
    rw [← closure_Ioo hab.ne]
    exact fun θ hθ => closure_minimal (fun s hs => (hf0 ▸ hout 0 s hs).le)
      (isClosed_le continuous_const ((L.contMDiff i).continuous.norm)) hθ
  have hna : ‖L i a‖ = 1 := (hclosed a (left_mem_Icc.2 hab.le)).antisymm'
    (L.periodic i a ▸ hin i _ (Or.inr ⟨hb.le, le_rfl⟩))
  have hnb : ‖L i b‖ = 1 := (hclosed b (right_mem_Icc.2 hab.le)).antisymm'
    (hin i b (Or.inr ⟨le_rfl, hb.le⟩))
  have hd : ∀ θ, HasDerivAt (L i) (deriv (L i) θ) θ := fun θ =>
    ((L.contMDiff i).contDiff.differentiable (by simp) θ).hasDerivAt
  have hmin : ∀ θ ∈ Icc a b, ‖L i θ‖ = 1 → ∀ u ∈ Icc a b, 0 ≤ (u - θ) * ⟪deriv (L i) θ, L i θ⟫ :=
    fun θ hθ h1 u hu => by
      have h2 : IsLocalMinOn (fun s => ‖L i s‖ ^ 2) (Icc a b) θ :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => by
          simp only [h1]
          exact pow_le_pow_left₀ zero_le_one (hclosed s hs) 2
      have h3 := h2.hasFDerivWithinAt_nonneg (hd θ).norm_sq.hasFDerivAt.hasFDerivWithinAt
        (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc a b).segment_subset hθ hu))
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h3
      rw [real_inner_comm]
      linarith
  have hcross : ∀ θ, arcFactor a b s₀ θ = 1 → ‖L i θ‖ = 1 →
      ⟪deriv (Q (1, 0) i) θ, Q (1, 0) i θ⟫ =
        ⟪deriv (L i) θ, L i θ⟫ - s₀ * Real.sin (θ - (a + b) / 2) := fun θ h1 h2 => by
    have e : Q (1, 0) i = arcFactor a b s₀ • L i := funext fun θ => by rw [hg, hf0]; rfl
    rw [e, ((hasDerivAt_arcFactor s₀ θ).smul (hd θ)).deriv]
    simp only [Pi.smul_apply', h1, one_smul, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, h2]
    ring
  refine ⟨Q (1, 0), g, ⟨hab, hb, hQe 1 1 0 (by rw [hf1, hf0]), fun t θ hθ => ?_, fun j θ hj => ?_,
    fun t j θ hj => ?_⟩, fun j θ => ?_, ?_, ?_, map_eq_id_of_square hQf f (fun t => ?_) g
      (fun t => rfl) fun s => hQe _ _ _ (by rw [hf1, hf0])⟩
  · show Q (1, t) i θ ∉ closedBall 0 1
    rw [hg, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hpos θ).le, not_le]
    exact one_lt_mul_of_lt_of_le (one_lt_arcFactor hb hs₀ hθ) (hout t θ hθ).le
  · by_cases hji : j = i
    · subst hji
      rw [hg, hf0, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hpos θ).le]
      exact mul_le_one₀ (arcFactor_le_one hab hs₀.le (hj.resolve_left (· rfl))) (norm_nonneg _)
        (hin j θ hj)
    · rw [hg' _ _ _ hji, hf0, mem_closedBall_zero_iff]
      exact hin j θ hj
  · show Q (1, t) j θ = Q (1, 0) j θ
    rw [hQ, hQ]
    simp only [γ, hfix t j θ hj, hf0]
  · by_cases hji : j = i
    · subst hji
      exact ⟨_, hpos θ, by rw [hg, hf0]⟩
    · exact ⟨1, one_pos, by rw [hg' _ _ _ hji, hf0, one_smul]⟩
  · have h1 := hmin a (left_mem_Icc.2 hab.le) hna b (right_mem_Icc.2 hab.le)
    have h2 := Real.sin_pos_of_pos_of_lt_pi (x := (b - a) / 2) (by linarith) (by linarith)
    rw [hcross a (arcFactor_start s₀) hna, show a - (a + b) / 2 = -((b - a) / 2) by ring,
      Real.sin_neg]
    nlinarith [nonneg_of_mul_nonneg_right h1 (sub_pos.2 hab), mul_pos hs₀ h2]
  · have h1 := hmin b (right_mem_Icc.2 hab.le) hnb a (left_mem_Icc.2 hab.le)
    have h2 := Real.sin_pos_of_pos_of_lt_pi (x := (b - a) / 2) (by linarith) (by linarith)
    rw [hcross b (arcFactor_finish s₀) hnb, show b - (a + b) / 2 = (b - a) / 2 by ring]
    nlinarith [nonpos_of_mul_nonneg_right h1 (sub_neg.2 hab), mul_pos hs₀ h2]
  · exact Link.ext fun j θ => by simp [hQ, γ, arcFactor]

end FloerLinks.SphereLoops

end

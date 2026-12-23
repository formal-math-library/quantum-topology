/-
Handle slides are brought into good position.
-/
import Canon.Lemmas.Kirby.DiskValue.Against
import Canon.Lemmas.Kirby.DiskValue.BoxPassage
import Canon.Lemmas.Kirby.DiskValue.Directions
import Canon.Lemmas.Kirby.DiskValue.LoopComponent
import Canon.Lemmas.Kirby.DiskValue.LoopWindow
import Canon.Lemmas.Kirby.DiskValue.SlidPoints
import Canon.Lemmas.Kirby.DiskValue.SlideTube
import Canon.Lemmas.Kirby.DiskValue.SlideWindow
import Canon.Lemmas.Kirby.DiskValue.SortedPassages
import Canon.Lemmas.Kirby.DiskValue.StraightWindows
import Canon.Lemmas.Kirby.DiskValue.StrandDirection

/-!
# Handle slides in good position

A component of a Kirby tangle slides over a closed one.  The Kirby tangle moves such that a diagram
shows it, the disks have windows, and the closed component with its framing passes straight through
these windows.

## Main results

* `Kirby.DiskValue.exists_isInPosition`: the statement above.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB Manifold
open FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Kirby.DiskValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {S : V}
  {X Y : Finset ℝ} {K : CubeTangle X Y} {a : ℝ × ℝ → ℝ × ℝ × ℝ} {A B : Boundary V}

/-- The framing of a curve on a Kirby tangle may be changed by multiples of the tangent. -/
theorem mem_halfPlanes_of_hasDerivAt {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ∀ s, γ s ∈ K.undotted) {s : ℝ}
    {v : ℝ × ℝ × ℝ} (h : HasDerivAt γ v s) (c : ℝ) :
    (γ s, (0, -1, 0) + c • v) ∈ halfPlanes K.toKirbyTangle.toFramedTangleB := by
  obtain ⟨l, w, hw, e⟩ := K.toKirbyTangle.exists_mem_jets_of_hasDerivWithinAt
    (h.hasDerivWithinAt (s := univ)) uniqueDiffWithinAt_univ (hγ s) (Eventually.of_forall hγ)
  rw [mem_halfPlanes_iff (mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard (hγ s))
    (K.toKirbyTangle.jets_subset_orientedCarrier hw)]
  exact ⟨1, c * l, one_pos, by rw [one_smul, e, smul_smul]⟩

/-- The period of a parallel. -/
theorem _root_.Kirby.CubeTangle.IsParallel.add_zsmul (h : K.IsParallel a) (t u : ℝ)
    (n : ℤ) : a (t + n • 4, u) = a (t, u) :=
  Function.Periodic.zsmul (f := fun t => a (t, u)) (fun t => h.2.1 t u) n t

/-- The closed component of a parallel is run through once in a period. -/
theorem _root_.Kirby.CubeTangle.IsParallel.exists_eq_add_zsmul (h : K.IsParallel a)
    {s s' : ℝ} (e : a (s, 0) = a (s', 0)) : ∃ n : ℤ, s = s' + n • 4 := by
  obtain ⟨n, hn, hn'⟩ := exists_sub_mem_Ico h.2.1 s
  obtain ⟨m, hm, hm'⟩ := exists_sub_mem_Ico h.2.1 s'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 := (Prod.mk.inj (h.1.2.1 (mk_mem_prod hn h0) (mk_mem_prod hm h0)
    ((hn' s 0).trans (e.trans (hm' s' 0).symm)))).1
  refine ⟨n - m, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  linarith

/-- The closed component of a parallel has no double points in a period. -/
theorem _root_.Kirby.CubeTangle.IsParallel.injOn_Ico (h : K.IsParallel a) :
    InjOn (fun s => a (s, 0)) (Ico 0 4) := by
  intro s hs s' hs' e
  obtain ⟨n, rfl⟩ := h.exists_eq_add_zsmul e
  have h1 : (n : ℝ) * 4 < 4 := by linarith [hs.2, hs'.1, zsmul_eq_mul (4 : ℝ) n]
  have h2 : (-4 : ℝ) < n * 4 := by linarith [hs.1, hs'.2, zsmul_eq_mul (4 : ℝ) n]
  obtain rfl : n = 0 := by
    norm_cast at h1 h2
    omega
  simp

/-- **The times of the crossings.** -/
theorem exists_crossingTimes {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (h : ∀ Δ ∈ K.disks, ∀ t, γ t ∈ Δ → ∀ᶠ s in 𝓝 t, γ s ∈ Δ → s = t) {I : Set ℝ}
    (hI : IsCompact I) : ∃ (n : ℕ) (t : Fin n → ℝ), StrictMono t ∧
      ∀ s, (∃ j, t j = s) ↔ s ∈ I ∧ ∃ Δ ∈ K.disks, γ s ∈ Δ := by
  have hf := K.finite_mem_disks hγ h hI
  refine ⟨_, hf.toFinset.orderEmbOfFin rfl, OrderEmbedding.strictMono _, fun s => ?_⟩
  have h1 := hf.toFinset.range_orderEmbOfFin rfl
  rw [hf.coe_toFinset] at h1
  exact (Set.ext_iff.1 h1 s)

/-- The derivative of a tube in coordinates with the time upwards and the framing to the front. -/
theorem fderiv_upright {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hA : Differentiable ℝ A) (t : ℝ)
    (q v : ℝ × ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ × ℝ => A (t + q.2.2, q.1, -q.2.1)) q v =
      fderiv ℝ A (t + q.2.2, q.1, -q.2.1) (v.2.2, v.1, -v.2.1) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) q
  have h1 := (hA (t + q.2.2, q.1, -q.2.1)).hasFDerivAt.comp q
    ((h.snd.snd.const_add t).prodMk (h.fst.prodMk h.snd.fst.fun_neg))
  exact congrArg (fun L => L v) h1.fderiv

/-- **The windows of the disks along a tube.**  The disks near the middle line of the tube are
cross-sections of it. -/
theorem exists_tubeWindows (hS : Sᘁ = S) {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hA : ContDiff ℝ ∞ A)
    (hAK : ∀ s, A (s, 0, 0) ∈ K.undotted)
    (hAw : ∀ s, ∃ c : ℝ,
      fderiv ℝ A (s, 0, 0) (0, 0, 1) = (0, -1, 0) + c • fderiv ℝ A (s, 0, 0) (1, 0, 0))
    (hAd : ∀ s, det3 (fderiv ℝ A (s, 0, 0) (1, 0, 0)) (fderiv ℝ A (s, 0, 0) (0, 1, 0))
      (fderiv ℝ A (s, 0, 0) (0, 0, 1)) < 0)
    (hAΔ : ∀ Δ ∈ K.disks, ∀ t, A (t, 0, 0) ∈ Δ → ∀ᶠ q in 𝓝 (t, 0, 0), A q ∈ Δ ↔ q.1 = t)
    {I : Set ℝ} (hI : IsCompact I) (hinj : InjOn (fun s => A (s, 0, 0)) I)
    {F : Set (ℝ × ℝ × ℝ)} (hF : IsClosed F) (hFK : ∀ Δ ∈ K.disks, Disjoint Δ F) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m n : ℕ) (Δ : Fin m → Set (ℝ × ℝ × ℝ)) (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (P Q : Boundary V)
      (D : Diagram P Q) (Ω : Fin m → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Z : Fin m → Boundary V)
      (t : Fin n → ℝ) (k : Fin n → Fin m) (y σ γ : Fin n → ℝ),
      K.disks = range Δ ∧ IsSupportedFamily (Fᶜ ∩ openBox 1 1) Θ ∧ P.IsCentred ∧ Q.IsCentred ∧
        D.graph.coupons = 0 ∧ IsColoured S D ∧ framedPoints D.figure =
          pushPair (toCube ∘ Θ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB ∧
        (∀ k, IsWindow D.figure (toCube ∘ Θ 1 '' Δ k) (Ω k) (Z k) ∧
          MapsTo (Ω k) (Icc 0 1) (toCube '' Fᶜ)) ∧
        (Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1)) ∧
        (∀ s, (∃ j, t j = s) ↔ s ∈ I ∧ ∃ Δ ∈ K.disks, A (s, 0, 0) ∈ Δ) ∧
        (∀ j j', j < j' → t j + 1 / γ j < t j' - 1 / γ j') ∧
        ∀ j, A (t j, 0, 0) ∈ Δ (k j) ∧ (∃ b ∈ (Z (k j)).pts, b.1.2 = y j) ∧
          (σ j = 1 ∨ σ j = -1) ∧ 0 < γ j ∧ 1 / γ j < ε ∧ ∃ τ > 0, ∀ v u w : ℝ, |v| < 1 → |u| < τ →
            |w| < τ → toCube (Θ 1 (A (t j + v / γ j, u, w))) =
              Ω (k j) (1 / 2 + w, y j + σ j * u, 1 / 2 + σ j * v) := by
  have hγ : Continuous fun s => A (s, 0, 0) := hA.continuous.comp (by fun_prop)
  obtain ⟨n, t, ht, htI⟩ := exists_crossingTimes (K := K) hγ (fun Δ hΔ t ht => by
    have h1 : Tendsto (fun s : ℝ => (s, (0 : ℝ), (0 : ℝ))) (𝓝 t) (𝓝 (t, 0, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [h1.eventually (hAΔ Δ hΔ t ht)] with s hs using hs.1) hI
  -- the distance of the times
  obtain ⟨δ, hδ, hδ0, hδε⟩ : ∃ δ : ℝ, (∀ p : Fin n × Fin n, p.1 < p.2 → t p.1 + δ < t p.2 - δ) ∧
      0 < δ ∧ δ < ε := by
    refine ((eventually_all.2 fun p => ?_).and (Ioo_mem_nhdsGT hε)).exists
    by_cases hp : p.1 < p.2
    · have h1 : Tendsto (fun δ : ℝ => t p.1 + δ + δ) (𝓝[>] 0) (𝓝 (t p.1)) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      filter_upwards [h1.eventually_lt_const (ht hp)] with δ hδ _
      linarith
    · exact Eventually.of_forall fun _ h => absurd h hp
  -- the coordinates at the crossings
  let T : ℝ × ℝ × ℝ → ℝ := Function.invFunOn (fun s => A (s, 0, 0)) I
  have hT : ∀ s ∈ I, T (A (s, 0, 0)) = s := fun s hs => hinj.leftInvOn_invFunOn hs
  let φ (p q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := A (T p + q.2.2, q.1, -q.2.1)
  have hAdf := hA.differentiable (by simp)
  have hTt : ∀ j, T (A (t j, 0, 0)) = t j := fun j => hT _ ((htI _).1 ⟨j, rfl⟩).1
  obtain ⟨m, Δ, Θ, P, Q, D, Ω, Z, hΔ, hΘ, hP, hQ, h0, hD, hf, hΩ, hd, hΩφ⟩ :=
    K.exists_straight_windows hF.isOpen_compl (fun Δ hΔ => (hFK Δ hΔ).subset_compl_right) hS
      (Q := range fun j => A (t j, 0, 0)) (φ := φ) (by
        rintro _ ⟨j, rfl⟩
        refine ⟨hA.comp (by fun_prop), by simp [φ, hTt], ?_⟩
        have h1 := hAd (t j)
        rw [ContinuousLinearMap.det, ← det3_eq_det]
        simp only [φ, fderiv_upright hAdf, hTt, Prod.fst_zero, Prod.snd_zero, neg_zero, add_zero]
        rw [show ((0 : ℝ), (0 : ℝ), -(1 : ℝ)) = -(0, 0, 1) by simp, map_neg]
        simp only [det3, Prod.fst_neg, Prod.snd_neg] at h1 ⊢
        linarith) (by
        rintro _ ⟨j, rfl⟩ Δ hΔ hj
        have h1 : Tendsto (fun q : ℝ × ℝ × ℝ => (T (A (t j, 0, 0)) + q.2.2, q.1, -q.2.1)) (𝓝 0)
            (𝓝 (t j, 0, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp [hTt])
        filter_upwards [h1.eventually (hAΔ Δ hΔ _ hj)] with q h2 h3
        simpa [hTt] using h2.1 h3) (by
        rintro _ ⟨j, rfl⟩
        refine Eventually.of_forall fun z => ?_
        obtain ⟨c, hc⟩ := hAw (t j + z)
        have h1 := mem_halfPlanes_of_hasDerivAt hAK ((hAdf _).hasFDerivAt.comp_hasDerivAt (t j + z)
          ((hasDerivAt_id _).prodMk (hasDerivAt_const _ ((0 : ℝ), (0 : ℝ))))) c
        simp only [φ, fderiv_upright hAdf, hTt, neg_neg, neg_zero, hc]
        exact h1) (1 / δ)
  choose k hk using fun j => show ∃ k, A (t j, 0, 0) ∈ Δ k by
    obtain ⟨-, _, h1, h2⟩ := (htI _).1 ⟨j, rfl⟩
    obtain ⟨k, rfl⟩ := hΔ ▸ h1
    exact ⟨k, h2⟩
  choose b hb σ γ τ hσ hγ0 hγδ hτ h using fun j => hΩφ (k j) _ ⟨⟨j, rfl⟩, hk j⟩
  have hγδ' : ∀ j, 1 / γ j ≤ δ := fun j => (one_div_le (hγ0 j) hδ0).2 (hγδ j)
  refine ⟨m, n, Δ, Θ, P, Q, D, Ω, Z, t, k, fun j => (b j).1.2, σ, γ, hΔ, hΘ, hP, hQ, h0, hD, hf, hΩ,
    hd, htI, fun j j' hj => by linarith [hδ (j, j') hj, hγδ' j, hγδ' j'], fun j => ⟨hk j,
      ⟨b j, hb j, rfl⟩, hσ j, hγ0 j, (hγδ' j).trans_lt hδε, τ j, hτ j, fun v u w hv hu hw => ?_⟩⟩
  have h1 := h j (u, -w, v / γ j) hu (by rwa [abs_neg]) (by
    rwa [abs_div, abs_of_pos (hγ0 j), mul_div_cancel₀ _ (hγ0 j).ne'])
  simp only [φ, hTt, neg_neg, sub_neg_eq_add] at h1
  rw [h1, mul_assoc, mul_div_cancel₀ _ (hγ0 j).ne']

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- **The times of a closed component in the windows of the disks.**  The component passes straight
through the windows at the times `t j` at which it crosses the disks. -/
theorem exists_eq_of_mem_window (ha : K.IsParallel a) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : Function.Injective G) {T : Figure V} (hL : IsLoop T (range fun s => G (a (s, 0))))
    {ι κ : Type*} {Δ : ι → Set (ℝ × ℝ × ℝ)} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Z : ι → Boundary V}
    (hΩ : ∀ k, IsWindow T (G '' Δ k) (Ω k) (Z k))
    (hd : Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1)) {t y σ γ : κ → ℝ}
    {k : κ → ι} (ht : ∀ l s, a (s, 0) ∈ Δ l → ∃ j, ∃ m : ℤ, t j = s + m • 4)
    (hy : ∀ j, ∃ b ∈ (Z (k j)).pts, b.1.2 = y j) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (h : ∀ j v, |v| < 1 → G (a (t j + v / γ j, 0)) = Ω (k j) (1 / 2, y j, 1 / 2 + σ j * v)) {s : ℝ}
    {l : ι} (hs : G (a (s, 0)) ∈ Ω l '' Icc 0 1) :
    ∃ j, ∃ m : ℤ, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = t j + v / γ j + m • 4 := by
  obtain ⟨b₀, hb₀, ⟨v, hv, e⟩, h1, q, hq, hq'⟩ := hL.exists_line (hΩ l) ⟨s, rfl⟩ hs
  obtain ⟨s₀, hs₀⟩ := h1 (1 / 2) (by norm_num)
  obtain rfl : q = a (s₀, 0) := hG (hq'.trans hs₀.symm)
  obtain ⟨j, m, hj⟩ := ht l s₀ hq
  obtain ⟨b, hb, hby⟩ := hy j
  have h3 := h j 0 (by simp)
  rw [zero_div, add_zero, mul_zero, add_zero, hj, ha.add_zsmul, ← hby] at h3
  have h5 : ∀ {l} {b : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool}, b ∈ (Z l).pts →
      ((1 / 2 : ℝ), b.1.2, (1 / 2 : ℝ)) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun {l b} hb => by
    obtain ⟨-, h1, h2⟩ := (Z l).mem_openSquare b hb
    exact ⟨⟨by norm_num, h1.le, by norm_num⟩, by norm_num, h2.le, by norm_num⟩
  obtain rfl : k j = l := by_contra fun h6 =>
    disjoint_left.1 (hd h6) ⟨_, h5 hb, h3.symm⟩ ⟨_, h5 hb₀, hs₀.symm⟩
  have h6 := (hΩ (k j)).injOn (h5 hb) (h5 hb₀) (h3.symm.trans hs₀)
  rw [hby, Prod.mk.injEq, Prod.mk.injEq] at h6
  have h7 : |σ j * v| ≤ 1 / 2 := by
    have h8 := abs_le.2 ⟨(by linarith [hv.1] : -(1 / 2) ≤ v), hv.2⟩
    obtain h9 | h9 := hσ j <;> simpa [h9] using h8
  have h8 : σ j * (σ j * v) = v := by
    obtain h9 | h9 := hσ j <;> simp [h9]
  obtain ⟨m', hm'⟩ := ha.exists_eq_add_zsmul (s := s) (s' := t j + σ j * v / γ j) (hG (e.trans (by
    rw [h j _ (h7.trans_lt (by norm_num)), h8, h6.2.1])))
  exact ⟨j, m', σ j * v, ⟨by linarith [abs_le.1 h7], (abs_le.1 h7).2⟩, hm'⟩

/-- The closed component crosses the box and the disks at different times. -/
theorem eq_of_crossingTimes {n : ℕ} {t γ : Fin n → ℝ} (ht : ∀ j, t j ∈ Icc (1 : ℝ) 3)
    (hγ : ∀ j, 0 < γ j ∧ 1 / γ j < 1 / 8) (h : ∀ j j', j < j' → t j + 1 / γ j < t j' - 1 / γ j')
    {ψ : Option (Fin n) → ℝ → ℝ} (h0 : ∀ v, ψ none v = 3 / 2 * v)
    (hψ : ∀ j v, ψ (some j) v = t j + v / γ j) (l l' : Option (Fin n)) {v v' : ℝ}
    (hv : v ∈ Icc (-7 / 12 : ℝ) (7 / 12)) (hv' : v' ∈ Icc (-7 / 12 : ℝ) (7 / 12)) {m : ℤ}
    (e : ψ l v = ψ l' v' + m • 4) : l = l' ∧ m = 0 := by
  have h1 : ∀ j, ∀ v ∈ Icc (-7 / 12 : ℝ) (7 / 12), |v / γ j| < 1 / γ j := fun j v hv => by
    rw [abs_div, abs_of_pos (hγ j).1]
    exact (div_lt_div_iff_of_pos_right (hγ j).1).2
      (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have h2 : ∀ j, ∀ v ∈ Icc (-7 / 12 : ℝ) (7 / 12), ψ (some j) v ∈ Ioo (7 / 8 : ℝ) (25 / 8) :=
    fun j v hv => by
      have h4 := abs_lt.1 ((h1 j v hv).trans (hγ j).2)
      rw [hψ]
      exact ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩
  have h3 : ∀ l, ∀ v ∈ Icc (-7 / 12 : ℝ) (7 / 12), ψ l v ∈ Ico (-7 / 8 : ℝ) (25 / 8) := by
    rintro (_ | j) v hv
    · rw [h0]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · exact ⟨by linarith [(h2 j v hv).1], (h2 j v hv).2⟩
  obtain rfl : m = 0 := by
    have h4 := h3 l v hv
    have h5 := h3 l' v' hv'
    rw [e, zsmul_eq_mul] at h4
    have h6 : (m : ℝ) < 1 := by linarith [h4.2, h5.1]
    have h7 : (-1 : ℝ) < m := by linarith [h4.1, h5.2]
    norm_cast at h6 h7
    omega
  refine ⟨?_, rfl⟩
  rw [zero_smul, add_zero] at e
  obtain _ | j := l <;> obtain _ | j' := l'
  · rfl
  · have h3 := (h2 j' v' hv').1
    rw [← e, h0] at h3
    linarith [hv.2]
  · have h3 := (h2 j v hv).1
    rw [e, h0] at h3
    linarith [hv'.2]
  · rw [hψ, hψ] at e
    have h3 := abs_lt.1 (h1 j v hv)
    have h4 := abs_lt.1 (h1 j' v' hv')
    obtain h5 | rfl | h5 := lt_trichotomy j j'
    · linarith [h j j' h5]
    · rfl
    · linarith [h j' j h5]

/-- **Good position of a slide.** -/
theorem exists_isInPosition (hS : Sᘁ = S) {c d r s h : ℝ} {B : Set (ℝ × ℝ × ℝ)}
    (ha : K.IsParallel a) (hr : 0 < r) (hs : 0 < s) (hh : 0 < h)
    (hB : B = {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * h})
    (hBo : B ⊆ openBox 1 1) (hBd : ∀ Δ ∈ K.disks, Disjoint Δ B)
    (hKB : K.undotted ∩ B = {q ∈ B | (q.1 = c - 3 * r ∨ q.1 = c + r) ∧ q.2.1 = 0})
    (hab : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      a (t, u) = (c + (2 * u - 3) * r, 0, d + 2 * h * t))
    (hab' : ∀ t ∈ Icc (1 : ℝ) 3, ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) ∉ B) :
    ∃ (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (P Q : Boundary V)
      (D : Diagram P Q) (m n : ℕ) (Δ : Fin m → Set (ℝ × ℝ × ℝ))
      (Ω : Option (Fin m) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Z : Option (Fin m) → Boundary V)
      (i : Fin (n + 1) → Option (Fin m)) (dir : Fin (n + 1) → Bool) (y μ : Fin (n + 1) → ℝ)
      (β : Option (Fin m) → ℝ) (ψ : Fin (n + 1) → ℝ → ℝ),
      -- the tube
      (∀ t, ∀ u ∈ Icc (0 : ℝ) 1, A (t, u, 0) = a (t, u) ∧ ∃ c : ℝ,
        fderiv ℝ A (t, u, 0) (0, 0, 1) = (0, -1, 0) + c • fderiv ℝ A (t, u, 0) (1, 0, 0)) ∧
      -- the isotopy, which does not move the box
      IsSupportedFamily (openBox 1 1) Θ ∧ (∀ q : ℝ × ℝ × ℝ, |q.1 - c| < 31 / 8 * r →
        |q.2.1| < 3 / 4 * s → |q.2.2 - d| < 7 / 4 * h → Θ 1 q = q) ∧
      -- the diagram
      P.IsCentred ∧ Q.IsCentred ∧ D.graph.coupons = 0 ∧ IsColoured S D ∧ framedPoints D.figure =
        pushPair (toCube ∘ Θ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB ∧
      (∀ z ∈ D.figure.1, ∀ s, z.1 = toCube (Θ 1 (a (s, 0))) →
        ∃ x < (0 : ℝ), z.2.1 = x • deriv (fun s => toCube (Θ 1 (a (s, 0)))) s) ∧
      -- the windows
      K.disks = range Δ ∧
      (∀ k, IsWindow D.figure (toCube ∘ Θ 1 '' Δ k) (Ω (some k)) (Z (some k))) ∧
      IsWindow D.figure (slideDisk c d r s h) (Ω none) (Z none) ∧
      (Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1)) ∧
      -- the box
      Ω none = slideWindow c d r s h ∧ (Z none).pts = {((1 / 2, 3 / 22), (1, 0), S, false),
        ((1 / 2, 19 / 22), (1, 0), S, false)} ∧
      (∀ j, i j = none ↔ j = 0) ∧ dir 0 = false ∧ y 0 = 3 / 22 ∧ μ 0 = 4 / 11 ∧
      -- the crossings
      (∀ j, ∃ b ∈ (Z (i j)).pts, b.1.2 = y j ∧ b.2.2.2 = dir j) ∧
      IsInPosition (toCube ∘ Θ 1) Ω A 4 i dir y μ β ψ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨A, hA, hAper, hAa, hAd, hAbox, hAΔ⟩ := ha.exists_slideTube hr hs hh hB hBd hab hab'
  have hγA : ∀ s, A (s, 0, 0) = a (s, 0) := fun s => (hAa s 0 h01).1
  have hinj := ha.injOn_Ico
  have hK : ∀ s, a (s, 0) ∈ K.undotted := fun s => by
    have h1 := ha.2.2.2.1.superset ⟨s, rfl⟩
    exact h1.1
  -- the middle part of the box
  let F : Set (ℝ × ℝ × ℝ) :=
    {q | |q.1 - c| ≤ 31 / 8 * r ∧ |q.2.1| ≤ 3 / 4 * s ∧ |q.2.2 - d| ≤ 7 / 4 * h}
  have hF : IsClosed F := (isClosed_le (by fun_prop) continuous_const).and
    ((isClosed_le (by fun_prop) continuous_const).and
      (isClosed_le (by fun_prop) continuous_const))
  have hFB : F ⊆ B := fun q ⟨h1, h2, h3⟩ => by
    rw [hB]
    exact ⟨by linarith, by linarith, by linarith⟩
  -- the windows of the disks
  obtain ⟨m, N, Δ, Θ, P, Q, D, Ω, Z, t, k, y, σ, γ, hΔ, hΘ, hP, hQ, h0, hD, hf, hΩ, hd, ht, htt,
    hpass⟩ := exists_tubeWindows (K := K) hS hA (fun s => hγA s ▸ hK s) (fun s => (hAa s 0 h01).2)
      hAd (fun Δ hΔ t h => hAΔ Δ hΔ t (hγA t ▸ h)) (isCompact_Icc (a := (1 : ℝ)) (b := 3))
      ((hinj.mono (Icc_subset_Ico (by norm_num) (by norm_num))).congr fun s _ => (hγA s).symm) hF
      (fun Δ hΔ => (hBd Δ hΔ).mono_right hFB) (ε := 1 / 8) (by norm_num)
  have htΔ : ∀ l x, a (x, 0) ∈ Δ l → ∃ j, ∃ n : ℤ, t j = x + n • 4 := fun l x hx => by
    have hl : Δ l ∈ K.disks := hΔ ▸ ⟨l, rfl⟩
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (four_pos (α := ℝ)) x 1
    refine ((ht (x + n • 4)).2 ⟨⟨hn.1, le_of_not_gt fun h1 => disjoint_left.1 (hBd _ hl) hx ?_⟩,
      Δ l, hl, by rwa [hγA, ha.add_zsmul]⟩).imp fun j hj => ⟨n, hj⟩
    rw [← ha.add_zsmul x 0 n, ← sub_add_cancel (x + n • 4) 4, ha.2.1,
      hab _ ⟨by linarith, by linarith [hn.2]⟩ 0 h01, hB]
    refine ⟨?_, by simpa using hs, ?_⟩
    · rw [show c + (2 * 0 - 3) * r - c = -(3 * r) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
      exact mul_lt_of_lt_one_right (by positivity) (abs_lt.2 ⟨by linarith, by linarith [hn.2]⟩)
  have hΘ' := hΘ.mono inter_subset_right
  let G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := toCube ∘ Θ 1
  have hGF : ∀ q ∈ F, G q = toCube q := fun q hq =>
    congrArg toCube (hΘ.eq_of_notMem 1 fun h => h.1 hq)
  have hGi : Function.Injective G := (Function.LeftInverse.injective ofCube_toCube).comp
    (hΘ.bijective 1).1
  have hG : ContDiff ℝ ∞ G := contDiff_toCube.comp (hΘ.contDiff 1)
  -- the closed component in the cube
  let g : ℝ → ℝ × ℝ × ℝ := fun s => G (a (s, 0))
  have hg : ContDiff ℝ ∞ g := hG.comp (ha.1.1.comp (by fun_prop))
  have hg' : ∀ s, deriv g s ≠ 0 := fun s h1 => by
    have h2 : HasDerivAt (fun s => A (s, 0, 0)) (fderiv ℝ A (s, 0, 0) (1, 0, 0)) s :=
      (hA.differentiable (by simp) (s, 0, 0)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s ((0 : ℝ), (0 : ℝ))))
    rw [funext hγA] at h2
    have h3 : HasDerivAt g _ s :=
      (contDiff_toCube.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        (((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2)
    rw [h3.deriv, fderiv_toCube, Prod.mk_eq_zero, Prod.mk_eq_zero] at h1
    have h4 : fderiv ℝ (Θ 1) (a (s, 0)) (fderiv ℝ A (s, 0, 0) (1, 0, 0)) = 0 :=
      Prod.ext h1.2.1 (Prod.ext (by simpa using h1.1) h1.2.2)
    have h5 := hAd s
    rw [(hΘ.bijective_fderiv 1 _).1 (h4.trans (map_zero _).symm)] at h5
    simp [det3] at h5
  obtain ⟨hL, -⟩ := isLoop_image (T := D.figure) ha.2.2.1 hG.continuous hGi
    (fun q hq => toCube_mem_openCube_iff.2 (hΘ'.mapsTo 1 hq)) (by
      have h1 := congrArg (Prod.fst '' ·) hf
      simp only [framedPoints, image_image] at h1
      rw [h1, CubeTangle.undotted, ← CubeTangle.image_fst_halfPlanes, image_image]
      rfl)
  rw [← range_comp] at hL
  -- the window in the box
  have hGF' : ∀ q : ℝ × ℝ × ℝ, |q.1 - c| < 31 / 8 * r → |q.2.1| < 3 / 4 * s →
      |q.2.2 - d| ≤ 7 / 4 * h → G q = toCube q := fun q h1 h2 h3 => hGF q ⟨h1.le, h2.le, h3⟩
  obtain ⟨u₀, v₀, R₀, hR₀, hRw₀⟩ := exists_isWindow_slideWindow K hr hs hh hB hBo hKB hGi
    (fun q h1 h2 h3 => hGF' q h1 h2 h3.le) h0 hD hf
  -- the directions
  have hw : ((1 / 2 : ℝ), (19 / 22 : ℝ), (1 / 2 : ℝ)) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  have hp : ((c + r : ℝ), (0 : ℝ), d) ∈ F :=
    ⟨by rw [add_sub_cancel_left, abs_of_pos hr]; linarith, by simpa using hs.le,
      by simpa using hh.le⟩
  have e0 : slideWindow c d r s h (1 / 2, 19 / 22, 1 / 2) = G (c + r, 0, d) := by
    rw [hGF _ hp]
    ext <;> simp [slideWindow, toCube]
    ring
  obtain ⟨P', Q', D', hP', hQ', h0', hD', hf', hag, hq⟩ := exists_against hP hQ D h0 hD
    (γ := g) hg four_pos (fun s => congrArg G (ha.2.1 s 0)) (hGi.comp_injOn hinj) hg' hL
    (q := slideWindow c d r s h (1 / 2, 19 / 22, 1 / 2)) (by
      rintro ⟨s, hs⟩
      obtain ⟨n, hn, hn'⟩ := exists_sub_mem_Ico ha.2.1 s
      have h1 : a (s - n * 4, 0) = (c + r, 0, d) := (hn' s 0).trans (hGi (hs.trans e0))
      rcases le_total (s - n * 4) 1 with h2 | h2
      · rw [hab _ ⟨hn.1, h2⟩ 0 h01] at h1
        linarith [(Prod.mk.inj h1).1]
      · exact hab' _ ⟨h2, hn.2.le⟩ 0 h01 (h1 ▸ hFB hp)) (fun z hz e h1 => by
      obtain ⟨_, -, -, h2⟩ := hRw₀.exists_line hz hw e
      simp [h1] at h2)
  have hcoup : ∀ {P Q : Boundary V} {D : Diagram P Q}, D.graph.coupons = 0 → D.figure.2 = ∅ :=
    fun {P Q D} h => by
      have : IsEmpty (Fin D.graph.coupons) := h ▸ Fin.isEmpty
      exact range_eq_empty _
  choose Z' hΩ' hZ' using fun k =>
    (hΩ k).1.exists_of_framedPoints hD hD' hf' (hcoup h0) (hcoup h0')
  obtain ⟨u₁, v₁, R, hR, hRw⟩ := exists_isWindow_slideWindow K hr hs hh hB hBo hKB hGi
    (fun q h1 h2 h3 => hGF' q h1 h2 h3.le) h0' hD' (hf'.trans hf)
  obtain rfl : v₁ = false :=
    hRw.eq_false (b := ((1 / 2, 19 / 22), (1, 0), S, v₁)) (hR ▸ Or.inr rfl) hq
  -- the windows and the crossings
  let Ω' : Option (Fin m) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun l => l.elim (slideWindow c d r s h) Ω
  have hbox : IsPassage (G ∘ A) Ω' none false (3 / 22) (4 / 11) (1 / s) fun v => 3 / 2 * v :=
    isPassage_slideWindow hr hs hh hAbox hGF' rfl
  obtain rfl : u₁ = false := by
    have h1 := hRw.outward_eq (hg.differentiable (by simp)) hag
      (b := ((1 / 2, 3 / 22), (1, 0), S, u₁)) (hR ▸ Or.inl rfl) (t := 0) (g := 2 / 3) (σ := 1)
      (by norm_num) (Or.inl rfl) (by
        obtain ⟨τ, hτ, h1⟩ := hbox.eq
        filter_upwards [Icc_mem_nhds (by norm_num : (-7 / 12 : ℝ) < 0)
          (by norm_num : (0 : ℝ) < 7 / 12)] with v hv
        have h2 := h1 v hv 0 0 (by simpa) (by simpa)
        simp only [mul_zero, add_zero, sub_zero] at h2
        rw [zero_add, one_mul, show v / (2 / 3) = 3 / 2 * v by ring]
        refine (congrArg G (hγA _)).symm.trans (h2.trans ?_)
        simp [Ω', outward])
    cases u₁
    · rfl
    · norm_num [outward] at h1
  choose _ hb hσ hγ0 hγε τ hτ hψ using hpass
  choose b hb hby using hb
  choose b' hb' hbb' using fun j => (hZ' (k j)).superset (mem_image_of_mem _ (hb j))
  have hline : ∀ j v, |v| < 1 → g (t j + v / γ j) = Ω (k j) (1 / 2, y j, 1 / 2 + σ j * v) :=
    fun j v hv => by
      have h1 := hψ j v 0 0 hv (by simpa using hτ j) (by simpa using hτ j)
      rwa [hγA, mul_zero, add_zero, add_zero] at h1
  have hdir : ∀ j, outward (b' j).2.2.2 = -σ j := fun j =>
    (hΩ' (k j)).outward_eq (hg.differentiable (by simp)) hag (hb' j) (t := t j) (hγ0 j) (hσ j) (by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with v hv
      rw [hline j v (abs_lt.2 hv), hbb', hby])
  let ψ : Option (Fin N) → ℝ → ℝ := fun l => l.elim (fun v => 3 / 2 * v) fun j v => t j + v / γ j
  obtain ⟨n, e, ψ', he, hψ', hpos⟩ := exists_isInPosition_of_passages (κ := Option (Fin N)) none
    (G := G) (A := A) (Ω := Ω') (T := 4) four_pos hA hAper
    (hinj.congr fun s _ => (hγA s).symm) hAd (i := Option.map k)
    (dir := fun l => l.elim false fun j => (b' j).2.2.2) (y := fun l => l.elim (3 / 22) y)
    (μ := fun l => l.elim (4 / 11) fun _ => 1) (β := fun l => l.elim (1 / s) fun _ => 1)
    (ψ := ψ) (by
      rintro (_ | j)
      · exact hbox
      · refine ⟨show ContDiff ℝ ∞ fun v => t j + v / γ j by fun_prop, fun v _ => ?_,
          ⟨one_pos, one_pos⟩, ?_, τ j, hτ j, fun v hv u w hu hw => ?_⟩
        · change 0 < deriv (fun v => t j + v / γ j) v
          rw [deriv_const_add, deriv_div_const, deriv_id'']
          exact one_div_pos.2 (hγ0 j)
        · rw [Option.elim_some, ← hby]
          exact ((Z (k j)).mem_openSquare _ (hb j)).2
        · refine (hψ j v u w (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩) hu hw).trans ?_
          simp only [Option.map_some, Option.elim_some, hdir, one_mul, neg_mul, sub_neg_eq_add]
          rfl) (mul_zero _) (fun l l' v hv v' hv' m e => eq_of_crossingTimes
        (fun j => ((ht _).1 ⟨j, rfl⟩).1) (fun j => ⟨hγ0 j, hγε j⟩) htt (ψ := ψ) (fun _ => rfl)
        (fun _ _ => rfl) l l' hv hv' e) (fun x l hx => by
      obtain _ | l := l
      · obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (four_pos (α := ℝ)) x 0
        obtain ⟨v, hv, h1⟩ | ⟨v, hv, h1⟩ := eq_of_mem_slideWindow hr hs hh hB
          (fun t => ha.2.1 t 0) (fun t ht => by rw [hab t ht 0 h01]; ring_nf)
          (fun t ht => hab' t ht 0 h01) hGi hGF' (t := x + n • 4)
          (by simpa using Ico_subset_Icc_self hn) (by
            rw [ha.add_zsmul, ← hγA]
            exact hx)
        · exact ⟨none, -n, v, hv, by rwa [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq]⟩
        · exact ⟨none, 1 - n, v, hv, by
            rwa [sub_smul, one_smul, ← add_sub_assoc, eq_sub_iff_add_eq]⟩
      · obtain ⟨j, h1⟩ := exists_eq_of_mem_window ha hGi hL (fun k => (hΩ k).1) hd htΔ
          (fun j => ⟨b j, hb j, hby j⟩) hσ hline (hγA x ▸ hx)
        exact ⟨some j, h1⟩)
  refine ⟨A, Θ, P', Q', D', m, n, Δ, Ω', fun l => l.elim R Z', _, _, _, _, _, ψ', hAa, hΘ',
    fun q h1 h2 h3 => hΘ.eq_of_notMem 1 fun h => h.1 ⟨h1.le, h2.le, h3.le⟩, hP', hQ', h0', hD',
    hf'.trans hf, hag, hΔ, hΩ', hRw, ?_, rfl, hR, fun j => ?_, ?_, ?_, ?_, fun j => ?_, hpos⟩
  · have h1 : ∀ l, Disjoint (slideWindow c d r s h '' Icc 0 1) (Ω l '' Icc 0 1) := fun l => by
      rw [disjoint_left]
      rintro _ hx ⟨x', hx', rfl⟩
      obtain ⟨q, hq, e⟩ := (hΩ l).2 hx'
      rw [← e, toCube_mem_slideWindow_iff hr hs hh] at hx
      exact hq ⟨abs_le.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, by linarith [hx.2.1],
        by linarith [hx.2.2]⟩
    rintro (_ | l) (_ | l') hl
    exacts [absurd rfl hl, h1 l', (h1 l).symm, hd fun h => hl (congrArg some h)]
  · simp [← he]
  · simp [he]
  · simp [he]
  · simp [he]
  · simp only [Function.comp_apply]
    rcases e j with _ | j
    · exact ⟨((1 / 2, 3 / 22), (1, 0), S, false), by simp [hR], rfl, rfl⟩
    · exact ⟨b' j, hb' j, by rw [hbb', hby]; rfl, rfl⟩

end Kirby.DiskValue

end

/-
Operators over the cylinder that are onto with a kernel of dimension one.
-/
import Canon.Lemmas.InstantonFloer.Admissible.FredholmWeights
import Canon.Lemmas.InstantonFloer.Admissible.KernelBases
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.BanachSpaces

/-!
# Operators with a kernel of dimension one

Let `D₀` be an operator of first order over the cylinder on a closed 3-manifold that is invertible
for all small weights, and `φ ≠ 0` a smooth section with compact support.  The translates of `φ` by
the multiples `n N`, `n ≥ 0`, of a long time do not meet.  The operator `S` that takes each one to
its predecessor, and `φ` to zero, is the identity on a complement of their span.  So `D₀ S` is onto
for all small weights, and its kernel is spanned by `φ`.

## Main results

* `InstantonFloer.Admissible.exists_isGivenByKernel_smul_iff`: the multiple `a φ` gives an
  orientation if and only if `a` has its sign.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter MeasureTheory
open InstantonWeb FurtherProofs.InstantonKnot.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

open DetOrientation (isFraming_iff_surjOn)
open SingularInstanton (IsLinearOn)

/-- **The shift of a half line**: let the coordinates `c` split off the span of vectors `φ₀, φ₁, …`
which `T` moves to their predecessors.  The map that does so and fixes the kernel of `c` has a right
inverse, and its kernel is spanned by `φ₀`. -/
private theorem shift_comp {V : Type*} [AddCommGroup V] [Module ℝ V] {c : V →ₗ[ℝ] ℕ →₀ ℝ}
    {Φ : (ℕ →₀ ℝ) →ₗ[ℝ] V} {T T' Q : V →ₗ[ℝ] V} (h : ∀ a, c (Φ a) = a) (hQ : ∀ u, Q u = Φ (c u))
    (hT : ∀ u n, c (T u) n = c u (n + 1)) (hT' : ∀ a, T' (Φ a) = Φ (a.mapDomain Nat.succ)) (u : V) :
    (1 - Q + Q * T) ((1 - Q + T' * Q) u) = u ∧
      (1 - Q + T' * Q) ((1 - Q + Q * T) u) = u - c u 0 • Φ (Finsupp.single 0 1) := by
  have h1 (a : ℕ →₀ ℝ) (n : ℕ) : a.mapDomain Nat.succ (n + 1) = a n :=
    Finsupp.mapDomain_apply Nat.succ_injective a n
  have h2 (a : ℕ →₀ ℝ) : a.mapDomain Nat.succ 0 = 0 :=
    Finsupp.mapDomain_of_notMem_range a 0 (by simp)
  constructor
  · have h3 : c ((1 - Q + T' * Q) u) = (c u).mapDomain Nat.succ := by
      simp [hQ, hT', h]
    have h4 : c (T ((1 - Q + T' * Q) u)) = c u := by
      ext n
      rw [hT, h3, h1]
    calc _ = (1 - Q + T' * Q) u - Φ (c ((1 - Q + T' * Q) u)) +
          Φ (c (T ((1 - Q + T' * Q) u))) := by simp [hQ]
      _ = u := by
        rw [h3, h4]
        simp [hQ, hT']
  · have h3 : c ((1 - Q + Q * T) u) = c (T u) := by simp [hQ, h]
    have h4 : (c (T u)).mapDomain Nat.succ = c u - c u 0 • Finsupp.single 0 1 := by
      ext n
      cases n with
      | zero => simp [h2]
      | succ n => simp [h1, hT]
    calc _ = (1 - Q + Q * T) u - Φ (c ((1 - Q + Q * T) u)) +
          T' (Φ (c ((1 - Q + Q * T) u))) := by simp [hQ]
      _ = _ := by
        rw [h3, hT', h4, map_sub, map_smul]
        simp [hQ]

/-- The shift of a half line is zero on its first vector. -/
private theorem shift_single {V : Type*} [AddCommGroup V] [Module ℝ V] {c : V →ₗ[ℝ] ℕ →₀ ℝ}
    {Φ : (ℕ →₀ ℝ) →ₗ[ℝ] V} {T : V →ₗ[ℝ] V} (h : ∀ a, c (Φ a) = a)
    (hT : ∀ u n, c (T u) n = c u (n + 1)) :
    (1 - Φ ∘ₗ c + Φ ∘ₗ c * T) (Φ (Finsupp.single 0 1)) = 0 := by
  have h1 : c (T (Φ (Finsupp.single 0 1))) = 0 := by
    ext n
    simp [hT, h]
  simp [h, h1]

/-- The shift of a half line extends from a dense subspace to the completion. -/
private theorem exists_extend_shift {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {J : V →ₗ[ℝ] W} (hJ : DenseRange J)
    {c : V →ₗ[ℝ] ℕ →₀ ℝ} {Φ : (ℕ →₀ ℝ) →ₗ[ℝ] V} {T T' Q : V →ₗ[ℝ] V} (h : ∀ a, c (Φ a) = a)
    (hQ : ∀ u, Q u = Φ (c u)) (hT : ∀ u n, c (T u) n = c u (n + 1))
    (hT' : ∀ a, T' (Φ a) = Φ (a.mapDomain Nat.succ)) {B B₁ B₂ : W →L[ℝ] W}
    (hB : ∀ u, B (J u) = J (Q u)) (hB₁ : ∀ u, B₁ (J u) = J (T u))
    (hB₂ : ∀ u, B₂ (J u) = J (T' u)) {ℓ : W →L[ℝ] ℝ} (hℓ : ∀ u, ℓ (J u) = c u 0) :
    ∃ S S' : W →L[ℝ] W, (∀ u, S (J u) = J ((1 - Q + Q * T) u)) ∧ (∀ w, S (S' w) = w) ∧
      ∀ w, S' (S w) = w - ℓ w • J (Φ (Finsupp.single 0 1)) := by
  let S : W →L[ℝ] W := 1 - B + B * B₁
  let S' : W →L[ℝ] W := 1 - B + B₂ * B
  have hS (u : V) : S (J u) = J ((1 - Q + Q * T) u) := by simp [S, hB, hB₁]
  have hS' (u : V) : S' (J u) = J ((1 - Q + T' * Q) u) := by simp [S', hB, hB₂]
  refine ⟨S, S', hS, congrFun (hJ.equalizer (g := S ∘ S') (h := id) (by fun_prop)
    continuous_id (funext fun u => ?_)), congrFun (hJ.equalizer (g := S' ∘ S)
      (h := fun w => w - ℓ w • J (Φ (Finsupp.single 0 1))) (by fun_prop) (by fun_prop)
        (funext fun u => ?_))⟩
  · exact (congrArg S (hS' u)).trans ((hS _).trans (congrArg J (shift_comp h hQ hT hT' u).1))
  · refine (congrArg S' (hS u)).trans ((hS' _).trans
      ((congrArg J (shift_comp h hQ hT hT' u).2).trans ?_))
    rw [map_sub, map_smul, ← hℓ]
    rfl

/-- The composite of an isomorphism and of a map `S` that is onto with a kernel spanned by `x`. -/
private theorem surjOn_and_existsUnique_comp {W U T : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {κ : W →ₗ[ℝ] U}
    (hκ : Function.Injective κ) {E : Set U} (hE : range κ = E) {F : Set T} {D D₀ : U → T}
    (h0 : SurjOn D₀ E F ∧ ∀ u ∈ E, D₀ u = 0 → ∃! a : Fin 0 → ℝ, ∑ j, a j • (Fin.elim0 j : U) = u)
    {S S' : W →ₗ[ℝ] W} {ℓ : W →ₗ[ℝ] ℝ} {x : W} (hℓ : ℓ x = 1) (hSS' : ∀ w, S (S' w) = w)
    (hS'S : ∀ w, S' (S w) = w - ℓ w • x) (hD : ∀ w, D (κ w) = D₀ (κ (S w))) :
    SurjOn D E F ∧ ∀ u ∈ E, D u = 0 → ∃! a : Fin 1 → ℝ, ∑ j, a j • κ x = u := by
  subst hE
  constructor
  · intro y hy
    obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := h0.1 hy
    exact ⟨_, ⟨S' w, rfl⟩, by rw [hD, hSS']⟩
  · rintro _ ⟨w, rfl⟩ hw
    obtain ⟨a, ha, -⟩ := h0.2 _ ⟨S w, rfl⟩ ((hD w).symm.trans hw)
    have h1 : S w = 0 := hκ (ha.symm.trans (by simp))
    have h2 : w = ℓ w • x := by
      have h3 := hS'S w
      rw [h1, map_zero] at h3
      exact sub_eq_zero.1 h3.symm
    refine ⟨fun _ => ℓ w, ?_, fun a ha => funext fun i => ?_⟩
    · exact (Fin.sum_univ_one _).trans ((map_smul κ _ _).symm.trans (congrArg κ h2.symm))
    · have h3 : a 0 • x = w := hκ (by rw [map_smul, ← ha, Fin.sum_univ_one])
      rw [← h3, map_smul, hℓ, smul_eq_mul, mul_one, Fin.fin_one_eq_zero i]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Norms

variable {S : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {ε : ℝ} {k : ℕ}
  {u v : ℝ → FramePair A} {K : Finset A.Index × (A.Index → Set (Coord 3))}
  (hK : K ∈ compactCovers A)

variable (P) in
/-- Smooth sections with compact support, moved in time. -/
private def move (r : ℝ) : testSubmodule P →ₗ[ℝ] testSubmodule P where
  toFun u := ⟨shift r u, shift_mem_testSections u.2 r⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem move_move (r s : ℝ) (u : testSubmodule P) :
    move P r (move P s u) = move P (r + s) u :=
  Subtype.ext (funext fun t => congrArg (u : ℝ → FramePair A) (by ring))

/-- Two translates by multiples of `N` are apart. -/
private theorem le_abs_sub_add_abs_sub {m n : ℕ} (h : m ≠ n) (N t : ℝ) :
    N ≤ |t - n * N| + |t - m * N| := by
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne h))
  have h2 : |((m : ℝ) - n) * N| ≤ |t - n * N| + |t - m * N| := by
    rw [show ((m : ℝ) - n) * N = (t - n * N) - (t - m * N) by ring]
    exact abs_sub _ _
  rw [abs_mul] at h2
  exact (le_abs_self N).trans ((le_mul_of_one_le_left (abs_nonneg N) h1).trans h2)

include hK

/-- The norm of a section that is moved in time. -/
private theorem totalNormSq_shift (hu : u ∈ testSections P) (r : ℝ) :
    totalNormSq K ε k (shift r u) = ‖Real.exp (ε * r)‖ₑ ^ 2 * totalNormSq K ε k u := by
  rw [totalNormSq, totalNormSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hC, hCi⟩ := hK.1 i hi
  rw [normSq, normSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f (q : ℝ × Coord 3) := Real.exp (ε * q.1) • valueAt u i q
  have h0 : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (shift r u) i q) =
      Real.exp (ε * r) • fun q => f (q - (r, 0)) := by
    funext q
    have h1 : valueAt (shift r u) i q = valueAt u i (q - (r, 0)) := by simp [valueAt, shift]
    have h2 : Real.exp (ε * q.1) = Real.exp (ε * r) * Real.exp (ε * (q - (r, 0)).1) := by
      rw [← Real.exp_add, Prod.fst_sub]
      ring_nf
    rw [h1, h2, mul_smul]
    rfl
  have h1 (p : ℝ × Coord 3) (hp : p ∈ (univ : Set ℝ) ×ˢ K.2 i) : iteratedFDeriv ℝ j
      (fun q => Real.exp (ε * q.1) • valueAt (shift r u) i q) p =
        Real.exp (ε * r) • iteratedFDeriv ℝ j f (p - (r, 0)) := by
    have h2 : ContDiffAt ℝ j f (p - (r, 0)) :=
      ((contDiffOn_weighted (hu.2.1 i)).contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
        ⟨trivial, hCi (by simpa using hp.2)⟩)).of_le (by exact_mod_cast le_top)
    rw [h0, iteratedFDeriv_const_smul_apply, iteratedFDeriv_comp_sub]
    exact ContDiffAt.comp p (g := f) (f := fun q => q - (r, 0)) h2 (by fun_prop)
  have : (volume : Measure (ℝ × Coord 3)).IsAddLeftInvariant :=
    inferInstanceAs (Measure.prod volume volume).IsAddLeftInvariant
  have h2 := (measurePreserving_sub_right (volume : Measure (ℝ × Coord 3))
    (r, 0)).setLIntegral_comp_preimage_emb (measurableEmbedding_subRight _)
      (fun p => ‖iteratedFDeriv ℝ j f p‖ₑ ^ 2) (univ ×ˢ K.2 i)
  have h3 : (fun p : ℝ × Coord 3 => p - (r, 0)) ⁻¹' (univ ×ˢ K.2 i) = univ ×ˢ K.2 i := by
    ext p
    simp
  rw [setLIntegral_congr_fun (MeasurableSet.univ.prod hC.measurableSet) fun p hp =>
    congrArg (‖·‖ₑ ^ 2) (h1 p hp)]
  simp only [enorm_smul, mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  rw [h3] at h2
  exact congrArg _ h2

/-- The norm of a multiple. -/
private theorem totalNormSq_smul (hu : u ∈ testSections P) (a : ℝ) :
    totalNormSq K ε k (a • u) = ‖a‖ₑ ^ 2 * totalNormSq K ε k u := by
  rw [totalNormSq, totalNormSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => normSq_smul (hu.2.1 i) (hK.1 i hi).1 (hK.1 i hi).2 a

/-- The norm of a sum of two sections of which one vanishes near each time. -/
private theorem totalNormSq_add_le_add (hu : u ∈ testSections P)
    (h : ∀ t, u =ᶠ[𝓝 t] 0 ∨ v =ᶠ[𝓝 t] 0) :
    totalNormSq K ε k (u + v) ≤ totalNormSq K ε k u + totalNormSq K ε k v := by
  rw [totalNormSq, totalNormSq, totalNormSq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [normSq, normSq, normSq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← lintegral_add_left' (aemeasurable_derivs (hu.2.1 i) (hK.1 i hi).1 (hK.1 i hi).2 j)]
  refine lintegral_mono fun p => ?_
  have h1 {w w' : ℝ → FramePair A} (hw : w =ᶠ[𝓝 p.1] w') :
      iteratedFDeriv ℝ j (fun q => Real.exp (ε * q.1) • valueAt w i q) p =
        iteratedFDeriv ℝ j (fun q => Real.exp (ε * q.1) • valueAt w' i q) p := by
    refine Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) ?_ j)
    filter_upwards [continuous_fst.continuousAt.eventually hw] with q hq
    simp only [valueAt, hq]
  rcases h p.1 with h | h
  · rw [h1 (w' := v) (by filter_upwards [h] with t ht using by simp [ht])]
    exact le_add_self
  · rw [h1 (w' := u) (by filter_upwards [h] with t ht using by simp [ht])]
    exact le_self_add

/-- The norm of a combination of translates that do not meet. -/
private theorem totalNormSq_sum_shift_le (hu : u ∈ testSections P) {R N : ℝ}
    (hR : ∀ t, R < |t| → u t = 0) (hN : 2 * R < N) (a : ℕ → ℝ) (s : Finset ℕ) :
    totalNormSq K ε k (∑ n ∈ s, a n • shift (n * N) u) ≤
      (∑ n ∈ s, ‖a n * Real.exp (ε * (n * N))‖ₑ ^ 2) * totalNormSq K ε k u := by
  have h0 {n : ℕ} {t : ℝ} (h : R < |t - n * N|) : a n • shift (n * N) u =ᶠ[𝓝 t] 0 := by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop :
      Continuous fun t : ℝ => |t - n * N|)).mem_nhds h] with t' ht'
    exact (congrArg (a n • ·) (hR _ ht')).trans (smul_zero _)
  induction s using Finset.induction_on with
  | empty => simp [totalNormSq, normSq_zero]
  | insert n s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn, add_mul]
    have h1 := shift_mem_testSections hu (n * N)
    refine (totalNormSq_add_le_add hK ((testSubmodule P).smul_mem (a n) h1) fun t => ?_).trans
      (add_le_add (le_of_eq ?_) ih)
    · rcases lt_or_ge R |t - n * N| with h | h
      · exact .inl (h0 h)
      · have h2 : ∀ᶠ t' in 𝓝 t, ∀ m ∈ s, (a m • shift (m * N) u) t' = 0 :=
          (Filter.eventually_all_finset s).2 fun m hm => h0 (by
            linarith [le_abs_sub_add_abs_sub (ne_of_mem_of_not_mem hm hn) N t])
        refine .inr ?_
        filter_upwards [h2] with t' h2
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero h2
    · rw [totalNormSq_smul hK h1, totalNormSq_shift hK hu, enorm_mul, mul_pow, mul_assoc]

/-- The norms of the parts of a section at different times. -/
private theorem sum_totalNormSq_timeMul_le (hu : u ∈ testSections P) {s : Finset ℕ}
    {θ : ℕ → ℝ → ℝ} (hθ : ∀ n, ContDiff ℝ ∞ (θ n)) (h : ∀ t, ∑ n ∈ s, ‖θ n t‖ₑ ^ 2 ≤ 1) :
    ∑ n ∈ s, totalNormSq K ε 0 (timeMul (θ n) u) ≤ totalNormSq K ε 0 u := by
  simp only [totalNormSq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 (n : ℕ) := aemeasurable_derivs (ε := ε) ((timeMul_mem_testSections (hθ n) hu).2.1 i)
    (hK.1 i hi).1 (hK.1 i hi).2 0
  simp only [normSq, zero_add, Finset.sum_range_one]
  rw [← lintegral_finsetSum' s fun n _ => h1 n]
  refine lintegral_mono fun p => ?_
  simp only [enorm_iteratedFDeriv_zero, valueAt_timeMul, smul_comm (Real.exp _), enorm_smul (θ _ _),
    mul_pow]
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left' (h p.1)

/-- The values of a bounded form at the translates of a section are square summable. -/
private theorem sum_enorm_sq_le {f : testSubmodule P →ₗ[ℝ] ℝ} {C : ℝ≥0∞}
    (hC : ∀ u, ‖f u‖ₑ ^ 2 ≤ C * totalNormSq K ε 0 u) {R N : ℝ}
    (hR : ∀ u : testSubmodule P, (∀ t, |t| ≤ R → (u : ℝ → FramePair A) t = 0) → f u = 0)
    (hN : 2 * R < N) (hN0 : 0 < N) (u : testSubmodule P) (s : Finset ℕ) :
    ∑ n ∈ s, ‖f (move P (-(n * N)) u) * Real.exp (ε * (n * N))‖ₑ ^ 2 ≤
      C * totalNormSq K ε 0 u := by
  have h0 : max R 0 < N / 2 := max_lt (by linarith) (half_pos hN0)
  let θ : ContDiffBump (0 : ℝ) := ⟨(max R 0 + N / 2) / 2, N / 2, by positivity, by linarith⟩
  have hθ (t : ℝ) (ht : |t| ≤ R) : θ t = 1 := θ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact ht.trans ((le_max_left R 0).trans
      (show max R 0 ≤ (max R 0 + N / 2) / 2 by linarith)))
  have h1 (n : ℕ) : ContDiff ℝ ∞ fun t : ℝ => θ (t - n * N) :=
    θ.contDiff.comp (contDiff_id.sub contDiff_const)
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) ((Finset.mul_sum ..).symm.trans_le
    (mul_le_mul' le_rfl (sum_totalNormSq_timeMul_le hK u.2 h1 fun t => ?_)))
  · let w : testSubmodule P := ⟨_, timeMul_mem_testSections (h1 n) u.2⟩
    have h2 : f (move P (-(n * N)) u) = f (move P (-(n * N)) w) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      refine hR _ fun t ht => ?_
      have h3 : θ (t - -(n * N) - n * N) = 1 := (congrArg θ (by ring)).trans (hθ t ht)
      exact sub_eq_zero.2 (((congrArg (· • _) h3).trans (one_smul ℝ _)).symm)
    have h3 := hC (move P (-(n * N)) w)
    rw [← h2] at h3
    rw [enorm_mul, mul_pow]
    refine (mul_le_mul' (h3.trans_eq (congrArg (C * ·) (totalNormSq_shift hK w.2 _)))
      le_rfl).trans_eq ?_
    have h4 : ‖Real.exp (ε * -(n * N))‖ₑ ^ 2 * ‖Real.exp (ε * (n * N))‖ₑ ^ 2 = 1 := by
      rw [← mul_pow, ← enorm_mul, ← Real.exp_add]
      simp
    rw [mul_assoc, mul_assoc, mul_comm (totalNormSq _ _ _ _), ← mul_assoc (_ ^ 2), h4, one_mul]
  · by_cases h2 : ∃ n ∈ s, θ (t - n * N) ≠ 0
    · obtain ⟨n, hn, h2⟩ := h2
      have h3 (m : ℕ) (hm : θ (t - m * N) ≠ 0) : |t - m * N| < N / 2 := by
        by_contra h
        exact hm (θ.zero_of_le_dist (by simpa using h))
      rw [Finset.sum_eq_single_of_mem n hn fun m _ hm => ?_]
      · refine pow_le_one' ?_ 2
        rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_of_nonneg θ.nonneg]
        exact θ.le_one
      · by_contra h4
        linarith [h3 m fun h => h4 (by simp [h]), h3 n h2, le_abs_sub_add_abs_sub hm N t]
    · push Not at h2
      rw [Finset.sum_eq_zero fun n hn => by simp [h2 n hn]]
      exact zero_le

omit hK in
/-- The coordinates of a section on the translates of `φ` by non-negative multiples of `N`. -/
private theorem exists_coordinatesMap {f : testSubmodule P →ₗ[ℝ] ℝ} {φ : testSubmodule P} {R N : ℝ}
    (hR : ∀ u : testSubmodule P, (∀ t, |t| ≤ R → (u : ℝ → FramePair A) t = 0) → f u = 0)
    (hφ : ∀ t, R < |t| → (φ : ℝ → FramePair A) t = 0) (hf : f φ = 1) (hN : 2 * R < N)
    (hN0 : 0 < N) : ∃ (c : testSubmodule P →ₗ[ℝ] ℕ →₀ ℝ) (Φ : (ℕ →₀ ℝ) →ₗ[ℝ] testSubmodule P),
      (∀ u n, c u n = f (move P (-(n * N)) u)) ∧ (∀ a, c (Φ a) = a) ∧
        (∀ a, move P N (Φ a) = Φ (a.mapDomain Nat.succ)) ∧ Φ (Finsupp.single 0 1) = φ ∧
          ∀ a, (Φ a : ℝ → FramePair A) = ∑ n ∈ a.support, a n • shift (n * N) φ := by
  have hfin (u : testSubmodule P) : {n : ℕ | f (move P (-(n * N)) u) ≠ 0}.Finite := by
    obtain ⟨R', hR'⟩ := u.2.2.2
    refine (finite_Iic ⌊(R' + R) / N⌋₊).subset fun n hn => Nat.le_floor ((le_div_iff₀ hN0).2 ?_)
    by_contra h
    refine hn (hR _ fun t ht => hR' _ ?_)
    have h1 := neg_abs_le t
    exact (show R' < t - -(n * N) by linarith).trans_le (le_abs_self _)
  let c : testSubmodule P →ₗ[ℝ] ℕ →₀ ℝ :=
    { toFun := fun u => .ofSupportFinite (fun n => f (move P (-(n * N)) u)) (hfin u)
      map_add' := fun u v => Finsupp.ext fun n =>
        (congrArg f (map_add (move P _) u v)).trans (map_add f _ _)
      map_smul' := fun a u => Finsupp.ext fun n =>
        (congrArg f (map_smul (move P _) a u)).trans (map_smul f _ _) }
  let Φ : (ℕ →₀ ℝ) →ₗ[ℝ] testSubmodule P := Finsupp.linearCombination ℝ fun n => move P (n * N) φ
  have h0 : move P 0 φ = φ := Subtype.ext (funext fun t => congrArg _ (sub_zero t))
  have h1 (m n : ℕ) : f (move P (-(m * N)) (move P (n * N) φ)) = Finsupp.single n (1 : ℝ) m := by
    rw [move_move]
    rcases eq_or_ne n m with rfl | h
    · rw [neg_add_cancel, h0, hf, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h.symm]
      refine hR _ fun t ht => hφ _ ?_
      have h2 := le_abs_sub_add_abs_sub h N (t + m * N)
      rw [add_sub_cancel_right, add_sub_assoc, ← neg_sub, ← sub_eq_add_neg] at h2
      rw [neg_add_eq_sub]
      linarith
  have h2 (n : ℕ) (b : ℝ) : Φ (.single n b) = b • move P (n * N) φ :=
    Finsupp.linearCombination_single ..
  refine ⟨c, Φ, fun u n => rfl, fun a => ?_, fun a => ?_, ?_, fun a => ?_⟩
  · refine LinearMap.congr_fun (f := c ∘ₗ Φ) (g := .id) (Finsupp.lhom_ext fun n b => ?_) a
    rw [LinearMap.comp_apply, h2, map_smul]
    ext m
    refine (congrArg (b * ·) (h1 m n)).trans ?_
    rw [← smul_eq_mul, ← Finsupp.smul_apply, Finsupp.smul_single_one]
    rfl
  · refine LinearMap.congr_fun (f := move P N ∘ₗ Φ) (g := Φ ∘ₗ Finsupp.lmapDomain ℝ ℝ Nat.succ)
      (Finsupp.lhom_ext fun n b => ?_) a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h2, map_smul, move_move,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, h2]
    congr 3
    push_cast
    ring
  · rw [h2, one_smul, Nat.cast_zero, zero_mul, h0]
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
    rfl

/-- The projection to the span of the translates is bounded. -/
private theorem exists_projection_le {f : testSubmodule P →ₗ[ℝ] ℝ} {C : ℝ≥0∞} (hC0 : C ≠ ⊤)
    (hC : ∀ u, ‖f u‖ₑ ^ 2 ≤ C * totalNormSq K ε 0 u) {φ : testSubmodule P} {R N : ℝ}
    (hR : ∀ u : testSubmodule P, (∀ t, |t| ≤ R → (u : ℝ → FramePair A) t = 0) → f u = 0)
    (hφ : ∀ t, R < |t| → (φ : ℝ → FramePair A) t = 0) (hN : 2 * R < N) (hN0 : 0 < N)
    {c : testSubmodule P →ₗ[ℝ] ℕ →₀ ℝ} {Φ : (ℕ →₀ ℝ) →ₗ[ℝ] testSubmodule P}
    (hc : ∀ u n, c u n = f (move P (-(n * N)) u))
    (hΦ : ∀ a, (Φ a : ℝ → FramePair A) = ∑ n ∈ a.support, a n • shift (n * N) φ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u, totalNormSq K ε 1 ((Φ ∘ₗ c) u) ≤ C * totalNormSq K ε 1 u := by
  have h1 : totalNormSq K ε 1 φ ≠ ⊤ := ENNReal.sum_ne_top.2 fun i hi => ENNReal.sum_ne_top.2
    fun j _ => (lintegral_iteratedFDeriv_lt_top φ.2 ε (hK.1 i hi).1 (hK.1 i hi).2 j).ne
  refine ⟨C * totalNormSq K ε 1 φ, ENNReal.mul_ne_top hC0 h1, fun u => ?_⟩
  rw [LinearMap.comp_apply, hΦ]
  refine (totalNormSq_sum_shift_le hK φ.2 hφ hN _ _).trans ?_
  simp only [hc]
  rw [mul_right_comm]
  refine mul_le_mul' ((sum_enorm_sq_le hK hC hR hN hN0 u _).trans (mul_le_mul' le_rfl ?_)) le_rfl
  exact Finset.sum_le_sum fun i _ => normSq_mono zero_le_one

end Norms

section Closed

variable {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A} [CompactSpace M] [T2Space M]
  {D₀ D : (ℝ → FramePair A) → ℝ → FramePair A} {r : (ℝ → FramePair A) → ℝ}
  {φ : testSubmodule P} {ε : ℝ}

/-- **The shift on the completion** for one weight. -/
private theorem exists_shift_operators {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z : E →ₗ[ℝ] SectionClass A} {J : testSubmodule P →ₗ[ℝ] E} {z' : W →ₗ[ℝ] SectionClass A}
    {J' : testSubmodule P →ₗ[ℝ] W} (h : IsCompletion P ε 0 z J) (h' : IsCompletion P ε 1 z' J')
    (hr : r ∈ testForms A) {f : testSubmodule P →ₗ[ℝ] ℝ} (hf : ∀ u : testSubmodule P, r u = f u)
    {R N : ℝ} (hR : ∀ u : testSubmodule P, (∀ t, |t| ≤ R → (u : ℝ → FramePair A) t = 0) → f u = 0)
    (hφ : ∀ t, R < |t| → (φ : ℝ → FramePair A) t = 0) (hN : 2 * R < N) (hN0 : 0 < N)
    {c : testSubmodule P →ₗ[ℝ] ℕ →₀ ℝ} {Φ : (ℕ →₀ ℝ) →ₗ[ℝ] testSubmodule P}
    (hc : ∀ u n, c u n = f (move P (-(n * N)) u)) (hcΦ : ∀ a, c (Φ a) = a)
    (hT : ∀ a, move P N (Φ a) = Φ (a.mapDomain Nat.succ)) (hΦ0 : Φ (Finsupp.single 0 1) = φ)
    (hΦ : ∀ a, (Φ a : ℝ → FramePair A) = ∑ n ∈ a.support, a n • shift (n * N) φ)
    {ℓ : W →L[ℝ] ℝ} (hℓ : ∀ u, ℓ (J' u) = f u) : ∃ S S' : W →L[ℝ] W,
      (∀ u, S (J' u) = J' ((1 - Φ ∘ₗ c + Φ ∘ₗ c * move P (-N)) u)) ∧ (∀ w, S (S' w) = w) ∧
        ∀ w, S' (S w) = w - ℓ w • J' φ := by
  obtain ⟨K, hK⟩ := (compactCovers_nonempty_iff A).2 inferInstance
  have hJ (u : testSubmodule P) : z (J u) = Submodule.Quotient.mk (u : ℝ → FramePair A) := by
    rw [← sections_testClass h u]
    exact h.class_sections _
  obtain ⟨ℓ₀, hℓ₀⟩ := h.exists_form hr
  obtain ⟨C, hC, h1⟩ := exists_enorm_sq_le h hK
  obtain ⟨C', hC', h2⟩ := exists_projection_le hK (f := f) (C := ‖ℓ₀‖ₑ ^ 2 * C) (by finiteness)
    (fun u => by
      rw [← hf, hℓ₀ _ _ (hJ u).symm, mul_assoc]
      refine (pow_le_pow_left' (ℓ₀.le_opENorm _) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul' le_rfl (h1 u)) hR hφ hN hN0 hc hΦ
  obtain ⟨B, hB⟩ := exists_operator_of_totalNormSq_le h' h' hK hC' h2
  choose T hT' using fun s : ℝ => exists_operator_of_totalNormSq_le h' h' hK (B := move P s)
    (C := ‖Real.exp (ε * s)‖ₑ ^ 2) (by finiteness) fun u => (totalNormSq_shift hK u.2 s).le
  rw [← hΦ0]
  refine exists_extend_shift h'.denseRange (Q := Φ ∘ₗ c) (T := move P (-N)) (T' := move P N) hcΦ
    (fun _ => rfl) (fun u n => ?_) hT hB (hT' _) (hT' _) fun u => ?_
  · rw [hc, hc, move_move]
    congr 3
    push_cast
    ring
  · rw [hℓ, hc, Nat.cast_zero, zero_mul, neg_zero]
    exact congrArg f (Subtype.ext (funext fun t => congrArg _ (sub_zero t).symm))

/-- The composite with the shift for one weight. -/
private theorem isFraming_comp_shift (hD₀ : IsCylinderOperator P D₀) {ψ : Fin 0 → ℝ → FramePair A}
    {Q : (ℝ → FramePair A) → Fin 0 → ℝ} {X : Matrix (Fin 0) (Fin 0) ℝ}
    (h0 : (classBorder ⟨0, 0, ψ, Q, X⟩).IsFraming (extend P ε D₀) (sobolevSpace P ε 1)
      (sobolevSpace P ε 0) (classForms A))
    (hr : r ∈ testForms A) {f : testSubmodule P →ₗ[ℝ] ℝ} (hf : ∀ u : testSubmodule P, r u = f u)
    {R N : ℝ} (hR : ∀ u : testSubmodule P, (∀ t, |t| ≤ R → (u : ℝ → FramePair A) t = 0) → f u = 0)
    (hφ : ∀ t, R < |t| → (φ : ℝ → FramePair A) t = 0) (hφ1 : f φ = 1) (hN : 2 * R < N)
    (hN0 : 0 < N) {c : testSubmodule P →ₗ[ℝ] ℕ →₀ ℝ} {Φ : (ℕ →₀ ℝ) →ₗ[ℝ] testSubmodule P}
    (hc : ∀ u n, c u n = f (move P (-(n * N)) u)) (hcΦ : ∀ a, c (Φ a) = a)
    (hT : ∀ a, move P N (Φ a) = Φ (a.mapDomain Nat.succ)) (hΦ0 : Φ (Finsupp.single 0 1) = φ)
    (hΦ : ∀ a, (Φ a : ℝ → FramePair A) = ∑ n ∈ a.support, a n • shift (n * N) φ)
    (hD : ∀ u : testSubmodule P, D u = D₀ ((1 - Φ ∘ₗ c + Φ ∘ₗ c * move P (-N)) u)) :
    IsLinearOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) ∧
    ((Submodule.Quotient.mk (φ : ℝ → FramePair A) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
      extend P ε D (Submodule.Quotient.mk (φ : ℝ → FramePair A)) = 0) ∧
    (classBorder ⟨0, 1, Fin.elim0, fun u _ => r u, 0⟩).IsFraming (extend P ε D) (sobolevSpace P ε 1)
      (sobolevSpace P ε 0) (classForms A) := by
  obtain ⟨W, E, _, _, _, _, _, _, z, J, ν, J', h, h'⟩ := exists_isCompletion P ε
  obtain ⟨L₀, hL₀⟩ := hD₀.exists_operator h h'
  have hJ' (u : testSubmodule P) : (z ∘ₗ ν.toLinearMap) (J' u) =
      Submodule.Quotient.mk (u : ℝ → FramePair A) := by
    rw [← sections_testClass h' u]
    exact h'.class_sections _
  obtain ⟨ℓ, hℓ⟩ := h'.exists_form hr
  have hℓ' (u : testSubmodule P) : ℓ (J' u) = f u := by rw [← hℓ _ _ (hJ' u).symm, hf]
  obtain ⟨S, S', hS, hSS', hS'S⟩ :=
    exists_shift_operators h h' hr hf hR hφ hN hN0 hc hcΦ hT hΦ0 hΦ hℓ'
  have hm (u : ℝ → FramePair A) (hu : u ∈ testSections P) : D u ∈ testSections P := by
    rw [show D u = _ from hD ⟨u, hu⟩]
    exact hD₀.mem_testSections _ (Subtype.property _)
  have hL (u : testSubmodule P) : (L₀ ∘SL S) (J' u) = J ⟨D u, hm u u.2⟩ := by
    rw [ContinuousLinearMap.comp_apply, hS, hL₀]
    exact congrArg J (Subtype.ext (hD u).symm)
  have h1 (x : W) : extend P ε D₀ ((z ∘ₗ ν.toLinearMap) x) = z (L₀ x) :=
    h'.extend_eq h hD₀.mem_testSections hL₀ x
  have h2 (x : W) : extend P ε D ((z ∘ₗ ν.toLinearMap) x) = z (L₀ (S x)) := h'.extend_eq h hm hL x
  have h3 : S (J' φ) = 0 := by
    rw [← hSS' (S (J' φ)), hS'S, hℓ', hφ1, one_smul, sub_self, map_zero]
  have hlin {D' : (ℝ → FramePair A) → ℝ → FramePair A} {L : W →L[ℝ] E}
      (hD' : ∀ x, extend P ε D' ((z ∘ₗ ν.toLinearMap) x) = z (L x)) :
      IsLinearMap ℝ fun u : sobolevSubmodule P ε 1 => extend P ε D' u := by
    have h4 (u : sobolevSubmodule P ε 1) : extend P ε D' u = (z ∘ₗ L.toLinearMap ∘ₗ
        h'.sections.toLinearMap) u := by
      rw [← h'.class_sections u]
      exact hD' _
    simp only [h4]
    exact LinearMap.isLinear _
  have hker : (Submodule.Quotient.mk (φ : ℝ → FramePair A) : SectionClass A) ∈
      sobolevSubmodule P ε 1 ∧ extend P ε D (Submodule.Quotient.mk (φ : ℝ → FramePair A)) = 0 := by
    rw [← hJ' φ]
    refine ⟨h'.range_eq ▸ ⟨_, rfl⟩, ?_⟩
    rw [h2, h3, map_zero, map_zero]
  have h4 := (isFraming_iff_surjOn (F := sobolevSubmodule P ε 0) (Q0 := classForms A) (hlin h1)
    (k := 0) (v := Fin.elim0) (fun j => j.elim0) (b := classBorder ⟨0, 0, ψ, Q, X⟩) rfl rfl
      (fun i => i.elim0) 0 (fun _ => funext fun i => i.elim0) (by simp)).1 h0
  have h5 := surjOn_and_existsUnique_comp h'.injective
    ((LinearMap.coe_range _).symm.trans (congrArg SetLike.coe h'.range_eq)) h4
      (S := S.toLinearMap) (S' := S'.toLinearMap) (ℓ := ℓ.toLinearMap) ((hℓ' φ).trans hφ1) hSS' hS'S
        fun w => (h2 w).trans (h1 (S w)).symm
  rw [hJ'] at h5
  have hout (u : sobolevSubmodule P ε 1) : ℓ (h'.sections u) = r (u : SectionClass A).out :=
    (hℓ _ _ ((u : SectionClass A).out_eq.trans (h'.class_sections u).symm)).symm
  have h6 := hlin (L := L₀ ∘SL S) h2
  refine ⟨⟨⟨_, rfl, h6⟩, sobolevSubmodule P ε 0, rfl⟩, hker, (isFraming_iff_surjOn h6
    (F := sobolevSubmodule P ε 0) (Q0 := classForms A) (k := 1) (fun _ => hker)
      (b := classBorder ⟨0, 1, Fin.elim0, fun u _ => r u, 0⟩) rfl rfl (fun _ => ⟨r, hr, rfl⟩)
        (LinearMap.pi fun _ => ℓ.toLinearMap ∘ₗ h'.sections.toLinearMap)
          (fun u => funext fun _ => hout u) ?_).2 h5⟩
  have h7 : r (Submodule.Quotient.mk (φ : ℝ → FramePair A) : SectionClass A).out = 1 := by
    rw [hℓ _ _ ((Quotient.out_eq _).trans (hJ' φ).symm), hℓ', hφ1]
  exact (Matrix.det_fin_one _).trans_ne (h7.trans_ne one_ne_zero)

/-- **An operator with a kernel of dimension one.**  An operator of first order that is invertible
for all small weights, after a shift of the translates of a section `φ` with compact support. -/
private theorem exists_comp_shift (hD₀ : IsCylinderOperator P D₀) {ψ : Fin 0 → ℝ → FramePair A}
    {Q : (ℝ → FramePair A) → Fin 0 → ℝ} {X : Matrix (Fin 0) (Fin 0) ℝ}
    (h0 : IsFraming P D₀ ⟨0, 0, ψ, Q, X⟩) (hφ0 : Submodule.Quotient.mk (φ : ℝ → FramePair A) ≠
      (0 : SectionClass A)) : ∃ (D : (ℝ → FramePair A) → ℝ → FramePair A), ∃ r ∈ testForms A,
      r φ = 1 ∧ (∀ a : ℝ, D (a • φ) = 0) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IsLinearOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) ∧
          ((Submodule.Quotient.mk (φ : ℝ → FramePair A) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
            extend P ε D (Submodule.Quotient.mk (φ : ℝ → FramePair A)) = 0) ∧
            (classBorder ⟨0, 1, Fin.elim0, fun u _ => r u, 0⟩).IsFraming (extend P ε D)
              (sobolevSpace P ε 1) (sobolevSpace P ε 0) (classForms A) := by
  obtain ⟨W, E, _, _, _, _, _, _, z, J, ν, J', h, h'⟩ := exists_isCompletion P 0
  have hJ (u : testSubmodule P) : z (J u) = Submodule.Quotient.mk (u : ℝ → FramePair A) := by
    rw [← sections_testClass h u]
    exact h.class_sections _
  obtain ⟨r₀, hr₀, h1⟩ : ∃ r ∈ testForms A, r φ ≠ 0 := by
    by_contra! h1
    refine hφ0 ?_
    rw [← hJ φ, h.eq_zero_of_forms (hJ φ).symm h1, map_zero]
  have hr : (r₀ φ)⁻¹ • r₀ ∈ testForms A := (testForms A).smul_mem _ hr₀
  obtain ⟨ℓ, hℓ⟩ := h.exists_form hr
  let f : testSubmodule P →ₗ[ℝ] ℝ := ℓ.toLinearMap ∘ₗ J
  have hf (u : testSubmodule P) : ((r₀ φ)⁻¹ • r₀) u = f u := hℓ _ _ (hJ u).symm
  have hf1 : f φ = 1 := (hf φ).symm.trans (inv_mul_cancel₀ h1)
  obtain ⟨R₁, hR₁⟩ := exists_apply_eq_of_testForms A hr
  obtain ⟨R₂, hR₂⟩ := φ.2.2.2
  let R := max R₁ R₂
  have hR (u : testSubmodule P) (hu : ∀ t, |t| ≤ R → (u : ℝ → FramePair A) t = 0) : f u = 0 := by
    have h2 : timeMul (fun t => if |t| ≤ R then 1 else 0) (u : ℝ → FramePair A) = 0 := by
      funext t
      by_cases ht : |t| ≤ R
      · exact (congrArg _ (hu t ht)).trans (smul_zero _)
      · exact (congrArg (· • _) (if_neg ht)).trans (zero_smul ℝ _)
    rw [← hf, ← hR₁ _ (fun t ht => if_pos (ht.trans (le_max_left _ _))) _ 0 (congrArg _ h2.symm)]
    exact (hf 0).trans (map_zero f)
  have hφR (t : ℝ) (ht : R < |t|) : (φ : ℝ → FramePair A) t = 0 :=
    hR₂ t ((le_max_right _ _).trans_lt ht)
  have hN : 2 * R < 2 * max R 0 + 1 := by linarith [le_max_left R 0]
  have hN0 : 0 < 2 * max R 0 + 1 := by linarith [le_max_right R 0]
  obtain ⟨c, Φ, hc, hcΦ, hT, hΦ0, hΦ⟩ := exists_coordinatesMap hR hφR hf1 hN hN0
  have hB := shift_single hcΦ (T := move P (-(2 * max R 0 + 1))) fun u n => by
    rw [hc, hc, move_move]
    congr 3
    push_cast
    ring
  rw [hΦ0] at hB
  let B : testSubmodule P →ₗ[ℝ] testSubmodule P :=
    1 - Φ ∘ₗ c + Φ ∘ₗ c * move P (-(2 * max R 0 + 1))
  open Classical in
  let D (u : ℝ → FramePair A) : ℝ → FramePair A :=
    if hu : u ∈ testSections P then D₀ (B ⟨u, hu⟩) else 0
  have hD (u : testSubmodule P) : D u = D₀ (B u) := dif_pos u.2
  refine ⟨D, _, hr, (hf φ).trans hf1, fun a => (hD (a • φ)).trans ?_, h0.2.mono fun ε hε =>
    isFraming_comp_shift hD₀ hε hr hf hR hφR hf1 hN hN0 hc hcΦ hT hΦ0 hΦ hD⟩
  rw [map_smul, show B φ = 0 from hB, smul_zero]
  exact hD₀.isLinearMap.map_zero

/-- **The orientation given by one solution.**  Let an operator of first order be invertible for all
small weights, and let `φ ≠ 0` be a smooth section with compact support.  Then there are an operator
that is onto for all small weights with the kernel spanned by `φ`, and an equation `r` with
`r φ = 1`. The solution `a φ` gives the orientation of this framing if and only if `a` is
positive. -/
theorem exists_isGivenByKernel_smul_iff (hD₀ : IsCylinderOperator P D₀)
    {ψ : Fin 0 → ℝ → FramePair A} {Q : (ℝ → FramePair A) → Fin 0 → ℝ} {X : Matrix (Fin 0) (Fin 0) ℝ}
    (h0 : IsFraming P D₀ ⟨0, 0, ψ, Q, X⟩) (hφ0 : Submodule.Quotient.mk (φ : ℝ → FramePair A) ≠
      (0 : SectionClass A)) : ∃ (D : (ℝ → FramePair A) → ℝ → FramePair A)
      (r : (ℝ → FramePair A) → ℝ) (h : IsFraming P D ⟨0, 1, Fin.elim0, fun u _ => r u, 0⟩),
      r φ = 1 ∧ ∀ a : ℝ, DetOrientation.IsGivenByKernel (Quot.mk _ ⟨_, h⟩ : DetOrientation P D)
        (fun _ : Fin 1 => a • (φ : ℝ → FramePair A)) ↔ 0 < a := by
  obtain ⟨D, r, hr, hr1, hD, key⟩ := exists_comp_shift hD₀ h0 hφ0
  have h2 (a : ℝ) : a • (φ : ℝ → FramePair A) ∈ cylinderSections P ∧
      D (a • (φ : ℝ → FramePair A)) = 0 :=
    ⟨testSections_subset_cylinderSections ((testSubmodule P).smul_mem a φ.2), hD a⟩
  have h3 : IsFraming P D ⟨0, 1, Fin.elim0, fun u _ => r u, 0⟩ :=
    ⟨⟨fun j => j.elim0, fun _ => hr⟩, key.mono fun ε h => h.2.2⟩
  have h4 := key.mono fun ε h => h.2.1
  have h5 := h2 1
  rw [one_smul] at h5
  refine ⟨D, r, h3, hr1, fun a => ?_⟩
  have h6 : DetOrientation.IsGivenByKernel (Quot.mk _ ⟨_, h3⟩ : DetOrientation P D)
      fun _ : Fin 1 => (φ : ℝ → FramePair A) :=
    ⟨fun _ => ⟨h5.1, h5.2, h4⟩, _, ⟨h3, rfl⟩, rfl, rfl,
      (zero_lt_one' ℝ).trans_eq ((Matrix.det_fin_one _).trans hr1).symm⟩
  rw [DetOrientation.IsGivenByKernel.iff_det_pos (key.mono fun ε h => h.1) (h4.mono fun ε h _ => h)
    h6 (L := Matrix.of fun _ _ => a) (fun j => by simp) fun _ => h2 a]
  simp

end Closed

end InstantonFloer.Admissible

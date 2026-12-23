/-
Loops of configurations off a meridian circle.
-/
import Canon.Lemmas.Braid.ConfLoop.Discretise
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.PushMap
import Canon.Lemmas.Knot.AnnularIsotopy

/-!
# Loops of configurations off a meridian circle

A loop of configurations closes up to curves that miss `obstacle a ε` as soon as its configuration
at angle zero misses it.  Families of such loops give annular isotopies of the images, and the
configuration at angle zero can be carried along a segment of configurations off the obstacle.

## Main definitions and results

* `FloerLinks.GrigsbyNi.Braiding.BaseOff`, `IsLoopPush`: the condition and the image link.
* `FloerLinks.GrigsbyNi.Braiding.exists_loopPush`: a family of loops gives an annular isotopy.
* `FloerLinks.GrigsbyNi.Braiding.exists_segment_move`, `exists_base_move`: the two moves.
-/

open Braid Braid.ClosedBraid Knot Set Real
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {N l : ℕ} {π' : Equiv.Perm (Fin N)}

/-- The point with radius `r` and height `z` at angle zero misses `obstacle a ε`. -/
def BaseOff (a ε r z : ℝ) : Prop := r - a ≠ ε * ((r - a) ^ 2 + (z - 1 / 2) ^ 2)

/-- `K` is the image under `pushMap a ε` of the link of a loop of configurations through the base
slots `f`. -/
def IsLoopPush (a ε : ℝ) (π' : Equiv.Perm (Fin N)) (r z : Fin N → ℝ → ℝ) (f : Fin l → Fin N)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) : Prop :=
  ∀ c t, K c t = pushMap a ε (cyl (r (f c) (Function.minimalPeriod π' (f c) * t),
    z (f c) (Function.minimalPeriod π' (f c) * t)) (Function.minimalPeriod π' (f c) * t))

/-- A loop whose configuration at angle zero misses the obstacle misses it at every angle. -/
theorem cyl_notMem_obstacle {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) {r z : Fin N → ℝ → ℝ}
    (hc : IsConfLoop π' r z) (hbase : ∀ k, BaseOff a ε (r k 0) (z k 0)) (k : Fin N) (θ : ℝ) :
    cyl (r k θ, z k θ) θ ∉ obstacle a ε := by
  rintro ⟨h1, h0⟩
  change r k θ * sin θ = 0 at h1
  change r k θ * cos θ - a = ε * ((r k θ * cos θ - a) ^ 2 + (z k θ - 1 / 2) ^ 2) at h0
  have hsin : sin θ = 0 := (mul_eq_zero.1 h1).resolve_left (hc.pos k θ).ne'
  rcases sin_eq_zero_iff_cos_eq.1 hsin with hcos | hcos
  · obtain ⟨j, hj⟩ := (cos_eq_one_iff θ).1 hcos
    have hr : r k θ = r ((π' ^ j) k) 0 := by
      rw [← hc.shift_r_int j k 0, zero_add, hj]
    have hz : z k θ = z ((π' ^ j) k) 0 := by
      rw [← hc.shift_z_int j k 0, zero_add, hj]
    rw [hcos, mul_one, hr, hz] at h0
    exact hbase _ h0
  · rw [hcos] at h0
    have := hc.pos k θ
    nlinarith [sq_nonneg (r k θ * -1 - a), sq_nonneg (z k θ - 1 / 2)]

/-- **A family of loops.**  A family of loops of configurations whose configurations at angle zero
miss the moving obstacle gives an annular isotopy of the images of their links. -/
theorem exists_loopPush {a ε : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hε : ContDiff ℝ ∞ ε)
    (ha0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < a u) (hε0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ε u)
    {R Z : ℝ → Fin N → ℝ → ℝ} (hR : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 k p.2)
    (hZ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 k p.2)
    (hloop : ∀ u ∈ Icc (0 : ℝ) 1, IsConfLoop π' (R u) (Z u))
    (hbase : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, BaseOff (a u) (ε u) (R u k 0) (Z u k 0))
    {f : Fin l → Fin N} (hf : ∀ k, ∃! c, π'.SameCycle (f c) k)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} (hK : IsLoopPush (a 0) (ε 0) π' (R 0) (Z 0) f K) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      IsLoopPush (a 1) (ε 1) π' (R 1) (Z 1) f K' ∧ K'.IsAnnular ∧ K.AnnularIsotopic K' := by
  set P : ℝ → Fin N → ℝ → ℝ × ℝ := fun u k θ => (R u k θ, Z u k θ) with hP
  set Γ : ℝ → Fin l → ℝ → EuclideanSpace ℝ (Fin 3) := fun u c t =>
    cyl (P u (f c) (Function.minimalPeriod π' (f c) * t)) (Function.minimalPeriod π' (f c) * t)
    with hΓdef
  have hΓ : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 c p.2 := fun c =>
    contDiff_cyl (((hR (f c)).prodMk (hZ (f c))).comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))) (contDiff_const.mul contDiff_snd)
  have hPc : ∀ u k, ContDiff ℝ ∞ (P u k) := fun u k =>
    ((hR k).prodMk (hZ k)).comp (contDiff_const.prodMk contDiff_id)
  have hshift : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k θ, P u k (θ + 2 * π) = P u (π' k) θ := fun u hu k θ =>
    Prod.ext ((hloop u hu).shift_r k θ) ((hloop u hu).shift_z k θ)
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, Function.Periodic (Γ u c) (2 * π) := fun u hu c =>
    periodic_strandCurve π' (P u) (hshift u hu) (f c)
  have hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c t, deriv (Γ u c) t ≠ 0 := by
    intro u hu c t h0
    have h1 := cyl_mul_deriv_sub (hPc u (f c)) (Function.minimalPeriod π' (f c) : ℝ) t
    rw [show deriv (fun t : ℝ => cyl (P u (f c) ((Function.minimalPeriod π' (f c) : ℝ) * t))
      ((Function.minimalPeriod π' (f c) : ℝ) * t)) t = deriv (Γ u c) t from rfl, h0] at h1
    have h2 : (0 : ℝ) < (P u (f c) ((Function.minimalPeriod π' (f c) : ℝ) * t)).1 ^ 2 *
        Function.minimalPeriod π' (f c) :=
      mul_pos (pow_pos ((hloop u hu).pos _ _) 2) (Nat.cast_pos.2 (minimalPeriod_pos π' (f c)))
    simp at h1
    rcases h1 with h | h <;> simp [h] at h2
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := fun u hu i j s t =>
    strandCurve_eq_imp π' (P u) (hshift u hu)
      (fun θ k k' h => (hloop u hu).inj θ k k' (congrArg Prod.fst h) (congrArg Prod.snd h))
      (fun k θ => (hloop u hu).pos k θ) hf
  have hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c t, Γ u c t ∉ obstacle (a u) (ε u) := fun u hu c t =>
    cyl_notMem_obstacle (ha0 u hu) (hε0 u hu) (hloop u hu) (hbase u hu) _ _
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨M, hM⟩ : ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l, ∀ c t, M c t = Γ 1 c t :=
    ⟨Link.ofContDiff (fun c => Γ 1 c) (fun c => (hΓ c).comp (contDiff_const.prodMk contDiff_id))
      (hper 1 h1) (hder 1 h1) (hinj 1 h1), fun _ _ => rfl⟩
  obtain ⟨K', hK', hann⟩ := exists_push (a := a 1) (ε := ε 1) M fun c t => hM c t ▸ hoff 1 h1 c t
  refine ⟨K', fun c t => by rw [hK', hM], hann, annularIsotopic_of_pushFamily Γ hΓ hper hder hinj
    ha hε hoff hK fun c t => by rw [hK', hM]⟩

/-- Two configurations whose points have one pattern are joined by a segment of configurations. -/
theorem ne_or_ne_of_pattern {x y x' y' u : ℝ} (h : 0 < x * x' ∨ 0 < y * y') (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * x + u * x' ≠ 0 ∨ (1 - u) * y + u * y' ≠ 0 :=
  h.imp (fun h => convex_combination_ne_zero h hu.1 hu.2)
    fun h => convex_combination_ne_zero h hu.1 hu.2

/-- **The segment move.**  The straight homotopy to a loop with the same pattern gives an annular
isotopy, while the obstacle moves straight as well, if the configurations at angle zero on the way
miss it. -/
theorem exists_segment_move {r z r' z' : Fin N → ℝ → ℝ} (hc : IsConfLoop π' r z)
    (hc' : IsConfLoop π' r' z')
    (hp : ∀ θ k j, k ≠ j → 0 < (r k θ - r j θ) * (r' k θ - r' j θ) ∨
      0 < (z k θ - z j θ) * (z' k θ - z' j θ))
    {a ε a' ε' : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (ha' : 0 < a') (hε' : 0 ≤ ε')
    (hbase : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, BaseOff ((1 - u) * a + u * a') ((1 - u) * ε + u * ε')
      ((1 - u) * r k 0 + u * r' k 0) ((1 - u) * z k 0 + u * z' k 0))
    {f : Fin l → Fin N} (hf : ∀ k, ∃! c, π'.SameCycle (f c) k)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} (hK : IsLoopPush a ε π' r z f K) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      IsLoopPush a' ε' π' r' z' f K' ∧ K'.IsAnnular ∧ K.AnnularIsotopic K' := by
  have hcs : ∀ {g g' : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * g p.2 + p.1 * g' p.2 := fun hg hg' =>
    ((contDiff_const.sub contDiff_fst).mul (hg.comp contDiff_snd)).add
      (contDiff_fst.mul (hg'.comp contDiff_snd))
  have h := exists_loopPush (π' := π') (a := fun u => (1 - u) * a + u * a')
    (ε := fun u => (1 - u) * ε + u * ε') (by fun_prop) (by fun_prop) ?_ ?_
    (R := fun u k θ => (1 - u) * r k θ + u * r' k θ)
    (Z := fun u k θ => (1 - u) * z k θ + u * z' k θ)
    (fun k => hcs (hc.contDiff_r k) (hc'.contDiff_r k))
    (fun k => hcs (hc.contDiff_z k) (hc'.contDiff_z k)) ?_ hbase hf (K := K)
    (by simpa [IsLoopPush] using hK)
  · obtain ⟨K', h1, h2, h3⟩ := h
    exact ⟨K', by simpa [IsLoopPush] using h1, h2, h3⟩
  · intro u hu
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using ha
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) ha.le, mul_pos h0 ha']
  · intro u hu
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hε) (mul_nonneg hu.1 hε')
  · intro u hu
    refine ⟨fun k => (contDiff_const.mul (hc.contDiff_r k)).add
        (contDiff_const.mul (hc'.contDiff_r k)),
      fun k => (contDiff_const.mul (hc.contDiff_z k)).add (contDiff_const.mul (hc'.contDiff_z k)),
      fun k θ => ?_, fun θ k j hr hz => ?_, fun k θ => by simp only [hc.shift_r, hc'.shift_r],
      fun k θ => by simp only [hc.shift_z, hc'.shift_z]⟩
    · rcases hu.1.eq_or_lt with rfl | h0
      · simpa using hc.pos k θ
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (hc.pos k θ).le, mul_pos h0 (hc'.pos k θ)]
    · by_contra hkj
      rcases ne_or_ne_of_pattern (hp θ k j hkj) hu with h | h
      · exact h (by linear_combination hr)
      · exact h (by linear_combination hz)

/-- The correction that carries the configuration at angle zero: `Δ` before a short window. -/
def windowBump (π' : Equiv.Perm (Fin N)) (Δ : Fin N → ℝ) (k : Fin N) (θ : ℝ) : ℝ :=
  Δ k * (1 - step (π / 8) (π / 4) θ) + Δ (π' k) * step (7 * π / 4) (15 * π / 8) θ

/-- **The base move.**  A loop can be moved so that its configuration at angle zero runs along a
segment of configurations of one pattern off the obstacle, while the image moves by an annular
isotopy. -/
theorem exists_base_move {r z : Fin N → ℝ → ℝ} (hc : IsConfLoop π' r z) (r₁ z₁ : Fin N → ℝ)
    (hr₁ : ∀ k, 0 < r₁ k)
    (hp : ∀ k j, k ≠ j → 0 < (r k 0 - r j 0) * (r₁ k - r₁ j) ∨
      0 < (z k 0 - z j 0) * (z₁ k - z₁ j))
    {a ε a' ε' : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (ha' : 0 < a') (hε' : 0 ≤ ε')
    (hbase : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, BaseOff ((1 - u) * a + u * a') ((1 - u) * ε + u * ε')
      ((1 - u) * r k 0 + u * r₁ k) ((1 - u) * z k 0 + u * z₁ k))
    {f : Fin l → Fin N} (hf : ∀ k, ∃! c, π'.SameCycle (f c) k)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} (hK : IsLoopPush a ε π' r z f K) :
    ∃ (r' z' : Fin N → ℝ → ℝ) (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      IsConfLoop π' r' z' ∧ (∀ k, r' k 0 = r₁ k ∧ z' k 0 = z₁ k) ∧
      IsLoopPush a' ε' π' r' z' f K' ∧ K'.IsAnnular ∧ K.AnnularIsotopic K' := by
  have hπ := pi_pos
  set φ : ℝ → ℝ := fun θ => 2 * π * step (π / 2) (3 * π / 2) θ with hφdef
  obtain ⟨Φ, hΦ, hΦs, hΦe⟩ := exists_reparam_extension (φ := φ)
    (contDiff_const.mul (contDiff_step _ _))
    (fun θ hθ => by simp [hφdef, step_of_le (show π / 2 < 3 * π / 2 by linarith)
      (show θ ≤ π / 2 by linarith)])
    (fun θ hθ => by simp [hφdef, step_of_ge (show π / 2 < 3 * π / 2 by linarith)
      (show 3 * π / 2 ≤ θ by linarith)])
  have hΦ0 : Φ 0 = 0 := by
    rw [hΦe 0 ⟨le_rfl, two_pi_pos⟩, hφdef]
    simp [step_of_le (show π / 2 < 3 * π / 2 by linarith) (show (0 : ℝ) ≤ π / 2 by linarith)]
  -- first rest near the angle zero
  have hψ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * p.2 + p.1 * Φ p.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hΦ.comp contDiff_snd))
  have hzero : ∀ k, BaseOff a ε (r k 0) (z k 0) := fun k => by
    simpa using hbase 0 (left_mem_Icc.2 zero_le_one) k
  obtain ⟨K₁, hK₁, -, hiso₁⟩ := exists_loopPush (π' := π') (a := fun _ => a) (ε := fun _ => ε)
    contDiff_const contDiff_const (fun _ _ => ha) (fun _ _ => hε)
    (R := fun u k θ => r k ((1 - u) * θ + u * Φ θ)) (Z := fun u k θ => z k ((1 - u) * θ + u * Φ θ))
    (fun k => (hc.contDiff_r k).comp hψ) (fun k => (hc.contDiff_z k).comp hψ)
    (fun u _ => hc.comp_reparam (φ := fun θ => (1 - u) * θ + u * Φ θ)
      ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hΦ))
      fun θ => by rw [hΦs]; ring)
    (fun u _ k => by simpa [hΦ0] using hzero k) hf (K := K) (by simpa [IsLoopPush] using hK)
  -- then carry the configuration along the segment in the windows
  set Δr : Fin N → ℝ := fun k => r₁ k - r k 0 with hΔr
  set Δz : Fin N → ℝ := fun k => z₁ k - z k 0 with hΔz
  have hl : π / 8 < π / 4 := by linarith
  have hl' : 7 * π / 4 < 15 * π / 8 := by linarith
  have hwd : ∀ Δ k, ContDiff ℝ ∞ (monodromyExtend π' (windowBump π' Δ) k) := fun Δ k =>
    contDiff_monodromyExtend (fun k => ((contDiff_const.mul (contDiff_const.sub (contDiff_step _ _))).add
      (contDiff_const.mul (contDiff_step _ _)))) Δ
      (fun k θ hθ => by
        show Δ k * (1 - step _ _ θ) + Δ (π' k) * step _ _ θ = _
        rw [step_of_le hl (show θ ≤ π / 8 by linarith),
          step_of_le hl' (show θ ≤ 7 * π / 4 by linarith)]
        ring)
      (fun k θ hθ => by
        show Δ k * (1 - step _ _ θ) + Δ (π' k) * step _ _ θ = _
        rw [step_of_ge hl (show π / 4 ≤ θ by linarith),
          step_of_ge hl' (show 15 * π / 8 ≤ θ by linarith)]
        ring) k
  -- at every angle of a turn the point is on a segment of the given configurations or unmoved
  have hcase : ∀ θ ∈ Ico 0 (2 * π),
      (∀ Δ k, monodromyExtend π' (windowBump π' Δ) k θ = 0) ∨
      ∃ (σ : Equiv.Perm (Fin N)) (v : ℝ), v ∈ Icc (0 : ℝ) 1 ∧
        (∀ Δ k, monodromyExtend π' (windowBump π' Δ) k θ = v * Δ (σ k)) ∧
        ∀ k, r k (Φ θ) = r (σ k) 0 ∧ z k (Φ θ) = z (σ k) 0 := by
    intro θ hθ
    have hv : ∀ Δ k, monodromyExtend π' (windowBump π' Δ) k θ = windowBump π' Δ k θ := fun Δ k =>
      monodromyExtend_of_mem_Ico _ _ k hθ
    rcases le_total θ (π / 4) with h | h
    · refine Or.inr ⟨1, 1 - step (π / 8) (π / 4) θ,
        ⟨sub_nonneg.2 (step_le_one _ _ _), by linarith [step_nonneg (π / 8) (π / 4) θ]⟩,
        fun Δ k => ?_, fun k => ?_⟩
      · rw [hv, windowBump, step_of_le hl' (show θ ≤ 7 * π / 4 by linarith), Equiv.Perm.one_apply]
        ring
      · rw [hΦe θ hθ, hφdef]
        simp [step_of_le (show π / 2 < 3 * π / 2 by linarith) (show θ ≤ π / 2 by linarith)]
    rcases le_total θ (7 * π / 4) with h' | h'
    · refine Or.inl fun Δ k => ?_
      rw [hv, windowBump, step_of_ge hl h, step_of_le hl' h']
      ring
    · refine Or.inr ⟨π', step (7 * π / 4) (15 * π / 8) θ, ⟨step_nonneg _ _ _, step_le_one _ _ _⟩,
        fun Δ k => ?_, fun k => ?_⟩
      · rw [hv, windowBump, step_of_ge hl h]
        ring
      · simp only [hΦe θ hθ, hφdef]
        rw [step_of_ge (show π / 2 < 3 * π / 2 by linarith) (show 3 * π / 2 ≤ θ by linarith)]
        exact ⟨by simpa using hc.shift_r k 0, by simpa using hc.shift_z k 0⟩
  have hcΦ := hc.comp_reparam hΦ hΦs
  set R : ℝ → Fin N → ℝ → ℝ := fun u k θ =>
    r k (Φ θ) + u * monodromyExtend π' (windowBump π' Δr) k θ with hR
  set Z : ℝ → Fin N → ℝ → ℝ := fun u k θ =>
    z k (Φ θ) + u * monodromyExtend π' (windowBump π' Δz) k θ with hZ
  have hsR : ∀ u k θ, R u k (θ + 2 * π) = R u (π' k) θ := fun u k θ => by
    simp only [hR, monodromyExtend_add_two_pi]
    rw [show r k (Φ (θ + 2 * π)) = r (π' k) (Φ θ) from hcΦ.shift_r k θ]
  have hsZ : ∀ u k θ, Z u k (θ + 2 * π) = Z u (π' k) θ := fun u k θ => by
    simp only [hZ, monodromyExtend_add_two_pi]
    rw [show z k (Φ (θ + 2 * π)) = z (π' k) (Φ θ) from hcΦ.shift_z k θ]
  have hloop : ∀ u ∈ Icc (0 : ℝ) 1, IsConfLoop π' (R u) (Z u) := by
    intro u hu
    refine ⟨fun k => ((hc.contDiff_r k).comp hΦ).add (contDiff_const.mul (hwd Δr k)),
      fun k => ((hc.contDiff_z k).comp hΦ).add (contDiff_const.mul (hwd Δz k)), fun k θ => ?_,
      fun θ k j hrj hzj => ?_, hsR u, hsZ u⟩
    · refine @forall_of_forall_Ico_single _ π' (fun k θ => 0 < R u k θ)
        (fun k θ => by rw [hsR]) (fun θ hθ k => ?_) θ k
      rcases hcase θ hθ with h0 | ⟨σ, v, hv, hb, hrz⟩
      · simpa [hR, h0] using hc.pos k (Φ θ)
      · simp only [hR, hb, hΔr, (hrz k).1]
        have hw : u * v ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hu.1 hv.1, mul_le_one₀ hu.2 hv.1 hv.2⟩
        rcases hw.1.eq_or_lt with h | h
        · rw [← mul_assoc, ← h]; simpa using hc.pos _ _
        · nlinarith [mul_pos h (hr₁ (σ k)), mul_nonneg (sub_nonneg.2 hw.2) (hc.pos (σ k) 0).le]
    · by_contra hkj
      refine (@forall_of_forall_Ico _ π' (fun k j θ => R u k θ ≠ R u j θ ∨ Z u k θ ≠ Z u j θ)
        (fun k j θ => by rw [hsR, hsR, hsZ, hsZ]) (fun θ hθ k j hkj => ?_) θ k j hkj).elim (fun h => h hrj) fun h => h hzj
      rcases hcase θ hθ with h0 | ⟨σ, v, hv, hb, hrz⟩
      · simpa [hR, hZ, h0] using hc.ne_or_ne (Φ θ) hkj
      · have hw : u * v ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hu.1 hv.1, mul_le_one₀ hu.2 hv.1 hv.2⟩
        refine (ne_or_ne_of_pattern (hp _ _ (σ.injective.ne hkj)) hw).imp ?_ ?_ <;>
          intro h heq <;> apply h <;>
          simp only [hR, hZ, hb, hΔr, hΔz, (hrz k).1, (hrz j).1, (hrz k).2, (hrz j).2] at heq <;>
          linear_combination heq
  have hm0 : ∀ Δ k, monodromyExtend π' (windowBump π' Δ) k 0 = Δ k := fun Δ k => by
    rw [monodromyExtend_of_mem_Ico _ _ k ⟨le_rfl, two_pi_pos⟩]
    simp [windowBump, step_of_le hl (show (0 : ℝ) ≤ π / 8 by linarith),
      step_of_le hl' (show (0 : ℝ) ≤ 7 * π / 4 by linarith)]
  have hbR : ∀ u k, R u k 0 = (1 - u) * r k 0 + u * r₁ k ∧ Z u k 0 = (1 - u) * z k 0 + u * z₁ k :=
    fun u k => by constructor <;> simp only [hR, hZ, hΦ0, hm0, hΔr, hΔz] <;> ring
  obtain ⟨K₂, hK₂, hann, hiso₂⟩ := exists_loopPush (π' := π')
    (a := fun u => (1 - u) * a + u * a') (ε := fun u => (1 - u) * ε + u * ε')
    (by fun_prop) (by fun_prop)
    (fun u hu => by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using ha
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) ha.le, mul_pos h0 ha'])
    (fun u hu => add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hε) (mul_nonneg hu.1 hε'))
    (R := R) (Z := Z)
    (fun k => (((hc.contDiff_r k).comp hΦ).comp contDiff_snd).add
      (contDiff_fst.mul ((hwd Δr k).comp contDiff_snd)))
    (fun k => (((hc.contDiff_z k).comp hΦ).comp contDiff_snd).add
      (contDiff_fst.mul ((hwd Δz k).comp contDiff_snd)))
    hloop (fun u hu k => by rw [(hbR u k).1, (hbR u k).2]; exact hbase u hu k) hf (K := K₁)
    (by simpa [IsLoopPush, hR, hZ] using hK₁)
  refine ⟨R 1, Z 1, K₂, hloop 1 (right_mem_Icc.2 zero_le_one), fun k => ?_,
    by simpa using hK₂, hann, hiso₁.trans hiso₂⟩
  obtain ⟨h1, h2⟩ := hbR 1 k
  exact ⟨by simpa using h1, by simpa using h2⟩

end FloerLinks.GrigsbyNi.Braiding

end

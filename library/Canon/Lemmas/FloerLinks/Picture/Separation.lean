/-
Uniform constants for plane curves whose only singularities are transversal double points.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.DoublePoints
import Canon.Lemmas.Knot.NearPath
import Canon.Lemmas.FloerLinks.Picture.Sampling
import Mathlib.Analysis.Real.Cardinality

/-!
# The double parameters of curves in general position

For finitely many closed plane curves with transversal double points and no triple points, the
double parameters are finite in number modulo the period, their velocities are uniformly
independent, and two points of the curves that are close come from close parameters or from
parameters close to those of one double point.

## Main definitions and results

* `FloerLinks.Picture.IsDoublePair f i j s t`: two parameters with one image.
* `FloerLinks.Picture.IsGeneric f`: only transversal double points.
* `FloerLinks.Picture.Bounds f`: the uniform constants; `exists_bounds`: they exist.
* `FloerLinks.Picture.exists_close_imp`: close points have close or double parameters.
* `FloerLinks.Picture.IsDoublePair.near`: what is near a double point.
* `FloerLinks.Picture.exists_shift`: a shift keeps double parameters off the nodes.
-/

open Set Topology

open Diagram (SameParam)

namespace FloerLinks.Picture

variable {n : ℕ}

/-- The parameters `(i, s)` and `(j, t)` are different points of the circles with one image. -/
def IsDoublePair (f : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (i j : Fin n) (s t : ℝ) : Prop :=
  f i s = f j t ∧ ¬ SameParam i j s t

/-- The curves are smooth immersed closed curves whose only singularities are transversal double
points. -/
structure IsGeneric (f : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  contDiff : ∀ i, ContDiff ℝ 1 (f i)
  periodic : ∀ i, Function.Periodic (f i) (2 * Real.pi)
  deriv_ne : ∀ i t, deriv (f i) t ≠ 0
  transversal : ∀ i j s t, IsDoublePair f i j s t →
    LinearIndependent ℝ ![deriv (f i) s, deriv (f j) t]
  no_triple : ∀ i j k s t u, f i s = f j t → f j t = f k u →
    SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u

variable {f : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- A double pair may be read in the other order. -/
theorem IsDoublePair.symm {i j : Fin n} {s t : ℝ} (h : IsDoublePair f i j s t) :
    IsDoublePair f j i t s :=
  ⟨h.1.symm, fun ⟨e, k, hk⟩ => h.2 ⟨e.symm, -k, by push_cast; linarith⟩⟩

/-- Whole periods may be added to both parameters of a double pair. -/
theorem IsDoublePair.add_periods (hf : IsGeneric f) {i j : Fin n} {s t : ℝ}
    (h : IsDoublePair f i j s t) (k l : ℤ) :
    IsDoublePair f i j (s + k * (2 * Real.pi)) (t + l * (2 * Real.pi)) :=
  ⟨((hf.periodic i).int_mul k s).trans (h.1.trans ((hf.periodic j).int_mul l t).symm),
    fun ⟨e, z, hz⟩ => h.2 ⟨e, z - k + l, by push_cast; linarith⟩⟩

/-- The second parameter of a double pair is fixed by the first, up to periods. -/
theorem IsGeneric.partner_unique (hf : IsGeneric f) {i j j' : Fin n} {s t t' : ℝ}
    (h : IsDoublePair f i j s t) (h' : IsDoublePair f i j' s t') : SameParam j j' t t' := by
  rcases hf.no_triple j i j' t s t' h.1.symm h'.1 with h₁ | h₁ | h₁
  · exact absurd h₁ h.symm.2
  · exact absurd h₁ h'.2
  · exact h₁

/-- The parameters at which the curves have double points, in `[0, 2π]`. -/
theorem finite_doubleParams (hf : IsGeneric f) :
    {s : ℝ | s ∈ Icc 0 (2 * Real.pi) ∧ ∃ i j t, IsDoublePair f i j s t}.Finite := by
  have hK : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hfin : ∀ ij : Fin n × Fin n, (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi) ∩
      {z : ℝ × ℝ | IsDoublePair f ij.1 ij.2 z.1 z.2}).Finite := by
    intro ij
    choose U hU hUs using fun z => Diagram.exists_nhds_subsingleton_doubleParams hf.contDiff
      hf.periodic hf.deriv_ne (fun i j s t h h' => hf.transversal i j s t ⟨h, h'⟩) ij.1 ij.2 z
    obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U (fun z _ => hU z)
    refine (t.finite_toSet.biUnion fun z _ => (hUs z).finite).subset ?_
    rintro z ⟨hzK, hzA⟩
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hzK)
    exact mem_iUnion₂.2 ⟨w, hw, hzw, hzA⟩
  refine (finite_iUnion fun ij => (hfin ij).image Prod.fst).subset ?_
  rintro s ⟨hs, i, j, t, h⟩
  have ht := toIcoMod_mem_Ico Real.two_pi_pos 0 t
  rw [zero_add] at ht
  refine mem_iUnion.2 ⟨(i, j), (s, toIcoMod Real.two_pi_pos 0 t),
    ⟨⟨hs, ht.1, ht.2.le⟩, ?_⟩, rfl⟩
  have e : toIcoMod Real.two_pi_pos 0 t =
      t + ((-toIcoDiv Real.two_pi_pos 0 t : ℤ) : ℝ) * (2 * Real.pi) := by
    have := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 t
    rw [zsmul_eq_mul] at this
    push_cast
    linarith
  show IsDoublePair f i j s (toIcoMod Real.two_pi_pos 0 t)
  simpa [e] using h.add_periods hf 0 (-toIcoDiv Real.two_pi_pos 0 t)

/-- Two independent vectors bound the coefficients of their combinations. -/
theorem exists_frame {a b : EuclideanSpace ℝ (Fin 2)} (h : LinearIndependent ℝ ![a, b]) :
    ∃ m, 0 < m ∧ ∀ σ τ : ℝ, m * (|σ| + |τ|) ≤ ‖σ • a + τ • b‖ := by
  let T : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.toSpanSingleton ℝ _ a).coprod (LinearMap.toSpanSingleton ℝ _ b)
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨σ, τ⟩ hz
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h σ τ (by simpa [T] using hz)
    simp [h1, h2]
  obtain ⟨K, hK0, hK⟩ := T.exists_antilipschitzWith hker
  refine ⟨1 / (2 * K), by positivity, fun σ τ => ?_⟩
  have h1 := hK.le_mul_dist (σ, τ) 0
  simp only [dist_zero_right, map_zero, Prod.norm_def, Real.norm_eq_abs, T, LinearMap.coprod_apply,
    LinearMap.toSpanSingleton_apply] at h1
  have h2 := le_max_left |σ| |τ|
  have h3 := le_max_right |σ| |τ|
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  linarith

/-- The uniform constants of curves in general position: a lower bound `m` of the speeds and of
the frames at the double points, an upper bound `M` of the speeds, and the least gap `δ` between
two double parameters. -/
structure Bounds (f : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (m M δ : ℝ) : Prop where
  pos : 0 < m
  gap_pos : 0 < δ
  speed : ∀ i t, m ≤ ‖deriv (f i) t‖ ∧ ‖deriv (f i) t‖ ≤ M
  frame : ∀ i j s t, IsDoublePair f i j s t →
    ∀ σ τ : ℝ, m * (|σ| + |τ|) ≤ ‖σ • deriv (f i) s + τ • deriv (f j) t‖
  gap : ∀ i j s t i' j' s' t', IsDoublePair f i j s t → IsDoublePair f i' j' s' t' →
    |s - s'| < δ → s = s'

/-- The constants exist. -/
theorem exists_bounds (hf : IsGeneric f) : ∃ m M δ, Bounds f m M δ := by
  set S := {s : ℝ | s ∈ Icc 0 (2 * Real.pi) ∧ ∃ i j t, IsDoublePair f i j s t} with hS
  have hSf : S.Finite := finite_doubleParams hf
  have : Finite S := hSf
  -- the speeds
  have hcd : ∀ i, Continuous (deriv (f i)) := fun i => (hf.contDiff i).continuous_deriv le_rfl
  have hpd : ∀ i, Function.Periodic (deriv (f i)) (2 * Real.pi) := fun i =>
    periodic_deriv (hf.periodic i)
  choose x₀ hx₀ hmin using fun i => isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 Real.two_pi_pos.le) (hcd i).norm.continuousOn
  choose x₁ hx₁ hmax using fun i => isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 Real.two_pi_pos.le) (hcd i).norm.continuousOn
  -- the frames
  have hframe : ∀ p : (Fin n × Fin n) × S × S, ∃ m, 0 < m ∧
      (IsDoublePair f p.1.1 p.1.2 p.2.1 p.2.2 → ∀ σ τ : ℝ, m * (|σ| + |τ|) ≤
        ‖σ • deriv (f p.1.1) p.2.1 + τ • deriv (f p.1.2) p.2.2‖) := by
    intro p
    by_cases h : IsDoublePair f p.1.1 p.1.2 p.2.1 p.2.2
    · obtain ⟨m, hm, H⟩ := exists_frame (hf.transversal _ _ _ _ h)
      exact ⟨m, hm, fun _ => H⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose mf hmf Hmf using hframe
  obtain ⟨m₁, hm₁, hm₁le⟩ := Knot.exists_pos_forall_le_of_finite mf hmf
  obtain ⟨m₂, hm₂, hm₂le⟩ := Knot.exists_pos_forall_le_of_finite (fun i => ‖deriv (f i) (x₀ i)‖)
    fun i => norm_pos_iff.2 (hf.deriv_ne i _)
  -- the gaps
  have hgap : ∀ p : S × S × Fin 3, ∃ d, 0 < d ∧
      ∀ z : ℝ, z = (p.2.2 : ℕ) - (1 : ℝ) → (p.1 : ℝ) - p.2.1 - z * (2 * Real.pi) ≠ 0 →
        d ≤ |(p.1 : ℝ) - p.2.1 - z * (2 * Real.pi)| := by
    intro p
    by_cases h : (p.1 : ℝ) - p.2.1 - (((p.2.2 : ℕ) : ℝ) - 1) * (2 * Real.pi) = 0
    · exact ⟨1, one_pos, fun z hz h' => absurd (hz ▸ h) h'⟩
    · exact ⟨_, abs_pos.2 h, fun z hz _ => by rw [hz]⟩
  choose df hdf Hdf using hgap
  obtain ⟨d, hd, hdle⟩ := Knot.exists_pos_forall_le_of_finite df hdf
  have hred : ∀ {i j : Fin n} {s t : ℝ}, IsDoublePair f i j s t →
      ∃ k l : ℤ, s + k * (2 * Real.pi) ∈ S ∧ t + l * (2 * Real.pi) ∈ S ∧
        IsDoublePair f i j (s + k * (2 * Real.pi)) (t + l * (2 * Real.pi)) := by
    intro i j s t h
    have hr : ∀ x : ℝ, x + ((-toIcoDiv Real.two_pi_pos 0 x : ℤ) : ℝ) * (2 * Real.pi) ∈
        Icc (0 : ℝ) (2 * Real.pi) := by
      intro x
      have h1 := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 x
      have h2 := toIcoMod_mem_Ico Real.two_pi_pos 0 x
      rw [← h1, zsmul_eq_mul, zero_add] at h2
      push_cast
      constructor <;> linarith [h2.1, h2.2]
    have h' := h.add_periods hf (-toIcoDiv Real.two_pi_pos 0 s) (-toIcoDiv Real.two_pi_pos 0 t)
    exact ⟨_, _, ⟨hr s, _, _, _, h'⟩, ⟨hr t, _, _, _, h'.symm⟩, h'⟩
  refine ⟨min m₁ m₂, ∑ i, ‖deriv (f i) (x₁ i)‖, min d Real.pi, lt_min hm₁ hm₂,
    lt_min hd Real.pi_pos, fun i t => ?_, fun i j s t h σ τ => ?_, ?_⟩
  · have hr := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    rw [zero_add] at hr
    rw [← Knot.periodic_toIcoMod (hpd i) t]
    exact ⟨(min_le_right _ _).trans ((hm₂le i).trans (hmin i ⟨hr.1, hr.2.le⟩)),
      le_trans (hmax i ⟨hr.1, hr.2.le⟩) (Finset.single_le_sum
        (f := fun i => ‖deriv (f i) (x₁ i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))⟩
  · obtain ⟨k, l, hk, hl, h'⟩ := hred h
    have H := Hmf ((i, j), ⟨_, hk⟩, ⟨_, hl⟩) h' σ τ
    simp only [(hpd i).int_mul k s, (hpd j).int_mul l t] at H
    exact le_trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hm₁le _))
      (by positivity)) H
  · intro i j s t i' j' s' t' h h' hlt
    obtain ⟨k, -, hk, -, -⟩ := hred h
    obtain ⟨k', -, hk', -, -⟩ := hred h'
    by_contra hne
    set a := s + k * (2 * Real.pi) with ha
    set b := s' + k' * (2 * Real.pi) with hb
    have hz : s - s' = a - b - ((k - k' : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith
    have hlt' := lt_of_lt_of_le hlt (min_le_right d Real.pi)
    rw [hz, abs_lt] at hlt'
    have hπ := Real.pi_pos
    have h1 : k - k' ≤ 1 := by
      by_contra hcon
      have : (2 : ℝ) ≤ ((k - k' : ℤ) : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ k - k')
      nlinarith [hk.1.1, hk.1.2, hk'.1.1, hk'.1.2]
    have h2 : -1 ≤ k - k' := by
      by_contra hcon
      have : ((k - k' : ℤ) : ℝ) ≤ -2 := by exact_mod_cast (by omega : k - k' ≤ -2)
      nlinarith [hk.1.1, hk.1.2, hk'.1.1, hk'.1.2]
    obtain ⟨q, hq⟩ : ∃ q : Fin 3, ((q : ℕ) : ℤ) = k - k' + 1 :=
      ⟨⟨(k - k' + 1).toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    have hq' : ((k - k' : ℤ) : ℝ) = ((q : ℕ) : ℝ) - 1 := by
      have : ((q : ℕ) : ℝ) = ((k - k' + 1 : ℤ) : ℝ) := by exact_mod_cast hq
      push_cast at this ⊢
      exact eq_sub_iff_add_eq.2 this.symm
    have := Hdf (⟨a, hk⟩, ⟨b, hk'⟩, q) _ hq' (hz ▸ sub_ne_zero.2 hne)
    rw [← hz] at this
    linarith [hdle (⟨a, hk⟩, ⟨b, hk'⟩, q), min_le_left d Real.pi]

/-- Close points of the curves have close parameters, or lie near one double point. -/
theorem exists_close_imp (hf : IsGeneric f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c, 0 < c ∧ ∀ i j s t, ‖f i s - f j t‖ < c →
      (i = j ∧ ∃ k : ℤ, |s - t - k * (2 * Real.pi)| < ρ) ∨
        ∃ s₀ t₀, IsDoublePair f i j s₀ t₀ ∧ |s - s₀| < ρ ∧ |t - t₀| < ρ := by
  have key : ∀ ij : Fin n × Fin n, ∃ c, 0 < c ∧
      ∀ z ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
        ‖f ij.1 z.1 - f ij.2 z.2‖ < c →
          (ij.1 = ij.2 ∧ ∃ k : ℤ, |z.1 - z.2 - k * (2 * Real.pi)| < ρ) ∨
            ∃ s₀ t₀, IsDoublePair f ij.1 ij.2 s₀ t₀ ∧ |z.1 - s₀| < ρ ∧ |z.2 - t₀| < ρ := by
    rintro ⟨i, j⟩
    let U : Set (ℝ × ℝ) := {z | (i = j ∧ ∃ k : ℤ, |z.1 - z.2 - k * (2 * Real.pi)| < ρ) ∨
      ∃ s₀ t₀, IsDoublePair f i j s₀ t₀ ∧ |z.1 - s₀| < ρ ∧ |z.2 - t₀| < ρ}
    have hU : IsOpen U := by
      have e : U = (⋃ (_ : i = j), ⋃ k : ℤ, {z : ℝ × ℝ | |z.1 - z.2 - k * (2 * Real.pi)| < ρ}) ∪
          ⋃ (s₀ : ℝ), ⋃ (t₀ : ℝ), ⋃ (_ : IsDoublePair f i j s₀ t₀),
            ({z : ℝ × ℝ | |z.1 - s₀| < ρ} ∩ {z : ℝ × ℝ | |z.2 - t₀| < ρ}) := by
        ext z
        simp only [U, mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, exists_prop]
      rw [e]
      exact (isOpen_iUnion fun _ => isOpen_iUnion fun k =>
        isOpen_lt (by fun_prop) continuous_const).union
          (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
            (isOpen_lt (by fun_prop) continuous_const).inter
              (isOpen_lt (by fun_prop) continuous_const))
    have hK : IsCompact ((Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) \ U) :=
      (isCompact_Icc.prod isCompact_Icc).diff hU
    have hd : Continuous fun z : ℝ × ℝ => ‖f i z.1 - f j z.2‖ :=
      (((hf.contDiff i).continuous.comp continuous_fst).sub
        ((hf.contDiff j).continuous.comp continuous_snd)).norm
    have hpos : ∀ z ∈ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) \ U,
        0 < ‖f i z.1 - f j z.2‖ := by
      intro z hz
      refine norm_pos_iff.2 (sub_ne_zero.2 fun heq => hz.2 ?_)
      by_cases hs : SameParam i j z.1 z.2
      · obtain ⟨hij, k, hk⟩ := hs
        exact Or.inl ⟨hij, k, by rw [hk, sub_self, abs_zero]; exact hρ⟩
      · exact Or.inr ⟨z.1, z.2, ⟨heq, hs⟩, by simpa using hρ, by simpa using hρ⟩
    obtain ⟨c, hc, hle⟩ := hK.exists_forall_le' hd.continuousOn hpos
    exact ⟨c, hc, fun z hz hlt => not_not.1 fun hnot =>
      absurd hlt (not_lt.2 (hle z ⟨hz, hnot⟩))⟩
  choose cf hcf Hcf using key
  obtain ⟨c, hc, hcle⟩ := Knot.exists_pos_forall_le_of_finite cf hcf
  refine ⟨c, hc, fun i j s t hlt => ?_⟩
  have hs := toIcoMod_mem_Ico Real.two_pi_pos 0 s
  have ht := toIcoMod_mem_Ico Real.two_pi_pos 0 t
  rw [zero_add] at hs ht
  rw [← Knot.periodic_toIcoMod (hf.periodic i) s,
    ← Knot.periodic_toIcoMod (hf.periodic j) t] at hlt
  have es := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 s
  have et := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 t
  rw [zsmul_eq_mul] at es et
  rcases Hcf (i, j) (toIcoMod Real.two_pi_pos 0 s, toIcoMod Real.two_pi_pos 0 t)
    ⟨⟨hs.1, hs.2.le⟩, ht.1, ht.2.le⟩ (hlt.trans_le (hcle (i, j))) with
    ⟨hij, k, hk⟩ | ⟨s₀, t₀, h₀, hs₀, ht₀⟩
  · refine Or.inl ⟨hij, toIcoDiv Real.two_pi_pos 0 s - toIcoDiv Real.two_pi_pos 0 t + k, ?_⟩
    simp only at hk
    rw [← es, ← et] at hk
    push_cast
    convert hk using 2
    ring
  · refine Or.inr ⟨_, _, h₀.add_periods hf (toIcoDiv Real.two_pi_pos 0 s)
      (toIcoDiv Real.two_pi_pos 0 t), ?_, ?_⟩
    · simp only at hs₀
      rw [← es] at hs₀
      convert hs₀ using 2
      ring
    · simp only at ht₀
      rw [← et] at ht₀
      convert ht₀ using 2
      ring

/-- A point close to a double point has a parameter close to one of its two parameters. -/
theorem IsDoublePair.near (hf : IsGeneric f) {m M δ ρ c : ℝ} (hb : Bounds f m M δ) (hρ : ρ ≤ δ)
    (hc : ∀ i j s t, ‖f i s - f j t‖ < c →
      (i = j ∧ ∃ k : ℤ, |s - t - k * (2 * Real.pi)| < ρ) ∨
        ∃ s₀ t₀, IsDoublePair f i j s₀ t₀ ∧ |s - s₀| < ρ ∧ |t - t₀| < ρ)
    {i j l : Fin n} {s₀ t₀ φ : ℝ} (h : IsDoublePair f i j s₀ t₀)
    (hφ : ‖f i s₀ - f l φ‖ < c) :
    (l = i ∧ ∃ z : ℤ, |φ + z * (2 * Real.pi) - s₀| < ρ) ∨
      (l = j ∧ ∃ z : ℤ, |φ + z * (2 * Real.pi) - t₀| < ρ) := by
  rcases hc i l s₀ φ hφ with ⟨e, z, hz⟩ | ⟨s₁, t₁, h₁, hs₁, ht₁⟩
  · refine Or.inl ⟨e.symm, z, ?_⟩
    rw [abs_sub_comm]
    convert hz using 2
    ring
  · obtain rfl := hb.gap i j s₀ t₀ i l s₁ t₁ h h₁ (hs₁.trans_le hρ)
    obtain ⟨e, z, hz⟩ := hf.partner_unique h h₁
    exact Or.inr ⟨e.symm, z, by rwa [show φ + z * (2 * Real.pi) - t₀ = φ - t₁ by linarith]⟩

/-- The parameters of double points are countable. -/
theorem countable_doubleParams (hf : IsGeneric f) :
    {s : ℝ | ∃ i j t, IsDoublePair f i j s t}.Countable := by
  refine (countable_iUnion fun z : ℤ =>
    ((finite_doubleParams hf).image (· + z * (2 * Real.pi))).countable).mono ?_
  rintro s ⟨i, j, t, h⟩
  have h1 := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 s
  have h2 := toIcoMod_mem_Ico Real.two_pi_pos 0 s
  rw [zero_add] at h2
  rw [zsmul_eq_mul] at h1
  refine mem_iUnion.2 ⟨toIcoDiv Real.two_pi_pos 0 s, toIcoMod Real.two_pi_pos 0 s,
    ⟨⟨h2.1, h2.2.le⟩, i, j, t, ?_⟩, by simp only; linarith⟩
  simpa [← h1, sub_eq_add_neg] using h.add_periods hf (-toIcoDiv Real.two_pi_pos 0 s) 0

/-- A shift keeps countably many parameters off the nodes of all polygons. -/
theorem exists_shift {D : Set ℝ} (hD : D.Countable) :
    ∃ c : ℝ, ∀ x ∈ D, ∀ (N : ℕ) (z : ℤ), x - c ≠ Diagram.polygonAngle N z := by
  have hC : (⋃ (N : ℕ) (z : ℤ), (fun x => x - Diagram.polygonAngle N z) '' D).Countable :=
    countable_iUnion fun _ => countable_iUnion fun _ => hD.image _
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ⋃ (N : ℕ) (z : ℤ), (fun x => x - Diagram.polygonAngle N z) '' D := by
    by_contra hcon
    push Not at hcon
    exact Cardinal.not_countable_real (hC.mono fun x _ => hcon x)
  exact ⟨c, fun x hx N z e => hc (mem_iUnion₂.2 ⟨N, z, x, hx, by simp only; linarith⟩)⟩

/-- Moving the origins of the parameters together keeps the general position. -/
theorem IsGeneric.comp_add (hf : IsGeneric f) (c : ℝ) :
    IsGeneric fun i t => f i (t + c) := by
  have hsame : ∀ {i j : Fin n} {s t : ℝ}, SameParam i j (s + c) (t + c) ↔ SameParam i j s t := by
    intro i j s t
    simp only [SameParam, add_sub_add_right_eq_sub]
  have hd : ∀ i t, deriv (fun x => f i (x + c)) t = deriv (f i) (t + c) := fun i t =>
    deriv_comp_add_const (f i) c t
  refine ⟨fun i => (hf.contDiff i).comp (contDiff_id.add contDiff_const), fun i t => ?_,
    fun i t => by rw [hd]; exact hf.deriv_ne i _, fun i j s t h => ?_, fun i j k s t u h h' => ?_⟩
  · show f i (t + 2 * Real.pi + c) = f i (t + c)
    rw [add_right_comm]
    exact hf.periodic i _
  · rw [hd, hd]
    exact hf.transversal i j _ _ ⟨h.1, fun e => h.2 (hsame.1 e)⟩
  · simp only [← hsame (s := s) (t := t), ← hsame (s := t) (t := u), ← hsame (s := s) (t := u)]
    exact hf.no_triple i j k _ _ _ h h'

end FloerLinks.Picture

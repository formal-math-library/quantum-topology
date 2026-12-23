/-
The ends of a one-manifold of discs as a system of half lines.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignedEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SplicedDiscs

/-!
# The ends of a one-manifold of discs

A one-manifold of discs that is not invariant under translations has ends where one of two
consecutive discs moves off, before or after the other one, and ends at the discs of its boundary.
Different ends have disjoint neighbourhoods: a disc together with the time of the strip is near a
broken pair in which the disc that stays carries the time.  So the ends are a system of half lines.

## Main definitions

* `SeidelSmith.timedCurve`: the curve of a disc with a function of the time.

## Main results

* `SeidelSmith.eventually_disjoint_laterDiscs`, `SeidelSmith.eventually_disjoint_earlierDiscs`,
  `SeidelSmith.eventually_disjoint_laterDiscs_earlierDiscs`,
  `SeidelSmith.eventually_disjoint_nearDiscs`: the neighbourhoods are disjoint.
* `SeidelSmith.exists_isEndSystem_of_discs`: the half lines.
-/

open Set Filter Metric Topology
open FloerAnalysis.GLUB (stripCurve splice HasLimits IsNearBroken IsSplicedAt IsOrientingFamily
  IsDirectedAt IsEndSystem)
open HeegaardFloer (IsWhitneyDisk IsTranslate)

noncomputable section

namespace SeidelSmith

variable {X E : Type*} [TopologicalSpace X] [MetricSpace E] {e : X → E}
  {S : Set C(closedBall (0 : ℂ) 1, X)} {u v u' v' w w' : C(closedBall (0 : ℂ) 1, X)}

/-- The curve of a disc together with a function of the time. -/
def timedCurve (e : X → E) (φ : ℝ → ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    Icc (0 : ℝ) 1 → ℝ → E × ℝ :=
  fun s t => (stripCurve e u s t, φ t)

/-- The arctangent of late times. -/
theorem exists_forall_arctan_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ t, R ≤ t → |Real.pi / 2 - Real.arctan t| ≤ ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds) ε hε)
  exact ⟨R, fun t ht => by simpa [Real.dist_eq, abs_sub_comm] using (hR t ht).le⟩

/-- A disc that stays is, with its time, not at its end. -/
theorem timedCurve_arctan_ne {E : Type*} {e : X → E} (p : E) :
    timedCurve e Real.arctan u 0 0 ≠ (p, -(Real.pi / 2)) ∧
      timedCurve e Real.arctan u 0 0 ≠ (p, Real.pi / 2) :=
  ⟨fun h => (Real.neg_pi_div_two_lt_arctan 0).ne' (congrArg Prod.snd h),
    fun h => (Real.arctan_lt_pi_div_two 0).ne (congrArg Prod.snd h)⟩

/-- A disc that moves off and is not constant leaves its end. -/
theorem exists_timedCurve_const_ne [T2Space X] {E : Type*} {e : X → E} (hinj : Function.Injective e)
    (hne : ∃ p q, u p ≠ u q) (c : ℝ) (x : X) :
    ∃ s t, timedCurve e (fun _ => c) u s t ≠ (e x, c) :=
  (FloerAnalysis.GLUB.exists_stripCurve_ne hinj hne x).imp fun _ => Exists.imp fun _ h h' =>
    h (congrArg Prod.fst h')

/-- The discs near `u` and a late disc `v`, with their times, are near a broken pair. -/
theorem eventually_isNearBroken_laterDiscs {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ w ∈ laterDiscs e S u v ε', IsNearBroken (timedCurve e Real.arctan u)
      (timedCurve e (fun _ => Real.pi / 2) v) ε (timedCurve e Real.arctan w.1) := by
  obtain ⟨R, hR⟩ := exists_forall_arctan_sub_le (half_pos hε)
  have hG : 0 < 2 * |R| + ε⁻¹ + 1 := by positivity
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (half_pos hε)), eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (inv_pos.2 hG))] with ε' h0 h1 h2
  rintro w ⟨b, δ, hδ, hb, hd⟩
  have hb' := ((lt_inv_comm₀ h0 hG).1 h2).trans hb
  have hRa := le_abs_self R
  have hR0 := abs_nonneg R
  have hε' := inv_pos.2 hε
  refine ⟨0, b, ε / 2, half_lt_self hε, by linarith, fun s t => ?_⟩
  have h := hd s t
  simp only [splice, timedCurve] at h ⊢
  split_ifs at h ⊢ with ht
  · rw [Prod.dist_eq, sub_zero, dist_self, max_eq_left dist_nonneg]
    rw [sub_zero] at h
    linarith
  · rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm]
    exact max_le (by linarith) (hR t (by linarith))

/-- The discs near an early disc `u` and `v`, with their times, are near a broken pair. -/
theorem eventually_isNearBroken_earlierDiscs {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ w ∈ earlierDiscs e S u v ε',
      IsNearBroken (timedCurve e (fun _ => -(Real.pi / 2)) u) (timedCurve e Real.arctan v) ε
        (timedCurve e Real.arctan w.1) := by
  obtain ⟨R, hR⟩ := exists_forall_arctan_sub_le (half_pos hε)
  have hG : 0 < 2 * |R| + ε⁻¹ + 1 := by positivity
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (half_pos hε)), eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (inv_pos.2 hG))] with ε' h0 h1 h2
  rintro w ⟨b, δ, hδ, hb, hd⟩
  have hb' := ((lt_inv_comm₀ h0 hG).1 h2).trans hb
  have hRa := le_abs_self R
  have hR0 := abs_nonneg R
  have hε' := inv_pos.2 hε
  refine ⟨-b, 0, ε / 2, half_lt_self hε, by linarith, fun s t => ?_⟩
  have h := hd s t
  simp only [splice, timedCurve] at h ⊢
  split_ifs at h ⊢ with ht
  · have h3 := hR (-t) (by linarith)
    rw [Real.arctan_neg, sub_neg_eq_add, add_comm, ← sub_neg_eq_add] at h3
    rw [Prod.dist_eq, Real.dist_eq]
    exact max_le (by linarith) h3
  · rw [Prod.dist_eq, sub_zero, dist_self, max_eq_left dist_nonneg]
    rw [sub_zero] at h
    linarith

/-- Sets of discs near disjoint broken pairs are disjoint. -/
theorem eventually_disjoint_of_isNearBroken {N N' : ℝ → Set S}
    {f₁ f₂ f₁' f₂' : Icc (0 : ℝ) 1 → ℝ → E × ℝ}
    (h : ∀ ε > 0, ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ w ∈ N ε',
      IsNearBroken f₁ f₂ ε (timedCurve e Real.arctan w.1))
    (h' : ∀ ε > 0, ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ w ∈ N' ε',
      IsNearBroken f₁' f₂' ε (timedCurve e Real.arctan w.1))
    (hno : ∃ ε > 0, ∀ ε', 0 < ε' → ε' ≤ ε → ∀ u : Icc (0 : ℝ) 1 → ℝ → E × ℝ,
      ¬(IsNearBroken f₁ f₂ ε' u ∧ IsNearBroken f₁' f₂' ε' u)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (N ε) (N' ε) := by
  obtain ⟨ε, hε, hno⟩ := hno
  filter_upwards [h ε hε, h' ε hε] with ε' h₁ h₂
  exact disjoint_left.2 fun w hw hw' => hno ε hε le_rfl _ ⟨h₁ w hw, h₂ w hw'⟩

/-- Discs near a broken pair are not near a disc. -/
theorem eventually_disjoint_nearDiscs_of_isNearBroken {N : ℝ → Set S}
    {f₁ f₂ : Icc (0 : ℝ) 1 → ℝ → E × ℝ} {x z : E × ℝ}
    (h : ∀ ε > 0, ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ w ∈ N ε',
      IsNearBroken f₁ f₂ ε (timedCurve e Real.arctan w.1))
    (hw : HasLimits (timedCurve e Real.arctan w) x z) (h₁ : ∃ s t, f₁ s t ≠ x)
    (h₂ : ∃ s t, f₂ s t ≠ z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (nearDiscs e S w ε) (N ε) := by
  by_contra hno
  obtain ⟨s₁, t₁, h₁⟩ := h₁
  obtain ⟨s₂, t₂, h₂⟩ := h₂
  have hm := lt_min (dist_pos.2 h₁) (dist_pos.2 h₂)
  set m := min (dist (f₁ s₁ t₁) x) (dist (f₂ s₂ t₂) z)
  have hex : ∀ n : ℕ, ∃ (v : S) (a b : ℝ), (∀ s t, dist (timedCurve e Real.arctan v.1 s t)
      (timedCurve e Real.arctan w s t) ≤ 1 / ((n : ℝ) + 1)) ∧ (n : ℝ) + 1 < b - a ∧
        ∀ s t, dist (timedCurve e Real.arctan v.1 s t) (splice f₁ f₂ a b s t) ≤ m / 2 := fun n => by
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨ε, hε, hlt, hN⟩ := ((not_eventually.1 hno).and_eventually
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hn)).and
        (h (min (m / 2) (1 / ((n : ℝ) + 1))) (by positivity)))).exists
    obtain ⟨v, ⟨δ, hδ, hd⟩, hv⟩ := not_disjoint_iff.1 hε
    obtain ⟨a, b, δ', hδ', hab, hd'⟩ := hN v hv
    refine ⟨v, a, b, fun s t => ?_, ?_, fun s t => (hd' s t).trans
      (hδ'.le.trans (min_le_left _ _))⟩
    · simp only [timedCurve, Prod.dist_eq, dist_self]
      exact max_le ((hd s t).trans (hδ.trans hlt).le) hn.le
    · refine lt_of_le_of_lt ?_ hab
      rw [le_inv_comm₀ (by positivity) (by positivity), ← one_div]
      exact min_le_right _ _
  choose v a b hnear hab hd using hex
  refine FloerAnalysis.GLUB.not_tendstoUniformly_splice (u := fun n => timedCurve e Real.arctan
    (v n).1) (ε := m / 2) (a := a) (b := b) hw
    ⟨s₁, t₁, (half_lt_self hm).trans_le (min_le_left _ _)⟩
    ⟨s₂, t₂, (half_lt_self hm).trans_le (min_le_right _ _)⟩
    (tendsto_atTop_mono (fun n => (hab n).le) (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds)) (.of_forall hd) fun η hη => ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hη] with n hn s t
  exact (hnear n s t).trans_lt hn

section Whitney

variable {Tα Tβ : Set X} {x y y' z : X} (he : Continuous e)
include he

/-- The curve of a disc that stays, with its time. -/
theorem hasLimits_timedCurve (hu : IsWhitneyDisk Tα Tβ x y u) :
    HasLimits (timedCurve e Real.arctan u) (e x, -(Real.pi / 2)) (e y, Real.pi / 2) :=
  FloerAnalysis.Continuation.hasLimits_prodMk (FloerAnalysis.GLUB.hasLimits_stripCurve he hu)
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

/-- The curve of a disc that moves off, with the limit of the times. -/
theorem hasLimits_timedCurve_const (hu : IsWhitneyDisk Tα Tβ x y u) (c : ℝ) :
    HasLimits (timedCurve e (fun _ => c) u) (e x, c) (e y, c) :=
  FloerAnalysis.Continuation.hasLimits_prodMk (FloerAnalysis.GLUB.hasLimits_stripCurve he hu)
    tendsto_const_nhds tendsto_const_nhds

/-- The curve of a disc with a continuous function of the time is continuous. -/
theorem continuous_timedCurve {φ : ℝ → ℝ} (hφ : Continuous φ) (u : C(closedBall (0 : ℂ) 1, X))
    (s : Icc (0 : ℝ) 1) : Continuous (timedCurve e φ u s) :=
  (FloerAnalysis.GLUB.continuous_stripCurve_apply he u s).prodMk hφ

variable [T2Space X] (hinj : Function.Injective e)
include hinj

/-- **Two ends with a late disc** that are not equal are disjoint. -/
theorem eventually_disjoint_laterDiscs (hu : IsWhitneyDisk Tα Tβ x y u)
    (hv : IsWhitneyDisk Tα Tβ y z v) (hu' : IsWhitneyDisk Tα Tβ x y' u')
    (hv' : IsWhitneyDisk Tα Tβ y' z v') (hne : ∃ p q, v p ≠ v q) (hne' : ∃ p q, v' p ≠ v' q)
    (hd : ¬(u = u' ∧ IsTranslate v' v)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (laterDiscs e S u v ε) (laterDiscs e S u' v' ε) := by
  refine eventually_disjoint_of_isNearBroken (fun _ => eventually_isNearBroken_laterDiscs)
    (fun _ => eventually_isNearBroken_laterDiscs)
    (FloerAnalysis.GLUB.exists_forall_not_isNearBroken (hasLimits_timedCurve he hu)
      (hasLimits_timedCurve_const he hv _) (hasLimits_timedCurve he hu')
      (hasLimits_timedCurve_const he hv' _) ⟨0, 0, (timedCurve_arctan_ne _).1⟩
      ⟨0, 0, (timedCurve_arctan_ne _).1⟩ (exists_timedCurve_const_ne hinj hne _ z)
      (exists_timedCurve_const_ne hinj hne' _ z)
      (continuous_timedCurve he Real.continuous_arctan u')
      (continuous_timedCurve he continuous_const v') ?_)
  rintro ⟨⟨τ, h₁⟩, τ', h₂⟩
  have h0 : τ = 0 := by
    have h := Real.arctan_injective (congrArg Prod.snd (h₁ 0 τ))
    simpa using h
  subst h0
  exact hd ⟨FloerAnalysis.GLUB.eq_of_forall_stripPointIn fun s t => hinj
    ((congrArg Prod.fst (h₁ s t)).trans (by rw [sub_zero]; rfl)),
      FloerAnalysis.GLUB.isTranslate_of_stripCurve_eq hinj fun s t => congrArg Prod.fst (h₂ s t)⟩

/-- **Two ends with an early disc** that are not equal are disjoint. -/
theorem eventually_disjoint_earlierDiscs (hu : IsWhitneyDisk Tα Tβ x y u)
    (hv : IsWhitneyDisk Tα Tβ y z v) (hu' : IsWhitneyDisk Tα Tβ x y' u')
    (hv' : IsWhitneyDisk Tα Tβ y' z v') (hne : ∃ p q, u p ≠ u q) (hne' : ∃ p q, u' p ≠ u' q)
    (hd : ¬(IsTranslate u' u ∧ v = v')) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (earlierDiscs e S u v ε) (earlierDiscs e S u' v' ε) := by
  refine eventually_disjoint_of_isNearBroken (fun _ => eventually_isNearBroken_earlierDiscs)
    (fun _ => eventually_isNearBroken_earlierDiscs)
    (FloerAnalysis.GLUB.exists_forall_not_isNearBroken (hasLimits_timedCurve_const he hu _)
      (hasLimits_timedCurve he hv) (hasLimits_timedCurve_const he hu' _)
      (hasLimits_timedCurve he hv') (exists_timedCurve_const_ne hinj hne _ x)
      (exists_timedCurve_const_ne hinj hne' _ x) ⟨0, 0, (timedCurve_arctan_ne _).2⟩
      ⟨0, 0, (timedCurve_arctan_ne _).2⟩ (continuous_timedCurve he continuous_const u')
      (continuous_timedCurve he Real.continuous_arctan v') ?_)
  rintro ⟨⟨τ', h₁⟩, τ, h₂⟩
  have h0 : τ = 0 := by
    have h := Real.arctan_injective (congrArg Prod.snd (h₂ 0 τ))
    simpa using h
  subst h0
  exact hd ⟨FloerAnalysis.GLUB.isTranslate_of_stripCurve_eq hinj fun s t =>
    congrArg Prod.fst (h₁ s t), FloerAnalysis.GLUB.eq_of_forall_stripPointIn fun s t => hinj
      ((congrArg Prod.fst (h₂ s t)).trans (by rw [sub_zero]; rfl))⟩

/-- **An end with a late disc and one with an early disc** are disjoint. -/
theorem eventually_disjoint_laterDiscs_earlierDiscs (hu : IsWhitneyDisk Tα Tβ x y u)
    (hv : IsWhitneyDisk Tα Tβ y z v) (hu' : IsWhitneyDisk Tα Tβ x y' u')
    (hv' : IsWhitneyDisk Tα Tβ y' z v') (hne : ∃ p q, v p ≠ v q) (hne' : ∃ p q, u' p ≠ u' q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (laterDiscs e S u v ε) (earlierDiscs e S u' v' ε) :=
  eventually_disjoint_of_isNearBroken (fun _ => eventually_isNearBroken_laterDiscs)
    (fun _ => eventually_isNearBroken_earlierDiscs)
    (FloerAnalysis.GLUB.exists_forall_not_isNearBroken (hasLimits_timedCurve he hu)
      (hasLimits_timedCurve_const he hv _)
      ((hasLimits_timedCurve_const he hu' _))
      (hasLimits_timedCurve he hv') ⟨0, 0, (timedCurve_arctan_ne _).1⟩
      (exists_timedCurve_const_ne hinj hne' _ x) (exists_timedCurve_const_ne hinj hne _ z)
      ⟨0, 0, (timedCurve_arctan_ne _).2⟩ (continuous_timedCurve he continuous_const u')
      (continuous_timedCurve he Real.continuous_arctan v')
      fun ⟨⟨_, h⟩, _⟩ => (Real.neg_pi_div_two_lt_arctan 0).ne' (congrArg Prod.snd (h 0 0)))

/-- **An end at a disc of the boundary and one with a late disc** are disjoint. -/
theorem eventually_disjoint_nearDiscs_laterDiscs (hw : IsWhitneyDisk Tα Tβ x z w)
    (hne : ∃ p q, v p ≠ v q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (nearDiscs e S w ε) (laterDiscs e S u v ε) :=
  eventually_disjoint_nearDiscs_of_isNearBroken (fun _ => eventually_isNearBroken_laterDiscs)
    (hasLimits_timedCurve he hw) ⟨0, 0, (timedCurve_arctan_ne _).1⟩
    (exists_timedCurve_const_ne hinj hne _ z)

/-- **An end at a disc of the boundary and one with an early disc** are disjoint. -/
theorem eventually_disjoint_nearDiscs_earlierDiscs (hw : IsWhitneyDisk Tα Tβ x z w)
    (hne : ∃ p q, u p ≠ u q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (nearDiscs e S w ε) (earlierDiscs e S u v ε) :=
  eventually_disjoint_nearDiscs_of_isNearBroken (fun _ => eventually_isNearBroken_earlierDiscs)
    (hasLimits_timedCurve he hw) (exists_timedCurve_const_ne hinj hne _ x)
    ⟨0, 0, (timedCurve_arctan_ne _).2⟩

end Whitney

/-- **Two discs of the boundary** have disjoint neighbourhoods. -/
theorem eventually_disjoint_nearDiscs [T2Space X] (hinj : Function.Injective e) (hne : w ≠ w') :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (nearDiscs e S w ε) (nearDiscs e S w' ε) := by
  obtain ⟨s, t, hst⟩ : ∃ s t, stripCurve e w s t ≠ stripCurve e w' s t := by
    by_contra! h
    exact hne (FloerAnalysis.GLUB.eq_of_forall_stripPointIn fun s t => hinj (h s t))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (half_pos (dist_pos.2 hst)))] with ε hε
  refine disjoint_left.2 fun v ⟨δ, hδ, hv⟩ ⟨δ', hδ', hv'⟩ => ?_
  linarith [dist_triangle_left (stripCurve e w s t) (stripCurve e w' s t) (stripCurve e v.1 s t),
    hv s t, hv' s t]

section Ends

variable {Tα Tβ : Set X} {x z : X} {C : Set (Set S × (S → ℝ))} {ι₁ ι₂ ι₃ : Type*} [Finite ι₁]
  [Finite ι₂] [Finite ι₃] {y₁ : ι₁ → X} {y₂ : ι₂ → X} {u₁ v₁ : ι₁ → C(closedBall (0 : ℂ) 1, X)}
  {u₂ v₂ : ι₂ → C(closedBall (0 : ℂ) 1, X)} {w₃ : ι₃ → C(closedBall (0 : ℂ) 1, X)}
  {L₁ : ι₁ → S → ℝ} {L₂ : ι₂ → S → ℝ} {L₃ : ι₃ → S → ℝ} {σ₁ : ι₁ → ℤ} {σ₂ : ι₂ → ℤ} {σ₃ : ι₃ → ℤ}

/-- **The half lines of the ends of a one-manifold of discs**: those with a late disc, those with an
early disc and those at the discs of the boundary. -/
theorem exists_isEndSystem_of_discs [T2Space X] [SecondCountableTopology S]
    (he : Topology.IsEmbedding e)
    (hM : ∀ p : S, ∃ Φ : OpenPartialHomeomorph S ℝ, p ∈ Φ.source) (hC : IsOrientingFamily C)
    -- the ends with a late disc
    (hu₁ : ∀ i, IsWhitneyDisk Tα Tβ x (y₁ i) (u₁ i))
    (hv₁ : ∀ i, IsWhitneyDisk Tα Tβ (y₁ i) z (v₁ i)) (hne₁ : ∀ i, ∃ p q, v₁ i p ≠ v₁ i q)
    (hd₁ : Pairwise fun i j => ¬(u₁ i = u₁ j ∧ IsTranslate (v₁ j) (v₁ i)))
    (h₁ : ∀ i, IsSignedEnd C (laterDiscs e S (u₁ i) (v₁ i)) (L₁ i) (σ₁ i))
    -- the ends with an early disc
    (hu₂ : ∀ i, IsWhitneyDisk Tα Tβ x (y₂ i) (u₂ i))
    (hv₂ : ∀ i, IsWhitneyDisk Tα Tβ (y₂ i) z (v₂ i)) (hne₂ : ∀ i, ∃ p q, u₂ i p ≠ u₂ i q)
    (hd₂ : Pairwise fun i j => ¬(IsTranslate (u₂ j) (u₂ i) ∧ v₂ i = v₂ j))
    (h₂ : ∀ i, IsSignedEnd C (earlierDiscs e S (u₂ i) (v₂ i)) (L₂ i) (σ₂ i))
    -- the discs of the boundary
    (hw₃ : ∀ i, IsWhitneyDisk Tα Tβ x z (w₃ i)) (hd₃ : Function.Injective w₃)
    (h₃ : ∀ i, IsSignedEnd C (nearDiscs e S (w₃ i)) (L₃ i) (σ₃ i))
    -- compactness
    (hseq : ∀ w : ℕ → S, ∃ k : ℕ → ℕ, StrictMono k ∧
      ((∃ p, Tendsto (w ∘ k) atTop (𝓝 p)) ∨
      (∃ i, ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
        IsSplicedAt (stripCurve e (u₁ i)) (stripCurve e (v₁ i)) ε 0 r (stripCurve e (w (k n)).1)) ∨
      (∃ i, ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
        IsSplicedAt (stripCurve e (u₂ i)) (stripCurve e (v₂ i)) ε r 0 (stripCurve e (w (k n)).1)) ∨
      ∃ i, Tendsto (fun n => (w (k n)).1) atTop (𝓝 (w₃ i)))) :
    ∃ l : ι₁ ⊕ ι₂ ⊕ ι₃ → ℝ → S, IsEndSystem l ∧
      (∀ i, ∀ t > 0, IsDirectedAt C (l i) (Sum.elim σ₁ (Sum.elim σ₂ σ₃) i) t) ∧
      (∀ i, ∀ ε > 0, ∀ᶠ t in atTop, l (.inl i) t ∈ laterDiscs e S (u₁ i) (v₁ i) ε) ∧
      (∀ i, ∀ ε > 0, ∀ᶠ t in atTop, l (.inr (.inl i)) t ∈ earlierDiscs e S (u₂ i) (v₂ i) ε) ∧
      ∀ i, ∀ ε > 0, ∀ᶠ t in atTop, l (.inr (.inr i)) t ∈ nearDiscs e S (w₃ i) ε := by
  let N : ι₁ ⊕ ι₂ ⊕ ι₃ → ℝ → Set S := Sum.elim (fun i => laterDiscs e S (u₁ i) (v₁ i))
    (Sum.elim (fun i => earlierDiscs e S (u₂ i) (v₂ i)) fun i => nearDiscs e S (w₃ i))
  have hc := he.continuous
  have hinj := he.injective
  have key := exists_isEndSystem_of_isSignedEnd (N := N) (L := Sum.elim L₁ (Sum.elim L₂ L₃))
    (σ := Sum.elim σ₁ (Sum.elim σ₂ σ₃)) hM hC ?_ ?_ ?_
  · obtain ⟨l, _, hl, hdir, hN⟩ := key
    exact ⟨l, hl, fun i t ht => (hdir i t ht).1, fun i => hN (.inl i), fun i => hN (.inr (.inl i)),
      fun i => hN (.inr (.inr i))⟩
  · rintro (i | i | i)
    exacts [h₁ i, h₂ i, h₃ i]
  · have hex : ∀ {A B : ℝ → Set S}, (∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (A ε) (B ε)) →
        ∃ ε > 0, Disjoint (A ε) (B ε) := fun h =>
      (eventually_mem_nhdsWithin.and h).exists
    have hs : ∀ {A B : ℝ → Set S}, (∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (A ε) (B ε)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (B ε) (A ε) := fun h => h.mono fun _ h => h.symm
    rintro (i | i | i) (j | j | j) hij
    · exact hex (eventually_disjoint_laterDiscs hc hinj (hu₁ i) (hv₁ i) (hu₁ j) (hv₁ j) (hne₁ i)
        (hne₁ j) (hd₁ fun h => hij (congrArg Sum.inl h)))
    · exact hex (eventually_disjoint_laterDiscs_earlierDiscs hc hinj (hu₁ i) (hv₁ i) (hu₂ j) (hv₂ j)
        (hne₁ i) (hne₂ j))
    · exact hex (hs (eventually_disjoint_nearDiscs_laterDiscs hc hinj (hw₃ j) (hne₁ i)))
    · exact hex (hs (eventually_disjoint_laterDiscs_earlierDiscs hc hinj (hu₁ j) (hv₁ j) (hu₂ i)
        (hv₂ i) (hne₁ j) (hne₂ i)))
    · exact hex (eventually_disjoint_earlierDiscs hc hinj (hu₂ i) (hv₂ i) (hu₂ j) (hv₂ j) (hne₂ i)
        (hne₂ j) (hd₂ fun h => hij (congrArg (Sum.inr ∘ Sum.inl) h)))
    · exact hex (hs (eventually_disjoint_nearDiscs_earlierDiscs hc hinj (hw₃ j) (hne₂ i)))
    · exact hex (eventually_disjoint_nearDiscs_laterDiscs hc hinj (hw₃ i) (hne₁ j))
    · exact hex (eventually_disjoint_nearDiscs_earlierDiscs hc hinj (hw₃ i) (hne₂ j))
    · exact hex (eventually_disjoint_nearDiscs hinj fun h => hij (congrArg (Sum.inr ∘ Sum.inr)
        (hd₃ h)))
  · have hhalf : ∀ {ε : ℝ}, 0 < ε → ε⁻¹ < (ε / 2)⁻¹ := fun hε =>
      inv_strictAnti₀ (half_pos hε) (half_lt_self hε)
    intro w
    obtain ⟨k, hk, h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩⟩ := hseq w
    · exact .inl (h.imp fun p hp => ⟨k, hk, hp⟩)
    · exact .inr ⟨.inl i, k, hk, fun ε hε => (h (ε / 2) (half_pos hε)).mono fun n ⟨r, hr, hd⟩ =>
        ⟨r, ε / 2, half_lt_self hε, (hhalf hε).trans (by simpa using hr), hd⟩⟩
    · exact .inr ⟨.inr (.inl i), k, hk, fun ε hε => (h (ε / 2) (half_pos hε)).mono
        fun n ⟨r, hr, hd⟩ => ⟨-r, ε / 2, half_lt_self hε, (hhalf hε).trans (by simpa using hr),
          by simpa using hd⟩⟩
    · refine .inr ⟨.inr (.inr i), k, hk, fun ε hε => ?_⟩
      have hc' := ((ContinuousMap.continuous_postcomp (⟨e, hc⟩ : C(X, E))).tendsto (w₃ i)).comp h
      filter_upwards [Metric.tendsto_nhds.1 hc' (ε / 2) (half_pos hε)] with n hn
      exact ⟨ε / 2, half_lt_self hε, fun s t =>
        (ContinuousMap.dist_apply_le_dist (FloerAnalysis.GLUB.stripPointIn s t)).trans hn.le⟩

end Ends

end SeidelSmith

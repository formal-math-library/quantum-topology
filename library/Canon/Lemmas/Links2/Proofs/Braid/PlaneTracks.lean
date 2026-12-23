import Canon.Braid.PlaneBraid
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Homotopy
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Homotopic tracks and homotopic geometric braids

`Canon.PlaneMotion.Homotopic C S` relates smooth tracks, in a region `C` of the plane, of the
points of a set `S` that never meet and come back to where they started. For the whole plane and the
points `1, …, n` such tracks are the strands of a geometric braid, and they are homotopic exactly
when these braids are homotopic in the official sense `Braid.PlaneBraid.Homotopic`, which asks for
continuous strands only.

## Main results

* `Published2.Links.PlaneTracks.braid`: the geometric braid traced by tracks.
* `Published2.Links.PlaneTracks.homotopic_iff`: the two notions of homotopy agree in the plane.
* `Published2.Links.PlaneTracks.homotopic_braid`: in any region homotopic tracks trace homotopic
  braids.
* `Published2.Links.PlaneTracks.homotopic_of_continuous`: in an open region a continuous family of
  tracks may be replaced by smooth ones.
-/

open Set Metric Filter Topology unitInterval
open scoped ContDiff

namespace Published2.Links.PlaneTracks

open Canon.PlaneMotion (IsTracks IsHomotopyStep Homotopic)

variable {C S : Set ℂ} {γ δ : ℂ → ℝ → ℂ}

/-- Tracks may be run through in the middle third of the time. -/
theorem homotopic_speedUp (h : IsTracks C S γ) :
    Homotopic C S γ fun q z => γ q (3 * z - 1) := by
  refine .single (.of_family (Γ := fun s q z => γ q (z + s * (2 * z - 1))) (fun q hq => ?_)
    (fun s hs => ⟨fun q hq => ?_, fun q hq z hz => ?_, fun q hq z => h.mem q hq _,
      fun q hq q' hq' z e => h.injective q hq q' hq' _ e⟩) (fun q _ => ?_) fun q _ => ?_)
  · exact (h.contDiff q hq).comp (by fun_prop)
  · exact (h.contDiff q hq).comp (by fun_prop)
  · refine h.ends q hq _ fun hz' => hz ?_
    obtain ⟨h₀, h₁⟩ := hs
    obtain ⟨h₂, h₃⟩ := hz'
    constructor
    · by_contra hz₀
      nlinarith
    · by_contra hz₁
      nlinarith
  · simp
  · funext z
    congr 1
    ring

/-- Tracks that stay near given ones are homotopic to them. -/
theorem homotopic_of_dist_lt {ε : ℝ} (hγ : IsTracks C S γ) (hδ : IsTracks C S δ)
    (hC : ∀ q ∈ S, ∀ z, ball (γ q z) ε ⊆ C)
    (hS : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → ∀ z, 2 * ε ≤ dist (γ q z) (γ q' z))
    (h : ∀ q ∈ S, ∀ z, dist (δ q z) (γ q z) < ε) : Homotopic C S γ δ := by
  have hdist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, ∀ z,
      dist (γ q z + s * (δ q z - γ q z)) (γ q z) < ε := by
    intro s hs q hq z
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hs.2).trans_lt (h q hq z)
  refine .single (.of_family (Γ := fun s q z => γ q z + s * (δ q z - γ q z)) (fun q hq => ?_)
    (fun s hs => ⟨fun q hq => ?_, fun q hq z hz => ?_, fun q hq z => hC q hq z (hdist s hs q hq z),
      fun q hq q' hq' z e => ?_⟩) (fun q _ => ?_) fun q _ => ?_)
  · have h₁ : ContDiff ℝ ∞ fun x : ℝ × ℝ => γ q x.2 := (hγ.contDiff q hq).comp contDiff_snd
    have h₂ : ContDiff ℝ ∞ fun x : ℝ × ℝ => δ q x.2 := (hδ.contDiff q hq).comp contDiff_snd
    exact h₁.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (h₂.sub h₁))
  · have h₁ := hγ.contDiff q hq
    have h₂ := hδ.contDiff q hq
    fun_prop
  · rw [hγ.ends q hq z hz, hδ.ends q hq z hz, sub_self, mul_zero, add_zero]
  · by_contra hne
    have h₁ := hdist s hs q hq z
    have h₂ := hdist s hs q' hq' z
    have h₃ := hS q hq q' hq' hne z
    rw [← e] at h₂
    have := dist_triangle_left (γ q z) (γ q' z) (γ q z + s * (δ q z - γ q z))
    linarith
  · simp
  · simp

/-- Tracks in an open region of finitely many points are homotopic as soon as a continuous family of
curves of the points in the region, which keeps their ends and in which they never meet, leads from
one to the other. -/
theorem homotopic_of_continuous (hC : IsOpen C) (hS : S.Finite) (hγ : IsTracks C S γ)
    (hδ : IsTracks C S δ) (G : ℂ → I × I → ℂ) (hG : ∀ q ∈ S, Continuous (G q))
    (hmem : ∀ q ∈ S, ∀ p, G q p ∈ C)
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, ∀ p, G q p = G q' p → q = q')
    (hG₀ : ∀ q ∈ S, ∀ s, G q (s, 0) = q) (hG₁ : ∀ q ∈ S, ∀ s, G q (s, 1) = q)
    (hGγ : ∀ q ∈ S, ∀ t : I, G q (0, t) = γ q t) (hGδ : ∀ q ∈ S, ∀ t : I, G q (1, t) = δ q t) :
    Homotopic C S γ δ := by
  obtain ⟨ε, hε, hεC, hεS⟩ : ∃ ε > 0, (∀ q ∈ S, ∀ p, ball (G q p) ε ⊆ C) ∧
      ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → ∀ p, 3 * ε ≤ dist (G q p) (G q' p) := by
    have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ S, ∀ p, ball (G q p) ε ⊆ C := by
      refine (eventually_all_finite hS).2 fun q hq => ?_
      obtain ⟨ε, hε, h⟩ := (isCompact_range (hG q hq)).exists_thickening_subset_open hC
        (range_subset_iff.2 (hmem q hq))
      filter_upwards [Ioo_mem_nhdsGT hε] with ε' hε' p
      exact (ball_subset_ball hε'.2.le).trans
        ((ball_subset_thickening (mem_range_self p) ε).trans h)
    have h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' →
        ∀ p, 3 * ε ≤ dist (G q p) (G q' p) := by
      refine (eventually_all_finite hS).2 fun q hq => (eventually_all_finite hS).2 fun q' hq' => ?_
      by_cases hne : q = q'
      · simp [hne]
      obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := I × I))
        ((hG q hq).dist (hG q' hq')).continuousOn
      have hpos : 0 < dist (G q p₀) (G q' p₀) :=
        dist_pos.2 fun e => hne (hinj q hq q' hq' p₀ e)
      filter_upwards [Ioo_mem_nhdsGT (div_pos hpos (zero_lt_three (α := ℝ)))] with ε hε _ p
      have := isMinOn_iff.1 hp₀ p (mem_univ p)
      have := hε.2
      linarith
    obtain ⟨ε, ⟨h₁, h₂⟩, hε⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h₁, h₂⟩
  -- the family over the whole plane, run through in the middle third of the time
  let F : ℂ → ℝ × ℝ → ℂ := fun q x =>
    G q (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one (3 * x.2 - 1))
  have hF : ∀ q ∈ S, UniformContinuous (F q) := fun q hq =>
    (CompactSpace.uniformContinuous_of_continuous (hG q hq)).comp
      (((LipschitzWith.projIcc _).uniformContinuous.comp uniformContinuous_fst).prodMk
        ((LipschitzWith.projIcc _).uniformContinuous.comp
          ((uniformContinuous_snd.const_smul (3 : ℝ)).sub uniformContinuous_const)))
  have hF₀ : ∀ q ∈ S, ∀ s t : ℝ, t ≤ 1 / 3 → F q (s, t) = q := fun q hq s t ht => by
    simp only [F]
    rw [projIcc_of_le_left zero_le_one (show 3 * t - 1 ≤ 0 by linarith)]
    exact hG₀ q hq _
  have hF₁ : ∀ q ∈ S, ∀ s t : ℝ, 2 / 3 ≤ t → F q (s, t) = q := fun q hq s t ht => by
    simp only [F]
    rw [projIcc_of_right_le zero_le_one (show 1 ≤ 3 * t - 1 by linarith)]
    exact hG₁ q hq _
  have hsmooth : ∀ q ∈ S, ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f ∧ (∀ x, dist (f x) (F q x) < ε) ∧
      ∀ s, ∀ t ∉ Ioo (0 : ℝ) 1, f (s, t) = q := by
    intro q hq
    obtain ⟨r, hr, hrF⟩ := Metric.uniformContinuous_iff.1 (hF q hq) (ε / 2) (half_pos hε)
    obtain ⟨f, hf, hfF⟩ := (hF q hq).continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
      (lt_min hr (show (0 : ℝ) < 1 / 3 by norm_num))
    refine ⟨f, hf, fun x => (hfF x _ fun y hy => (hrF (lt_min_iff.1 hy).1).le).trans_lt
      (half_lt_self hε), fun s t ht => ?_⟩
    have hq' : ∀ y ∈ ball (s, t) (min r (1 / 3)), F q y = q := by
      rintro ⟨s', t'⟩ hy
      have h := abs_lt.1 ((le_max_right _ _).trans_lt (lt_min_iff.1 hy).2 : dist t' t < 1 / 3)
      rcases not_and_or.1 ht with h' | h'
      · exact hF₀ q hq _ _ (by linarith)
      · exact hF₁ q hq _ _ (by linarith)
    have := hfF (s, t) 0 fun y hy => by
      rw [hq' y hy, hq' _ (mem_ball_self (lt_min hr (by norm_num))), dist_self]
    rw [← hq' _ (mem_ball_self (lt_min hr (by norm_num)))]
    exact dist_le_zero.1 this
  choose! f hf hfF hfq using hsmooth
  have hfs : ∀ s, IsTracks C S fun q z => f q (s, z) := fun s =>
    { contDiff := fun q hq => (hf q hq).comp (by fun_prop)
      ends := fun q hq z hz => hfq q hq s z hz
      mem := fun q hq z => hεC q hq _ (hfF q hq (s, z))
      injective := fun q hq q' hq' z e => by
        by_contra hne
        have h₁ := hfF q hq (s, z)
        have h₂ := hfF q' hq' (s, z)
        have h₃ := hεS q hq q' hq' hne
          (projIcc 0 1 zero_le_one s, projIcc 0 1 zero_le_one (3 * z - 1))
        rw [← e] at h₂
        have := dist_triangle_left (F q (s, z)) (F q' (s, z)) (f q (s, z))
        simp only [F] at *
        linarith }
  have hend : ∀ {ε' : ℂ → ℝ → ℂ} (h' : IsTracks C S ε') (s : I),
      (∀ q ∈ S, ∀ t : I, G q (s, t) = ε' q t) → Homotopic C S ε' fun q z => f q (s, z) := by
    intro ε' h' s hs
    have key : ∀ q ∈ S, ∀ z : ℝ, ε' q (3 * z - 1) = F q (s, z) := by
      intro q hq z
      simp only [F]
      rw [projIcc_val, hs q hq]
      by_cases hz : 3 * z - 1 ∈ Icc (0 : ℝ) 1
      · rw [projIcc_of_mem _ hz]
      · rw [h'.ends q hq _ fun h => hz (Ioo_subset_Icc_self h)]
        rcases not_and_or.1 hz with h | h
        · rw [projIcc_of_le_left _ (not_le.1 h).le, h'.ends q hq _ (by simp)]
        · rw [projIcc_of_right_le _ (not_le.1 h).le, h'.ends q hq _ (by simp)]
    refine (homotopic_speedUp h').trans (homotopic_of_dist_lt (ε := ε) (homotopic_speedUp h').right
      (hfs s) (fun q hq z => ?_) (fun q hq q' hq' hne z => ?_) fun q hq z => ?_)
    · rw [key q hq]
      exact hεC q hq _
    · rw [key q hq, key q' hq']
      have := hεS q hq q' hq' hne
        (projIcc 0 1 zero_le_one (s : ℝ), projIcc 0 1 zero_le_one (3 * z - 1))
      simp only [F]
      linarith
    · rw [key q hq]
      exact hfF q hq _
  exact ((hend hγ 0 hGγ).trans (.single (.of_family (Γ := fun s q z => f q (s, z)) hf
    (fun s _ => hfs s) (fun _ _ => rfl) fun _ _ => rfl))).trans (hend hδ 1 hGδ).symm

variable {n : ℕ}

/-- The numbers `1, …, n` are different points of the plane. -/
theorem injective_ends (n : ℕ) : Function.Injective fun k : Fin n => ((k : ℕ) : ℂ) + 1 :=
  fun _ _ h => Fin.ext (Nat.cast_injective (R := ℂ) (add_right_cancel h))

/-- Tracks of the points `1, …, n` are the strands of a geometric braid. -/
theorem isStrandFamily (hγ : IsTracks C (Braid.braidEnds n) γ) :
    Braid.IsStrandFamily fun (k : Fin n) (t : I) => γ ((k : ℕ) + 1) t where
  continuous k := (hγ.contDiff _ ⟨k, rfl⟩).continuous.comp continuous_subtype_val
  injective t k l h := injective_ends n (hγ.injective _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ _ h)
  range_zero := congrArg range (funext fun k => hγ.ends _ ⟨k, rfl⟩ _ (by simp))
  range_one := congrArg range (funext fun k => hγ.ends _ ⟨k, rfl⟩ _ (by simp))

/-- The geometric braid traced by tracks of the points `1, …, n`. -/
def braid (hγ : IsTracks C (Braid.braidEnds n) γ) : Braid.PlaneBraid n :=
  .ofStrands (isStrandFamily hγ)

/-- In a deformation of geometric braids the ends of the strands do not move. -/
theorem ends_eq {u : Fin n → I → ℂ} (hu : ∀ i, Continuous (u i))
    (hr : ∀ s, range (fun i => u i s) = Braid.braidEnds n) (i : Fin n) (s s' : I) :
    u i s = u i s' :=
  isPreconnected_univ.constant_of_mapsTo (T := Braid.braidEnds n) (finite_range _).isDiscrete
    (hu i).continuousOn (fun x _ => hr x ▸ ⟨i, rfl⟩) (mem_univ _) (mem_univ _)

/-- Homotopic tracks of the points `1, …, n` trace homotopic geometric braids. -/
theorem homotopic_braid (hγ : IsTracks C (Braid.braidEnds n) γ)
    (hδ : IsTracks C (Braid.braidEnds n) δ) (h : Homotopic C (Braid.braidEnds n) γ δ) :
    (braid hγ).Homotopic (braid hδ) := by
  have step : ∀ {γ δ} (hγ : IsTracks C (Braid.braidEnds n) γ)
      (hδ : IsTracks C (Braid.braidEnds n) δ), IsHomotopyStep C (Braid.braidEnds n) γ δ →
      (braid hγ).Homotopic (braid hδ) := by
    rintro γ δ hγ hδ ⟨Γ, hsm, hΓ, h₀, h₁⟩
    refine ⟨fun k p => Γ p.1 ((k : ℕ) + 1) p.2, fun k => (hsm _ ⟨k, rfl⟩).continuous.comp
      (by fun_prop : Continuous fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))),
      fun s => isStrandFamily (hΓ s), ?_, ?_⟩
    · exact congrArg Braid.strandGraph (funext fun k => funext fun t =>
        congrFun (h₀ _ ⟨k, rfl⟩) t)
    · exact congrArg Braid.strandGraph (funext fun k => funext fun t =>
        congrFun (h₁ _ ⟨k, rfl⟩) t)
  induction h with
  | single h => exact step hγ hδ h
  | tail h h' ih => exact (ih h'.left).trans (step h'.left hδ h')

/-- Tracks of the points `1, …, n` in the whole plane are homotopic exactly when the geometric
braids that they trace are homotopic. -/
theorem homotopic_iff (hγ : IsTracks univ (Braid.braidEnds n) γ)
    (hδ : IsTracks univ (Braid.braidEnds n) δ) :
    Homotopic univ (Braid.braidEnds n) γ δ ↔ (braid hγ).Homotopic (braid hδ) := by
  refine ⟨homotopic_braid hγ hδ, ?_⟩
  rintro ⟨g, hc, hg, h₀, h₁⟩
  obtain ⟨e, he⟩ := Braid.PlaneBraid.exists_perm_of_strandGraph_eq (hg 0) (isStrandFamily hγ) h₀
  obtain ⟨e', he'⟩ := Braid.PlaneBraid.exists_perm_of_strandGraph_eq (hg 1) (isStrandFamily hδ) h₁
  have hγ' : ∀ i (t : I), g i (0, t) = γ ((e i : ℕ) + 1) t := fun i t => congrFun (he i) t
  have hδ' : ∀ i (t : I), g i (1, t) = δ ((e' i : ℕ) + 1) t := fun i t => congrFun (he' i) t
  have hbot : ∀ i s, g i (s, 0) = (e i : ℕ) + 1 := fun i s =>
    (ends_eq (u := fun i s => g i (s, 0)) (fun i => (hc i).comp (by fun_prop))
      (fun s => (hg s).range_zero) i s 0).trans
      ((hγ' i 0).trans (hγ.ends _ ⟨_, rfl⟩ _ (by simp)))
  have htop : ∀ i s, g i (s, 1) = (e i : ℕ) + 1 := fun i s =>
    (ends_eq (u := fun i s => g i (s, 1)) (fun i => (hc i).comp (by fun_prop))
      (fun s => (hg s).range_one) i s 0).trans
      ((hγ' i 1).trans (hγ.ends _ ⟨_, rfl⟩ _ (by simp)))
  obtain rfl : e = e' := Equiv.ext fun i => injective_ends n
    ((hbot i 1).symm.trans ((hδ' i 0).trans (hδ.ends _ ⟨_, rfl⟩ _ (by simp))))
  let G : ℂ → I × I → ℂ :=
    Function.extend (fun k : Fin n => ((k : ℕ) : ℂ) + 1) (fun k => g (e.symm k)) 0
  have hG : ∀ k : Fin n, G ((k : ℕ) + 1) = g (e.symm k) := fun k =>
    (injective_ends n).extend_apply _ _ k
  refine homotopic_of_continuous isOpen_univ (finite_range _) hγ hδ G ?_ (fun _ _ _ => mem_univ _)
    ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact (hG k).symm ▸ hc _
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ ⟨s, t⟩ h
    simp only [hG] at h
    rw [e.symm.injective ((hg s).injective t h)]
  · rintro _ ⟨k, rfl⟩ s
    simp only [hG, hbot, Equiv.apply_symm_apply]
  · rintro _ ⟨k, rfl⟩ s
    simp only [hG, htop, Equiv.apply_symm_apply]
  · rintro _ ⟨k, rfl⟩ t
    simp only [hG, hγ', Equiv.apply_symm_apply]
  · rintro _ ⟨k, rfl⟩ t
    simp only [hG, hδ', Equiv.apply_symm_apply]

end Published2.Links.PlaneTracks

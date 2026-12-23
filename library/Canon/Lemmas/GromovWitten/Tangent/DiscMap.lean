/-
Maps of surfaces read in discs: convergence on a circle gives convergence inside.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Maps read in discs

A homeomorphism of surfaces that carries the centre of a disc to the centre of another, the
boundary of the first disc close to the centre of the second and a point outside the first disc
further out carries the first disc into the second.  So isomorphisms of Riemann surfaces, read in
discs, that converge off the centre converge at the centre.

## Main results

* `GromovWitten.image_disc_subset`, `GromovWitten.exists_tendstoUniformlyOn`.
-/

open Set Metric Filter Topology

namespace GromovWitten

section Disc

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : ℂ → X} {q : ℂ → Y} {R R' : ℝ}

/-- An embedded disc is continuous and injective, and its open parts are open. -/
theorem disc_spec (hp : IsOpenEmbedding ((ball 0 R).domRestrict p)) :
    ContinuousOn p (ball 0 R) ∧ InjOn p (ball 0 R) ∧
      ∀ s ⊆ ball 0 R, IsOpen s → IsOpen (p '' s) := by
  refine ⟨continuousOn_iff_continuous_domRestrict.2 hp.continuous,
    injOn_iff_injective.2 hp.injective, fun s hs ho => ?_⟩
  have := hp.isOpenMap _ (ho.preimage continuous_subtype_val)
  rwa [image_domRestrict, inter_eq_left.2 hs] at this

/-- A homeomorphism that carries the centre of a disc to the centre of another, the boundary of the
first less far out than a point outside the first, carries the first disc into the second. -/
theorem image_disc_subset [T2Space X] [T2Space Y] (hp : IsOpenEmbedding ((ball 0 R).domRestrict p))
    (hq : IsOpenEmbedding ((ball 0 R').domRestrict q)) (e : X ≃ₜ Y) {r ρ : ℝ} (hr : 0 ≤ r)
    (h0 : e (p 0) = q 0) (hρ : 0 < ρ) (hρR : ρ < R')
    (hs : ∀ z, ‖z‖ = r → e (p z) ∈ q '' ball 0 ρ) {z₁ v₁ : ℂ} (hz : ‖z₁‖ < R)
    (hz' : r < ‖z₁‖) (hv : ‖v₁‖ = ρ) (h₁ : e (p z₁) = q v₁) :
    ∀ z, ‖z‖ ≤ r → e (p z) ∈ q '' ball 0 ρ := by
  obtain ⟨hpc, hpi, hpo⟩ := disc_spec hp
  obtain ⟨hqc, hqi, hqo⟩ := disc_spec hq
  have hrR : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball (hz'.trans hz)
  have hρR' : closedBall (0 : ℂ) ρ ⊆ ball 0 R' := closedBall_subset_ball hρR
  have hqs : ∀ {v v' : ℂ}, ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ → q v = q v' → v = v' := fun hv hv' h =>
    hqi (hρR' (mem_closedBall_zero_iff.2 hv)) (hρR' (mem_closedBall_zero_iff.2 hv')) h
  -- the preimage of the circle of the second disc misses the first disc
  have hT : e.symm '' (q '' sphere 0 ρ) ⊆ (p '' closedBall 0 r)ᶜ := by
    refine IsPreconnected.subset_right_of_subset_union
      (hpo _ (ball_subset_closedBall.trans hrR) isOpen_ball)
      ((isCompact_closedBall _ _).image_of_continuousOn (hpc.mono hrR)).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
      ⟨p z₁, ⟨_, ⟨v₁, mem_sphere_zero_iff_norm.2 hv, rfl⟩, by rw [← h₁, e.symm_apply_apply]⟩, ?_⟩
      (((isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 ρ).image _
        (hqc.mono (sphere_subset_closedBall.trans hρR'))).image _ e.symm.continuous.continuousOn)
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      by_contra h
      rw [mem_union, not_or, mem_compl_iff, not_not] at h
      obtain ⟨z, hz, he⟩ := h.2
      obtain ⟨v', hv', he'⟩ := hs z <| le_antisymm (mem_closedBall_zero_iff.1 hz) <| not_lt.1
        fun hlt => h.1 ⟨z, mem_ball_zero_iff.2 hlt, he⟩
      rw [he, e.apply_symm_apply] at he'
      rw [mem_sphere_zero_iff_norm] at hv
      rw [mem_ball_zero_iff] at hv'
      exact hv'.ne ((congrArg norm (hqs hv'.le hv.le he')).trans hv)
    · rintro ⟨z, hz₂, he⟩
      have := hpi (hrR hz₂) (mem_ball_zero_iff.2 hz) he
      exact hz'.not_ge (this ▸ mem_closedBall_zero_iff.1 hz₂)
  have hB : e '' (p '' closedBall 0 r) ⊆ q '' ball 0 ρ := by
    refine IsPreconnected.subset_left_of_subset_union
      (hqo _ (ball_subset_closedBall.trans hρR') isOpen_ball)
      ((isCompact_closedBall _ _).image_of_continuousOn (hqc.mono hρR')).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
      ⟨q 0, ⟨_, ⟨0, mem_closedBall_self hr, rfl⟩, h0⟩, 0, mem_ball_self hρ, rfl⟩
      (((convex_closedBall _ _).isPreconnected.image _ (hpc.mono hrR)).image _
        e.continuous.continuousOn)
    rintro _ ⟨x, hx, rfl⟩
    by_contra h
    rw [mem_union, not_or, mem_compl_iff, not_not] at h
    obtain ⟨v, hv, he⟩ := h.2
    refine hT ⟨_, ⟨v, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hv) <|
      not_lt.1 fun hlt => h.1 ⟨v, mem_ball_zero_iff.2 hlt, he⟩), he⟩, e.symm_apply_apply x⟩ hx
  exact fun z hz => hB ⟨_, ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩, rfl⟩

end Disc

/-- **Convergence at the centre.**  Isomorphisms of surfaces that fix the centres of discs and, read
in the discs, converge off the centre to a map that is not zero near it, converge uniformly near the
centre. -/
theorem exists_tendstoUniformlyOn {α : Type*} {l : Filter α} {X Y : α → Type*}
    [∀ k, TopologicalSpace (X k)] [∀ k, TopologicalSpace (Y k)] [∀ k, T2Space (X k)]
    [∀ k, T2Space (Y k)] {p : ∀ k, ℂ → X k} {q : ∀ k, ℂ → Y k} {y : ∀ k, Y k → ℂ} {R R' : ℝ}
    (hp : ∀ k, IsOpenEmbedding ((ball 0 R).domRestrict (p k)))
    (hq : ∀ k, IsOpenEmbedding ((ball 0 R').domRestrict (q k)))
    (hy : ∀ k v, ‖v‖ < R' → y k (q k v) = v) (e : ∀ k, X k ≃ₜ Y k)
    (h0 : ∀ k, e k (p k 0) = q k 0) (hd : ∀ k z, ‖z‖ < R → e k (p k z) ∈ q k '' ball 0 R' →
      DifferentiableAt ℂ (fun z => y k (e k (p k z))) z)
    {f : ℂ → ℂ} (hf : ∀ z, ‖z‖ < R → DifferentiableAt ℂ f z) (hfR : ∀ z, ‖z‖ < R → ‖f z‖ < R')
    (hR : 0 < R) (hf0 : f 0 = 0) (hf' : ∃ᶠ z in 𝓝 0, f z ≠ 0)
    (H : ∀ z, z ≠ 0 → ‖z‖ < R → ∀ V ∈ 𝓝 (f z), ∃ N ∈ 𝓝 z,
      ∀ᶠ k in l, ∀ v ∈ N, e k (p k v) ∈ q k '' V) :
    ∃ r, 0 < r ∧ r < R ∧ (∀ᶠ k in l, ∀ z, ‖z‖ ≤ r → e k (p k z) ∈ q k '' ball 0 R') ∧
      TendstoUniformlyOn (fun k z => y k (e k (p k z))) f l (closedBall 0 r) := by
  obtain ⟨z₁, hz₁, hz₁R⟩ := (hf'.and_eventually (isOpen_ball.mem_nhds (mem_ball_self hR))).exists
  rw [dist_zero_right] at hz₁R
  have hm : 0 < ‖f z₁‖ := norm_pos_iff.2 hz₁
  have hz₁0 : z₁ ≠ 0 := fun h => hz₁ (h ▸ hf0)
  obtain ⟨r, hr, hr₁, hrf⟩ : ∃ r, 0 < r ∧ r < ‖z₁‖ ∧ ∀ z, ‖z‖ ≤ r → ‖f z‖ < ‖f z₁‖ / 4 := by
    have hc : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ < ‖f z₁‖ / 4 :=
      (hf 0 (by simpa)).continuousAt.norm.eventually_lt_const (by simpa [hf0])
    obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.eventually_iff.1 hc
    exact ⟨min s (‖z₁‖ / 2), by positivity, (min_le_right _ _).trans_lt
      (half_lt_self (norm_pos_iff.2 hz₁0)), fun z hz => hs'
        (mem_closedBall_zero_iff.2 (hz.trans (min_le_left _ _)))⟩
  -- near a point off the centre the maps converge
  have hloc : ∀ z, z ≠ 0 → ‖z‖ < R → ∀ ε > 0, ∃ N ∈ 𝓝 z, ∀ᶠ k in l, ∀ v ∈ N,
      ∃ v', ‖v'‖ < R' ∧ e k (p k v) = q k v' ∧ dist (f v) v' < ε := by
    intro z hz hzR ε hε
    obtain ⟨N, hN, hev⟩ := H z hz hzR (ball (f z) (ε / 2) ∩ ball 0 R')
      (Filter.inter_mem (ball_mem_nhds _ (half_pos hε))
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hfR z hzR))))
    refine ⟨N ∩ f ⁻¹' ball (f z) (ε / 2), Filter.inter_mem hN
      ((hf z hzR).continuousAt (ball_mem_nhds _ (half_pos hε))), hev.mono fun k hk v hv => ?_⟩
    obtain ⟨v', hv', he⟩ := hk v hv.1
    refine ⟨v', mem_ball_zero_iff.1 hv'.2, he.symm, ?_⟩
    calc dist (f v) v' ≤ dist (f v) (f z) + dist v' (f z) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hv.2 hv'.1
      _ = ε := add_halves ε
  -- on the circle they do so uniformly
  have hunif : ∀ ε > 0, ∀ᶠ k in l, ∀ z ∈ sphere (0 : ℂ) r,
      ∃ v', ‖v'‖ < R' ∧ e k (p k z) = q k v' ∧ dist (f z) v' < ε := fun ε hε => by
    refine (isCompact_sphere (0 : ℂ) r).induction_on (p := fun s => ∀ᶠ k in l, ∀ z ∈ s,
      ∃ v', ‖v'‖ < R' ∧ e k (p k z) = q k v' ∧ dist (f z) v' < ε) (by simp)
      (fun s t hst ht => ht.mono fun k hk z hz => hk z (hst hz))
      (fun s t hs ht => (hs.and ht).mono fun k hk z hz => hz.elim (hk.1 z) (hk.2 z)) fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨N, hN, hev⟩ := hloc z (norm_pos_iff.1 (hz ▸ hr)) (hz.trans_lt (hr₁.trans hz₁R)) ε hε
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hev⟩
  have hin : ∀ᶠ k in l, ∀ z, ‖z‖ ≤ r → e k (p k z) ∈ q k '' ball 0 R' := by
    obtain ⟨N, hN, hev⟩ := hloc z₁ hz₁0 hz₁R (‖f z₁‖ / 2) (half_pos hm)
    filter_upwards [hev, hunif (‖f z₁‖ / 4) (by positivity)] with k hfar hu z hz
    obtain ⟨v, hvR, he, hd⟩ := hfar z₁ (mem_of_mem_nhds hN)
    rw [dist_eq_norm] at hd
    have hv : ‖f z₁‖ / 2 < ‖v‖ := by linarith [norm_sub_norm_le (f z₁) v]
    refine image_mono (ball_subset_ball hvR.le) (image_disc_subset (hp k) (hq k) (e k) hr.le (h0 k)
      ((half_pos hm).trans hv) hvR (fun z hz => ?_) hz₁R hr₁ rfl he z hz)
    obtain ⟨v', -, he', hd'⟩ := hu z (mem_sphere_zero_iff_norm.2 hz)
    rw [dist_comm, dist_eq_norm] at hd'
    exact ⟨v', mem_ball_zero_iff.2 (by linarith [norm_sub_norm_le v' (f z), hrf z hz.le]), he'.symm⟩
  refine ⟨r, hr, hr₁.trans hz₁R, hin, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  filter_upwards [hin, hunif (ε / 2) (half_pos hε)] with k hk hu z hz
  have hzR : ∀ z ∈ closedBall (0 : ℂ) r, ‖z‖ < R := fun z hz =>
    (mem_closedBall_zero_iff.1 hz).trans_lt (hr₁.trans hz₁R)
  have hdiff : DifferentiableOn ℂ (fun z => f z - y k (e k (p k z))) (closedBall 0 r) :=
    fun z hz => ((hf z (hzR z hz)).sub (hd k z (hzR z hz)
      (hk z (mem_closedBall_zero_iff.1 hz)))).differentiableWithinAt
  rw [dist_eq_norm]
  refine (Complex.norm_le_of_forall_mem_frontier_norm_le
    (f := fun z => f z - y k (e k (p k z))) (U := ball 0 r) isBounded_ball
    (DifferentiableOn.diffContOnCl (by rwa [closure_ball _ hr.ne'])) (fun w hw => ?_)
    (by rwa [closure_ball _ hr.ne'])).trans_lt (half_lt_self hε)
  rw [frontier_ball _ hr.ne'] at hw
  obtain ⟨v', hv', he, hd'⟩ := hu w hw
  rw [he, hy k v' hv', ← dist_eq_norm]
  exact hd'.le

end GromovWitten

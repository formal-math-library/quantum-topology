import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Arcs
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Collision

/-!
# Smooth families of crossingless matchings

The arcs of a crossingless matching move smoothly.  At the end of the collision of the endpoints of
the first arc these move along a straight line, so its vanishing cycles move smoothly too.

## Main definitions

* `FurtherTheory.SymplecticKhovanov.IsMatchingFamily`
* `FurtherTheory.SymplecticKhovanov.lociParameter`: the eigenvalues of the double loci through which
  the Lagrangian of the later arcs is carried.

## Main results

* `FurtherTheory.SymplecticKhovanov.IsMatchingFamily.isCollisionFamily`
-/

open Set Function EmbeddedKahler SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff

noncomputable section

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The crossingless matchings `δ r`, for `r` in `[0, 1]`, depend smoothly on `r`, and their arcs
are straight on a common interval about the midpoint. -/
structure IsMatchingFamily (ε : ℝ) (δ : ℝ → Fin n → ℝ → ℂ) : Prop where
  contDiff (k : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => δ p.1 k p.2
  isCrossinglessMatching : ∀ r ∈ Icc (0 : ℝ) 1, IsCrossinglessMatching (δ r)
  pos : 0 < ε
  straight : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k, ∃ v : ℂ, ∀ s : ℝ, |s - 1 / 2| < ε →
    δ r k s = δ r k (1 / 2) + (s - 1 / 2) * v

/-- A crossingless matching is a constant family. -/
theorem exists_isMatchingFamily {δ : Fin n → ℝ → ℂ} (h : IsCrossinglessMatching δ) :
    ∃ ε, IsMatchingFamily ε fun _ => δ := by
  have h1 : ∀ k, ∃ ε > 0, ∃ v : ℂ, ∀ s : ℝ, |s - 1 / 2| < ε →
      δ k s = δ k (1 / 2) + (s - 1 / 2) * v := fun k => by
    obtain ⟨v, hv⟩ := h.exists_straight k
    obtain ⟨ε, hε, hv⟩ := Metric.eventually_nhds_iff.1 hv
    exact ⟨ε, hε, v, fun s hs => hv hs⟩
  choose ε hε v hv using h1
  obtain ⟨ε', hε', hle⟩ : ∃ ε' > 0, ∀ k, ε' ≤ ε k := by
    rcases isEmpty_or_nonempty (Fin n) with h2 | h2
    · exact ⟨1, one_pos, fun k => h2.elim k⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ε, by simpa using hε, fun k =>
        Finset.inf'_le _ (Finset.mem_univ k)⟩
  exact ⟨ε', fun k => (h.contDiff k).comp contDiff_snd, fun _ _ => h, hε', fun _ _ k =>
    ⟨v k, fun s hs => hv k s (hs.trans_le (hle k))⟩⟩

/-- The double eigenvalue and the others at the time `s` of the path of loci. -/
def lociParameter (δ : Fin (n + 1) → ℝ → ℂ) (s : ℝ) : ℂ × (Fin (2 * n) → ℂ) :=
  let μ := endpoints fun k => δ k.succ
  let c := (∑ j, μ j) / (2 * n)
  let d := (1 - s) * c + s * δ 0 (1 / 2)
  let m := (d + n * c) / (n + 1)
  (d - m, fun j => μ j - m)

theorem lociPath_eq (δ : Fin (n + 1) → ℝ → ℂ) (s : ℝ) :
    lociPath δ s = doubleLocus n (lociParameter δ s).1 (lociParameter δ s).2 :=
  rfl

/-- The eigenvalues have sum zero. -/
theorem sum_lociParameter (δ : Fin (n + 1) → ℝ → ℂ) (s : ℝ) :
    2 * (lociParameter δ s).1 + ∑ k, (lociParameter δ s).2 k = 0 := by
  have h1 : (n + 1 : ℂ) ≠ 0 := n.cast_add_one_ne_zero
  have h2 : ∀ S : ℂ, (n = 0 → S = 0) → n * (S / (2 * n)) = S / 2 := fun S hS => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hS rfl]
    · field_simp
  simp only [lociParameter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [h2 _ (by rintro rfl; simp)]
  push_cast
  field_simp
  ring

/-- The other eigenvalues are distinct. -/
theorem injective_lociParameter {δ : Fin (n + 1) → ℝ → ℂ} (h : IsCrossinglessMatching δ) (s : ℝ) :
    Injective (lociParameter δ s).2 := fun _ _ hij =>
  injective_endpoints (isCrossinglessMatching_succ h) (sub_left_injective hij)

/-- The endpoints of a smooth family move smoothly. -/
theorem IsMatchingFamily.contDiff_endpoints {ε : ℝ} {δ : ℝ → Fin n → ℝ → ℂ}
    (h : IsMatchingFamily ε δ) : ContDiff ℝ ∞ fun r => endpoints (δ r) :=
  contDiff_pi.2 fun _ => (h.contDiff _).comp (contDiff_id.prodMk contDiff_const)

namespace IsMatchingFamily

variable {ε : ℝ} {δ : ℝ → Fin (n + 1) → ℝ → ℂ} (h : IsMatchingFamily ε δ)
include h

/-- The later arcs are a smooth family. -/
theorem succ : IsMatchingFamily ε fun r k => δ r k.succ where
  contDiff k := h.contDiff k.succ
  isCrossinglessMatching r hr := isCrossinglessMatching_succ (h.isCrossinglessMatching r hr)
  pos := h.pos
  straight r hr k := h.straight r hr k.succ

/-- The eigenvalues of the double loci depend smoothly on the matching and on the time. -/
theorem contDiff_lociParameter : ContDiff ℝ ∞ fun p : ℝ × ℝ => lociParameter (δ p.1) p.2 := by
  have h1 : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => endpoints (fun k => δ p.1 k.succ) j := fun j =>
    (contDiff_pi.1 h.succ.contDiff_endpoints j).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (∑ j, endpoints (fun k => δ p.1 k.succ) j) / (2 * n) :=
    (ContDiff.sum fun j _ => h1 j).div_const _
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.2 : ℂ) *
      ((∑ j, endpoints (fun k => δ p.1 k.succ) j) / (2 * n)) + p.2 * δ p.1 0 (1 / 2) :=
    ((contDiff_const.sub h3).mul h2).add
      (h3.mul ((h.contDiff 0).comp (contDiff_fst.prodMk contDiff_const)))
  have h5 := (h4.add ((contDiff_const (c := (n : ℂ))).mul h2)).div_const (n + 1 : ℂ)
  exact (h4.sub h5).prodMk (contDiff_pi.2 fun j => (h1 j).sub h5)

/-- The points depend smoothly on the matching and on the time of the collision. -/
theorem contDiff_collision : ContDiff ℝ ∞ fun p : ℝ × ℝ => collision (δ p.1) p.2 := by
  simp only [collision_eq]
  have h1 := h.succ.contDiff_endpoints
  have h2 := h.contDiff 0
  exact contDiff_consPair (h2.comp (contDiff_fst.prodMk (contDiff_snd.div_const 2)))
    (h2.comp (contDiff_fst.prodMk (contDiff_const.sub (contDiff_snd.div_const 2))))
    (h1.comp contDiff_fst)

end IsMatchingFamily

/-- The data of the end of the collision: the double eigenvalue, half the velocity of the first arc
at its midpoint, and the other eigenvalues. -/
def collisionData (δ : Fin (n + 1) → ℝ → ℂ) : ℂ × ℂ × (Fin (2 * n) → ℂ) :=
  ((lociParameter δ 1).1, deriv (δ 0) (1 / 2) / 2, (lociParameter δ 1).2)

/-- The other eigenvalues at the end of the collision. -/
theorem lociParameter_one (δ : Fin (n + 1) → ℝ → ℂ) : (lociParameter δ 1).2 = fun k =>
    endpoints (fun k => δ k.succ) k - (δ 0 (1 / 2) - (lociParameter δ 1).1) :=
  funext fun k => by simp [lociParameter]

/-- A translation of a tuple with two more points in front. -/
theorem consPair_sub (a b m : ℂ) (ν : Fin (2 * n) → ℂ) (k : Fin (2 * (n + 1))) :
    consPair a b ν k - m = consPair (a - m) (b - m) (fun k => ν k - m) k :=
  Fin.cases (n := 2 * n + 1) (motive := fun k =>
    consPair a b ν k - m = consPair (a - m) (b - m) (fun k => ν k - m) k) rfl
    (fun k => Fin.cases (motive := fun k => consPair a b ν (Fin.succ (n := 2 * n + 1) k) - m =
      consPair (a - m) (b - m) (fun k => ν k - m) (Fin.succ (n := 2 * n + 1) k)) rfl
      (fun _ => rfl) k) k

/-- Near its end the collision is that along a straight line. -/
theorem centred_collision {δ : Fin (n + 1) → ℝ → ℂ} {ε : ℝ} (hε : 0 < ε) {v : ℂ}
    (hv : ∀ s : ℝ, |s - 1 / 2| < ε → δ 0 s = δ 0 (1 / 2) + (s - 1 / 2) * v) {s : ℝ}
    (hs : |s / 2 - 1 / 2| < ε) :
    centred (collision δ s) = collisionPoints (collisionData δ) s := by
  have h1 : deriv (δ 0) (1 / 2) = v := by
    have h2 : HasDerivAt (fun s : ℝ => δ 0 (1 / 2) + (s - 1 / 2) * v) v (1 / 2) := by
      have h3 := (((hasDerivAt_id (1 / 2 : ℝ)).ofReal_comp.sub_const (1 / 2)).mul_const v).const_add
        (δ 0 (1 / 2))
      simpa using h3
    refine (h2.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℝ) hε] with s hs using hv s hs
  have h2 : |1 - s / 2 - 1 / 2| < ε := by
    rw [abs_sub_comm] at hs
    convert hs using 2
    ring
  have h3 : (n + 1 : ℂ) ≠ 0 := n.cast_add_one_ne_zero
  have h4 := sum_lociParameter δ 1
  have h5 : (∑ j, collision δ s j) / (2 * (n + 1 : ℕ)) = δ 0 (1 / 2) - (lociParameter δ 1).1 := by
    rw [lociParameter_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h4
    rw [collision_eq, sum_consPair, hv _ hs, hv _ h2, div_eq_iff (by push_cast; simpa using h3)]
    push_cast at h4 ⊢
    linear_combination h4
  funext k
  rw [centred, h5, collision_eq, consPair_sub, hv _ hs, hv _ h2, collisionPoints, collisionData,
    lociParameter_one, h1]
  congr 1
  all_goals
    push_cast
    ring

/-- **The endpoints of the first arcs** of a smooth family of crossingless matchings collide along
straight lines that depend smoothly on the matching. -/
theorem IsMatchingFamily.isCollisionFamily {ε : ℝ} {δ : ℝ → Fin (n + 1) → ℝ → ℂ}
    (h : IsMatchingFamily ε δ) : IsCollisionFamily (max 0 (1 - ε))
      (fun q => collision (δ q.1) q.2) fun r => collisionData (δ r) := by
  have hlt : max 0 (1 - ε) < 1 := max_lt one_pos (by linarith [h.pos])
  have key : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (max 0 (1 - ε)) 1,
      centred (collision (δ r) s) = collisionPoints (collisionData (δ r)) s := fun r hr s hs => by
    obtain ⟨v, hv⟩ := h.straight r hr 0
    refine centred_collision h.pos hv (abs_lt.2 ⟨?_, ?_⟩)
    · linarith [(le_max_right 0 (1 - ε)).trans hs.1, h.pos]
    · linarith [hs.2, h.pos]
  refine ⟨h.contDiff_collision, ?_, le_max_left _ _, fun r hr s hs =>
    injective_collision (h.isCrossinglessMatching r hr) hs, fun r hr => ⟨hlt, sum_lociParameter _ 1,
      fun k hk => ?_, fun s hs => ?_⟩, fun r hr s hs => ?_⟩
  · have h1 : ∀ r, deriv (δ r 0) (1 / 2) =
        fderiv ℝ (fun p : ℝ × ℝ => δ p.1 0 p.2) (r, 1 / 2) (0, 1) := fun r => by
      have h2 := ((h.contDiff 0).differentiable (by simp) (r, 1 / 2)).hasFDerivAt.comp_hasDerivAt
        (1 / 2 : ℝ) ((hasDerivAt_const (1 / 2 : ℝ) r).prodMk (hasDerivAt_id _))
      exact h2.deriv
    have h2 := h.contDiff_lociParameter.comp (contDiff_id.prodMk (contDiff_const (c := (1 : ℝ))))
    simp only [collisionData, h1]
    refine h2.fst.prodMk (ContDiff.prodMk (ContDiff.div_const ?_ 2) h2.snd)
    exact (((h.contDiff 0).fderiv_right (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  · have h1 := congrFun (lociParameter_one (δ r)) k
    refine ne_endpoints (h.isCrossinglessMatching r hr) (s := 1 / 2) ⟨by norm_num, by norm_num⟩ k ?_
    change (lociParameter (δ r) 1).1 = (lociParameter (δ r) 1).2 k at hk
    linear_combination hk + h1
  · rw [← key r hr s hs]
    exact fun i j hij => injective_collision (h.isCrossinglessMatching r hr)
      ⟨(le_max_left _ _).trans hs.1, hs.2⟩ (sub_left_injective hij)
  · rw [← key r hr s hs, fibre_centred (Nat.le_add_left 1 n)]

end FurtherTheory.SymplecticKhovanov

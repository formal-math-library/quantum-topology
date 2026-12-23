/-
Moving a strand of a framed link inside a tube.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Classes
import Canon.Lemmas.Skein.StraightWindow
import Canon.Lemmas.Skein.OrientedFraming
import Canon.Lemmas.Skein.BandFamilyRegion

/-!
# Moving a strand inside a tube

A strand of a framed link which runs through a tube can be made straight, and a straight strand can
be moved.

## Main results

* `FurtherProofs.SkeinFloer.exists_periodic_replace`: replacing a periodic map along a window.
* `FurtherProofs.SkeinFloer.exists_strand_family`: moving a straight strand.
* `FurtherProofs.SkeinFloer.exists_straight_strand`: making a strand straight.
-/

open Set TopologicalSpace Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Replacing a periodic map along a window.**  A smooth map `f` of period `1` in the first
variable may be replaced, along a window `[α, β]` shorter than a period, by a smooth family of maps
which agree with `f` near the ends of the window. -/
theorem exists_periodic_replace {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    (hper : ∀ s t, f (s + 1, t) = f (s, t)) {a α β b : ℝ} (h1 : a < α) (h2 : β < b)
    (hlt : b - a < 1) {G : ℝ × ℝ × ℝ → M}
    (hG : ∀ q : ℝ × ℝ × ℝ, q.2.1 ∈ Ioo a b → ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ G q)
    (hGf : ∀ u τ s, τ ∈ Ioo a b → τ ∉ Icc α β → G (u, τ, s) = f (τ, s)) :
    ∃ F : ℝ × ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ F ∧
      (∀ u s t, F (u, s + 1, t) = F (u, s, t)) ∧
      (∀ u, ∀ τ ∈ Ioo a b, ∀ s, F (u, τ, s) = G (u, τ, s)) ∧
      ∀ u (τ : ℝ), (∀ k : ℤ, τ + (k : ℝ) ∉ Ioo a b) → ∀ s,
        (fun p => F (u, p)) =ᶠ[𝓝 (τ, s)] f := by
  classical
  set m : ℝ := (a + b) / 2 with hm
  set h : ℝ := (b - a) / 2 with hh
  have hh2 : h < 1 / 2 := by linarith
  have hwin : ∀ τ : ℝ, |τ - m| < h ↔ τ ∈ Ioo a b := fun τ => by
    rw [abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  set r : ℝ → ℝ := fun τ => τ - round (τ - m) with hr
  have hrper : ∀ τ, r (τ + 1) = r τ := fun τ => by
    have e : τ + 1 - m = τ - m + 1 := by ring
    simp only [hr, e, round_add_one]
    push_cast
    ring
  have hfr : ∀ τ s, f (r τ, s) = f (τ, s) := fun τ s => by
    have := apply_add_int_of_periodic hper (-round (τ - m)) τ s
    rw [← this]
    simp only [hr]
    push_cast
    ring_nf
  have hrself : ∀ τ ∈ Ioo a b, r τ = τ := fun τ hτ => by
    have : round (τ - m) = 0 := by
      refine round_eq_of_abs_sub_lt ?_
      rw [Int.cast_zero, sub_zero]
      exact ((hwin τ).2 hτ).trans hh2
    simp [hr, this]
  set P : ℝ × ℝ × ℝ → Prop := fun q => r q.2.1 ∈ Icc α β with hP
  set U : Set (ℝ × ℝ × ℝ) := {q | r q.2.1 ∈ Ioo a b} with hU
  have hround : ∀ q ∈ U, ∀ᶠ q' in 𝓝 q, r q'.2.1 = q'.2.1 - round (q.2.1 - m) := fun q hq => by
    have h3 := eventually_round_sub_eq (m := m) (τ := q.2.1) (((hwin _).2 hq).trans hh2)
    have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) q := by fun_prop
    filter_upwards [hc.eventually h3] with q' hq'
    simp only [hr, hq']
  have hUo : IsOpen U := isOpen_iff_eventually.2 fun q hq => by
    have hc : ContinuousAt (fun q' : ℝ × ℝ × ℝ => q'.2.1 - (round (q.2.1 - m) : ℝ)) q := by fun_prop
    filter_upwards [hround q hq, hc.eventually (isOpen_Ioo.mem_nhds hq)] with q' h3 h4
    show r q'.2.1 ∈ Ioo a b
    rw [h3]
    exact h4
  have hoff : ∀ q, q ∉ U → ∀ᶠ q' in 𝓝 q, ¬ P q' := fun q hq => by
    have hη : 0 < min (α - a) (b - β) / 2 := half_pos (lt_min (by linarith) (by linarith))
    have h3 := eventually_not_abs_sub_round_lt (m := m) (τ := q.2.1) hh2 hη
      fun h3 => hq ((hwin _).1 h3)
    have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) q := by fun_prop
    filter_upwards [hc.eventually h3] with q' h4 h5
    refine h4 (abs_lt.2 ⟨?_, ?_⟩)
    · linarith [min_le_left (α - a) (b - β), h5.1]
    · linarith [min_le_right (α - a) (b - β), h5.2]
  refine ⟨fun q => if P q then G (q.1, r q.2.1, q.2.2) else f q.2, ?_, fun u s t => ?_,
    fun u τ hτ s => ?_, fun u τ hτ s => ?_⟩
  · refine contMDiff_ite_of_eventually (P := P) (f := fun q => G (q.1, r q.2.1, q.2.2)) hUo
      (fun q hq => ?_) (hf.comp contDiff_snd.contMDiff) (fun q hq hPq => ?_) hoff
    · have hc : ContDiff ℝ ∞ fun q' : ℝ × ℝ × ℝ =>
          ((q'.1, q'.2.1 - (round (q.2.1 - m) : ℝ), q'.2.2) : ℝ × ℝ × ℝ) := by fun_prop
      refine (ContMDiffAt.comp q (hG (q.1, r q.2.1, q.2.2) hq) hc.contMDiff.contMDiffAt
        ).congr_of_eventuallyEq ?_
      filter_upwards [hround q hq] with q' hq'
      simp only [comp_apply, hq']
    · rw [hGf _ _ _ hq hPq]
      exact hfr _ _
  · simp only [hP, hrper]
    split_ifs
    · rfl
    · exact hper s t
  · simp only [hP, hrself τ hτ]
    split_ifs with h3
    · rfl
    · exact (hGf u τ s hτ h3).symm
  · have h3 : ((u, τ, s) : ℝ × ℝ × ℝ) ∉ U := fun h3 => hτ (-round (τ - m)) (by
      have h4 : r τ ∈ Ioo a b := h3
      simpa [hr, sub_eq_add_neg] using h4)
    have hc : ContinuousAt (fun p : ℝ × ℝ => ((u, p) : ℝ × ℝ × ℝ)) (τ, s) := by fun_prop
    filter_upwards [hc.eventually (hoff _ h3)] with p hp
    exact if_neg hp

/-- The strip about a curve of space, flat in the direction of the first axis, is immersed where the
last coordinate of the curve is regular. -/
theorem injective_fderiv_strip {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S) {τ s : ℝ}
    (hY : deriv (fun τ => S τ 2) τ ≠ 0) (hκ' : deriv κ s ≠ 0) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => S p.1 + κ p.2 • EuclideanSpace.single 0 1) (τ, s)) := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with he₀
  have hSd : HasDerivAt S (deriv S τ) τ := (hS.differentiable (by simp) τ).hasDerivAt
  have hκd : HasDerivAt κ (deriv κ s) s := (hκ.differentiable (by simp) s).hasDerivAt
  have h2 : deriv (fun τ => S τ 2) τ = deriv S τ 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ hSd).deriv
  rw [h2] at hY
  have hg1 : HasFDerivAt (fun p : ℝ × ℝ => S p.1) _ (τ, s) :=
    HasFDerivAt.comp (g := S) (τ, s) (by exact hSd.hasFDerivAt) hasFDerivAt_fst
  have hg2 : HasFDerivAt (fun p : ℝ × ℝ => κ p.2 • e₀) _ (τ, s) :=
    HasFDerivAt.comp (g := fun y => κ y • e₀) (τ, s)
      (by exact (hκd.smul_const e₀).hasFDerivAt) hasFDerivAt_snd
  have hg := (hg1.add hg2).fderiv
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨x, y⟩ hxy
  have hxy' : x • deriv S τ + y • deriv κ s • e₀ = 0 :=
    (DFunLike.congr_fun hg (x, y)).symm.trans hxy
  have hx : x = 0 := by
    simpa [he₀, hY] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hxy'
  have hy : y = 0 := by
    simpa [he₀, hx, hκ'] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hxy'
  rw [hx, hy]
  rfl

/-- **Moving a strand of a band in a tube.**  Let the band `b i₀` be, along the window `(a, c)`
shorter than a period, the strip about the curve `S 0` of the tube `π`, flat in the direction of the
core, and let the last coordinate of the curve be injective and regular.  A family `S u` of curves
with the same last coordinate, equal to `S 0` outside `[α, β]`, moves the band, as long as the
strips about the curves avoid the rest of the bands. -/
theorem exists_strand_family {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π tubeLattice) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (i₀ : Fin n) {a α β c : ℝ} (h1 : a < α) (h2 : β < c) (hlt : c - a < 1) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ)
    (hκ' : ∀ s, |s| ≤ 1 → deriv κ s ≠ 0) (hκi : InjOn κ (Icc (-1) 1)) (hκ2 : ∀ s, |κ s| < 1 / 2)
    {S : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ => S p.1 p.2)
    (hS2 : ∀ u τ, S u τ 2 = S 0 τ 2) (hY : InjOn (fun τ => S 0 τ 2) (Ioo a c))
    (hY' : ∀ τ ∈ Ioo a c, deriv (fun τ => S 0 τ 2) τ ≠ 0)
    (hoff : ∀ u, ∀ τ ∈ Ioo a c, τ ∉ Icc α β → S u τ = S 0 τ)
    (hform : ∀ τ ∈ Ioo a c, ∀ s, b i₀ (τ, s) = π (S 0 τ + κ s • EuclideanSpace.single 0 1))
    (hfar : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc α β, ∀ s, |s| ≤ 1 → ∀ i τ' s', |s'| ≤ 1 →
      (i ≠ i₀ ∨ ∀ k : ℤ, τ' + (k : ℝ) ∉ Ioo a c) →
        b i (τ', s') ≠ π (S u τ + κ s • EuclideanSpace.single 0 1)) :
    ∃ F : ℝ → Fin n → ℝ × ℝ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 i q.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) ∧ F 0 = b ∧
      (∀ u, ∀ τ ∈ Ioo a c, ∀ s, F u i₀ (τ, s) = π (S u τ + κ s • EuclideanSpace.single 0 1)) ∧
      ∀ u i (τ : ℝ), (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo a c) → ∀ s, F u i =ᶠ[𝓝 (τ, s)] b i := by
  classical
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with he₀
  have hfib := hπ.2.2.2
  set σ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => S q.1 q.2.1 + κ q.2.2 • e₀ with hσ
  have hσs : ContDiff ℝ ∞ σ := by
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => S q.1 q.2.1 :=
      hS.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    exact h3.add ((hκ.comp (contDiff_snd.comp contDiff_snd)).smul contDiff_const)
  have hσ2 : ∀ u τ s, σ (u, τ, s) 2 = S 0 τ 2 := fun u τ s => by simp [hσ, he₀, hS2 u τ]
  obtain ⟨F₀, hF₀, hper, hwin, hfarF⟩ := exists_periodic_replace (hb.1 i₀) (hb.2.1 i₀) h1 h2
    hlt (G := fun q => π (σ q)) (fun q _ => (hπ.1.comp hσs.contMDiff).contMDiffAt)
    fun u τ s hτ hτ' => by
      rw [hform τ hτ]
      simp only [hσ, hoff u τ hτ hτ']
  have hperk : ∀ u (k : ℤ) τ s, F₀ (u, τ + k, s) = F₀ (u, τ, s) := fun u k τ s =>
    apply_add_int_of_periodic (f := fun p => F₀ (u, p)) (hper u) k τ s
  have hnear : ∀ u (k : ℤ) τ s, τ + (k : ℝ) ∈ Ioo a c → F₀ (u, τ, s) = π (σ (u, τ + k, s)) :=
    fun u k τ s hk => by rw [← hperk u k, hwin u _ hk]
  have hfarE : ∀ u (τ : ℝ), (∀ k : ℤ, τ + (k : ℝ) ∉ Ioo a c) → ∀ s, F₀ (u, τ, s) = b i₀ (τ, s) :=
    fun u τ hτ s => (hfarF u τ hτ s).self_of_nhds
  -- the moved strip meets a point of the bands only in the obvious way
  have hmeet : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioo a c, ∀ s, |s| ≤ 1 → ∀ i (τ' : ℝ) s', |s'| ≤ 1 →
      (i ≠ i₀ ∨ ∀ k : ℤ, τ' + (k : ℝ) ∉ Ioo a c) → b i (τ', s') ≠ π (σ (u, τ, s)) := by
    intro u hu τ hτ s hs i τ' s' hs' hf h
    by_cases hτ' : τ ∈ Icc α β
    · exact hfar u hu τ hτ' s hs i τ' s' hs' hf h
    · have h3 : π (σ (u, τ, s)) = b i₀ (τ, s) := by
        rw [hform τ hτ]
        simp only [hσ, hoff u τ hτ hτ']
      rw [h3] at h
      obtain ⟨rfl, -, k, hk⟩ := hb.2.2.2.1 _ _ _ _ _ _ hs' hs h
      exact (hf.resolve_left (not_not.2 rfl)) k (hk ▸ hτ)
  have hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I fun _ : Fin 1 => fun p => F₀ (u, p) := by
    intro u hu
    have hus : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => F₀ (u, p) := contMDiff_slice hF₀ u
    refine ⟨fun _ => hus, fun _ => hper u, fun _ s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
      fun _ s t ht => ?_⟩
    · by_cases hk : ∃ k : ℤ, s + (k : ℝ) ∈ Ioo a c
      · obtain ⟨k, hk⟩ := hk
        have h3 : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => F₀ (u, p)) (s + k, t)) := by
          have hev : (fun p => F₀ (u, p)) =ᶠ[𝓝 (s + k, t)] fun p => π (σ (u, p)) := by
            have hc : ContinuousAt (fun p : ℝ × ℝ => p.1) (s + k, t) := continuousAt_fst
            filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds hk)] with p hp
            exact hwin u _ hp _
          rw [hev.mfderiv_eq]
          have hSu : ContDiff ℝ ∞ (S u) := hS.comp (contDiff_const.prodMk contDiff_id)
          have hσu : ContDiff ℝ ∞ fun p => σ (u, p) := hσs.comp (contDiff_const.prodMk contDiff_id)
          have h4 := mfderiv_comp (s + (k : ℝ), t) (hπ.1.mdifferentiable (by simp) _)
            (hσu.contMDiff.mdifferentiable (by simp) (s + (k : ℝ), t))
          show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (π ∘ fun p => σ (u, p)) (s + (k : ℝ), t))
          rw [h4, mfderiv_eq_fderiv]
          exact (hπ.2.1 _).comp (injective_fderiv_strip hκ hSu
            (by simpa only [hS2 u] using hY' _ hk) (hκ' t ht))
        have h4 := injective_mfderiv_add_int_of_periodic hus (hper u) (-k) h3
        have e : s + (k : ℝ) + ((-k : ℤ) : ℝ) = s := by
          push_cast
          ring
        rwa [e] at h4
      · push Not at hk
        rw [(hfarF u s hk t).mfderiv_eq]
        exact hb.2.2.1 i₀ s t ht
    · refine ⟨Subsingleton.elim i j, ?_⟩
      by_cases hk : ∃ k : ℤ, s + (k : ℝ) ∈ Ioo a c <;>
        by_cases hk' : ∃ k : ℤ, s' + (k : ℝ) ∈ Ioo a c
      · obtain ⟨k, hk⟩ := hk
        obtain ⟨k', hk'⟩ := hk'
        have h' : π (σ (u, s + k, t)) = π (σ (u, s' + k', t')) := by
          rw [← hnear u k s t hk, ← hnear u k' s' t' hk']
          exact h
        have h3 := (hfib _ _).1 h'
        have e2 := apply_add_of_mem_zmultiples_single h3 (σ (u, s' + k', t'))
          (show (2 : Fin 3) ≠ 0 by decide)
        rw [add_sub_cancel, hσ2, hσ2] at e2
        have e3 : s + (k : ℝ) = s' + k' := hY hk hk' e2
        have e4 : κ t = κ t' := by
          obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h3
          have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hm
          simp only [hσ, e3, he₀] at h4
          have h5 : (m : ℝ) = κ t - κ t' := by simpa using h4
          have h6 : |(m : ℝ)| < 1 := by
            rw [h5]
            exact (abs_sub _ _).trans_lt (by linarith [hκ2 t, hκ2 t'])
          have h7 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
          rw [h7, Int.cast_zero] at h5
          linarith
        refine ⟨hκi (abs_le.1 ht) (abs_le.1 ht') e4, k - k', ?_⟩
        push_cast
        linarith
      · obtain ⟨k, hk⟩ := hk
        push Not at hk'
        refine absurd ?_ (hmeet u hu _ hk t ht i₀ s' t' ht' (Or.inr hk'))
        rw [← hnear u k s t hk, ← hfarE u s' hk']
        exact h.symm
      · obtain ⟨k', hk'⟩ := hk'
        push Not at hk
        refine absurd ?_ (hmeet u hu _ hk' t' ht' i₀ s t ht (Or.inr hk))
        rw [← hnear u k' s' t' hk', ← hfarE u s hk]
        exact h
      · push Not at hk hk'
        have h' : b i₀ (s, t) = b i₀ (s', t') := by
          rw [← hfarE u s hk, ← hfarE u s' hk']
          exact h
        exact (hb.2.2.2.1 _ _ _ _ _ _ ht ht' h').2
    · by_cases hk : ∃ k : ℤ, s + (k : ℝ) ∈ Ioo a c
      · obtain ⟨k, hk⟩ := hk
        show I.IsInteriorPoint (F₀ (u, s, t))
        rw [hnear u k s t hk]
        exact hπ.2.2.1 _
      · push Not at hk
        show I.IsInteriorPoint (F₀ (u, s, t))
        rw [hfarE u s hk]
        exact hb.2.2.2.2 i₀ s t ht
  refine ⟨fun u => update b i₀ fun p => F₀ (u, p), fun i => ?_, fun u hu => ?_, ?_,
    fun u τ hτ s => ?_, fun u i τ hf s => ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · simpa only [update_self] using hF₀
    · simp only [update_of_ne hi]
      exact (hb.1 i).comp contDiff_snd.contMDiff
  · refine hb.update (hband u hu) fun i hi s t s' t' ht ht' h => ?_
    by_cases hk' : ∃ k : ℤ, s' + (k : ℝ) ∈ Ioo a c
    · obtain ⟨k', hk'⟩ := hk'
      rw [hnear u k' s' t' hk'] at h
      exact hmeet u hu _ hk' t' ht' i s t ht (Or.inl hi) h
    · push Not at hk'
      rw [hfarE u s' hk'] at h
      exact hi (hb.2.2.2.1 _ _ _ _ _ _ ht ht' h).1
  · refine update_eq_self_iff.2 (funext fun p => ?_)
    obtain ⟨s, t⟩ := p
    by_cases hk : ∃ k : ℤ, s + (k : ℝ) ∈ Ioo a c
    · obtain ⟨k, hk⟩ := hk
      rw [hnear 0 k s t hk, ← apply_add_int_of_periodic (hb.2.1 i₀) k, hform _ hk]
    · push Not at hk
      exact hfarE 0 s hk t
  · simp only [update_self]
    exact hwin u τ hτ s
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [update_self]
      exact hfarF u τ (hf.resolve_left (not_not.2 rfl)) s
    · simp only [update_of_ne hi]
      exact EventuallyEq.rfl

/-- A family of bands of a manifold stays a family of bands when the second parameter is clamped. -/
theorem isBandFamily_clampBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsBandFamily I fun i => clampBand (b i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  refine ⟨fun i => ?_, fun i s t => h2 i s _, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩
  · exact (h1 i).comp
      (contDiff_fst.prodMk (StripSurgery.contDiff_clamp.comp contDiff_snd)).contMDiff
  · have hev : clampBand (b i) =ᶠ[𝓝 (s, t)] b i := by
      have hc : ContinuousAt (fun p : ℝ × ℝ => |p.2|) (s, t) := by fun_prop
      filter_upwards [hc.eventually_lt continuousAt_const
        (show |t| < 3 / 2 by linarith)] with p hp
      rw [clampBand, StripSurgery.clamp_of_abs_le hp.le]
    rw [hev.mfderiv_eq]
    exact h3 i s t ht
  · exact h4 i j s t s' t' ht ht' ((clampBand_apply_of_abs_le _ _ ht).symm.trans
      (h.trans (clampBand_apply_of_abs_le _ _ ht')))
  · show I.IsInteriorPoint (clampBand (b i) (s, t))
    rw [clampBand_apply_of_abs_le _ _ ht]
    exact h5 i s t ht

/-- A small cube about a point of the source of a tube, as an injective chart defined on `ℝ³`. -/
theorem exists_injective_cube [IsManifold I ∞ M] (hE : Module.finrank ℝ E = 3)
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π tubeLattice)
    (p₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, IsLocalDiffeomorph (𝓡 3) I ∞ ψ ∧ Injective ψ ∧
      ∀ p, (∀ k, |p k - p₀ k| ≤ 3 / 16) → ψ ((16 : ℝ) • (p - p₀)) = π p := by
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x => p₀ + (1 / 16 : ℝ) • ballCompress 1 x with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_const.add ((contDiff_ballCompress 1).const_smul _)
  have hginj : Injective g := fun x y hxy =>
    ballCompress_injective one_pos (smul_right_injective _ (by norm_num : (1 / 16 : ℝ) ≠ 0)
      (add_left_cancel hxy))
  have hgd : ∀ x v : EuclideanSpace ℝ (Fin 3), fderiv ℝ g x v = 0 → v = 0 := fun x v hv => by
    rw [hg, fderiv_const_add, fderiv_fun_const_smul
      ((contDiff_ballCompress 1).differentiable (by simp) x)] at hv
    ext k
    have h1 : 1 / 16 * fderiv ℝ (ballCompress 1) x v k = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w k) hv
    rw [fderiv_ballCompress_apply] at h1
    simpa [(deriv_compressLine_pos one_pos (x k)).ne'] using h1
  have hcov : IsLatticeCover I (π ∘ g) ⊥ := by
    refine ⟨hπ.1.comp hgs.contMDiff, fun x => ?_, fun x => hπ.2.2.1 _, fun x y => ?_⟩
    · rw [mfderiv_comp x (hπ.1.mdifferentiable (by simp) _)
        (hgs.contMDiff.mdifferentiable (by simp) x), mfderiv_eq_fderiv]
      exact (hπ.2.1 _).comp ((injective_iff_map_eq_zero _).2 fun v hv => hgd x v hv)
    · rw [AddSubgroup.mem_bot, sub_eq_zero]
      refine ⟨fun h => hginj ?_, fun h => by rw [h]⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hπ.2.2.2 _ _).1 h)
      have h1 : (k : ℝ) = 1 / 16 * ballCompress 1 x 0 - 1 / 16 * ballCompress 1 y 0 := by
        simpa [hg] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hk
      have h2 := abs_lt.1 (abs_ballCompress_lt one_pos x 0)
      have h3 := abs_lt.1 (abs_ballCompress_lt one_pos y 0)
      have h4 : |(k : ℝ)| < 1 := by
        rw [h1, abs_lt]
        constructor <;> linarith
      have h5 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      rw [h5, zero_smul] at hk
      exact sub_eq_zero.1 hk.symm
  refine ⟨π ∘ g, fun z => hcov.isLocalDiffeomorphAt hE z, fun x y hxy => ?_, fun p hp => ?_⟩
  · exact sub_eq_zero.1 (AddSubgroup.mem_bot.1 ((hcov.2.2.2 _ _).1 hxy))
  · have hb : (16 : ℝ) • (p - p₀) ∈ standardBall := fun k => by
      have := hp k
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul]
      norm_num
      linarith
    simp only [comp_apply, hg, ballCompress_of_mem_standardBall one_pos hb]
    congr 1
    rw [smul_smul]
    norm_num

/-- **Straight strands in a tube.**  Let the core of the band `b i₀` run through the tube `π` along
a window `[a, c]` as the curve `P`, whose last coordinate is regular.  Then the bands may be
replaced by bands with the same cores, with the same class in every open set which contains a given
neighbourhood `U` of the bands, such that the band `b i₀` is, along the inner window `[a', c']`, the
strip about `P` which is flat in the direction of the core of the tube.  The bands are as thin as
wanted, and their other parts lie in a given neighbourhood `O` of the other parts of the cores. -/
theorem exists_straight_strand [IsManifold I ∞ M] [T2Space M] (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π tubeLattice) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {U : Opens M} (hU : bandSet b ⊆ U) (i₀ : Fin n)
    {a a' c' c : ℝ} (h1 : a < a') (h2 : a' ≤ c') (h3 : c' < c) (hlt : c - a < 1)
    {P : ℝ → EuclideanSpace ℝ (Fin 3)} (hP : ContDiff ℝ ∞ P)
    (hcore : ∀ τ ∈ Icc a c, b i₀ (τ, 0) = π (P τ))
    (hY : ∀ τ ∈ Icc a c, deriv (fun τ => P τ 2) τ ≠ 0) {p₀ : EuclideanSpace ℝ (Fin 3)}
    (hp₀ : ∀ τ ∈ Icc a c, ∀ k, |P τ k - p₀ k| ≤ 1 / 8) {O : Set M} (hO : IsOpen O)
    (hfar : ∀ (i : Fin n) (τ : ℝ), (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo a' c') → b i (τ, 0) ∈ O)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (w : ℝ), 0 < w ∧ w ≤ ν ∧ IsBandFamily I b' ∧
      (∀ i τ, b' i (τ, 0) = b i (τ, 0)) ∧
      (∀ τ ∈ Icc a' c', ∀ s, b' i₀ (τ, s) =
        π (P τ + (w * StripSurgery.clamp s) • EuclideanSpace.single 0 1)) ∧
      (∀ (i : Fin n) (τ s : ℝ), |s| ≤ 1 → (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo a' c') →
        b' i (τ, s) ∈ O) ∧
      bandSet b' ⊆ U ∧
      ∀ V : Opens M, U ≤ V → setClass o V R A (bandSet b') = setClass o V R A (bandSet b) := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with he₀
  obtain ⟨ψ, hψ, hψi, hψe⟩ := exists_injective_cube hE hπ p₀
  set S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => (16 : ℝ) • (P q.1 - p₀) + (16 * q.2) • e₀ with hSdef
  have hS : ContDiff ℝ ∞ S :=
    (((hP.comp contDiff_fst).sub contDiff_const).const_smul _).add
      ((contDiff_const.mul contDiff_snd).smul contDiff_const)
  have hform : ∀ τ ∈ Icc a c, ∀ t : ℝ, |t| ≤ 1 / 16 → ψ (S (τ, t)) = π (P τ + t • e₀) := by
    intro τ hτ t ht
    rw [← hψe (P τ + t • e₀) fun k => ?_]
    · congr 1
      simp only [hSdef, smul_sub, smul_add, smul_smul]
      abel
    · have h4 : |t * e₀ k| ≤ 1 / 16 := by
        fin_cases k
        · simpa [he₀] using ht
        · simp [he₀]
        · simp [he₀]
      have h5 : (P τ + t • e₀) k - p₀ k = P τ k - p₀ k + t * e₀ k := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h5]
      exact (abs_add_le _ _).trans (by linarith [hp₀ τ hτ k])
  have hSinj : ∀ τ ∈ Icc a c, Injective (fderiv ℝ S (τ, 0)) := fun τ hτ => by
    refine injective_fderiv_strip (κ := fun t => 16 * t) (S := fun τ => (16 : ℝ) • (P τ - p₀))
      (contDiff_const.mul contDiff_id) ((hP.sub contDiff_const).const_smul _) ?_ ?_
    · have e : (fun τ => ((16 : ℝ) • (P τ - p₀)) 2) = fun τ => 16 * (P τ 2 - p₀ 2) := rfl
      rw [e, deriv_const_mul_field, deriv_sub_const]
      exact mul_ne_zero (by norm_num) (hY τ hτ)
    · rw [deriv_const_mul_field, deriv_id'']
      norm_num
  have hcoreψ : ∀ τ ∈ Icc a c, ψ (S (τ, 0)) = b i₀ (τ, 0) := fun τ hτ => by
    rw [hform τ hτ 0 (by simp), zero_smul, add_zero, hcore τ hτ]
  obtain ⟨Φ, δ, hδ, hΦs, hgerm, hΦ0, hΦcore, hΦ1, -⟩ :=
    exists_isBandGerm_window_family hb i₀ hψ hψi h1 h2 h3 hlt hS hcoreψ hSinj
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily_thinBand hΦs fun u _ => hgerm u
  obtain ⟨δ₁, hδ₁, hfar₁⟩ := exists_pos_forall_far_mem (fun i => ((hgerm 1).1 i).continuous)
    (hgerm 1).2.1 i₀ a' c' hO fun i τ hf => by
      rw [hΦcore]
      exact hfar i τ hf
  obtain ⟨δ₂, hδ₂, hU₁⟩ := exists_pos_forall_far_mem (fun i => ((hgerm 1).1 i).continuous)
    (hgerm 1).2.1 i₀ 0 0 U.isOpen fun i τ _ => by
      rw [hΦcore]
      exact hU ⟨i, τ, 0, by simp, rfl⟩
  obtain ⟨w, hw, hwν, hwε, hwδ, hw₁, hw₂, hw32⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ ν ∧ w ≤ ε ∧ w ≤ δ / 2 ∧
      w ≤ δ₁ ∧ w ≤ δ₂ ∧ w ≤ 1 / 32 := by
    refine ⟨min ν (min ε (min (δ / 2) (min δ₁ (min δ₂ (1 / 32))))), ?_, ?_⟩
    · positivity
    · simp only [min_le_iff, le_refl, true_or, or_true, true_and]
  have hb' : IsBandFamily I (thinBand w (Φ 1)) := hthin 1 (right_mem_Icc.2 zero_le_one) w hw hwε
  have hwc : ∀ s, |s| ≤ 1 → |w * s| ≤ w := fun s hs => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le hs
  have hbU : bandSet (thinBand w (Φ 1)) ⊆ U := by
    rintro _ ⟨i, τ, s, hs, rfl⟩
    rw [thinBand_apply]
    exact hU₁ i τ _ ((hwc s hs).trans hw₂) (Or.inr fun k => by simp)
  have hcl : ∀ i τ s, |s| ≤ 1 → clampBand (thinBand w (Φ 1) i) (τ, s) = Φ 1 i (τ, w * s) :=
    fun i τ s hs => by rw [clampBand_apply_of_abs_le _ _ hs, thinBand_apply]
  refine ⟨fun i => clampBand (thinBand w (Φ 1) i), w, hw, hwν, isBandFamily_clampBand hb',
    fun i τ => ?_, fun τ hτ s => ?_, fun i τ s hs hf => ?_, ?_, fun V hUV => ?_⟩
  · exact (hcl i τ 0 (by simp)).trans (by rw [mul_zero, hΦcore])
  · have h4 := StripSurgery.abs_clamp_le s
    have h5 : |w * StripSurgery.clamp s| ≤ 2 * w := by
      rw [abs_mul, abs_of_pos hw]
      nlinarith
    show thinBand w (Φ 1) i₀ (τ, StripSurgery.clamp s) = _
    rw [thinBand_apply, hΦ1 τ hτ _ (by linarith),
      hform τ ⟨h1.le.trans hτ.1, hτ.2.trans h3.le⟩ _ (by linarith)]
  · show clampBand (thinBand w (Φ 1) i) (τ, s) ∈ O
    rw [hcl i τ s hs]
    exact hfar₁ i τ _ ((hwc s hs).trans hw₁) hf
  · rw [bandSet_clampBand]
    exact hbU
  · have h0 : bandSet (thinBand w (Φ 0)) ⊆ bandSet b := by
      rw [hΦ0]
      rintro _ ⟨i, τ, s, hs, rfl⟩
      exact ⟨i, τ, w * s, (hwc s hs).trans (by linarith), (thinBand_apply _ _ _ _ _).symm⟩
    rw [bandSet_clampBand, ← setClass_thinBand hb (hU.trans hUV) hw (by linarith), ← hΦ0]
    refine (setClass_eq_of_family (G := fun u => thinBand w (Φ u)) (fun i => ?_)
      (fun u hu => hthin u hu w hw hwε) ((h0.trans hU).trans hUV) (hbU.trans hUV)
      fun u _ i s => ?_).symm
    · have h4 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, widthAffine 0 w q.2) :=
        contDiff_fst.prodMk ((contDiff_widthAffine 0 w).comp contDiff_snd)
      exact (hΦs i).comp h4.contMDiff
    · rw [thinBand_apply, mul_zero, hΦcore]
      exact hUV (hU ⟨i, s, 0, by simp, rfl⟩)

end FurtherProofs.SkeinFloer

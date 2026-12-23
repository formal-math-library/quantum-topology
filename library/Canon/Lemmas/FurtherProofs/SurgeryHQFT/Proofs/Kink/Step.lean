/-
A kink in a loose graph braid changes one twist or one framing defect by one.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.PortSlots
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.LooseArc
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Move
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Pull
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Stages
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Word

/-!
# The step of a kink

A loose graph braid is moved one slot away from the axis, brought to a loop with an arc next to
the axis, the arc is turned once more about the axis and the result is brought to the drawing of
the word with the kink, while the box of the coupons is translated rigidly.  On an arc this
changes its twist by the sign chosen, on a component of the link its framing defect; nothing else
changes.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_loopChange`: changes of angle of loops.
* `FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_kinkStep_arc`: the step on an arc.
* `FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_kinkStep_link`: the step on a component of the link.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open Braid Braid.ClosedBraid IsotopyExtension FieldTheoryResults.Orbifold
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- An injective map that takes a drawn strand onto another one by an increasing change of angle
takes the drawn loop onto the other one by a change of parameters of degree one. -/
theorem exists_loopChange {n M : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (M - 1) × Bool)} {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : Injective h) {i : Fin n} {i' : Fin M} {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hd : ∀ θ, 0 < deriv Ψ θ)
    (he : ∀ θ, h (drawnStrand w i θ) = drawnStrand w' i' (Ψ θ)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
      (∀ t, f (t + 2 * Real.pi) = f t + 2 * Real.pi) ∧
      ∀ t, h (drawnLoop w i t) = drawnLoop w' i' (f t) := by
  have hpi := Real.two_pi_pos
  set p := minimalPeriod (strandPerm w) i with hpdef
  set p' := minimalPeriod (strandPerm w') i' with hpdef'
  have hp : 0 < p := minimalPeriod_pos _ i
  have hp' : 0 < p' := minimalPeriod_pos _ i'
  have hmono : StrictMono Ψ := strictMono_of_deriv_pos hd
  have hper : ∀ θ, Ψ (θ + p * (2 * Real.pi)) = Ψ θ + p' * (2 * Real.pi) := fun θ => by
    have e : drawnStrand w' i' (Ψ (θ + p * (2 * Real.pi))) = drawnStrand w' i' (Ψ θ) := by
      rw [← he, ← he, show (p : ℝ) = ((p : ℤ) : ℝ) by simp, drawnStrand_add_int, zpow_natCast,
        hpdef, pow_minimalPeriod_apply]
    obtain ⟨j, hj, hjk⟩ := (drawnStrand_eq_iff w').1 e
    obtain ⟨l, rfl⟩ := minimalPeriod_dvd_of_zpow_apply _ i' hjk
    have hlt : θ < θ + p * (2 * Real.pi) := by
      have : (0 : ℝ) < p := by exact_mod_cast hp
      nlinarith
    have hl0 : (0 : ℝ) < l := by
      have := hmono hlt
      rw [hj] at this
      push_cast at this
      rw [← hpdef'] at this
      have h0 : (0 : ℝ) < p' := by exact_mod_cast hp'
      by_contra hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos h0 hpi).le (not_lt.1 hn)]
    have hl : (0 : ℤ) < l := by exact_mod_cast hl0
    rcases eq_or_lt_of_le (show 1 ≤ l by omega) with rfl | h2
    · rw [hj, ← hpdef']
      push_cast
      ring
    · exfalso
      have h2' : (2 : ℝ) ≤ l := by exact_mod_cast h2
      have h0 : (0 : ℝ) < p' := by exact_mod_cast hp'
      obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hlt.le hΨ.continuous.continuousOn
        (show Ψ θ + (p' : ℝ) * (2 * Real.pi) ∈ Icc (Ψ θ) (Ψ (θ + p * (2 * Real.pi))) by
          rw [hj, ← hpdef']
          push_cast
          constructor <;> nlinarith [mul_pos h0 hpi])
      have e' : h (drawnStrand w i x) = h (drawnStrand w i θ) := by
        rw [he, he, hxe, show (p' : ℝ) = ((p' : ℤ) : ℝ) by simp, drawnStrand_add_int, zpow_natCast,
          hpdef', pow_minimalPeriod_apply]
      obtain ⟨m, hm, hmk⟩ := (drawnStrand_eq_iff w).1 (hh e')
      obtain ⟨l', rfl⟩ := minimalPeriod_dvd_of_zpow_apply _ i hmk
      rw [← hpdef] at hm
      push_cast at hm
      have hp1 : (0 : ℝ) < p := by exact_mod_cast hp
      have hx0 : θ < x := hmono.lt_iff_lt.1 (by rw [hxe]; nlinarith)
      have hx1 : x < θ + p * (2 * Real.pi) := hmono.lt_iff_lt.1 (by
        rw [hxe, hj, ← hpdef']; push_cast; nlinarith [mul_pos h0 hpi])
      have hl1 : (0 : ℝ) < l' := by
        by_contra hn
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hp1 hpi).le (not_lt.1 hn)]
      have hl2 : (l' : ℝ) < 1 := by
        by_contra hn
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hn) (mul_pos hp1 hpi).le]
      have a1 : (0 : ℤ) < l' := by exact_mod_cast hl1
      have a2 : l' < (1 : ℤ) := by exact_mod_cast hl2
      omega
  have hp1 : (p' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp'.ne'
  refine ⟨fun t => Ψ (p * t) / p', (hΨ.comp (contDiff_const.mul contDiff_id)).div_const _,
    fun t => ?_, fun t => ?_, fun t => ?_⟩
  · show 0 < deriv (fun t => (Ψ ∘ fun t => (p : ℝ) * t) t / (p' : ℝ)) t
    rw [((((hΨ.differentiable (by simp)) _).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_mul (p : ℝ))).div_const (p' : ℝ)).deriv]
    have := hd ((p : ℝ) * t)
    positivity
  · simp only
    rw [mul_add, hper]
    field_simp
  · rw [drawnLoop_eq_drawnStrand, drawnLoop_eq_drawnStrand, he, ← hpdef']
    congr 1
    rw [← hpdef]
    field_simp

/-- Two differentiable curves equal over `[0, 1]` have equal velocities there. -/
theorem deriv_eq_of_eqOn_Icc {f g : ℝ → EuclideanSpace ℝ (Fin 3)} (h : EqOn f g (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv f t = deriv g t :=
  (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt
    (hg.hasDerivAt.hasDerivWithinAt.congr_of_mem (fun _ hs => h hs) ht)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

namespace GraphBraid

open Exact

/-- **A kink on the strand through the slot `k`.**  The arcs whose turns miss `k` keep their
twists, one that starts at `k` gains `s`, and the defect gains `s` on a component through `k`. -/
theorem exists_kinkStep (Q : GraphBraid P) (hQ : Q.IsLoose) {m : P.graph.Arc → ℤ}
    (hm : ∀ a, Q.HasTwist a (m a)) (k : Fin Q.slots) (s : ℤˣ) {δ : P.graph.Arc → ℤ}
    (hδ : ∀ a, ((∀ i < Q.turns a, (strandPerm Q.word ^ i) (Q.slot a) ≠ k) ∧ δ a = 0) ∨
      (Q.slot a = k ∧ δ a = (s : ℤ))) :
    ∃ Q' : GraphBraid P, Q'.IsLoose ∧ (∀ a, Q'.HasTwist a (m a + δ a)) ∧
      ∃ h : Q'.components = Q.components, ∀ c, Q'.framingDefect c = Q.framingDefect (Fin.cast h c) +
        if (strandPerm Q.word).SameCycle (Q.componentSlot (Fin.cast h c)) k then (s : ℤ)
        else 0 := by
  classical
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  set hi : ℝ := (Q.slots : ℝ) - Q.first + 3 / 2 with hhi
  have hfg : (Q.first : ℝ) + P.ports ≤ Q.slots := by exact_mod_cast Q.first_add_ports
  have hlo : 3 / 2 ≤ hi - P.ports := by rw [hhi]; linarith
  let σ : Fin P.ports → Fin Q.slots := fun j =>
    ⟨Q.first + j.val, by have := Q.first_add_ports; have := j.isLt; omega⟩
  set b : Bool := decide (s = -1) with hb
  have hsb : (if b then (1 : ℤ) else -1) = -(s : ℤ) := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hb]
  obtain ⟨w', r₁, z₁, r', z', Ψ, hom, hom', hst₀, hst₁, hst₂, hst₃, hkl, hdiag, hΨ, hΨp, hΨl, hΨk,
      hΨi, hwin, hder⟩ :=
    exists_kinkedDrawing Q.word k b (σ := σ) hlo (fun j => by
      simp only [σ, hhi]; push_cast; ring) fun i hi' hm => by
      rw [hhi] at hm
      by_cases h : i.val < Q.first
      · have : (i.val : ℝ) + 1 ≤ Q.first := by exact_mod_cast h
        linarith [hm.2]
      · by_cases h' : i.val < Q.first + P.ports
        · exact hi' ⟨⟨i.val - Q.first, by omega⟩, Fin.ext (by simp only [σ]; omega)⟩
        · have : (Q.first : ℝ) + P.ports ≤ i.val := by exact_mod_cast not_lt.1 h'
          linarith [hm.1]
  -- the four stages
  obtain ⟨A, d, hA, hds, hdp, -, hAe, hdx⟩ := exists_shift_outwards
  obtain ⟨B, hBi, hBK, hB1, hBm⟩ :=
    exists_braidedMove_of_restHomotopic (by linarith) hom hst₀ hst₁
  obtain ⟨C, hCi, hCK, hC1, hC2, hCr, hCd⟩ := exists_pull hom.right.1 k (fun i => (hΨ i).1) hΨp
    hΨi hwin hder
  obtain ⟨D, hDi, hDK, hD1, hDm⟩ :=
    exists_braidedMove_of_restHomotopic (by linarith) hom' hst₂ hst₃
  let H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun u x => D u (C u (B u (A u x)))
  have hH : IsAmbientIsotopyRel ∅ H := ((hA.comp hBi).comp hCi).comp hDi
  have hHinj : Injective (H 1) := by
    obtain ⟨⟨_, -, hl, -⟩, -⟩ := hH.2.2 1
    exact hl.injective
  have hdd : ∀ {H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      IsAmbientIsotopyRel ∅ H → ∀ u, Differentiable ℝ (H u) := fun h u =>
    (h.1.comp (contDiff_prodMk_right u)).differentiable (by simp)
  have hd1 : ∀ x : ℝ, 1 / 4 ≤ x → d 1 x = x + 1 := fun x hx => by
    rw [hdx 1 x hx, Real.smoothTransition.one]
  have hrd : ∀ i θ, 1 ≤ (pagePos Q.slots (drawnPoint Q.word i θ)).1 := fun i θ => by
    simp only [pagePos]; linarith [(drawnPoint_re_mem Q.word i θ).2]
  have hA1 : ∀ i θ, A 1 (drawnStrand Q.word i θ) =
      cyl ((pagePos Q.slots (drawnPoint Q.word i θ)).1 + 1,
        (pagePos Q.slots (drawnPoint Q.word i θ)).2) θ := fun i θ => by
    rw [drawnStrand, spacePoint, hAe 1 _ _ (by linarith [hrd i θ]), hd1 _ (by linarith [hrd i θ])]
  have hC1' : ∀ i θ, C 1 (cyl (r₁ i θ, z₁ i θ) θ) =
      cyl (r' i.castSucc (Ψ i θ), z' i.castSucc (Ψ i θ)) (Ψ i θ) := fun i θ => by
    rw [hC1, (hΨl i θ).1, (hΨl i θ).2]
  have hstrand : ∀ i θ,
      H 1 (drawnStrand Q.word i θ) = drawnStrand w' i.castSucc (Ψ i θ) := fun i θ => by
    show D 1 (C 1 (B 1 (A 1 _))) = _
    rw [hA1, hB1, hC1', hD1]
    rfl
  -- near the standing strands
  have hfix : ∀ x₁ ∈ Icc (hi - P.ports + 1 / 16) (hi - 1 / 16), ∀ y θ : ℝ, |y| ≤ 1 / 4 →
      |θ| ≤ 5 * Real.pi / 16 → ∀ u, B u (cyl (x₁, y) θ) = cyl (x₁, y) θ ∧
        C u (cyl (x₁, y) θ) = cyl (x₁, y) θ ∧ D u (cyl (x₁, y) θ) = cyl (x₁, y) θ := by
    intro x₁ hx₁ y θ hy hθ u
    have hmem : cyl (x₁, y) θ ∈ restBox P.ports hi :=
      ⟨((x₁, y), θ), ⟨⟨hx₁, abs_le.1 hy⟩, abs_le.1 hθ⟩, rfl⟩
    refine ⟨hBK u hmem, hCK u ?_, hDK u hmem⟩
    show (5 / 4 : ℝ) ^ 2 ≤ _
    rw [cyl_sq_add_sq]
    have : (5 / 4 : ℝ) ≤ x₁ := by linarith [hx₁.1]
    nlinarith
  have hbox : ∀ c, ∀ᶠ q in 𝓝ˢ box,
      H 1 (drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) q) =
        drawnCoupon (Q.slots + 1) (Q.first + P.portStart c) (P.graph.size c) q := fun c => by
    set xq : ℝ × ℝ × ℝ → ℝ := fun q =>
      ((Q.first + P.portStart c : ℕ) : ℝ) - 3 / 8 + q.1 * ((P.graph.size c : ℝ) - 1 / 4) with hxq
    let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
      ((Q.slots : ℝ) + 1 - xq q, q.2.2 / 8, Real.pi / 4 * (1 - 2 * q.2.1))
    have hF : Continuous F := by simp only [F, xq]; fun_prop
    refine mem_nhdsSet_iff_exists.2 ⟨F ⁻¹' (Ioo (hi - P.ports + 1 / 16) (hi - 1 / 16) ×ˢ
      Ioo (-(1 / 4) : ℝ) (1 / 4) ×ˢ Ioo (-(5 * Real.pi / 16)) (5 * Real.pi / 16)),
      (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage hF, ?_, ?_⟩
    · rintro q ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩, hz0, hz1⟩
      have hle : (P.portStart c : ℝ) + P.graph.size c ≤ P.ports := by
        exact_mod_cast P.portStart_add_size_le_ports c
      have hs : (1 : ℝ) ≤ P.graph.size c := by exact_mod_cast P.graph.size_pos c
      have h0 : (0 : ℝ) ≤ P.portStart c := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ (P.graph.size c : ℝ) - 1 / 4 by linarith)
      have h2 := mul_nonneg hs0 (show 0 ≤ (P.graph.size c : ℝ) - 1 / 4 by linarith)
      simp only [F, xq, mem_preimage, mem_prod, mem_Ioo, hhi]
      push_cast
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> nlinarith
    · rintro q ⟨hx, hy, hθ⟩
      simp only [F] at hx hy hθ
      have hx' : 1 / 4 ≤ (Q.slots : ℝ) - xq q := by linarith [hx.1]
      have key := hfix _ (Ioo_subset_Icc_self hx) (q.2.2 / 8) (Real.pi / 4 * (1 - 2 * q.2.1))
        (abs_le.2 ⟨hy.1.le, hy.2.le⟩) (abs_le.2 ⟨hθ.1.le, hθ.2.le⟩) 1
      have e : ∀ (N : ℕ), drawnCoupon N (Q.first + P.portStart c) (P.graph.size c) q =
          cyl ((N : ℝ) - xq q, q.2.2 / 8) (Real.pi / 4 * (1 - 2 * q.2.1)) := fun N => by
        simp [drawnCoupon, spacePoint, pagePos, xq]
      show D 1 (C 1 (B 1 (A 1 _))) = _
      rw [e, e, hAe 1 _ _ (by linarith), hd1 _ hx',
        show (Q.slots : ℝ) - xq q + 1 = (Q.slots : ℝ) + 1 - xq q by ring, key.1, key.2.1, key.2.2]
      push_cast
      ring_nf
  have hM : Q.slots ≤ Q.slots + 1 := Nat.le_succ _
  obtain ⟨Q', hQ', -, -, harc, hc, hdef⟩ := exists_move Q hQ hM w' hH hbox
    (fun i => exists_loopChange hHinj (hΨ i).1 (hΨ i).2 (hstrand i)) fun i => by
      induction i using Fin.lastCases with
      | last => exact ⟨k, ⟨1, by rw [zpow_one]; exact hkl⟩⟩
      | cast j => exact ⟨j, .refl _ _⟩
  refine ⟨Q', hQ', fun a => ?_, hc, fun c => ?_⟩
  swap
  · rw [hdef, framingDefect,
      show (Q.componentSlot (Fin.cast hc c)).castLE hM = (Q.componentSlot (Fin.cast hc c)).castSucc
        from rfl, hdiag]
    split_ifs with hs hb'
    · rw [if_pos hb'] at hsb; linarith
    · rw [if_neg hb'] at hsb; linarith
    · ring
  -- the middle line of the arc as a swept curve
  obtain ⟨τ, hτ, hτd, hτ0, hτ1, hτe⟩ := hQ a
  set φa : ℝ → ℝ := fun t => drawnAngle (Q.turns a) (1 - τ t) with hφa
  have hφs : ContDiff ℝ ∞ φa := (contDiff_drawnAngle _).comp (contDiff_const.sub hτ)
  have hφd : ∀ t, deriv φa t < 0 := fun t => by
    rw [show φa = drawnAngle (Q.turns a) ∘ fun t => 1 - τ t from rfl,
      ((((contDiff_drawnAngle (Q.turns a)).differentiable (by simp)) _).hasDerivAt.comp t
        (((hτ.differentiable (by simp)) t).hasDerivAt.const_sub 1)).deriv]
    exact mul_neg_of_pos_of_neg (deriv_drawnAngle_pos (Q.turns_pos a) _) (neg_lt_zero.2 (hτd t))
  have hφ1 : φa 1 = Real.pi / 4 := by simp [hφa, hτ1, SurgeryHQFT.drawnAngle_zero]
  have hφ0 : φa 0 = -(Real.pi / 4) + 2 * Real.pi * Q.turns a := by
    simp [hφa, hτ0, SurgeryHQFT.drawnAngle_one]
  have hanti : StrictAnti φa := strictAnti_of_deriv_neg hφd
  let g₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => drawnStrand Q.word (Q.slot a) (φa t)
  have hg₀ : ContDiff ℝ ∞ g₀ := (contDiff_drawnStrand _ _).comp hφs
  obtain ⟨U, hU, hbU, hUs, -, hUd⟩ := exists_domain_spaceBox (Q.isSpaceBox_arc a)
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box := fun t ht =>
    ⟨by norm_num, ht, by norm_num⟩
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, Q.arc a (1 / 2, t, 0) = g₀ t := fun t ht => by
    rw [hτe t ht, drawnArc_mid]
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (Q.arc a) (1 / 2, t, 0) := fun t ht =>
    (hUs.contDiffAt (hU.mem_nhds (hbU (hmid t ht)))).differentiableAt (by simp)
  have hcd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => Q.arc a (1 / 2, s, 0))
      (fderiv ℝ (Q.arc a) (1 / 2, t, 0) (0, 1, 0)) t := fun t ht =>
    (hdiff t ht).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ))))
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, deriv g₀ t = fderiv ℝ (Q.arc a) (1 / 2, t, 0) (0, 1, 0) :=
    fun t ht => by
      rw [deriv_eq_of_eqOn_Icc (fun s hs => (hline s hs).symm) ht
        ((hg₀.differentiable (by simp)) t) (hcd t ht).differentiableAt, (hcd t ht).deriv]
  let W₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => fderiv ℝ (Q.arc a) (1 / 2, t, 0) (0, 0, 1)
  have h₀ : IsTwistedField g₀ W₀ (m a) := by
    refine ⟨hg₀,
      ((hUs.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).comp
      (by fun_prop) fun t ht => hbU (hmid t ht), fun t ht r e => ?_,
      IsTwist.congr (hm a) (fun t ht => (hv t ht).trans (hcd t ht).deriv.symm) fun t _ => rfl⟩
    simp only [W₀, hv t ht, ← map_smul] at e
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hUd _ (hbU (hmid t ht)) e)
  -- at its ends the strand stands
  have hslot : ∀ a' : P.graph.Arc, (Q.first : ℝ) ≤ (Q.slot a').val ∧
      ((Q.slot a').val : ℝ) + 1 ≤ Q.first + P.ports := fun a' => by
    have h1 := Q.slot_eq a'
    have h2 := P.portStart_add_size_le_ports a'.1
    have h3 := a'.2.isLt
    exact ⟨by exact_mod_cast (show Q.first ≤ (Q.slot a').val by omega),
      by exact_mod_cast (show (Q.slot a').val + 1 ≤ Q.first + P.ports by omega)⟩
  have hend : ∀ t : ℝ, t = 0 ∨ t = 1 → ∃ (r : ℤ) (x₀ : ℝ),
      |φa t - r * (2 * Real.pi)| < 5 * Real.pi / 16 ∧ 1 / 4 ≤ x₀ ∧
      x₀ + 1 ∈ Icc (hi - P.ports + 1 / 16) (hi - 1 / 16) ∧
      ∀ᶠ u in 𝓝 t, g₀ u = cyl (x₀, 0) (φa u) := by
    intro t ht
    obtain ⟨r, a', hr, hk', hφt⟩ : ∃ (r : ℤ) (a' : P.graph.Arc), (|φa t - r * (2 * Real.pi)| <
        5 * Real.pi / 16) ∧ (strandPerm Q.word ^ r) (Q.slot a) = Q.slot a' ∧
        |φa t - r * (2 * Real.pi)| < Real.pi / 2 := by
      rcases ht with rfl | rfl
      · refine ⟨(Q.turns a : ℤ), P.graph.perm a, ?_, by rw [zpow_natCast, Q.turns_end], ?_⟩ <;>
        · rw [hφ0, abs_lt]
          push_cast
          constructor <;> linarith
      · refine ⟨0, a, ?_, by simp, ?_⟩ <;>
        · rw [hφ1, abs_lt]
          push_cast
          constructor <;> linarith
    refine ⟨r, (Q.slots : ℝ) - (Q.slot a').val, hr, ?_, ⟨?_, ?_⟩, ?_⟩
    · linarith [(hslot a').2]
    · rw [hhi]; linarith [(hslot a').2]
    · rw [hhi]; linarith [(hslot a').1]
    · filter_upwards [((hφs.continuous.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const hφt : ∀ᶠ u in 𝓝 t, |φa u - r * (2 * Real.pi)| < Real.pi / 2)] with u
        (hu : |φa u - r * (2 * Real.pi)| < Real.pi / 2)
      have e := drawnStrand_add_int Q.word (Q.slot a) (φa u - r * (2 * Real.pi)) r
      rw [sub_add_cancel, hk', drawnStrand_of_abs_le _ _ hu.le] at e
      rw [show g₀ u = _ from e]
      conv_rhs => rw [← sub_add_cancel (φa u) (r * (2 * Real.pi)), cyl_add_int_mul_two_pi]
  -- curves that agree with the standing strand one slot farther out
  let Stands : (ℝ → EuclideanSpace ℝ (Fin 3)) → Prop := fun g => ∀ t : ℝ, t = 0 ∨ t = 1 →
    ∃ (r : ℤ) (x₁ : ℝ), |φa t - r * (2 * Real.pi)| < 5 * Real.pi / 16 ∧
      x₁ ∈ Icc (hi - P.ports + 1 / 16) (hi - 1 / 16) ∧ ∀ᶠ u in 𝓝 t, g u = cyl (x₁, 0) (φa u)
  have hstay : ∀ {g : ℝ → EuclideanSpace ℝ (Fin 3)}
      {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}, Stands g →
      (∀ x₁ ∈ Icc (hi - P.ports + 1 / 16) (hi - 1 / 16), ∀ y θ : ℝ, |y| ≤ 1 / 4 →
        |θ| ≤ 5 * Real.pi / 16 → f (cyl (x₁, y) θ) = cyl (x₁, y) θ) → Stands (f ∘ g) := by
    intro g f hg hf t ht
    obtain ⟨r, x₁, hr, hx₁, he⟩ := hg t ht
    refine ⟨r, x₁, hr, hx₁, ?_⟩
    filter_upwards [he, ((hφs.continuous.sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const hr : ∀ᶠ u in 𝓝 t, |φa u - r * (2 * Real.pi)| < 5 * Real.pi / 16)]
      with u hu (hu' : |φa u - r * (2 * Real.pi)| < 5 * Real.pi / 16)
    rw [Function.comp_apply, hu, ← sub_add_cancel (φa u) (r * (2 * Real.pi)),
      cyl_add_int_mul_two_pi,
      hf x₁ hx₁ 0 _ (by norm_num) hu'.le]
  have hup : ∀ {g W : ℝ → EuclideanSpace ℝ (Fin 3)}
      {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ g →
      IsAmbientIsotopyRel ∅ f → Stands g →
      (∀ x₁ ∈ Icc (hi - P.ports + 1 / 16) (hi - 1 / 16), ∀ y θ : ℝ, |y| ≤ 1 / 4 →
        |θ| ≤ 5 * Real.pi / 16 → ∀ u, f u (cyl (x₁, y) θ) = cyl (x₁, y) θ) →
      ∀ u, ∀ t : ℝ, t = 0 ∨ t = 1 →
      (‖normalCoord (deriv g t) (EuclideanSpace.single 2 1) (W t)‖ : ℂ) =
        normalCoord (deriv g t) (EuclideanSpace.single 2 1) (W t) →
      (‖normalCoord (deriv (f u ∘ g) t) (EuclideanSpace.single 2 1)
          (fderiv ℝ (f u) (g t) (W t))‖ : ℂ) =
        normalCoord (deriv (f u ∘ g) t) (EuclideanSpace.single 2 1)
          (fderiv ℝ (f u) (g t) (W t)) := by
    intro g W f hg hf hs hfx u t ht hW
    obtain ⟨r, x₁, hr, hx₁, he⟩ := hs t ht
    exact upright_of_standing hg hφs.continuous.continuousAt hr he (hdd hf u)
      (fun y θ hy hθ => hfx x₁ hx₁ y θ hy hθ u) hW
  -- away from the axis
  have hA' : IsTwistedField (A 1 ∘ g₀) (fun t => fderiv ℝ (A 1) (g₀ t) (W₀ t)) (m a) := by
    refine h₀.map_swept hA (p := fun θ => pagePos Q.slots (drawnPoint Q.word (Q.slot a) θ)) hφs
      (fun t => (hφd t).ne) (fun t => rfl) (fun u => ?_) fun u t ht hW => ?_
    · have hc' := isConfLoop_drawnPoint Q.word
      refine ⟨fun θ => (d u (pagePos Q.slots (drawnPoint Q.word (Q.slot a) θ)).1,
          (pagePos Q.slots (drawnPoint Q.word (Q.slot a) θ)).2),
        ((hds u).comp (hc'.contDiff_r _)).prodMk (hc'.contDiff_z _),
        fun θ => hdp u _ (by linarith [hrd (Q.slot a) θ]),
        fun t _ => Eventually.of_forall fun θ => hAe u _ _ (by linarith [hrd (Q.slot a) θ])⟩
    · obtain ⟨r, x₀, hr, hx₀, -, he⟩ := hend t ht
      exact upright_of_standing (x₁ := d u x₀) hg₀ hφs.continuous.continuousAt hr he (hdd hA u)
        (fun y θ _ _ => hAe u (x₀, y) θ (show 0 < x₀ by linarith)) hW
  have hsA : Stands (A 1 ∘ g₀) := fun t ht => by
    obtain ⟨r, x₀, hr, hx₀, hx₁, he⟩ := hend t ht
    refine ⟨r, x₀ + 1, hr, hx₁, he.mono fun u hu => ?_⟩
    rw [Function.comp_apply, hu, hAe 1 _ _ (show 0 < x₀ by linarith), hd1 _ hx₀]
  -- to the arc next to the axis
  have hB' : IsTwistedField (B 1 ∘ A 1 ∘ g₀)
      (fun t => fderiv ℝ (B 1) (A 1 (g₀ t)) (fderiv ℝ (A 1) (g₀ t) (W₀ t))) (m a) := by
    refine hA'.map_swept hBi
      (p := fun θ => ((pagePos Q.slots (drawnPoint Q.word (Q.slot a) θ)).1 + 1,
        (pagePos Q.slots (drawnPoint Q.word (Q.slot a) θ)).2)) hφs (fun t => (hφd t).ne)
      (fun t => hA1 _ _) (fun u => ?_)
      (hup hA'.1 hBi hsA fun x₁ hx₁ y θ hy hθ u => (hfix x₁ hx₁ y θ hy hθ u).1)
    obtain ⟨R, Z, hRZ, he⟩ := hBm u
    exact ⟨fun θ => (R (Q.slot a) θ, Z (Q.slot a) θ),
      (hRZ.contDiff_r _).prodMk (hRZ.contDiff_z _), fun θ => hRZ.pos _ θ,
      fun t _ => Eventually.of_forall fun θ => he _ θ⟩
  have hsB : Stands (B 1 ∘ A 1 ∘ g₀) :=
    hstay hsA fun x₁ hx₁ y θ hy hθ => (hfix x₁ hx₁ y θ hy hθ 1).1
  have hgB : ∀ t, (B 1 ∘ A 1 ∘ g₀) t =
      cyl (r₁ (Q.slot a) (φa t), z₁ (Q.slot a) (φa t)) (φa t) := fun t => by
    show B 1 (A 1 (drawnStrand Q.word (Q.slot a) (φa t))) = _
    rw [hA1, hB1]
  -- the turn about the axis
  have hc₁ := hom.right.1
  have hrange : ∀ θ ∈ Icc (φa 1) (φa 0), r₁ (Q.slot a) θ ≤ 1 / 2 →
      Q.slot a = k ∧ θ ∈ Icc (14 / 5 : ℝ) (16 / 5) ∧ δ a = (s : ℤ) := by
    intro θ hθ hr
    rw [hφ1, hφ0] at hθ
    obtain ⟨j, hj, hjθ⟩ := hwin _ θ hr
    have h0 : (-1 : ℝ) < j := by nlinarith [hθ.1, hjθ.2]
    have h1 : (j : ℝ) < Q.turns a := by nlinarith [hθ.2, hjθ.1]
    have h0' : -1 < j := by exact_mod_cast h0
    lift j to ℕ using (by omega)
    have h1' : j < Q.turns a := by exact_mod_cast h1
    rw [zpow_natCast] at hj
    rcases hδ a with ⟨hn, -⟩ | ⟨hk, hs⟩
    · exact absurd hj (hn j h1')
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact ⟨hk, by simpa using hjθ, hs⟩
      · exact absurd (hj.trans hk.symm) (Q.turns_between a j hj0 h1' a)
  have hC' : IsTwistedField (C 1 ∘ B 1 ∘ A 1 ∘ g₀) (fun t => fderiv ℝ (C 1) (B 1 (A 1 (g₀ t)))
      (fderiv ℝ (B 1) (A 1 (g₀ t)) (fderiv ℝ (A 1) (g₀ t) (W₀ t)))) (m a + δ a) := by
    have hupC := hup (W := fun t => fderiv ℝ (B 1) (A 1 (g₀ t)) (fderiv ℝ (A 1) (g₀ t) (W₀ t)))
      hB'.1 hCi hsB fun x₁ hx₁ y θ hy hθ u => (hfix x₁ hx₁ y θ hy hθ u).2.1
    have hp := (hc₁.contDiff_r (Q.slot a)).prodMk (hc₁.contDiff_z (Q.slot a))
    have hopen : ∀ u θ, 1 / 2 < r₁ (Q.slot a) θ → ∀ᶠ x in 𝓝 θ,
        C u (cyl (r₁ (Q.slot a) x, z₁ (Q.slot a) x) x) =
          cyl (r₁ (Q.slot a) x, z₁ (Q.slot a) x) x := fun u θ h =>
      ((hc₁.contDiff_r (Q.slot a)).continuous.continuousAt.eventually_const_lt h).mono
        fun x hx => hCr u _ x hx
    by_cases hk : δ a = (s : ℤ) ∧ Q.slot a = k
    · obtain ⟨hs, hk⟩ := hk
      have key := hB'.map_pull hCi hp (fun θ => hc₁.pos _ θ) hφs hφd hgB
        (hΨ (Q.slot a)).1 (hΨ (Q.slot a)).2 (l := 14 / 5) (hi := 16 / 5)
        (by rw [hφ1]; linarith) (by norm_num)
        (by
          rw [hφ0]
          have : (1 : ℝ) ≤ Q.turns a := by exact_mod_cast Q.turns_pos a
          nlinarith)
        (-s) (fun θ hθ => ?_) (fun u θ => hC2 u _ θ)
        (fun u θ hθ hn => hopen u θ (not_le.1 fun h => hn (hrange θ hθ h).2.1))
        (fun θ => hC1 _ θ) (S := step (29 / 10) (31 / 10))
        (contDiff_step _ _).continuous.continuousOn
        (fun θ h => step_of_le (by norm_num) (h.trans (by norm_num)))
        (fun θ h => step_of_ge (by norm_num) (le_trans (by norm_num) h)) (fun θ hθ => ?_) hupC
      · rw [hs]
        rwa [show m a - ((-s : ℤˣ) : ℤ) = m a + (s : ℤ) by push_cast; ring] at key
      · have h := hder θ hθ
        rw [hk]
        have e : (if b then 1 else -1 : ℝ) = (((-s : ℤˣ) : ℤ) : ℝ) := by
          rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hb]
        rwa [e] at h
      · rw [hφ1, hφ0] at hθ
        rw [hk]
        rcases lt_or_ge θ (2 * Real.pi) with h | h
        · exact ⟨0, by rw [hΨk θ (by linarith [hθ.1]) h]; simp⟩
        · have hr : 1 / 2 < r₁ k θ := not_le.1 fun hr => by
            have := (hrange θ (by rw [hφ1, hφ0]; exact hθ) (by rwa [hk])).2.1.2
            linarith
          obtain ⟨j, hj⟩ := hΨi k θ hr
          refine ⟨j - 1, ?_⟩
          rw [hj, step_of_ge (by norm_num) (by linarith)]
          push_cast
          ring
    · have hδ0 : δ a = 0 := (hδ a).elim (fun h => h.2) fun h => absurd ⟨h.2, h.1⟩ hk
      rw [hδ0, add_zero]
      refine hB'.map_swept hCi (p := fun θ => (r₁ (Q.slot a) θ, z₁ (Q.slot a) θ)) hφs
        (fun t => (hφd t).ne) hgB (fun u => ⟨_, hp, fun θ => hc₁.pos _ θ, fun t ht =>
          hopen u _ (not_le.1 fun h => ?_)⟩) hupC
      obtain ⟨hk', -, hs'⟩ := hrange _ ⟨hanti.antitone ht.2, hanti.antitone ht.1⟩ h
      exact hk ⟨hs', hk'⟩
  have hsC : Stands (C 1 ∘ B 1 ∘ A 1 ∘ g₀) :=
    hstay hsB fun x₁ hx₁ y θ hy hθ => (hfix x₁ hx₁ y θ hy hθ 1).2.1
  -- onto the new drawing
  have hD' : IsTwistedField (D 1 ∘ C 1 ∘ B 1 ∘ A 1 ∘ g₀)
      (fun t => fderiv ℝ (D 1) (C 1 (B 1 (A 1 (g₀ t)))) (fderiv ℝ (C 1) (B 1 (A 1 (g₀ t)))
        (fderiv ℝ (B 1) (A 1 (g₀ t)) (fderiv ℝ (A 1) (g₀ t) (W₀ t))))) (m a + δ a) := by
    refine hC'.map_swept hDi (p := fun θ => (r' (Q.slot a).castSucc θ, z' (Q.slot a).castSucc θ))
      (φ := Ψ (Q.slot a) ∘ φa) ((hΨ _).1.comp hφs) (fun t => ?_) (fun t => ?_) (fun u => ?_)
      (hup hC'.1 hDi hsC fun x₁ hx₁ y θ hy hθ u => (hfix x₁ hx₁ y θ hy hθ u).2.2)
    · rw [deriv_comp t (((hΨ _).1.differentiable (by simp)) _)
        ((hφs.differentiable (by simp)) t)]
      exact mul_ne_zero ((hΨ _).2 _).ne' (hφd t).ne
    · show C 1 (B 1 (A 1 (drawnStrand Q.word (Q.slot a) (φa t)))) = _
      rw [hA1, hB1, hC1']
      rfl
    · obtain ⟨R, Z, hRZ, he⟩ := hDm u
      exact ⟨fun θ => (R (Q.slot a).castSucc θ, Z (Q.slot a).castSucc θ),
        (hRZ.contDiff_r _).prodMk (hRZ.contDiff_z _), fun θ => hRZ.pos _ θ,
        fun t _ => Eventually.of_forall fun θ => he _ θ⟩
  -- read on the new arc
  obtain ⟨U', hU', hbU', hUs', -⟩ := Q'.isSpaceBox_arc a
  refine IsTwist.congr hD'.2.2.2 (fun t ht => ?_) fun t ht => ?_
  · refine deriv_eq_of_eqOn_Icc (fun s hs => ?_) ht
      (DifferentiableAt.comp t ((hUs'.contDiffAt (hU'.mem_nhds (hbU' (hmid t ht)))).differentiableAt
        (by simp)) (by fun_prop)) ((hD'.1.differentiable (by simp)) t)
    show Q'.arc a (1 / 2, s, 0) = _
    rw [(harc a).self_of_nhdsSet _ (hmid s hs), hline s hs]
    rfl
  · show fderiv ℝ (Q'.arc a) (1 / 2, t, 0) (0, 0, 1) = _
    have hev : Q'.arc a =ᶠ[𝓝 ((1 / 2, t, 0) : ℝ × ℝ × ℝ)] H 1 ∘ Q.arc a :=
      (harc a).filter_mono (nhds_le_nhdsSet (hmid t ht))
    rw [hev.fderiv_eq,
      fderiv_comp _ (hdd hH 1 _) (hdiff t ht)]
    simp only [ContinuousLinearMap.comp_apply, hline t ht, W₀]
    have hch := ((hdd hDi 1 _).hasFDerivAt.comp (g₀ t) ((hdd hCi 1 _).hasFDerivAt.comp (g₀ t)
      ((hdd hBi 1 _).hasFDerivAt.comp (g₀ t) (hdd hA 1 (g₀ t)).hasFDerivAt)))
    rw [show H 1 = D 1 ∘ C 1 ∘ B 1 ∘ A 1 from rfl, hch.fderiv]
    rfl

/-- **A kink on an arc** changes its twist by `s` and nothing else. -/
theorem exists_kinkStep_arc (Q : GraphBraid P) (hQ : Q.IsLoose) {m : P.graph.Arc → ℤ}
    (hm : ∀ a, Q.HasTwist a (m a)) (a₀ : P.graph.Arc) (s : ℤˣ) :
    ∃ Q' : GraphBraid P, Q'.IsLoose ∧
      (∀ a, Q'.HasTwist a (m a + if a = a₀ then (s : ℤ) else 0)) ∧
      ∃ h : Q'.components = Q.components,
        ∀ c, Q'.framingDefect c = Q.framingDefect (Fin.cast h c) := by
  obtain ⟨Q', hQ', ht, h, hd⟩ := Q.exists_kinkStep hQ hm (Q.slot a₀) s
    (δ := fun a => if a = a₀ then (s : ℤ) else 0) fun a => by
      by_cases ha : a = a₀
      · exact Or.inr ⟨by rw [ha], if_pos ha⟩
      · refine Or.inl ⟨fun i hi e => ?_, if_neg ha⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact ha (Q.slot_injective (by simpa using e))
        · exact Q.turns_between a i hi0 hi a₀ e
  refine ⟨Q', hQ', ht, h, fun c => ?_⟩
  rw [hd, if_neg (Q.componentSlot_off _ a₀), add_zero]

/-- **A kink on a component of the link** changes its framing defect by `s` and nothing else. -/
theorem exists_kinkStep_link (Q : GraphBraid P) (hQ : Q.IsLoose) {m : P.graph.Arc → ℤ}
    (hm : ∀ a, Q.HasTwist a (m a)) (c₀ : Fin Q.components) (s : ℤˣ) :
    ∃ Q' : GraphBraid P, Q'.IsLoose ∧ (∀ a, Q'.HasTwist a (m a)) ∧
      ∃ h : Q'.components = Q.components, ∀ c, Q'.framingDefect c =
        Q.framingDefect (Fin.cast h c) + if Fin.cast h c = c₀ then (s : ℤ) else 0 := by
  obtain ⟨Q', hQ', ht, h, hd⟩ := Q.exists_kinkStep hQ hm (Q.componentSlot c₀) s
    (δ := fun _ => 0) fun a => Or.inl ⟨fun i _ e => Q.componentSlot_off c₀ a
      (Equiv.Perm.SameCycle.symm ⟨(i : ℤ), by rw [zpow_natCast]; exact e⟩), rfl⟩
  refine ⟨Q', hQ', fun a => by simpa using ht a, h, fun c => ?_⟩
  rw [hd]
  by_cases e : Fin.cast h c = c₀
  · rw [if_pos e, if_pos (e ▸ Equiv.Perm.SameCycle.refl _ _)]
  · rw [if_neg e, if_neg fun hc => e (Q.componentSlot_unique _ _ hc)]

end GraphBraid

end FieldTheoryResults.SurgeryHQFT

end

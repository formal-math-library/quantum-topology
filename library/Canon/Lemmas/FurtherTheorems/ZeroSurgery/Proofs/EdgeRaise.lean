/-
A free turn raised near the edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FamilyLevel
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FreeTurn

/-!
# Turns raised near the edge

A free turn is `-c` near the edge. Raised there to `c` it still turns the sheet into a sheet, and
the new sheet is a copy of the old one.

## Main definitions

* `FurtherTheorems.ZeroSurgery.edgeRaise`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isSheet_edgeRaise`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {u : N → ℝ} {c r : ℝ}

/-- The function `u` raised by `2 * c` up to the height `r / 3`, and not from `2 * r / 3` on. -/
def edgeRaise (P : Piece N) (u : N → ℝ) (c r : ℝ) (x : N) : ℝ :=
  u x + 2 * c * Real.smoothTransition (2 - 3 * (P.height x / r))

/-- A turned value depends smoothly on the value and on the turn. -/
private theorem contDiff_mul_exp :
    ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * (Circle.exp (2 * π * p.2) : ℂ) := by
  simp only [Circle.coe_exp]
  exact contDiff_fst.mul (((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- Near the edge the sheets of all small constant turns are transversal to the levels of the
height. -/
theorem exists_surjective_turnedMap (hφ : P.IsSheet φ) : ∃ s > (0 : ℝ), ∀ η, |η| < s →
    ∀ x ∈ P.side, P.height x < s → turnedMap φ η x = 1 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (turnedMap φ η y).im)) x) := by
  have hT : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun q : N × ℝ => turnedMap φ q.2 q.1 :=
    (contDiff_mul_exp.contMDiff.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk_space
      contMDiff_snd.neg)).congr fun q => by
        simp only [turnedMap, comp_apply, mul_neg]
  have hK : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : N × ℝ => (P.height q.1, (turnedMap φ q.2 q.1).im) :=
    (P.isCompactSide.contMDiff.comp contMDiff_fst).prodMk_space
      (Complex.imCLM.contDiff.contMDiff.comp hT)
  set S : Set (N × ℝ) := {q | Surjective
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (turnedMap φ q.2 y).im)) q.1)}
  have h0 : turnedMap φ 0 = φ := funext fun x => by simp [turnedMap]
  obtain ⟨s, hs, h⟩ := (((P.isCompact_side.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).diff
    isOpen_interior : IsCompact (P.side ×ˢ Icc (-1 : ℝ) 1 \ interior S))).exists_forall_le'
      (f := fun q => max (max |q.2| (P.height q.1)) ‖turnedMap φ q.2 q.1 - 1‖) (a := 0)
      (((continuous_snd.abs.max (P.continuous_height.comp continuous_fst)).max
        (hT.continuous.sub continuous_const).norm).continuousOn) fun q hq => by
    by_contra hn
    obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 hn)
    obtain ⟨h3, h4⟩ := max_le_iff.1 h1
    obtain ⟨x, η⟩ := q
    obtain rfl : η = 0 := abs_nonpos_iff.1 h3
    refine hq.2 (mem_interior_iff_mem_nhds.2 (eventually_surjective_slice isOpen_univ
      hK.contMDiffOn (mem_univ _) ?_))
    have hx : turnedMap φ 0 x = 1 := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
    show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (turnedMap φ 0 y).im)) x)
    rw [h0] at hx ⊢
    exact hφ.transverse x (le_antisymm h4 hq.1.1) hx
  refine ⟨min s 1, lt_min hs one_pos, fun η hη x hx hxs h1 => ?_⟩
  by_contra hn
  refine (h (x, η) ⟨⟨hx, abs_le.1 (hη.le.trans (min_le_right _ _))⟩,
    fun hi => hn (interior_subset hi)⟩).not_gt ?_
  rw [h1, sub_self, norm_zero]
  exact max_lt (max_lt (hη.trans_le (min_le_left _ _)) (hxs.trans_le (min_le_left _ _))) hs

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A free turn raised near the edge by a part of the full amount turns the sheet into a sheet. -/
private theorem isSheet_edgeRaise (hφ : P.IsSheet φ) {s : ℝ} (hsurj : ∀ η, |η| < s →
      ∀ x ∈ P.side, P.height x < s → turnedMap φ η x = 1 → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (turnedMap φ η y).im)) x))
    (hturn : ∀ η, |η| < s → P.IsSheet (turnedMap φ η)) (hc : c < s) (hr : r ∈ Ioo 0 s)
    (hu : IsFreeTurn P φ u c r) {b : ℝ} (hb : b ∈ Icc 0 c) :
    P.IsSheet (Sutured.turn φ (edgeRaise P u b r)) := by
  set E : ℝ → ℝ := fun t => -c + 2 * b * Real.smoothTransition (2 - 3 * (t / r)) with hEdef
  have hh := P.isCompactSide.contMDiff
  have hb' : ContDiff ℝ ∞ fun t => 2 * b * Real.smoothTransition (2 - 3 * (t / r)) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const r))))
  have hE : ContDiff ℝ ∞ E := contDiff_const.add hb'
  have hEc : ∀ t, |E t| ≤ c := fun t => by
    have h1 := Real.smoothTransition.nonneg (2 - 3 * (t / r))
    have h2 := Real.smoothTransition.le_one (2 - 3 * (t / r))
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [hEdef] <;> nlinarith [hb.1, hb.2]
  have hlow : ∀ {x}, P.height x ≤ r → edgeRaise P u b r x = E (P.height x) := fun hx => by
    rw [edgeRaise, hu.eq_neg _ hx]
  have hedge : ∀ {x}, P.height x = 0 →
      Sutured.turn φ (edgeRaise P u b r) =ᶠ[𝓝 x] turnedMap φ (c - 2 * b) := fun {x} hx => by
    filter_upwards [P.continuous_height.continuousAt.eventually
      (gt_mem_nhds (hx.trans_lt (div_pos hr.1 three_pos)))] with y hy
    have h1 : P.height y / r ≤ 1 / 3 := by rw [div_le_iff₀ hr.1]; linarith
    rw [Sutured.turn, turnedMap, hlow (by linarith [hr.1]), hEdef]
    simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - 3 * (P.height y / r) by linarith)]
    ring_nf
  have h0 := hturn (c - 2 * b) (abs_lt.2 ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩)
  refine ⟨contMDiff_turn hφ.contMDiff (hu.contMDiff.add (hb'.comp_contMDiff hh)), fun x hx => ?_,
    fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hs h1 => ?_, fun x hx h1 => ?_⟩
  · rw [Sutured.turn, norm_mul, hφ.norm_eq_one x hx, Circle.norm_coe, mul_one]
  · rcases lt_or_ge (P.height x) r with hlt | hge
    · set η := -E (P.height x) with hη
      have hev : (fun y => (Sutured.turn φ (edgeRaise P u b r) y).im) =ᶠ[𝓝 x]
          fun y => (Sutured.turn (turnedMap φ η) (fun y => E (P.height y) + η) y).im := by
        filter_upwards [P.continuous_height.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
        rw [Sutured.turn, Sutured.turn, turnedMap, hlow (le_of_lt hy), mul_assoc (φ y),
          ← Circle.coe_mul, ← Circle.exp_add]
        ring_nf
      have hx1 : turnedMap φ η x = 1 := by
        rw [← h1, Sutured.turn, turnedMap, hlow hlt.le, hη]
        ring_nf
      have hψ := contMDiff_turnedMap hφ.contMDiff η
      have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V}
          (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x :=
        (hf x).mdifferentiableAt (by simp)
      have him := hd (Complex.imCLM.contDiff.contMDiff.comp hψ)
      obtain ⟨v, hv⟩ := hsurj η (by rw [hη, abs_neg]; exact (hEc _).trans_lt hc) x hx
        (hlt.trans hr.2) hx1 ((0 : ℝ), (1 : ℝ))
      obtain ⟨hv0, hv1⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply (hd hh) him v).symm.trans hv)
      have hB : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => E (P.height y) + η) x _ :=
        ((hE.differentiable (by simp) (P.height x)).hasFDerivAt.add_const η).hasMFDerivAt.comp x
          (hd hh).hasMFDerivAt
      have hA := hasMFDerivAt_turn_im (k := 0) (hd hψ) hx1 (by simp [hη]) him.hasMFDerivAt hB
      intro h
      have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
        ((hA.congr_of_eventuallyEq hev).mfderiv.symm.trans h)
      change (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) _ x v) + 2 * π * fderiv ℝ E (P.height x)
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v) = 0 at h2
      simp only at hv0 hv1
      rw [hv0, map_zero, mul_zero, add_zero] at h2
      exact one_ne_zero (hv1.symm.trans h2)
    · have hev : Sutured.turn φ (edgeRaise P u b r) =ᶠ[𝓝 x] Sutured.turn φ u := by
        filter_upwards [P.continuous_height.continuousAt.eventually (lt_mem_nhds
          (show 2 * r / 3 < P.height x by linarith [hr.1]))] with y hy
        have h2 : 2 / 3 ≤ P.height y / r := by rw [le_div_iff₀ hr.1]; linarith
        rw [Sutured.turn, edgeRaise, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero,
          add_zero, Sutured.turn]
      have he : (fun y => (Sutured.turn φ (edgeRaise P u b r) y).im) =ᶠ[𝓝 x]
          fun y => (Sutured.turn φ u y).im := hev.mono fun y hy => by simp only [hy]
      rw [he.mfderiv_eq]
      exact hu.isSheet.regular x hx (hev.self_of_nhds ▸ h1)
  · have he : (fun y => (P.height y, (Sutured.turn φ (edgeRaise P u b r) y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, (turnedMap φ (c - 2 * b) y).im) :=
      (hedge hx).mono fun y hy => by simp only [hy]
    rw [he.mfderiv_eq]
    exact h0.transverse x hx ((hedge hx).self_of_nhds ▸ h1)
  · have he : (fun y => (P.height y, P.sign y, (Sutured.turn φ (edgeRaise P u b r) y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, P.sign y, (turnedMap φ (c - 2 * b) y).im) :=
      (hedge hx).mono fun y hy => by simp only [hy]
    rw [he.mfderiv_eq]
    exact h0.transverse_sutures x hx hs ((hedge hx).self_of_nhds ▸ h1)
  · exact h0.ne_one_of_filled x hx ((hedge (P.filled_subset hx).1).self_of_nhds ▸ h1)

variable [SigmaCompactSpace N]

/-- **A free turn raised near the edge.**  It turns the sheet into a copy of the sheet into which
the free turn turns it. -/
theorem exists_isSheet_edgeRaise (hφ : P.IsSheet φ) :
    ∃ c₁ > (0 : ℝ), ∀ c ∈ Ioo 0 c₁, ∀ r ∈ Ioo 0 c₁, ∀ u, IsFreeTurn P φ u c r →
      P.IsSheet (Sutured.turn φ (edgeRaise P u c r)) ∧
        Nonempty (↥(P.sheet (Sutured.turn φ u)) ≃ₜ
          ↥(P.sheet (Sutured.turn φ (edgeRaise P u c r)))) := by
  obtain ⟨s, hs, hsurj⟩ := exists_surjective_turnedMap hφ
  obtain ⟨η₁, hη₁, -, hturn⟩ := hφ.exists_turnedMap
  refine ⟨min s η₁, lt_min hs hη₁, fun c hc r hr u hu => ?_⟩
  have hsheet : ∀ b ∈ Icc 0 c, P.IsSheet (Sutured.turn φ (edgeRaise P u b r)) := fun b hb =>
    isSheet_edgeRaise hφ (fun η hη x hx hxs => hsurj η (hη.trans_le (min_le_left _ _)) x hx
      (hxs.trans_le (min_le_left _ _))) (fun η hη => (hturn η (hη.trans_le (min_le_right _ _))).1)
      hc.2 hr hu hb
  have hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x =>
      Real.smoothTransition (2 - 3 * (P.height x / r)) :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      (contDiff_id.div_const r)))).comp_contMDiff P.isCompactSide.contMDiff
  have hpath : P.IsSheetPath fun t => Sutured.turn φ (edgeRaise P u (t * c) r) :=
    ⟨contDiff_mul_exp.contMDiff.comp ((hφ.contMDiff.comp contMDiff_snd).prodMk_space
      ((hu.contMDiff.comp contMDiff_snd).add ((contMDiff_const.mul
        (contMDiff_fst.mul contMDiff_const)).mul (hS.comp contMDiff_snd)))),
      fun t ht => hsheet _ ⟨mul_nonneg ht.1 hc.1.le, mul_le_of_le_one_left hc.1.le ht.2⟩⟩
  have h0 : edgeRaise P u (0 * c) r = u := funext fun x => by simp [edgeRaise]
  obtain ⟨e, -, he⟩ := (Piece.IsMovedSheet.of_path (Piece.HasSameSets.refl P) hpath
    (F := fun x => 2 * π * (2 * c * Real.smoothTransition (2 - 3 * (P.height x / r))))
    (continuous_const.mul (continuous_const.mul hS.continuous)).continuousOn fun x _ => by
      rw [h0, one_mul, Sutured.turn, Sutured.turn, edgeRaise, mul_add, Circle.exp_add,
        Circle.coe_mul, ← mul_assoc, ← Circle.coe_exp]).exists_motion
  rw [one_mul, h0] at he
  exact ⟨hsheet c ⟨hc.1.le, le_rfl⟩, ⟨(e.toHomeomorph.subtype fun x => by rw [← he]; rfl).symm⟩⟩

end FurtherTheorems.ZeroSurgery

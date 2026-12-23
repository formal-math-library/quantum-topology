import Canon.Lemmas.BranchedCover.ThreeFold.Lifted
import Canon.Lemmas.Links2.Proofs.BranchedCover.LinkCurves
import Canon.Lemmas.Links2.StrongReversal
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Links in symmetric position

For the three-fold covering of the sphere the proofs use links of `ℂ × ℝ` whose components are
symmetric with respect to half-turns about two vertical axes.  In the official terms, each half-turn
is a strong reversal of the components that belong to it.  The link of the proofs moreover has a
prescribed position.

## Main result

* `Published2.Links.BranchedCover.exists_liftedLink_iff`: which links are the links of the proofs.
-/

open Diagram Function Real Set
open scoped ContDiff Manifold

noncomputable section

namespace Published2.Links.BranchedCover

open _root_.BranchedCover (LiftedLink reflectCentre)

/-- The half-turn about the vertical axis through the centre of a component. -/
def halfTurn (b : Bool) (q : ℂ × ℝ) : ℂ × ℝ :=
  (2 * (reflectCentre b : ℂ) - q.1, q.2)

/-- The points of the strip between the two centres that lie above the real axis. -/
def upperStrip : Set (ℂ × ℝ) :=
  {q | 0 < q.1.im ∧ q.1.re ∈ Ioo (π / 3) (2 * π / 3)}

/-- The rotation by the angle `a` about the vertical axis through `c`. -/
def rotation (c : ℂ) (a : ℝ) : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) where
  toFun q := (c + Complex.exp (a * Complex.I) * (q.1 - c), q.2)
  invFun q := (c + Complex.exp (-(a * Complex.I)) * (q.1 - c), q.2)
  left_inv q := by simp [← mul_assoc, ← Complex.exp_add]
  right_inv q := by simp [← mul_assoc, ← Complex.exp_add]
  contMDiff_toFun := (show ContDiff ℝ ∞ fun q : ℂ × ℝ =>
    (c + Complex.exp (a * Complex.I) * (q.1 - c), q.2) by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ fun q : ℂ × ℝ =>
    (c + Complex.exp (-(a * Complex.I)) * (q.1 - c), q.2) by fun_prop).contMDiff

/-- The rotation in formulas. -/
theorem rotation_apply (c : ℂ) (a : ℝ) (q : ℂ × ℝ) :
    rotation c a q = (c + Complex.exp (a * Complex.I) * (q.1 - c), q.2) := rfl

/-- The half-turns keep the orientation of space. -/
theorem preserves_halfTurn (o : Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (b : Bool) :
    o.Preserves o (halfTurn b) := by
  have h : halfTurn b = rotation (reflectCentre b) π := funext fun q => by
    rw [halfTurn, rotation_apply, Complex.exp_pi_mul_I]
    exact Prod.ext (by ring) rfl
  rw [h]
  refine Manifold.Orientation.preserves_of_diffeomorph_family o (rotation (reflectCentre b)) ?_ ?_ π
  · have : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
    exact (show ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => ((reflectCentre b : ℂ) +
      Complex.exp (p.1 * Complex.I) * (p.2.1 - reflectCentre b), p.2.2) by fun_prop).contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd)
  · exact Diffeomorph.ext fun q => by simp [rotation_apply]

/-- A half-turn is an involution. -/
theorem halfTurn_halfTurn (b : Bool) (q : ℂ × ℝ) : halfTurn b (halfTurn b q) = q := by
  simp [halfTurn]

/-- The fixed points of a half-turn are the points of its axis. -/
theorem halfTurn_eq_iff {b : Bool} {q : ℂ × ℝ} :
    halfTurn b q = q ↔ q.1 = reflectCentre b := by
  rw [Prod.ext_iff, halfTurn, and_iff_left rfl]
  exact ⟨fun h => by linear_combination (-1 / 2 : ℂ) * h, fun h => by rw [h]; ring⟩

/-- Up to the sign and the period every parameter lies in half a period. -/
theorem exists_mem_half (u : ℝ) : ∃ v ∈ Icc (0 : ℝ) (1 / 2), ∃ k : ℤ, u = v + k ∨ u = -v + k := by
  refine ⟨|u - round u|, ⟨abs_nonneg _, abs_sub_round u⟩, round u, ?_⟩
  rcases abs_choice (u - round u) with h | h <;> rw [h]
  · exact .inl (by ring)
  · exact .inr (by ring)

/-- A point of a lifted link lies in the upper strip, or its image under the half-turn does, or it
is one of the two ends. -/
theorem curve_cases (L : LiftedLink) (i : Fin L.numComponents) (u : ℝ) :
    L.curve i u ∈ upperStrip ∨ halfTurn (L.side i) (L.curve i u) ∈ upperStrip ∨
      ∃ e : Bool, L.curve i u = L.curve i (if e then 0 else 1 / 2) := by
  have hneg (t) : halfTurn (L.side i) (L.curve i t) = L.curve i (-t) := (L.curve_neg i t).symm
  have hk (t : ℝ) (k : ℤ) : L.curve i (t + k) = L.curve i t := by
    simpa using (L.periodic_curve i).int_mul k t
  obtain ⟨v, hv, k, hu⟩ := exists_mem_half u
  have hv' : v = 0 ∨ v = 1 / 2 ∨ v ∈ Ioo (0 : ℝ) (1 / 2) := by
    rcases hv.1.eq_or_lt with h | h
    · exact .inl h.symm
    · exact .inr (hv.2.eq_or_lt.imp_right fun h' => ⟨h, h'⟩)
  rcases hv' with rfl | rfl | hv'
  · refine .inr (.inr ⟨true, ?_⟩)
    rcases hu with rfl | rfl
    · rw [hk, if_pos rfl]
    · rw [hk, neg_zero, if_pos rfl]
  · refine .inr (.inr ⟨false, ?_⟩)
    rcases hu with rfl | rfl
    · rw [hk, if_neg (by simp)]
    · rw [hk, if_neg (by simp), ← hk _ 1]
      norm_num
  · have hm : L.curve i v ∈ upperStrip := ⟨L.im_pos i v hv', L.re_mem i v hv'⟩
    rcases hu with rfl | rfl
    · exact .inl (by rwa [hk])
    · exact .inr (.inl (by rwa [hk, hneg, neg_neg]))

/-- **Links in symmetric position.**  A change of the parameters makes a link of `ℂ × ℝ` a lifted
link of the proofs exactly when the following holds: the half-turn about its centre is a strong
reversal of each component; it fixes a point of the component, or the point or its image lies in the
upper strip; all heights are between `-π / 2` and `π / 2`; and different fixed points have different
heights. -/
theorem exists_liftedLink_iff (o : Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) {n : ℕ}
    {K : Knot.Link 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) n} {b : Fin n → Bool} :
    (∃ (L : LiftedLink) (hn : n = L.numComponents) (φ : Fin n → ℝ → ℝ),
        (∀ i, IsCircleReparam (φ i)) ∧ (∀ i, L.side (i.cast hn) = b i) ∧
          ∀ i t, L.curve (i.cast hn) t = K i (φ i (2 * π * t))) ↔
      (∀ i, IsStrongReversal o (K.component i) (halfTurn (b i))) ∧
        (∀ i t, K i t ∈ upperStrip ∨ halfTurn (b i) (K i t) ∈ upperStrip ∨
          halfTurn (b i) (K i t) = K i t) ∧
        (∀ i t, (K i t).2 ∈ Ioo (-(π / 2)) (π / 2)) ∧
        ∀ i j s t, halfTurn (b i) (K i s) = K i s → halfTurn (b j) (K j t) = K j t →
          (K i s).2 = (K j t).2 → K i s = K j t := by
  have hπ : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨L, rfl, φ, hφ, hb, hL⟩
    obtain rfl : L.side = b := funext hb
    have hL' (i t) : L.curve i t = K i (φ i (2 * π * t)) := hL i t
    have hK (i t) : ∃ u, φ i (2 * π * u) = t := by
      obtain ⟨s, rfl⟩ := (hφ i).surjective t
      exact ⟨(2 * π)⁻¹ * s, by rw [mul_inv_cancel_left₀ hπ.ne']⟩
    have hneg (i t) : halfTurn (L.side i) (L.curve i t) = L.curve i (-t) := (L.curve_neg i t).symm
    have hfix {i u} (h : halfTurn (L.side i) (L.curve i u) = L.curve i u) :
        ∃ e : Bool, L.curve i u = L.curve i (if e then 0 else 1 / 2) := by
      have h0 := congrArg Complex.im (halfTurn_eq_iff.1 h)
      rw [Complex.ofReal_im] at h0
      rcases curve_cases L i u with h1 | h1 | h1
      · exact absurd h0 h1.1.ne'
      · rw [h] at h1
        exact absurd h0 h1.1.ne'
      · exact h1
    refine ⟨fun i => ⟨?_, halfTurn_halfTurn _, preserves_halfTurn o _, fun _ => ?_⟩, fun i t => ?_,
      fun i t => ?_, fun i j s t hi hj h => ?_⟩
    · exact (show ContDiff ℝ ∞ fun q : ℂ × ℝ => (2 * (reflectCentre (L.side i) : ℂ) - q.1, q.2) by
        fun_prop).contMDiff
    · have hθ := (hφ i).neg_comp_neg.comp (hφ i).invFun
      refine ⟨hθ.strictMono.orderIsoOfSurjective _ hθ.surjective, hθ.2.1, fun t => ?_⟩
      obtain ⟨u, rfl⟩ := hK i t
      change halfTurn _ (K i _) = K i (-(-φ i (-invFun (φ i) (φ i (2 * π * u)))))
      rw [← hL', hneg, hL', neg_neg, leftInverse_invFun (hφ i).strictMono.injective, mul_neg]
    · obtain ⟨u, rfl⟩ := hK i t
      rw [← hL']
      refine (curve_cases L i u).imp_right (Or.imp_right ?_)
      rintro ⟨e, he⟩
      rw [he, hneg]
      cases e
      · rw [if_neg (by simp), ← L.periodic_curve]
        norm_num
      · rw [if_pos rfl, neg_zero]
    · obtain ⟨u, rfl⟩ := hK i t
      exact hL' i u ▸ L.height_mem i u
    · obtain ⟨s, rfl⟩ := hK i s
      obtain ⟨t, rfl⟩ := hK j t
      rw [← hL'] at hi h ⊢
      rw [← hL'] at hj h ⊢
      obtain ⟨e, he⟩ := hfix hi
      obtain ⟨e', he'⟩ := hfix hj
      rw [he, he'] at h ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (L.ends_injective (a₁ := (i, e)) (a₂ := (j, e')) h)
      rfl
  · rintro ⟨hrev, hpos, hheight, hends⟩
    have hhalf (i) : ∃ φ : ℝ → ℝ, IsCircleReparam φ ∧
        (∀ t, halfTurn (b i) (K i (φ t)) = K i (φ (-t))) ∧
        ∀ t ∈ Ioo 0 π, K i (φ t) ∈ upperStrip := by
      obtain ⟨φ, hφ, hτ⟩ := exists_symmetric_reparam (hrev i) 0
      replace hτ (t : ℝ) : halfTurn (b i) (K i (φ t)) = K i (φ (-t)) := hτ t
      have hcont : Continuous fun t => K i (φ t) := (K.contDiff i).continuous.comp hφ.1.continuous
      have hturn : Continuous (halfTurn (b i)) := by
        unfold halfTurn
        fun_prop
      have hopen : IsOpen upperStrip :=
        (isOpen_Ioi.preimage (Complex.continuous_im.comp continuous_fst)).inter
          (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst))
      have hcov : Ioo 0 π ⊆ {t | K i (φ t) ∈ upperStrip} ∪
          {t | halfTurn (b i) (K i (φ t)) ∈ upperStrip} := by
        intro t ht
        refine (or_assoc.2 (hpos i (φ t))).resolve_right fun h => ?_
        rw [hτ] at h
        obtain ⟨-, k, hk⟩ := K.injective h
        have h1 : -t = t + k * (2 * π) := hφ.strictMono.injective (by rw [hφ.add_int_mul]; linarith)
        have h2 : (-1 : ℝ) < k := by nlinarith [ht.2, pi_pos]
        have h3 : (k : ℝ) < 0 := by nlinarith [ht.1, pi_pos]
        norm_cast at h2 h3
        omega
      have hdisj : Disjoint {t | K i (φ t) ∈ upperStrip}
          {t | halfTurn (b i) (K i (φ t)) ∈ upperStrip} := by
        refine disjoint_left.2 fun t h1 h2 => ?_
        have h3 := h1.1
        have h4 : 0 < (2 * (reflectCentre (b i) : ℂ) - (K i (φ t)).1).im := h2.1
        simp at h4
        linarith
      have hper (t : ℝ) : K i (φ (t + 2 * π)) = K i (φ t) := by rw [hφ.2.1, K.periodic]
      rcases isPreconnected_Ioo.subset_or_subset (hopen.preimage hcont)
        (hopen.preimage (hturn.comp hcont)) hdisj hcov with h | h
      · exact ⟨φ, hφ, hτ, h⟩
      · refine ⟨fun t => φ (t + π), hφ.comp ⟨contDiff_id.add contDiff_const, fun t => ?_,
          fun t => ?_⟩, fun t => ?_, fun t ht => ?_⟩
        · ring
        · simp
        · rw [hτ, ← hper]
          congr 2
          ring
        · have h1 := h (show π - t ∈ Ioo 0 π from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
          change halfTurn (b i) (K i (φ (π - t))) ∈ upperStrip at h1
          rw [hτ, ← hper] at h1
          convert h1 using 3
          ring
    choose φ hφ hτ hup using hhalf
    have hc : _root_.BranchedCover.IsLinkCurves fun i t => K i (φ i (2 * π * t)) :=
      (isLinkCurves_iff (Equiv.refl _) _).2 ⟨K.reparam φ (fun i => (hφ i).1) (fun i => (hφ i).2.2)
        fun i => (hφ i).2.1, fun _ _ => rfl⟩
    have hτ' (i t) : halfTurn (b i) (K i (φ i (2 * π * t))) = K i (φ i (2 * π * -t)) := by
      rw [hτ, mul_neg]
    have hm {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : 2 * π * t ∈ Ioo 0 π :=
      ⟨mul_pos hπ ht.1, by nlinarith [ht.2, pi_pos]⟩
    have hend (i) (e : Bool) : halfTurn (b i) (K i (φ i (2 * π * if e then 0 else 1 / 2))) =
        K i (φ i (2 * π * if e then 0 else 1 / 2)) := by
      rw [hτ']
      cases e
      · rw [if_neg (by simp)]
        refine (hc.periodic i _).symm.trans ?_
        norm_num
      · rw [if_pos rfl, neg_zero]
    let L : LiftedLink :=
      { numComponents := n
        side := b
        curve := fun i t => K i (φ i (2 * π * t))
        contDiff_curve := hc.contDiff
        periodic_curve := hc.periodic
        deriv_curve_ne_zero := hc.deriv_ne_zero
        curve_neg := fun i t => (hτ' i t).symm
        im_pos := fun i t ht => (hup i _ (hm ht)).1
        re_mem := fun i t ht => (hup i _ (hm ht)).2
        height_mem := fun i t => hheight i _
        eq_imp := fun i j t ht u hu h => by
          obtain ⟨hij, k, hk⟩ := hc.eq_imp i j t u h
          have h1 : (-1 : ℝ) < k := by linarith [ht.2, hu.1]
          have h2 : (k : ℝ) < 1 := by linarith [ht.1, hu.2]
          norm_cast at h1 h2
          obtain rfl : k = 0 := by omega
          exact ⟨hij, by simpa using hk.symm⟩
        ends_injective := fun ⟨i, e⟩ ⟨j, e'⟩ h => by
          obtain ⟨rfl, k, hk⟩ := hc.eq_imp i j _ _ (hends i j _ _ (hend i e) (hend j e') h)
          have h2 : (2 * k : ℝ) ≠ 1 ∧ (2 * k : ℝ) ≠ -1 := by
            norm_cast
            omega
          cases e <;> cases e' <;> simp only [Bool.false_eq_true, if_false, if_true] at hk
          exacts [rfl, (h2.2 (by linarith)).elim, (h2.1 (by linarith)).elim, rfl] }
    exact ⟨L, rfl, φ, hφ, fun _ => rfl, fun _ _ => rfl⟩

end Published2.Links.BranchedCover

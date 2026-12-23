/-
The turns and the vertical linking sum of a closed braid.
-/
import Canon.Lemmas.Braid.Braided
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.FramedClosureVertical
import Canon.Lemmas.Knot.GordonLitherland.BoundaryValues
import Canon.Lemmas.Knot.GordonLitherland.FramingWinding
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking
import Canon.Lemmas.ReshetikhinTuraev.LabelledLinking

/-!
# The turns and the vertical linking sum of a closed braid

Along a smooth family of closed braids about the third axis the number of turns of each component
and the sum of the linking integrals of the components with all vertical push-offs do not change.
For the closed braid of a word on `n` strands the turns add up to `n` and the linking integrals
to `4π` times the exponent sum of the word.

## Main results

* `Braid.integral_angVel_eq_of_family`: the turns along a family of braided links.
* `Braid.eventually_sum_linkingIntegral_vertical_eq_of_family`: the vertical linking sum along a
  family of braided links.
* `Braid.IsClosedBraidFrom.integral_angVel`, `Braid.IsClosedBraidFrom.sum_minimalPeriod`: the
  turns of the closed braid of a word.
* `Braid.IsClosedBraidFrom.eventually_sum_linkingIntegral_vertical`: the vertical linking sum of
  the closed braid of a word.
-/

open Real Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Braid

open ReshetikhinTuraev Knot.Link

variable {m n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The horizontal projection of a braided link avoids the origin. -/
theorem IsBraided.horizontal_sq_pos (h : IsBraided L) (i : Fin m) (t : ℝ) :
    0 < L i t 0 ^ 2 + L i t 1 ^ 2 := by
  by_contra hcon
  have ha : L i t 0 = 0 := by nlinarith [sq_nonneg (L i t 0), sq_nonneg (L i t 1)]
  have hb : L i t 1 = 0 := by nlinarith [sq_nonneg (L i t 0), sq_nonneg (L i t 1)]
  have := h i t
  rw [ha, hb] at this
  simp at this

/-- **The turns about the axis are constant along a family of braided links.** -/
theorem integral_angVel_eq_of_family
    {F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hB : ∀ u, IsBraided (F u)) (i : Fin m) (u u' : ℝ) :
    ∫ t in (0 : ℝ)..2 * π,
        AngularForm.angVel (fun s => F u i s 0) (fun s => F u i s 1) t =
      ∫ t in (0 : ℝ)..2 * π,
        AngularForm.angVel (fun s => F u' i s 0) (fun s => F u' i s 1) t := by
  have hc : ∀ k : Fin 3, Continuous fun p : ℝ × ℝ => F p.1 i p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hF i).continuous
  refine IsLocallyConstant.apply_eq_of_isPreconnected (f := fun u => ∫ t in (0 : ℝ)..2 * π,
    AngularForm.angVel (fun s => F u i s 0) (fun s => F u i s 1) t)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_) isPreconnected_univ (mem_univ _)
    (mem_univ _)
  have hev : ∀ᶠ v in 𝓝 a, ∀ t ∈ Icc (0 : ℝ) (2 * π),
      0 < F v i t 0 * F a i t 0 + F v i t 1 * F a i t 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hcont : Continuous fun q : ℝ × ℝ =>
        F q.1 i q.2 0 * F a i q.2 0 + F q.1 i q.2 1 * F a i q.2 1 :=
      ((hc 0).mul ((hc 0).comp (continuous_const.prodMk continuous_snd))).add
        ((hc 1).mul ((hc 1).comp (continuous_const.prodMk continuous_snd)))
    exact continuousAt_const.eventually_lt hcont.continuousAt
      (by show (0 : ℝ) < _; nlinarith [(hB a).horizontal_sq_pos i t])
  filter_upwards [hev] with v hv
  have hx : ∀ v k, ContDiff ℝ ∞ fun t => F v i t k := fun v =>
    contDiff_euclidean.1 ((F v).contDiff i)
  refine AngularForm.integral_angVel_eq_of_not_antipodal (hx v 0) (hx v 1) (hx a 0) (hx a 1)
    (fun t => by simp only [(F v).periodic i t]) (fun t => by simp only [(F v).periodic i t])
    (fun t => by simp only [(F a).periodic i t]) (fun t => by simp only [(F a).periodic i t])
    ((hB v).horizontal_sq_pos i) ((hB a).horizontal_sq_pos i) fun t _ => ?_
  obtain ⟨s, hs, ht⟩ : ∃ s ∈ Icc (0 : ℝ) (2 * π), F v i t = F v i s ∧ F a i t = F a i s :=
    ⟨toIcoMod Real.two_pi_pos 0 t,
      Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t), by
      constructor <;>
      · rw [toIcoMod, zsmul_eq_mul]
        exact ((Knot.Link.periodic _ i).sub_int_mul_eq _).symm⟩
  rw [ht.1, ht.2]
  exact hv s hs

/-- **The vertical linking sum is constant along a family of braided links.** -/
theorem eventually_sum_linkingIntegral_vertical_eq_of_family
    {F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hB : ∀ u, IsBraided (F u)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ i, ∑ j, Knot.linkingIntegral (F 0 i)
          (fun t => F 0 j t + ε • EuclideanSpace.single 2 1) =
        ∑ i, ∑ j, Knot.linkingIntegral (F 1 i)
          (fun t => F 1 j t + ε • EuclideanSpace.single 2 1) := by
  obtain ⟨δ, hδ, hdiag⟩ :=
    Knot.FramedLink.IsotopicB.exists_pos_forall_linkingIntegral_pushoff_eq
      (K := upright (F 0) (hB 0)) (K' := upright (F 1) (hB 1))
      ⟨fun u => upright (F u) (hB u), fun i => by
        have h := hF i
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
        exact contMDiff_iff_contDiff.1 h,
        fun _ => contDiff_const, rfl, rfl⟩
  have hoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      Knot.linkingIntegral (F 0 i) (fun t => F 0 j t + ε • EuclideanSpace.single 2 1) =
        Knot.linkingIntegral (F 1 i) (fun t => F 1 j t + ε • EuclideanSpace.single 2 1) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun ε h => absurd hij h
    filter_upwards [(F 0).eventually_linkingIntegral_pushOff_of_ne
        (v := fun _ _ => EuclideanSpace.single 2 1) (fun _ => ⟨contDiff_const, fun _ => rfl⟩)
        (hB 0).not_tangent hij,
      (F 1).eventually_linkingIntegral_pushOff_of_ne
        (v := fun _ _ => EuclideanSpace.single 2 1) (fun _ => ⟨contDiff_const, fun _ => rfl⟩)
        (hB 1).not_tangent hij] with ε a b _
    rw [a, b]
    exact Knot.Link.IsSmoothFamily.linkingIntegral_eq hF hij 0 1
  filter_upwards [hoff, Ioc_mem_nhdsGT hδ] with ε hε hεδ
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    exact hdiag ε hεδ.1 hεδ.2 i
  · exact hε i j hij

namespace IsClosedBraidFrom

/-- A component of the closed braid of a word makes as many turns about the axis as its cycle has
slots. -/
theorem integral_angVel (h : IsClosedBraidFrom w f L) (c : Fin m) :
    ∫ t in (0 : ℝ)..2 * π, AngularForm.angVel (fun s => L c s 0) (fun s => L c s 1) t =
      (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * (2 * π) := by
  set p : ℝ := (Function.minimalPeriod (strandPerm w) (f c) : ℝ)
  have hc1 : ContDiff ℝ ∞ fun t : ℝ => Real.cos (p * t) :=
    (Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_id)
  have hs1 : ContDiff ℝ ∞ fun t : ℝ => Real.sin (p * t) :=
    (Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_id)
  have hpc : Function.Periodic (fun t : ℝ => Real.cos (p * t)) (2 * π) := fun t => by
    simp only [p, mul_add]
    exact Real.cos_add_nat_mul_two_pi _ _
  have hps : Function.Periodic (fun t : ℝ => Real.sin (p * t)) (2 * π) := fun t => by
    simp only [p, mul_add]
    exact Real.sin_add_nat_mul_two_pi _ _
  have h0 : ∀ t, L c t 0 =
      (ClosedBraid.strandPos w (f c) (p * t)).1 * Real.cos (p * t) := fun t => by
    rw [h.2 c t]; rfl
  have h1 : ∀ t, L c t 1 =
      (ClosedBraid.strandPos w (f c) (p * t)).1 * Real.sin (p * t) := fun t => by
    rw [h.2 c t]; rfl
  have hb : IsBraided L := IsClosedBraid.isBraided ⟨f, h⟩
  rw [AngularForm.integral_angVel_eq_of_not_antipodal (contDiff_euclidean.1 (L.contDiff c) 0)
    (contDiff_euclidean.1 (L.contDiff c) 1) hc1 hs1 (fun t => by simp only [L.periodic c t])
    (fun t => by simp only [L.periodic c t]) hpc hps (hb.horizontal_sq_pos c)
    (fun t => by rw [Real.cos_sq_add_sin_sq]; exact one_pos) fun t _ => ?_]
  · have hval : ∀ t : ℝ,
        AngularForm.angVel (fun t => Real.cos (p * t)) (fun t => Real.sin (p * t)) t = p := by
      intro t
      have d0 : HasDerivAt (fun t => Real.cos (p * t)) (-Real.sin (p * t) * p) t :=
        (Real.hasDerivAt_cos (p * t)).comp t (by simpa using (hasDerivAt_id t).const_mul p)
      have d1 : HasDerivAt (fun t => Real.sin (p * t)) (Real.cos (p * t) * p) t :=
        (Real.hasDerivAt_sin (p * t)).comp t (by simpa using (hasDerivAt_id t).const_mul p)
      rw [AngularForm.angVel, d0.deriv, d1.deriv, Real.cos_sq_add_sin_sq, div_one]
      linear_combination p * Real.cos_sq_add_sin_sq (p * t)
    simp only [hval, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  · rw [h0, h1]
    have hr := strandPos_fst_pos w (f c) (p * t)
    nlinarith [Real.cos_sq_add_sin_sq (p * t)]

/-- The components of a closed braid correspond to the cycles of its word. -/
theorem bijective_component (h : IsClosedBraidFrom w f L) :
    Function.Bijective fun c => Component.mk w (f c) := by
  constructor
  · intro a b hab
    obtain ⟨c, -, huniq⟩ := h.1 (f b)
    exact (huniq a ((Component.mk_eq_mk_iff w _ _).1 hab)).trans
      (huniq b (Equiv.Perm.SameCycle.refl _ _)).symm
  · intro q
    induction q using Quotient.inductionOn with
    | _ k =>
      obtain ⟨c, hc, -⟩ := h.1 k
      exact ⟨c, (Component.mk_eq_mk_iff w _ _).2 hc⟩

/-- The lengths of the cycles of a closed braid on `n` strands add up to `n`. -/
theorem sum_minimalPeriod (h : IsClosedBraidFrom w f L) :
    ∑ c, Function.minimalPeriod (strandPerm w) (f c) = n := by
  let g : (Σ c, Fin (Function.minimalPeriod (strandPerm w) (f c))) → Fin n :=
    fun x => (strandPerm w)^[x.2] (f x.1)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨c, r⟩ ⟨c', r'⟩ he
      have hcc : c = c' := by
        refine h.bijective_component.1 ((Component.mk_eq_mk_iff w _ _).2 ?_)
        have e1 : (strandPerm w).SameCycle (f c) ((strandPerm w ^ (r : ℕ)) (f c)) :=
          Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
        have e2 : (strandPerm w).SameCycle ((strandPerm w ^ (r' : ℕ)) (f c')) (f c') :=
          Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _)
        rw [show (strandPerm w ^ (r : ℕ)) (f c) = (strandPerm w ^ (r' : ℕ)) (f c') by
          simpa [g, Equiv.Perm.iterate_eq_pow] using he] at e1
        exact e1.trans e2
      subst hcc
      exact congrArg (Sigma.mk c)
        (Fin.ext (Function.iterate_injOn_Iio_minimalPeriod r.2 r'.2 he))
    · intro k
      obtain ⟨c, r, hr⟩ := h.exists_turn k
      refine ⟨⟨c, ⟨r % Function.minimalPeriod (strandPerm w) (f c),
        Nat.mod_lt _ (ClosedBraid.minimalPeriod_pos (strandPerm w) (f c))⟩⟩, ?_⟩
      show (strandPerm w)^[r % _] (f c) = k
      rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hr]
  simpa using Fintype.card_of_bijective hg

/-- The entries of the linking matrix of a word add up to its exponent sum. -/
theorem sum_linkingMatrix_eq_exponentSum (h : IsClosedBraidFrom w f L) :
    ∑ a, ∑ b, linkingMatrix w (Component.mk w (f a)) (Component.mk w (f b)) =
      Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) := by
  have h1 : (∑ a, ∑ b, linkingMatrix w (Component.mk w (f a)) (Component.mk w (f b))) =
      ∑ c, ∑ d, linkingMatrix w c d :=
    ((h.bijective_component.sum_comp fun c => ∑ d, linkingMatrix w c d).symm.trans
      (Finset.sum_congr rfl fun a _ =>
        (h.bijective_component.sum_comp fun d =>
          linkingMatrix w (Component.mk w (f a)) d).symm)).symm
  have h2 := weightedExponent_eq_sum_linkingMatrix () w (fun _ : Component w => ())
  simp only [and_self, if_true] at h2
  have h3 : ∀ (v : List (Fin (n - 1) × Bool)) (lab : Fin n → Unit),
      weightedExponent (fun x y => if x = () ∧ y = () then (1 : ℤ) else 0) v lab =
        Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk v))) := by
    intro v
    induction v with
    | nil =>
      intro lab
      rw [weightedExponent_nil, BraidGroup.toAdd_exponentSum_mk]
      simp
    | cons g v ih =>
      intro lab
      rw [weightedExponent_cons, ih, BraidGroup.toAdd_exponentSum_mk,
        BraidGroup.toAdd_exponentSum_mk]
      obtain ⟨i, b⟩ := g
      cases b <;> simp <;> ring
  rw [h1, ← h2]
  simpa using h3 w _

/-- **The vertical linking sum of the closed braid of a word** is `4π` times the exponent sum of
the word. -/
theorem eventually_sum_linkingIntegral_vertical (h : IsClosedBraidFrom w f L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ i, ∑ j, Knot.linkingIntegral (L i) (fun t => L j t + ε • EuclideanSpace.single 2 1) =
        4 * π * ((Multiplicative.toAdd
          (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) : ℤ) : ℝ) := by
  have hb : IsBraided L := IsClosedBraid.isBraided ⟨f, h⟩
  have hev : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Knot.linkingIntegral (L i) (fun t => L j t + ε • EuclideanSpace.single 2 1) =
        4 * π * (linkingMatrix w (Component.mk w (f i)) (Component.mk w (f j)) : ℝ) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      obtain ⟨δ, hδ, hd⟩ :=
        IsClosedBraidFrom.exists_pos_linkingIntegral_pushoff_eq (K := upright L hb) h
          (isBlackboard_upright L hb) i
      filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε using hd ε hε.1 hε.2
    · filter_upwards [L.eventually_linkingIntegral_pushOff_of_ne
        (v := fun _ _ => EuclideanSpace.single 2 1) (fun _ => ⟨contDiff_const, fun _ => rfl⟩)
        hb.not_tangent hij] with ε hε
      rw [hε, L.linkingIntegral_eq_four_pi_mul_linkingNumber hij,
        linkingNumber_eq_linkingMatrix h hij]
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => hev i j] with ε hε
  rw [← h.sum_linkingMatrix_eq_exponentSum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hε i j

end IsClosedBraidFrom

end Braid

end

/-
Maps to the circle which are smooth across a curve of a surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DualClass

/-!
# Maps dual to a circle

A circle embedded in a compact Riemann surface has a map to `ℝ / ℤ` which takes the value `1 / 2` on
the circle only and has there a smooth lift that grows from the right to the left.  Its degree along
every embedded circle that crosses the given one transversally is the intersection number.

## Main results

* `FloerAnalysis.TripleManifold.exists_isDualMap`: dual maps exist.
* `FloerAnalysis.TripleManifold.IsDualMap.isDualClass`: their degrees.
-/

open Set Function Filter Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerAnalysis.TripleManifold

open FloerTheory.AbsoluteGrading
open Isotopy (bandDeriv bandRamp bandCut)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The map `u` to the circle `ℝ / ℤ` is *dual to the circle* `γ`: it is `1 / 2` on `γ` only, and
next to `γ` it is a function that grows from the right to the left of `γ`. -/
structure IsDualMap (γ : Circle → S) (u : C(S, UnitAddCircle)) : Prop where
  /-- The value `1 / 2` is taken on the circle. -/
  eq_half_iff : ∀ x, u x = ((1 / 2 : ℝ) : UnitAddCircle) ↔ x ∈ range γ
  /-- There the map has a smooth lift which grows to the left. -/
  exists_lift : ∀ s, ∃ (τ : S → ℝ) (k : ℝ), 0 < k ∧ τ (γ s) = 1 / 2 ∧
    (∀ᶠ x in 𝓝 (γ s), u x = (τ x : UnitAddCircle)) ∧
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) τ (γ s) ∧
        ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) τ (γ s) v = k * (conj (velocity γ s) * v).im

variable [RiemannSurface S] [CompactSpace S]

/-- **Dual maps exist.** -/
theorem exists_isDualMap {γ : Circle → S} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
    ∃ u, IsDualMap γ u := by
  classical
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => γ) (fun _ => hγ)
    Subsingleton.pairwise
  have hvel : ∀ θ, curveVelocity (fun θ => γ (Circle.exp θ)) θ = velocity γ (Circle.exp θ) :=
    RegionIndex.curveVelocity_comp_exp (hfam.contMDiff 0)
  obtain ⟨G, hG, hG0, -, hGd⟩ := Isotopy.exists_isBand (γ := fun (_ : Fin 1) θ => γ (Circle.exp θ))
    (fun _ => hγ.contMDiff.comp contMDiff_circleExp)
    (fun _ θ => by simp only [Circle.periodic_exp θ])
    (fun _ s => by
      rw [hvel]
      exact hfam.velocity_ne_zero 0 _)
    (fun _ s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective 0 h)
      exact ⟨m, by linarith⟩)
    Subsingleton.pairwise isClosed_empty (fun _ => disjoint_bot_right)
  have hB := Isotopy.isBandSystem hG hGd
  have hcore : (range fun θ => G 0 (θ, 0)) = range γ := by
    simp only [hG0]
    exact Circle.exp_surjective.range_comp γ
  obtain ⟨e, he, hpos⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (e : ℝ) *
      signedArea (bandDeriv (G 0) p (1, 0)) (bandDeriv (G 0) p (0, 1)) := by
    rcases Surgery.forall_pos_or_forall_neg (hG 0) with h | h
    · exact ⟨1, Or.inl rfl, fun p hp => by simpa using h p hp⟩
    · exact ⟨-1, Or.inr rfl, fun p hp => by simpa using h p hp⟩
  have hee : (e : ℝ) * e = 1 := by rcases he with rfl | rfl <;> norm_num
  let raw : C(S, UnitAddCircle) := (Isotopy.isCutFunction_bandCut hB 0).circleMap
  have hhalf : ((-(1 / 2) : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨-1, by norm_num⟩
  -- the value in the band
  have hband : ∀ p : ℝ × ℝ, |p.2| < 1 / 2 → raw (G 0 p) = ((1 / 2 + p.2 : ℝ) : UnitAddCircle) := by
    intro p hp
    obtain ⟨h1, h2⟩ := abs_lt.1 hp
    show ((bandCut G 0 (G 0 p) : ℝ) : UnitAddCircle) = _
    rw [Isotopy.bandCut_apply hB 0 ⟨mem_univ _, by constructor <;> linarith⟩, bandRamp,
      min_eq_right (by linarith), max_eq_right (by linarith), add_comm]
    split_ifs
    · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    · rw [sub_zero]
  have hroot : ∀ x, raw x = ((1 / 2 : ℝ) : UnitAddCircle) ↔ x ∈ range γ := fun x => by
    have h0 : ∀ r : ℝ, (r : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) ↔
        Circle.exp (2 * π * r) = -1 := fun r => by
      rw [← (AddCircle.injective_toCircle one_ne_zero).eq_iff, AddCircle.toCircle_apply_mk,
        AddCircle.toCircle_apply_mk, div_one,
        (Circle.exp_eq_neg_one_iff.2 ⟨0, by ring⟩ : Circle.exp (2 * π * (1 / 2)) = -1)]
    rw [← hcore]
    show ((bandCut G 0 x : ℝ) : UnitAddCircle) = _ ↔ _
    rw [h0]
    by_cases hx : x ∈ G 0 '' bandStrip
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [Isotopy.bandCut_apply hB 0 hp, GenusDetection.exp_bandRamp_eq_neg_one_iff,
        Isotopy.mem_core_iff hB 0 hp]
    · rw [Isotopy.bandCut_eq_zero hx, mul_zero, Circle.exp_zero]
      refine iff_of_false (fun h => ?_) fun ⟨θ, hθ⟩ => hx ⟨(θ, 0), ⟨mem_univ _, by norm_num⟩, hθ⟩
      have := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at this
  refine ⟨e • raw, fun x => ?_, fun s => ?_⟩
  · rw [← hroot x, ContinuousMap.smul_apply]
    rcases he with rfl | rfl
    · rw [one_smul]
    · rw [neg_smul, one_smul, neg_eq_iff_eq_neg, ← AddCircle.coe_neg, hhalf]
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    set p : ℝ × ℝ := (θ, 0) with hp
    have hp1 : |p.2| < 1 := by simp [hp]
    have hGp : G 0 p = γ (Circle.exp θ) := hG0 0 θ
    have hloc := (hG 0).isLocalDiffeomorphAt p hp1
    set L := hloc.localInverse with hL
    have hLp : L (G 0 p) = p := hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hL2 : (L (G 0 p)).2 = 0 := by rw [hLp]
    have hLd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) L (G 0 p) :=
      hloc.localInverse_mdifferentiableAt (by simp)
    set A := signedArea (bandDeriv (G 0) p (1, 0)) (bandDeriv (G 0) p (0, 1)) with hA
    have hAe := hpos p hp1
    have hA0 : A ≠ 0 := fun h => by rw [← hA, h, mul_zero] at hAe; exact lt_irrefl _ hAe
    have hv : velocity γ (Circle.exp θ) = bandDeriv (G 0) p (1, 0) := by
      rw [← hvel, (hG 0).curveVelocity_eq (q := fun s => (s, (0 : ℝ))) (v := ((1 : ℝ), (0 : ℝ)))
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ)))
        (Eventually.of_forall fun s => (hG0 0 s).symm)]
    have hsnd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => 1 / 2 + (e : ℝ) * q.2)
        (L (G 0 p)) := (by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ => 1 / 2 + (e : ℝ) * q.2)
          (L (G 0 p))).mdifferentiableAt
    rw [← hGp]
    refine ⟨fun x => 1 / 2 + (e : ℝ) * (L x).2, e / A, ?_, ?_, ?_, hsnd.comp _ hLd, fun v => ?_⟩
    · rw [← mul_div_mul_right _ _ hA0]
      exact div_pos hAe (mul_self_pos.2 hA0)
    · show 1 / 2 + (e : ℝ) * (L (G 0 p)).2 = 1 / 2
      rw [hL2, mul_zero, add_zero]
    · filter_upwards [hloc.localInverse_eventuallyEq_right, hLd.continuousAt.eventually
        ((isOpen_lt (continuous_snd.abs) continuous_const).mem_nhds
          (show |(L (G 0 p)).2| < 1 / 2 by rw [hL2, abs_zero]; norm_num))] with x hx hx2
      have hx' : G 0 (L x) = x := hx
      rw [ContinuousMap.smul_apply]
      conv_lhs => rw [← hx', hband _ hx2]
      rcases he with rfl | rfl
      · simp
      · rw [neg_smul, one_smul, ← AddCircle.coe_neg, neg_add, AddCircle.coe_add, hhalf,
          ← AddCircle.coe_add]
        congr 2
        push_cast
        ring
    · set w : ℝ × ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) L (G 0 p) v with hw
      have h1 : bandDeriv (G 0) p w = v := by
        have h := mfderiv_comp_apply (G 0 p) (g := G 0) (f := L)
          ((hG 0).contMDiff.mdifferentiableAt (by simp)) hLd v
        rw [hloc.localInverse_eventuallyEq_right.mfderiv_eq, mfderiv_id, hLp] at h
        exact h.symm
      have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x => 1 / 2 + (e : ℝ) * (L x).2) (G 0 p) v =
          (e : ℝ) * w.2 := by
        refine (mfderiv_comp_apply (G 0 p) hsnd hLd v).trans ?_
        rw [mfderiv_eq_fderiv]
        have h3 : HasFDerivAt (fun q : ℝ × ℝ => 1 / 2 + (e : ℝ) * q.2)
            ((e : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (L (G 0 p)) :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (e : ℝ)).const_add _
        rw [h3.fderiv]
        rfl
      rw [h2, hv, Surgery.im_conj_mul_eq_signedArea, ← h1, Isotopy.signedArea_map, ← hA]
      field_simp
      ring

omit [RiemannSurface S] [CompactSpace S] in
/-- A map to `ℝ / ℤ` as one to the unit circle. -/
abbrev unitMap (u : C(S, UnitAddCircle)) : C(S, Circle) :=
  (⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ : C(UnitAddCircle, Circle)).comp u

omit [RiemannSurface S] [CompactSpace S] in
/-- A dual map is `-1` on the circle only. -/
theorem IsDualMap.unitMap_eq_neg_one_iff {γ : Circle → S} {u : C(S, UnitAddCircle)}
    (h : IsDualMap γ u) (x : S) : unitMap u x = -1 ↔ x ∈ range γ := by
  rw [← h.eq_half_iff, ← (AddCircle.injective_toCircle one_ne_zero).eq_iff,
    AddCircle.toCircle_apply_mk, div_one,
    (Circle.exp_eq_neg_one_iff.2 ⟨0, by ring⟩ : Circle.exp (2 * π * (1 / 2)) = -1)]
  rfl

omit [CompactSpace S] in
/-- **The class of a dual map is dual to the circle.** -/
theorem IsDualMap.isDualClass {γ : Circle → S} {u : C(S, UnitAddCircle)} (h : IsDualMap γ u)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) : IsDualClass γ (cls (unitMap u)) := by
  classical
  intro δ hδ htr
  have hfγ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => γ) (fun _ => hγ)
    Subsingleton.pairwise
  have hfδ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => δ) (fun _ => hδ)
    Subsingleton.pairwise
  have hfin : {p : Circle × Circle | γ p.1 = δ p.2}.Finite :=
    finite_crossings hfγ hfδ (fun _ _ s t e h0 => htr s t e (by simp [crossingSign, h0])) 0 0
  have : Fintype {p : Circle × Circle | γ p.1 = δ p.2} := hfin.fintype
  have hδs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ) := hfδ.contMDiff 0
  set m : Circle × Circle → ℝ := fun p => (conj (velocity γ p.1) * velocity δ p.2).im with hm
  have hm0 : ∀ p : Circle × Circle, γ p.1 = δ p.2 → m p ≠ 0 := fun p hp h0 =>
    htr p.1 p.2 hp (by
      simp [crossingSign, show (conj (velocity γ p.1) * velocity δ p.2).im = 0 from h0])
  let σ : {p : Circle × Circle | γ p.1 = δ p.2} → ℤˣ := fun p => if 0 < m p then 1 else -1
  have hσ : ∀ p, ((σ p : ℤ) : ℝ) * m p = |m p| := fun p => by
    simp only [σ]
    split_ifs with h1
    · rw [abs_of_pos h1]; simp
    · rw [abs_of_nonpos (not_lt.1 h1)]; simp
  -- the lift along the curve at a crossing
  have key : ∀ p : {p : Circle × Circle | γ p.1 = δ p.2}, ∀ t, Circle.exp t = p.1.2 →
      ∃ g : ℝ → ℝ, (∀ᶠ w in 𝓝 t, unitMap u (δ (Circle.exp w)) =
        Circle.exp (2 * π * (1 / 2 + g w))) ∧ (∀ᶠ w in 𝓝 t, |g w| < 1 / 2) ∧
        ∀ᶠ w in 𝓝[≠] t, 0 < ((σ p : ℤ) : ℝ) * ((w - t) * g w) := by
    intro p t ht
    obtain ⟨τ, k, hk, hτ, hu, hτd, hv⟩ := h.exists_lift p.1.1
    have hp : γ p.1.1 = δ (Circle.exp t) := ht ▸ p.2
    rw [hp] at hτ hu hτd hv
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => δ (Circle.exp θ)) t :=
      (hδs t).mdifferentiableAt one_ne_zero
    have hg : HasDerivAt (fun w => τ (δ (Circle.exp w)) - 1 / 2) (k * m p) t := by
      have h1 := mfderiv_comp_apply t hτd hfd (1 : ℝ)
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => δ (Circle.exp θ)) t (1 : ℝ) =
          velocity δ p.1.2 := (RegionIndex.curveVelocity_comp_exp hδs t).trans (by rw [ht])
      rw [h2, mfderiv_eq_fderiv] at h1
      have h3 := (mdifferentiableAt_iff_differentiableAt.1 (hτd.comp t hfd)).hasDerivAt
      rw [← fderiv_apply_one_eq_deriv, show fderiv ℝ (τ ∘ fun θ : ℝ => δ (Circle.exp θ)) t 1 =
        k * m p from h1.trans (hv _)] at h3
      exact h3.sub_const _
    have hg0 : τ (δ (Circle.exp t)) - 1 / 2 = 0 := by rw [hτ, sub_self]
    refine ⟨fun w => τ (δ (Circle.exp w)) - 1 / 2, ?_, ?_, ?_⟩
    · filter_upwards [hfd.continuousAt.eventually hu] with w hw
      show AddCircle.toCircle (u (δ (Circle.exp w))) = _
      rw [hw, AddCircle.toCircle_apply_mk, div_one, add_sub_cancel]
    · refine hg.continuousAt.abs.eventually_lt_const ?_
      show |τ (δ (Circle.exp t)) - 1 / 2| < 1 / 2
      rw [hg0, abs_zero]
      norm_num
    · have h1 : 0 < ((σ p : ℤ) : ℝ) * (k * m p) := by
        rw [mul_left_comm, hσ]
        exact mul_pos hk (abs_pos.2 (hm0 _ p.2))
      filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hg).const_mul ((σ p : ℤ) : ℝ)).eventually
        (eventually_gt_nhds h1), self_mem_nhdsWithin] with w hw (hwt : w ≠ t)
      rw [slope_def_field, hg0, sub_zero] at hw
      have hne : w - t ≠ 0 := sub_ne_zero.2 hwt
      have := mul_pos hw (mul_self_pos.2 hne)
      rwa [show ((σ p : ℤ) : ℝ) * ((τ (δ (Circle.exp w)) - 1 / 2) / (w - t)) *
        ((w - t) * (w - t)) = ((σ p : ℤ) : ℝ) * ((w - t) * (τ (δ (Circle.exp w)) - 1 / 2)) by
          field_simp] at this
  have him : ∀ {y e : ℝ}, |y| < 1 / 2 → 0 < e * y →
      e * (Circle.exp (2 * π * (1 / 2 + y)) : ℂ).im < 0 := by
    intro y e hy he
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    have hπ := Real.pi_pos
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show 2 * π * (1 / 2 + y) = 2 * π * y + π by ring, Real.sin_add_pi, mul_neg, neg_lt_zero]
    rcases lt_trichotomy y 0 with hy | hy | hy
    · exact mul_pos_of_neg_of_neg (by nlinarith)
        (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith))
    · simp [hy] at he
    · exact mul_pos (by nlinarith) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
  have hdeg := BDC.degree_eq_sum_of_crossings (φ := (unitMap u).comp (circleMap hδ))
    (fun p : {p : Circle × Circle | γ p.1 = δ p.2} => p.1.2)
    (fun p q hpq => Subtype.ext (Prod.ext (hγ.isEmbedding.injective
      (p.2.trans ((congrArg δ hpq).trans q.2.symm))) hpq)) (fun w => ?_) σ (fun p t ht => ?_)
      fun p t ht => ?_
  · rw [degree_cls]
    refine hdeg.trans ?_
    rw [algebraicIntersection, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : m p ≠ 0 := hm0 _ p.2
    simp only [σ, crossingSign]
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · rw [if_neg (not_lt.2 h2.le), sign_neg h2]
      rfl
    · rw [if_pos h2, sign_pos h2]
      rfl
  · refine (h.unitMap_eq_neg_one_iff _).trans ⟨fun ⟨s, hs⟩ => ⟨⟨(s, w), hs⟩, rfl⟩, ?_⟩
    rintro ⟨p, rfl⟩
    exact ⟨p.1.1, p.2⟩
  · obtain ⟨g, h1, h2, h3⟩ := key p t ht
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
      nhdsGT_le_nhdsNE t h3, self_mem_nhdsWithin] with w e1 e2 e3 (e4 : t < w)
    show ((σ p : ℤ) : ℝ) * (unitMap u (δ (Circle.exp w)) : ℂ).im < 0
    rw [e1]
    refine him e2 ?_
    rw [mul_left_comm] at e3
    exact (mul_pos_iff_of_pos_left (sub_pos.2 e4)).1 e3
  · obtain ⟨g, h1, h2, h3⟩ := key p t ht
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
      nhdsLT_le_nhdsNE t h3, self_mem_nhdsWithin] with w e1 e2 e3 (e4 : w < t)
    show 0 < ((σ p : ℤ) : ℝ) * (unitMap u (δ (Circle.exp w)) : ℂ).im
    rw [e1]
    have h4 := him (e := -((σ p : ℤ) : ℝ)) e2 ?_
    · linarith
    rw [mul_left_comm] at e3
    by_contra h5
    nlinarith

end FloerAnalysis.TripleManifold

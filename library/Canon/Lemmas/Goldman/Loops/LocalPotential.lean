/-
Weights and potentials of the crossings with an immersed closed curve; potentials near a point.
-/
import Canon.Lemmas.Goldman.Loops.Branch
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Crossing potentials near a point

Let `q : E → S` be a map to an oriented surface, `β` an immersed closed curve of `S` and `F` a
*weight*: a function of a point `z` of `E` and a parameter `t` with `β t = q z`, locally constant
there, with values in an abelian group.  A *crossing potential* is a function on `E` which is
locally constant off the points over `β` and which changes, along every curve that crosses `β`
transversally, by the sum of the crossing signs times the weights.

* `Goldman.IsWeight`, `Goldman.IsPotentialOn`: the two conditions.
* `Goldman.eventually_notMem_range`: a transversal crossing is isolated.
* `Goldman.exists_isPotentialOn_nhds`: potentials exist near every point.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real
open Diagram (planeDet)

noncomputable section

namespace Goldman

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {E : Type*} [TopologicalSpace E] {V : Type*} [AddCommGroup V]

/-- A weight: a function of the pairs of a point of `E` and a parameter of `β` over the same point
of the surface, which is locally constant on these pairs. -/
structure IsWeight (q : E → S) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (F : E → Circle → V) : Prop where
  /-- Near a pair the weight is constant on the pairs over the same point. -/
  eventually_eq : ∀ z t, q z = β t →
    ∀ᶠ x in 𝓝 (z, t), q x.1 = β x.2 → F x.1 x.2 = F z t

/-- The curve `q ∘ g` passes transversally to `β` at `τ`. -/
def IsTransverseAt (q : E → S) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (g : ℝ → E) (τ : ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ) (𝓡 2) (q ∘ g) τ ∧
    ∀ t, β t = q (g τ) → planeDet (pathVelocity (𝓡 2) (q ∘ g) τ) (circleVelocity β t) ≠ 0

/-- The jump of a potential at a crossing: the sum of the crossing signs times the weights. -/
def crossingJump (o : Manifold.Orientation (𝓡 2) S) (q : E → S) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    (F : E → Circle → V) (g : ℝ → E) (τ : ℝ) : V :=
  ∑ᶠ t ∈ β ⁻¹' {q (g τ)}, crossingSign o β t (pathVelocity (𝓡 2) (q ∘ g) τ) • F (g τ) t

/-- A crossing potential on a set: locally constant off `β`, and with the jump of
`Goldman.crossingJump` along every curve crossing `β` transversally. -/
structure IsPotentialOn (o : Manifold.Orientation (𝓡 2) S) (q : E → S)
    (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    (F : E → Circle → V) (U : Set E) (P : E → V) : Prop where
  /-- The potential is constant near every point off `β`. -/
  eventually_eq : ∀ z ∈ U, q z ∉ range β → ∀ᶠ z' in 𝓝 z, P z' = P z
  /-- The potential jumps at a transversal crossing. -/
  jump : ∀ (g : ℝ → E) (τ : ℝ), g τ ∈ U → ContinuousAt g τ → q (g τ) ∈ range β →
    IsTransverseAt q β g τ →
      ∀ᶠ a in 𝓝[<] τ, ∀ᶠ b in 𝓝[>] τ, P (g b) - P (g a) = crossingJump o q β F g τ

/-- A potential on a set is one on every smaller set. -/
theorem IsPotentialOn.mono {o : Manifold.Orientation (𝓡 2) S} {q : E → S}
    {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} {F : E → Circle → V} {U U' : Set E} {P : E → V}
    (h : IsPotentialOn o q β F U P) (hU : U' ⊆ U) : IsPotentialOn o q β F U' P :=
  ⟨fun z hz => h.eventually_eq z (hU hz), fun g τ hg => h.jump g τ (hU hg)⟩

variable [T2Space S]

/-- **The branches near a point.**  Near a point `p` the curve `β` consists of the branches at
the finitely many parameters over `p`, each the zero set of a coordinate whose sign changes at a
transversal crossing as the crossing sign says. -/
theorem exists_branches (o : Manifold.Orientation (𝓡 2) S) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    (hβ : ∀ t, circleVelocity β t ≠ 0) (p : S) :
    ∃ (W : Set S) (w : Circle → S → ℝ) (θ : Circle → S → Circle) (N : Circle → Set Circle),
      IsOpen W ∧ p ∈ W ∧
      (∀ i ∈ β ⁻¹' {p}, ContinuousOn (w i) W ∧ ContinuousOn (θ i) W ∧ θ i p = i) ∧
      (∀ i ∈ β ⁻¹' {p}, ∀ y ∈ W, w i y = 0 → θ i y ∈ N i ∧ β (θ i y) = y) ∧
      (∀ i ∈ β ⁻¹' {p}, N i ∈ 𝓝 i) ∧
      (∀ i ∈ β ⁻¹' {p}, ∀ j ∈ β ⁻¹' {p}, ∀ t, t ∈ N i → t ∈ N j → i = j) ∧
      (∀ t, β t ∈ W → ∃ i ∈ β ⁻¹' {p}, t ∈ N i ∧ w i (β t) = 0 ∧ θ i (β t) = t) ∧
      ∀ i ∈ β ⁻¹' {p}, ∀ (g : ℝ → S) (τ : ℝ), g τ ∈ W → w i (g τ) = 0 →
        MDifferentiableAt 𝓘(ℝ) (𝓡 2) g τ →
        planeDet (pathVelocity (𝓡 2) g τ) (circleVelocity β (θ i (g τ))) ≠ 0 →
        (∀ᶠ a in 𝓝[<] τ, (SignType.sign (w i (g a)) : ℤ) =
          (orientSign o p : ℤ) * crossingSign o β (θ i (g τ)) (pathVelocity (𝓡 2) g τ)) ∧
        ∀ᶠ b in 𝓝[>] τ, (SignType.sign (w i (g b)) : ℤ) =
          -((orientSign o p : ℤ) * crossingSign o β (θ i (g τ)) (pathVelocity (𝓡 2) g τ)) := by
  have hfin := finite_preimage o β hβ p
  have hbr : ∀ i ∈ β ⁻¹' {p}, _ := fun i hi => exists_branch o β i hi (hβ i)
  choose! δ W w c hδ hW hpW hwc hcc hc0 hzero hu hcross using hbr
  obtain ⟨O, hO, hdisj⟩ := hfin.t2_separation
  have hex : ∀ i ∈ β ⁻¹' {p}, ∃ ε > 0, ε ≤ δ i ∧
      (fun u : ℝ => i * Circle.exp u) '' Metric.ball 0 ε ⊆ O i := fun i hi => by
    have h1 : (fun u : ℝ => i * Circle.exp u) ⁻¹' O i ∈ 𝓝 (0 : ℝ) := by
      rw [← Filter.mem_map, map_mul_circleExp_nhds]
      exact (hO i).2.mem_nhds (hO i).1
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨min ε (δ i), lt_min hε (hδ i hi), min_le_right _ _,
      image_subset_iff.2 fun u hu => hb (Metric.ball_subset_ball (min_le_left _ _) hu)⟩
  choose! ε hε hεδ hεO using hex
  set N : Circle → Set Circle := fun i => (fun u : ℝ => i * Circle.exp u) '' Metric.ball 0 (ε i)
    with hN
  have hNn : ∀ i ∈ β ⁻¹' {p}, N i ∈ 𝓝 i := fun i hi => by
    rw [← map_mul_circleExp_nhds]
    exact image_mem_map (Metric.ball_mem_nhds _ (hε i hi))
  set K : Set Circle := (⋃ i ∈ β ⁻¹' {p}, interior (N i))ᶜ with hK
  have hKc : IsCompact K := (isOpen_biUnion fun i _ => isOpen_interior).isClosed_compl.isCompact
  have hpK : p ∉ β '' K := by
    rintro ⟨t, ht, htp⟩
    exact ht (mem_biUnion (show t ∈ β ⁻¹' {p} from htp)
      (mem_interior_iff_mem_nhds.2 (hNn t htp)))
  set W₀ : Set S := (β '' K)ᶜ ∩ ⋂ i ∈ β ⁻¹' {p}, (W i ∩ c i ⁻¹' Metric.ball 0 (ε i)) with hW₀
  have hW₀o : IsOpen W₀ :=
    ((hKc.image β.contMDiff.continuous).isClosed.isOpen_compl).inter
      (hfin.isOpen_biInter fun i hi =>
        (hcc i hi).isOpen_inter_preimage (hW i hi) Metric.isOpen_ball)
  have hW₀i : ∀ i ∈ β ⁻¹' {p}, ∀ y ∈ W₀, y ∈ W i ∧ c i y ∈ Metric.ball 0 (ε i) :=
    fun i hi y hy => mem_iInter₂.1 hy.2 i hi
  have hsub : ∀ i ∈ β ⁻¹' {p}, W₀ ⊆ W i := fun i hi y hy => (hW₀i i hi y hy).1
  refine ⟨W₀, w, fun i y => i * Circle.exp (c i y), N, hW₀o,
    ⟨hpK, mem_iInter₂.2 fun i hi => ⟨hpW i hi, by
      rw [mem_preimage, hc0 i hi]; exact Metric.mem_ball_self (hε i hi)⟩⟩,
    fun i hi => ⟨(hwc i hi).mono (hsub i hi),
      continuousOn_const.mul
        (Circle.exp.continuous.comp_continuousOn ((hcc i hi).mono (hsub i hi))),
      by simp [hc0 i hi]⟩,
    fun i hi y hy hw => ⟨⟨c i y, (hW₀i i hi y hy).2, rfl⟩,
      hzero i hi y (hsub i hi hy) hw⟩,
    hNn, ?_, ?_, fun i hi g τ hgW hw hg hdet => hcross i hi g τ (hsub i hi hgW) hw hg hdet⟩
  · intro i hi j hj t hti htj
    by_contra hne
    exact (hdisj hi hj hne).le_bot ⟨hεO i hi hti, hεO j hj htj⟩
  · intro t ht
    have htK : t ∉ K := fun h => ht.1 ⟨t, h, rfl⟩
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 (not_not.1 htK)
    obtain ⟨u, hu0, rfl⟩ := interior_subset hti
    have hu1 : |u| < δ i := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, Real.norm_eq_abs] at hu0
      exact hu0.trans_le (hεδ i hi)
    obtain ⟨h1, h2⟩ := hu i hi u hu1 (hsub i hi ht)
    exact ⟨i, hi, ⟨u, hu0, rfl⟩, h1, by simp only [h2]⟩

/-- A transversal crossing with an immersed curve is isolated. -/
theorem eventually_notMem_range (o : Manifold.Orientation (𝓡 2) S) {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hβ : ∀ t, circleVelocity β t ≠ 0) {g : ℝ → S} {τ : ℝ} (hg : MDifferentiableAt 𝓘(ℝ) (𝓡 2) g τ)
    (hdet : ∀ t, β t = g τ → planeDet (pathVelocity (𝓡 2) g τ) (circleVelocity β t) ≠ 0) :
    ∀ᶠ a in 𝓝[≠] τ, g a ∉ range β := by
  obtain ⟨W, w, θ, N, hW, hpW, hcont, hzero, -, -, hmem, hcross⟩ :=
    exists_branches o β hβ (g τ)
  have hfin := finite_preimage o β hβ (g τ)
  have h1 : ∀ i ∈ β ⁻¹' {g τ}, ∀ᶠ a in 𝓝[≠] τ, w i (g a) ≠ 0 := by
    intro i hi
    obtain ⟨-, -, hθ⟩ := hcont i hi
    have hw : w i (g τ) = 0 := by
      obtain ⟨j, hj, -, hwj, hθj⟩ := hmem i (by rw [show β i = g τ from hi]; exact hpW)
      rw [show β i = g τ from hi] at hwj hθj
      have : j = i := by rw [← hθj]; exact ((hcont j hj).2.2).symm
      exact this ▸ hwj
    have hd : planeDet (pathVelocity (𝓡 2) g τ) (circleVelocity β (θ i (g τ))) ≠ 0 :=
      hdet _ (by rw [hθ]; exact hi)
    have hne : (orientSign o (g τ) : ℤ) * crossingSign o β (θ i (g τ)) (pathVelocity (𝓡 2) g τ) ≠
        0 := by
      refine mul_ne_zero (Units.ne_zero _) (mul_ne_zero (Units.ne_zero _) ?_)
      rcases hd.lt_or_gt with h | h
      · rw [sign_neg h]; simp
      · rw [sign_pos h]; simp
    obtain ⟨hl, hr⟩ := hcross i hi g τ hpW hw hg hd
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    constructor
    · filter_upwards [hl] with a ha h0
      simp only [h0, sign_zero, SignType.coe_zero] at ha
      exact hne ha.symm
    · filter_upwards [hr] with a ha h0
      simp only [h0, sign_zero, SignType.coe_zero, zero_eq_neg] at ha
      exact hne ha
  filter_upwards [(eventually_all_finite hfin).2 h1,
    (hg.continuousAt.eventually (hW.mem_nhds hpW)).filter_mono nhdsWithin_le_nhds]
    with a ha hga ⟨t, ht⟩
  obtain ⟨i, hi, -, hwi, -⟩ := hmem t (ht ▸ hga)
  exact ha i hi (ht ▸ hwi)

variable {q : E → S} {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} {F : E → Circle → V}

/-- **Potentials exist near every point.** -/
theorem exists_isPotentialOn_nhds (o : Manifold.Orientation (𝓡 2) S)
    (hβ : ∀ t, circleVelocity β t ≠ 0) (hq : Continuous q) (hF : IsWeight q β F) (z₀ : E) :
    ∃ (U : Set E) (P : E → V), IsOpen U ∧ z₀ ∈ U ∧ IsPotentialOn o q β F U P := by
  classical
  obtain ⟨W, w, θ, N, hW, hpW, hcont, hzero, hN, hdisj, hmem, hcross⟩ :=
    exists_branches o β hβ (q z₀)
  have hfin := finite_preimage o β hβ (q z₀)
  -- a neighbourhood on which the weights are those at `z₀`
  have hwt : ∀ i ∈ β ⁻¹' {q z₀}, ∀ᶠ z in 𝓝 z₀, ∀ y ∈ W, q z = y → w i y = 0 →
      F z (θ i y) = F z₀ i := by
    intro i hi
    have hlim : Tendsto (fun z => (z, θ i (q z))) (𝓝 z₀) (𝓝 (z₀, i)) := by
      have h := (continuousAt_id (x := z₀)).prodMk
        (((hcont i hi).2.1.continuousAt (hW.mem_nhds hpW)).comp (f := q) hq.continuousAt)
      simpa [ContinuousAt, (hcont i hi).2.2] using h
    filter_upwards [hlim.eventually (hF.eventually_eq z₀ i (Eq.symm hi))] with z hz y hy hzy hw
    have := hz (by rw [hzy, (hzero i hi y hy hw).2])
    rwa [hzy] at this
  obtain ⟨U₁, hU₁sub, hU₁, hzU₁⟩ := eventually_nhds_iff.1 ((eventually_all_finite hfin).2 hwt)
  refine ⟨U₁ ∩ q ⁻¹' W,
    fun z => ∑ i ∈ hfin.toFinset,
      if w i (q z) < 0 then (orientSign o (q z₀) : ℤ) • F z₀ i else 0,
    hU₁.inter (hW.preimage hq), ⟨hzU₁, hpW⟩, ?_, ?_⟩
  · rintro z ⟨-, hzW⟩ hoff
    have hne : ∀ i ∈ β ⁻¹' {q z₀}, ∀ᶠ z' in 𝓝 z,
        (w i (q z') < 0 ↔ w i (q z) < 0) := by
      intro i hi
      have hz0 : w i (q z) ≠ 0 := fun h0 => hoff ⟨_, (hzero i hi _ hzW h0).2⟩
      have hc : ContinuousAt (fun z' => w i (q z')) z :=
        ((hcont i hi).1.continuousAt (hW.mem_nhds hzW)).comp hq.continuousAt
      rcases hz0.lt_or_gt with h | h
      · filter_upwards [hc.eventually (eventually_lt_nhds h)] with z' hz'
        simp [h, hz']
      · filter_upwards [hc.eventually (eventually_gt_nhds h)] with z' hz'
        simp [h.le.not_gt, hz'.le.not_gt]
    filter_upwards [(eventually_all_finite hfin).2 hne] with z' hz'
    exact Finset.sum_congr rfl fun i hi =>
      if_congr (hz' i (hfin.mem_toFinset.1 hi)) rfl rfl
  · rintro g τ ⟨hgU, hgW⟩ hgc - ⟨hg, hdet⟩
    set x := q (g τ) with hx
    set v := pathVelocity (𝓡 2) (q ∘ g) τ with hv
    set I₀ := hfin.toFinset.filter fun i => w i x = 0 with hI₀
    -- the parameters over the crossing point
    have himg : β ⁻¹' {x} = ↑(I₀.image fun i => θ i x) := by
      ext t
      simp only [mem_preimage, mem_singleton_iff, Finset.coe_image, mem_image, Finset.mem_coe,
        hI₀, Finset.mem_filter, hfin.mem_toFinset]
      constructor
      · intro ht
        obtain ⟨i, hi, -, hwi, hθi⟩ := hmem t (ht ▸ hgW)
        rw [ht] at hwi hθi
        exact ⟨i, ⟨hi, hwi⟩, hθi⟩
      · rintro ⟨i, ⟨hi, hwi⟩, rfl⟩
        exact (hzero i hi x hgW hwi).2
    have hinj : InjOn (fun i => θ i x) ↑I₀ := by
      intro i hi j hj hij
      simp only [hI₀, Finset.coe_filter, hfin.mem_toFinset, mem_ofPred_eq] at hi hj
      exact hdisj i hi.1 j hj.1 _ (hzero i hi.1 x hgW hi.2).1
        (by simp only at hij; rw [hij]; exact (hzero j hj.1 x hgW hj.2).1)
    have hjump : crossingJump o q β F g τ =
        ∑ i ∈ I₀, crossingSign o β (θ i x) v • F z₀ i := by
      rw [crossingJump, ← hx, ← hv, himg, finsum_mem_coe_finset, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hI₀, Finset.mem_filter, hfin.mem_toFinset] at hi
      rw [hU₁sub (g τ) hgU i hi.1 x hgW rfl hi.2]
    -- each branch
    have hterm : ∀ i ∈ β ⁻¹' {q z₀}, ∀ᶠ a in 𝓝[<] τ, ∀ᶠ b in 𝓝[>] τ,
        (if w i (q (g b)) < 0 then (orientSign o (q z₀) : ℤ) • F z₀ i else 0) -
          (if w i (q (g a)) < 0 then (orientSign o (q z₀) : ℤ) • F z₀ i else 0) =
          if w i x = 0 then crossingSign o β (θ i x) v • F z₀ i else 0 := by
      intro i hi
      by_cases h0 : w i x = 0
      · obtain ⟨hl, hr⟩ := hcross i hi (q ∘ g) τ hgW h0 hg
          (hdet _ (hzero i hi x hgW h0).2)
        filter_upwards [hl] with a ha
        filter_upwards [hr] with b hb
        rw [if_pos h0]
        simp only [Function.comp_apply, ← hx, ← hv] at ha hb
        have hd : planeDet v (circleVelocity β (θ i x)) ≠ 0 := hdet _ (hzero i hi x hgW h0).2
        have hs : crossingSign o β (θ i x) v = 1 ∨ crossingSign o β (θ i x) v = -1 := by
          rcases Int.units_eq_one_or (orientSign o (β (θ i x))) with h | h <;>
            rcases hd.lt_or_gt with h' | h' <;>
              simp [crossingSign, h, sign_neg, sign_pos, h']
        have hsg : ∀ r : ℝ, ∀ e : ℤ, (SignType.sign r : ℤ) = e →
            (e = 1 → ¬ r < 0) ∧ (e = -1 → r < 0) := fun r e he => by
          constructor <;> intro h1
          · intro hr
            rw [sign_neg hr, h1] at he
            simp at he
          · rcases lt_trichotomy r 0 with hr | hr | hr
            · exact hr
            · simp [hr, h1] at he
            · rw [sign_pos hr, h1] at he
              simp at he
        rcases Int.units_eq_one_or (orientSign o (q z₀)) with hp | hp <;> rcases hs with hs | hs <;>
          simp only [hp, hs, Units.val_one, Units.val_neg, mul_one, mul_neg, neg_neg] at ha hb ⊢
        · simp [(hsg _ _ ha).1 rfl, (hsg _ _ hb).2 rfl]
        · simp [(hsg _ _ ha).2 rfl, (hsg _ _ hb).1 rfl]
        · simp [(hsg _ _ ha).2 rfl, (hsg _ _ hb).1 rfl]
        · simp [(hsg _ _ ha).1 rfl, (hsg _ _ hb).2 rfl]
      · have hc : ContinuousAt (fun σ => w i (q (g σ))) τ :=
          ((hcont i hi).1.continuousAt (hW.mem_nhds hgW)).comp (f := q ∘ g)
            (hq.continuousAt.comp hgc)
        rcases (Ne.lt_or_gt h0) with h | h
        · filter_upwards [(hc.eventually (eventually_lt_nhds h)).filter_mono nhdsWithin_le_nhds]
            with a ha
          filter_upwards [(hc.eventually (eventually_lt_nhds h)).filter_mono nhdsWithin_le_nhds]
            with b hb
          simp [h0, ha, hb]
        · filter_upwards [(hc.eventually (eventually_gt_nhds h)).filter_mono nhdsWithin_le_nhds]
            with a ha
          filter_upwards [(hc.eventually (eventually_gt_nhds h)).filter_mono nhdsWithin_le_nhds]
            with b hb
          simp [h0, ha.le.not_gt, hb.le.not_gt]
    filter_upwards [(eventually_all_finite hfin).2 hterm] with a ha
    filter_upwards [(eventually_all_finite hfin).2 ha] with b hb
    rw [hjump, hI₀, Finset.sum_filter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => hb i (hfin.mem_toFinset.1 hi)

end Goldman

end

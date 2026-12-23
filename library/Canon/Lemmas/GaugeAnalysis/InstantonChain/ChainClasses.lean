/-
The chain group of the singular Floer complex as the free abelian group on the gauge classes of
critical points.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.GaugeFraming

/-!
# The chain group is free on the classes of critical points

When the operators that orient the critical points and the base point are closable and the critical
points are irreducible, the coefficient of an oriented critical point at a class of critical points
is the product of two relative signs, the framing of the class being carried along any gauge
transformation between the connections.  It is a function of the small weight, up to equality for
all small weights.  So an oriented critical point has infinite order, and when the relative signs do
not depend on the weight the chain group is free on the classes.

## Main results

* `GaugeAnalysis.InstantonChain.exists_coefficient`,
  `GaugeAnalysis.InstantonChain.exists_int_coefficient`: the coefficient homomorphism of a class.
* `GaugeAnalysis.InstantonChain.nonempty_chain_equiv_classes`: the chain group is free on the classes.
-/

open scoped Quaternion ContDiff Topology
open Metric SingularInstanton Filter

noncomputable section

namespace GaugeAnalysis.InstantonChain

variable {U V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ} {v : Fin 3 → ℍ[ℝ] → ℝ}
  {θ : Form}

/-- The connection `γ` is the image of `β` under a gauge transformation of `V`. -/
def GaugeRel (V : Set ℍ[ℝ]) (β γ : Form) : Prop :=
  ∃ g ∈ gaugeGroup V, ∀ b, ∀ y ∈ V, γ b y = gaugeTransform g β b y

/-- Gauge equivalence of connections on an open part of the sphere is an equivalence relation. -/
theorem gaugeRel_equivalence (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) :
    Equivalence (GaugeRel V) where
  refl β := ⟨fun _ => 1, ⟨contDiffOn_const, fun _ _ => norm_one⟩, fun b y hy =>
    (gaugeTransform_of_eq_one hU hV (fun _ _ => rfl) β b hy).symm⟩
  symm := fun {β γ} ⟨g, hg, h⟩ => ⟨_, star_mem_gaugeGroup hg, fun b y hy => by
    rw [gaugeTransform_congr (h b y hy), gaugeTransform_star_gaugeTransform hU hV hg β b hy]⟩
  trans := fun {β γ δ} ⟨g, hg, h⟩ ⟨k, hk, h'⟩ => ⟨_, mul_mem_gaugeGroup hg hk, fun b y hy => by
    rw [h' b y hy, gaugeTransform_mul hU hV hg hk β b hy, gaugeTransform_congr (h b y hy)]⟩

/-- At an irreducible connection two gauge transformations with the same effect carry a border of
smooth sections with compact support to the same border. -/
theorem transport_eq_of_same_image (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {β γ : Form}
    (hirr : IsIrreducible V β) {g k : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V)
    (hk : k ∈ gaugeGroup V) (h : ∀ b, ∀ y ∈ V, γ b y = gaugeTransform g β b y)
    (h' : ∀ b, ∀ y ∈ V, γ b y = gaugeTransform k β b y) {o : Border PairPath PairPath}
    (ho : (cylinderData V G).IsTestBorder o) :
    o.transport (gaugeConj g) (gaugeConj g⁻¹) = o.transport (gaugeConj k) (gaugeConj k⁻¹) := by
  have hstab := hirr _ (mul_mem_gaugeGroup hk (star_mem_gaugeGroup hg)) fun b x hx => by
    rw [gaugeTransform_mul hU hV hk (star_mem_gaugeGroup hg) β b hx,
      gaugeTransform_congr ((h' b x hx).symm.trans (h b x hx)),
      gaugeTransform_star_gaugeTransform hU hV hg β b hx]
  obtain ⟨s, hs, hks⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ V, k x = s • g x := by
    have key : ∀ x ∈ V, k x = k x * star (g x) * g x := fun x hx => by
      have h1 : star (g x) * g x = 1 := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hg.2 x hx]
        simp
      rw [mul_assoc, h1, mul_one]
    rcases hstab with e | e
    · exact ⟨1, Or.inl rfl, fun x hx => by rw [key x hx, e x hx, one_mul, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, fun x hx => by rw [key x hx, e x hx, neg_one_mul, neg_one_smul]⟩
  have hc : ∀ x ∈ V, ∀ z : ℍ[ℝ], (g x)⁻¹ * z * g x = (k x)⁻¹ * z * k x ∧
      (g⁻¹ x)⁻¹ * z * g⁻¹ x = (k⁻¹ x)⁻¹ * z * k⁻¹ x := fun x hx z => by
    rcases hs with rfl | rfl <;> simp [hks x hx]
  obtain ⟨m, n, ψ, Q, M⟩ := o
  obtain ⟨h1, h2⟩ := ho
  rw [SobolevData.testForms, testSections_cylinderData V G] at *
  have eψ : (fun j => gaugeConj g (ψ j)) = fun j => gaugeConj k (ψ j) := funext fun j =>
    (isSupportedOn_of_mem_testPairs (h1 j)).gaugeConj_congr fun x hx z => (hc x hx z).1
  have eQ : (fun u => Q (gaugeConj g⁻¹ u)) = fun u => Q (gaugeConj k⁻¹ u) := by
    funext u i
    obtain ⟨η, hη, e⟩ := h2 i
    exact (congrFun e (gaugeConj g⁻¹ u)).symm.trans
      (((isSupportedOn_of_mem_testPairs hη).integralAgainst_congr
        (fun x hx z => (hc x hx z).2) u).trans (congrFun e (gaugeConj k⁻¹ u)))
  exact congrArg (Sigma.mk m) (congrArg (Sigma.mk n) (Prod.ext eψ (Prod.ext eQ rfl)))

variable (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (hG : ∀ a d, SmoothOn (fun y => G y a d) V)
  (hpos : ∀ x ∈ V, (G x).PosDef) (hf : IsHolonomyPerturbation V G A₀ f)
  (hv : ∀ a, SmoothOn (v a) V) (hθ : (cylinderData V G).IsClosable (endOperator V G f v θ))
  (hlin : ∀ β ∈ criticalSet V G A₀ f, (cylinderData V G).IsClosable (endOperator V G f v β))
  (hirr : ∀ β ∈ criticalSet V G A₀ f, IsIrreducible V β)
include hU hV hG hpos hf hv hlin

/-- Framings of a critical point and their relative signs are carried along gauge
transformations. -/
theorem isFraming_and_signGerm_transport {β γ : Form} (hβ : β ∈ criticalSet V G A₀ f)
    {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) (h : ∀ b, ∀ y ∈ V, γ b y = gaugeTransform g β b y)
    {b c : Border PairPath PairPath}
    (hb : (cylinderData V G).IsFraming (endOperator V G f v β) b)
    (hc : (cylinderData V G).IsFraming (endOperator V G f v β) c) :
    (cylinderData V G).IsFraming (endOperator V G f v γ)
        (b.transport (gaugeConj g) (gaugeConj g⁻¹)) ∧
      (cylinderData V G).signGerm (endOperator V G f v γ)
          (b.transport (gaugeConj g) (gaugeConj g⁻¹)) (c.transport (gaugeConj g) (gaugeConj g⁻¹)) =
        (cylinderData V G).signGerm (endOperator V G f v β) b c := by
  have hN := isQuadratic_cylinderData hU hV hG hpos
  have hs : ∀ (δ : Form) (u : PairPath), IsSupportedOn V (endOperator V G f v δ u) :=
    fun δ u => isSupportedOn_transitionOperator V G f v _ _ u
  have hcomm : ∀ φ ∈ testPairs V,
      endOperator V G f v γ (gaugeConj g φ) = gaugeConj g (endOperator V G f v β φ) := fun φ hφ =>
    transitionOperator_gaugeConj hU hV hG (fun x hx => (hpos x hx).det_pos) hf hv hg (fun _ => h) _
      (isSmoothPairOn_of_mem_testPairs (hV ▸ Set.inter_subset_right) hφ)
  exact ⟨isFraming_transport hU hV hg (hs β) (hs γ) hcomm (hlin β hβ) hN hb,
    signGerm_transport hU hV hg (hs β) (hs γ) hcomm (hlin β hβ) hN hb hc⟩

include hθ hirr

/-- The coefficient at the class of the oriented critical point `p`: a homomorphism of the chain
group to functions of the small weight with the value `1` on `p`, a unit on each point of its class
and zero on the other classes.  When the relative signs of framings do not depend on the small
weight, each point of the class is plus or minus `p`. -/
theorem exists_coefficient (p : Generator V G A₀ f v θ) :
    ∃ φ : Chain V G A₀ f v θ →+ (𝓝[>] (0 : ℝ)).Germ ℤ,
      φ (QuotientAddGroup.mk (Finsupp.single p 1)) = 1 ∧
      ∀ q : Generator V G A₀ f v θ,
        (GaugeRel V p.1.1 q.1.1 → IsUnit (φ (QuotientAddGroup.mk (Finsupp.single q 1))) ∧
          ((cylinderData V G).HasSteadySigns (endOperator V G f v θ) →
            (cylinderData V G).HasSteadySigns (endOperator V G f v q.1.1) →
            ∃ s : ℤ, IsUnit s ∧
              (QuotientAddGroup.mk (Finsupp.single q 1) : Chain V G A₀ f v θ) =
                s • QuotientAddGroup.mk (Finsupp.single p 1))) ∧
        (¬ GaugeRel V p.1.1 q.1.1 → φ (QuotientAddGroup.mk (Finsupp.single q 1)) = 0) := by
  classical
  have hE := gaugeRel_equivalence (U := U) hU hV
  have hN := isQuadratic_cylinderData hU hV hG hpos
  have hcrit : ∀ q : Generator V G A₀ f v θ, q.1.1 ∈ criticalSet V G A₀ f :=
    fun q => ⟨q.2.1, q.2.2.1⟩
  -- the framing of `p` carried to `β`, by any of the gauge transformations to it
  let P : Form → Border PairPath PairPath := fun β => if h : GaugeRel V p.1.1 β then
    p.1.2.2.transport (gaugeConj h.choose) (gaugeConj h.choose⁻¹) else p.1.2.2
  have hP : ∀ {β : Form} {g : ℍ[ℝ] → ℍ[ℝ]}, g ∈ gaugeGroup V →
      (∀ b, ∀ y ∈ V, β b y = gaugeTransform g p.1.1 b y) →
      P β = p.1.2.2.transport (gaugeConj g) (gaugeConj g⁻¹) := by
    intro β g hg h
    have hr : GaugeRel V p.1.1 β := ⟨g, hg, h⟩
    show dite _ _ _ = _
    rw [dif_pos hr]
    exact transport_eq_of_same_image hU hV (hirr _ (hcrit p)) hr.choose_spec.1 hg
      hr.choose_spec.2 h p.2.2.2.2.1
  let c : Generator V G A₀ f v θ → (𝓝[>] (0 : ℝ)).Germ ℤ := fun q =>
    if GaugeRel V p.1.1 q.1.1 then
      (cylinderData V G).signGerm (endOperator V G f v θ) q.1.2.1 p.1.2.1 *
        (cylinderData V G).signGerm (endOperator V G f v q.1.1) q.1.2.2 (P q.1.1) else 0
  have hPf : ∀ q : Generator V G A₀ f v θ, GaugeRel V p.1.1 q.1.1 →
      (cylinderData V G).IsFraming (endOperator V G f v q.1.1) (P q.1.1) := by
    rintro q ⟨g, hg, h⟩
    rw [hP hg h]
    exact (isFraming_and_signGerm_transport hU hV hG hpos hf hv hlin (hcrit p) hg h p.2.2.2.2
      p.2.2.2.2).1
  have hrel : ∀ q r : Generator V G A₀ f v θ, q.1.1 = r.1.1 →
      c q = ((cylinderData V G).signGerm (endOperator V G f v θ) q.1.2.1 r.1.2.1 *
        (cylinderData V G).signGerm (endOperator V G f v r.1.1) q.1.2.2 r.1.2.2) * c r := by
    intro q r hqr
    have hq' : (cylinderData V G).IsFraming (endOperator V G f v r.1.1) q.1.2.2 :=
      hqr ▸ q.2.2.2.2
    simp only [c, hqr]
    split_ifs with hr
    · have e1 := SobolevData.signGerm_mul hN hN hθ q.2.2.2.1 r.2.2.2.1 p.2.2.2.1
      have e2 := SobolevData.signGerm_mul hN hN (hlin _ (hcrit r)) hq' r.2.2.2.2
        (hPf r hr)
      exact (congrArg₂ (· * ·) e1.symm e2.symm).trans (mul_mul_mul_comm _ _ _ _)
    · rw [mul_zero]
  have hgauge : ∀ q r : Generator V G A₀ f v θ, ∀ g ∈ gaugeGroup V,
      (∀ b, ∀ y ∈ V, r.1.1 b y = gaugeTransform g q.1.1 b y) → r.1.2.1 = q.1.2.1 →
      r.1.2.2 = q.1.2.2.transport (gaugeConj g) (gaugeConj g⁻¹) → c r = c q := by
    intro q r g hg h e1 e2
    have hiff : GaugeRel V p.1.1 r.1.1 ↔ GaugeRel V p.1.1 q.1.1 :=
      ⟨fun hr => hE.trans hr (hE.symm ⟨g, hg, h⟩), fun hq => hE.trans hq ⟨g, hg, h⟩⟩
    simp only [c]
    by_cases hq : GaugeRel V p.1.1 q.1.1
    · rw [if_pos hq, if_pos (hiff.2 hq), e1, e2]
      obtain ⟨k, hk, hkq⟩ := id hq
      have hkr : ∀ b, ∀ y ∈ V,
          r.1.1 b y = gaugeTransform (fun x => k x * g x) p.1.1 b y := fun b y hy => by
        rw [h b y hy, gaugeTransform_mul hU hV hk hg _ b hy, gaugeTransform_congr (hkq b y hy)]
      have hcomp : p.1.2.2.transport (gaugeConj fun x => k x * g x)
          (gaugeConj (fun x => k x * g x)⁻¹) =
          (P q.1.1).transport (gaugeConj g) (gaugeConj g⁻¹) := by
        rw [hP hk hkq, (gaugeConj_mul k g).1, (gaugeConj_mul k g).2]
        rfl
      rw [hP (mul_mem_gaugeGroup hk hg) hkr, hcomp, (isFraming_and_signGerm_transport hU hV hG hpos
        hf hv hlin (hcrit q) hg h q.2.2.2.2 (hPf q hq)).2]
    · rw [if_neg hq, if_neg (mt hiff.1 hq)]
  let Φ : (Generator V G A₀ f v θ →₀ ℤ) →+ (𝓝[>] (0 : ℝ)).Germ ℤ :=
    Finsupp.liftAddHom fun q => zmultiplesHom _ (c q)
  have hΦ : ∀ q k, Φ (Finsupp.single q k) = k * c q := fun q k => by simp [Φ]
  have hle : relations V G A₀ f v θ ≤ Φ.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x (⟨q, r, s', s, hqr, -, hs', hs, rfl⟩ | ⟨q, r, g, hg, h, e1, e2, rfl⟩)
    · show Φ _ = 0
      rw [map_sub, hΦ, hΦ, hrel q r hqr, SobolevData.signGerm_eq_iff.2 hs',
        SobolevData.signGerm_eq_iff.2 hs]
      push_cast
      ring
    · show Φ _ = 0
      rw [map_sub, hΦ, hΦ, hgauge q r g hg h e1 e2, sub_self]
  have hself : c p = 1 := by
    have h1 : P p.1.1 = p.1.2.2 := by
      have he : gaugeConj (fun _ => (1 : ℍ[ℝ])) = id := by
        funext u t
        simp [gaugeConj]
      rw [hP (g := fun _ => 1) ⟨contDiffOn_const, fun _ _ => norm_one⟩ fun b y hy =>
        (gaugeTransform_of_eq_one hU hV (fun _ _ => rfl) _ b hy).symm]
      rw [show (fun _ : ℍ[ℝ] => (1 : ℍ[ℝ]))⁻¹ = fun _ => 1 from funext fun _ => inv_one, he]
      rfl
    simp only [c, h1, if_pos (hE.refl p.1.1), SobolevData.signGerm_self hN hN hθ p.2.2.2.1,
      SobolevData.signGerm_self hN hN (hlin _ (hcrit p)) p.2.2.2.2, mul_one]
  have hval : ∀ q, (QuotientAddGroup.lift _ Φ hle) (QuotientAddGroup.mk (Finsupp.single q 1)) =
      c q := fun q => (hΦ q 1).trans (by rw [Int.cast_one, one_mul])
  refine ⟨QuotientAddGroup.lift _ Φ hle, (hval p).trans hself, fun q => ⟨fun hq => ⟨?_, ?_⟩,
    fun hq => (hval q).trans (by simp [c, hq])⟩⟩
  · rw [hval]
    simp only [c, if_pos hq]
    exact (SobolevData.isUnit_signGerm hN hN hθ q.2.2.2.1 p.2.2.2.1).mul
      (SobolevData.isUnit_signGerm hN hN (hlin _ (hcrit q)) q.2.2.2.2 (hPf q hq))
  · intro h1 h2
    obtain ⟨s', hs'⟩ := h1 q.2.2.2.1 p.2.2.2.1
    obtain ⟨s, hs⟩ := h2 q.2.2.2.2 (hPf q hq)
    have hu' := SobolevData.isUnit_of_hasRelSign hN hN hθ q.2.2.2.1 p.2.2.2.1 hs'
    have hu := SobolevData.isUnit_of_hasRelSign hN hN (hlin _ (hcrit q)) q.2.2.2.2 (hPf q hq) hs
    refine ⟨s' * s, hu'.mul hu, ?_⟩
    obtain ⟨g, hg, h⟩ := id hq
    let m : Generator V G A₀ f v θ :=
      ⟨(q.1.1, p.1.2.1, P q.1.1), q.2.1, q.2.2.1, p.2.2.2.1, hPf q hq⟩
    have hm : (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V G A₀ f v θ) =
        QuotientAddGroup.mk (Finsupp.single m 1) := by
      rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
      exact AddSubgroup.subset_closure (Or.inr ⟨p, m, g, hg, h, rfl, hP hg h, rfl⟩)
    rw [hm, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one, eq_comm,
      QuotientAddGroup.eq, neg_add_eq_sub]
    exact AddSubgroup.subset_closure (Or.inl ⟨q, m, s', s, rfl, (hu'.mul hu).ne_zero, hs', hs, rfl⟩)

/-- An oriented critical point has infinite order. -/
theorem eq_zero_of_zsmul_eq_zero (p : Generator V G A₀ f v θ) {k : ℤ}
    (hk : k • (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V G A₀ f v θ) = 0) : k = 0 := by
  obtain ⟨φ, hp, -⟩ := exists_coefficient hU hV hG hpos hf hv hθ hlin hirr p
  have h := congrArg φ hk
  rw [map_zsmul, hp, map_zero, zsmul_one] at h
  exact Germ.const_inj.1 h

variable (hsθ : (cylinderData V G).HasSteadySigns (endOperator V G f v θ))
  (hs : ∀ β ∈ criticalSet V G A₀ f, (cylinderData V G).HasSteadySigns (endOperator V G f v β))
include hsθ hs

/-- When the relative signs of framings do not depend on the small weight, the coefficients are
integers. -/
theorem exists_int_coefficient (p : Generator V G A₀ f v θ) :
    ∃ φ : Chain V G A₀ f v θ →+ ℤ, φ (QuotientAddGroup.mk (Finsupp.single p 1)) = 1 ∧
      ∀ q : Generator V G A₀ f v θ,
        (GaugeRel V p.1.1 q.1.1 → IsUnit (φ (QuotientAddGroup.mk (Finsupp.single q 1))) ∧
          (QuotientAddGroup.mk (Finsupp.single q 1) : Chain V G A₀ f v θ) =
            φ (QuotientAddGroup.mk (Finsupp.single q 1)) •
              QuotientAddGroup.mk (Finsupp.single p 1)) ∧
        (¬ GaugeRel V p.1.1 q.1.1 → φ (QuotientAddGroup.mk (Finsupp.single q 1)) = 0) := by
  obtain ⟨φ, hp, hφ⟩ := exists_coefficient hU hV hG hpos hf hv hθ hlin hirr p
  have hinj : ∀ {k l : ℤ}, (k : (𝓝[>] (0 : ℝ)).Germ ℤ) = l → k = l := fun h => Germ.const_inj.1 h
  have hs' : ∀ q : Generator V G A₀ f v θ, GaugeRel V p.1.1 q.1.1 → ∃ s : ℤ, IsUnit s ∧
      (QuotientAddGroup.mk (Finsupp.single q 1) : Chain V G A₀ f v θ) =
        s • QuotientAddGroup.mk (Finsupp.single p 1) := fun q hq =>
    ((hφ q).1 hq).2 hsθ (hs _ ⟨q.2.1, q.2.2.1⟩)
  have hint : ∀ z, ∃ k : ℤ, φ z = k := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [QuotientAddGroup.mk_zero, map_zero, Int.cast_zero]⟩
    | add x y hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨k + l, by rw [QuotientAddGroup.mk_add, map_add, hk, hl, Int.cast_add]⟩
    | single q k =>
      rw [show (QuotientAddGroup.mk (Finsupp.single q k) : Chain V G A₀ f v θ) =
        k • QuotientAddGroup.mk (Finsupp.single q 1) by
          rw [← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul]
      by_cases hq : GaugeRel V p.1.1 q.1.1
      · obtain ⟨s, -, h⟩ := hs' q hq
        exact ⟨k * s, by rw [h, map_zsmul, hp, zsmul_one, zsmul_eq_mul, Int.cast_mul]⟩
      · exact ⟨0, by rw [(hφ q).2 hq, smul_zero, Int.cast_zero]⟩
  choose c hc using hint
  let ψ : Chain V G A₀ f v θ →+ ℤ := AddMonoidHom.mk' c fun z w => hinj (by
    rw [← hc, map_add, hc, hc, Int.cast_add])
  refine ⟨ψ, hinj ((hc _).symm.trans (hp.trans Int.cast_one.symm)), fun q => ⟨fun hq => ?_,
    fun hq => hinj ((hc _).symm.trans (((hφ q).2 hq).trans Int.cast_zero.symm))⟩⟩
  obtain ⟨s, hu, h⟩ := hs' q hq
  have e : ψ (QuotientAddGroup.mk (Finsupp.single q 1)) = s := hinj (by
    rw [show ψ _ = c _ from rfl, ← hc, h, map_zsmul, hp, zsmul_one])
  rw [e]
  exact ⟨hu, h⟩

/-- The chain group is free on the classes of oriented critical points under gauge equivalence of
their connections. -/
theorem nonempty_chain_equiv_classes :
    Nonempty (Chain V G A₀ f v θ ≃+ (Quot (fun q r : Generator V G A₀ f v θ =>
      GaugeRel V q.1.1 r.1.1) →₀ ℤ)) := by
  classical
  set r := fun q r : Generator V G A₀ f v θ => GaugeRel V q.1.1 r.1.1 with hr
  have hE := gaugeRel_equivalence (U := U) hU hV
  have he : Equivalence r := ⟨fun q => hE.refl _, fun h => hE.symm h, fun h h' => hE.trans h h'⟩
  choose φ hφ1 hφ using exists_int_coefficient hU hV hG hpos hf hv hθ hlin hirr hsθ hs
  have hout : ∀ q, GaugeRel V (Quot.out (Quot.mk r q)).1.1 q.1.1 := fun q => by
    exact he.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq (Quot.mk r q)))
  let Ψ : (Quot r →₀ ℤ) →+ Chain V G A₀ f v θ := Finsupp.liftAddHom fun k =>
    zmultiplesHom _ (QuotientAddGroup.mk (Finsupp.single (Quot.out k) 1))
  refine ⟨(AddEquiv.ofBijective Ψ ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    ext k
    have h := congrArg (φ (Quot.out k)) hx
    rw [map_zero] at h
    simp only [Ψ, Finsupp.liftAddHom_apply, Finsupp.sum, map_sum, zmultiplesHom_apply,
      map_zsmul, smul_eq_mul] at h
    rw [Finset.sum_eq_single k] at h
    · rwa [hφ1, mul_one] at h
    · intro l _ hl
      have hne : ¬ GaugeRel V (Quot.out k).1.1 (Quot.out l).1.1 := fun e => hl <| by
        rw [← Quot.out_eq k, ← Quot.out_eq l]
        exact (Quot.sound (r := r) e).symm
      rw [(hφ _ _).2 hne, mul_zero]
    · intro hk
      simp [Finsupp.notMem_support_iff.1 hk]
  · intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, QuotientAddGroup.mk_add]⟩
    | single q k =>
      refine ⟨Finsupp.single (Quot.mk r q) (k * φ (Quot.out (Quot.mk r q))
        (QuotientAddGroup.mk (Finsupp.single q 1))), ?_⟩
      simp only [Ψ, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
      rw [mul_zsmul, ← ((hφ _ q).1 (hout q)).2, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single,
        smul_eq_mul, mul_one]

end GaugeAnalysis.InstantonChain

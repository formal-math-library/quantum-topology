/-
The sign of an instanton over the product cobordism which is gauge equivalent to a constant path.
-/
import Canon.Lemmas.FurtherNotions.HopfInstanton.ProductCobordism
import Canon.Lemmas.FurtherNotions.MovingGauge.Ends
import Canon.Lemmas.FurtherNotions.MovingGauge.Transport

/-!
# The sign of a transform of a constant path

Let an instanton over the product cobordism of unperturbed data be gauge equivalent to a constant
path.  Its limits at the two ends differ by a gauge transformation.  If transport along the
instanton carries a framing of the incoming end to a framing of the outgoing end with a sign, then
this is the relative sign of the two framings at the outgoing end, the first being carried along
that gauge transformation.

## Main results

* `FurtherNotions.HopfInstanton.exists_gauge_transportSign`: **the sign**.
-/

open scoped Manifold Quaternion Topology ContDiff
open Filter Metric SingularInstanton FurtherProofs.Orbifold FurtherNotions.InstantonSigns
  FurtherNotions.MovingGauge

noncomputable section

namespace FurtherNotions.HopfInstanton

section Moves

variable {U V : Set ℍ[ℝ]} {G : Gram} {k : ℝ → ℍ[ℝ] → ℍ[ℝ]} {l : ℍ[ℝ] → ℍ[ℝ]}
  {b : Border PairPath PairPath} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)

/-- The constant path of the gauge transformation one. -/
private theorem isGaugePath_one (V : Set ℍ[ℝ]) : IsGaugePath (fun _ => V) fun _ _ => 1 :=
  ⟨contDiffOn_const, fun _ _ => norm_one, fun _ _ _ => rfl⟩

/-- Borders are moved back along the inverse gauge transformations. -/
private theorem push_symm (hk : IsGaugePath (fun _ => V) k) (b : Border SectionClass SectionClass) :
    (hk.move (G := G) hU hV).symm.push b = (hk.star.move (G := G) hU hV).push b := by
  have h1 : (hk.move (G := G) hU hV).cls.symm = (hk.star.move (G := G) hU hV).cls :=
    (hk.isUnitPath hU hV).conj_symm
  change (⟨b.m, b.n, fun j => (hk.move (G := G) hU hV).cls.symm (b.ψ j), fun u => b.Q
    ((hk.move (G := G) hU hV).cls.symm.symm u), b.M⟩ : Border SectionClass SectionClass) = _
  rw [h1]
  rfl

/-- The gauge transformation one moves no border. -/
private theorem push_one (b : Border SectionClass SectionClass) :
    ((isGaugePath_one V).move (G := G) hU hV).symm.push b = b := by
  have h1 : ((isGaugePath_one V).move (G := G) hU hV).cls = .refl ℝ _ := by
    refine LinearEquiv.ext fun u => MeasureTheory.AEEqFun.ext ?_
    filter_upwards [((isGaugePath_one V).isUnitPath hU hV).coeFn_conj u] with p hp
    refine hp.trans ?_
    simp [conjValue]
  change (⟨b.m, b.n, fun j => ((isGaugePath_one V).move (G := G) hU hV).cls.symm (b.ψ j), fun u =>
    b.Q (((isGaugePath_one V).move (G := G) hU hV).cls.symm.symm u), b.M⟩ :
      Border SectionClass SectionClass) = _
  rw [h1]
  rfl

/-- The classes of a border which is carried along a gauge transformation. -/
private theorem classBorder_gaugeConj (hl : IsGaugePath (fun _ => V) fun _ => l)
    (hb : (cylinderData V G).IsTestBorder b) :
    classBorder (b.transport (gaugeConj l) (gaugeConj l⁻¹)) =
      (hl.move (G := G) hU hV).push (classBorder b) := by
  have h1 : l⁻¹ = fun x => star (l x) :=
    funext fun x => GaugeAnalysis.InstantonChain.inv_eq_star (hl.norm_eq_one 0 x)
  rw [h1, ← Move.classBorder_transport _ hb]
  rfl

/-- The classes of a border at another time. -/
private theorem classBorder_shift (hb : (cylinderData V G).IsTestBorder b) (T : ℝ) :
    classBorder (b.transport (shift T) (shift (-T))) = (shiftMove V G T).push (classBorder b) := by
  rw [← Move.classBorder_transport _ hb]
  rfl

/-- Borders which are carried along two gauge transformations. -/
private theorem transport_transport (g h : ℍ[ℝ] → ℍ[ℝ]) (b : Border PairPath PairPath) :
    (b.transport (gaugeConj g) (gaugeConj g⁻¹)).transport (gaugeConj h) (gaugeConj h⁻¹) =
      b.transport (gaugeConj fun x => g x * h x) (gaugeConj (fun x => g x * h x)⁻¹) := by
  have h1 := GaugeAnalysis.InstantonChain.gaugeConj_mul g h
  rw [h1.1, h1.2]
  rfl

end Moves

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M β β₁ β₀ : Form}
  {A : PairPath}

/-- Framings of the operator which orients a connection and their relative signs are carried along
gauge transformations. -/
private theorem transport_gaugeConj (a : AuxData Γ M) (h0 : a.perturbation = fun _ => 0)
    (X : TangentField Γ.link) (hβ : β ∈ configurationSpace Γ.complement a.metric M)
    {l : ℍ[ℝ] → ℍ[ℝ]} (hl : l ∈ gaugeGroup Γ.complement)
    (h : ∀ b, ∀ x ∈ Γ.complement, β₁ b x = gaugeTransform l β b x)
    {b c : Border PairPath PairPath}
    (hb : (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric X.toFun) β) b)
    (hc : (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric X.toFun) β) c) :
    (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
        a.perturbation (unitField a.metric X.toFun) β₁)
          (b.transport (gaugeConj l) (gaugeConj l⁻¹)) ∧
      ∀ s, (cylinderData Γ.complement a.metric).HasRelSign (endOperator Γ.complement a.metric
        a.perturbation (unitField a.metric X.toFun) β) b c s →
          (cylinderData Γ.complement a.metric).HasRelSign (endOperator Γ.complement a.metric
            a.perturbation (unitField a.metric X.toFun) β₁)
              (b.transport (gaugeConj l) (gaugeConj l⁻¹))
                (c.transport (gaugeConj l) (gaugeConj l⁻¹)) s := by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  have hD (γ : Form) (u : PairPath) := GaugeAnalysis.InstantonChain.isSupportedOn_transitionOperator
    Γ.complement a.metric a.perturbation (unitField a.metric X.toFun) (fun _ => γ)
      (fun t => Real.smoothTransition (-t)) u
  have hcomm := fun φ hφ => GaugeAnalysis.InstantonChain.transitionOperator_gaugeConj hU hV
    (GaugeAnalysis.InstantonChain.smoothOn_metric a)
      (fun x hx => (GaugeAnalysis.InstantonChain.posDef_metric a hx).det_pos)
        a.isAdmissible.2.2.2.1 (GaugeAnalysis.InstantonChain.smoothOn_unitField a X) hl (fun _ => h)
          (fun t => Real.smoothTransition (-t))
            (isSmoothPairOn_of_mem_testPairs (φ := φ) (hV ▸ Set.inter_subset_right) hφ)
  have hc' := a.isClosable_endOperator X h0 hβ
  refine ⟨GaugeAnalysis.InstantonChain.isFraming_transport hU hV hl (hD β) (hD β₁) hcomm hc'
    a.isQuadratic_cylinderData hb, fun s hs => ?_⟩
  rw [← SobolevData.signGerm_eq_iff] at hs ⊢
  rw [← hs]
  exact GaugeAnalysis.InstantonChain.signGerm_transport hU hV hl (hD β) (hD β₁) hcomm hc'
    a.isQuadratic_cylinderData hb hc

/-- **The sign** of an instanton over the product cobordism of unperturbed data which is gauge
equivalent to a constant path. -/
theorem exists_gauge_transportSign (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) (h0 : a.perturbation = fun _ => 0)
    (hβ : β ∈ configurationSpace Γ.complement a.metric M)
    (hβ₁ : β₁ ∈ configurationSpace Γ.complement a.metric M)
    (hβ₀ : β₀ ∈ configurationSpace Γ.complement a.metric M) (X : TangentField Γ.link)
    {J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : ∀ u : Pair, restrict Γ.complement (applyMatrix (fun x => -(J x).transpose) u) =
      restrict Γ.complement (complexStructure a.metric (unitField a.metric X.toFun) u))
    (hJ2 : ∀ x ∈ Γ.complement, J x * J x = -1)
    (hA : a.productCobordism.IsInstanton β₁ β₀ A)
    (hg : A ∈ cobordismGaugeOrbit a.productCobordism.complement fun _ => (0, β)) :
    ∃ g ∈ gaugeGroup Γ.complement,
      (∀ b, ∀ y ∈ Γ.complement, β₀ b y = gaugeTransform g β₁ b y) ∧
      ∀ (e o o' : Border PairPath PairPath) (s σ : ℤ), e.m = 0 ∧ e.n = 0 →
        (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
          a.perturbation (unitField a.metric X.toFun) β₁) o →
        (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
          a.perturbation (unitField a.metric X.toFun) β₀) o' →
        (cylinderData Γ.complement a.metric).HasRelSign (endOperator Γ.complement a.metric
          a.perturbation (unitField a.metric X.toFun) β₀)
            (o.transport (gaugeConj g) (gaugeConj g⁻¹)) o' s →
        HasTransportSign a.productCobordism.complement a.productCobordism.metric
          a.productCobordism.perturbation (fun _ => J)
            (fun T => e.append (o.transport (shift (-T)) (shift T))) o' A σ → σ = s := by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  have hGs := GaugeAnalysis.InstantonChain.smoothOn_metric a
  have hG : ∀ x ∈ Γ.complement, (a.metric x).PosDef :=
    fun _ => GaugeAnalysis.InstantonChain.posDef_metric a
  have hw := GaugeAnalysis.InstantonChain.smoothOn_unitField a X
  have hβs := a.smoothOn_of_mem hβ
  rw [a.complement_productCobordism] at hg
  obtain ⟨h, hh, ht⟩ := exists_isTransform hU hV hg
  obtain ⟨l₁, l₀, ⟨hl₁, t₁, e₁⟩, hl₀, t₀, e₀⟩ := exists_limits a hβs
    (a.smoothOn_of_mem hβ₁) (a.smoothOn_of_mem hβ₀) hA hh ht
  have g₁ : l₁ ∈ gaugeGroup Γ.complement := hl₁.mem_gaugeGroup 0
  have g₀ : l₀ ∈ gaugeGroup Γ.complement := hl₀.mem_gaugeGroup 0
  have e₁' (b) (y) (hy : y ∈ Γ.complement) :
      β b y = gaugeTransform (fun x => star (l₁ x)) β₁ b y := by
    rw [gaugeTransform_congr (e₁ b y hy), gaugeTransform_star_gaugeTransform hU hV g₁ β b hy]
  have e₀' (b) (y) (hy : y ∈ Γ.complement) :
      β b y = gaugeTransform (fun x => star (l₀ x)) β₀ b y := by
    rw [gaugeTransform_congr (e₀ b y hy), gaugeTransform_star_gaugeTransform hU hV g₀ β b hy]
  have hg : (fun x => star (l₁ x) * l₀ x) ∈ gaugeGroup Γ.complement :=
    mul_mem_gaugeGroup (star_mem_gaugeGroup g₁) g₀
  have eg (b) (y) (hy : y ∈ Γ.complement) :
      β₀ b y = gaugeTransform (fun x => star (l₁ x) * l₀ x) β₁ b y := by
    rw [gaugeTransform_mul hU hV (star_mem_gaugeGroup g₁) g₀ β₁ b hy, e₀ b y hy,
      gaugeTransform_congr (e₁' b y hy)]
  refine ⟨_, hg, eg, fun e o o' s σ he ho ho' hs hσ => ?_⟩
  -- the framings, carried to the constant path
  have f₁ := (transport_gaugeConj a h0 X hβ₁ (star_mem_gaugeGroup g₁) e₁' ho ho).1
  have f₀ := (transport_gaugeConj a h0 X hβ₀ (star_mem_gaugeGroup g₀) e₀' ho' ho').1
  have f := (transport_gaugeConj a h0 X hβ₀ (star_mem_gaugeGroup g₀) e₀'
    (transport_gaugeConj a h0 X hβ₁ hg eg ho ho).1 ho').2 s hs
  have hl : (fun x => star (l₁ x) * l₀ x * star (l₀ x)) = fun x => star (l₁ x) := funext fun x => by
    rw [mul_assoc, mul_star_of_norm_eq_one (hl₀.norm_eq_one 0 x), mul_one]
  rw [transport_transport, hl] at f
  have key := (ha.hasTransportSign_const_iff a.isAdmissible.2.2.1 a.isSingularModel hβ X hJ hJ2
    f₁ f₀ f he).2 rfl
  obtain ⟨N, R, r, -, hr⟩ := exists_isRead ha
  obtain ⟨v, hr⟩ := hr X
  have := hr.compactSpace
  obtain ⟨𝒮, h𝒮⟩ := hr.isSphere.exists_weightedSpaces
  rw [a.complement_productCobordism] at hσ
  have hP (t B b) (x) (_ : x ∈ Γ.complement) : a.productCobordism.perturbation t B b x = 0 := by
    obtain ⟨c, hc⟩ := exists_endPerturbation_eq Γ a.metric a.perturbation t
    refine (hc B b x).trans ?_
    simp [h0, variation_const hU hV, starTwo]
  rw [h0] at hr
  have hm := intertwines_deformedOperator hU hV hh hGs hG hP ht hw hJ hJ2
  have hm' := intertwines_deformedOperator hU hV (isGaugePath_one _) hGs hG
    (P := fun _ B => starTwo a.metric (variation Γ.complement a.perturbation B))
      (fun t B b x _ => by simp [h0, variation_const hU hV, starTwo]) (A := fun _ => (0, β))
        (fun t x hx => ⟨by simp, fun b =>
          (gaugeTransform_of_eq_one hU hV (fun _ _ => rfl) β b hx).symm⟩) hw hJ hJ2
  have h1 {b : Border PairPath PairPath} (hb : (cylinderData Γ.complement a.metric).IsTestBorder b)
      (T : ℝ) := neg_neg T ▸ classBorder_shift hb (-T)
  have h2 {m : ℤ} (hm : m = 1 ∨ m = -1) : m ≠ 0 := by rcases hm with rfl | rfl <;> decide
  have hA' := exists_transportSign hr h𝒮 hβ hG hm he hσ
  have hB' := exists_transportSign hr h𝒮 hβ hG hm' he key
  simp only [push_symm, h1 ho.1, classBorder_shift ho'.1] at hA'
  simp only [push_one, h1 f₁.1, classBorder_shift f₀.1, classBorder_gaugeConj hU hV hl₁.star ho.1,
    classBorder_gaugeConj hU hV hl₀.star ho'.1] at hB'
  exact eq_of_transportSign hr h𝒮 hβ hU hV a.isQuadratic_cylinderData hh.star hl₁.star hl₀.star
    (fun x => (t₁ x).star) (fun x => (t₀ x).star) ho.1 ho'.1 (h2 hσ.1) (h2 key.1) hA' hB'

end FurtherNotions.HopfInstanton

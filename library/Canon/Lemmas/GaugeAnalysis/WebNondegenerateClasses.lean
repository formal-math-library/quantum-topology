/-
Critical points and their non-degeneracy are properties of classes of marked connections.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GradientCovariance
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebHessianLinearisation

/-!
# Non-degeneracy is a property of classes

An isomorphism of marked connections conjugates sections and 1-forms of the adjoint bundle and
commutes with the covariant operators and with the linearised gradient of any perturbation.  Hence
it carries the kernel of the extended Hessian at the one connection into that at the other:
criticality and non-degeneracy depend only on the class of a marked connection.  A non-degenerate
critical point is rigid to first order: a 1-form in Coulomb gauge along which the vector field
stays zero to first order is zero.

## Main results

* `GaugeAnalysis.extendedHessian_conj`: covariance of the extended Hessian.
* `GaugeAnalysis.mem_criticalSet_iff_of_isIso`, `GaugeAnalysis.isNondegenerate_iff_of_isIso`: both notions
  are invariant under isomorphisms of marked connections.
* `GaugeAnalysis.eq_zero_of_isNondegenerate`: rigidity of a non-degenerate critical point.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M}

/-- A section conjugated by rotations of the frames. -/
def conjSection {A : BifoldAtlas n I M S} (τ : FrameZeroForm A) (γ : FrameZeroForm A) :
    FrameZeroForm A :=
  fun i x => τ i x * γ i x * star (τ i x)

/-- An isomorphism of bundles conjugates sections of the first to sections of the second. -/
theorem isZeroForm_conjSection {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) :
    Q.IsZeroForm (conjSection τ γ) := by
  refine ⟨fun i => ((hτ.1 i).clm_comp (hγ.1 i)).clm_comp
      (BifoldConnection.contDiff_star.comp_contDiffOn (hτ.1 i)), fun i x hx => ?_, fun i x => ?_,
    fun i j V ψ hψ r hr hf => ?_⟩
  · simp [conjSection, hγ.2.1 i x hx]
  · simp only [conjSection, star_mul, star_star, hγ.2.2.1 i x, mul_assoc, neg_mul_end3,
      mul_neg_end3]
  · have hi := hψ.2.1 hr
    have hc := (hψ.2.2.2.2 r hr).symm
    have hj : A.IsRegularPoint j (ψ r) := ⟨hψ.2.2.1 hr, not_not.1 fun h =>
      ((A.chart_mem_iff i r hi).1 (hc ▸ (A.chart_mem_iff j _ (hψ.2.2.1 hr)).2 h)) hf⟩
    have hQ : Q.transition i j r (ψ r) =
        τ j (ψ r) * P.transition i j r (ψ r) * star (τ i r) := by
      rw [← hτ.2.2 i j r (ψ r) ⟨hi, hf⟩ hj hc, mul_assoc,
        mul_star_of_isRotation (hτ.2.1 i r hi), mul_one]
    rw [hQ, conjSection, conjSection]
    simp only [mul_assoc]
    rw [← mul_assoc (star (τ j (ψ r))), (hτ.2.1 j _ hj.1).1, one_mul,
      ← mul_assoc (γ j (ψ r)), hγ.2.2.2 i j V ψ hψ r hr hf, ← mul_assoc (star (τ i r)),
      (hτ.2.1 i r hi).1, one_mul]
    simp only [mul_assoc]

/-- A covariant partial derivative commutes with conjugation by rotations that carry one
connection to the other. -/
theorem covAt_conj {T f : Coord n → End3} {b b' : Coord n → Fin n → End3} {x : Coord n}
    {μ : Fin n} (hT : DifferentiableAt ℝ T x) (hR : ∀ᶠ y in 𝓝 x, IsRotation (T y))
    (hf : DifferentiableAt ℝ f x) (h : b' x μ * T x = T x * b x μ - pderiv μ T x) :
    covAt b' μ (fun y => T y * f y * star (T y)) x = T x * covAt b μ f x * star (T x) := by
  have hs : DifferentiableAt ℝ (fun y => star (T y)) x :=
    ((starL' ℝ : End3 ≃L[ℝ] End3).differentiableAt).comp x hT
  rw [covAt_conjugate (φ := fun y => T y * f y * star (T y)) hT ((hT.mul hf).mul hs) hf h
      (hR.mono fun y hy => by simp only [mul_assoc, hy.1, mul_one]),
    mul_assoc, mul_star_of_isRotation hR.self_of_nhds, mul_one]
  rfl

section Covariance

variable {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {τ : FrameZeroForm A}
  {B B' : FrameOneForm A} {i : A.Index} {x : Coord n}

/-- The rotations of an isomorphism near a point of a chart. -/
theorem eventually_isRotation (hτ : P.IsBundleIso Q τ) (hx : x ∈ A.domain i) :
    DifferentiableAt ℝ (τ i) x ∧ ∀ᶠ y in 𝓝 x, IsRotation (τ i y) :=
  ⟨((hτ.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp),
    mem_of_superset ((A.isOpen_domain i).mem_nhds hx) fun y hy => hτ.2.1 i y hy⟩

/-- Covariance of the covariant derivative of a section. -/
theorem covDeriv_conj (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B') {γ : FrameZeroForm A}
    (hγ : P.IsZeroForm γ) (hx : x ∈ A.domain i) (μ : Fin n) :
    covDeriv B' (conjSection τ γ) i x μ = τ i x * covDeriv B γ i x μ * star (τ i x) :=
  covAt_conj (eventually_isRotation hτ hx).1 (eventually_isRotation hτ hx).2
    (((hγ.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp))
    (hc i x hx μ)

/-- Covariance of the covariant curl of a 1-form. -/
theorem covCurl_conj (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B') {b : FrameOneForm A}
    (hb : P.IsOneForm b) (hx : x ∈ A.domain i) (μ ν : Fin n) :
    covCurl B' (conjForm τ b) i x μ ν = τ i x * covCurl B b i x μ ν * star (τ i x) := by
  have e : ∀ (C a : FrameOneForm A) (κ η : Fin n), covCurl C a i x κ η =
      covAt (C i) κ (fun y => a i y η) x - covAt (C i) η (fun y => a i y κ) x := fun C a κ η => by
    simp only [covCurl, covAt]
    abel
  have d : ∀ κ, DifferentiableAt ℝ (fun y => b i y κ) x := fun κ =>
    ((hb.1 i κ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  rw [e, e, mul_sub, sub_mul]
  exact congrArg₂ (· - ·)
    (covAt_conj (eventually_isRotation hτ hx).1 (eventually_isRotation hτ hx).2 (d ν) (hc i x hx μ))
    (covAt_conj (eventually_isRotation hτ hx).1 (eventually_isRotation hτ hx).2 (d μ) (hc i x hx ν))

/-- Covariance of the formal adjoint of the covariant derivative. -/
theorem covAdjoint_conj (g : BifoldMetric A) (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B')
    {b : FrameOneForm A} (hb : P.IsOneForm b) (hx : x ∈ A.domain i) :
    covAdjoint g B' (conjForm τ b) i x = τ i x * covAdjoint g B b i x * star (τ i x) := by
  have e : ∀ κ, raised g (conjForm τ b) i κ = fun y => τ i y * raised g b i κ y * star (τ i y) :=
    fun κ => funext fun y => by
      simp only [raised, conjForm, Finset.mul_sum, Finset.sum_mul, GaugeAnalysis.mul_smul_end3,
        GaugeAnalysis.smul_mul_end3]
  have d : ∀ κ, DifferentiableAt ℝ (raised g b i κ) x := fun κ =>
    (((contDiffOn_sqrt_det g i).smul (ContDiffOn.sum fun ν _ =>
      (contDiffOn_inv_gram g i κ ν).smul (hb.1 i ν))).contDiffAt
        ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  show -((Real.sqrt (g.gram i x).det)⁻¹ • ∑ κ, covAt (B' i) κ (raised g (conjForm τ b) i κ) x) =
    τ i x * -((Real.sqrt (g.gram i x).det)⁻¹ • ∑ κ, covAt (B i) κ (raised g b i κ) x) *
      star (τ i x)
  simp only [e, covAt_conj (eventually_isRotation hτ hx).1 (eventually_isRotation hτ hx).2
    (d _) (hc i x hx _), mul_neg_end3, neg_mul_end3, Finset.mul_sum, Finset.sum_mul,
    GaugeAnalysis.mul_smul_end3, GaugeAnalysis.smul_mul_end3]

end Covariance

section Three

variable {A : BifoldAtlas 3 I M S} {P Q : BifoldBundle A} {τ : FrameZeroForm A}
  {B B' : FrameOneForm A} {i : A.Index} {x : Coord 3}
variable [IsManifold I ∞ M] [T2Space M] (g : BifoldMetric A) (π : Perturbation A U w)
  {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift Q (U \ (S ∪ w))}

/-- Covariance of the linearised gradient of a perturbation. -/
theorem gradientDeriv_conj (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B') (hB : P.IsConnection B)
    (hB' : Q.IsConnection B') (hL : L.IsCompatible L' (U \ (S ∪ w)) τ) {b : FrameOneForm A}
    (hb : P.IsOneForm b) (hx : x ∈ A.domain i) (μ : Fin 3) :
    π.gradientDeriv g L' B' (conjForm τ b) i x μ =
      τ i x * π.gradientDeriv g L B b i x μ * star (τ i x) := by
  have hs := hτ.2.1 i x hx
  have hf : (fun s : ℝ => π.gradient g L' (B' + s • conjForm τ b) i x μ) =
      fun s : ℝ => τ i x * π.gradient g L (B + s • b) i x μ * star (τ i x) := funext fun s => by
    rw [gradient_eq_conjForm π g hτ (carries_add_smul hτ.2.1 hc b s)
      (isConnection_add hB (isOneForm_smul s hb))
      (isConnection_add hB' (isOneForm_smul s (isOneForm_conjForm hτ hb))) hL]
    rfl
  show deriv (fun s : ℝ => π.gradient g L' (B' + s • conjForm τ b) i x μ) 0 =
    τ i x * deriv (fun s : ℝ => π.gradient g L (B + s • b) i x μ) 0 * star (τ i x)
  rw [hf]
  by_cases h : DifferentiableAt ℝ (fun s : ℝ => π.gradient g L (B + s • b) i x μ) 0
  · exact ((h.hasDerivAt.const_mul (τ i x)).mul_const (star (τ i x))).deriv
  · rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt fun h' => h ?_,
      mul_zero, zero_mul]
    refine ((h'.const_mul (star (τ i x))).mul_const (τ i x)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    show _ = star (τ i x) * (τ i x * _ * star (τ i x)) * τ i x
    rw [← mul_assoc (star (τ i x)), ← mul_assoc (star (τ i x)), hs.1, one_mul, mul_assoc, hs.1,
      mul_one]

/-- An isomorphism of marked bundles that carries one connection to another intertwines their
extended Hessians. -/
theorem extendedHessian_conj (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B')
    (hB : P.IsConnection B) (hB' : Q.IsConnection B') (hL : L.IsCompatible L' (U \ (S ∪ w)) τ)
    {u : FramePair A} (h₀ : P.IsZeroForm u.1) (h₁ : P.IsOneForm u.2) (hx : x ∈ A.domain i) :
    (extendedHessian g π L' B' (conjSection τ u.1, conjForm τ u.2)).1 i x =
        τ i x * (extendedHessian g π L B u).1 i x * star (τ i x) ∧
      ∀ μ, (extendedHessian g π L' B' (conjSection τ u.1, conjForm τ u.2)).2 i x μ =
        τ i x * (extendedHessian g π L B u).2 i x μ * star (τ i x) := by
  constructor
  · show -covAdjoint g B' (conjForm τ u.2) i x = τ i x * -covAdjoint g B u.2 i x * star (τ i x)
    rw [covAdjoint_conj g hτ hc h₁ hx, mul_neg_end3, neg_mul_end3]
  · intro μ
    show starTwo g (covCurl B' (conjForm τ u.2)) i x μ +
        π.gradientDeriv g L' B' (conjForm τ u.2) i x μ - covDeriv B' (conjSection τ u.1) i x μ =
      τ i x * (starTwo g (covCurl B u.2) i x μ + π.gradientDeriv g L B u.2 i x μ -
        covDeriv B u.1 i x μ) * star (τ i x)
    rw [gradientDeriv_conj g π hτ hc hB hB' hL h₁ hx μ, covDeriv_conj hτ hc h₀ hx μ,
      starTwo_conj g (fun κ η => covCurl_conj hτ hc h₁ hx κ η) μ]
    simp only [mul_add, add_mul, mul_sub, sub_mul]

/-- A non-degenerate connection carried by an isomorphism of marked bundles comes from a
non-degenerate one. -/
theorem isNondegenerate_of_carries (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B')
    (hB : P.IsConnection B) (hB' : Q.IsConnection B') (hL : L.IsCompatible L' (U \ (S ∪ w)) τ)
    (h : IsNondegenerate g π L' B') : IsNondegenerate g π L B := by
  intro u h₀ h₁ hu
  have h0 := h (conjSection τ u.1, conjForm τ u.2) (isZeroForm_conjSection hτ h₀)
    (isOneForm_conjForm hτ h₁) fun i x hx => by
      obtain ⟨e₁, e₂⟩ := extendedHessian_conj g π hτ hc hB hB' hL h₀ h₁ hx
      refine ⟨by rw [e₁, (hu i x hx).1, mul_zero, zero_mul], funext fun μ => ?_⟩
      rw [e₂ μ, (hu i x hx).2]
      simp
  have cancel : ∀ (i : A.Index) (x : Coord 3) (a : End3), (x ∉ A.domain i → a = 0) →
      τ i x * a * star (τ i x) = 0 → a = 0 := fun i x a ha e => by
    by_cases hx : x ∈ A.domain i
    · have hs := (hτ.2.1 i x hx).1
      calc a = star (τ i x) * (τ i x * a * star (τ i x)) * τ i x := by
            rw [← mul_assoc (star (τ i x)), ← mul_assoc (star (τ i x)), hs, one_mul, mul_assoc,
              hs, mul_one]
        _ = 0 := by rw [e, mul_zero, zero_mul]
    · exact ha hx
  refine Prod.ext (funext fun i => funext fun x => cancel i x _ (h₀.2.1 i x) ?_)
    (funext fun i => funext fun x => funext fun μ =>
      cancel i x _ (fun hx => congrFun (h₁.2.1 i x hx) μ) ?_)
  · exact congrFun (congrFun (congrArg Prod.fst h0) i) x
  · exact congrFun (congrFun (congrFun (congrArg Prod.snd h0) i) x) μ

variable {c c' : MarkedConnection A U w}

/-- **Non-degeneracy is a property of a class**: isomorphic marked connections are non-degenerate
together, for every perturbation. -/
theorem isNondegenerate_iff_of_isIso (h : c.IsIso c' τ) :
    IsNondegenerate g π c'.spin c'.form ↔ IsNondegenerate g π c.spin c.form :=
  have h' := isIso_symm h
  ⟨isNondegenerate_of_carries g π h.1 h.2.1 c.isConnection c'.isConnection h.2.2,
    isNondegenerate_of_carries g π h'.1 h'.2.1 c'.isConnection c.isConnection h'.2.2⟩

/-- A critical point is carried by an isomorphism of marked connections to a critical point, for
every perturbation. -/
theorem mem_criticalSet_of_isIso (h : c.IsIso c' τ) (hc : c.form ∈ criticalForms g π c.spin) :
    c'.form ∈ criticalForms g π c'.spin := by
  refine ⟨c'.isConnection, fun i x hx => funext fun μ => ?_⟩
  have hF : ∀ κ η, curvature c'.form i x κ η = τ i x * curvature c.form i x κ η * star (τ i x) :=
    fun κ η => by
      rw [← curvature_mul_of_carries h.1.1 c.isConnection.1 c'.isConnection.1 h.2.1 hx κ η,
        mul_assoc, mul_star_of_isRotation (h.1.2.1 i x hx), mul_one]
  show starTwo g (curvature c'.form) i x μ + π.gradient g c'.spin c'.form i x μ = 0
  rw [starTwo_conj g hF μ, gradient_eq_conjForm π g h.1 h.2.1 c.isConnection c'.isConnection h.2.2,
    conjForm, ← add_mul, ← mul_add,
    show starTwo g (curvature c.form) i x μ + π.gradient g c.spin c.form i x μ = 0 from
      congrFun (hc.2 i x hx) μ, mul_zero, zero_mul]

/-- **Criticality is a property of a class**, for every perturbation: the classes of critical
points are whole classes of marked connections. -/
theorem mem_criticalSet_iff_of_isIso (h : c.IsIso c' τ) :
    c'.form ∈ criticalForms g π c'.spin ↔ c.form ∈ criticalForms g π c.spin :=
  ⟨mem_criticalSet_of_isIso g π (isIso_symm h), mem_criticalSet_of_isIso g π h⟩

omit [IsManifold I ∞ M] [T2Space M] in
/-- A non-degenerate critical point is rigid to first order: a 1-form in Coulomb gauge with it
along which the linearised vector field vanishes is zero. -/
theorem eq_zero_of_isNondegenerate (h : IsNondegenerate g π L B) {b : FrameOneForm A}
    (hb : P.IsOneForm b) (hgauge : ∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0)
    (hlin : ∀ i, ∀ x ∈ A.domain i, ∀ μ,
      starTwo g (covCurl B b) i x μ + π.gradientDeriv g L B b i x μ = 0) : b = 0 := by
  have h0 : P.IsZeroForm (0 : FrameZeroForm A) :=
    ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp [star_zero_end3],
      fun _ _ _ _ _ _ _ _ => by simp⟩
  have key := h (0, b) h0 hb fun i x hx => ⟨?_, funext fun μ => ?_⟩
  · exact congrArg Prod.snd key
  · show -covAdjoint g B b i x = 0
    rw [hgauge i x hx, neg_zero]
  · show starTwo g (covCurl B b) i x μ + π.gradientDeriv g L B b i x μ - covDeriv B 0 i x μ = 0
    have hd : covDeriv B 0 i x μ = 0 := by simp [covDeriv, pderiv]
    rw [hlin i x hx μ, hd, sub_zero]

end Three

end GaugeAnalysis

end

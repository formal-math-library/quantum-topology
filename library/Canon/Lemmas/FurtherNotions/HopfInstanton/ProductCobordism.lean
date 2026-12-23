/-
The flat connection of the Hopf link with its arc over the product cobordism.
-/
import Canon.Lemmas.GaugeAnalysis.DefiningFunction
import Canon.Lemmas.InstantonFloer.ProductCobordism
import Canon.Lemmas.InstantonFloer.StandardCylinder
import Canon.Lemmas.FurtherNotions.HopfInstanton.ExistsData
import Canon.Lemmas.FurtherNotions.SingularFamilies.ConstantSign

/-!
# The flat connection over the product cobordism

Over the product cobordism of a link with an arc the perturbation of the ends is switched off in the
middle.  For the Hopf link of two great circles with its quarter circle there are auxiliary data
whose perturbation has no influence on the Hessian at the flat connection.  So over the product
cobordism the linearised operator at this connection is that without a perturbation.

## Main definitions

* `FurtherNotions.HopfInstanton.IsNeutral`: perturbations without influence on the Hessian.

## Main results

* `FurtherNotions.HopfInstanton.exists_endPerturbation_eq`: the perturbation of the product cobordism.
* `FurtherNotions.HopfInstanton.exists_isNeutral`: auxiliary data of the Hopf link.
* `FurtherNotions.HopfInstanton.isIsolatedInstanton`: **the flat connection** is an isolated solution.
* `FurtherNotions.HopfInstanton.isFraming_productCobordism`: its operator is framed by the border
  without unknowns and equations.
* `FurtherNotions.HopfInstanton.hasTransportSign_productCobordism_iff`: **the product formula**.
-/

open scoped Quaternion
open Set SingularInstanton

noncomputable section

namespace FurtherNotions.HopfInstanton

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
  {M β : Form} {f : Form → ℝ}

/-- Without secondary perturbations the perturbation of the product cobordism is at each time a
multiple of the gradient of the perturbation of the link. -/
theorem exists_endPerturbation_eq (Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (G : Gram) (f : Form → ℝ) (t : ℝ) :
    ∃ c : ℝ, ∀ B a x, endPerturbation Γ.complement Γ.complement G G f (fun _ => 0) f (fun _ => 0)
      t B a x = c • starTwo G (variation Γ.complement f B) a x := by
  have h0 (B : Form) : variation Γ.complement (fun _ => 0) B = 0 :=
    variation_const Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter 0 B
  have h1 (c : ℝ) (B : Form) (a : Fin 3) (x : ℍ[ℝ]) :
      starTwo G (c • variation Γ.complement f B) a x =
        c • starTwo G (variation Γ.complement f B) a x := by
    simp only [starTwo, Pi.smul_apply, Finset.smul_sum, smul_comm c]
  unfold endPerturbation
  split_ifs
  · exact ⟨endCutoff (-t), fun B a x => by rw [h0, smul_zero, add_zero, h1]⟩
  · exact ⟨endCutoff (t - 1), fun B a x => by rw [h0, smul_zero, add_zero, h1]⟩
  · exact ⟨0, fun B a x => by simp⟩

/-- The perturbation `f` has no influence on the Hessian of the functional at the connection `β`. -/
def IsNeutral (V : Set ℍ[ℝ]) (G : Gram) (M : Form) (f : Form → ℝ) (β : Form) : Prop :=
  ∀ u, IsOrbifoldSmooth V G M u → ∀ a, ∀ x ∈ V, starTwo G (fun b y =>
    deriv (fun s : ℝ => variation V f (β + s • u.2) b y) 0) a x = 0

/-- Multiples of the gradient of a perturbation without influence on the Hessian at `β` have none on
the linearised operator at `β` over the product cobordism. -/
theorem IsNeutral.cobordismOperator_eq (h0 : IsNeutral Γ.complement G M f β)
    (hf : HasDifferentiableGradient Γ.complement G M f)
    (hβ : β ∈ configurationSpace Γ.complement G M) {P : ℝ → Form → Form}
    (hP : ∀ t, ∃ c : ℝ, ∀ B a x, P t B a x = c • starTwo G (variation Γ.complement f B) a x)
    (G' : Gram4) {φ : PairPath} (hφ : ∀ t, IsOrbifoldSmooth Γ.complement G M (φ t)) :
    cobordismOperator (fun _ => Γ.complement) G' P (fun _ => (0, β)) φ =
      cobordismOperator (fun _ => Γ.complement) G' 0 (fun _ => (0, β)) φ := by
  funext t
  refine Prod.ext rfl (funext fun a => funext fun x => ?_)
  simp only [cobordismOperator, SingularInstanton.restrict]
  by_cases hx : x ∈ Γ.complement
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    congr 1
    obtain ⟨c, hc⟩ := hP t
    simp only [hc, starTwo]
    rw [deriv_fun_const_smul_field, deriv_fun_const_smul_field, deriv_fun_sum fun d _ =>
      ((hf β hβ).2 _ (hφ t) d x hx).fun_const_smul _]
    have h1 := h0 _ (hφ t) a x hx
    simp only [starTwo] at h1
    simp [deriv_fun_const_smul_field, h1]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- The smooth sections with compact support over the product cobordism are smooth orbifold
sections at all times. -/
theorem isOrbifoldSmooth_of_mem_testSections (hG : IsOrbifoldMetric Γ G) (hM : IsSingularModel Γ M)
    {φ : PairPath} (hφ : φ ∈ (cylinderData Γ.complement G).testSections) (t : ℝ) :
    IsOrbifoldSmooth Γ.complement G M (φ t) :=
  isOrbifoldSmooth_of_mem_testPairs Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter
    (GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric hG)
    (fun _ hx => (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hx).det_pos) hM.1
    (by rwa [← testSections_cylinderData (G := G)]) t

/-- Weighted spaces are equivalent to themselves. -/
private theorem isEquivalent_self (S : SobolevData) : S.IsEquivalent S :=
  ⟨rfl, ⟨1, by simp⟩, ⟨1, by simp⟩⟩

/-- Transport depends on the perturbation only through the operators on the smooth sections with
compact support. -/
theorem hasTransportSign_congr {W : ℝ → Set ℍ[ℝ]} {G' J : Gram4} {P P' : ℝ → Form → Form}
    {A : PairPath} (h : ∀ s, ∀ φ ∈ (cobordismSpaces W G').testSections,
      deformedOperator W G' P J A s φ = deformedOperator W G' P' J A s φ)
    {b₁ : ℝ → Border PairPath PairPath} {b₀ : Border PairPath PairPath} {σ : ℤ} :
    HasTransportSign W G' P J b₁ b₀ A σ ↔ HasTransportSign W G' P' J b₁ b₀ A σ := by
  have h1 (s : ℝ → ℝ) : ∀ φ ∈ (cobordismSpaces W G').testSections, ∀ p,
      toQuaternion p.2 ∉ (cobordismSpaces W G').slice p.1 →
        valueAt (deformedOperator W G' P J A s φ) p = 0 :=
    fun _ _ _ => EndFraming.valueAt_deformedOperator
  have h2 := fun s => (isEquivalent_self (cobordismSpaces W G')).extend_eq (h s) (h1 s)
  have h3 := fun s => (isEquivalent_self (cobordismSpaces W G')).domain_eq (h s) (h1 s)
  simp only [HasTransportSign, SobolevData.IsComplexFraming, SobolevData.IsTransportSign, h2, h3]

section AuxData

variable (a : AuxData Γ M) (ha : IsTame Γ.complement a.metric M a.perturbation)
  (hβ : β ∈ configurationSpace Γ.complement a.metric M)
  (h0 : IsNeutral Γ.complement a.metric M a.perturbation β)

include ha hβ h0

/-- **The linearised operator** over the product cobordism is that with the perturbation of the ends
at all times. -/
theorem cobordismOperator_productCobordism {φ : PairPath}
    (hφ : φ ∈ (cylinderData Γ.complement a.metric).testSections) :
    cobordismOperator (fun _ => Γ.complement) a.productCobordism.metric
        a.productCobordism.perturbation (fun _ => (0, β)) φ =
      cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (a.metric x))
        (fun _ B => starTwo a.metric (variation Γ.complement a.perturbation B)) (fun _ => (0, β))
          φ := by
  have h1 {P : ℝ → Form → Form} (hP : ∀ t, ∃ c : ℝ, ∀ B k x, P t B k x =
      c • starTwo a.metric (variation Γ.complement a.perturbation B) k x) :=
    h0.cobordismOperator_eq ha.hasDifferentiableGradient hβ hP a.productCobordism.metric
      (isOrbifoldSmooth_of_mem_testSections a.isAdmissible.2.2.1 a.isSingularModel hφ)
  exact (h1 (exists_endPerturbation_eq Γ a.metric a.perturbation)).trans
    (h1 fun _ => ⟨1, fun _ _ _ => (one_smul _ _).symm⟩).symm

/-- **The operator of a constant path** is framed on the spaces of small weight by the border
without unknowns and equations. -/
theorem isFraming_productCobordism {e : Border PairPath PairPath} (he : e.m = 0 ∧ e.n = 0) :
    let S := cobordismSpaces a.productCobordism.complement a.productCobordism.metric
    let D := cobordismOperator a.productCobordism.complement a.productCobordism.metric
      a.productCobordism.perturbation fun _ => (0, β)
    S.IsFraming D e ∧ S.HasRelSign D e e 1 := by
  have hS : (cobordismSpaces (fun _ => Γ.complement) a.productCobordism.metric).testSections =
      (cylinderData Γ.complement a.metric).testSections :=
    ha.isEquivalent_cobordismSpaces.testSections_eq
  rw [a.complement_productCobordism]
  intro S D
  have h1 : ∀ φ ∈ S.testSections, D φ = _ := fun φ hφ =>
    cobordismOperator_productCobordism a ha hβ h0 (hS ▸ hφ)
  have h2 : ∀ φ ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 → valueAt (D φ) p = 0 :=
    fun _ _ _ => EndFraming.valueAt_cobordismOperator
  rw [(isEquivalent_self S).isFraming_iff h1 h2, (isEquivalent_self S).hasRelSign_iff h1 h2]
  exact ha.isFraming_cobordismOperator hβ he

variable (X : TangentField Γ.link) {J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
  (hJ : ∀ u : Pair, SingularInstanton.restrict Γ.complement (applyMatrix
    (fun x => -(J x).transpose) u) = SingularInstanton.restrict Γ.complement
      (complexStructure a.metric (unitField a.metric X.toFun) u))

include hJ

/-- The deformed operators, for an almost complex structure which is that of a vector field. -/
theorem deformedOperator_productCobordism (s : ℝ → ℝ) {φ : PairPath}
    (hφ : φ ∈ (cylinderData Γ.complement a.metric).testSections) :
    deformedOperator (fun _ => Γ.complement) a.productCobordism.metric
        a.productCobordism.perturbation (fun _ => J) (fun _ => (0, β)) s φ =
      deformedOperator (fun _ => Γ.complement) (fun _ x => productGram (a.metric x))
        (fun _ B => starTwo a.metric (variation Γ.complement a.perturbation B)) (fun _ => J)
          (fun _ => (0, β)) s φ := by
  obtain ⟨N, R, r, v, -, _, h, -, -, -⟩ :=
    ha.exists_sliceDatum a.isAdmissible.2.2.1 a.isSingularModel X
  have h1 : oneFormStructure (fun _ => J) φ =
      fun t => complexStructure a.metric (unitField a.metric X.toFun) (φ t) := by
    obtain ⟨-, -, -, K, -, hK, h1⟩ := hφ
    funext t
    have h2 := hJ (φ t)
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : x ∈ Γ.complement
    · simpa [oneFormStructure, SingularInstanton.restrict, hx] using
        congrFun (congrArg Prod.fst h2) x
    · obtain ⟨h3, h4⟩ := h1 t x fun h => hx (hK _ h)
      simp [oneFormStructure, applyMatrix, complexStructure, h3, h4]
    · simpa [oneFormStructure, SingularInstanton.restrict, hx] using
        congrFun (congrFun (congrArg Prod.snd h2) k) x
    · obtain ⟨h3, h4⟩ := h1 t x fun h => hx (hK _ h)
      simp [oneFormStructure, applyMatrix, complexStructure, starTwo, h3, h4]
  have h2 := h.complexStructure_mem_testSections (h.isReading.smoothOn_unitField
    (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) X) hφ
  rw [← h1] at h2
  funext t
  rw [deformedOperator, deformedOperator, cobordismOperator_productCobordism a ha hβ h0 hφ,
    cobordismOperator_productCobordism a ha hβ h0 h2]
  rfl

/-- **The product formula** over the product cobordism.  A framing of the linearised operator of a
constant path followed by one of its incoming end goes to a framing of its outgoing end with the
product of their signs. -/
theorem hasTransportSign_productCobordism_iff (hJ2 : ∀ x ∈ Γ.complement, J x * J x = -1)
    {e b o o' : Border PairPath PairPath} {ρ s σ : ℤ} (he : e.m = 0 ∧ e.n = 0)
    (ho : (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric X.toFun) β) o)
    (ho' : (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric X.toFun) β) o')
    (hs : (cylinderData Γ.complement a.metric).HasRelSign (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric X.toFun) β) o o' s) :
    let S := cobordismSpaces a.productCobordism.complement a.productCobordism.metric
    let D := cobordismOperator a.productCobordism.complement a.productCobordism.metric
      a.productCobordism.perturbation fun _ => (0, β)
    S.IsFraming D b → S.HasRelSign D e b ρ →
      (HasTransportSign a.productCobordism.complement a.productCobordism.metric
        a.productCobordism.perturbation (fun _ => J)
          (fun T => b.append (o.transport (shift (-T)) (shift T))) o' (fun _ => (0, β)) σ ↔
            σ = b.productSign o * (ρ * s)) := by
  have hS : (cobordismSpaces (fun _ => Γ.complement) a.productCobordism.metric).testSections =
      (cylinderData Γ.complement a.metric).testSections :=
    ha.isEquivalent_cobordismSpaces.testSections_eq
  rw [a.complement_productCobordism]
  intro S D hb hρ
  have h1 : ∀ φ ∈ S.testSections, D φ = _ := fun φ hφ =>
    cobordismOperator_productCobordism a ha hβ h0 (hS ▸ hφ)
  have h2 : ∀ φ ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 → valueAt (D φ) p = 0 :=
    fun _ _ _ => EndFraming.valueAt_cobordismOperator
  rw [(isEquivalent_self S).isFraming_iff h1 h2] at hb
  rw [(isEquivalent_self S).hasRelSign_iff h1 h2] at hρ
  rw [hasTransportSign_congr fun s φ hφ =>
    deformedOperator_productCobordism a ha hβ h0 X hJ s (hS ▸ hφ)]
  exact ha.hasTransportSign_product_iff a.isAdmissible.2.2.1 a.isSingularModel hβ X hJ hJ2 ho ho' hs
    he hb hρ

end AuxData

/-- **The flat connection** of tame auxiliary data without influence on its Hessian is an isolated
solution over the product cobordism. -/
theorem isIsolatedInstanton_productCobordism (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hM : M ∈ criticalSet Γ.complement a.metric M a.perturbation)
    (hF : ∀ k, ∀ x ∈ Γ.complement, curvatureForm M k x = 0)
    (h0 : IsNeutral Γ.complement a.metric M a.perturbation M) :
    IsIsolatedInstanton a.productCobordism.complement a.productCobordism.metric
      a.productCobordism.perturbation a.productCobordism.model M M M M fun _ => (0, M) := by
  refine ⟨isCobordismInstanton_const_flat (V := Γ.complement)
    (fun _ => congrFun a.complement_productCobordism _) _ _ (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) hF
      fun t x hx k => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_endPerturbation_eq Γ a.metric a.perturbation t
    have h1 (l : Fin 3) : variation Γ.complement a.perturbation M l x = 0 := by
      simpa [hF l x hx] using hM.2 l x hx
    exact (hc M k x).trans (by simp [starTwo, h1])
  · have hS : (cobordismSpaces (fun _ => Γ.complement) a.productCobordism.metric).testSections =
        (cylinderData Γ.complement a.metric).testSections :=
      ha.isEquivalent_cobordismSpaces.testSections_eq
    rw [a.complement_productCobordism]
    have h1 := fun φ hφ => cobordismOperator_productCobordism a ha hM.1 h0 (φ := φ) (hS ▸ hφ)
    have h2 := fun φ (_ : φ ∈ (cobordismSpaces (fun _ => Γ.complement)
      a.productCobordism.metric).testSections) p => EndFraming.valueAt_cobordismOperator
        (W := fun _ => Γ.complement) (G := a.productCobordism.metric)
          (P := a.productCobordism.perturbation) (A := fun _ => (0, M)) (u := φ) (p := p)
    rw [(isEquivalent_self _).extend_eq h1 h2, (isEquivalent_self _).domain_eq h1 h2]
    exact ha.bijOn_cobordismOperator hM.1 (a.isAdmissible.1 M hM).1

/-- **Auxiliary data of the Hopf link** with its arc whose perturbation has no influence on the
Hessian at the flat connection. -/
theorem exists_isNeutral :
    ∃ a : AuxData greatHopf hopfModel, a.metric = coneMetric hopfFn ∧ a.basepoint = hopfModel ∧
      IsTame greatHopf.complement a.metric hopfModel a.perturbation ∧
      hopfModel ∈ criticalSet greatHopf.complement a.metric hopfModel a.perturbation ∧
      IsNeutral greatHopf.complement a.metric hopfModel a.perturbation hopfModel := by
  obtain ⟨f, hf, h, hc, h0⟩ := exists_isTame_of_hasInjectiveHessian
    (GaugeAnalysis.isOrbifoldMetric_coneMetric isDefiningFunction_hopfFn) isSingularModel_hopfModel
      fun β hβ => GaugeAnalysis.HopfHessian.hasInjectiveHessian_hopf hβ
  have hM := hc ▸ GaugeAnalysis.HopfFlat.hopfModel_mem_criticalSet
  exact ⟨⟨_, f, _, h⟩, rfl, rfl, hf, hM, h0 _ hM⟩

end FurtherNotions.HopfInstanton

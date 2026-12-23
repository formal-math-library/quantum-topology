/-
The linearised operator of a non-degenerate connection over the cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Injective
import Canon.Lemmas.InstantonFloer.EndFraming
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.InstantonFloer.SobolevSections.OrbifoldSmooth
import Canon.Lemmas.InstantonFloer.TameSpace
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TangentPath
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedLabels
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.BanachSpace
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm
import Canon.Lemmas.FurtherProofs.SingularForms.TransitionOperator
import Canon.Lemmas.FurtherProofs.SingularForms.Variation
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticSolutions

/-!
# The constant path at a non-degenerate connection

Over the product cobordism of a link with an arc in the three-sphere a singular connection of the
three-sphere is a constant path.  If its Hessian is injective, then its linearised operator is a
bijection from the sections of class `L²₁` to those of class `L²`.

## Main results

* `SingularInstanton.IsTame.isLinearOn_cobordismOperator`,
  `SingularInstanton.IsTame.bijOn_cobordismOperator`: **the constant path**, and that at a
  non-degenerate connection.
* `SingularInstanton.bijOn_cobordismOperator_greatHopf`: the flat connection of the Hopf link.
-/

open scoped Manifold Quaternion BoundedContinuousFunction
open Set

noncomputable section

namespace SingularInstanton

open FurtherProofs.Orbifold OrbifoldSpace

set_option maxSynthPendingDepth 3

variable {V : Set ℍ[ℝ]} {G : Gram} {A₀ β : Form} {f : Form → ℝ}

/-- For a tame perturbation the linearised operator of the constant path is linear, and a bijection
at a non-degenerate connection. -/
private theorem IsTame.isLinearOn_and_bijOn (hf : IsTame V G A₀ f)
    (hβ : β ∈ configurationSpace V G A₀) :
    let S := cylinderData V G
    let D := transitionOperator V G f 0 (fun _ => β) 0
    IsLinearOn (S.extend D 0) (S.domain D 0) (S.values 0) ∧
      (HasInjectiveHessian V G A₀ f β → BijOn (S.extend D 0) (S.domain D 0) (S.values 0)) := by
  obtain ⟨n, Γ, rfl, hG, hA⟩ := hf.1
  obtain ⟨ζ, T, F, R, hζ, hS⟩ := hG.exists_isSphere hA
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have _ : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  obtain ⟨P, -, hP⟩ := hS.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) hf
  let N : SliceDatum (𝓡 3) := { Slice := ConeSphere ζ, frame := T, bundle := F, term := P }
  have hN : IsSphere Γ.complement G A₀ R N.bundle fun x : N.Slice => x.1 := hS
  have hT : IsTermOf Γ.complement R (fun x : N.Slice => x.1) G A₀ f N.term := hS.isTermOf hP
  have hc := hN.isConnection_toForm hβ
  -- the complex structure of a vector field does not matter
  obtain ⟨J⟩ := nonempty_tangentField Γ.link
  obtain ⟨v, hv⟩ : ∃ v : N.UnitForm, ∀ x : N.Slice, x.1 ∈ Γ.complement →
      v.toFun x = -readField G R (fun x : N.Slice => x.1) (unitField G J.toFun) x := by
    obtain ⟨f, -, h1, -⟩ := SliceDatum.exists_unitForm_readField (N := N) (j := .refl _) hζ
      (fun _ => ⟨.refl _, contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl, fun _ => mem_univ _,
        fun _ => rfl, fun _ => Iff.rfl⟩) hN J
    exact ⟨_, h1⟩
  have hw : transitionOperator Γ.complement G f 0 (fun _ => β) 0 =
      transitionOperator Γ.complement G f (unitField G J.toFun) (fun _ => β) fun _ => 0 := by
    funext u t
    simp [transitionOperator]
  obtain ⟨A, hA'⟩ := hN.exists_squareSpace 0
  rw [hw]
  have h1 := hN.isClosure_transitionOperator hT (hN.isReading.smoothOn_unitField
    (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) J) hv hA' (fun _ => hβ) hc.path
    (s := fun _ => 0) continuous_const (b := .const ℝ (N.term.limitTerm hc)) fun t => by simp
  exact ⟨h1.isLinearOn, fun h => h1.bijOn (SliceDatum.isInvertible_line_limitTerm hc
    ((hN.hasInjectiveHessian_iff hT hβ hc).1 h)).bijective⟩

/-- Tame perturbations have a second variation along smooth sections with compact support. -/
theorem IsTame.differentiableAt_variation (hf : IsTame V G A₀ f)
    (hβ : β ∈ configurationSpace V G A₀) {φ : PairPath} (hφ : φ ∈ (cylinderData V G).testSections)
    (t : ℝ) {x : ℍ[ℝ]} (hx : x ∈ V) (a : Fin 3) :
    DifferentiableAt ℝ (fun s : ℝ => variation V f (β + s • (φ t).2) a x) 0 := by
  have hd := hf.hasDifferentiableGradient β hβ
  obtain ⟨n, Γ, rfl, hG, hA⟩ := hf.1
  rw [testSections_cylinderData] at hφ
  exact hd.2 _ (isOrbifoldSmooth_of_mem_testPairs Γ.isClosed_singularSet.isOpen_compl
    Γ.complement_eq_inter (GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric hG)
    (fun x hx => (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hx).det_pos) hA.1 hφ t)
    a x hx

/-- The linearised operator of the constant path over the product cobordism is the operator
`d/dt + K_β` of the Floer complex. -/
theorem IsTame.cobordismOperator_eq (hf : IsTame V G A₀ f) (hβ : β ∈ configurationSpace V G A₀)
    {φ : PairPath} (hφ : φ ∈ (cylinderData V G).testSections) :
    cobordismOperator (fun _ => V) (fun _ x => productGram (G x))
        (fun _ B => starTwo G (variation V f B)) (fun _ => (0, β)) φ =
      transitionOperator V G f 0 (fun _ => β) (fun _ => 0) φ := by
  have hd := hf.differentiableAt_variation hβ hφ
  obtain ⟨n, Γ, rfl, hG, -⟩ := hf.1
  have hp : ∀ x ∈ Γ.complement, (G x).PosDef :=
    fun _ => GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG
  refine funext fun t => (EndFraming.cobordismOperator_end (g := G) Γ.isOpen_complement_cylinder
    (fun x hx => hx.1) (fun x hx => (hp x hx).1) (fun x hx => (hp x hx).det_pos)
      (G := fun x => productGram (G x)) (fun _ _ => rfl) β φ (fun r x => hd r) t).trans ?_
  simp [transitionOperator]

/-- The weighted spaces over the product cobordism are those of the Floer complex. -/
theorem IsTame.isEquivalent_cobordismSpaces (hf : IsTame V G A₀ f) : (cobordismSpaces (fun _ => V)
    fun _ x => productGram (G x)).IsEquivalent (cylinderData V G) := by
  obtain ⟨n, Γ, rfl, hG, -⟩ := hf.1
  exact EndFraming.isEquivalent_cobordismSpaces (G := fun x => productGram (G x))
    (fun _ => GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG) fun _ _ => rfl

/-- The linearised operator of the constant path over the product cobordism. -/
private theorem IsTame.isLinearOn_and_bijOn_cobordismOperator (hf : IsTame V G A₀ f)
    (hβ : β ∈ configurationSpace V G A₀) :
    let S := cobordismSpaces (fun _ => V) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => V) (fun _ x => productGram (G x))
      (fun _ B => starTwo G (variation V f B)) fun _ => (0, β)
    IsLinearOn (S.extend D 0) (S.domain D 0) (S.values 0) ∧
      (HasInjectiveHessian V G A₀ f β → BijOn (S.extend D 0) (S.domain D 0) (S.values 0)) := by
  intro S D
  have he := hf.isEquivalent_cobordismSpaces
  have hD : ∀ φ ∈ S.testSections, D φ = transitionOperator V G f 0 (fun _ => β) 0 φ :=
    fun _ => hf.cobordismOperator_eq hβ
  have h0 : ∀ φ ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 → valueAt (D φ) p = 0 :=
    fun _ _ _ => EndFraming.valueAt_cobordismOperator
  rw [he.extend_eq hD h0, he.domain_eq hD h0, he.values_eq]
  exact hf.isLinearOn_and_bijOn hβ

/-- The linearised operator of a constant path over the product cobordism, with the perturbation of
the ends, is linear from `L²₁` to `L²`. -/
theorem IsTame.isLinearOn_cobordismOperator (hf : IsTame V G A₀ f)
    (hβ : β ∈ configurationSpace V G A₀) :
    let S := cobordismSpaces (fun _ => V) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => V) (fun _ x => productGram (G x))
      (fun _ B => starTwo G (variation V f B)) fun _ => (0, β)
    IsLinearOn (S.extend D 0) (S.domain D 0) (S.values 0) :=
  (hf.isLinearOn_and_bijOn_cobordismOperator hβ).1

/-- **The constant path** at a non-degenerate connection: its linearised operator over the product
cobordism, with the perturbation of the ends, is a bijection from `L²₁` to `L²`. -/
theorem IsTame.bijOn_cobordismOperator (hf : IsTame V G A₀ f) (hβ : β ∈ configurationSpace V G A₀)
    (h : HasInjectiveHessian V G A₀ f β) :
    let S := cobordismSpaces (fun _ => V) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => V) (fun _ x => productGram (G x))
      (fun _ B => starTwo G (variation V f B)) fun _ => (0, β)
    BijOn (S.extend D 0) (S.domain D 0) (S.values 0) :=
  (hf.isLinearOn_and_bijOn_cobordismOperator hβ).2 h

/-- **The flat connection of the Hopf link** with its arc has a bijective linearised operator over
the product cobordism, without a perturbation. -/
theorem bijOn_cobordismOperator_greatHopf {β : Form}
    (hβ : β ∈ criticalSet greatHopf.complement (coneMetric hopfFn) hopfModel fun _ => 0) :
    let S := cobordismSpaces (fun _ => greatHopf.complement)
      fun _ x => productGram (coneMetric hopfFn x)
    let D := cobordismOperator (fun _ => greatHopf.complement)
      (fun _ x => productGram (coneMetric hopfFn x)) 0 fun _ => (0, β)
    BijOn (S.extend D 0) (S.domain D 0) (S.values 0) := by
  have hA := isSingularModel_greatDisk_iff.2 isSingularModel_hopfModel
  have hG := GaugeAnalysis.isOrbifoldMetric_coneMetric isDefiningFunction_greatDisk
  obtain ⟨μ, hμ⟩ := exists_discDensity
  obtain ⟨C, hC⟩ := exists_forall_isTameSpace (F := fun _ _ => 0) hG hA fun _ =>
    ⟨0, Fin.elim0, fun _ => 0, μ, ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, contDiff_const, fun _ _ _ => rfl, hμ⟩, ⟨1, one_pos, fun j => j.elim0⟩, by
        funext B
        simp [cylinderFunctional]⟩
  have hf : IsTame greatHopf.complement (coneMetric hopfFn) hopfModel fun _ => 0 := by
    rw [← greatDisk_complement]
    exact ⟨⟨_, _, rfl, hG, hA⟩, _, C, hC C fun _ => le_rfl, 0, by
      simp [perturbationSequences], fun _ _ => by simp⟩
  have h0 : (0 : ℝ → Form → Form) =
      fun _ B => starTwo (coneMetric hopfFn) (variation greatHopf.complement (fun _ => 0) B) :=
    funext fun _ => funext fun B => by
      rw [variation_const greatHopf.isClosed_singularSet.isOpen_compl
        greatHopf.complement_eq_inter]
      funext k x
      simp [starTwo]
  rw [h0]
  exact hf.bijOn_cobordismOperator hβ.1 (GaugeAnalysis.HopfHessian.hasInjectiveHessian_hopf hβ)

end SingularInstanton

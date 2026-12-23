/-
Non-degenerate critical points of links with an arc as isolated solutions over the cylinder.
-/
import Canon.Lemmas.InstantonFloer.EndFraming
import Canon.Lemmas.InstantonFloer.SobolevSections.OrbifoldSmooth
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CriticalTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TangentPath
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedLabels
import Canon.Lemmas.FurtherProofs.SingularForms.SquareSpace
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm
import Canon.Lemmas.FurtherProofs.SingularForms.TransitionOperator
import Canon.Lemmas.FurtherProofs.SingularForms.UnitField
import Canon.Lemmas.FurtherProofs.SingularForms.Variation

/-!
# Non-degenerate critical points over the cylinder

A critical point of the perturbed Chern-Simons functional of a link with an arc is a solution over
the cylinder that does not depend on the time.  If it is non-degenerate, then its linearised
operator is a bijection from the Sobolev space `L²₁` onto `L²`, so it is an isolated solution.

## Main results

* `SingularInstanton.SobolevData.IsClosure.bijOn`: closures that are bijections.
* `FurtherProofs.Orbifold.bijOn_cobordismOperator`: the linearised operator of a non-degenerate
  flat connection on the product cobordism.
* `FurtherProofs.Orbifold.eventually_bijOn_cobordismOperator`: that of any connection, for small
  weights.
* `FurtherProofs.Orbifold.bijOn_cobordismOperator_of_isTame`: the same for critical points of a
  tame perturbation.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction RealInnerProductSpace Topology
open Set SingularInstanton MeasureTheory Filter GaugeAnalysis.InstantonChain

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton.SobolevData

variable {S : SobolevData} {ε : ℝ} {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A : S.SquareSpace S.norm ε Y} {B : S.SquareSpace S.valueNorm ε Z} {i : E →L[ℝ] Y}
  [CompleteSpace E] {D : PairPath → PairPath} {L : E →L[ℝ] Z}

/-- The closure of an elliptic operator is linear. -/
theorem IsClosure.isLinearOn (h : IsClosure A B i D L) :
    IsLinearOn (S.extend D ε) (S.domain D ε) (S.values ε) := by
  refine ⟨⟨_, h.domain_eq.symm, ⟨fun u v => ?_, fun c u => ?_⟩⟩, B.space, B.coe_space⟩
  · obtain ⟨x, hx⟩ := mem_unknowns_iff.1 u.2
    obtain ⟨y, hy⟩ := mem_unknowns_iff.1 v.2
    have h1 : A.Is (u + v : SectionClass) (i (x + y)) := by
      simpa [SquareSpace.Is] using congrArg₂ (· + ·) hx hy
    refine Eq.trans (h.extend_eq h1).symm ?_
    simpa using congrArg₂ (· + ·) (h.extend_eq hx) (h.extend_eq hy)
  · obtain ⟨x, hx⟩ := mem_unknowns_iff.1 u.2
    have h1 : A.Is (c • u : SectionClass) (i (c • x)) := by
      simpa [SquareSpace.Is] using congrArg (c • ·) hx
    refine Eq.trans (h.extend_eq h1).symm ?_
    simpa using congrArg (c • ·) (h.extend_eq hx)

/-- The closure of an operator is a bijection if the operator between Banach spaces is one. -/
theorem IsClosure.bijOn (h : IsClosure A B i D L) (hL : Function.Bijective L) :
    BijOn (S.extend D ε) (S.domain D ε) (S.values ε) := by
  rw [h.domain_eq]
  refine ⟨fun u hu => ?_, fun u hu v hv e => ?_, fun w hw => ?_⟩
  · obtain ⟨x, hx⟩ := mem_unknowns_iff.1 hu
    exact B.mem_space_iff.1 (h.extend_eq hx).mem
  · obtain ⟨x, hx⟩ := mem_unknowns_iff.1 hu
    obtain ⟨y, hy⟩ := mem_unknowns_iff.1 hv
    obtain rfl := hL.1 ((h.extend_eq hx).eq (e ▸ h.extend_eq hy))
    exact hx.symm.trans hy
  · obtain ⟨x, hx⟩ := hL.2 (B.equiv ⟨w, B.mem_space_iff.2 hw⟩)
    exact ⟨A.equiv.symm (i x), mem_unknowns_iff.2 ⟨x, rfl⟩,
      (h.extend_eq (A.is_symm _)).symm.trans (hx ▸ B.is_equiv _ : B.Is w (L x))⟩

end SingularInstanton.SobolevData

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
  {A₀ B : Form} {f : Form → ℝ}

private theorem add_neg_smul_id {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (β : C →L[ℝ] C) (ε : ℝ) : β + -ε • .id ℝ C = β - ε • .id ℝ C := by
  rw [neg_smul, sub_eq_add_neg]

/-- The linearised operator of a connection over the product cobordism is an operator over the
cylinder. -/
private theorem closure_cobordismOperator_eq (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (h0 : IsOpen {q : ℍ[ℝ] | ‖q‖⁻¹ • q ∈ Γ.complement})
    (hf : HasDifferentiableGradient Γ.complement G A₀ f)
    (hB : B ∈ configurationSpace Γ.complement G A₀) (J : TangentField Γ.link) (ε : ℝ) :
    let S := cobordismSpaces (fun _ => Γ.complement) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x))
      (fun _ C => starTwo G (variation Γ.complement f C)) fun _ => (0, B)
    let S' := cylinderData Γ.complement G
    let D' := transitionOperator Γ.complement G f (unitField G J.toFun) (fun _ => B) fun _ => 0
    S.extend D ε = S'.extend D' ε ∧ S.domain D ε = S'.domain D' ε ∧ S.values ε = S'.values ε := by
  have hpos : ∀ x ∈ Γ.complement, (G x).PosDef := fun _ => posDef_of_isOrbifoldMetric hG
  have hD {u : PairPath} (hu : u ∈ (cylinderData Γ.complement G).testSections) :
      cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x))
        (fun _ C => starTwo G (variation Γ.complement f C)) (fun _ => (0, B)) u =
      transitionOperator Γ.complement G f (unitField G J.toFun) (fun _ => B) (fun _ => 0) u := by
    have h1 (t : ℝ) : IsOrbifoldSmooth Γ.complement G A₀ (u t) :=
      isOrbifoldSmooth_of_mem_testPairs Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter
        (smoothOn_of_isOrbifoldMetric hG) (fun x hx => (hpos x hx).det_pos) hA.1
        ((testSections_cylinderData _ G).subset hu) t
    funext t
    rw [EndFraming.cobordismOperator_end (V := Γ.complement) (g := G)
      (h0.preimage continuous_snd) (fun x hx => hx.1) (fun x hx => (hpos x hx).1)
      (fun x hx => (hpos x hx).det_pos) (fun _ _ => rfl) B u fun r x hx a =>
        (hf B hB).2 _ (h1 r) a x hx]
    simp [transitionOperator]
  have he := EndFraming.isEquivalent_cobordismSpaces hpos (G := fun x => productGram (G x))
    fun _ _ => rfl
  have hz (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) (hp : toQuaternion p.2 ∉ Γ.complement) :
      valueAt (cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x))
        (fun _ C => starTwo G (variation Γ.complement f C)) (fun _ => (0, B)) u) p = 0 := by
    refine Prod.ext ?_ (funext fun a => ?_) <;> simp [valueAt, cobordismOperator,
      SingularInstanton.restrict, hp]
  exact ⟨he.extend_eq (fun u hu => hD hu) (fun u _ => hz u) ε,
    he.domain_eq (fun u hu => hD hu) (fun u _ => hz u) ε, he.values_eq ε⟩

/-- The linearised operator of a connection over the product cobordism, if the perturbation is the
function of a slice term: it is a bijection for each small positive weight, and without a weight if
the connection is non-degenerate. -/
private theorem bijOn_of_sliceTerm (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hB : B ∈ configurationSpace Γ.complement G A₀)
    (hf : ∀ {ζ : SimpleFunction} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
      {R : Gram} [MeasurableSpace (ConeSphere ζ)] [BorelSpace (ConeSphere ζ)],
      IsDefiningFunction Γ ζ.toFun → IsSphere Γ.complement G A₀ R F (fun x => x.1) →
        ∃ P : SliceTerm F, ∀ B ∈ configurationSpace Γ.complement G A₀,
          P.function (toForm Γ.complement R (fun x => x.1) F (B - A₀)) = f B) :
    let S := cobordismSpaces (fun _ => Γ.complement) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x))
      (fun _ C => starTwo G (variation Γ.complement f C)) fun _ => (0, B)
    (HasInjectiveHessian Γ.complement G A₀ f B → IsLinearOn (S.extend D 0) (S.domain D 0)
      (S.values 0) ∧ BijOn (S.extend D 0) (S.domain D 0) (S.values 0)) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), BijOn (S.extend D ε) (S.domain D ε) (S.values ε) := by
  intro S D
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hA
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  obtain ⟨P, hf⟩ := hf hζ h
  let N : SliceDatum (𝓡 3) := { Slice := ConeSphere ζ, frame := T, bundle := F, term := P }
  obtain ⟨J⟩ := nonempty_tangentField Γ.link
  obtain ⟨v, -, hv, -⟩ := SliceDatum.exists_unitForm_readField (N := N)
    (j := .refl (ConeSphere ζ)) hζ (fun x => ⟨_, isLift_refl x⟩) h J
  have : Nonempty N.Slice := inferInstanceAs (Nonempty (ConeSphere ζ))
  have hc := h.isConnection_toForm hB
  have key (ε : ℝ) {β : N.ZeroTerm} (hβ : β = N.term.limitTerm hc - ε • .id ℝ _)
      (hε : (N.line (.const ℝ β)).IsInvertible) :
      IsLinearOn (S.extend D ε) (S.domain D ε) (S.values ε) ∧
        BijOn (S.extend D ε) (S.domain D ε) (S.values ε) := by
    obtain ⟨A, hA'⟩ := h.exists_squareSpace ε
    have hcl := IsSphere.isClosure_transitionOperator (N := N) h (h.isTermOf hf)
      (h.isReading.smoothOn_unitField (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) J) hv hA'
      (fun _ => hB) hc.path (s := fun _ => 0) continuous_const
      (b := .const ℝ β) fun t => by simp [hβ]
    obtain ⟨h1, h2, h3⟩ := closure_cobordismOperator_eq hG hA h.isReading.isOpen
      (h.hasDifferentiableGradient hf) hB J ε
    rw [h1, h2, h3]
    exact ⟨hcl.isLinearOn, hcl.bijOn hε.bijective⟩
  have h1 : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (neg_neg_of_pos hε).ne
  refine ⟨fun hi => key 0 (by simp) (SliceDatum.isInvertible_line_limitTerm hc
    ((h.hasInjectiveHessian_iff (h.isTermOf hf) hB hc).1 hi)), ?_⟩
  · filter_upwards [h1.eventually (SliceDatum.eventually_isInvertible_line
      (N.term.inner_limitTerm hc))] with ε hε
    exact (key ε (add_neg_smul_id _ ε) hε).2

/-- The zero perturbation of the cylinder. -/
private theorem zero_eq_starTwo_variation : (0 : ℝ → Form → Form) =
    fun _ C => starTwo G (variation Γ.complement (fun _ => 0) C) := by
  simp only [variation_zero Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter, starTwo_zero]
  rfl

/-- **The linearised operator** of a non-degenerate flat connection over the product cobordism is a
bijection. -/
theorem bijOn_cobordismOperator (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hB : B ∈ configurationSpace Γ.complement G A₀)
    (hi : HasInjectiveHessian Γ.complement G A₀ (fun _ => 0) B) :
    let S := cobordismSpaces (fun _ => Γ.complement) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x)) 0
      fun _ => (0, B)
    BijOn (S.extend D 0) (S.domain D 0) (S.values 0) := by
  rw [zero_eq_starTwo_variation]
  exact ((bijOn_of_sliceTerm hG hA hB fun _ _ => ⟨0, fun _ _ => rfl⟩).1 hi).2

/-- **Small weights.**  The linearised operator of a connection over the product cobordism is a
bijection for each small positive weight. -/
theorem eventually_bijOn_cobordismOperator (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hB : B ∈ configurationSpace Γ.complement G A₀) :
    let S := cobordismSpaces (fun _ => Γ.complement) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x)) 0
      fun _ => (0, B)
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), BijOn (S.extend D ε) (S.domain D ε) (S.values ε) := by
  rw [zero_eq_starTwo_variation]
  exact (bijOn_of_sliceTerm hG hA hB fun _ _ => ⟨0, fun _ _ => rfl⟩).2

/-- **The linearised operator** of a non-degenerate connection over the product cobordism, for a
tame perturbation, is linear and a bijection. -/
theorem bijOn_cobordismOperator_of_isTame (hf : IsTame Γ.complement G A₀ f)
    (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hB : B ∈ configurationSpace Γ.complement G A₀)
    (hi : HasInjectiveHessian Γ.complement G A₀ f B) :
    let S := cobordismSpaces (fun _ => Γ.complement) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x))
      (fun _ C => starTwo G (variation Γ.complement f C)) fun _ => (0, B)
    IsLinearOn (S.extend D 0) (S.domain D 0) (S.values 0) ∧
      BijOn (S.extend D 0) (S.domain D 0) (S.values 0) :=
  (bijOn_of_sliceTerm hG hA hB fun hζ h =>
    (h.exists_sliceTerm_of_isTame (fun _ => mem_regular_coneSphere hζ) hf).imp fun _ => And.right).1
      hi

end FurtherProofs.Orbifold

/-
Solutions of index zero over the product cobordism.
-/
import Canon.Lemmas.FurtherNotions.ProductSolutions.IsolatedSolutions
import Canon.Lemmas.FurtherNotions.ProductSolutions.Linearised
import Canon.Lemmas.FurtherProofs.SingularSigns.IndexZero
import Canon.Lemmas.FurtherProofs.SingularSigns.ProductCobordism

/-!
# Solutions of index zero over the product cobordism

Over the product cobordism of a link with an arc without a perturbation the solutions of index zero
are constant in time, up to gauge transformations, if the linearised equation is onto.  So they join
equivalent critical points.

## Main result

* `FurtherNotions.HopfInstanton.mem_cobordismGaugeOrbit_of_hasIndex`: **solutions of index zero**.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton Manifold MeasureTheory

noncomputable section

namespace FurtherNotions.HopfInstanton

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M β₁ β₀ : Form}
  {A : PairPath}

/-- **Solutions of index zero** over the product cobordism of unperturbed auxiliary data are
constant in time, up to a gauge transformation, if the data are regular. -/
theorem mem_cobordismGaugeOrbit_of_hasIndex (a : AuxData Γ M) (h0 : a.perturbation = fun _ => 0)
    (ht : a.productCobordism.IsTransverse)
    (h₁ : β₁ ∈ criticalSet Γ.complement a.metric M a.perturbation)
    (h₀ : β₀ ∈ criticalSet Γ.complement a.metric M a.perturbation)
    (hA : a.productCobordism.IsInstanton β₁ β₀ A)
    (hi : HasIndex a.productCobordism.complement a.productCobordism.metric
      a.productCobordism.perturbation A 0) :
    (fun _ => (0, β₁)) ∈ cobordismGaugeOrbit a.productCobordism.complement A ∧
      β₀ ∈ a.gaugeClass β₁ := by
  have h2 : IsTame Γ.complement a.metric M fun _ => 0 :=
    isTame_zero a.isAdmissible.2.2.1 a.isSingularModel
  have h3 := a.productCobordism.isIsolatedInstanton_of_hasIndex h2 h2 (h0 ▸ h2) (h0 ▸ h2) h₁ h₀ hA
    (ht β₁ h₁ β₀ h₀ A hA) hi
  obtain ⟨ζ, hζ, g, hg⟩ := a.isAdmissible.2.2.1.exists_coneMetric
  obtain ⟨T, F, h⟩ := DoubleCover.exists_isSphere g (hg ▸ a.isAdmissible.2.2.1) a.isSingularModel
  rw [hg] at h
  let _ : MeasurableSpace (ConeSphere hζ.simpleFunction) := borel _
  have _ : BorelSpace (ConeSphere hζ.simpleFunction) := ⟨rfl⟩
  obtain ⟨hB, hb⟩ := isInstanton_toPath a h0 hζ hg h h₁.1 h₀.1 hA
  let N : SliceDatum (𝓡 3) :=
    { Slice := ConeSphere hζ.simpleFunction, frame := T, bundle := F, term := 0 }
  have : ConnectedSpace N.Slice := inferInstanceAs (ConnectedSpace (ConeSphere hζ.simpleFunction))
  have hN : IsSphere Γ.complement a.metric M g.frameMatrix N.bundle fun x : N.Slice => x.1 := h
  have hS : (0 : SliceTerm F).IsRegular := h.isRegular (f := fun _ => 0)
    (h.isTermOf fun B _ => rfl) fun β hβ => h0 ▸ (a.isAdmissible.1 β (h0 ▸ hβ)).1
  have : CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice) :=
    inferInstanceAs (CompactSpace (DoubleCover hζ.simpleFunction))
  have hP (t : ℝ) (C : Form) (k : Fin 3) (x : ℍ[ℝ]) :
      a.productCobordism.perturbation t C k x = 0 := by
    obtain ⟨s, hs⟩ := exists_endPerturbation_eq Γ a.metric a.perturbation t
    refine (hs C k x).trans ?_
    rw [h0, variation_const Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter 0 C]
    simp [starTwo]
  have hD := h3.2
  have hd := hA.2.1.2.1
  rw [a.complement_productCobordism] at hD hd ⊢
  have he : (cobordismSpaces (fun _ => Γ.complement) a.productCobordism.metric).IsEquivalent
      (cylinderData Γ.complement a.metric) :=
    EndFraming.isEquivalent_cobordismSpaces (G := fun x => productGram (a.metric x))
      (fun _ => GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric a.isAdmissible.2.2.1)
      fun _ _ => rfl
  have h4 := fun φ
    (_ : φ ∈ (cobordismSpaces (fun _ => Γ.complement) a.productCobordism.metric).testSections) p =>
      EndFraming.valueAt_cobordismOperator (W := fun _ => Γ.complement)
        (G := a.productCobordism.metric) (P := a.productCobordism.perturbation) (A := A) (u := φ)
          (p := p)
  rw [he.extend_eq (fun _ _ => rfl) h4, he.domain_eq (fun _ _ => rfl) h4, he.values_eq] at hD
  obtain ⟨Q, hQ⟩ := hN.exists_squareSpace 0
  obtain ⟨h5, g, hg, h6⟩ := hN.mem_cobordismGaugeOrbit_constant h₁.1 h₀.1 hd rfl hS hB hb
    (fun p hp => toPath_apply _ hp) ((hN.isClosure_cobordismOperator hQ hB.isConnection hb
      (fun p hp => toPath_apply _ hp) hP).bijective hD)
  exact ⟨h5, h₁, h₀, g, hg, fun k x hx => (h6 k x hx).symm⟩

end FurtherNotions.HopfInstanton

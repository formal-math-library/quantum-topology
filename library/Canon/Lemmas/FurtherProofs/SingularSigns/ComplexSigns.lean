/-
Complex framings of complex linear operators over the cylinder of an orbifold, and their signs.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.CarriedStructures
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingGiven
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ValueTerms
import Canon.Lemmas.FurtherProofs.SingularForms.ClassStructure
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexTestBorders
import Canon.Lemmas.FurtherProofs.SingularSigns.LineFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.Structures

/-!
# Complex framings over the cylinder of an orbifold

A vector field over the complement of a singular link makes sections over the cylinder complex.  A
complex linear operator `d/dt + D₀ + c t` has complex framings by smooth sections with compact
support, for all small weights.  They have the sign one for the complex orientation.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.IsLine.exists_isComplexFraming`: complex framings.
* `FurtherProofs.Orbifold.WeightedSpaces.IsLine.hasSign_of_isComplexFraming`: their sign.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction Topology
open Set SingularInstanton Filter
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (IsMultiple complexSigns)

set_option maxSynthPendingDepth 3

section Carried

variable {E F P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {a : E ≃L[ℝ] P} {b : F ≃L[ℝ] Q} {L j : E →L[ℝ] F} {K : P →L[ℝ] Q}
  {J : E →L[ℝ] E} {J' : F →L[ℝ] F}

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
  {R : Realisation U₀ T₀ Q₀ E F} {I : X → X}

/-- A structure on the values restricts to the unknowns. -/
private theorem exists_unknown (hle : U₀ ≤ T₀) (hR : ∀ u : U₀, j (R.emb u) = R.tgt ⟨u, hle u.2⟩)
    (hs : Function.Surjective R.emb) (hJ : ∀ x, j (J x) = J' (j x))
    (h : ∀ y : T₀, ∃ z : T₀, (z : X) = I y ∧ R.tgt z = J' (R.tgt y)) (u : U₀) :
    ∃ z : U₀, (z : X) = I u ∧ R.emb z = J (R.emb u) := by
  obtain ⟨y, hy, hy'⟩ := h ⟨u, hle u.2⟩
  obtain ⟨z, hz⟩ := hs (J (R.emb u))
  have h1 : R.tgt ⟨z, hle z.2⟩ = R.tgt y := by rw [← hR, hz, hJ, hR, hy']
  exact ⟨z, (congrArg Subtype.val (R.tgt_injective h1)).trans hy, hz⟩

private theorem apply_apply (hJ : J' ∘L J' = -.id ℝ F)
    (h : ∀ y : T₀, ∃ z : T₀, (z : X) = I y ∧ R.tgt z = J' (R.tgt y)) (y : T₀) :
    I (I y) = -(y : X) := by
  obtain ⟨z, hz, hz'⟩ := h y
  obtain ⟨z', hy, hy'⟩ := h z
  have h1 : R.tgt z' = R.tgt (-y) := by
    rw [hy', hz', map_neg]
    exact DFunLike.congr_fun hJ _
  rw [← hz, ← hy, R.tgt_injective h1]
  rfl

end Carried

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm} {𝒮 : WeightedSpaces N V G} {D : PairPath → PairPath}
  {c : ℝ →ᵇ N.ZeroTerm} {c₀ c₁ : N.ZeroTerm} {σ : N.WeightSigns} {b : Border PairPath PairPath}
  {ε : ℝ}

private theorem pairLine_toPairJets (b : ℝ →ᵇ N.ZeroTerm)
    (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.pairLine b (N.bundle.toPairJets K) = toPairs N.frame (N.line b K) :=
  (toPairs_line_eq b K).symm

private theorem isFredholm_sub (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁))
    (hi : (N.line (.const ℝ (c₀ - ε • .id ℝ _))).IsInvertible ∧
      (N.line (.const ℝ (c₁ - ε • .id ℝ _))).IsInvertible) :
    (N.pairLine (c - .const ℝ (ε • .id ℝ _))).IsFredholm :=
  SliceDatum.isFredholm_pairLine (h₀.sub_const _) (h₁.sub_const _) hi.1 hi.2

private theorem lpStructure_comp_self : v.lpStructure ∘L v.lpStructure = -.id ℝ _ :=
  ContinuousLinearMap.ext v.valueTerm_valueTerm

private theorem exists_values (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x) (y : 𝒮.values ε) :
    ∃ z : 𝒮.values ε, (z : SectionClass) = mapClass (fun u t => complexStructure G w (u t)) y ∧
      (𝒮.realisation ε).tgt z = carry (toPairs N.frame) v.lpStructure ((𝒮.realisation ε).tgt y) :=
  h𝒮.exists_complexStructure h hv y

private theorem exists_unknowns (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x) (u : 𝒮.unknowns ε) :
    ∃ z : 𝒮.unknowns ε, (z : SectionClass) = mapClass (fun u t => complexStructure G w (u t)) u ∧
      (𝒮.realisation ε).emb z =
        carry N.bundle.toPairJets v.jetStructure ((𝒮.realisation ε).emb u) :=
  exists_unknown (𝒮.areWeightedPaths ε).le (𝒮.areWeightedPaths ε).jetValue_emb
    (𝒮.areWeightedPaths ε).surjective_emb (DFunLike.congr_fun (comp_carry
      (ContinuousLinearMap.ext v.jetValue_jetStructure) QuaternionBundle.jetValue_toPairJets))
        (exists_values h𝒮 h hv) u

namespace WeightedSpaces.IsLine

/-- Complex framings for one weight. -/
private theorem exists_isComplexFraming_weight (hD : 𝒮.IsLine D c) (h𝒮 : 𝒮.IsReadBy R r)
    (h : IsSphere V G A₀ R N.bundle r) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    (hc : N.line c ∘L v.jetStructure = v.lpStructure ∘L N.line c)
    (hL : (N.pairLine (c - .const ℝ (ε • .id ℝ _))).IsFredholm) :
    ∃ b : Border SectionClass SectionClass, b.IsComplexFraming ((cylinderData V G).extend D ε)
      (classStructure V G w) (mapClass fun u t => complexStructure G w (u t)) (𝒮.unknowns ε)
        (𝒮.values ε) (cylinderData V G).forms ∧ ∀ j, b.ψ j ∈ (cylinderData V G).testClasses := by
  have hle := (𝒮.areWeightedPaths ε).le
  have h1 (u : 𝒮.unknowns ε) : ∃ z : 𝒮.unknowns ε, (z : SectionClass) = classStructure V G w u ∧
      (𝒮.realisation ε).emb z =
        carry N.bundle.toPairJets v.jetStructure ((𝒮.realisation ε).emb u) := by
    rw [classStructure_eq (ε := ε) (𝒮.coe_values ε ▸ hle u.2)]
    exact exists_unknowns h𝒮 h hv u
  have h2 : ∀ f ∈ (cylinderData V G).testClasses,
      mapClass (fun u t => complexStructure G w (u t)) f ∈ (cylinderData V G).testClasses := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨_, h.complexStructure_mem_testSections hw hφ, toClass_complexStructure hφ⟩
  obtain ⟨b, hb, hψ, -⟩ := (𝒮.realisation ε).exists_isComplexFraming_of_dense
    (carry_comp_self v.jetStructure_comp_self) (carry_comp_self lpStructure_comp_self)
    (comp_carry (v.line_sub_comp_jetStructure hc) (pairLine_toPairJets _)) h1
    (exists_values h𝒮 h hv) (hD.realises ε) hL (𝒮.dense ε) h2 subset_rfl
    (fun u hu => Subtype.ext (𝒮.eq_zero (hle u.2) hu))
    (fun q hq => h.neg_comp_classStructure_mem hw hq)
  exact ⟨b, hb, hψ⟩

/-- **Complex framings exist.** -/
theorem exists_isComplexFraming (hD : 𝒮.IsLine D c) (h𝒮 : 𝒮.IsReadBy R r)
    (h : IsSphere V G A₀ R N.bundle r) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    (hc : N.line c ∘L v.jetStructure = v.lpStructure ∘L N.line c) (hσ : N.AreSmallSigns c₀ c₁ σ)
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁)) :
    ∃ b, (cylinderData V G).IsComplexFraming D (fun u t => complexStructure G w (u t))
      (fun u t => complexStructure G w (u t)) b := by
  obtain ⟨ε₁, hε₁, hi⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hσ.eventually_isInvertible
  have hm : ε₁ ∈ Ioc 0 ε₁ := right_mem_Ioc.2 hε₁
  obtain ⟨b₁, hb₁, hψ⟩ := exists_isComplexFraming_weight hD h𝒮 h hw hv hc
    (isFredholm_sub h₀ h₁ (hi hm))
  obtain ⟨b, hb, hf, h2⟩ := SobolevData.exists_isComplexFraming_of_classes
    (fun φ hφ => ⟨h.complexStructure_mem_testSections hw hφ, toClass_complexStructure hφ⟩)
    (fun q hq => h.neg_comp_classStructure_mem hw hq) hb₁ hψ
  refine ⟨b, hb, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
  rw [hD.domain_eq ε, ← 𝒮.coe_values ε]
  refine h2 _ _ _ _ (fun u hu => ?_) (hD.isFraming_of_isFraming h₀ h₁ ordConnected_Ioc
    (fun ε hε => hi hε) hb hm hε hf)
  have hy := (𝒮.areWeightedPaths ε).le hu
  obtain ⟨z, hz, -⟩ := exists_values h𝒮 h hv ⟨u, hy⟩
  refine ⟨classStructure_eq (ε := ε) (𝒮.coe_values ε ▸ hy), ?_⟩
  rw [← hz, classStructure_eq (ε := ε) (𝒮.coe_values ε ▸ z.2), hz]
  exact apply_apply (carry_comp_self lpStructure_comp_self) (exists_values h𝒮 h hv) ⟨u, hy⟩

/-- **Complex framings have the sign one** for the complex orientation. -/
theorem hasSign_of_isComplexFraming (hD : 𝒮.IsLine D c) (h𝒮 : 𝒮.IsReadBy R r)
    (h : IsSphere V G A₀ R N.bundle r) (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    (hc : N.line c ∘L v.jetStructure = v.lpStructure ∘L N.line c) (hσ : N.AreSmallSigns c₀ c₁ σ)
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁))
    (hσv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMultiple 1 {N.line (c - .const ℝ (ε • .id ℝ _))} (σ ε)
      (complexSigns v.jetStructure v.lpStructure))
    (hb : (cylinderData V G).IsComplexFraming D (fun u t => complexStructure G w (u t))
      (fun u t => complexStructure G w (u t)) b) : 𝒮.HasSign c σ b 1 := by
  filter_upwards [hσ.eventually_isInvertible, hσv, hb.2] with ε hi hσε hbε
  rw [hD.domain_eq ε, ← 𝒮.coe_values ε] at hbε
  obtain ⟨S, hS, hS', h1⟩ := Realisation.hasSign_complexSigns
    (carry_comp_self v.jetStructure_comp_self) (carry_comp_self lpStructure_comp_self)
    (comp_carry (v.line_sub_comp_jetStructure hc) (pairLine_toPairJets _)) (exists_unknowns h𝒮 h hv)
    (exists_values h𝒮 h hv) (hD.realises ε) (isFredholm_sub h₀ h₁ hi)
    (𝒮.areWeightedPaths ε).surjective_emb hbε
  exact ⟨S, hS, hS', (isMultiple_carry v.jetStructure_comp_self lpStructure_comp_self
    (v.line_sub_comp_jetStructure hc) (pairLine_toPairJets _) hσε S hS.corner_eq hS').trans
      (h1.symm ▸ one_mul 1)⟩

end WeightedSpaces.IsLine

end FurtherProofs.Orbifold

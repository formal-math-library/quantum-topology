/-
The weighted spaces over a cobordism as spaces over a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel
import Canon.Lemmas.FurtherProofs.SingularCobordism.SquareSpaces

/-!
# Weighted spaces over a cobordism

The operators which orient the solutions over a cobordism act on one-forms over the complement of a
surface and a sheet in `ℝ × S³`, with an exponential weight.  These forms are forms of class `L²_1`
over a four-orbifold.

## Main definition

* `FurtherProofs.Orbifold.BordismSpaces`: the spaces of sections.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.nonempty_bordismSpaces`: **the spaces exist**.
-/

open scoped Quaternion
open SingularInstanton MeasureTheory
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm readPath readValue)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4}

/-- **The weighted spaces** of sections over the complement of surface and sheet as spaces of
sections over a four-orbifold. -/
structure BordismSpaces (F : QuaternionBundle T) (V : ℝ → Set ℍ[ℝ]) (G R : Gram4)
    (r : X → ℝ × ℍ[ℝ]) where
  /-- The one-forms with a square integrable derivative. -/
  unknowns (ε : ℝ) : Submodule ℝ SectionClass
  /-- The square integrable values. -/
  values (ε : ℝ) : Submodule ℝ SectionClass
  /-- Both as sections over the orbifold. -/
  realisation (ε : ℝ) : Realisation (unknowns ε) (values ε) (cobordismSpaces V G).forms
    F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)
  subset_squareIntegrable (ε : ℝ) :
    (unknowns ε : Set SectionClass) ⊆ (cobordismSpaces V G).squareIntegrable (formNorm G) ε
  coe_values (ε : ℝ) : (values ε : Set SectionClass) = (cobordismSpaces V G).values ε
  surjective_emb (ε : ℝ) : Function.Surjective (realisation ε).emb
  toForm_emb (ε : ℝ) (u : unknowns ε) : ∀ᵐ x ∂T.volume,
    InstantonKnot.toForm (F.imaginaryForms.jetValue ((realisation ε).emb u) x) =
      Real.exp (ε * (r x).1) • readPath R r (ofClass u) x
  toForm_tgt (ε : ℝ) (f : values ε) : ∀ᵐ x ∂T.volume,
    InstantonKnot.toForm ((realisation ε).tgt f x) =
      Real.exp (ε * (r x).1) • readValue R r (ofClass f) x
  /-- The smooth sections with compact support are dense. -/
  dense (ε : ℝ) : Dense {y | ∃ f : values ε, (∃ φ ∈ (cobordismSpaces V G).testSections,
    toClass φ = f) ∧ (realisation ε).tgt f = y}

namespace IsCobordism

variable {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath}
  {r : X → ℝ × ℍ[ℝ]}

/-- **The spaces exist.** -/
theorem nonempty_bordismSpaces (h : IsCobordism V G A₀ R F r) :
    Nonempty (BordismSpaces F V G R r) := by
  choose A hA using h.exists_formSpace
  choose B hB using h.exists_valueSpace
  have h0 {ε : ℝ} {u : SectionClass} (hu : u ∈ (A ε).space)
      (h1 : ∀ q ∈ (cobordismSpaces V G).forms, q u = 0) : u = 0 :=
    SobolevData.eq_zero_of_forall_integralAgainst h.isNormFrame_formNorm.isQuadratic
      ⟨fun _ _ => h.isSmoothPart.norm_eq_one, _, h.isSmoothPart.isOpen, fun t x hx => by simp [hx]⟩
      ((A ε).mem_space_iff.1 hu) fun η hη => h1 _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
  choose ρ hρ₁ hρ₂ hρ₃ hρ₄ using fun ε => SobolevData.exists_realisation (A := A ε) (B := B ε)
    (MetricBundle.injective_jetValue F.imaginaryForms)
      (fun q => (A ε).exists_form h.isNormFrame_formNorm.isQuadratic) fun u => h0
  let e := valueScale.symm.compLpL T.volume 2
  have he (f : Lp (ImaginaryForm 4) 2 T.volume) : e f =ᵐ[T.volume] fun x => valueScale.symm (f x) :=
    valueScale.symm.coeFn_compLpL T.volume 2 f
  refine ⟨⟨_, fun ε => (B ε).space, fun ε => ⟨(ρ ε).emb, e.toLinearMap ∘ₗ (ρ ε).tgt,
    (ρ ε).emb_injective, e.injective.comp (ρ ε).tgt_injective,
    e.surjective.denseRange.comp (ρ ε).denseRange_tgt e.continuous, (ρ ε).exists_form,
    (ρ ε).forms_separate⟩, fun ε u hu => ?_, fun ε => (B ε).coe_space, hρ₁, fun ε u => ?_,
    fun ε f => ?_, fun ε => ?_⟩⟩
  · exact (SobolevData.mem_unknowns_iff.1 hu).elim fun _ hx => (A ε).mem_space_iff.1 hx.mem
  · exact (hA ε u (hρ₂ ε u).mem _).1 (hρ₂ ε u)
  · filter_upwards [he ((ρ ε).tgt f), (hB ε f f.2 _).1 (hρ₃ ε f)] with x h1 h2
    exact (congrArg _ h1).trans h2
  · have h1 := h.isNormFrame_selfDualNorm.dense h.isVolume (A := B ε) fun u hu y =>
      (hB ε u hu y).trans (by simp only [toForm_symm_valueScale_iff])
    refine (e.surjective.denseRange.dense_image e.continuous h1).mono ?_
    rintro _ ⟨y, ⟨φ, hφ, hy⟩, rfl⟩
    exact ⟨⟨_, hy.mem⟩, ⟨φ, hφ, rfl⟩, congrArg e ((hρ₃ ε _).eq hy)⟩

end IsCobordism

end FurtherProofs.Orbifold

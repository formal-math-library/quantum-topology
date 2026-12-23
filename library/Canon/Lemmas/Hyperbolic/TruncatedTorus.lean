/-
The boundary torus of the truncated model of a rank two cusp, with its parametrisation.
-/
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Lemmas.Hyperbolic.TruncatedCusp
import Canon.Lemmas.TopManifold.Basic

/-!
# The boundary torus of the truncated model of a cusp

In the truncated model `Hyperbolic.TruncatedCusp w₁ w₂ h` of a rank two cusp:

* `Hyperbolic.TruncatedCusp.isTopologicalManifold`: it is a 3-manifold with boundary;
* `Hyperbolic.TruncatedCusp.torus`: the map of `S¹ × S¹` that sends `(e^{2πis}, e^{2πit})` to
  the image of `(s w₁ + t w₂, 1)`, an embedding whose image is the boundary, a connected set
  (`Hyperbolic.TruncatedCusp.isEmbedding_torus`,
  `Hyperbolic.TruncatedCusp.range_torus_eq_connectedComponentIn`);
* `Hyperbolic.TruncatedCusp.exists_path_and_homotopy_torus_zpow`: the closed curve
  `u ↦ torus (u ^ a, u ^ b)` is freely homotopic to the image of a closed curve of the model of
  the cusp that lifts to a path ending at the translate by `a w₁ + b w₂` of its starting point.
-/

open scoped Manifold unitInterval
open Topology

noncomputable section

namespace Hyperbolic

namespace TruncatedCusp

open UpperHalfSpace CompleteStructure

variable {w₁ w₂ : ℂ} {h : LinearIndependent ℝ ![w₁, w₂]}

/-- The truncated model of a rank two cusp is a topological 3-manifold with boundary. -/
theorem isTopologicalManifold :
    TopManifold.IsTopologicalManifold 3 (TruncatedCusp w₁ w₂ h) := by
  have := (cuspModel w₁ w₂ h).t2Space_and_secondCountableTopology.1
  have := (cuspModel w₁ w₂ h).t2Space_and_secondCountableTopology.2
  have : T2Space (TruncatedCusp w₁ w₂ h) := isEmbedding_val.t2Space
  have : SecondCountableTopology (TruncatedCusp w₁ w₂ h) :=
    isEmbedding_val.secondCountableTopology
  exact TopManifold.IsTopologicalManifold.of_chartedSpace

/-- The map of the plane onto the torus of height one: `(s, t)` goes to the image of
`(s w₁ + t w₂, 1)`. -/
def planeToTorus (x : ℝ × ℝ) : TruncatedCusp w₁ w₂ h :=
  mk (UpperHalfSpace.mk (x.1 * w₁ + x.2 * w₂) 1 one_pos) le_rfl

/-- The map of the plane onto the torus of height one is continuous. -/
theorem continuous_planeToTorus :
    Continuous (planeToTorus : ℝ × ℝ → TruncatedCusp w₁ w₂ h) :=
  continuous_iff.2 ((cuspModel w₁ w₂ h).proj_continuous.comp
    (Continuous.subtype_mk (by fun_prop) _))

/-- Two points of the plane have the same image exactly when they differ by an integer vector. -/
theorem planeToTorus_eq_iff {x y : ℝ × ℝ} :
    (planeToTorus x : TruncatedCusp w₁ w₂ h) = planeToTorus y ↔
      ∃ m n : ℤ, y.1 = x.1 + m ∧ y.2 = x.2 + n := by
  constructor
  · intro e
    obtain ⟨γ, hγ, hγx⟩ := (cuspModel w₁ w₂ h).proj_eq_iff_exists_mem.1 (congrArg val e)
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
    refine ⟨m, n, ?_⟩
    have hz := congrArg UpperHalfSpace.z hγx
    simp only [translation_apply_z, mk_z] at hz
    have h0 : (y.1 - x.1 - m : ℝ) • w₁ + (y.2 - x.2 - n : ℝ) • w₂ = 0 := by
      simp only [Complex.real_smul]
      push_cast
      linear_combination -hz
    obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 h _ _ h0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨m, n, h1, h2⟩
    refine ext ?_
    have e : UpperHalfSpace.mk ((y.1 : ℂ) * w₁ + y.2 * w₂) 1 one_pos =
        translation (m * w₁ + n * w₂)
          (UpperHalfSpace.mk ((x.1 : ℂ) * w₁ + x.2 * w₂) 1 one_pos) := by
      apply UpperHalfSpace.ext
      · rw [translation_apply_z, mk_z, mk_z, h1, h2]
        push_cast
        ring
      · rw [translation_apply_t, mk_t, mk_t]
    change (cuspModel w₁ w₂ h).proj _ = (cuspModel w₁ w₂ h).proj _
    rw [e]
    exact ((cuspModel w₁ w₂ h).proj_apply_of_mem
      (mem_closure_pair_translation.2 ⟨m, n, rfl⟩) _).symm

/-- The parametrisation of the boundary torus of the truncated model: the point
`(e^{2πis}, e^{2πit})` of `S¹ × S¹` goes to the image of `(s w₁ + t w₂, 1)`. -/
def torus (z : Circle × Circle) : TruncatedCusp w₁ w₂ h :=
  planeToTorus (Complex.arg (z.1 : ℂ) / (2 * Real.pi), Complex.arg (z.2 : ℂ) / (2 * Real.pi))

/-- The value of the parametrisation at `(e^{2πis}, e^{2πit})`. -/
theorem torus_exp (s t : ℝ) :
    (torus (Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t)) :
      TruncatedCusp w₁ w₂ h) = planeToTorus (s, t) := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * s))).symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * t))).symm
  refine planeToTorus_eq_iff.2 ⟨m, n, ?_, ?_⟩
  · dsimp only
    revert hm
    generalize Complex.arg ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ) = θ
    intro hm
    field_simp
    linarith
  · dsimp only
    revert hn
    generalize Complex.arg ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ) = θ
    intro hn
    field_simp
    linarith

/-- Every point of `S¹ × S¹` is `(e^{2πis}, e^{2πit})` for some real `s` and `t`. -/
theorem exists_exp_eq (z : Circle × Circle) :
    ∃ s t : ℝ, (Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t)) = z := by
  refine ⟨Complex.arg (z.1 : ℂ) / (2 * Real.pi), Complex.arg (z.2 : ℂ) / (2 * Real.pi), ?_⟩
  rw [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity),
    Circle.exp_arg, Circle.exp_arg]

/-- The parametrisation of the boundary torus is injective. -/
theorem torus_injective : Function.Injective (torus : _ → TruncatedCusp w₁ w₂ h) := by
  intro z z' e
  obtain ⟨s, t, rfl⟩ := exists_exp_eq z
  obtain ⟨s', t', rfl⟩ := exists_exp_eq z'
  rw [torus_exp, torus_exp] at e
  obtain ⟨m, n, h1, h2⟩ := planeToTorus_eq_iff.1 e
  dsimp only at h1 h2
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨-m, ?_⟩) (Circle.exp_eq_exp.2 ⟨-n, ?_⟩)
  · rw [h1]
    push_cast
    ring
  · rw [h2]
    push_cast
    ring

/-- The parametrisation of the boundary torus is continuous. -/
theorem continuous_torus : Continuous (torus : _ → TruncatedCusp w₁ w₂ h) := by
  have hq : IsOpenQuotientMap Circle.exp :=
    ⟨fun u => ⟨_, Circle.exp_arg u⟩, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  rw [(hq.prodMap hq).isQuotientMap.continuous_iff]
  have e : (torus : _ → TruncatedCusp w₁ w₂ h) ∘ Prod.map Circle.exp Circle.exp =
      fun x => planeToTorus (x.1 / (2 * Real.pi), x.2 / (2 * Real.pi)) := by
    funext x
    rw [← torus_exp, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
    rfl
  rw [e]
  exact continuous_planeToTorus.comp (by fun_prop)

/-- The parametrisation of the boundary torus is an embedding. -/
theorem isEmbedding_torus : IsEmbedding (torus : _ → TruncatedCusp w₁ w₂ h) :=
  have : T2Space (TruncatedCusp w₁ w₂ h) := isTopologicalManifold.2.1
  (continuous_torus.isClosedEmbedding torus_injective).isEmbedding

/-- The boundary of the truncated model is the image of the parametrisation. -/
theorem range_torus :
    Set.range (torus : _ → TruncatedCusp w₁ w₂ h) =
      (𝓡∂ 3).boundary (TruncatedCusp w₁ w₂ h) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rw [← ModelWithCorners.compl_interior]
    exact mk_notMem_interior rfl
  · intro hx
    rw [← ModelWithCorners.compl_interior, interior_eq] at hx
    obtain ⟨p, hp, hpx⟩ := x.2
    have hp1 : p.t = 1 :=
      le_antisymm hp (not_lt.1 fun hlt => hx ⟨p, hlt, hpx⟩)
    obtain ⟨s, t, hst⟩ : ∃ s t : ℝ, (s : ℂ) * w₁ + t * w₂ = p.z := by
      have hspan := h.span_eq_top_of_card_eq_finrank (by simp [Complex.finrank_real_complex])
      have hmem : p.z ∈ Submodule.span ℝ ({w₁, w₂} : Set ℂ) := by
        have e : ({w₁, w₂} : Set ℂ) = Set.range ![w₁, w₂] := by simp [Set.pair_comm]
        rw [e, hspan]
        trivial
      obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hmem
      exact ⟨s, t, by simpa [Complex.real_smul] using hst⟩
    refine ⟨(Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t)), ?_⟩
    rw [torus_exp]
    refine ext ?_
    change (cuspModel w₁ w₂ h).proj _ = x.val
    rw [show x.val = (cuspModel w₁ w₂ h).proj p from hpx.symm]
    exact congrArg _ (UpperHalfSpace.ext hst hp1.symm)

/-- The boundary of the truncated model is connected: it is the component of each of its
points. -/
theorem range_torus_eq_connectedComponentIn {x : TruncatedCusp w₁ w₂ h}
    (hx : x ∈ (𝓡∂ 3).boundary (TruncatedCusp w₁ w₂ h)) :
    Set.range (torus : _ → TruncatedCusp w₁ w₂ h) =
      connectedComponentIn ((𝓡∂ 3).boundary (TruncatedCusp w₁ w₂ h)) x := by
  rw [← range_torus] at hx ⊢
  exact ((isPreconnected_range continuous_torus).connectedComponentIn hx).symm

/-- The closed curve `u ↦ torus (u ^ a, u ^ b)` of the boundary torus is freely homotopic to the
image of a closed curve of the model of the cusp that has a lift to a path from a point `p` to
the image of `p` under the translation by `a w₁ + b w₂`. -/
theorem exists_path_and_homotopy_torus_zpow (a b : ℤ) :
    ∃ (path : C(I, UpperHalfSpace)) (H : C(Circle × I, TruncatedCusp w₁ w₂ h)),
      path 1 = translation (a * w₁ + b * w₂) (path 0) ∧
      (∀ u, H (u, 0) = torus (u ^ a, u ^ b)) ∧
      ∀ s : I, H (Circle.exp (2 * Real.pi * s), 1) = incl ((cuspModel w₁ w₂ h).proj (path s)) := by
  refine ⟨⟨fun s : I => UpperHalfSpace.mk
      ((((s : ℝ) * a : ℝ) : ℂ) * w₁ + (((s : ℝ) * b : ℝ) : ℂ) * w₂) 1 one_pos,
      Continuous.subtype_mk (by fun_prop) _⟩,
    ⟨fun x => collapse (torus (x.1 ^ a, x.1 ^ b), unitInterval.symm x.2),
      collapse.continuous.comp ((continuous_torus.comp (by fun_prop)).prodMk
        (unitInterval.continuous_symm.comp continuous_snd))⟩, ?_, fun u => ?_, fun s => ?_⟩
  · apply UpperHalfSpace.ext
    · rw [translation_apply_z]
      simp
    · rw [translation_apply_t]
      rfl
  · change collapse (torus (u ^ a, u ^ b), unitInterval.symm 0) = _
    rw [unitInterval.symm_zero, collapse_one]
  · change collapse (torus (Circle.exp (2 * Real.pi * s) ^ a,
      Circle.exp (2 * Real.pi * s) ^ b), unitInterval.symm 1) = _
    rw [unitInterval.symm_one, collapse_zero, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
      show (a : ℝ) * (2 * Real.pi * s) = 2 * Real.pi * ((s : ℝ) * a) by ring,
      show (b : ℝ) * (2 * Real.pi * s) = 2 * Real.pi * ((s : ℝ) * b) by ring, torus_exp]
    rfl

/-- The product `m ^ a * l ^ b` of powers of the translations by `w₁` and `w₂` in the group of
the model of a cusp is the translation by `a w₁ + b w₂`. -/
theorem coe_zpow_mul_zpow_translation (a b : ℤ) :
    (((⟨translation w₁, Subgroup.subset_closure (Set.mem_insert _ _)⟩ :
        (cuspModel w₁ w₂ h).Γ) ^ a *
      ⟨translation w₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ ^ b :
        (cuspModel w₁ w₂ h).Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      translation (a * w₁ + b * w₂) := by
  rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow, translation_zpow, translation_zpow,
    ← translation_add]

end TruncatedCusp

end Hyperbolic

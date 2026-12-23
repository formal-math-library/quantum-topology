/-
The scalars of the structure maps of the extended Chern–Simons lines.
-/
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.FurtherTheory.ChernSimons.CorrespondenceLaws
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Ratios of generators

Generators of the lines of bordered fields have constant ratios over corresponding points. These
ratios are the scalars of the maps of lines, and the generators identify the lines of closed
surfaces with the Chern–Simons lines.

## Main results

* `ChernSimons.UniversalData.exists_map_scalar`, `ChernSimons.UniversalData.exists_product_scalar`
* `ChernSimons.UniversalData.exists_reversal_scalar`
* `ChernSimons.UniversalData.exists_gluing_scalar`
* `ChernSimons.UniversalData.exists_closed_equiv`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

/-- Multiplication by a number of modulus one as an isometry of `ℂ`. -/
def Circle.scalarIsometry (r : Circle) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun x := r * x
  invFun x := (r⁻¹ : Circle) * x
  left_inv x := by
    show ((r⁻¹ : Circle) : ℂ) * ((r : ℂ) * x) = x
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  right_inv x := by
    show (r : ℂ) * (((r⁻¹ : Circle) : ℂ) * x) = x
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  map_add' := mul_add _
  map_smul' c x := by simp [mul_left_comm]
  norm_map' x := by
    show ‖(r : ℂ) * _‖ = ‖x‖
    simp [Circle.norm_coe]

/-- Conjugation followed by multiplication by a number of modulus one. -/
def Circle.conjIsometry (r : Circle) : ℂ ≃ₛₗᵢ[starRingEnd ℂ] ℂ where
  toFun x := r * conj x
  invFun x := r * conj x
  left_inv x := by
    show (r : ℂ) * conj ((r : ℂ) * conj x) = x
    rw [map_mul, Complex.conj_conj, ← mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one, one_mul]
  right_inv x := by
    show (r : ℂ) * conj ((r : ℂ) * conj x) = x
    rw [map_mul, Complex.conj_conj, ← mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one, one_mul]
  map_add' x y := by rw [map_add, mul_add]
  map_smul' c x := by simp [mul_left_comm]
  norm_map' x := by
    show ‖(r : ℂ) * _‖ = ‖x‖
    simp [Circle.norm_coe]

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  (β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ))

/-- The functions `u` change by the values of transitions. -/
def IsGenerating (u : ∀ W : BorderedField I G, D.Point W → Circle) : Prop :=
  ∀ (W : BorderedField I G) (a b : D.Point W) (x : AddCircle (1 : ℝ)),
    D.IsTransition β a b x → u W b = AddCircle.toCircle x * u W a

variable {D β} {u : ∀ W : BorderedField I G, D.Point W → Circle} (hu : D.IsGenerating β u)

include hu

/-- The ratio of the generators at corresponding points under a map of fields is constant. -/
theorem exists_map_scalar {W' W : BorderedField I G} (h : W'.Hom W) :
    ∃ r : Circle, ∀ a' a, D.IsImage h a' a → u W' a' = r * u W a := by
  by_cases hne : ∃ b' b, D.IsImage h b' b
  · obtain ⟨b', b, hb⟩ := hne
    refine ⟨u W' b' / u W b, fun a' a ha => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hb.exists_isTransition (β := β) ha
    rw [hu W' _ _ x hx', hu W _ _ x hx, mul_left_comm, div_mul_cancel]
  · exact ⟨1, fun a' a ha => absurd ⟨a', a, ha⟩ hne⟩

/-- The ratio of the products of the generators at the parts and the generator at a join is
constant. -/
theorem exists_product_scalar {W₁ W₂ W : BorderedField I G} (h₁ : W₁.Hom W) (h₂ : W₂.Hom W) :
    ∃ r : Circle, ∀ a₁ a₂ a, D.IsJoin h₁ h₂ a₁ a₂ a → u W₁ a₁ * u W₂ a₂ = r * u W a := by
  by_cases hne : ∃ b₁ b₂ b, D.IsJoin h₁ h₂ b₁ b₂ b
  · obtain ⟨b₁, b₂, b, hb⟩ := hne
    refine ⟨u W₁ b₁ * u W₂ b₂ / u W b, fun a₁ a₂ a ha => ?_⟩
    obtain ⟨x₁, x₂, hx, hx₁, hx₂⟩ := hb.exists_isTransition (β := β) ha
    rw [hu W₁ _ _ x₁ hx₁, hu W₂ _ _ x₂ hx₂, hu W _ _ _ hx,
      mul_left_comm (u W₁ b₁ * u W₂ b₂ / u W b), div_mul_cancel, AddCircle.toCircle_add,
      mul_mul_mul_comm]
  · exact ⟨1, fun a₁ a₂ a ha => absurd ⟨a₁, a₂, a, ha⟩ hne⟩

/-- The product of the generators at a point and at its reversal is constant. -/
theorem exists_reversal_scalar (W : BorderedField I G) :
    ∃ r : Circle, ∀ a, u W.reverse (Point.neg D a) * u W a = r := by
  obtain ⟨b⟩ := D.nonempty_point W
  refine ⟨u W.reverse (Point.neg D b) * u W b, fun a => ?_⟩
  obtain ⟨x, hx⟩ := exists_isTransition (β := β) b a
  rw [hu W _ _ x hx, hu W.reverse _ _ _ hx.neg, mul_mul_mul_comm, ← AddCircle.toCircle_add,
    neg_add_cancel, AddCircle.toCircle_zero, one_mul]

/-- The ratio of the generators at corresponding points of a field and of a cut of it is
constant. -/
theorem exists_gluing_scalar (hβ : D.IsPotential β) {W : BorderedField I G} (C : W.Cut) :
    ∃ r : Circle, ∀ a' a, D.IsGlued C a' a → u W a = r * u C.cut a' := by
  by_cases hne : ∃ b' b, D.IsGlued C b' b
  · obtain ⟨b', b, hb⟩ := hne
    refine ⟨u W b / u C.cut b', fun a' a ha => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hb.exists_isTransition hβ ha
    rw [hu C.cut _ _ x hx', hu W _ _ x hx, mul_left_comm, div_mul_cancel]
  · exact ⟨1, fun a' a ha => absurd ⟨a', a, ha⟩ hne⟩

/-- On a closed surface the generator spans the Chern–Simons line. -/
theorem exists_closed_equiv (S : SurfaceField I G) :
    ∃ e : ℂ ≃ₗ[ℂ] D.line S.surface.orientation S.connection, ∀ c F y (i : S.toBordered.Index),
      i.surface.chain = y.chain → (e c).1 F y = c * u S.toBordered (F, i) := by
  have hzero : ∀ {k : ℕ} (z : SmoothSimplex (𝓡 1) S.toBordered.circles.carrier k →₀ ℤ), z = 0 :=
    fun z => smoothChain_eq_zero z
  obtain ⟨z⟩ := SmoothFundamentalCycle.nonempty_curve S.toBordered.circles.orientation
  let idx : SmoothFundamentalCycle S.surface.orientation 2 → S.toBordered.Index := fun y =>
    ⟨y, z, by rw [y.chainBoundary_eq_zero, hzero z.chain, map_zero]⟩
  let σ : PrincipalBundle.connectionMaps D.connection S.connection →
      SmoothFundamentalCycle S.surface.orientation 2 → ℂ := fun F y => u S.toBordered (F, idx y)
  have hT : ∀ {F₀ F₁ : PrincipalBundle.connectionMaps D.connection S.connection}
      {y y' : SmoothFundamentalCycle S.surface.orientation 2} {x : AddCircle (1 : ℝ)},
      D.IsTransition β ((F₀, idx y) : D.Point S.toBordered) (F₁, idx y') x →
        σ F₁ y' = AddCircle.toCircle x * σ F₀ y := fun {_ _ _ _ x} h => by
    show ((u S.toBordered _ : Circle) : ℂ) = _ * ((u S.toBordered _ : Circle) : ℂ)
    rw [hu _ _ _ x h, Circle.coe_mul]
  have hσ : σ ∈ D.line S.surface.orientation S.connection := by
    refine ⟨fun y F₀ F₁ K hK h0 h1 k hk hkK => ?_, fun F y y' w hw f hf hfF => ?_⟩
    · refine (hT (y := y) (y' := y) ⟨K, k, hK, hk, 0, 0, h0, h1, hkK, ?_, ?_, rfl⟩).trans ?_
      · rw [map_zero, map_zero, add_zero]; exact (sub_self _).symm
      · rw [map_zero]; exact (sub_self _).symm
      · rw [value, hzero (idx y).boundary.chain]
        simp only [map_zero, add_zero]
        rfl
    · obtain ⟨hF, hFg, hFA⟩ := F.2
      have hc : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection S.connection
          fun z : ℝ × S.bundle.E => F.1 z.2 := by
        refine ⟨hF.comp contMDiff_snd, fun g _ q => hFg g q, fun z => ?_⟩
        exact (comp_mfderiv_comp (hF.mdifferentiable (by simp))
          (contMDiff_snd.mdifferentiable (n := ∞) (by simp)) D.connection z).trans
          (congrArg (fun l : TangentSpace S.IQ z.2 →L[ℝ] GroupLieAlgebra I G => l ∘L _) (hFA z.2))
      have hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ fun p : ℝ × S.surface.carrier => f p.2 :=
        hf.comp contMDiff_snd
      refine (hT (y := y) (y' := y') ⟨fun z => F.1 z.2, fun z => f z.2, hc, hk, w, 0,
        fun _ => rfl, fun _ => rfl,
        fun _ q => hfF q, ?_, ?_, rfl⟩).trans ?_
      · rw [map_zero, add_zero]; exact hw
      · rw [map_zero]; exact (sub_self _).symm
      · refine congrArg (· * σ F y) ?_
        rw [value, hzero (idx y).boundary.chain]
        simp only [map_zero, add_zero, AddCircle.toCircle_add, Circle.coe_mul]
        refine Eq.trans (congrArg (· * _) (D.cylinderPhase_closed S.isConnection hc
          (fun _ => rfl) hk
          (fun _ q => hfF q) y.chainBoundary_eq_zero)) ?_
        rw [one_mul]
        rfl
  let T : ℂ →ₗ[ℂ] D.line S.surface.orientation S.connection :=
    LinearMap.toSpanSingleton ℂ (D.line S.surface.orientation S.connection) ⟨σ, hσ⟩
  obtain ⟨⟨F₀⟩, ⟨y₀⟩⟩ := exists_classifying_cycle D S
  have hne : σ F₀ y₀ ≠ 0 := Circle.coe_ne_zero _
  have hbij : Function.Bijective T := by
    refine ⟨fun c c' h =>
        mul_right_cancel₀ hne (congrFun (congrFun (congrArg Subtype.val h) F₀) y₀),
      fun s => ⟨s.1 F₀ y₀ / σ F₀ y₀, lineOf_ext_apply (F := F₀) (y := y₀) ?_⟩⟩
    show s.1 F₀ y₀ / σ F₀ y₀ * σ F₀ y₀ = s.1 F₀ y₀
    rw [div_mul_cancel₀ _ hne]
  refine ⟨LinearEquiv.ofBijective T hbij, fun c F y i hi => ?_⟩
  have : idx y = i := by
    obtain ⟨iy, iz, _⟩ := i
    obtain rfl : iy = y := SmoothFundamentalCycle.chain_injective hi
    obtain rfl : iz = z := SmoothFundamentalCycle.chain_injective
      ((hzero iz.chain).trans (hzero z.chain).symm)
    rfl
  rw [← this]
  rfl

end ChernSimons.UniversalData

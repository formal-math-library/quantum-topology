/-
Riemann's bilinear relations for a canonical system of loops on a compact Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface.Schottky
import Canon.Lemmas.FurtherTheory.RiemannRelations.Crossing
import Canon.Lemmas.FurtherTheory.RiemannRelations.Integral
import Canon.Lemmas.FurtherTheory.RiemannRelations.Symplectic

/-!
# Riemann's bilinear relations

Let `A i`, `B i`, `i < g`, be loops on a compact connected Riemann surface with `g` independent
holomorphic forms, where `A i` and `B i` cross once and other pairs are disjoint.  The dual forms
of the loops are a symplectic family for the Hermitian product of holomorphic forms, and its
bilinear relations are Riemann's.

## Main definitions

* `hermitianProduct X`: the Hermitian product of holomorphic forms.
* `loopIntegral θ γ`: the integral over the interval `[0, 1]`.

## Main results

* `im_hermitianProduct_dualForms`: the products of the dual forms.
* `riemann_bilinear`: Riemann's bilinear relations.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface CurveField.Complex Complex
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The integral of the form `θ` along the curve `γ`, over the interval `[0, 1]`. -/
def loopIntegral (θ : atlas ℂ X → ℂ → ℂ) (γ : ℝ → X) : ℂ :=
  ∫ t in (0 : ℝ)..1, formAlong θ γ t

variable [RiemannSurface X] [CompactSpace X]

variable (X) in
/-- The Hermitian product of holomorphic forms. -/
def hermitianProduct : holomorphicOneForms X →ₗ⋆[ℂ] holomorphicOneForms X →ₗ[ℂ] ℂ where
  toFun f := dualPairing X ⟨fun e z => conj (f.1 e z), conjForm_mem f.2⟩
  map_add' f g := by
    rw [← map_add]
    congr 1
    exact Subtype.ext (funext fun e => funext fun z => by simp)
  map_smul' c f := by
    rw [← map_smul]
    congr 1
    exact Subtype.ext (funext fun e => funext fun z => by simp)

/-- The product of two forms is the pairing with the conjugate of the first. -/
theorem hermitianProduct_apply (f g : holomorphicOneForms X) :
    hermitianProduct X f g = formPairing (fun e z => conj (f.1 e z)) g.1 :=
  rfl

/-- The product is Hermitian. -/
theorem conj_hermitianProduct (f g : holomorphicOneForms X) :
    conj (hermitianProduct X f g) = hermitianProduct X g f := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  simp only [hermitianProduct_apply, formPairing, hC, Cutoffs.integral, map_sum, ← integral_conj]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext z
  obtain ⟨t, -, ht⟩ := C.nonneg j ((C.chart j).1.symm z)
  simp [ht, mul_comm]

/-- The product with the dual form of a loop is `π` times the integral along the loop. -/
theorem IsDualForm.hermitianProduct_eq {η θ : holomorphicOneForms X} {γ : ℝ → X}
    (hη : IsDualForm η.1 γ) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    hermitianProduct X η θ = π * loopIntegral θ.1 γ := by
  rw [hermitianProduct_apply, hη.2 θ.1 θ.2 _ (isPrimitiveAlong_integral θ.2 hγ),
    intervalIntegral.integral_same, sub_zero, loopIntegral]

omit [RiemannSurface X] [CompactSpace X] in
/-- A simple loop takes a value at the parameters of one class modulo `1`. -/
theorem exists_eq_add_intCast {γ : ℝ → X} (h : IsSimpleLoop γ) {s t : ℝ} (hst : γ s = γ t) :
    ∃ m : ℤ, s = t + m := by
  have h1 : ∀ s, γ (Int.fract s) = γ s := fun s => by
    have h2 := h.periodic.sub_int_mul_eq (x := s) ⌊s⌋
    rwa [mul_one] at h2
  have h2 : Int.fract s = Int.fract t :=
    h.injOn ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      (by rw [h1, h1, hst])
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h2
  exact ⟨m, by linarith⟩

variable [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}

/-- The dual forms of disjoint loops have a real product. -/
theorem IsDualForm.im_hermitianProduct_eq_zero {η θ : holomorphicOneForms X} {γ δ : ℝ → X}
    (hη : IsDualForm η.1 γ) (hθ : IsDualForm θ.1 δ) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (hγ1 : γ 1 = γ 0) (hδ1 : δ 1 = δ 0)
    (h : Disjoint (range γ) (range δ)) : (hermitianProduct X η θ).im = 0 := by
  have h1 := hθ.im_eq_zero_of_disjoint hδ.continuous hδ1
    (fun θ hθ => ⟨_, isPrimitiveAlong_integral hθ hδ⟩) hγ.continuous hγ1 h
    (isPrimitiveAlong_integral θ.2 hγ)
  rw [intervalIntegral.integral_same, sub_zero] at h1
  rw [hη.hermitianProduct_eq hγ, im_ofReal_mul, loopIntegral, h1, mul_zero]

/-- The products of the dual forms of a canonical system of loops have standard imaginary parts. -/
theorem im_hermitianProduct_dualForms (h : IsCanonicalLoopSystem A B)
    {a b : Fin g → holomorphicOneForms X} (ha : ∀ i, IsDualForm (a i).1 (A i))
    (hb : ∀ i, IsDualForm (b i).1 (B i)) :
    (∀ i j, (hermitianProduct X (a i) (a j)).im = 0) ∧
      (∀ i j, (hermitianProduct X (b i) (b j)).im = 0) ∧
      ∀ i j, (hermitianProduct X (a i) (b j)).im = if i = j then -π ^ 2 else 0 := by
  have hA := fun i => (h.isSimpleLoop_A i).contMDiff
  have hB := fun i => (h.isSimpleLoop_B i).contMDiff
  have hA1 := fun i => (h.isSimpleLoop_A i).periodic
  have hB1 := fun i => (h.isSimpleLoop_B i).periodic
  have hper : ∀ {γ : ℝ → X}, Function.Periodic γ 1 → γ 1 = γ 0 := fun h => by
    simpa using h 0
  have hself : ∀ f, (hermitianProduct X f f).im = 0 := fun f =>
    conj_eq_iff_im.1 (conj_hermitianProduct f f)
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · obtain rfl | hij := eq_or_ne i j
    · exact hself _
    · exact (ha i).im_hermitianProduct_eq_zero (ha j) (hA i) (hA j) (hper (hA1 i)) (hper (hA1 j))
        (h.disjoint_A_A i j hij)
  · obtain rfl | hij := eq_or_ne i j
    · exact hself _
    · exact (hb i).im_hermitianProduct_eq_zero (hb j) (hB i) (hB j) (hper (hB1 i)) (hper (hB1 j))
        (h.disjoint_B_B i j hij)
  · split_ifs with hij
    · subst hij
      obtain ⟨s₀, t₀, h0⟩ := h.exists_crossing i
      have hst : ∀ s t, A i s = B i t → (∃ m : ℤ, s = s₀ + m) ∧ ∃ n : ℤ, t = t₀ + n :=
        fun s t hs => by
          have h1 := h.crossing_unique i s t s₀ t₀ hs h0
          exact ⟨exists_eq_add_intCast (h.isSimpleLoop_A i) h1,
            exists_eq_add_intCast (h.isSimpleLoop_B i) (hs.symm.trans (h1.trans h0))⟩
      have hα := ((contDiffAt_chart (hA i) s₀).differentiableAt one_ne_zero).hasDerivAt
      have hβ := ((contDiffAt_chart (hB i) t₀).differentiableAt one_ne_zero).hasDerivAt
      rw [← h0] at hβ
      have h1 := (hb i).im_eq_neg_pi_of_crossing (hB i).continuous (hB1 i)
        (fun θ hθ => ⟨_, isPrimitiveAlong_integral hθ (hB i)⟩) (hA i).continuous (hA1 i) h0 hst
        (e := ⟨_, chart_mem_atlas ℂ (A i s₀)⟩) (mem_chart_source ℂ (A i s₀)) hα hβ
        (h.isPositiveCrossing i s₀ t₀ h0).2 (isPrimitiveAlong_integral (b i).2 (hA i))
      rw [intervalIntegral.integral_same, sub_zero] at h1
      rw [(ha i).hermitianProduct_eq (hA i), im_ofReal_mul, loopIntegral, h1]
      ring
    · exact (ha i).im_hermitianProduct_eq_zero (hb j) (hA i) (hB j) (hper (hA1 i))
        (hper (hB1 j)) (h.disjoint_A_B i j hij)

/-- **Riemann's bilinear relations** for a canonical system of as many pairs of loops as there are
independent holomorphic forms. -/
theorem riemann_bilinear (hg : Module.finrank ℂ (holomorphicOneForms X) = g)
    (h : IsCanonicalLoopSystem A B) {θ φ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ holomorphicOneForms X)
    (hφ : φ ∈ holomorphicOneForms X) :
    ∑ i, (loopIntegral θ (A i) * loopIntegral φ (B i) -
        loopIntegral θ (B i) * loopIntegral φ (A i)) = 0 ∧
      ∑ i, (conj (loopIntegral θ (A i)) * loopIntegral φ (B i) -
        conj (loopIntegral θ (B i)) * loopIntegral φ (A i)) =
        2 * I * formPairing (fun e z => conj (θ e z)) φ := by
  have hA := fun i => (h.isSimpleLoop_A i).contMDiff
  have hB := fun i => (h.isSimpleLoop_B i).contMDiff
  have hex : ∀ {γ : ℝ → X}, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ →
      ∃ η : holomorphicOneForms X, IsDualForm η.1 γ := fun hγ => by
    obtain ⟨η, hη⟩ := exists_isDualForm hγ.continuous
    exact ⟨⟨η, hη.1⟩, hη⟩
  choose a ha using fun i => hex (hA i)
  choose b hb using fun i => hex (hB i)
  obtain ⟨haa, hbb, hab⟩ := im_hermitianProduct_dualForms h ha hb
  have hπ : (π : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos Real.pi_pos 2).ne'
  obtain ⟨h1, h2⟩ := sum_mul_sub_mul_eq_of_symplectic hg (by positivity) conj_hermitianProduct
    haa hbb hab ⟨θ, hθ⟩ ⟨φ, hφ⟩
  simp only [(ha _).hermitianProduct_eq (hA _), (hb _).hermitianProduct_eq (hB _)] at h1 h2
  simp only [map_mul, conj_ofReal] at h2
  constructor <;> refine mul_left_cancel₀ (neg_ne_zero.2 hπ) ?_
  · rw [mul_zero, ← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · calc _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := h2
      _ = _ := by rw [hermitianProduct_apply]; push_cast; ring

end FurtherTheory.RiemannRelations

/-
The vector field by which a torus acts on the domain of an assembled map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Assembly
import Canon.Lemmas.GromovWitten.FixedMaps.CoverCohomology
import Canon.Lemmas.GromovWitten.FixedMaps.FreeEnds

/-!
# The torus on the domain of a fixed stable map

A torus acts on a fixed stable map by a vector field on its domain that lifts the field
`t z ∂/∂z` of the sphere.  On a cover of degree `d` this is the field `(t / d) z ∂/∂z`.

## Main results

* `GromovWitten.FixedMaps.IsTorusField.tensorMap`: restriction to open parts of the curve.
* `GromovWitten.FixedMaps.IsTorusField.tensorMap_cover`: the field on a cover.
* `GromovWitten.FixedMaps.IsAssembly.isRotation`: the field of an assembled map.
-/

open Filter Set Topology Canon.Models.RiemannSphereOnePoint OnePoint RiemannSurface
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {Y Z κ κ' : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z] [Nonempty Z] {j : Z → Y}
  {node : κ → Y × Y} {node' : κ' → Z × Z} {φ : Y → OnePoint ℂ} {t : ℂ} {ξ : atlas ℂ Y → ℂ → ℂ}

/-- The derivative of a function along a field, on an open part of a surface. -/
theorem fieldDerivative_tensorMap (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) (ho : IsOpenEmbedding j)
    (hξ : ξ ∈ vectorFields Y) {s : Y → ℂ} {x : Z} (hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (j x)) :
    fieldDerivative (tensorMap (-1) (ho.toOpenPartialHomeomorph j).symm ξ) (s ∘ j) x =
      fieldDerivative ξ s (j x) := by
  set e' : atlas ℂ Z := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  set e : atlas ℂ Y := ⟨chartAt ℂ (j x), chart_mem_atlas ℂ (j x)⟩
  have hx' : x ∈ e'.1.source := mem_chart_source ℂ x
  have hx : j x ∈ e.1.source := mem_chart_source ℂ (j x)
  have hinv : e'.1.symm (e'.1 x) = x := e'.1.left_inv hx'
  have hJ : ∀ w ∈ e'.1.target, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (j ∘ e'.1.symm) w := fun w hw =>
    (hj _).comp w (mdifferentiableAt_atlas_symm e'.2 hw)
  have hJx : (j ∘ e'.1.symm) (e'.1 x) = j x := congrArg j hinv
  have h0 : deriv (e.1 ∘ j ∘ e'.1.symm) (e'.1 x) ≠ 0 :=
    deriv_chart_comp_ne_zero e'.1.open_target (e'.1.map_source hx') hJ
      (fun w hw w' hw' h => e'.1.symm.injOn hw hw' (ho.injective h)) (by rwa [hJx])
  have h1 : tensorMap (-1) (ho.toOpenPartialHomeomorph j).symm ξ e' (e'.1 x) =
      ξ e (e.1 (j x)) * (deriv (e.1 ∘ j ∘ e'.1.symm) (e'.1 x))⁻¹ := by
    have hm : e'.1 x ∈ e'.1.target ∩ e'.1.symm ⁻¹' (ho.toOpenPartialHomeomorph j).symm.target :=
      ⟨e'.1.map_source hx', by simp⟩
    refine (indicator_of_mem hm _).trans ?_
    have h := tensorAlong_eq (e := e) (isTensorAt_of_mem_vectorFields hξ _)
      (hJ _ (e'.1.map_source hx')) (by rwa [hJx])
    rw [zpow_neg_one, hJx] at h
    exact h
  have h2 : deriv ((s ∘ j) ∘ e'.1.symm) (e'.1 x) =
      deriv (s ∘ e.1.symm) (e.1 (j x)) * deriv (e.1 ∘ j ∘ e'.1.symm) (e'.1 x) := by
    have h3 := differentiableAt_comp_symm hs e hx
    have h4 := differentiableAt_chart_comp (hJ _ (e'.1.map_source hx')) (e := e) (by rwa [hJx])
    have h5 : (e.1 ∘ j ∘ e'.1.symm) (e'.1 x) = e.1 (j x) := congrArg e.1 hJx
    rw [← h5] at h3
    rw [← h5, ← deriv_comp _ h3 h4]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [(hJ _ (e'.1.map_source hx')).continuousAt.preimage_mem_nhds
      (e.1.open_source.mem_nhds (by rwa [hJx]))] with w hw
    exact congrArg s (e.1.left_inv hw).symm
  change _ * deriv ((s ∘ j) ∘ e'.1.symm) (e'.1 x) =
    ξ e (e.1 (j x)) * deriv (s ∘ e.1.symm) (e.1 (j x))
  rw [h2]
  refine (congrArg (· * _) h1).trans ?_
  field_simp

/-- The field that lifts that of the sphere restricts to open parts of the curve. -/
theorem IsTorusField.tensorMap (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) (ho : IsOpenEmbedding j)
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hξ : IsTorusField node φ t ξ)
    (hn : ∀ x ∈ branches node', j x ∈ branches node) :
    IsTorusField node' (φ ∘ j) t
      (tensorMap (-1) (ho.toOpenPartialHomeomorph j).symm ξ) where
  mem_vectorFields := tensorMap_mem_vectorFields (hj.mdifferentiableOn (s := univ)) (by simp)
    (fun _ _ _ => differentiableAt_of_mem_vectorFields hξ.mem_vectorFields)
    fun x _ => isTensorAt_of_mem_vectorFields hξ.mem_vectorFields x
  eq_zero e z hz hzn := by
    have h := hξ.eq_zero ⟨chartAt ℂ (j (e.1.symm z)), chart_mem_atlas ℂ _⟩
      (chartAt ℂ (j (e.1.symm z)) (j (e.1.symm z))) (mem_chart_target ℂ _) (by
        rw [(chartAt ℂ (j (e.1.symm z))).left_inv (mem_chart_source ℂ _)]
        exact hn _ hzn)
    have hm : z ∈ e.1.target ∩ e.1.symm ⁻¹' (ho.toOpenPartialHomeomorph j).symm.target :=
      ⟨hz, by simp⟩
    exact (indicator_of_mem hm _).trans (mul_eq_zero_of_left h _)
  fieldDerivative_eq y z hy := by
    rw [← Function.comp_assoc, fieldDerivative_tensorMap hj ho hξ.mem_vectorFields
      (mdifferentiableAt_chartZero hφ fun h => OnePoint.coe_ne_infty z (hy.symm.trans h))]
    exact hξ.fieldDerivative_eq _ z hy

/-- **The torus turns a cover** of degree `d` with the weight `t / d`. -/
theorem IsTorusField.tensorMap_cover {j : OnePoint ℂ → Y} (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j)
    (ho : IsOpenEmbedding j) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hξ : IsTorusField node φ t ξ)
    {d : ℕ} (hd : d ≠ 0) (hjd : ∀ z, φ (j z) = z.map (· ^ d)) :
    RiemannSurface.tensorMap (-1) (ho.toOpenPartialHomeomorph j).symm ξ =
      sphereField 0 (t / d) 0 := by
  have h := hξ.tensorMap (node' := fun k : Empty => k.elim) hj ho hφ (by simp [branches])
  rw [show φ ∘ j = OnePoint.map fun z : ℂ => z ^ d from funext hjd] at h
  obtain ⟨a, b, c, habc⟩ := exists_eq_sphereField h.mem_vectorFields
  have h1 (z : ℂ) (hz : z ≠ 0) : a + b * z + c * z ^ 2 = t / d * z := by
    rw [← h.apply_chartZero hd hz, habc, sphereField_zero]
  have h2 := h1 1 one_ne_zero
  have h3 := h1 (-1) (neg_ne_zero.2 one_ne_zero)
  have h4 := h1 2 two_ne_zero
  rw [habc, show a = 0 by linear_combination h2 + h3 / 3 - h4 / 3,
    show b = t / d by linear_combination (h2 - h3) / 2,
    show c = 0 by linear_combination -h2 / 2 + h3 / 6 + h4 / 3]

variable {g d h n a b e : ℕ} {Γ : TorusKnotBrane.FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
  {f : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
  {j : Fin e → OnePoint ℂ → f.curve.carrier} {ζ : atlas ℂ f.curve.carrier → ℂ → ℂ}

/-- **The torus turns the covers of an assembled map**, if it leaves the contracted curves alone. -/
theorem IsAssembly.isRotation (hA : IsAssembly Γ m C f i j) (ht : t ≠ 0)
    (hζ : IsTorusField f.curve.node f.toFun t ζ)
    (hm : ζ ∈ vectorFieldsVanishing f.curve.specialSet)
    (h0 : ∀ v, ¬ IsPoint Γ m v → ∀ (e : atlas ℂ f.curve.carrier) z,
      e.1.symm z ∈ range (i v) → ζ e z = 0) :
    IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ where
  mem := hm
  mdifferentiable k := (hA.cover k).1
  isOpenEmbedding k := (hA.cover k).2.1
  disjoint k l hkl := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hkl (congrArg Prod.fst (Sum.inr_injective
      (hA.bijective.1 (a₁ := .inr (k, z)) (a₂ := .inr (l, w)) hw.symm)))
  preimage_subset k x hx := by
    have h1 : IsTorusField (fun _ : Unit => (j k x, j k x)) f.toFun t ζ :=
      ⟨hζ.mem_vectorFields, fun e z hz hzx => apply_eq_zero_of_mem hm e hz (by
        rwa [show e.1.symm z = j k x by simpa [branches] using hzx]), hζ.fieldDerivative_eq⟩
    have h2 := (h1.tensorMap (node' := fun _ : Unit => (x, x)) (hA.cover k).1 (hA.cover k).2.1
      f.mdifferentiable (by simp [branches])).eq_zero
    rw [hζ.tensorMap_cover (hA.cover k).1 (hA.cover k).2.1 f.mdifferentiable (Γ.degree_pos k).ne'
      (hA.cover k).2.2] at h2
    by_contra hne
    obtain ⟨hx0, hx1⟩ := not_or.1 hne
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx1
    have h3 := h2 ⟨chartZero, chartZero_mem_atlas⟩ w (by simp [chartZero_target])
      (by simp [branches])
    rw [sphereField_zero, zero_add, zero_mul, add_zero] at h3
    have hd : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
    exact hx0 (congrArg _ ((mul_eq_zero.1 h3).resolve_left (div_ne_zero ht hd)))
  tensorMap_eq k := hζ.tensorMap_cover (hA.cover k).1 (hA.cover k).2.1 f.mdifferentiable
    (Γ.degree_pos k).ne' (hA.cover k).2.2
  eq_zero e z hz := by
    obtain ⟨⟨v, x⟩ | ⟨k, x⟩, hx⟩ := hA.bijective.2 (e.1.symm z)
    · exact h0 v.1 v.2 e z ⟨x, hx⟩
    · exact absurd ⟨x, hx⟩ (hz k)

end GromovWitten.FixedMaps

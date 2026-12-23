/-
The infinitesimal automorphisms of the domain of a fixed map that the torus fixes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.MapDifferential
import Canon.Lemmas.GromovWitten.FixedMaps.TangentFibre
import Canon.Lemmas.GromovWitten.FixedMaps.TorusUnique

/-!
# The part of weight zero of the automorphisms and sections

Let `f` be a stable map from a curve `C` to the sphere that a torus fixes.  Its differential sends
the infinitesimal automorphisms of `C` to sections of the pull back of the tangent bundle `O(2)`.  On
the parts that the torus fixes it is bijective, as both consist of the turnings of the covers.  The
torus fixes no obstruction.  So the deformations of the map that the torus fixes are those of `C`.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.bijOn_mapDifferential`
* `GromovWitten.FixedMaps.IsAssembly.ker_obstructionAction`
-/

open Filter Function Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint
  StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The branches of the nodes are special points. -/
theorem branches_subset_specialSet {n : ℕ} (C : NodalCurve n) : branches C.node ⊆ C.specialSet := by
  rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
  exacts [.inl ⟨(k, false), rfl⟩, .inl ⟨(k, true), rfl⟩]

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
  {t : ℂ} {ζ : atlas ℂ f.curve.carrier → ℂ → ℂ}

/-- The torus moves the tangent lines of the sphere at `0` and `∞`. -/
theorem frameWeight_two_ne_zero (ht : t ≠ 0) (b : Bool) : frameWeight t t 2 b ≠ 0 := by
  rw [frameWeight]
  split_ifs
  · rw [show t - ((2 : ℤ) : ℂ) * t = -t by push_cast; ring]
    exact neg_ne_zero.2 ht
  · exact ht

namespace IsAssembly

/-- The image under the differential of `f` of a field `(a + b z + c z²) ∂/∂z` on a cover. -/
theorem mapDifferential_cover (hA : IsAssembly Γ m C f i j)
    (v : vectorFieldsVanishing f.curve.specialSet) {k : Fin e} {a b c : ℂ}
    (hv : tensorMap (-1) ((hA.cover k).2.1.toOpenPartialHomeomorph (j k)).symm v.1 =
      sphereField a b c) (z : ℂ) :
    (mapDifferential f.mdifferentiable (branches_subset_specialSet f.curve) v :
      Bool → f.curve.carrier → ℂ) false (j k z) =
        (a + b * z + c * z ^ 2) * ((Γ.degree k : ℕ) * z ^ ((Γ.degree k : ℕ) - 1)) := by
  have h0 : f.toFun (j k z) = ((z ^ (Γ.degree k : ℕ) : ℂ) : OnePoint ℂ) := (hA.cover k).2.2 z
  have h1 : f.toFun (j k z) ≠ framePole false := h0 ▸ OnePoint.coe_ne_infty _
  have h2 : (fun w : ℂ => ((tangentCoordinate false ∘ f.toFun) ∘ j k) w) =
      fun w => w ^ (Γ.degree k : ℕ) := funext fun w =>
    (congrArg chartZero ((hA.cover k).2.2 w)).trans (chartZero_coe _)
  refine (indicator_of_mem (s := {y | f.toFun y ≠ framePole false}) h1 _).trans
    ((fieldDerivative_tensorMap (hA.cover k).1 (hA.cover k).2.1 v.2.1
      (mdifferentiableAt_tangentCoordinate f.mdifferentiable h1)).symm.trans ?_)
  rw [hv, fieldDerivative_coe, sphereField_zero, h2, deriv_pow_field]

/-- **A stable map has no infinitesimal automorphisms.** -/
theorem injective_mapDifferential (hA : IsAssembly Γ m C f i j) :
    Injective (mapDifferential f.mdifferentiable (branches_subset_specialSet f.curve)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (funext₂ fun E z => ?_)
  obtain ⟨⟨v', x⟩ | ⟨k, x⟩, hx⟩ := hA.bijective.2 (E.1.symm z)
  · exact hA.apply_eq_zero_of_mem_range v.2 v'.2 E ⟨x, hx⟩
  · obtain ⟨ζ, -, hr⟩ := hA.exists_torusField 0
    obtain ⟨a, b, c, h1⟩ := exists_cover_field (hA.cover k).1 (hA.cover k).2.1 v.2.1
    have h2 (z : ℂ) (hz : z ≠ 0) : a + b * z + c * z ^ 2 = 0 := by
      have h3 := hA.mapDifferential_cover v h1 z
      rw [hv] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_right (mul_ne_zero
        (Nat.cast_ne_zero.2 (Γ.degree_pos k).ne') (pow_ne_zero _ hz))
    have h3 := h2 1 one_ne_zero
    have h4 := h2 (-1) (neg_ne_zero.2 one_ne_zero)
    have h5 := h2 2 two_ne_zero
    rw [show a = 0 by linear_combination h3 + h4 / 3 - h5 / 3,
      show b = 0 by linear_combination (h3 - h4) / 2,
      show c = 0 by linear_combination -h3 / 2 + h4 / 6 + h5 / 3,
      show sphereField 0 0 0 = (0 : ℂ) • sphereField 0 0 0 by rw [smul_sphereField, mul_zero]] at h1
    refine (hr.tensorMap_tensorMap (k := k) v.2.1 ⟨x, hx⟩).symm.trans ?_
    rw [h1, tensorMap_smul, zero_smul]
    rfl

/-- **The differential of `f` is bijective on the parts that the torus fixes.** -/
theorem bijOn_mapDifferential (hA : IsAssembly Γ m C f i j) (ht : t ≠ 0)
    (hζ : IsTorusField f.curve.node f.toFun t ζ)
    (hr : IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ) :
    BijOn (mapDifferential f.mdifferentiable (branches_subset_specialSet f.curve))
      (LinearMap.ker (fieldAction ⟨ζ, hr.mem⟩))
      (LinearMap.ker (sectionAction f.mdifferentiable hζ t 2)) := by
  have hS := branches_subset_specialSet f.curve
  have hd (k : Fin e) : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
  have hm {v : vectorFieldsVanishing f.curve.specialSet}
      (hv : v ∈ LinearMap.ker (fieldAction ⟨ζ, hr.mem⟩)) : mapDifferential f.mdifferentiable hS v ∈
        LinearMap.ker (sectionAction f.mdifferentiable hζ t 2) := by
    rw [LinearMap.mem_ker, sectionAction_mapDifferential f.mdifferentiable hζ hS hr.mem,
      LinearMap.mem_ker.1 hv, map_zero]
  refine ⟨fun v hv => hm hv, hA.injective_mapDifferential.injOn, fun σ hσ => ?_⟩
  have h0 {τ : lineSections f.curve.node f.toFun 2}
      (hτ : τ ∈ LinearMap.ker (sectionAction f.mdifferentiable hζ t 2)) :
      (∀ w, hA.sectionValue 2 w τ = 0) ∧
        ∀ k r, r ≠ (Γ.degree k : ℕ) → (hA.sectionPolynomial 2 k τ).coeff r = 0 := by
    refine ⟨fun w => ?_, fun k r hr => ?_⟩
    · have h := hA.sectionValue_sectionAction hζ t τ w
      rw [LinearMap.mem_ker.1 hτ, map_zero, eq_comm, mul_eq_zero] at h
      exact h.resolve_left (frameWeight_two_ne_zero ht _)
    · have h := hA.coeff_sectionPolynomial_sectionAction hζ t τ k r
      rw [LinearMap.mem_ker.1 hτ, map_zero, Polynomial.coeff_zero, eq_comm, mul_eq_zero] at h
      refine h.resolve_left fun h => hr ?_
      have h1 : t * ((Γ.degree k : ℕ) - r) = 0 := by
        rw [← mul_zero ((Γ.degree k : ℕ) : ℂ), ← h]
        field_simp [hd k]
      exact_mod_cast (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left ht)).symm
  obtain ⟨ξ, hξ⟩ := exists_isRotation hr.mdifferentiable hr.isOpenEmbedding hr.disjoint
    hr.preimage_subset fun k => (hA.sectionPolynomial 2 k σ).coeff (Γ.degree k) / (Γ.degree k : ℕ)
  have hv : ⟨ξ, hξ.mem⟩ ∈ LinearMap.ker (fieldAction ⟨ζ, hr.mem⟩) := hr.fieldAction_eq_zero
    fun s => (hr.endValue_eq (v := ⟨ξ, hξ.mem⟩) (hξ.tensorMap_eq s.1) s.2).trans (by simp)
  refine ⟨⟨ξ, hξ.mem⟩, hv, sub_eq_zero.1 (hA.eq_zero_of_section (fun w => ?_) fun k => ?_)⟩
  · rw [map_sub, (h0 (hm hv)).1, (h0 hσ).1, sub_zero]
  · refine Polynomial.ext fun r => ?_
    rw [map_sub, Polynomial.coeff_sub, Polynomial.coeff_zero, sub_eq_zero]
    by_cases hr' : r = (Γ.degree k : ℕ)
    · have h1 : hA.sectionPolynomial 2 k (mapDifferential f.mdifferentiable hS ⟨ξ, hξ.mem⟩) =
          .C ((hA.sectionPolynomial 2 k σ).coeff (Γ.degree k)) * .X ^ (Γ.degree k : ℕ) := by
        refine Polynomial.funext fun z => ?_
        rw [hA.eval_sectionPolynomial, hA.mapDifferential_cover ⟨ξ, hξ.mem⟩ (hξ.tensorMap_eq k)]
        have h2 : z * z ^ ((Γ.degree k : ℕ) - 1) = z ^ (Γ.degree k : ℕ) :=
          mul_pow_sub_one (Γ.degree_pos k).ne' z
        have h3 := div_mul_cancel₀ ((hA.sectionPolynomial 2 k σ).coeff (Γ.degree k)) (hd k)
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← h2]
        linear_combination z * z ^ ((Γ.degree k : ℕ) - 1) * h3
      rw [h1, hr', Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · rw [(h0 (hm hv)).2 k r hr', (h0 hσ).2 k r hr']

/-- **The torus fixes no obstruction**: the part of weight `0` of the space `H¹(C, f^*O(2))` is
zero. -/
theorem ker_obstructionAction {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
    {i : ∀ v, (C v).carrier → f.curve.carrier} (hA : IsAssembly Γ m C f i j) (ht : t ≠ 0)
    (hζ : IsTorusField f.curve.node f.toFun t ζ)
    (hr : IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ) :
    LinearMap.ker (obstructionAction f.mdifferentiable f.toFun_node hζ t 2) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ => (hA.tangentEquiv t).injective (Eq.trans
    (funext fun x => ?_) (map_zero _).symm)
  have h := congrFun (hA.tangentEquiv_obstructionAction hζ hr.eq_zero φ) x
  rw [LinearMap.mem_ker.1 hφ, map_zero] at h
  refine (smul_eq_zero.1 h.symm).resolve_left (frameWeight_two_ne_zero ht _)

end IsAssembly

end GromovWitten.FixedMaps

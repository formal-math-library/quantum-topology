/-
The differential of an invariant disc on the infinitesimal automorphisms of its domain.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DiscFields

/-!
# The differential of an invariant disc

The differential of the disc `f(t) = (t^(Qμ), t^(Pμ), 0)` carries the infinitesimal automorphisms of
its domain to infinitesimal deformations of `f`.  The circle respects this.  The parts that it fixes
correspond to each other, as they are the rotations of the disc.

## Main definition

* `GromovWitten.FixedMaps.discDifferential`

## Main results

* `GromovWitten.FixedMaps.discDifferential_rotation`
* `GromovWitten.FixedMaps.bijOn_discDifferential`
-/

noncomputable section

namespace GromovWitten.FixedMaps

open Complex ComplexConjugate Metric FurtherNotions.TorusKnotBrane TorusKnotBrane

variable (P Q μ : ℕ)

/-- The invariant disc is holomorphic. -/
theorem hasDerivAt_discMap (t : ℂ) : HasDerivAt (discMap P Q μ)
    ![(Q * μ : ℕ) * t ^ (Q * μ - 1), (P * μ : ℕ) * t ^ (P * μ - 1), 0] t :=
  hasDerivAt_pi.2 (Fin.forall_fin_succ.2 ⟨hasDerivAt_pow _ _, Fin.forall_fin_two.2
    ⟨hasDerivAt_pow _ _, hasDerivAt_const _ _⟩⟩)

theorem differentiable_deriv_discMap : Differentiable ℂ (deriv (discMap P Q μ)) := fun t =>
  ((Differentiable.differentiableOn fun t => (hasDerivAt_discMap P Q μ t).differentiableAt).deriv
    isOpen_univ t trivial).differentiableAt Filter.univ_mem

/-- The differential of the disc on the vector fields over the punctured disc. -/
def fieldDifferential : puncturedFields →ₗ[ℝ] puncturedSections where
  toFun v := ⟨fun t => v.1 t • deriv (discMap P Q μ) t,
    v.2.1.smul (differentiable_deriv_discMap P Q μ).differentiableOn, fun t ht =>
      (congrArg (· • deriv (discMap P Q μ) t) (v.2.2 t ht)).trans (zero_smul _ _)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => add_smul _ _ _)
  map_smul' a _ := Subtype.ext (funext fun _ => smul_assoc a _ _)

/-- The circle turns the velocities of the disc. -/
theorem deriv_discMap_apply (c : Circle) (t : ℂ) (i : Fin 3) : (c : ℂ) ^ discWeight P Q μ i *
    deriv (discMap P Q μ) ((c⁻¹ : Circle) * t) i = c * deriv (discMap P Q μ) t i := by
  have h1 : (c : ℂ) ≠ 0 := c.coe_ne_zero
  have h2 (n : ℕ) : (c : ℂ) ^ n * (n * ((c⁻¹ : Circle) * t) ^ (n - 1)) = c * (n * t ^ (n - 1)) := by
    obtain _ | n := n
    · simp
    · rw [Nat.add_sub_cancel, mul_pow, Circle.coe_inv, inv_pow, pow_succ]
      field_simp
  rw [(hasDerivAt_discMap _ _ _ _).deriv, (hasDerivAt_discMap _ _ _ _).deriv]
  fin_cases i
  · exact (congrArg (· * _) (by simp [discWeight, ← zpow_natCast])).trans (h2 (Q * μ))
  · exact (congrArg (· * _) (by simp [discWeight, ← zpow_natCast])).trans (h2 (P * μ))
  · simp

theorem fieldDifferential_rotation (c : Circle) (v : puncturedFields) :
    fieldDifferential P Q μ (fieldRotation c v) =
      sectionRotation P Q μ c (fieldDifferential P Q μ v) := by
  refine Subtype.ext (funext₂ fun t i => Eq.trans ?_ (rotation_pow_apply P Q μ c _ i).symm)
  refine Eq.trans ?_ (mul_left_comm (v.1 ((c⁻¹ : Circle) * t)) _ _)
  rw [deriv_discMap_apply]
  exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

variable {P Q μ}

theorem fieldDifferential_mem {special : Prop} (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ)
    {v : puncturedFields} (hv : v ∈ (interiorFields special ⊓ boundaryFields).toSubmodule) :
    fieldDifferential P Q μ v ∈
      (interiorSections P Q μ ⊓ boundarySections P Q ε μ).toSubmodule := by
  obtain ⟨⟨F, hF, hv, -⟩, G, hG, hv', h⟩ := hv
  have h1 := differentiable_deriv_discMap P Q μ
  refine ⟨⟨_, hF.smul h1.differentiableOn, fun t ht => congrArg (· • _) (hv ht)⟩,
    _, hG.smul h1.continuous.continuousOn, fun t ht => congrArg (· • _) (hv' ht), fun z => ?_⟩
  obtain ⟨r, hr⟩ := h z
  obtain ⟨κ₀, -, κ₁, -, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  have h2 : ![r * I * (Q * μ : ℕ), r * I * (P * μ : ℕ), 0] ∈ braneTangent P Q ε ![1, 1, 0] :=
    (hT _).2 ⟨by simp, by simp, by simp; ring⟩
  have h3 (n : ℕ) : G z * (n * (z : ℂ) ^ (n - 1)) = (z : ℂ) ^ (n : ℤ) * (r * I * n) := by
    rw [hr, zpow_natCast]
    obtain _ | n := n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      ring
  convert mem_braneTangent_discMap h2 using 1
  funext i
  refine (congrArg (fun w : Fin 3 → ℂ => G z * w i) (hasDerivAt_discMap P Q μ z).deriv).trans ?_
  fin_cases i
  exacts [h3 (Q * μ), h3 (P * μ), (mul_zero _).trans (mul_zero _).symm]

variable (μ) in
/-- The **differential of an invariant disc**, from the infinitesimal automorphisms of its domain to
its infinitesimal deformations. -/
def discDifferential (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) (special : Prop) :
    domainH0 special →ₗ[ℝ] discH0 P Q ε μ :=
  (fieldDifferential P Q μ).restrict fun _ => fieldDifferential_mem hP hQ ε

variable (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) {special : Prop}

/-- The circle respects the differential. -/
theorem discDifferential_rotation (c : Circle) (v : domainH0 special) :
    discDifferential μ hP hQ ε special ((domainH0 special).ρ c v) =
      (discH0 P Q ε μ).ρ c (discDifferential μ hP hQ ε special v) :=
  Subtype.ext (fieldDifferential_rotation P Q μ c v.1)

/-- The differential is injective, as the disc is not constant. -/
theorem discDifferential_injective (hμ : 0 < μ) :
    Function.Injective (discDifferential μ hP hQ ε special) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (Subtype.ext (funext fun t => ?_))
  by_cases ht : t ∈ puncturedDisc
  · have h1 : v.1.1 t * deriv (discMap P Q μ) t 0 = 0 :=
      congrFun (congrFun (congrArg (fun w : discH0 P Q ε μ => w.1.1) hv) t) 0
    refine (mul_eq_zero.1 h1).resolve_right ?_
    rw [(hasDerivAt_discMap _ _ _ _).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_pos hQ hμ).ne') (pow_ne_zero _ ht.2)
  · exact v.1.2.2 t ht

/-- **The deformations of the disc that the circle fixes** come from the infinitesimal automorphisms
of its domain that the circle fixes. -/
theorem bijOn_discDifferential (hμ : 0 < μ) : Set.BijOn (discDifferential μ hP hQ ε special)
    (weightPart (domainH0 special).ρ 0) (weightPart (discH0 P Q ε μ).ρ 0) := by
  classical
  set f := discDifferential μ hP hQ ε special
  have h1 : Function.Injective f := discDifferential_injective hP hQ ε hμ
  have h2 : ∀ v ∈ weightPart (domainH0 special).ρ 0, f v ∈ weightPart (discH0 P Q ε μ).ρ 0 :=
    fun v hv c => by
      rw [← discDifferential_rotation, ← discDifferential_rotation, ← map_add, hv c, map_smul]
  have h3 := finrank_weightPart_domainH0 special 0
  have h4 := FurtherNotions.TorusKnotBrane.finrank_weightPart_zero_discH0 hP hQ hμ ε
  have := Module.finite_of_finrank_eq_succ h3
  have := Module.finite_of_finrank_eq_succ h4
  have h5 : Function.Injective (f.restrict h2) := fun v w h =>
    Subtype.ext (h1 (congrArg Subtype.val h))
  refine ⟨h2, h1.injOn, fun w hw => ?_⟩
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h3.trans h4.symm)).1
    h5 ⟨w, hw⟩
  exact ⟨v.1, v.2, congrArg Subtype.val hv⟩

end GromovWitten.FixedMaps

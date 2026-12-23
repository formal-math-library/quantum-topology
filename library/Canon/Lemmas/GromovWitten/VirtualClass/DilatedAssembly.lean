/-
The multiplicative group fixes the maps that are put together along a graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GluingMap
import Canon.Lemmas.GromovWitten.VirtualClass.Moebius

/-!
# The multiplicative group fixes the assembled maps

A stable map put together along a graph, from curves on which it is constant and from the covers
`z ↦ z ^ d`, is fixed not only by the circle but by all maps `z ↦ t z` of the sphere.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.dilation_smul_toModuli`
* `GromovWitten.FixedMaps.smul_glueMap`
-/

open Function Set Topology GromovWitten.TorusKnotBrane StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}

/-- The maps `z ↦ t z` fix the end points. -/
theorem dilation_smul_endPoint (t : ℂˣ) (s : Bool) : dilation t • endPoint s = endPoint s := by
  cases s
  · exact (dilation_smul_coe t 0).trans (by rw [mul_zero]; rfl)
  · exact dilation_smul_infty t

/-- **The map `z ↦ t z` of the sphere** moves an assembled map to one with the same parts. -/
theorem IsAssembly.dilation_smul (hA : IsAssembly Γ m C f i j) {t : ℂˣ} {r : Fin e → ℂˣ}
    (hr : ∀ k, r k ^ (Γ.degree k : ℕ) = t⁻¹) :
    IsAssembly Γ m C (dilation t • f) i fun k z => j k (dilation (r k) • z) := by
  have : ContinuousConstSMul (GL (Fin 2) ℂ) (OnePoint ℂ) := ⟨OnePoint.continuous_gl_smul⟩
  refine ⟨hA.length_slots, fun v hv => ?_, fun k => ?_, ?_, fun z => ?_, hA.mark_curve,
    fun y s hy hs => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hA.curve v hv
    refine ⟨h₁, h₂, fun x => ?_⟩
    rw [StableMap.gl_smul_toFun, h₃, dilation_smul_endPoint]
  · obtain ⟨h₁, h₂, h₃⟩ := hA.cover k
    refine ⟨h₁.comp (mdifferentiable_smul _),
      h₂.comp (Homeomorph.smul (dilation (r k))).isOpenEmbedding, fun z => ?_⟩
    rw [StableMap.gl_smul_toFun, h₃]
    have hc : (t : ℂ) * (r k : ℂ) ^ (Γ.degree k : ℕ) = 1 := by
      rw [← Units.val_pow_eq_pow_val, hr, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    induction z using OnePoint.rec with
    | infty => simp
    | coe z => simp [mul_pow, ← mul_assoc, hc]
  · refine (congrArg Bijective (funext ?_)).mp (hA.bijective.comp (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.refl (Fin e)).prodShear fun k => MulAction.toPerm (dilation (r k)))).bijective)
    rintro (p | p) <;> rfl
  · refine (hA.mem_nodePairs z).trans ?_
    simp only [dilation_smul_endPoint]
    exact Iff.rfl
  · exact (hA.mark_cover y s hy hs).trans (by rw [dilation_smul_endPoint])

/-- **The multiplicative group fixes an assembled map.** -/
theorem IsAssembly.dilation_smul_toModuli (hA : IsAssembly Γ m C f i j) (t : ℂˣ) :
    dilation t • f.toModuli = f.toModuli := by
  have hroot (k) : ∃ r : ℂˣ, r ^ (Γ.degree k : ℕ) = t⁻¹ := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((t⁻¹ : ℂˣ) : ℂ) (Γ.degree_pos k)
    have hz0 : z ≠ 0 := fun h => (t⁻¹).ne_zero (by rw [← hz, h, zero_pow (Γ.degree_pos k).ne'])
    exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩
  choose r hr using hroot
  obtain ⟨H, hH, -⟩ := (hA.dilation_smul hr).exists_isIso hA (φ := fun v => id) fun v _ =>
    ⟨biholRefl _, isNodalIso_refl _, rfl⟩
  exact StableMap.toModuli_eq_iff.2 ⟨H, hH⟩

/-- The multiplicative group fixes the maps that are glued along a graph. -/
theorem smul_glueMap (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)
    (t : Unit → ℂˣ) (x : ∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ m v)) :
    t • (glueMap hpt x : StableMap.Moduli g (h + n) d) = glueMap hpt x :=
  (exists_isAssembly (N := numPoints Γ m) (fun _ hv => (if_neg hv).symm) hpt
    fun v => (x v).out).choose_spec.choose_spec.choose_spec.dilation_smul_toModuli (t ())

end GromovWitten.FixedMaps

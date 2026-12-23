/-
The torus on the differentials on the spheres of a graph of maps is diagonalisable.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CoverPoles
import Canon.Lemmas.GromovWitten.ToricMaps.SphereFormAction
import Canon.Lemmas.GromovWitten.ToricSpace.LineForms
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Weights of the torus on the differentials on spheres

A stable map to a toric threefold that the torus fixes is given along a graph.  On the sphere of an
edge it is a cover `z ↦ z ^ d` of an invariant curve, and the pulled back cotangent bundle is the
sum of three line bundles.  So a differential with values in this bundle and with simple poles at
`0` and `∞` is given by three polynomials in `z`, times `dz / z`.  The torus multiplies the
monomials by its weights.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.iSup_eigenspace_sphereFormAction`: the differentials on
  the spheres are sums of eigenvectors of the torus.
* `GromovWitten.ToricTriangulation.MapGraph.iSup_eigenspace_coverFormAction`: so are those whose
  residues at every vertex add up to zero.
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint RiemannSurface
open scoped Manifold OnePoint Polynomial

noncomputable section

/-- An operator that multiplies the coordinates of the vectors by scalars is diagonalisable. -/
theorem Module.End.iSup_eigenspace_eq_top_of_coordinates {K V ι : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {a : End K V} {ρ : V →ₗ[K] ι → K}
    (hρ : Function.Injective ρ) {w : ι → K} (h : ∀ v i, ρ (a v) i = w i * ρ v i) :
    ⨆ c, a.eigenspace c = ⊤ := by
  rw [eq_top_iff, ← iSup_maxGenEigenspace_eq_top a]
  refine iSup_mono fun c v hv => mem_eigenspace_iff.2 (hρ (funext fun i => ?_))
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace ..).1 hv
  have h1 (k : ℕ) : ρ (((a - c • 1) ^ k) v) i = (w i - c) ^ k * ρ v i := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', h, ih, sub_mul, mul_assoc]
  have h2 := h1 k
  rw [hk, map_zero, Pi.zero_apply, zero_eq_mul] at h2
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul]
  obtain h2 | h2 := h2
  · rw [sub_eq_zero.1 (eq_zero_of_pow_eq_zero h2)]
  · rw [h2, mul_zero, mul_zero]

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.ToricTriangulation.MapGraph

open FixedMaps

variable {X : ToricTriangulation} {V E : Type} {n : ℕ} (L : X.MapGraph V E n) (u : Fin 3 → ℂ)

/-- The differentials on the sphere of an edge have **coordinates** that the torus multiplies by its
weights: the coefficients of the polynomials. -/
theorem exists_formCoordinates (k : E) : ∃ (ι : Type) (_ : Finite ι)
    (ρ : L.sphereForms k →ₗ[ℂ] ι → ℂ) (w : ι → ℂ), Injective ρ ∧
      ∀ θ i, ρ (L.sphereFormAction u k θ) i = w i * ρ θ i := by
  set e := L.side k
  set e₀ : atlas ℂ (OnePoint ℂ) := ⟨chartZero, chartZero_mem_atlas⟩
  have hl (θ : L.sphereForms k) (s : Fin 3) (z : ℂ) :
      e.lineParts θ.1 s false e₀ z = θ.1 e.source.1 (e.tangentAxis false s) e₀ z := by
    simp [InteriorSide.lineParts, InteriorSide.tangentSign, sideEnd]
  have h1 (θ : L.sphereForms k) (s : Fin 3) : ∃ p : ℂ[X],
      (∀ z : ℂ, z ≠ 0 → θ.1 e.source.1 (e.tangentAxis false s) e₀ z = p.eval z / z) ∧
        ∀ m : ℕ, -e.tangentDegree s * L.degree k < m → p.coeff m = 0 := by
    obtain ⟨a, ha⟩ := (e.mem_tangentPoleForms_iff.1 θ.2).1 s
    obtain ⟨p, hp, hc, -⟩ := ha.exists_polynomial (L.degree_pos k).ne'
    exact ⟨p, fun z hz => (hl θ s z).symm.trans (hp z hz), hc⟩
  choose p hp hc using h1
  have hu {p q : ℂ[X]} (h : ∀ z : ℂ, z ≠ 0 → p.eval z / z = q.eval z / z) : p = q :=
    p.eq_of_infinite_eval_eq q ((finite_singleton 0).infinite_compl.mono fun z hz =>
      (div_left_inj' hz).1 (h z hz))
  refine ⟨Σ s, Fin ((-e.tangentDegree s * L.degree k).toNat + 1), inferInstance,
    { toFun := fun θ i => (p θ i.1).coeff i.2
      map_add' := fun θ η => funext fun i => ?_
      map_smul' := fun c θ => funext fun i => ?_ },
    fun i => -(L.weight u (L.ends k false) (L.axis k false + i.1) + i.2 * L.speed u k),
    (injective_iff_map_eq_zero _).2 fun θ hθ => Subtype.ext (funext₂ fun σ i => ?_),
    fun θ ⟨s, m⟩ => ?_⟩
  · have h1 : p (θ + η) i.1 = p θ i.1 + p η i.1 := hu fun z hz => by
      rw [Polynomial.eval_add, add_div, ← hp _ _ z hz, ← hp _ _ z hz, ← hp _ _ z hz]
      rfl
    exact h1 ▸ Polynomial.coeff_add ..
  · have h1 : p (c • θ) i.1 = c • p θ i.1 := hu fun z hz => by
      rw [Polynomial.eval_smul, smul_eq_mul, mul_div_assoc, ← hp _ _ z hz, ← hp _ _ z hz]
      rfl
    exact h1 ▸ Polynomial.coeff_smul ..
  · have h1 := e.mem_tangentPoleForms_iff.1 θ.2
    obtain hσ | ⟨b, s, rfl, rfl⟩ := e.frame_cases σ i
    · exact congrFun (h1.2 σ hσ) i
    obtain ⟨a, ha⟩ := h1.1 s
    have h2 : p θ s = 0 := Polynomial.ext fun m => by
      by_cases hm : m < (-e.tangentDegree s * L.degree k).toNat + 1
      · exact congrFun hθ ⟨s, m, hm⟩
      · exact hc θ s m (by omega)
    rw [e.apply_sideEnd θ.1, ha.eq_zero fun z hz => by
      rw [hl, hp θ s z hz, h2, Polynomial.eval_zero, zero_div]]
    exact smul_zero _
  · have h1 : p (L.sphereFormAction u k θ) s =
        -(L.weight u (L.ends k false) (L.axis k false + s) • p θ s +
          L.speed u k • (Polynomial.X * Polynomial.derivative (p θ s))) := hu fun z hz => by
      have h2 : θ.1 e.source.1 (e.tangentAxis false s) e₀ =ᶠ[𝓝 z] fun w => (p θ s).eval w / w :=
        (eventually_ne_nhds hz).mono (hp θ s)
      have h3 := h2.deriv_eq.trans (((p θ s).hasDerivAt z).fun_div (hasDerivAt_id' z) hz).deriv
      have h4 := tangentPoleAction_apply (toFinite _) (mdifferentiable_coverMap k)
        (isTorusField_coverMap u k)
        (fun e _ => apply_eq_zero_of_mem (sphereField_mem_vectorFieldsVanishing _) e) θ
        (σ := e.source.1) (e.tangentAxis false s) (e := e₀) (z := z)
        ⟨chartZero_target.symm ▸ mem_univ z, e.line_mem_source_iff.2 (OnePoint.coe_ne_infty _),
          fun h => h.elim (fun h => hz (OnePoint.coe_injective h)) (OnePoint.coe_ne_infty z)⟩
      have h5 : sphereField 0 (L.speed u k) 0 e₀ = fun z => L.speed u k * z :=
        funext fun z => (sphereField_zero ..).trans (by ring)
      have h6 (i s : Fin 3) : i + 2 + s + 1 = i + s := by decide +revert
      rw [← hp _ s z hz]
      refine h4.trans ?_
      rw [lieDerivative, h3, h5, deriv_const_mul_field, deriv_id'', h2.self_of_nhds,
        show X.torusWeight u e.source.1 (e.tangentAxis false s + 1) =
          L.weight u (L.ends k false) (L.axis k false + s) from congrArg _ (h6 _ _)]
      simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_smul,
        Polynomial.eval_mul, Polynomial.eval_X, smul_eq_mul]
      field_simp
      ring
    have h2 (m : ℕ) :
        (Polynomial.X * Polynomial.derivative (p θ s)).coeff m = m * (p θ s).coeff m := by
      cases m with
      | zero => simp
      | succ m => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm, Nat.cast_succ]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, h1, Polynomial.coeff_neg, Polynomial.coeff_add,
      Polynomial.coeff_smul, h2, smul_eq_mul]
    ring

instance (k : E) : FiniteDimensional ℂ (L.sphereForms k) :=
  have ⟨_, _, _, _, h, _⟩ := L.exists_formCoordinates 0 k
  Module.Finite.of_injective _ h

/-- **The torus on the differentials on the spheres** is diagonalisable. -/
theorem iSup_eigenspace_sphereFormAction [Finite E] :
    ⨆ c, Module.End.eigenspace (M := ∀ k, L.sphereForms k)
      (.pi fun k => L.sphereFormAction u k ∘ₗ .proj k) c = ⊤ := by
  choose ι _ ρ w hρ hw using L.exists_formCoordinates u
  exact Module.End.iSup_eigenspace_eq_top_of_coordinates
    (ρ := LinearMap.pi fun i : Σ k, ι k => LinearMap.proj (φ := fun _ => ℂ) i.2 ∘ₗ ρ i.1 ∘ₗ
      LinearMap.proj (φ := fun k => L.sphereForms k) i.1)
    (w := fun i => w i.1 i.2) (fun η η' h => funext fun k => hρ k (funext fun i =>
      congrFun h ⟨k, i⟩)) fun η i => hw ..

/-- The torus on those whose residues at every vertex add up to zero is diagonalisable. -/
theorem iSup_eigenspace_coverFormAction [Fintype E] [DecidableEq V] :
    ⨆ c, Module.End.eigenspace (M := L.coverForms) (L.coverFormAction u) c = ⊤ :=
  Module.End.genEigenspace_restrict_eq_top _ (L.iSup_eigenspace_sphereFormAction u)

end GromovWitten.ToricTriangulation.MapGraph

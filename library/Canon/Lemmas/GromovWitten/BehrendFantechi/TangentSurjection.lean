/-
A bundle on the space of stable maps to the line that maps onto the obstructions.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CoverCohomology
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionAction

/-!
# A bundle that maps onto the obstructions

The cubes of the two homogeneous coordinates of the line have no common zero.  So they map the sum
`O(-1) ⊕ O(-1)` onto the tangent bundle `T = O(2)`.  For a stable map `f` from a curve `C` to the
line they map `H¹(C, f^*(O(-1) ⊕ O(-1)))` onto `H¹(C, f^*T)`, and so onto the obstructions of `f`.

## Main definitions

* `GromovWitten.FixedMaps.monomialForms`: the product with a monomial.
* `GromovWitten.FixedMaps.StableMap.TangentObstruction`: the space `H¹(C, f^*T)`.
* `GromovWitten.FixedMaps.StableMap.toTangentObstruction`: the map to this space.

## Main results

* `GromovWitten.FixedMaps.StableMap.surjective_toTangentObstruction`: it is onto.
* `GromovWitten.FixedMaps.StableMap.toTangentObstruction_pullForms`: it is natural.
* `GromovWitten.FixedMaps.StableMap.toTangentObstruction_dilateVector`: it is equivariant.
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

section Product

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l l' : ℤ} {j k : ℕ}

theorem monomialForms_mem (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hn : ∀ i, φ (node i).1 = φ (node i).2) (hl : l + (j + k) = l')
    {θ : Bool → atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ lineForms node φ l) :
    (fun b e z => monomialSection j k b (φ (e.1.symm z)) * θ b e z) ∈ lineForms node φ l' := by
  have hs {b y} (hb : φ y ≠ framePole b) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => monomialSection j k b (φ y)) y :=
    (mdifferentiableAt_monomialSection j k hb).comp y (hφ y)
  have hr {b x r} (hb : φ x ≠ framePole b) (h : HasSimpleResidue (θ b) x r) :
      HasSimpleResidue (fun e z => monomialSection j k b (φ (e.1.symm z)) * θ b e z) x
        (monomialSection j k b (φ x) * r) := by
    have h1 := (hs hb).continuousAt.tendsto.comp
      ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds)
    exact (h1.mul h).congr fun z => mul_left_comm _ _ _
  refine ⟨fun b e e' => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩, fun e z hz c hc h => ?_,
    fun b i hb => ?_⟩
  · have h1 : AnalyticAt ℂ ((fun y => monomialSection j k b (φ y)) ∘ e.1.symm) z :=
      analyticAt_comp_symm e hz.1 ((eventually_ne_framePole hφ.continuous fun h =>
        hz.2 (.inr h)).mono fun y hy => hs hy)
    exact h1.differentiableAt.differentiableWithinAt.mul ((hθ.1 b e e').1 z hz)
  · exact mul_eq_zero_of_right _ ((hθ.1 b e e').2.1 hz)
  · beta_reduce
    rw [(hθ.1 b e e').2.2 z hz, symm_transition e e' hz, mul_assoc]
  · beta_reduce
    have h1 : (c : OnePoint ℂ) ≠ framePole true := fun h => hc (OnePoint.coe_injective h)
    rw [h, monomialSection_coe, monomialSection_apply j k h1, if_pos rfl, chartInfty_apply,
      sphereInv_coe_of_ne hc, chartZero_coe, hθ.2.1 e z hz c hc h, ← hl, zpow_add₀ hc, zpow_add₀ hc,
      zpow_natCast, zpow_natCast, inv_pow]
    have := pow_ne_zero k hc
    field_simp
  · obtain ⟨r, h1, h2⟩ := hθ.2.2 b i hb
    refine ⟨_, hr hb h1, ?_⟩
    have h3 := hr (hn i ▸ hb) h2
    rwa [← hn i, mul_neg] at h3

/-- The **product with the section `X ^ j * Y ^ k`** of `O(j + k)`, for the homogeneous coordinates
`X` and `Y` of the line: it takes differentials with values in `φ^* O(l)` to such with values in
`φ^* O(l + j + k)`. -/
def monomialForms (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hn : ∀ i, φ (node i).1 = φ (node i).2)
    (hl : l + (j + k) = l') : lineForms node φ l →ₗ[ℂ] lineForms node φ l' where
  toFun θ := ⟨_, monomialForms_mem hφ hn hl θ.2⟩
  map_add' _ _ := Subtype.ext (funext₃ fun _ _ _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext₃ fun _ _ _ => mul_left_comm _ _ _)

/-- The coefficients of a monomial after the dilation `z ↦ t z`. -/
theorem monomialSection_dilation_smul (j k : ℕ) (t : ℂˣ) (b : Bool) (q : OnePoint ℂ) :
    monomialSection j k b (dilation t • q) =
      ((t ^ (if b then -k else j : ℤ) : ℂˣ) : ℂ) * monomialSection j k b q := by
  by_cases hq : q = framePole b
  · have h {x} (hx : x = framePole b) : monomialSection j k b x = 0 :=
      indicator_of_notMem (s := {x | x ≠ framePole b}) (not_not.2 hx) _
    rw [h hq, h (dilation_smul_eq_framePole_iff.2 hq), mul_zero]
  rw [monomialSection_apply j k hq,
    monomialSection_apply j k (mt dilation_smul_eq_framePole_iff.1 hq)]
  cases b
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
    simp [mul_pow]
  · have h : chartInfty (dilation t • q) = (t : ℂ)⁻¹ * chartInfty q := by
      induction q using OnePoint.rec with
      | infty => simp [chartInfty_apply]
      | coe z =>
        have hz : z ≠ 0 := fun h => hq (congrArg _ h)
        rw [dilation_smul_coe, chartInfty_apply, chartInfty_apply, sphereInv_coe_of_ne hz,
          sphereInv_coe_of_ne (mul_ne_zero t.ne_zero hz), chartZero_coe, chartZero_coe, mul_inv]
    simp [h, mul_pow]

end Product

namespace StableMap

variable {g n d : ℕ} (f : StableMap g n d)

/-- The space **`H¹(C, f^*T)`** for the tangent bundle `T = O(2)` of the line: by Serre duality the
dual of the space of the regular differentials with values in `f^* O(-2)`. -/
abbrev TangentObstruction : Type :=
  Dual ℂ (lineForms f.curve.node f.toFun (-2))

/-- The products with the cubes `X ^ 3` and `Y ^ 3` of the homogeneous coordinates of the line. -/
def cubeForms (i : Fin 2) :
    lineForms f.curve.node f.toFun (-2) →ₗ[ℂ] lineForms f.curve.node f.toFun 1 :=
  monomialForms f.mdifferentiable f.toFun_node (j := ![3, 0] i) (k := ![0, 3] i) (by
    fin_cases i <;> rfl)

/-- The map of `H¹(C, f^*(O(-1) ⊕ O(-1)))` to `H¹(C, f^*T)` by the cubes of the homogeneous
coordinates of the line. -/
def toTangentObstruction : (Fin 2 → f.Obstruction) →ₗ[ℂ] f.TangentObstruction :=
  ∑ i, (f.cubeForms i).dualMap ∘ₗ LinearMap.proj i

theorem toTangentObstruction_apply (v : Fin 2 → f.Obstruction)
    (θ : lineForms f.curve.node f.toFun (-2)) :
    f.toTangentObstruction v θ = ∑ i, v i (f.cubeForms i θ) := by
  simp [toTangentObstruction]

/-- **The space `H¹(C, f^*(O(-1) ⊕ O(-1)))` maps onto `H¹(C, f^*T)`** for every stable map `f`, as
the cubes of the homogeneous coordinates have no common zero. -/
theorem surjective_toTangentObstruction : Function.Surjective f.toTangentObstruction := by
  have h : Function.Injective (LinearMap.pi f.cubeForms) := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun θ hθ => Subtype.ext ?_)
    funext b e z
    by_cases hz : f.toFun (e.1.symm z) = framePole b
    · exact (θ.2.1 b e e).2.1 fun h => h.2 (.inr hz)
    · have h1 := congrFun₃ (congrArg Subtype.val (congrFun hθ (if b then 0 else 1))) b e z
      refine Eq.trans ?_ h1
      change θ.1 b e z = monomialSection _ _ b (f.toFun (e.1.symm z)) * θ.1 b e z
      rw [monomialSection_apply _ _ hz]
      cases b <;> simp
  intro v
  obtain ⟨w, rfl⟩ := LinearMap.dualMap_surjective_of_injective h v
  refine ⟨fun i => w ∘ₗ LinearMap.single ℂ (fun _ => lineForms f.curve.node f.toFun 1) i,
    LinearMap.ext fun θ => ?_⟩
  rw [toTangentObstruction_apply, LinearMap.dualMap_apply]
  exact (map_sum w _ _).symm.trans (congrArg w (Finset.univ_sum_single _))

/-- **The map is natural**: it respects the isomorphisms `H` of stable maps. -/
theorem toTangentObstruction_pullForms {f f' : StableMap g n d}
    {H : Biholomorph f.curve.carrier f'.curve.carrier} (hH : f.IsIso f' H)
    (v : Fin 2 → f.Obstruction) :
    f'.toTangentObstruction (fun i => v i ∘ₗ hH.pullForms 1) =
      f.toTangentObstruction v ∘ₗ hH.pullForms (-2) := by
  refine LinearMap.ext fun θ => ?_
  rw [LinearMap.comp_apply, toTangentObstruction_apply, toTangentObstruction_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (v i) (Subtype.ext (funext₃ fun b e z => ?_))
  refine (pullForm_congr (θ' := monomialSection (![3, 0] i) (![0, 3] i) b (f.toFun (e.1.symm z)) •
    θ.1 b) fun e' he' => ?_).trans (congrFun₂ (map_smul (pullForm H.toEquiv) _ (θ.1 b)) e z)
  refine congrArg (monomialSection _ _ b · * _) ?_
  rw [e'.1.left_inv he', hH.2.2]

/-- **The map is equivariant**: the multiplicative group acts on the tangent bundle of the line, and
on the two copies of `O(-1)` with the weights `-2` and `1` over `0`. -/
theorem toTangentObstruction_dilateVector (t : ℂˣ) (v : Fin 2 → f.Obstruction) :
    (dilation t • f).toTangentObstruction (fun i => dilateVector (![-2, 1] i) t (v i)) =
      f.toTangentObstruction v ∘ₗ dilateForms 1 fun _ => rfl := by
  refine LinearMap.ext fun θ => ?_
  rw [LinearMap.comp_apply, toTangentObstruction_apply, toTangentObstruction_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (v i) (Subtype.ext (funext₃ fun b e z => ?_))
  have h : frameNumber t (![-2, 1] i) 1 b *
      t ^ (if b then -(![0, 3] i : ℕ) else (![3, 0] i : ℕ) : ℤ) = frameNumber t 1 (-2) b := by
    rw [frameNumber, frameNumber, ← zpow_add]
    fin_cases i <;> cases b <;> rfl
  change ((frameNumber t (![-2, 1] i) 1 b : ℂˣ) : ℂ) *
    (monomialSection (![3, 0] i) (![0, 3] i) b (dilation t • f.toFun (e.1.symm z)) * θ.1 b e z) =
      monomialSection (![3, 0] i) (![0, 3] i) b (f.toFun (e.1.symm z)) *
        (((frameNumber t 1 (-2) b : ℂˣ) : ℂ) * θ.1 b e z)
  rw [monomialSection_dilation_smul, ← h, Units.val_mul]
  ring

end StableMap

end GromovWitten.FixedMaps

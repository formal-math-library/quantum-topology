/-
Functions with one simple pole, and their expansions at the marked point.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Canon.Lemmas.FurtherProofs.LaszloLoops.Uniformisation
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Discriminant.Vacuum

/-!
# Functions with a simple pole

An invariant function on the half-plane with a simple pole at the orbit of `q` becomes regular
there when it is multiplied by a regular function that vanishes at `q`.  So its expansion at `i` is
one of those that the discriminant vacuum needs.

## Main definition

* `LaszloVacuum.IsPolarFunction`: functions with one simple pole.

## Main result

* `LaszloVacuum.IsPolarFunction.isPolarExpansion`
-/

noncomputable section

open Set Filter
open scoped MatrixGroups Topology
open FlatConnection QuantumRep.SUn LaszloLoops UpperHalfPlane LowDimensionalTopology.TwistedHodge

namespace LaszloVacuum

variable {g : ℕ}

/-- An invariant function on the half-plane, holomorphic off the orbits of `i` and `q`, with a
simple pole at `q`. -/
structure IsPolarFunction (h : SurfaceGroupExtension g →* SL(2, ℝ)) (q : ℍ) (f : ℂ → ℂ) :
    Prop where
  differentiableAt : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (∀ y, h y • q ≠ z) →
    DifferentiableAt ℂ f z
  apply_generator : ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h → (∀ y, h y • q ≠ z) →
    f ((markedGenerator h x • z : ℍ) : ℂ) = f z
  exists_tendsto : ∃ r : ℂ, r ≠ 0 ∧ Tendsto (fun z => (z - q) * f z) (𝓝[≠] (q : ℂ)) (𝓝 r)

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {q : ℍ} {f : ℂ → ℂ}

/-- A polar function is invariant under the image of the marking. -/
theorem IsPolarFunction.apply_smul (hf : IsPolarFunction h q f)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (y : SurfaceGroupExtension g) :
    ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (∀ y, h y • q ≠ z) → f ((h y • z : ℍ) : ℂ) = f z := by
  have horb : ∀ (y : SurfaceGroupExtension g) (z : ℍ), (∀ y, h y • q ≠ z) →
      ∀ y', h y' • q ≠ h y • z := by
    intro y z hz y' hy'
    refine hz (y⁻¹ * y') ?_
    rw [map_mul, map_inv, mul_smul, hy', inv_smul_smul]
  let S : Subgroup (SurfaceGroupExtension g) :=
    { carrier := {y | ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (∀ y, h y • q ≠ z) →
        f ((h y • z : ℍ) : ℂ) = f z}
      one_mem' := fun z _ _ => by simp
      mul_mem' := fun {a b} ha hb z hz hz' => by
        rw [map_mul, mul_smul, ha _ (fun hm => hz ((smul_mem_markedOrbit_iff h b z).1 hm))
          (horb b z hz'), hb z hz hz']
      inv_mem' := fun {a} ha z hz hz' => by
        simpa [map_inv] using (ha ((h a)⁻¹ • z) (fun hm => hz ((smul_mem_markedOrbit_iff h a⁻¹ z).1
          (by simpa [map_inv] using hm))) (by simpa [map_inv] using horb a⁻¹ z hz')).symm }
  suffices S = ⊤ from (this ▸ Subgroup.mem_top y : y ∈ S)
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x | x, rfl⟩
  · intro z _ _
    rw [show h (PresentedGroup.of none) = 1 from hc, one_smul]
  · exact hf.apply_generator x

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}

/-- Near a point of another orbit no point lies in a given orbit. -/
theorem eventually_ne_orbit (hP : IsUniformisation h P) {q z : ℍ} (hz : ∀ y, h y • q ≠ z) :
    ∀ᶠ w in 𝓝 (z : ℂ), ∀ w' : ℍ, (w' : ℂ) = w → ∀ y, h y • q ≠ w' := by
  have hne : P z ≠ P q := fun e => by
    obtain ⟨y, hy⟩ := (hP.eq_iff q z).1 e.symm
    exact hz y hy
  filter_upwards [(hP.mdifferentiableAt z).continuousAt.eventually_ne hne] with w hw w' hw' y hy
  exact hw (hw' ▸ ((hP.eq_iff q w').2 ⟨y, hy⟩).symm)

/-- Near a point only the point itself lies in its orbit. -/
theorem eventually_ne_orbit_self (hP : IsUniformisation h P) (q z : ℍ) :
    ∀ᶠ w in 𝓝[≠] (z : ℂ), ∀ w' : ℍ, (w' : ℂ) = w → ∀ y, h y • q ≠ w' := by
  by_cases hz : ∀ y, h y • q ≠ z
  · exact (eventually_ne_orbit hP hz).filter_mono nhdsWithin_le_nhds
  push Not at hz
  obtain ⟨y₀, rfl⟩ := hz
  obtain ⟨U, hU, hinj⟩ := hP.injOn (h y₀ • q)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with w hw hwU w' hw' y hy
  refine hw (hinj hwU (mem_of_mem_nhds hU) ?_)
  rw [← hw', ← (hP.eq_iff q w').2 ⟨y, hy⟩, ← (hP.eq_iff q (h y₀ • q)).2 ⟨y₀, rfl⟩]

/-- Near a point off the orbit of `i` no point lies in the orbit of `i`. -/
theorem eventually_notMem_markedOrbit (hP : IsUniformisation h P) {z : ℍ}
    (hz : (z : ℂ) ∉ markedOrbit h) : ∀ᶠ w in 𝓝 (z : ℂ), 0 < w.im ∧ w ∉ markedOrbit h := by
  have hz' : ∀ y, h y • UpperHalfPlane.I ≠ z := fun y hy => hz ⟨y, congrArg UpperHalfPlane.coe hy⟩
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos,
    eventually_ne_orbit hP hz'] with w hw hw'
  exact ⟨hw, fun ⟨y, hy⟩ => hw' ⟨w, hw⟩ rfl y (UpperHalfPlane.ext hy)⟩

/-- **The expansion of a function with a simple pole.** -/
theorem IsPolarFunction.isPolarExpansion (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hf : IsPolarFunction h q f)
    (hq : (q : ℂ) ∉ markedOrbit h) {c : LaurentSeries ℂ}
    (hfc : c.IsExpansionAtZero fun s => f (Complex.I + s)) : IsPolarExpansion h q c := by
  classical
  intro u d hu hd
  obtain ⟨r, -, hr⟩ := hf.exists_tendsto
  set w : ℂ → ℂ := fun z => f z * (u z - u q)
  have hud : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → DifferentiableAt ℂ u z := fun z hz =>
    hu.1.differentiableAt (eventually_notMem_markedOrbit hP hz)
  have hwq : Tendsto w (𝓝[≠] (q : ℂ)) (𝓝 (r * deriv u q)) := by
    refine (hr.mul (hasDerivAt_iff_tendsto_slope.1 (hud q hq).hasDerivAt)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h0 : z - q ≠ 0 := sub_ne_zero.2 hz
    rw [slope_def_field]
    field_simp
    rfl
  have hwd : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (∀ y, h y • q ≠ z) → DifferentiableAt ℂ w z :=
    fun z hz hz' => (hf.differentiableAt z hz hz').mul ((hud z hz).sub_const _)
  set v : ℂ → ℂ := fun z => if ∃ y, ((h y • q : ℍ) : ℂ) = z then r * deriv u q else w z
  have hvw : ∀ z : ℍ, ∀ᶠ z' in 𝓝[≠] (z : ℂ), v z' = w z' := fun z => by
    filter_upwards [eventually_ne_orbit_self hP q z] with z' hz'
    refine if_neg ?_
    rintro ⟨y, hy⟩
    exact hz' _ hy y rfl
  have horb : ∀ y (z : ℍ), (∃ y', ((h y' • q : ℍ) : ℂ) = ((h y • z : ℍ) : ℂ)) ↔
      ∃ y', ((h y' • q : ℍ) : ℂ) = z := by
    intro y z
    constructor
    · rintro ⟨y', hy'⟩
      exact ⟨y⁻¹ * y', by rw [map_mul, map_inv, mul_smul, UpperHalfPlane.ext hy', inv_smul_smul]⟩
    · rintro ⟨y', hy'⟩
      exact ⟨y * y', by rw [map_mul, mul_smul, UpperHalfPlane.ext hy']⟩
  have hwi : ∀ y (z : ℍ), (z : ℂ) ∉ markedOrbit h → (∀ y, h y • q ≠ z) →
      w ((h y • z : ℍ) : ℂ) = w z := fun y z hz hz' => by
    change f _ * (u _ - u q) = f z * (u z - u q)
    rw [hf.apply_smul hc y z hz hz', IsUniformisation.apply_smul hc hu y z hz]
  have hvd : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (∀ y, h y • q ≠ z) → DifferentiableAt ℂ v z := by
    intro z hz hz'
    refine (hwd z hz hz').congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_orbit hP hz'] with z' hz'
    refine if_neg ?_
    rintro ⟨y, hy⟩
    exact hz' _ hy y rfl
  refine ⟨v, ⟨fun z hz => ?_, fun x z hz => ?_⟩, ?_⟩
  · lift z to ℍ using hz.1
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hzq : ∀ y, h y • q ≠ z
    · exact hvd z hz.2 hzq
    push Not at hzq
    obtain ⟨y, rfl⟩ := hzq
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      ?_).differentiableAt
    · filter_upwards [eventually_ne_orbit_self hP q (h y • q),
        (eventually_notMem_markedOrbit hP hz.2).filter_mono nhdsWithin_le_nhds] with z' h1 h2
      exact hvd ⟨z', h2.1⟩ h2.2 (h1 _ rfl)
    · have hm : moebius (h y)⁻¹ ((h y • q : ℍ) : ℂ) = q := by
        rw [moebius_coe, inv_smul_smul]
      have ht : Tendsto (moebius (h y)⁻¹) (𝓝[≠] ((h y • q : ℍ) : ℂ)) (𝓝[≠] (q : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (differentiableAt_moebius (h y)⁻¹ (h y • q).im_pos).continuousAt.tendsto
          rw [hm] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (h y • q).im_pos)]
            with z' h1 h2 h3
          exact h1 (injOn_moebius _ h2 (h y • q).im_pos (h3.trans hm.symm))
      rw [continuousAt_iff_punctured_nhds, show v ((h y • q : ℍ) : ℂ) = r * deriv u q from
        if_pos ⟨y, rfl⟩]
      refine (hwq.comp ht).congr' ?_
      filter_upwards [eventually_ne_orbit_self hP q (h y • q), hvw (h y • q),
        (eventually_notMem_markedOrbit hP hz.2).filter_mono nhdsWithin_le_nhds] with z' h1 h2 h3
      lift z' to ℍ using h3.1
      rw [h2, Function.comp_apply, moebius_coe, ← map_inv, hwi _ z' h3.2 (h1 z' rfl)]
  · by_cases hzq : ∃ y, ((h y • q : ℍ) : ℂ) = z
    · exact (if_pos ((horb (PresentedGroup.of (some x)) z).2 hzq)).trans (if_pos hzq).symm
    · refine (if_neg fun h' => hzq ((horb (PresentedGroup.of (some x)) z).1 h')).trans
        (Eq.trans ?_ (if_neg hzq).symm)
      exact hwi (PresentedGroup.of (some x)) z hz fun y hy => hzq ⟨y, congrArg _ hy⟩
  · have h1 : (d - HahnSeries.C (u q)).IsExpansionAtZero fun s => u (Complex.I + s) - u q := by
      have h2 := hd.add_series (LaurentSeries.isExpansionAtZero_monomial 0 (-u q))
      rw [sub_eq_add_neg, ← map_neg]
      exact h2.of_eventuallyEq (Eventually.of_forall fun s => by simp [sub_eq_add_neg])
    refine (hfc.mul_series h1).of_eventuallyEq ?_
    have hcont : Continuous fun s : ℂ => Complex.I + s := by fun_prop
    have ht : Tendsto (fun s : ℂ => Complex.I + s) (𝓝[≠] 0)
        (𝓝[≠] ((UpperHalfPlane.I : ℍ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto' 0 _ (add_zero _)).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
    filter_upwards [ht.eventually (hvw UpperHalfPlane.I)] with s hs
    exact hs.symm

end LaszloVacuum

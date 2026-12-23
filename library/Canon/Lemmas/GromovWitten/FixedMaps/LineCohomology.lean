/-
Line bundles on the sphere, pulled back to nodal curves.
-/
import Canon.Geometry.Manifold.RiemannSurface.RegularForms
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The cohomology of pulled back line bundles

A nodal curve `C` is given by its normalisation `Y` and the pairs of points of `Y` that are glued to
nodes, and a map `φ` of `C` to the sphere by a map of `Y`.  The line bundle `O(l)` on the sphere has
a frame off `∞` and a frame off `0`, the second being `z ^ l` times the first.  So a section of its
pull back is a pair of functions, each holomorphic where its frame is defined.

By Serre duality `H¹(C, φ^* O(l))` is the dual of the space of the regular differentials of `C` with
values in `φ^* O(-l)`.

## Main definitions

* `GromovWitten.FixedMaps.lineSections`: the space `H⁰(C, φ^* O(l))`.
* `GromovWitten.FixedMaps.lineForms`: the regular differentials with values in `φ^* O(l)`.
-/

open Set RiemannSurface
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- The point of the sphere at which a frame of `O(l)` is not defined: `∞` for the first frame,
`false`, and `0` for the second, `true`. -/
def framePole (b : Bool) : OnePoint ℂ :=
  if b then ((0 : ℂ) : OnePoint ℂ) else ∞

/-- The **sections `H⁰(C, φ^* O(l))`** over a nodal curve `C` with a map `φ` to the sphere: pairs of
functions on the normalisation, the coefficients in the two frames.  They are holomorphic where the
frame is defined, and set to `0` elsewhere; the first is `φ ^ l` times the second; and they have
equal values at the two branches of a node. -/
def lineSections (node : κ → Y × Y) (φ : Y → OnePoint ℂ) (l : ℤ) :
    Submodule ℂ (Bool → Y → ℂ) where
  carrier := {v | (∀ b y, (φ y ≠ framePole b → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v b) y) ∧
      (φ y = framePole b → v b y = 0)) ∧
    (∀ y (z : ℂ), z ≠ 0 → φ y = z → v false y = z ^ l * v true y) ∧
    ∀ b k, v b (node k).1 = v b (node k).2}
  zero_mem' := ⟨fun _ _ => ⟨fun _ => mdifferentiableAt_const, fun _ => rfl⟩,
    fun _ _ _ _ => (mul_zero _).symm, fun _ _ => rfl⟩
  add_mem' {v w} hv hw := ⟨fun b y => ⟨fun h => ((hv.1 b y).1 h).add ((hw.1 b y).1 h), fun h => by
      rw [Pi.add_apply, Pi.add_apply, (hv.1 b y).2 h, (hw.1 b y).2 h, add_zero]⟩,
    fun y z hz h => by
      simp only [Pi.add_apply, hv.2.1 y z hz h, hw.2.1 y z hz h, mul_add],
    fun b k => by simp only [Pi.add_apply, hv.2.2, hw.2.2]⟩
  smul_mem' c v hv := ⟨fun b y => ⟨fun h => ((hv.1 b y).1 h).const_smul c, fun h => by
      rw [Pi.smul_apply, Pi.smul_apply, (hv.1 b y).2 h, smul_zero]⟩,
    fun y z hz h => by
      simp only [Pi.smul_apply, smul_eq_mul, hv.2.1 y z hz h, mul_left_comm],
    fun b k => by simp only [Pi.smul_apply, hv.2.2]⟩

/-- The **regular differentials of a nodal curve `C` with values in `φ^* O(l)`**: pairs of
differentials on the normalisation, the coefficients in the two frames.  Each is holomorphic where
its frame is defined, except for simple poles at the branches of the nodes, with opposite residues
at the two branches of a node; and the first is `φ ^ l` times the second.  A differential is given
by its coefficients in the charts, as in `RiemannSurface.regularOneForms`.

By Serre duality the dual of this space is `H¹(C, φ^* O(-l))`. -/
def lineForms (node : κ → Y × Y) (φ : Y → OnePoint ℂ) (l : ℤ) :
    Submodule ℂ (Bool → atlas ℂ Y → ℂ → ℂ) where
  carrier := {θ | (∀ b (e e' : atlas ℂ Y),
      DifferentiableOn ℂ (θ b e)
        (e.1.target ∩ e.1.symm ⁻¹' (branches node ∪ φ ⁻¹' {framePole b})ᶜ) ∧
      EqOn (θ b e) 0 (e.1.target ∩ e.1.symm ⁻¹' (branches node ∪ φ ⁻¹' {framePole b})ᶜ)ᶜ ∧
      ∀ z ∈ (e'.1.symm.trans e.1).source,
        θ b e' z = θ b e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) ∧
    (∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, ∀ c : ℂ, c ≠ 0 → φ (e.1.symm z) = c →
      θ false e z = c ^ l * θ true e z) ∧
    ∀ b k, φ (node k).1 ≠ framePole b → ∃ r,
      HasSimpleResidue (θ b) (node k).1 r ∧ HasSimpleResidue (θ b) (node k).2 (-r)}
  zero_mem' := by
    refine ⟨fun b e e' => ⟨differentiableOn_const 0, fun _ _ => rfl, fun z _ => ?_⟩,
      fun e z _ c _ _ => ?_, fun b k _ => ⟨0, ?_⟩⟩
    · simp only [Pi.zero_apply, zero_mul]
    · simp only [Pi.zero_apply, mul_zero]
    · simp only [HasSimpleResidue, Pi.zero_apply, mul_zero, neg_zero, tendsto_const_nhds_iff,
        and_self]
  add_mem' {θ η} hθ hη := by
    refine ⟨fun b e e' => ⟨(hθ.1 b e e').1.add (hη.1 b e e').1, fun z hz => ?_, fun z hz => ?_⟩,
      fun e z hz c hc h => ?_, fun b k h => ?_⟩
    · simp only [Pi.add_apply, (hθ.1 b e e').2.1 hz, (hη.1 b e e').2.1 hz, Pi.zero_apply, add_zero]
    · simp only [Pi.add_apply, (hθ.1 b e e').2.2 z hz, (hη.1 b e e').2.2 z hz, add_mul]
    · simp only [Pi.add_apply, hθ.2.1 e z hz c hc h, hη.2.1 e z hz c hc h, mul_add]
    · obtain ⟨⟨r, h₁, h₂⟩, ⟨s, h₃, h₄⟩⟩ := And.intro (hθ.2.2 b k h) (hη.2.2 b k h)
      refine ⟨r + s, (h₁.add h₃).congr fun z => ?_, ?_⟩
      · simp only [Pi.add_apply, mul_add]
      · rw [neg_add]
        exact (h₂.add h₄).congr fun z => by simp only [Pi.add_apply, mul_add]
  smul_mem' a θ hθ := by
    refine ⟨fun b e e' => ⟨(hθ.1 b e e').1.const_smul a, fun z hz => ?_, fun z hz => ?_⟩,
      fun e z hz c hc h => ?_, fun b k h => ?_⟩
    · simp only [Pi.smul_apply, (hθ.1 b e e').2.1 hz, Pi.zero_apply, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, (hθ.1 b e e').2.2 z hz, mul_assoc]
    · simp only [Pi.smul_apply, smul_eq_mul, hθ.2.1 e z hz c hc h, mul_left_comm]
    · obtain ⟨r, h₁, h₂⟩ := hθ.2.2 b k h
      refine ⟨a * r, (h₁.const_mul a).congr fun z => ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · rw [← mul_neg]
        exact (h₂.const_mul a).congr fun z => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]

end GromovWitten.FixedMaps

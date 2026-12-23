/-
Smooth families of irreducible representations and atlases of the irreducible locus.
-/
import Canon.QuantumRep.SUn.HarmonicPair

/-!
# Smooth families of irreducible representations

A family of irreducible representations over a manifold is smooth when the matrix entries of the
values at the generators are.  An atlas of the irreducible locus of the moduli space is a moduli
atlas when its smooth functions are those that are smooth along smooth curves of representations,
as in `QuantumRep.SUn.moduliAtlas`.

## Main definitions

* `FurtherTheory.Faithful.IsSmoothFamilyAt`: smooth families.
* `FurtherTheory.Faithful.IsModuliAtlas`: moduli atlases.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

section Family

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A family of irreducible representations is smooth at `p`: every matrix entry of the value at
every generator is. -/
def IsSmoothFamilyAt (F : M → IrreducibleRep g n d) (p : M) : Prop :=
  ∀ (x : Fin g × Fin 2) (i j : Fin n),
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun q => (F q).holonomy (FreeGroup.of x) i j) p

/-- A family that is constant near a point is smooth there. -/
theorem isSmoothFamilyAt_const (ρ : IrreducibleRep g n d) (p : M) :
    IsSmoothFamilyAt I (fun _ : M => ρ) p := fun _ _ _ => contMDiffAt_const

/-- Families that agree near a point are smooth there together. -/
theorem IsSmoothFamilyAt.congr_of_eventuallyEq {F F' : M → IrreducibleRep g n d} {p : M}
    (hF : IsSmoothFamilyAt I F p) (h : F' =ᶠ[𝓝 p] F) : IsSmoothFamilyAt I F' p := fun x i j =>
  (hF x i j).congr_of_eventuallyEq (h.mono fun q hq => by simp only [hq])

/-- The value of a smooth family at every word is smooth. -/
theorem IsSmoothFamilyAt.contMDiffAt_holonomy {F : M → IrreducibleRep g n d} {p : M}
    (hF : IsSmoothFamilyAt I F p) (w : FreeGroup (Fin g × Fin 2)) (i j : Fin n) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun q => (F q).holonomy w i j) p := by
  induction w using FreeGroup.induction_on generalizing i j with
  | C1 => simpa only [IrreducibleRep.holonomy, map_one] using contMDiffAt_const
  | of x => exact hF x i j
  | inv_of x _ =>
    have h : ∀ q, (F q).holonomy (FreeGroup.of x)⁻¹ i j =
        Complex.conjCLE ((F q).holonomy (FreeGroup.of x) j i) := by
      intro q
      simp only [IrreducibleRep.holonomy, map_inv]
      rfl
    simp only [h]
    exact Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp p (hF x j i)
  | mul v w hv hw =>
    simp only [IrreducibleRep.holonomy_mul, Matrix.mul_apply]
    exact ContMDiffAt.sum fun l _ =>
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp p
        ((hv i l).prodMk_space (hw l j))

/-- A smooth family composed with a smooth map is smooth. -/
theorem IsSmoothFamilyAt.comp {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {F : M → IrreducibleRep g n d} {f : M' → M} {p : M'}
    (hF : IsSmoothFamilyAt I F (f p)) (hf : ContMDiffAt I' I ∞ f p) :
    IsSmoothFamilyAt I' (fun q => F (f q)) p := fun x i j => (hF x i j).comp p hf

end Family

/-- A curve of representations is smooth when it is smooth at every time. -/
theorem isSmoothRepCurve_iff {γ : ℝ → IrreducibleRep g n d} :
    IsSmoothRepCurve γ ↔ ∀ t, IsSmoothFamilyAt 𝓘(ℝ) γ t :=
  ⟨fun h _ x i j => (h x i j).contDiffAt.contMDiffAt, fun h x i j =>
    contDiff_iff_contDiffAt.2 fun t => (h t x i j).contDiffAt⟩

variable (g n d) in
/-- An atlas of the irreducible locus is a moduli atlas: its smooth functions are those that are
smooth along smooth curves of representations. -/
def IsModuliAtlas [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n)))
    (irreducibleModuli g n d)] : Prop :=
  ∀ f : irreducibleModuli g n d → ℝ, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ↔
    ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ → ContDiff ℝ ∞ fun t => f (γ t).toModuli

end FurtherTheory.Faithful

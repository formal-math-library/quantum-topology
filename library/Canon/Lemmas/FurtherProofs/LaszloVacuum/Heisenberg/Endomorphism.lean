/-
Endomorphisms of flat unitary bundles with simple poles.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic
import Canon.Lemmas.FurtherProofs.LaszloSection.Mirror
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.PolarTuple

/-!
# Endomorphisms of flat unitary bundles with simple poles

The traceless endomorphisms of a flat unitary bundle on the conjugate of the curve of a point of
Teichmüller space that are holomorphic but for at most simple poles at given points.

## Main definitions

* `LaszloVacuum.IsPolarEndomorphism`: endomorphisms with simple poles, read on the half-plane.
* `LaszloVacuum.HasNoPolarEndomorphism`: all of them are zero.

## Main results

* `LaszloVacuum.IsPolarEndomorphism.isPolarTuple`: their entries are functions with poles.
-/

open Complex Set Filter Topology FlatConnection UpperHalfPlane
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful QuantumRep.SUn LaszloRoute
open FurtherProofs.LaszloSection
open scoped MatrixGroups

noncomputable section

namespace LaszloVacuum

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {L : Type*} {q : L → ℍ}

/-- A traceless endomorphism of the flat bundle with the multipliers `R` on the curve of `h`, with
at most simple poles at the points of `q`.  It is a matrix function on the half-plane, given off the
orbits of `i` and of the points of `q`, and it extends over `i`. -/
structure IsPolarEndomorphism (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (q : L → ℍ)
    (f : ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  differentiableAt : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (∀ l y, h y • q l ≠ z) →
    ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z
  map_generator : ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
    (∀ l y, h y • q l ≠ z) → f ((markedGenerator h x • z : ℍ) : ℂ) = R x * f z * star (R x)
  trace_eq_zero : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (∀ l y, h y • q l ≠ z) → (f z).trace = 0
  exists_analyticAt : ∀ i j, ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), f (Complex.I + s) i j = b s
  exists_pole : ∀ l i j, ∃ b : ℂ → ℂ, AnalyticAt ℂ b (q l) ∧
    ∀ᶠ z in 𝓝[≠] (q l : ℂ), (z - q l) * f z i j = b z

/-- The flat bundle has no traceless endomorphism with at most simple poles at the points of `q`,
other than zero. -/
def HasNoPolarEndomorphism (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (q : L → ℍ) : Prop :=
  ∀ f, IsPolarEndomorphism h R q f → ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (∀ l y, h y • q l ≠ z) →
    f z = 0

/-- The action of the surface group on the conjugate curve, read on its central extension. -/
theorem mirrorHom_toSurfaceGroup (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (y : SurfaceGroupExtension g) :
    mirrorHom h (SurfaceGroupExtension.toSurfaceGroup g y) = mirrorMarking h y := by
  have h1 : (mirrorHom h).comp (SurfaceGroupExtension.toSurfaceGroup g) = mirrorMarking h :=
    PresentedGroup.ext fun o => by
      rcases o with _ | x
      · refine Eq.trans ?_ (congrArg reflectConj hh.1).symm
        simp [SurfaceGroupExtension.toSurfaceGroup]
      · simp [SurfaceGroupExtension.toSurfaceGroup, mirrorHom_of hg hh, markedGenerator]
  exact DFunLike.congr_fun h1 y

/-- The surface group is a quotient of its central extension. -/
theorem surjective_toSurfaceGroup :
    Function.Surjective (SurfaceGroupExtension.toSurfaceGroup g) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x, rfl⟩
  exact ⟨PresentedGroup.of (some x), by simp [SurfaceGroupExtension.toSurfaceGroup]⟩

/-- The orbits for the conjugate curve. -/
theorem exists_mirrorMarking_smul_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {p z : ℍ} :
    (∃ y, mirrorMarking h y • p = z) ↔ ∃ γ, moebius (mirrorHom h γ) p = z := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨SurfaceGroupExtension.toSurfaceGroup g y, by
      rw [mirrorHom_toSurfaceGroup hg hh, moebius_coe]⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨y, rfl⟩ := surjective_toSurfaceGroup γ
    exact ⟨y, UpperHalfPlane.ext (by rw [← hγ, mirrorHom_toSurfaceGroup hg hh, moebius_coe])⟩

/-- The points off the orbit of `i` for the conjugate curve. -/
theorem notMem_markedOrbit_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (z : ℍ) :
    (z : ℂ) ∉ markedOrbit (mirrorMarking h) ↔ ∀ γ, moebius (mirrorHom h γ) Complex.I ≠ z := by
  have h1 := exists_mirrorMarking_smul_iff hg hh (p := UpperHalfPlane.I) (z := z)
  rw [← not_exists, ← UpperHalfPlane.coe_I, ← h1, not_iff_not]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, UpperHalfPlane.ext hy⟩, fun ⟨y, hy⟩ => ⟨y, congrArg _ hy⟩⟩

/-- The point `i` and the points of a family. -/
def markedPoles (q : L → ℍ) : Set ℂ :=
  insert Complex.I (range fun l => (q l : ℂ))

/-- The points lie in the half-plane. -/
theorem markedPoles_subset (q : L → ℍ) : markedPoles q ⊆ upperHalfPlaneSet :=
  insert_subset UpperHalfPlane.I.im_pos (range_subset_iff.2 fun l => (q l).im_pos)

/-- The points off the orbits for the conjugate curve. -/
theorem mem_offOrbits_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (z : ℍ) :
    (z : ℂ) ∈ offOrbits (mirrorHom h) (markedPoles q) ↔
      (z : ℂ) ∉ markedOrbit (mirrorMarking h) ∧ ∀ l y, mirrorMarking h y • q l ≠ z := by
  rw [notMem_markedOrbit_iff hg hh, offOrbits, markedPoles, mem_ofPred_eq, forall_mem_insert,
    forall_mem_range]
  refine ⟨fun h1 => ⟨h1.2.1, fun l y hy => ?_⟩, fun h1 => ⟨z.im_pos, h1.1, fun l γ hγ => ?_⟩⟩
  · obtain ⟨γ, hγ⟩ := (exists_mirrorMarking_smul_iff hg hh).1 ⟨y, hy⟩
    exact h1.2.2 l γ hγ
  · obtain ⟨y, hy⟩ := (exists_mirrorMarking_smul_iff hg hh).2 ⟨γ, hγ⟩
    exact h1.2 l y hy

/-- The orders of the poles. -/
theorem exists_poleOrder {Γ : Type*} [Group Γ] (ι : Γ →* SL(2, ℝ))
    (hq : ∀ l, (q l : ℂ) ≠ Complex.I) : ∃ n : ℂ → ℕ, n Complex.I = 0 ∧ (∀ l, n (q l) = 1) ∧
      ∀ z ∈ offOrbits ι (markedPoles q), n z = 0 :=
  ⟨(range fun l => (q l : ℂ)).indicator 1, indicator_of_notMem (mt mem_range.1 (by simpa)) _,
    fun l => indicator_of_mem (mem_range_self l) _, fun z hz => indicator_of_notMem (fun hz' =>
      notMem_offOrbits (markedPoles_subset q) (Or.inr hz') hz) _⟩

/-- The punctured neighbourhoods of `i`. -/
theorem map_I_add_nhdsNE : map (Complex.I + ·) (𝓝[≠] 0) = 𝓝[≠] Complex.I := by
  rw [Filter.map_add_left_nhdsNE, add_zero]

/-- **The entries of the endomorphisms** are functions with poles. -/
theorem IsPolarEndomorphism.isPolarTuple (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {f : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hf : IsPolarEndomorphism (mirrorMarking h) R q f) {n : ℂ → ℕ} (hI : n Complex.I = 0)
    (hn : ∀ l, n (q l) = 1) : IsPolarTuple (mirrorHom h) (markedPoles q) n
      fun z (p : Fin N × Fin N) => f z p.1 p.2 := by
  refine ⟨fun z hz p => ?_, ?_⟩
  · have h1 := (mem_offOrbits_iff hg hh ⟨z, hz.1⟩).1 hz
    exact hf.differentiableAt ⟨z, hz.1⟩ h1.1 h1.2 p.1 p.2
  · rintro _ (rfl | ⟨l, rfl⟩) p
    · obtain ⟨b, hb, hfb⟩ := hf.exists_analyticAt p.1 p.2
      refine ⟨fun w => b (w - Complex.I), hb.comp_of_eq (by fun_prop) (sub_self _), ?_⟩
      rw [← map_I_add_nhdsNE, eventually_map]
      filter_upwards [hfb] with s hs
      rw [hI, pow_zero, one_mul, hs, add_sub_cancel_left]
    · obtain ⟨b, hb, hfb⟩ := hf.exists_pole l p.1 p.2
      exact ⟨b, hb, by simpa only [hn, pow_one] using hfb⟩

end LaszloVacuum

end

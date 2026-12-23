/-
Monopole Floer groups as the homology of complexes of framed slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlatConnection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.TensorHomology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernDegree

/-!
# Monopole Floer groups and complexes of slices

The monopole Floer group of a spin-c structure with a first Chern class that is not torsion is the
homology of the complex of a framed slice, on which `U` acts by a map of chains.

## Main definitions

* `FurtherProofs.MonopoleKnot.FramedSlice.FloerData.IsCutMatrix N m`: the matrix `m` counts the
  trajectories which a section of the line bundle of a basepoint cuts out.
* `FurtherProofs.MonopoleKnot.CutLaw`: these matrices commute with the differentials, up to a
  sign.
* `FurtherProofs.MonopoleKnot.FramedSlice.FloerData.ofChernValue`: data for a class that is not
  torsion.

## Main results

* `FurtherProofs.MonopoleKnot.exists_floerData`: the slice.
* `FurtherProofs.MonopoleKnot.FramedSlice.FloerData.nonempty_homology_equiv`: the complex of a
  family with one slice.
* `FurtherProofs.MonopoleKnot.subsingleton_matrixModuleHomology`: if there is no homology, the
  group vanishes.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold MonopoleFloer SeibergWitten
open FurtherProofs.AdmissibleFloer (familyCount mapOfMatrix mapOfMatrix_familyCount_one)

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace FramedSlice.FloerData

variable {K : FramedSlice} (N : K.FloerData)

/-- The matrix `m` is that of the map `U` for a generic section of the line bundle of a
basepoint. -/
def IsCutMatrix (m : N.CriticalClass → N.CriticalClass → ℤ) : Prop :=
  letI : MeasurableSpace K.Slice := borel K.Slice
  haveI : BorelSpace K.Slice := ⟨rfl⟩
  ∃ (p : K.Slice) (σ : {σ : BlownUp K.Slice → ℂ //
    IsGenericSection K.isLocalFrameOn N.field N.perturbation p σ}),
      m = fun a b : N.CriticalClass => integralCut N.orientation σ a b

/-- **The complex of a family with one slice.** -/
theorem nonempty_homology_equiv :
    Nonempty (Homology (boundary fun _ : Fin 1 => N) ≃ₗ[ℤ] matrixHomology N.count) := by
  have : Finite N.CriticalClass := N.isRegular.finite_criticalClass
  let e : Chains (fun _ : Fin 1 => N) ≃ₗ[ℤ] (N.CriticalClass →₀ ℤ) :=
    (Finsupp.domLCongr (Equiv.piUnique fun _ : Fin 1 => N.CriticalClass).symm).symm
  have h (v) : matrixEndomorphism N.count (e v) = e (boundary (fun _ : Fin 1 => N) v) :=
    e.symm.injective <| (LinearMap.congr_fun (mapOfMatrix_familyCount_one (R := ℤ)
      (fun _ : Fin 1 => N.parity) fun _ => N.count) (e v)).symm.trans <|
        (congrArg (boundary fun _ : Fin 1 => N) (e.symm_apply_apply v)).trans
          (e.symm_apply_apply _).symm
  refine FurtherProofs.MonopoleKnot.nonempty_homology_equiv (i := e.symm.toLinearMap)
    (p := e.toLinearMap) (H := 0) (LinearMap.ext fun w => ?_) (LinearMap.ext fun v => (h v).symm)
    (LinearMap.ext e.apply_symm_apply) (by ext; simp)
  have h1 := h (e.symm w)
  rw [e.apply_symm_apply] at h1
  exact e.injective (h1.symm.trans (e.apply_symm_apply _).symm)

end FramedSlice.FloerData

/-- The maps `U` commute with the differentials, up to a sign. -/
def CutLaw : Prop :=
  ∀ {K : FramedSlice} (N : K.FloerData) {m : N.CriticalClass → N.CriticalClass → ℤ},
    N.IsCutMatrix m → ∃ ε : ℤˣ, matrixEndomorphism N.count ∘ₗ matrixEndomorphism m =
      ε • matrixEndomorphism m ∘ₗ matrixEndomorphism N.count

/-- **If there is no homology, the group vanishes**, whatever the action of `U` is. -/
theorem subsingleton_matrixModuleHomology {G : Type*} {k v : G → G → ℤ}
    (h : Subsingleton (matrixHomology k)) : Subsingleton (matrixModuleHomology k v) := by
  have h1 : LinearMap.ker (matrixEndomorphism k) ≤ LinearMap.range (matrixEndomorphism k) :=
    subsingleton_homology_iff.1 h
  refine (Submodule.Quotient.subsingleton_iff).2 (Submodule.submoduleOf_eq_top.2 fun x hx => ?_)
  refine Submodule.subset_span ⟨(Module.AEval'.of _).symm x, h1 ?_, by simp⟩
  simpa using hx 1

section Data

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y} {θ : Y → ℂ} {k : ℤ}

/-- **The data for a class that is not torsion** are those of a slice. -/
def FramedSlice.FloerData.ofChernValue (hk : k ≠ 0) (hθ : HasChernValue o s θ k)
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (h : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      IsFloerDatum o s he u q)
    (d : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      OrientationData he u q) : (FramedSlice.mk Y e he).FloerData :=
  have h1 : IsTuraevClass.degree o he θ u ≠ 0 := fun h0 => hk <| by
    obtain ⟨hu, hs⟩ := h.2.1
    have h1 := hasChernValue_eq_degree hθ he h.1 hu hs h.2.2.1
    rw [h0, mul_zero] at h1
    exact_mod_cast h1
  have hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧ ∀ y, ‖θ y‖ = 1 := by
    obtain ⟨-, -, -, -, -, -, -, hθ1, hθ2, -⟩ := hθ
    exact ⟨hθ1, hθ2⟩
  { field := u
    contMDiff_field := h.2.2.1
    field_ne_zero := h.2.1.choose.2.1
    perturbation := q
    isTame := h.2.2.2.1
    isAdmissiblePerturbation := h.2.2.2.2
    isIrreducible := isIrreducible_of_isAdmissiblePerturbation h.2.2.2.2
      (not_hasFlatConnection he h.1 h.2.2.1 h.2.1.choose.2.1 hθ'.1 hθ'.2 h1)
    orientation := d }

/-- **The monopole Floer groups are those of slices** if the first Chern class is not torsion. -/
theorem exists_floerData (hk : k ≠ 0) (hθ : HasChernValue o s θ k) {V : ModuleCat.{0} ℤ[X]}
    (hV : IsCheckHomology o s V) :
    ∃ (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (N : (FramedSlice.mk Y e he).FloerData) (m : N.CriticalClass → N.CriticalClass → ℤ),
      (∀ y, ((he.toBasisAt (mem_univ y)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y) ∧
      (∃ hu, Manifold.VectorFieldClass.mk N.field hu = s) ∧ N.IsCutMatrix m ∧
      Nonempty (matrixModuleHomology N.count m ≃ₗ[ℤ[X]] V) := by
  obtain ⟨-, e, he, u, q, h, d, p, σ, hV⟩ := hV
  let N := FramedSlice.FloerData.ofChernValue hk hθ h d
  have hi := N.isIrreducible
  obtain ⟨f⟩ := nonempty_linearEquiv_matrixModuleHomology N.classEquiv
    (irreducibleClasses_eq_univ hi) (stableClasses_eq_empty hi) (unstableClasses_eq_empty hi)
    (integralRigid d) (integralRigidReducible d) (integralCut d σ) (integralCutReducible d σ)
  exact ⟨e, he, N, _, h.1, h.2.1, ⟨p, σ, rfl⟩, hV.map fun g => f.symm.trans g⟩

end Data

end FurtherProofs.MonopoleKnot

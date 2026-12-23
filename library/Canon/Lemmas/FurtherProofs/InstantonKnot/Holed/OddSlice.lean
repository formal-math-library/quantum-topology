/-
The flat product of a circle and a torus, with a bundle which is odd over the torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Halves
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.ProductTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SurfaceFactor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Translation

/-!
# The fibres of the slice

The slice of the halves is a flat three-manifold, the product of a circle and a torus.  The torus
acts by translations, and if the line over it has one simple zero, then the bundle is odd over the
orbits.  So all flat connections on the slice are non-degenerate.

## Main definition

* `FurtherProofs.InstantonKnot.fibreShift`: the translations.

## Main results

* `FurtherProofs.InstantonKnot.isParallel_lineSlice`: the slice is flat.
* `FurtherProofs.InstantonKnot.hasOddOrbits_lineSlice`: the fibres are odd.
* `FurtherProofs.InstantonKnot.isRegular_lineSlice`: flat connections are non-degenerate.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Real
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

section Parallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [BoundarylessManifold I' N] {m : ℕ}

/-- The product of two parallel frames is parallel. -/
theorem MetricFrame.IsParallel.prod {T : MetricFrame I M m} {T' : MetricFrame I' N n}
    (hT : T.IsParallel) (hT' : T'.IsParallel) : (T.prod T').IsParallel where
  turn {k p} hk := by
    show productTurn (T.turn k.1 p.1) (T'.turn k.2 p.2) = 1
    simp [productTurn, hT.turn hk.1, hT'.turn hk.2]
  connection {k p} hk i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [T.prod_connection_castAdd T' hk, hT.connection hk.1, productTurn]
    · simp [T.prod_connection_natAdd T' hk, hT'.connection hk.2, productTurn]

omit [BoundarylessManifold I M] in
/-- A frame whose gauges agree is parallel if it is so for other gauges. -/
theorem MetricFrame.IsParallel.of_frame_eq {T T' : MetricFrame I M n} (hT : T.IsParallel)
    (h : T'.frame = T.frame) (ht : ∀ k x, T'.turn k x = 1) : T'.IsParallel where
  turn _ := ht _ _
  connection {k x} hk i := by
    obtain ⟨l, hl⟩ := T.exists_mem_source x
    have h1 : T'.IsIdentification T ((OpenPartialHomeomorph.refl M).restrOpen _
        (T.isOpen_source l)) :=
      { contMDiffOn := contMDiff_id.contMDiffOn
        contMDiffOn_symm := contMDiff_id.contMDiffOn
        mfderiv_frame := fun i x _ => by
          rw [h]
          exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (T.frame i x))
            mfderiv_id }
    exact (h1.connection_eq (k := l) (by simpa using hl) (iff_of_true hk hl)
      (fun y hy => (hT.turn (by simpa using hy)).trans (ht k y).symm) i).trans (hT.connection hl i)

end Parallel

private theorem bracket_unitTorus {k : (unitTorus 1).Index} {q : FlatTorus 1} (i j m : Fin 1) :
    (unitTorus 1).bracket k i j m q = 0 := by
  rw [Subsingleton.elim i j, MetricFrame.bracket, VectorField.mlieBracket_self]
  simp

/-- The circle is flat. -/
theorem isParallel_unitTorus : (unitTorus 1).IsParallel where
  turn _ := rfl
  connection _ i := by
    ext j m
    simp [MetricFrame.connection, MetricFrame.leviCivita, bracket_unitTorus]

/-- The coordinates of the plane. -/
private def plane : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- The translations along the fibres. -/
def fibreShift (z : ℝ × ℝ) : FlatTorus 1 × FlatTorus 2 ≃ₜ FlatTorus 1 × FlatTorus 2 :=
  (Homeomorph.refl _).prodCongr (Homeomorph.addRight (proj !₂[z.1, z.2]))

private theorem fibreShift_proj (u : FlatTorus 1) (y : EuclideanSpace ℝ (Fin 2)) :
    (fun z => fibreShift z (u, proj y)) = fun z => (u, proj (y + plane z)) := by
  funext z
  rw [proj_add]
  rfl

private theorem contMDiff_fibreShift (z : ℝ × ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) ∞ (fibreShift z) :=
  contMDiff_fst.prodMk (contMDiff_add_proj.comp (contMDiff_const.prodMk contMDiff_snd))

private theorem fibreShift_symm (z : ℝ × ℝ) : ⇑(fibreShift z).symm = fibreShift (-z) := by
  funext x
  rw [Homeomorph.symm_apply_eq]
  refine Prod.ext rfl ?_
  show x.2 = x.2 + proj (plane (-z)) + proj (plane z)
  rw [add_assoc, ← proj_add, map_neg, neg_add_cancel, proj_zero, add_zero]

private theorem mfderiv_fibreShift (u : FlatTorus 1) (y : EuclideanSpace ℝ (Fin 2)) (z v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 2)) (fun z => fibreShift z (u, proj y)) z v =
      ((0, plane v) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z => y + plane z :=
    (contDiff_const.add plane.contDiff).contMDiff
  have h2 : fderiv ℝ (fun z => y + plane z) z = plane := by
    rw [fderiv_const_add, plane.fderiv]
  rw [fibreShift_proj]
  refine (congrArg (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) =>
    L v) (mdifferentiableAt_const.mfderiv_prod
      (((contMDiff_proj ∞).comp h1).mdifferentiableAt (by simp)))).trans ?_
  rw [mfderiv_const]
  refine Prod.ext rfl ((congrArg (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
    (mfderiv_comp z ((contMDiff_proj ∞).mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp)))).trans ?_)
  rw [mfderiv_proj, mfderiv_eq_fderiv, h2]
  rfl

/-- The translations preserve the coordinates of tangent vectors. -/
private theorem mfderiv_fibreShift_apply (z : ℝ × ℝ) (x : FlatTorus 1 × FlatTorus 2)
    (v : TangentSpace ((𝓡 1).prod (𝓡 2)) x) :
    mfderiv ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) (fibreShift z) x v =
      (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (fun q => q + proj !₂[z.1, z.2]) x.2 :=
    (contMDiff_add_proj.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have h2 := mfderiv_prodMap (p := x) (f := id) (mdifferentiableAt_id (I := 𝓡 1)) h1
  refine (congrArg (fun L : TangentSpace ((𝓡 1).prod (𝓡 2)) x →L[ℝ]
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) => L v) h2).trans ?_
  refine Prod.ext ?_ (mfderiv_add_proj x.2 v.2)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => L v.1)
    (mfderiv_id (I := 𝓡 1) (x := x.1))

section Flow

variable {T : MetricFrame ((𝓡 1).prod (𝓡 2)) (FlatTorus 1 × FlatTorus 2) 3}
  (hT : T.frame = ((unitTorus 1).prod squareTorus).frame)
include hT

private theorem isIdentification_fibreShift (z : ℝ × ℝ) :
    T.IsIdentification T (fibreShift z).toOpenPartialHomeomorph where
  contMDiffOn := (contMDiff_fibreShift z).contMDiffOn
  contMDiffOn_symm := by
    have h : ⇑(fibreShift z).toOpenPartialHomeomorph.symm = fibreShift (-z) := fibreShift_symm z
    rw [h]
    exact (contMDiff_fibreShift (-z)).contMDiffOn
  mfderiv_frame i x _ := by
    rw [hT]
    refine (mfderiv_fibreShift_apply z x _).trans ?_
    refine Fin.addCases (m := 1) (n := 2) (fun i => ?_) (fun i => ?_) i
    · exact (productFrame_castAdd (unitTorus 1).frame squareTorus.frame i x).trans
        (productFrame_castAdd (unitTorus 1).frame squareTorus.frame i (fibreShift z x)).symm
    · exact (productFrame_natAdd (unitTorus 1).frame squareTorus.frame i x).trans
        (productFrame_natAdd (unitTorus 1).frame squareTorus.frame i (fibreShift z x)).symm

private theorem mfderiv_fibreShift_eq (x : FlatTorus 1 × FlatTorus 2) (z v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 2)) (fun z => fibreShift z x) z v =
      (v.1 * √π) • T.frame 1 (fibreShift z x) + (v.2 * √π) • T.frame 2 (fibreShift z x) := by
  obtain ⟨u, q⟩ := x
  obtain ⟨y, rfl⟩ := proj_surjective q
  rw [hT]
  refine (mfderiv_fibreShift u y z v).trans ?_
  have h1 (i : Fin 2) : ((unitTorus 1).prod squareTorus).frame (Fin.natAdd 1 i)
      (fibreShift z (u, proj y)) = ((0, (√π)⁻¹ • EuclideanSpace.single i 1) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :=
    productFrame_natAdd _ _ i (fibreShift z (u, proj y))
  have h2 : (√π) ≠ 0 := by positivity
  refine Eq.trans ?_ (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) =>
    (v.1 * √π) • a + (v.2 * √π) • b) (h1 0) (h1 1)).symm
  refine Prod.ext (by simp) ?_
  ext i
  fin_cases i <;> simp [plane, h2]

end Flow

variable {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ}

/-- The slice is flat. -/
theorem isParallel_lineSlice (hg : IsLineField (𝓡 2) g) : (lineSlice hg).frame.IsParallel :=
  (isParallel_unitTorus.prod isParallel_squareTorus).of_frame_eq
    (exists_lineSlice hg).choose_spec.choose_spec.1
    (exists_lineSlice hg).choose_spec.choose_spec.2.1

/-- The bundle of the slice consists of the line. -/
theorem consistsOf_lineSlice (hg : IsLineField (𝓡 2) g) :
    (lineSlice hg).bundle.ConsistsOf fun p : FlatTorus 1 × FlatTorus 2 =>
      tensorLine (.single (0 : Fin 2) 0 1) (g p.2) :=
  (exists_lineSlice hg).choose_spec.choose_spec.2.2

private theorem measurePreserving_of_isIdentification {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {θ : M ≃ₜ M}
    (h : T.IsIdentification T θ.toOpenPartialHomeomorph) :
    MeasurePreserving θ T.volume T.volume where
  measurable := θ.continuous.measurable
  map_eq := by simpa using h.map_restrict

private theorem isTorusFlow_fibreShift (hg : IsLineField (𝓡 2) g) :
    (lineSlice hg).frame.IsTorusFlow 1 2 √π √π fun z => fibreShift z where
  continuous := by
    refine Continuous.prodMk (f := fun p : (ℝ × ℝ) × (FlatTorus 1 × FlatTorus 2) => p.2.1)
      (g := fun p => p.2.2 + proj (plane p.1)) (by fun_prop) ?_
    exact (continuous_snd.comp continuous_snd).add
      (continuous_proj.comp (plane.continuous.comp continuous_fst))
  measurePreserving z := measurePreserving_of_isIdentification (M := (lineSlice hg).Slice)
    (isIdentification_fibreShift (exists_lineSlice hg).choose_spec.choose_spec.1 z)
  mfderiv_apply := mfderiv_fibreShift_eq (exists_lineSlice hg).choose_spec.choose_spec.1

/-- **The bundle is odd over the fibres** of the slice. -/
theorem hasOddOrbits_lineSlice {x₀ : FlatTorus 2} (hg : IsLineOf (𝓡 2) {x₀} g) :
    (lineSlice hg.toIsLineField).bundle.HasOddOrbits 1 2 √π √π fun z => fibreShift z where
  isParallel := isParallel_lineSlice _
  isTorusFlow := isTorusFlow_fibreShift _
  isOddTorus x := by
    obtain ⟨u, q⟩ := x
    obtain ⟨y, rfl⟩ := proj_surjective q
    have h1 : IsLineField (𝓡 1) fun _ : FlatTorus 1 => Matrix.single (0 : Fin 2) 0 (1 : ℂ) :=
      ⟨fun _ _ => contMDiff_const, fun _ => ⟨_, projectsOnto_single 0⟩⟩
    have h2 : (lineSlice hg.toIsLineField).bundle.IsOfLine fun p : FlatTorus 1 × FlatTorus 2 =>
        tensorLine (.single (0 : Fin 2) 0 1) (g (p.2 + 0)) := by
      simpa using (consistsOf_lineSlice hg.toIsLineField).isOfLine
    have h3 := (h2.isOddTorus_fibre (f := fun _ => 0) h1 hg u).comp_add_const (y 0, y 1)
    refine (congrArg (lineSlice hg.toIsLineField).bundle.IsOddTorus ?_).mp h3
    rw [fibreShift_proj]
    funext z
    refine congrArg (fun y => (u, proj y)) ?_
    ext i
    fin_cases i <;> simp [plane, add_comm]

/-- **The flat connections on the slice are non-degenerate.** -/
theorem isRegular_lineSlice {x₀ : FlatTorus 2} (hg : IsLineOf (𝓡 2) {x₀} g) :
    (lineSlice hg.toIsLineField).term.IsRegular := (hasOddOrbits_lineSlice hg).isRegular

end FurtherProofs.InstantonKnot

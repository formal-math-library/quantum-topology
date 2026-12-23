/-
Smooth perturbations over closed and open parts of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Term

/-!
# Smooth perturbations over closed and open parts

The restriction of a smooth perturbation to a closed and open part of an orbifold is smooth.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsClopenPart.isSmoothTerm_restrictField`.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsClopenPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X']
  {T : MetricFrame I X 3} {T' : MetricFrame I' X' 3} {F : QuaternionBundle T}
  {G : QuaternionBundle T'} (h : F.toMetricBundle.IsClopenPart G.toMetricBundle j)
  {P : SliceField F}

/-- **The restriction of a smooth field** is smooth. -/
theorem isSmoothTerm_restrictField (hP : P.IsSmoothTerm) : (h.restrictField P).IsSmoothTerm := by
  -- the derivatives along lines
  have h1 (A a : X' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (m : ℕ) (y : X') :
      iteratedDeriv m (fun s : ℝ => (h.restrictField P).toFun (A + s • a) y) 0 = iteratedDeriv m
        (fun s : ℝ => P.toFun (Function.extend j A 0 + s • Function.extend j a 0) (j y)) 0 := by
    refine congrArg (iteratedDeriv m · 0) (funext fun s => ?_)
    rw [← Function.extend_smul, ← Function.extend_add, smul_zero, add_zero]
    rfl
  exact
    { isSmoothFamily := fun hA hA' => h.forms.isSmoothFamily_comp (hP.isSmoothFamily
        (h.forms.isSmoothFamily_extend hA) fun c => h.isConnection_extend (hA' c))
      exists_iteratedDeriv_le := fun m => (hP.exists_iteratedDeriv_le m).imp
        fun C hC A a y hA ha => by
          have h2 := hC _ _ (j y) (h.isConnection_extend hA) (h.isConnection_extend ha)
          rwa [h.enorm_extend, ← h1] at h2
      exists_gradient_iteratedDeriv_le := fun m => (hP.exists_gradient_iteratedDeriv_le m).imp
        fun C hC A a t y hA ha => by
          have hA' := h.isConnectionPath_extend hA
          have ha' := h.isConnectionPath_extend ha
          have h2 := hC _ _ t (j y) hA' ha'
          rw [h.enorm_extend, h.orderSize_path_extend hA, h.orderSize_path_extend ha] at h2
          set B : ℝ × X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun p =>
            iteratedDeriv (m + 1) (fun s : ℝ =>
              P.toFun (Function.extend j (A p.1) 0 + s • Function.extend j (a p.1) 0) p.2) 0
          have h3 : F.forms.cylinder.IsSmooth B := hP.isSmooth_iteratedDeriv hA' ha' (m + 1)
          have h4 : (fun p : ℝ × X' => iteratedDeriv (m + 1) (fun s : ℝ =>
              (h.restrictField P).toFun (A p.1 + s • a p.1) p.2) 0) =
                B ∘ (OpenPartialHomeomorph.refl ℝ).prod j :=
            funext fun p => h1 (A p.1) (a p.1) (m + 1) p.2
          rw [h4]
          refine (congrArg enorm ?_).trans_le h2
          exact MetricBundle.IsIdentification.gradient_comp h.forms.cylinder.isIdentification
            (h.forms.cylinder.mem_source (t, y)) (h3.isDiffAt _)
      exists_majorant_le := hP.exists_majorant_le.imp fun C hC a p ha => by
        have h2 := hC _ (p.1, j p.2)
          (isConnection_extend (F := F.cylinder) (G := G.cylinder) h.cylinder ha)
        have h3 : F.cylinder.forms.orderSize 2 (Function.extend (Prod.map id j) a 0) =
            Function.extend (Prod.map id j) (G.cylinder.forms.orderSize 2 a) 0 :=
          h.cylinder.forms.orderSize_extend 2 ha.1
        have h4 : (fun p => ‖Function.extend (Prod.map id j) a 0 p‖ₑ) =
            Function.extend (Prod.map id j) (fun p => ‖a p‖ₑ) 0 := h.cylinder.enorm_extend a
        refine (congrFun (h.restrictMajorant_slice P.majorant fun p => ‖a p‖ₑ) p).trans_le ?_
        rw [← h4]
        refine h2.trans_eq (congrArg _ ?_)
        refine Eq.trans ?_ (h.cylinder.eLpNorm_extend (G.cylinder.forms.orderSize 2 a) 2)
        exact congrArg (eLpNorm · 2 T.cylinder.volume) h3 }

end FurtherProofs.Orbifold.MetricBundle.IsClopenPart

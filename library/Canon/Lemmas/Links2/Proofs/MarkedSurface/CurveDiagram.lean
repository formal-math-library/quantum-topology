/-
The curve diagrams of the proofs on a marked surface, and the official transverse multicurves.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.MulticurveLink
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Union
import Canon.Published2.MarkedSurface.TransverseMulticurve

/-!
# Curve diagrams

A curve diagram of the proofs (`Canon.MarkedSurface.CurveDiagram`) is a numbered family of
parametrised curves that form a transverse multicurve.  Forgetting the numbering gives exactly the
official transverse multicurves (`Published2.TransverseMulticurve`) whose curves are inner curves.
Both have the same points.  The union of two diagrams is defined by the points in the proofs, and
by the curves officially; the two versions agree.

## Main definitions and results

* `Published2.Links.MarkedSurface.isTransverseMulticurve_iff_exists`: the condition on the curves.
* `Published2.Links.MarkedSurface.toTransverseMulticurve`: the official multicurve of a diagram.
* `Published2.Links.MarkedSurface.exists_toTransverseMulticurve_eq_iff`: the multicurves that occur.
* `Published2.Links.MarkedSurface.toTransverseMulticurve_eq_iff`: the diagrams with the same one.
* `Published2.Links.MarkedSurface.isUnion_iff`: unions.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (CurveDiagram paramDomain innerDomain endParam)

variable {S : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The official multicurve of a diagram**: its curves, without their numbering. -/
def toTransverseMulticurve (D : CurveDiagram S) :
    TransverseMulticurve (𝓡∂ 2) (S.marked : Set S.carrier) :=
  ⟨Finset.univ.val.map (toMarkedCurve D), (isTransverseMulticurve_toMarkedCurve D).1⟩

/-- The official multicurve has the same points. -/
theorem drawing_toTransverseMulticurve (D : CurveDiagram S) :
    (toTransverseMulticurve D).drawing = D.image := by
  ext x
  simp only [TransverseMulticurve.drawing, mem_iUnion]
  constructor
  · rintro ⟨c, hc, hx⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1
      (show c ∈ Finset.univ.val.map (toMarkedCurve D) from hc)
    exact mem_iUnion.2 ⟨i, range_toMarkedCurve _ i ▸ hx⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_univ_val i),
      (range_toMarkedCurve _ i).symm ▸ hi⟩

/-- **Curve diagrams.**  An official transverse multicurve comes from a diagram of the proofs
exactly if its curves are inner curves. -/
theorem exists_toTransverseMulticurve_eq_iff
    {X : TransverseMulticurve (𝓡∂ 2) (S.marked : Set S.carrier)} :
    (∃ D, toTransverseMulticurve D = X) ↔ ∀ c ∈ X.curves, IsInnerCurve c := by
  constructor
  · rintro ⟨D, rfl⟩ c hc
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1
      (show c ∈ Finset.univ.val.map (toMarkedCurve D) from hc)
    exact (isTransverseMulticurve_toMarkedCurve D).2 i
  · intro hX
    obtain ⟨X, hT⟩ := X
    obtain ⟨n, c, rfl⟩ : ∃ (n : ℕ) (c : Fin n → _), Finset.univ.val.map c = X :=
      ⟨X.toList.length, X.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
    have h := (isTransverseMulticurve_iff c).2
      ⟨hT, fun i => hX _ (Multiset.mem_map_of_mem c (Finset.mem_univ_val i))⟩
    refine ⟨⟨n, _, _, h⟩, ?_⟩
    simp only [toTransverseMulticurve, toMarkedCurve_mk h]

/-- **Transverse multicurves.**  Given parametrised curves form a transverse multicurve in the sense
of the proofs exactly if those meant as loops have period one and the curves are, at their
parameters, the curves of an official transverse multicurve, which are inner curves. -/
theorem isTransverseMulticurve_iff_exists {n : ℕ} {a : Fin n → Bool}
    {γ : Fin n → ℝ → S.carrier} : Canon.MarkedSurface.IsTransverseMulticurve S a γ ↔
      (∀ i, a i = false → Function.Periodic (γ i) 1) ∧
        ∃ (X : TransverseMulticurve (𝓡∂ 2) (S.marked : Set S.carrier)) (c : Fin n → _),
          X.curves = Finset.univ.val.map c ∧ ∀ i, IsInnerCurve (c i) ∧ (c i).loop = !a i ∧
            EqOn (c i).toFun (γ i) (paramDomain (a i)) := by
  constructor
  · intro h
    let D : CurveDiagram S := ⟨n, a, γ, h⟩
    exact ⟨fun i hi => h.periodic hi, toTransverseMulticurve D, toMarkedCurve D, rfl, fun i =>
      ⟨(isTransverseMulticurve_toMarkedCurve D).2 i, rfl, eqOn_officialCurve _ _⟩⟩
  · rintro ⟨hp, X, c, hX, hc⟩
    have h := (isTransverseMulticurve_iff c).2 ⟨hX ▸ X.transverse, fun i => (hc i).1⟩
    have ha : (fun i => !(c i).loop) = a := funext fun i => by rw [(hc i).2.1, Bool.not_not]
    rw [ha] at h
    exact isTransverseMulticurve_congr h hp fun i => (hc i).2.2.symm

open Classical in
/-- **Diagrams with the same official multicurve.**  Two diagrams of the proofs give the same
official multicurve exactly if their curves are the same after a change of the numbering. -/
theorem toTransverseMulticurve_eq_iff {D D' : CurveDiagram S} :
    toTransverseMulticurve D = toTransverseMulticurve D' ↔
      ∃ e : Fin D.numCurves ≃ Fin D'.numCurves,
        ∀ i, toMarkedCurve D' (e i) = toMarkedCurve D i := by
  constructor
  · intro h
    have key : ∀ {X}, Finset.univ.val.map (toMarkedCurve D) = X →
        ∃ e : Fin D.numCurves ≃ Multiset.ToType X, ∀ i, (e i).1 = toMarkedCurve D i := by
      rintro _ rfl
      exact ⟨memberEquiv _, memberEquiv_fst _⟩
    obtain ⟨e, he⟩ := key (congrArg TransverseMulticurve.curves h)
    refine ⟨e.trans (memberEquiv (toMarkedCurve D')).symm, fun i => ?_⟩
    rw [← he, ← memberEquiv_fst (toMarkedCurve D')]
    exact congrArg Sigma.fst ((memberEquiv (toMarkedCurve D')).apply_symm_apply (e i))
  · rintro ⟨e, he⟩
    simp only [toTransverseMulticurve, ← he, TransverseMulticurve.mk.injEq]
    rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
    rfl

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The members of two families together. -/
theorem map_append {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    (Finset.univ.val.map (Fin.append a b) : Multiset α) =
      Finset.univ.val.map a + Finset.univ.val.map b := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_fin_append,
    Multiset.coe_add]

/-- Two diagrams are in general position exactly if their official curves together form a transverse
multicurve. -/
theorem isInGeneralPosition_iff {D₁ D₂ : CurveDiagram S} : D₁.IsInGeneralPosition D₂ ↔
    Skein.IsTransverseMulticurve ((toTransverseMulticurve D₁).curves +
      (toTransverseMulticurve D₂).curves) := by
  have hin : ∀ i, IsInnerCurve (Fin.append (toMarkedCurve D₁) (toMarkedCurve D₂) i) := fun i => by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (isTransverseMulticurve_toMarkedCurve D₁).2 i
    | right i => rw [Fin.append_right]; exact (isTransverseMulticurve_toMarkedCurve D₂).2 i
  have ha : (fun i => !(Fin.append (toMarkedCurve D₁) (toMarkedCurve D₂) i).loop) =
      Fin.append D₁.isArc D₂.isArc := funext fun i => by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]; exact Bool.not_not _
    | right i => rw [Fin.append_right, Fin.append_right]; exact Bool.not_not _
  have he : ∀ i, EqOn (Fin.append D₁.curve D₂.curve i)
      (Fin.append (toMarkedCurve D₁) (toMarkedCurve D₂) i).toFun
      (paramDomain (Fin.append D₁.isArc D₂.isArc i)) := fun i => by
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact (eqOn_officialCurve _ _).symm
    | right i => simp only [Fin.append_right]; exact (eqOn_officialCurve _ _).symm
  have h := isTransverseMulticurve_iff (Fin.append (toMarkedCurve D₁) (toMarkedCurve D₂))
  rw [map_append, and_iff_left hin, ha] at h
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ h
  · refine isTransverseMulticurve_congr h (fun i hi => ?_) fun i => (he i).symm
    rw [← ha] at hi
    exact (Fin.append (toMarkedCurve D₁) (toMarkedCurve D₂) i).2.1
      ((Bool.not_eq_false' _).mp hi)
  · refine isTransverseMulticurve_congr h (fun i hi => ?_) he
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left] at hi ⊢; exact D₁.isTransverse.periodic hi
    | right i => rw [Fin.append_right] at hi ⊢; exact D₂.isTransverse.periodic hi

/-- **Unions.**  The diagram `D` is the union of `D₁` and `D₂` in the sense of the proofs exactly if
the official multicurves of `D₁` and `D₂` have a union and its points are those of `D`. -/
theorem isUnion_iff {D₁ D₂ D : CurveDiagram S} : D₁.IsUnion D₂ D ↔
    ∃ Z, (toTransverseMulticurve D₁).IsUnion (toTransverseMulticurve D₂) Z ∧
      Z.drawing = D.image := by
  have hdraw : ∀ {Z}, (toTransverseMulticurve D₁).IsUnion (toTransverseMulticurve D₂) Z →
      Z.drawing = D₁.image ∪ D₂.image := fun {Z} hZ => by
    rw [← drawing_toTransverseMulticurve, ← drawing_toTransverseMulticurve]
    ext p
    simp only [TransverseMulticurve.drawing, show Z.curves = _ from hZ, Multiset.mem_add,
      mem_iUnion, exists_prop, mem_union, or_and_right, exists_or]
  constructor
  · intro h
    have hZ : (toTransverseMulticurve D₁).IsUnion (toTransverseMulticurve D₂)
      ⟨_, isInGeneralPosition_iff.1 h.isInGeneralPosition⟩ := rfl
    exact ⟨_, hZ, by rw [hdraw hZ, h.1]⟩
  · rintro ⟨Z, hZ, hD⟩
    exact ⟨by rw [← hD, hdraw hZ],
      (isInGeneralPosition_iff.2 ((show Z.curves = _ from hZ) ▸ Z.transverse)).disjoint_directions⟩

end Published2.Links.MarkedSurface

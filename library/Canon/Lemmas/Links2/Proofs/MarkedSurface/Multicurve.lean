/-
The curves of a smooth curve diagram as an official multicurve.
-/
import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Skein.SimpleMulticurveClass

/-!
# Curve diagrams as multicurves

The proofs number the curves of a diagram on a marked surface and give each by a map of the line.
The official multicurves are multisets of curves.  Here the curves of a diagram are turned into a
multiset, and the strands of the two descriptions are matched.

## Main definitions and results

* `Published2.Links.MarkedSurface.markedCurve`: a curve of a diagram as an official curve;
* `Published2.Links.MarkedSurface.multicurve`: the multicurve of a diagram;
* `Published2.Links.MarkedSurface.multicurveIndex`: the numbering of its members;
* `Published2.Links.MarkedSurface.mem_multicurveStrands`: its strands.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open Canon.MarkedSurface (CurveDiagram paramDomain innerDomain endParam)
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

/-- The model plane of a marked surface has dimension two. -/
theorem finrank_plane : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] finrank_plane

variable {S : Canon.MarkedSurface}

/-- The parametrisation of an official curve: a loop keeps its parametrisation, and an arc is made
constant on both sides of the unit interval. -/
def extended (a : Bool) (c : ℝ → S.carrier) : ℝ → S.carrier :=
  bif a then fun t => c (projIcc 0 1 zero_le_one t) else c

/-- Nothing changes at the parameters of the curve. -/
theorem extended_apply {a : Bool} {c : ℝ → S.carrier} {t : ℝ} (ht : t ∈ paramDomain a) :
    extended a c t = c t := by
  cases a
  · rfl
  · exact congrArg c (congrArg Subtype.val (projIcc_of_mem zero_le_one ht))

variable (D : CurveDiagram S)

/-- The curve `i` of a diagram as an official curve. -/
def markedCurve (i : Fin D.numCurves) : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier) :=
  ⟨(!D.isArc i, extended (D.isArc i) (D.curve i)), by
    have hdom : MarkedCurve.domain (!D.isArc i) = paramDomain (D.isArc i) := by
      cases D.isArc i <;> simp [MarkedCurve.domain, paramDomain]
    have heq : ∀ t ∈ paramDomain (D.isArc i), extended (D.isArc i) (D.curve i) t = D.curve i t :=
      fun t ht => extended_apply ht
    refine ⟨fun h => ?_, fun h t => ?_, ?_, ?_, fun h => ?_, ?_⟩
    · have h' : D.isArc i = false := by simpa using h
      simp only [h', extended, cond_false]
      exact D.isTransverse.periodic h'
    · have h' : D.isArc i = true := by simpa using h
      simp [h', extended]
    · rw [hdom]
      exact (D.isTransverse.contMDiffOn i).congr heq
    · rw [hdom]
      intro t ht h0
      refine D.isTransverse.2.2.1 i t ht ?_
      rw [Canon.MarkedSurface.curveVelocityWithin, ← mfderivWithin_congr_of_mem heq ht]
      exact congrArg (fun f => f (1 : ℝ)) h0
    · have h' : D.isArc i = true := by simpa using h
      have hend : ∀ b, extended (D.isArc i) (D.curve i) (endParam b) ∈ (S.marked : Set S.carrier) :=
        fun b => by
          rw [heq _ (h' ▸ Canon.MarkedSurface.endParam_mem_paramDomain b)]
          exact D.isTransverse.end_mem_marked h' b
      exact ⟨hend false, hend true⟩
    · intro t ht
      have ht' : t ∈ innerDomain (D.isArc i) := by
        cases h : D.isArc i
        · trivial
        · simpa [h, innerDomain] using ht
      show extended (D.isArc i) (D.curve i) t ∉ _
      rw [heq t (Canon.MarkedSurface.innerDomain_subset _ ht')]
      exact D.isTransverse.notMem_marked ht'⟩

/-- The multicurve of a diagram: the multiset of its curves. -/
def multicurve : Multiset (MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) :=
  Finset.univ.val.map (markedCurve D)

open Classical in
/-- The members of the multicurve of a diagram are numbered like the curves of the diagram. -/
def multicurveIndex : Fin D.numCurves ≃ multicurve D :=
  (Equiv.ofBijective (fun i => Multiset.mkToType (Finset.univ.val : Multiset (Fin D.numCurves)) i
    ⟨0, Multiset.count_pos.2 (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => congrArg Sigma.fst h, fun ⟨i, k, hk⟩ => ⟨i, by
      obtain rfl : k = 0 :=
        Nat.lt_one_iff.1 (hk.trans_le (Multiset.nodup_iff_count_le_one.1 Finset.univ.nodup i))
      rfl⟩⟩).trans (Multiset.mapEquiv _ (markedCurve D))

open Classical in
/-- The member with the number `i` is the curve `i`. -/
theorem coe_multicurveIndex (i : Fin D.numCurves) : (multicurveIndex D i).1 = markedCurve D i :=
  Multiset.mapEquiv_apply _ _ _

variable {D}

/-- A loop is an official loop. -/
theorem loop_markedCurve (i : Fin D.numCurves) : (markedCurve D i).loop = !D.isArc i :=
  rfl

/-- The official curve has the parametrisation of the diagram. -/
theorem markedCurve_apply {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ paramDomain (D.isArc i)) :
    (markedCurve D i).toFun t = D.curve i t :=
  extended_apply ht

/-- Away from the marked points the strands of the multicurve of a diagram at a point `p` are the
inner parameters of the diagram at `p`, those of a loop being taken in one period. -/
theorem mem_multicurveStrands {p : S.carrier} (hp : p ∉ S.marked) {i : Fin D.numCurves} {t : ℝ} :
    (multicurveIndex D i, t) ∈ multicurveStrands (multicurve D) p ↔
      t ∈ innerDomain (D.isArc i) ∧ (D.isArc i = false → t ∈ Ico (0 : ℝ) 1) ∧
        D.curve i t = p := by
  show t ∈ MarkedCurve.params (multicurveIndex D i).1.loop ∧ (multicurveIndex D i).1.toFun t = p ↔ _
  rw [coe_multicurveIndex, loop_markedCurve]
  have hpar : t ∈ MarkedCurve.params (!D.isArc i) ↔
      t ∈ paramDomain (D.isArc i) ∧ (D.isArc i = false → t ∈ Ico (0 : ℝ) 1) := by
    cases D.isArc i <;> simp [MarkedCurve.params, paramDomain]
  rw [hpar]
  constructor
  · rintro ⟨⟨ht, hl⟩, h⟩
    rw [markedCurve_apply ht] at h
    refine ⟨(Canon.MarkedSurface.mem_innerDomain_or_eq_endParam ht).resolve_right ?_, hl, h⟩
    rintro ⟨hi, b, rfl⟩
    exact hp (h ▸ D.isTransverse.end_mem_marked hi b)
  · rintro ⟨ht, hl, h⟩
    have ht' := Canon.MarkedSurface.innerDomain_subset _ ht
    exact ⟨⟨ht', hl⟩, (markedCurve_apply ht').trans h⟩

end Published2.Links.MarkedSurface

end

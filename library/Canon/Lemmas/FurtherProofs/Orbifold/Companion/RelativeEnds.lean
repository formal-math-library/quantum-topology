/-
Connections on bundles over a four-orbifold which are the same on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends

/-!
# Related bundles on the ends

Two bundles over a four-orbifold with cylindrical ends are the same on the ends.  Then connections
which agree there have the same slices, curvatures and energies.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.curvature_eq`: the curvatures.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.slice_eq`: the slices.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.isSolutionAfter`: the equations of the
  slices.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.isSliceTermAfter_carryFamily`: families of
  perturbations.
-/

open scoped Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.IsRelative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {C : Set M} (h : F'.IsRelative F C) {A B : M → FormSpace}

section Curvature

variable [I.Boundaryless] {x : M} (hB : F.IsConnection B) (hBA : EqOn B A C) (hx : C ∈ 𝓝 x)
include h hB hBA hx

/-- **The curvatures** of connections which agree on `C`. -/
theorem curvature_eq (i j : Fin 4) : F'.curvature A i j x = F.curvature B i j x := by
  obtain ⟨K, hK, -, hKC, hF⟩ := h.exists_isIdentification
  have hxK : x ∈ (OpenPartialHomeomorph.ofSet Kᶜ hK.isOpen_compl).source :=
    fun h => disjoint_left.1 hKC h (mem_of_mem_nhds hx)
  rw [curvature_congr (eventually_of_mem hx fun y hy => (hBA hy).symm)]
  exact curvature_comp hF hxK (hB.1.isDiffAt x) i j

theorem hasSameCurvature : F'.HasSameCurvature F A B x :=
  ⟨.refl ℝ ℍ[ℝ], h.curvature_eq hB hBA hx⟩

end Curvature

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  (hW : ∀ x, 0 < W.time x → x ∈ C) {k : κ} {R t : ℝ}

/-- **The slices** of connections which agree on `C`. -/
theorem slice_eq (hBA : EqOn B A C) (ht : 0 < ε k * t) :
    ((h.ends W hW).toEnd k).slice A t = (W.toEnd k).slice B t :=
  funext fun y => congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ)
    (hBA (hW _ ((W.time_map k (p := (t, y)) ht).symm ▸ ht))).symm

variable [I.Boundaryless]

/-- **The equations of the slices** for connections which agree on `C`. -/
theorem isSolutionAfter (hB : F.IsConnection B) (hBA : EqOn B A C) (hR : 0 ≤ R)
    (hA : ((h.ends W hW).toEnd k).IsSolutionAfter A R) : (W.toEnd k).IsSolutionAfter B R :=
  fun t y ht i => by
    have ht' : 0 < ε k * t := hR.trans_lt ht
    have hx : C ∈ 𝓝 ((W.endAt k).map (t, y)) := mem_of_superset
      ((isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).mem_nhds
        ((W.time_map k (p := (t, y)) ht').symm ▸ ht' : 0 < W.time ((W.endAt k).map (t, y)))) hW
    have h1 := hA t y ht i
    rw [h.slice_eq hW hBA ht'] at h1
    exact (congrArg (PropertyP.selfDual · i + _)
      (funext₂ fun j m => (h.curvature_eq hB hBA hx j m).symm)).trans h1

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- **Families of perturbations** which are those of the slices far out. -/
theorem isSliceTermAfter_carryFamily (hC : IsClosed C) (hPC : P.IsWithin C) (hR : 0 ≤ R) {l : Λ}
    (hP : (W.toEnd k).IsSliceTermAfter (P.term l) R) :
    ((h.ends W hW).toEnd k).IsSliceTermAfter ((h.carryFamily hC hPC).term l) R :=
  fun A hA t y ht => by
    obtain ⟨B, hB, hBA⟩ := h.exists_eqOn hC hA
    rw [h.term_carryFamily hC hPC hB hA hBA, h.slice_eq hW hBA (hR.trans_lt ht)]
    exact hP B hB t y ht

end FurtherProofs.Orbifold.QuaternionBundle.IsRelative

/-
A free and proper action on quaternionic representations of a free group.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.LieGroup.QuaternionSwitch
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Quaternions act freely and properly on the representations with central centraliser

The group `ℍˣ ⧸ ℝˣ`, the rotation group, is compact and is not trivial.  So it acts properly by
conjugation on every set of representations, and freely on those whose centraliser is the centre.
For the free group on two letters the pair `(i, j)`, whose image is finite, is one of them.

## Main results

* `Goldman.actsFreelyProperlyModCenter_centralLocus_of_compact`: compact `G ⧸ Z(G)` acts freely
  and properly on the central locus.
* `Goldman.QuaternionFreePair.actsFreelyProperly`: the case of `ℍˣ` and the free group on two
  letters, with `Goldman.QuaternionFreePair.pair_mem_centralLocus` and
  `Goldman.QuaternionFreePair.one_notMem_centralLocus`.
-/

open scoped Topology Quaternion

noncomputable section

namespace Goldman

/-- A compact `G ⧸ Z(G)` acts freely and properly by conjugation on the representations whose
centraliser is the centre. -/
theorem actsFreelyProperlyModCenter_centralLocus_of_compact (π G : Type*) [Group π] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace (G ⧸ Subgroup.center G)] :
    ActsFreelyProperlyModCenter (centralLocus π G) := by
  refine ⟨fun q φ hφ => ?_, fun g φ hφ h => hφ g h, ?_⟩
  · induction q using QuotientGroup.induction_on with
    | H g =>
      intro h hh
      have hh' : (MulAut.conj (g⁻¹ * h * g)).toMonoidHom.comp φ = φ := by
        refine MonoidHom.ext fun t => ?_
        have e : h * (g * φ t * g⁻¹) * h⁻¹ = g * φ t * g⁻¹ := DFunLike.congr_fun hh t
        calc g⁻¹ * h * g * φ t * (g⁻¹ * h * g)⁻¹ = g⁻¹ * (h * (g * φ t * g⁻¹) * h⁻¹) * g := by
              group
          _ = φ t := by rw [e]; group
      have hz := Subgroup.mem_center_iff.1 (hφ _ hh')
      refine Subgroup.mem_center_iff.2 fun k => ?_
      have e := hz (g⁻¹ * k * g)
      calc k * h = g * ((g⁻¹ * k * g) * (g⁻¹ * h * g)) * g⁻¹ := by group
        _ = h * k := by rw [e]; group
  let _ := homTopology π G
  have : T2Space (π →* G) := Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, DFunLike.coe_injective⟩
  refine isProperMap_of_comp_of_t2 (g := Prod.snd) ?_ continuous_snd
    isProperMap_snd_of_compactSpace
  refine Continuous.prodMk (continuous_induced_rng.2 ?_) continuous_snd
  show Continuous fun x : (G ⧸ Subgroup.center G) × centralLocus π G => conjModCenter x.1 x.2.1
  refine (QuotientGroup.isOpenQuotientMap_mk.prodMap
    IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2 ?_
  refine continuous_induced_rng.2 (continuous_pi fun γ => ?_)
  show Continuous fun z : G × centralLocus π G => z.1 * z.2.1 γ * z.1⁻¹
  have hv : Continuous fun z : G × centralLocus π G => (z.2.1 : π → G) :=
    (continuous_induced_dom (f := fun φ : π →* G => (φ : π → G))).comp
      ((continuous_subtype_val (p := fun φ => φ ∈ centralLocus π G)).comp continuous_snd)
  exact (continuous_fst.mul ((continuous_apply (A := fun _ : π => G) γ).comp hv)).mul
    continuous_fst.inv

namespace QuaternionFreePair

open QuaternionSwitch (genI genJ)

theorem genI_ne_zero : genI ≠ 0 := fun h => by
  simpa [genI] using congrArg QuaternionAlgebra.imI h

theorem genJ_ne_zero : genJ ≠ 0 := fun h => by
  simpa [genJ] using congrArg QuaternionAlgebra.imJ h

/-- The representation of the free group on two letters with values `i` and `j`. -/
def pair : FreeGroup (Fin 2) →* ℍ[ℝ]ˣ :=
  FreeGroup.lift ![Units.mk0 genI genI_ne_zero, Units.mk0 genJ genJ_ne_zero]

/-- A unit that commutes with `i` and with `j` is real. -/
theorem eq_re_of_commute {x : ℍ[ℝ]} (hI : x * genI = genI * x) (hJ : x * genJ = genJ * x) :
    x = (x.re : ℍ[ℝ]) := by
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have c1 := congrArg QuaternionAlgebra.imK hI
  have c2 := congrArg QuaternionAlgebra.imJ hI
  have c3 := congrArg QuaternionAlgebra.imK hJ
  simp [hi, hj] at c1 c2 c3
  ext <;> simp <;> linarith

/-- A real unit is central. -/
theorem mem_center_of_eq_re {u : ℍ[ℝ]ˣ} (h : (u : ℍ[ℝ]) = ((u : ℍ[ℝ]).re : ℍ[ℝ])) :
    u ∈ Subgroup.center ℍ[ℝ]ˣ :=
  Subgroup.mem_center_iff.2 fun g => Units.ext (by
    rw [Units.val_mul, Units.val_mul, h]
    exact (Quaternion.coe_commutes _ _).symm)

/-- The centraliser of `(i, j)` is the centre, although its image is finite. -/
theorem pair_mem_centralLocus : pair ∈ centralLocus (FreeGroup (Fin 2)) ℍ[ℝ]ˣ := by
  intro h hh
  have hc : ∀ i : Fin 2, h * pair (FreeGroup.of i) = pair (FreeGroup.of i) * h := fun i => by
    have e : h * pair (FreeGroup.of i) * h⁻¹ = pair (FreeGroup.of i) :=
      DFunLike.congr_fun hh (FreeGroup.of i)
    conv_rhs => rw [← e, inv_mul_cancel_right]
  refine mem_center_of_eq_re (eq_re_of_commute ?_ ?_)
  · simpa [pair] using congrArg Units.val (hc 0)
  · simpa [pair] using congrArg Units.val (hc 1)

theorem unit_genI_notMem_center :
    Units.mk0 genI genI_ne_zero ∉ Subgroup.center ℍ[ℝ]ˣ := fun h => by
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have e0 := congrArg Units.val (Subgroup.mem_center_iff.1 h (Units.mk0 genJ genJ_ne_zero))
  rw [Units.val_mul, Units.val_mul, Units.val_mk0, Units.val_mk0] at e0
  have e := congrArg QuaternionAlgebra.imK e0
  simp [hi, hj] at e
  norm_num at e

/-- The trivial representation is not in the locus, so the centraliser condition is not empty. -/
theorem one_notMem_centralLocus :
    (1 : FreeGroup (Fin 2) →* ℍ[ℝ]ˣ) ∉ centralLocus (FreeGroup (Fin 2)) ℍ[ℝ]ˣ := fun h =>
  unit_genI_notMem_center (h _ (MonoidHom.ext fun γ => by simp))

/-- The group that acts is not trivial. -/
theorem nontrivial_quotient : Nontrivial (ℍ[ℝ]ˣ ⧸ Subgroup.center ℍ[ℝ]ˣ) :=
  ⟨⟨QuotientGroup.mk (Units.mk0 genI genI_ne_zero), 1, fun h =>
    unit_genI_notMem_center ((QuotientGroup.eq_one_iff _).1 h)⟩⟩

/-- The quotient of the quaternions by their centre is compact: the unit sphere maps onto it. -/
theorem compactSpace_quotient : CompactSpace (ℍ[ℝ]ˣ ⧸ Subgroup.center ℍ[ℝ]ˣ) := by
  let f : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]ˣ := fun q => Units.mk0 q.1 fun h => by
    simpa [h] using q.2
  have hf : Continuous f :=
    (Units.isOpenEmbedding_val.toIsEmbedding.toIsInducing.continuous_iff).2 continuous_subtype_val
  have hsurj : Function.Surjective fun q => (QuotientGroup.mk (f q) :
      ℍ[ℝ]ˣ ⧸ Subgroup.center ℍ[ℝ]ˣ) := by
    intro z
    induction z using QuotientGroup.induction_on with
    | H u =>
      have hu : ‖(u : ℍ[ℝ])‖ ≠ 0 := norm_ne_zero_iff.2 u.ne_zero
      refine ⟨⟨‖(u : ℍ[ℝ])‖⁻¹ • (u : ℍ[ℝ]), by simp [norm_smul, hu]⟩, QuotientGroup.eq.2 ?_⟩
      refine mem_center_of_eq_re ?_
      have e : ((f ⟨‖(u : ℍ[ℝ])‖⁻¹ • (u : ℍ[ℝ]), by simp [norm_smul, hu]⟩)⁻¹ * u : ℍ[ℝ]ˣ).val =
          (‖(u : ℍ[ℝ])‖ : ℍ[ℝ]) := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val]
        show (‖(u : ℍ[ℝ])‖⁻¹ • (u : ℍ[ℝ]))⁻¹ * (u : ℍ[ℝ]) = _
        rw [← Quaternion.coe_mul_eq_smul, mul_inv_rev, mul_assoc,
          ← Quaternion.coe_inv, inv_inv, Quaternion.coe_commutes, ← mul_assoc,
          inv_mul_cancel₀ u.ne_zero, one_mul]
      rw [e]
      simp
  refine ⟨?_⟩
  rw [← hsurj.range_eq]
  exact isCompact_range (QuotientGroup.continuous_mk.comp hf)

/-- **A free proper action.**  The rotation group acts freely and properly on the representations
of the free group on two letters in `ℍˣ` whose centraliser is the centre. -/
theorem actsFreelyProperly :
    ActsFreelyProperlyModCenter (centralLocus (FreeGroup (Fin 2)) ℍ[ℝ]ˣ) :=
  haveI := compactSpace_quotient
  actsFreelyProperlyModCenter_centralLocus_of_compact _ _

end QuaternionFreePair

end Goldman

end

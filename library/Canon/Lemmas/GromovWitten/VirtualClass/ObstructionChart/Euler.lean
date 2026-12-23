/-
Euler classes of the charts of an obstruction theory.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Basic

/-!
# Euler classes of the charts of an obstruction theory

A chart of an obstruction theory has bundles of deformations and of obstructions over an orbifold of
fixed points.  The virtual class of the chart is the integral over this orbifold of the values of
the equivariant classes, times the Euler class of the obstructions, divided by that of the
deformations.

## Main results

* `GromovWitten.map_seqLineMap`: the class of the lines of sequences pulls back to its multiple.
* `GromovWitten.ObstructionChart.smul_apply`: the points of the chart are fixed.
* `GromovWitten.ObstructionChart.stretch_mul_euler`: the Euler classes and the virtual class.
-/

open Set Topology AlgebraicTopology StableMappingClass StableMappingClass.Recon
  StableMappingClass.Moduli OpenCochains Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- **Powers of the lines of sequences**: the class of the lines pulls back to its multiple, for
every map of the sequences on which the scalars act by a power. -/
theorem map_seqLineMap {n : ℤ} {ν : C(NonzeroSeq, NonzeroSeq)}
    (hν : ∀ (t : ℂˣ) v, ν (t • v) = t ^ n • ν v) :
    singularCohomologyB.map ℂ ℂ 2 (seqLineMap hν) seqClass = (n : ℂ) • seqClass := by
  obtain ⟨ν', hν', h'⟩ := exists_seqPow (-n)
  have hmul : ∀ (t : ℂˣ) v, seqMul.comp (ν.prodMk ν') (t • v) =
      t ^ (n + -n) • seqMul.comp (ν.prodMk ν') v := fun t v => by
    rw [zpow_add]
    exact (congrArg seqMul (Prod.ext (hν t v) (hν' t v))).trans (seqMul_smul _ _ _ _)
  let g : C(SeqLine, NonzeroSeq) :=
    ⟨Quotient.lift (fun a : Still Unit × (Unit → NonzeroSeq) => seqMul (ν (a.2 ()), ν' (a.2 ())))
      fun a b hab => by
        obtain ⟨t, rfl⟩ := hab
        refine (hmul (t.1 ()) (b.2 ())).trans ?_
        rw [add_neg_cancel, zpow_zero, one_smul]
        rfl,
      Continuous.quotient_lift (by fun_prop) _⟩
  have h := map_seqLineMap_mul hν hν' hmul
  let j : C(NonzeroSeq, Still Unit × (Unit → NonzeroSeq)) :=
    ⟨fun e => ((), fun _ => e), by fun_prop⟩
  rw [h', show seqLineMap hmul = toHomotopyQuotient.comp (j.comp g) from
    ContinuousMap.ext fun u => by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
      rfl, ← singularCohomologyB.map_map, map_toHomotopyQuotient_coordinateClass, map_zero,
    Int.cast_neg, neg_smul] at h
  exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h.symm)

namespace ObstructionChart

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}
  {aut : M → ℕ} {chart : B → OrbifoldChart D B} {i : C(B, M)} (K : ObstructionChart aut chart i)

include K in
/-- The points of the chart are fixed. -/
theorem smul_apply (t : Unit → ℂˣ) (b : B) : t • i b = i b := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t () : ℂ) K.power_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow K.power_pos.ne'] at hs
    exact (t ()).ne_zero hs.symm
  have ht : t = (fun _ => Units.mk0 s hs0) ^ K.power := funext fun _ => Units.ext hs.symm
  rw [← K.toSpace_zero b, ht, ← K.toSpace_smul]
  exact congrArg K.toSpace (Subtype.ext (K.action.act_zero _ b))

/-- The section is zero on the zero vectors. -/
theorem toFun_zero (b : B) : K.toFun (K.deformations.zero b) = K.obstructions.zero b := by
  obtain ⟨U, -, hU⟩ := K.exists_isOpen
  obtain ⟨b', hb⟩ := ((hU _).1 (K.zero_mem b)).2
  have h := K.proj_toFun (K.deformations.zero b)
  rw [← hb, K.obstructions.proj_zero, K.deformations.proj_zero] at h
  rw [← hb, h]

/-- The zero vectors as zeros of the section, on the homotopy quotients. -/
def borelZero : C(HomotopyQuotient Unit (Still B), HomotopyQuotient Unit K.domain) :=
  homotopyQuotientMap (P := Still B) (P' := K.domain) id
    ⟨fun b => ⟨K.deformations.zero b, K.zero_mem b⟩,
      K.deformations.zero.continuous.subtype_mk _⟩
    fun t b => Subtype.ext (K.action.act_zero (t ()) b).symm

/-- The zero vectors as deformations. -/
theorem borelInclusion_comp_borelZero :
    K.borelInclusion.comp K.borelZero = K.action.borelZero :=
  homotopyQuotient_ext fun _ => rfl

/-- The zero vectors as objects. -/
theorem borelToSpace_comp_borelZero (h : ∀ (t : ℂˣ) v, seqPow K.power (t • v) =
      t ^ (K.power : ℤ) • seqPow K.power v) :
    K.borelToSpace.comp K.borelZero =
      (GromovWitten.borelInclusion i K.smul_apply).comp (powerMap (.id B) h) :=
  homotopyQuotient_ext fun p => congrArg (fun x => toHomotopyQuotient (ι := Unit) (P := M)
    (x, fun j => seqPow K.power (p.2 j))) (K.toSpace_zero p.1)

/-- The section on the zero vectors. -/
theorem borelMap_comp_borelZero :
    K.borelMap.comp K.action.borelZero = K.obstructionAction.borelZero :=
  homotopyQuotient_ext fun p => congrArg (fun x => toHomotopyQuotient (ι := Unit)
    (P := K.obstructionAction.Space) (x, p.2)) (K.toFun_zero p.1)

variable [CompactSpace B] [Nonempty B]

/-- **The class of the base** in `GromovWitten.ObstructionChart.HasClass`: times the Euler class of
the deformations it is the value of `x` on the fixed points times that of the obstructions. -/
theorem stretch_mul_euler {k l : ℕ} {x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ k}
    {w : singularCochain (HomotopyQuotient Unit K.action.Space) ℂ k}
    {b : singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ l}
    {S : Set (HomotopyQuotient Unit K.action.Space)} {U : Set (HomotopyQuotient Unit K.domain)}
    (hN : k + 2 * K.obstructionRank = l + 2 * K.rank) (hw : w ∈ relativeCocycles ℂ _ ℂ S k)
    (hx : singularCochainMap ℂ ℂ k K.borelInclusion w -
      singularCochainMap ℂ ℂ k K.borelToSpace x.1 ∈ relativeCoboundaries ℂ _ ℂ U k)
    (h : IsCup S K.nonzeros w (singularCochainMap ℂ ℂ (2 * K.obstructionRank) K.borelMap
        K.obstructionAction.thomCochain)
      (cochainCupAux (LinearMap.mul ℂ ℂ) l (2 * K.rank) (k + 2 * K.obstructionRank)
        (singularCochainMap ℂ ℂ l K.action.borelProj b.1) K.action.thomCochain)) :
    stretch B K.power (fixedPullback i K.smul_apply
        (ComplexCohomology.of k (Submodule.Quotient.mk x))) * K.obstructionAction.euler =
      toPolynomial B (ComplexCohomology.of l (Submodule.Quotient.mk b)) * K.action.euler := by
  have hν : ∀ (t : ℂˣ) v, seqPow K.power (t • v) = t ^ (K.power : ℤ) • seqPow K.power v :=
    fun t v => Subtype.ext ((smul_pow (t : ℂ) v.1 K.power).trans (by
      rw [zpow_natCast]
      rfl))
  let w₀ := singularCocycleMap ℂ ℂ k K.action.borelZero ⟨w, hw.2⟩
  let eE := singularCocycleMap ℂ ℂ (2 * K.rank) K.action.borelZero
    ⟨K.action.thomCochain, K.action.thomCochain_mem.2⟩
  let eO := singularCocycleMap ℂ ℂ (2 * K.obstructionRank) K.obstructionAction.borelZero
    ⟨K.obstructionAction.thomCochain, K.obstructionAction.thomCochain_mem.2⟩
  obtain ⟨u, hu, hu'⟩ := exists_of_mul_of_mk rfl w₀ eO
  obtain ⟨v, hv, hv'⟩ := exists_of_mul_of_mk hN.symm b eE
  have h1 := h.map K.action.borelZero (mapsTo_empty _ _) (mapsTo_empty _ _)
  rw [IsCup, triadCoboundaries_self, ← mem_singularCoboundariesB_iff,
    singularCochainMap_cochainCupAux, singularCochainMap_comm (g' := .id _) (f' := .id _)
      (by exact K.action.borelProj_comp_borelZero), singularCochainMap_comm
        (g' := K.obstructionAction.borelZero) (f' := .id _) (by exact K.borelMap_comp_borelZero),
    singularCochainMap_id, singularCochainMap_id] at h1
  have h2 : ComplexCohomology.of k (Submodule.Quotient.mk w₀) = ComplexCohomology.pullback
      (powerMap (.id B) hν) (ComplexCohomology.pullback (GromovWitten.borelInclusion i K.smul_apply)
        (ComplexCohomology.of k (Submodule.Quotient.mk x))) := by
    rw [pullback_pullback, ← K.borelToSpace_comp_borelZero hν]
    refine Eq.trans (congrArg _ (Eq.trans ?_ (singularCohomologyB.map_mk ..).symm))
      (pullback_of _ k (Submodule.Quotient.mk x)).symm
    refine singularCohomologyB.mk_eq_mk_iff.2 ?_
    have h2 := Orbibundle.singularCochainMap_mem_singularCoboundaries K.borelZero hx
    rw [map_sub, singularCochainMap_comm (f' := .id _) (g' := K.action.borelZero)
      (by exact K.borelInclusion_comp_borelZero), singularCochainMap_id] at h2
    refine mem_of_eq_of_mem (congrArg (_ - ·) ?_) h2
    exact LinearMap.congr_fun (singularCochainMap_comp (R := ℂ) (A := ℂ) k K.borelToSpace
      K.borelZero) x.1
  have h3 : ComplexCohomology.of k (Submodule.Quotient.mk w₀) *
      ComplexCohomology.of (2 * K.obstructionRank) (Submodule.Quotient.mk eO) =
        ComplexCohomology.of l (Submodule.Quotient.mk b) *
          ComplexCohomology.of (2 * K.rank) (Submodule.Quotient.mk eE) := by
    rw [hu', hv']
    refine congrArg _ (singularCohomologyB.mk_eq_mk_iff.2 ?_).symm
    rw [hu, hv]
    exact h1
  have h4 := congrArg (toPolynomial B) h3
  rw [map_mul, map_mul, h2, ← ofPolynomial_toPolynomial (ComplexCohomology.pullback
    (GromovWitten.borelInclusion i K.smul_apply) _), toPolynomial_pullback_powerMap
      (map_seqLineMap hν), show (ComplexCohomology.pullback (.id B)).toRingHom = .id _ from
        congrArg AlgHom.toRingHom (singularCohomologyRingMap_id ..), Polynomial.map_id] at h4
  exact h4

end ObstructionChart

end GromovWitten

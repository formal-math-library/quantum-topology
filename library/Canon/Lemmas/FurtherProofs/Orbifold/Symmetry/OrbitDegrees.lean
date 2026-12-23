/-
The numbers of solutions modulo automorphisms keep the degrees.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptSigns

/-!
# Solutions keep the degrees

The generators at the ends of a bordism are counted modulo groups of automorphisms.  All generators
in an orbit have the same degree.  If there is an isolated solution on the bordism with limits in
given orbits, the degrees of the orbits at the incoming ends and at the outgoing ends have the same
sum.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.Symmetry.degree_orbit`: the degree of an orbit.
* `FurtherProofs.Orbifold.Bordism.IsOrbitCount.sum_degree_eq`: the numbers of solutions.
-/

open scoped Manifold
open FurtherProofs.InstantonKnot (corner_bordered isInvertible_bordered)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The degree of an orbit** is that of its generators. -/
theorem FloerSlice.Symmetry.degree_orbit {N : FloerSlice} (S : N.Symmetry) (x : N.Generator) :
    S.degree (SliceDatum.orbit S.group x) = N.degree x := by
  refine congrArg (Quot.lift N.degree ?_) (Quot.out_eq _)
  rintro _ _ ⟨u, hu, c, h, A, B, rfl, rfl, hAB⟩
  obtain ⟨a, b, g, hg⟩ := (S.isSymmetryGroup.isFreeSymmetry h hu).exists_isAction h N.isRegular
    (S.isKeptBy hu)
  obtain ⟨hB, h1⟩ := hg.apply_inl A
  rw [← S.degree_inl, ← S.degree_inl, ← hg.degree_eq, h1]
  exact congrArg (fun B => S.signs.degree (.inl B)) (Subtype.ext hAB)

namespace Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {X : Bordism N N'} {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry}
  {a : X.OrientingForm S S'} {r : ι → ℕ} {r' : κ → ℕ} {c : OrbitEntries S S'}

/-- **The numbers of solutions** keep the degrees. -/
theorem IsOrbitCount.sum_degree_eq (h : X.IsOrbitCount r r' a c) {s t} (hc : c s t ≠ 0) :
    ∑ i, (S i).degree (s i) = ∑ k, (S' k).degree (t k) := by
  classical
  obtain ⟨-, -, m, w, P, o, -, -, hP, -, -, -, ⟨σ, hσ, -⟩, rfl⟩ := h
  -- an isolated solution with limits in the orbits
  obtain ⟨z, hz⟩ := not_forall.1 fun h => hc (finsum_eq_zero_of_forall_eq_zero h)
  have hR := of_not_not fun h => hz (if_neg h)
  obtain ⟨hs, x, hx, hA⟩ := z.out.2
  -- a transform of it tends to critical connections
  obtain ⟨B, g, rfl, hF, hB⟩ :=
    QuaternionBundle.Ends.exists_gaugeTransform_mem_near hs.isField hA
  have hC := m.bundle.theory.isCondition_of_subsingleton
    fun (_ : Unit) (_ : X.Space → FormSpace) => ()
  obtain ⟨L, hL, hi⟩ := Problem.IsRegular.of_isGaugeEquivalent (P.isGaugeInvariant_problem hC)
    hs.isField hF ⟨_, QuaternionBundle.inv_mem_gaugeGroup g.1.2, rfl⟩ hR
  have h1 := hσ.hasParity (fun e => .inl (B e)) (hP.isCylindrical.metricAt ())
    (((corner_bordered L).trans (Family.fst_comp_eq_fieldOperator hL hF)).symm ▸
      hP.isCylindrical.operator_mem_labelClass hF hB) (isInvertible_bordered hi)
  -- its degree is the sum of the degrees of the orbits
  have h2 (i : ι) : (S i).signs.degree (.inl (B (.inl i))) = (S i).degree (s i) :=
    ((S i).degree_inl _).trans (((S i).degree_orbit _).symm.trans (congrArg _ (hx (.inl i))))
  have h3 (k : κ) : (S' k).signs.degree (.inl (B (.inr k))) = (S' k).degree (t k) :=
    ((S' k).degree_inl _).trans (((S' k).degree_orbit _).symm.trans (congrArg _ (hx (.inr k))))
  simp only [Module.finrank_zero_of_subsingleton, add_zero, Nat.cast_zero,
    Fintype.sum_sum_type] at h1
  simp only [← h2, ← h3]
  exact CharTwo.add_eq_zero.1 h1.symm

end Bordism

end FurtherProofs.Orbifold

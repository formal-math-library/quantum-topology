/-
A representation of a closed surface group and a divisor without polar endomorphisms.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Endomorphism
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Extension
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Representation

/-!
# A Heisenberg point with a general divisor

On the conjugate of the curve of a point of Teichmüller space of genus `g` there are an irreducible
flat unitary bundle and `g - 1` points such that the bundle has no traceless endomorphism, other
than zero, that is holomorphic but for at most simple poles at these points.

## Main results

* `LaszloVacuum.exists_heisenberg`
-/

open Complex Set Filter Topology Module FlatConnection UpperHalfPlane
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful QuantumRep.SUn LaszloRoute
open FurtherProofs.LaszloSection
open scoped MatrixGroups

noncomputable section

namespace LaszloVacuum

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **A Heisenberg point with a general divisor.** -/
theorem exists_heisenberg (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h) :
    ∃ (ρ : IrreducibleRep g N 0) (q : Fin (g - 1) → ℍ),
      (∀ l, (q l : ℂ) ∉ markedOrbit (mirrorMarking h)) ∧
      (∀ l l' y, mirrorMarking h y • q l = q l' → l = l') ∧
      HasNoPolarEndomorphism (mirrorMarking h) (Rep.value ρ.1) q := by
  have hι := isProperCocompact_mirrorHom hg hh
  have hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (mirrorHom h γ) z = z → γ = 1 :=
    fun γ z hz => eq_one_of_moebius_eq_self hι (fun _ => isOfFinOrder_relatorGroup hg) hz
  have := hι.countable
  obtain ⟨ω, A, B, hAB⟩ := exists_isHeisenbergPair (N := N) (by omega)
  obtain ⟨u, rfl⟩ : ∃ u : Circle, (u : ℂ) = ω := ⟨⟨ω, mem_sphere_zero_iff_norm.2
    (Complex.norm_eq_one_of_pow_eq_one hAB.isPrimitiveRoot.pow_eq_one hAB.pos.ne')⟩, rfl⟩
  have hu : IsPrimitiveRoot u N := IsPrimitiveRoot.of_map_of_injective (f := Circle.coeHom)
    hAB.isPrimitiveRoot Circle.coe_injective
  have hi : (⟨0, by omega⟩ : Fin g) ≠ ⟨1, by omega⟩ := by simp
  set i₀ : Fin g := ⟨0, by omega⟩
  set i₁ : Fin g := ⟨1, by omega⟩
  obtain ⟨ρ, hρ⟩ := exists_tuple_eq_heisenbergTuple hi hAB
  obtain ⟨l, hlen, hlU, hlp, hlg⟩ := exists_general_points hι hfree
    (X := {p : Fin N × Fin N // ¬(p.1.1 = 0 ∧ p.2.1 = 0)})
    (F := fun p => heisenbergPhase i₀ i₁ u p.1.1 p.1.2)
    (fun p => heisenbergPhase_ne_one hi hu p.1.1.2 p.1.2.2 p.2)
    (countable_setOf_exists_moebius (mirrorHom h) Complex.I) (g - 1) (by
      rw [finrank_differentials hι]
      omega)
  let q : Fin (g - 1) → ℍ := fun i =>
    ⟨l.get (Fin.cast hlen.symm i), (hlU _ (List.get_mem l _)).1⟩
  refine ⟨ρ, q, fun i => ?_, fun i j y hy => ?_, fun f hf => ?_⟩
  · refine (notMem_markedOrbit_iff hg hh _).2 fun γ hγ => ?_
    exact (hlU _ (List.get_mem l _)).2 ⟨γ, hγ⟩
  · by_contra hij
    obtain ⟨γ, hγ⟩ := (exists_mirrorMarking_smul_iff hg hh).1 ⟨y, hy⟩
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact List.pairwise_iff_get.1 hlp (Fin.cast hlen.symm i) (Fin.cast hlen.symm j) hlt
        (exists_moebius_symm (hlU _ (List.get_mem l _)).1 ⟨γ, hγ⟩)
    · exact List.pairwise_iff_get.1 hlp (Fin.cast hlen.symm j) (Fin.cast hlen.symm i) hlt ⟨γ, hγ⟩
  intro z hz hzq
  have hP := markedPoles_subset q
  have hoff := fun z : ℍ => mem_offOrbits_iff (q := q) hg hh z
  have hql : ∀ i, (q i : ℂ) ∈ l := fun i => List.get_mem l _
  obtain ⟨n, hnI, hnq, -⟩ := exists_poleOrder (q := q) (mirrorHom h) fun i hi =>
    (hlU _ (hql i)).2 ⟨1, by rw [map_one, moebius_one (hP (Or.inl rfl)), hi]⟩
  refine eq_zero_of_trace_eq_zero hAB (hf.trace_eq_zero z hz hzq) fun j hj k hk hjk => ?_
  set B' : Matrix (Fin N) (Fin N) ℂ := star (A.1 ^ j * B.1 ^ k)
  have htr : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      ∑ p : Fin N × Fin N, B' p.2 p.1 * M p.1 p.2 = (M * B').trace := fun M => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm]
  have hpol := (hf.isPolarTuple hg hh hnI hnq).sum_mul fun p => B' p.2 p.1
  simp only [htr] at hpol
  refine (hlg ⟨(⟨j, hj⟩, ⟨k, hk⟩), hjk⟩).eq_zero hι (fun p hp => (hlU p hp).1)
    ((finite_range _).insert _) hP ?_ hpol (fun γ => forall_apply_moebius
      (f := fun w => (f w * B').trace) (F := heisenbergPhase i₀ i₁ u j k)
        (PresentedGroup.closure_range_of _) hP ?_ γ) ((hoff z).2 ⟨hz, hzq⟩)
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [hnI]
      exact listDivisor_nonneg l _
    · rw [hnq]
      exact one_le_listDivisor (hql i) (q i).im_pos
  · rintro _ ⟨x, rfl⟩ w hw
    have h1 := (hoff ⟨w, hw.1⟩).1 hw
    have h2 := hf.map_generator x ⟨w, hw.1⟩ h1.1 h1.2
    rw [show Rep.value ρ.1 x = (heisenbergTuple i₀ i₁ A B x).1 from
      congrArg Subtype.val (congrFun hρ x), ← mirrorHom_of hg hh, ← moebius_coe] at h2
    exact (congrArg (fun M => (M * B').trace) h2).trans (trace_conj_heisenbergTuple hAB x _ j k)

end LaszloVacuum

end

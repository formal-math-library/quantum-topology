/-
Sections over the torus of a Heisenberg representation that vanish at this representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergIndependence
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.ResonantValues
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusPair

/-!
# Sections that vanish at a Heisenberg representation

On the torus of a Heisenberg representation the entries off the diagonal of a periodic holomorphic
field are sections of a bundle of one-forms with phases on a covering of the surface.  If the
factors of such a section are not the phases of one of countably many points, and if it vanishes at
the Heisenberg representation, it is zero.

## Main results

* `FurtherTheory.Faithful.IsHeisenberg.exists_form_ne`: the components of the permuted forms are not
  always equal.
* `FurtherTheory.Faithful.IsHeisenberg.exists_countable_section`
-/

open Complex FlatConnection Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} [NeZero n] {d : ZMod n} {k : Fin g} {ρ₀ : IrreducibleRep g n d}
  {ι : RelatorGroup g →* SL(2, ℝ)} {i j : Fin n}

variable (hρ : IsHeisenberg k ρ₀) (hg : 2 ≤ g) (hd : IsUnit d) (h : IsProperCocompact ι)
  (T : InducedTorus ι (rotationHom n (k, 1)) ρ₀)

include hρ hg hd h

/-- **The components of the permuted forms** are not always equal. -/
theorem IsHeisenberg.exists_form_ne (hij : i ≠ j) :
    ∃ v, ∃ z ∈ upperHalfPlaneSet, (T.form v).1 z i ≠ (T.form v).1 z j := by
  by_contra! h0
  have hH := fun γ => mem_ker_rotationHom (k, 1) γ i
  have hj := fun γ hγ => (mem_ker_rotationHom (k, 1) γ j).1 hγ
  obtain ⟨t, ht⟩ := exists_rotationHom_eq (k, 1) j i
  obtain ⟨B, hB, hxB⟩ := hρ.exists_countable hg hd h hij hH ht
    (T.isMonomial.coe_entryPhase (fun γ => (hH γ).1) hj)
  obtain ⟨x, hx, hxB'⟩ := exists_notMem_of_countable hB
  have hc : ∀ v, ∀ y ∈ upperHalfPlaneSet, T.potential v y i - T.potential v y j = 0 :=
    fun v y hy => eqOn_of_hasDerivAt (F := fun z => T.potential v z i - T.potential v z j)
      (G := fun _ => 0) (q := fun _ => 0) (fun z hz => ((T.hasDerivAt_potential v hz i).sub
        (T.hasDerivAt_potential v hz j)).congr_deriv (sub_eq_zero.2 (h0 v z hz)))
      (fun z _ => hasDerivAt_const z 0) (by simp [InducedTorus.potential, potential_I]) hy
  obtain ⟨S, -, hS, -⟩ := hxB x hx hxB' upperHalfPlaneSet hx fun y hy => ⟨hy,
    T.isPartner_of_phaseAt hg h hH (exists_rotationHom_eq (k, 1) i) ht hx hy fun l _ => by
      rw [phaseAt, phaseAt, hc l y hy, hc l x hx]⟩
  have : Countable (RelatorGroup g) := (PresentedGroup.mk_surjective _).countable
  obtain ⟨y, hy, hyS⟩ := exists_notMem_of_countable (S.countable_toSet.biUnion fun z _ =>
    countable_setOf_exists_moebius (ι.comp (rotationHom n (k, 1)).ker.subtype) z)
  obtain ⟨z, hz, h1⟩ := hS y hy
  exact hyS (mem_biUnion hz h1)

/-- **Sections that vanish at a Heisenberg representation** are zero if their factors are not the
phases of one of countably many points. -/
theorem IsHeisenberg.exists_countable_section
    {R : Fin n → Fin n → (Fin T.dim → ℂ) → (rotationHom n (k, 1)).ker →* ℂ}
    (hR : ∀ i j a w (hw : PresentedGroup.mk _ w ∈ (rotationHom n (k, 1)).ker), R i j a ⟨_, hw⟩ =
      (T.rep a).holonomy w i i * conj ((T.rep a).holonomy w j j)) :
    ∃ B : Set ℂ, B.Countable ∧ ∀ i j, i ≠ j → ∀ ψ : (Fin T.dim → ℂ) → ℂ,
      (∀ l ∈ T.lattice, ‖ψ l‖ = 1) → (∀ y ∈ upperHalfPlaneSet, y ∈ B →
        ¬IsResonant T.lattice (fun a z => T.potential a z i - T.potential a z j) ψ y) →
      ∀ f, IsTorusSection (ι.comp (rotationHom n (k, 1)).ker.subtype) T.lattice
        (fun a z => T.potential a z i - T.potential a z j) (R i j) ψ f →
      (∀ z ∈ upperHalfPlaneSet, f 0 z = 0) → ∀ a, ∀ z ∈ upperHalfPlaneSet, f a z = 0 := by
  have hH := mem_ker_rotationHom (n := n) (k, 1)
  have := finiteIndex_of_stabilizer fun γ => hH γ 0
  have hpc := isProperCocompact_comp_subtype h (rotationHom n (k, 1)).ker
  have hi := fun i γ hγ => (hH γ i).1 hγ
  have htr := exists_rotationHom_eq (n := n) (k, 1)
  choose t ht using id htr
  choose! B hB hxB using fun i j (hij : i ≠ j) => hρ.exists_countable hg hd h hij
    (fun γ => hH γ i) (ht j i) (T.isMonomial.coe_entryPhase (hi i) (hi j))
  choose! v x hx hv using fun i j (hij : i ≠ j) => hρ.exists_form_ne hg hd h T hij
  refine ⟨⋃ (i) (j) (_ : i ≠ j), B i j ∪
    {z ∈ upperHalfPlaneSet | (T.form (v i j)).1 z i - (T.form (v i j)).1 z j = 0},
    countable_iUnion fun i => countable_iUnion fun j => countable_iUnion fun hij =>
      (hB i j hij).union (countable_setOf_eq_zero (((differentiableOn_component _ i).sub
        (differentiableOn_component _ j)).analyticOnNhd isOpen_upperHalfPlaneSet) (hx i j hij)
        (sub_ne_zero.2 (hv i j hij))), fun i j hij ψ hψ hψB f hf h0 a z hz => ?_⟩
  replace hψB := fun y hy hyB => hψB y hy (mem_iUnion₂.2 ⟨i, j, mem_iUnion.2 ⟨hij, hyB⟩⟩)
  have hRT : R i j = fun a =>
      Circle.coeHom.comp ((T.isMonomial_rep a).entryPhase (hi i) (hi j)) :=
    funext fun a => MonoidHom.ext fun ⟨γ, hγ⟩ => by
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
      rw [hR]
      exact ((T.isMonomial_rep a).coe_entryPhase (hi i) (hi j) w hγ).symm
  have hT := T.isTorusFamily (fun γ => hH γ i) (hi j) hij
  rw [← hRT] at hT
  by_cases hr : ∃ x ∈ upperHalfPlaneSet,
      IsResonant T.lattice (fun a z => T.potential a z i - T.potential a z j) ψ x
  · obtain ⟨x, hx, hxr⟩ := hr
    obtain ⟨S, hSR, hS, hind⟩ := hxB i j hij x hx (fun h1 => hψB x hx (Or.inl h1) hxr)
      {y ∈ upperHalfPlaneSet |
        IsResonant T.lattice (fun a z => T.potential a z i - T.potential a z j) ψ y} ⟨hx, hxr⟩
      fun y hy => ⟨hy.1, T.isPartner_of_phaseAt hg h (fun γ => hH γ i) (htr i) (ht j i) hx hy.1
        fun l hl => (hy.2 l hl).symm.trans (hxr l hl)⟩
    refine hf.eq_zero_of_values hpc hT (T.span_lattice h (htr i)) hψ
      (fun y hy => ⟨(hSR hy).1, (hSR hy).2, v i j, fun h1 => hψB y (hSR hy).1
        (Or.inr ⟨(hSR hy).1, ?_⟩) (hSR hy).2⟩)
      (fun z hz hzr => hS z ⟨hz, hzr⟩)
      (fun c hc => hind c fun φ hφ => hc φ ⟨fun γ z hz => ?_, hφ.1⟩) h0 a hz
    · rw [← h1]
      exact ((T.hasDerivAt_potential _ (hSR hy).1 i).sub
        (T.hasDerivAt_potential _ (hSR hy).1 j)).deriv.symm
    · have h1 := T.coe_entryPhase_rep (hi i) (hi j) 0 γ
      rw [map_zero, formPhase_zero, formPhase_zero, sub_zero, ofReal_zero, zero_mul, exp_zero,
        one_mul] at h1
      rw [characterRep_apply, hRT, smul_eq_mul, mul_comm, hφ.2.1 γ z hz, ← h1]
      rfl
  · exact hf.eq_zero_of_values (S := ∅) hpc hT (T.span_lattice h (htr i)) hψ (by simp)
      (fun z hz hzr => (hr ⟨z, hz, hzr⟩).elim) (by simp) h0 a hz

end FurtherTheory.Faithful

/-
The characters of the entries along a torus of monomial representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.TraceFree
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.IntegralForms
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusEntries

/-!
# The characters of the entries along a torus

A monomial representation multiplies a matrix unit with a phase on the stabiliser of its lines.
Along the torus of representations these characters are a family over the complex torus of the
permuted forms, whose lattice consists of the forms with trivial phases.

## Main definitions

* `FurtherTheory.Faithful.IsMonomial.entryPhase`: the character of an entry.
* `FurtherTheory.Faithful.InducedTorus.lattice`: the lattice of the forms with trivial phases.

## Main results

* `FurtherTheory.Faithful.InducedTorus.span_lattice`: the lattice spans the space.
* `FurtherTheory.Faithful.InducedTorus.isTorusFamily`: the characters of an entry off the diagonal.
* `FurtherTheory.Faithful.InducedTorus.isPartner_of_phaseAt`: points with equal phases are partners.
-/

open Complex FlatConnection Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
  {ρ ρ₀ : IrreducibleRep g n d} {ι : RelatorGroup g →* SL(2, ℝ)} {H : Subgroup (RelatorGroup g)}
  {i j : Fin n}

/-- A monomial representation multiplies a matrix unit with a constant where it fixes the lines. -/
theorem IsMonomial.adjointRep_single (h : IsMonomial ρ σ) {w : FreeGroup (Fin g × Fin 2)}
    (hi : σ (PresentedGroup.mk _ w) i = i) (hj : σ (PresentedGroup.mk _ w) j = j) :
    adjointRep ρ (PresentedGroup.mk _ w) (toVec (single i j 1)) =
      (ρ.holonomy w i i * conj (ρ.holonomy w j j)) • toVec (single i j 1) := by
  rw [adjointRep_mk, ← map_smul]
  congr 1
  ext k l
  obtain ⟨k, rfl⟩ := (σ (PresentedGroup.mk _ w)).surjective k
  obtain ⟨l, rfl⟩ := (σ (PresentedGroup.mk _ w)).surjective l
  rw [h.conj_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hk : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := hk
    rw [hi, hj]
  · rw [single_apply_of_ne _ _ _ _ _ hk, single_apply_of_ne, mul_zero, mul_zero]
    exact fun ⟨h1, h2⟩ => hk ⟨(σ _).injective (hi.trans h1), (σ _).injective (hj.trans h2)⟩

/-- A matrix unit is a unit vector. -/
theorem toVec_single (i j : Fin n) :
    toVec (single i j 1) = EuclideanSpace.single (i, j) (1 : ℂ) := by
  ext ⟨k, l⟩
  rw [toVec_apply, single_apply, PiLp.single_apply]
  simp [Prod.ext_iff, eq_comm]

/-- The inner product with a matrix unit is an entry. -/
theorem inner_toVec_single (i j : Fin n) (v : EuclideanSpace ℂ (Fin n × Fin n)) :
    inner ℂ (toVec (single i j 1)) v = v (i, j) := by
  rw [toVec_single, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Where it moves a line it carries the matrix unit to an orthogonal matrix. -/
theorem IsMonomial.inner_adjointRep_single (h : IsMonomial ρ σ) {γ : RelatorGroup g}
    (hi : σ γ i ≠ i) :
    inner ℂ (adjointRep ρ γ (toVec (single i j 1))) (toVec (single i j 1)) = 0 := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  rw [← inner_conj_symm, inner_toVec_single, adjointRep_mk, toVec_apply]
  obtain ⟨k, hk⟩ := (σ (PresentedGroup.mk _ w)).surjective i
  obtain ⟨l, hl⟩ := (σ (PresentedGroup.mk _ w)).surjective j
  have h1 := h.conj_apply w (single i j 1) k l
  have h2 : ¬(i = k ∧ j = l) := fun ⟨h2, _⟩ => hi (by rw [← h2] at hk; exact hk)
  rw [hk, hl, single_apply_of_ne _ _ _ _ _ h2, mul_zero] at h1
  rw [h1, map_zero]

/-- The constants on a group that fixes the lines. -/
theorem IsMonomial.adjointRep_eq_smul (h : IsMonomial ρ σ) {γ : RelatorGroup g} (hi : σ γ i = i)
    (hj : σ γ j = j) : adjointRep ρ γ (toVec (single i j 1)) =
      adjointRep ρ γ (toVec (single i j 1)) (i, j) • toVec (single i j 1) := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  rw [h.adjointRep_single hi hj]
  simp

/-- **The character of an entry** of a monomial representation, on a group that fixes its lines. -/
def IsMonomial.entryPhase (h : IsMonomial ρ σ) (hi : ∀ γ ∈ H, σ γ i = i)
    (hj : ∀ γ ∈ H, σ γ j = j) : H →* Circle :=
  MonoidHom.mk' (fun γ => ⟨adjointRep ρ γ (toVec (single i j 1)) (i, j),
    mem_sphere_zero_iff_norm.2 (by
      have h1 := congrArg norm (h.adjointRep_eq_smul (hi γ γ.2) (hj γ γ.2))
      rwa [norm_smul, LinearIsometryEquiv.norm_map, toVec_single, PiLp.norm_single, norm_one,
        mul_one, eq_comm, ← toVec_single] at h1)⟩) fun γ δ => Circle.ext (by
      change adjointRep ρ (γ * δ : RelatorGroup g) (toVec (single i j 1)) (i, j) =
        adjointRep ρ γ (toVec (single i j 1)) (i, j) * adjointRep ρ δ (toVec (single i j 1)) (i, j)
      rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        h.adjointRep_eq_smul (hi δ δ.2) (hj δ δ.2), map_smul]
      simp
      ring)

/-- The values of the character. -/
theorem IsMonomial.coe_entryPhase (h : IsMonomial ρ σ) (hi : ∀ γ ∈ H, σ γ i = i)
    (hj : ∀ γ ∈ H, σ γ j = j) (w : FreeGroup (Fin g × Fin 2)) (hw : PresentedGroup.mk _ w ∈ H) :
    (h.entryPhase hi hj ⟨_, hw⟩ : ℂ) = ρ.holonomy w i i * conj (ρ.holonomy w j j) := by
  change adjointRep ρ (PresentedGroup.mk _ w) (toVec (single i j 1)) (i, j) = _
  rw [h.adjointRep_single (hi _ hw) (hj _ hw)]
  simp

/-- The character is that of the adjoint representation on the matrix unit. -/
theorem IsMonomial.adjointRep_eq_entryPhase (h : IsMonomial ρ σ) (hi : ∀ γ ∈ H, σ γ i = i)
    (hj : ∀ γ ∈ H, σ γ j = j) (γ : H) : adjointRep ρ γ (toVec (single i j 1)) =
      (h.entryPhase hi hj γ : ℂ) • toVec (single i j 1) :=
  h.adjointRep_eq_smul (hi γ γ.2) (hj γ γ.2)

/-- **The character of an entry off the diagonal is not trivial** on the stabiliser of a line. -/
theorem IsMonomial.entryPhase_ne_one (h : IsMonomial ρ σ) (hH : ∀ γ, γ ∈ H ↔ σ γ i = i)
    (hj : ∀ γ ∈ H, σ γ j = j) (hij : i ≠ j) : h.entryPhase (fun γ => (hH γ).1) hj ≠ 1 := by
  intro h1
  have := finiteIndex_of_stabilizer hH
  have : Fintype (RelatorGroup g ⧸ H) := H.fintypeQuotientOfFiniteIndex
  set E := toVec (single i j (1 : ℂ)) with hE
  have hfix : ∀ γ ∈ H, adjointRep ρ γ E = E := fun γ hγ => by
    rw [h.adjointRep_eq_entryPhase (fun γ => (hH γ).1) hj ⟨γ, hγ⟩, h1, MonoidHom.one_apply,
      Circle.coe_one, one_smul]
  have hcoset : ∀ r r' : RelatorGroup g, (r : RelatorGroup g ⧸ H) = r' →
      adjointRep ρ r E = adjointRep ρ r' E := fun r r' hr => by
    rw [← mul_inv_cancel_left r r', map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      hfix _ (QuotientGroup.eq.1 hr)]
  have h0 : ∑ c : RelatorGroup g ⧸ H, adjointRep ρ c.out E = 0 := by
    refine eq_zero_of_adjointRep ρ (Submodule.sum_mem _ fun c _ => ?_) fun γ => ?_
    · rw [mem_traceFreeSpace, trace_symm_adjointRep]
      exact trace_single_eq_of_ne i j 1 hij
    · rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm γ)
        (fun c : RelatorGroup g ⧸ H => adjointRep ρ c.out E)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Function.comp_apply (f := adjointRep ρ γ), ← LinearIsometryEquiv.coe_mul, ← map_mul]
      refine hcoset _ _ ?_
      rw [MulAction.toPerm_apply, QuotientGroup.out_eq']
      exact MulAction.Quotient.mk_smul_out H γ c
  have h2 := congrArg (fun v => inner ℂ v E) h0
  simp only [sum_inner, inner_zero_left] at h2
  rw [Finset.sum_eq_single ((1 : RelatorGroup g) : RelatorGroup g ⧸ H)] at h2
  · rw [hcoset _ 1 (QuotientGroup.out_eq' _), map_one, LinearIsometryEquiv.coe_one, id_eq,
      inner_toVec_single] at h2
    simp [hE] at h2
  · exact fun c _ hc => h.inner_adjointRep_single fun h3 => hc (by
      rw [← QuotientGroup.out_eq' c]
      exact (QuotientGroup.eq.2 (by simpa using (hH _).2 h3)).symm)
  · simp

namespace InducedTorus

variable (T : InducedTorus ι σ ρ₀)

/-- The lattice of the parameters of forms with trivial phases. -/
def lattice : Submodule ℤ (Fin T.dim → ℂ) where
  carrier := {a | HasTrivialPhases (T.form a)}
  add_mem' {a b} ha hb := by
    have h1 := HasTrivialPhases.smul_add ha hb 1
    rwa [Int.cast_one, one_smul, ← map_add] at h1
  zero_mem' := by
    show HasTrivialPhases (T.form 0)
    rw [map_zero]
    exact hasTrivialPhases_zero
  smul_mem' c a ha := by
    have h1 := HasTrivialPhases.smul_add ha hasTrivialPhases_zero c
    rwa [add_zero, show (c : ℝ) • T.form a = c • T.form a from
      Subtype.ext (funext fun z => funext fun j => by simp), ← map_zsmul] at h1

/-- **The lattice spans** the space of the parameters. -/
theorem span_lattice (h : IsProperCocompact ι) (htr : ∀ j, ∃ γ, σ γ i = j) :
    Submodule.span ℝ (T.lattice : Set (Fin T.dim → ℂ)) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  have h1 : T.form a ∈ Submodule.span ℝ {q : permutedForms ι σ | HasTrivialPhases q} := by
    rw [span_hasTrivialPhases h htr]
    trivial
  rw [← T.form.symm_apply_apply a]
  generalize T.form a = p at h1
  induction h1 using Submodule.span_induction with
  | mem q hq =>
    refine Submodule.subset_span ?_
    show HasTrivialPhases (T.form (T.form.symm q))
    rwa [LinearEquiv.apply_symm_apply]
  | zero => simp
  | add p q _ _ hp hq => exact map_add T.form.symm p q ▸ add_mem hp hq
  | smul c q _ hq =>
    rw [show c • q = (c : ℂ) • q from Subtype.ext (funext fun z => funext fun j => by simp),
      map_smul, Complex.coe_smul]
    exact Submodule.smul_mem _ c hq

/-- The character of an entry at a parameter is that at zero, times the phases of its form. -/
theorem coe_entryPhase_rep (hi : ∀ γ ∈ H, σ γ i = i) (hj : ∀ γ ∈ H, σ γ j = j)
    (a : Fin T.dim → ℂ) (γ : H) : ((T.isMonomial_rep a).entryPhase hi hj γ : ℂ) =
      exp ((formPhase (T.form a) γ i - formPhase (T.form a) γ j : ℝ) * I) *
        T.isMonomial.entryPhase hi hj γ := by
  obtain ⟨γ, hγ⟩ := γ
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  rw [IsMonomial.coe_entryPhase, IsMonomial.coe_entryPhase, T.holonomy_rep, phaseMatrix,
    diagonal_mul, diagonal_mul, map_mul, ← exp_conj, ofReal_sub, sub_mul, exp_sub, div_eq_mul_inv,
    ← exp_neg]
  simp only [map_mul, conj_ofReal, conj_I, mul_neg]
  ring

/-- **The characters of an entry off the diagonal** along the torus. -/
theorem isTorusFamily (hH : ∀ γ, γ ∈ H ↔ σ γ i = i) (hj : ∀ γ ∈ H, σ γ j = j) (hij : i ≠ j) :
    IsTorusFamily (ι.comp H.subtype) T.lattice (fun a z => T.potential a z i - T.potential a z j)
      fun a => Circle.coeHom.comp ((T.isMonomial_rep a).entryPhase (fun γ => (hH γ).1) hj) where
  norm_eq a γ := Circle.norm_coe _
  ne_one a := by
    by_contra! h1
    exact (T.isMonomial_rep a).entryPhase_ne_one hH hj hij
      (MonoidHom.ext fun γ => Circle.ext (h1 γ))
  apply_add l hl a γ := by
    obtain ⟨M, δ, h1⟩ := hl
    obtain ⟨m, hm⟩ := h1 γ i
    obtain ⟨m', hm'⟩ := h1 γ j
    rw [(hH γ).1 γ.2] at hm
    rw [hj γ γ.2] at hm'
    have h2 : ∀ k, formPhase (T.form (a + l)) γ k =
        formPhase (T.form a) γ k + formPhase (T.form l) γ k := fun k => by
      rw [map_add, ← one_smul ℝ (T.form a), formPhase_add_smul, one_smul, one_mul]
    have hi : ∀ γ ∈ H, σ γ i = i := fun γ => (hH γ).1
    change ((T.isMonomial_rep (a + l)).entryPhase hi hj γ : ℂ) =
      (T.isMonomial_rep a).entryPhase hi hj γ
    rw [coe_entryPhase_rep, coe_entryPhase_rep, h2, h2, hm, hm']
    congr 1
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨m - m', ?_⟩
    push_cast
    ring
  differentiableOn v z hz := ((T.hasDerivAt_potential v hz i).sub
    (T.hasDerivAt_potential v hz j)).differentiableAt.differentiableWithinAt
  map_add v w z hz := by
    rw [T.potential_add _ _ hz, T.potential_add _ _ hz]
    ring
  map_smul c v z hz := by
    rw [T.potential_smul _ _ hz, T.potential_smul _ _ hz]
    ring
  apply_moebius a γ z hz := by
    have h1 := im_potential_moebius (T.form a) γ hz i
    have h2 := im_potential_moebius (T.form a) γ hz j
    rw [(hH γ).1 γ.2] at h1
    rw [hj γ γ.2] at h2
    have hi : ∀ γ ∈ H, σ γ i = i := fun γ => (hH γ).1
    change ((T.isMonomial_rep a).entryPhase hi hj γ : ℂ) * _ =
      (T.isMonomial_rep 0).entryPhase hi hj γ * phaseAt _ (moebius (ι γ) z)
    have h3 : ∀ w : ℂ, w - conj w = (2 * w.im : ℝ) * I := fun w => by
      apply Complex.ext <;> simp
      ring
    rw [coe_entryPhase_rep, coe_entryPhase_rep, map_zero, formPhase_zero, formPhase_zero, phaseAt,
      phaseAt, h3, h3, sub_im, sub_im, mul_sub, mul_sub, potential, h1, h2, mul_right_comm,
      ← exp_add, mul_right_comm, ← exp_add]
    congr 2
    push_cast
    ring

/-- **Points with equal phases** for all parameters of the lattice are partners. -/
theorem isPartner_of_phaseAt (hg : 2 ≤ g) (h : IsProperCocompact ι) (hH : ∀ γ, γ ∈ H ↔ σ γ i = i)
    (htr : ∀ j, ∃ γ, σ γ i = j) {t : RelatorGroup g} (ht : σ t j = i) {x y : ℂ}
    (hx : x ∈ upperHalfPlaneSet) (hy : y ∈ upperHalfPlaneSet)
    (hp : ∀ l ∈ T.lattice, phaseAt (fun z => T.potential l z i - T.potential l z j) y =
      phaseAt (fun z => T.potential l z i - T.potential l z j) x) :
    IsPartner (ι.comp H.subtype) (ι t) x y := by
  refine isPartner_of_phases h (fun _ => isOfFinOrder_relatorGroup hg) hH htr ht hx hy
    fun q hq => ?_
  have h1 := hp (T.form.symm q) (by
    show HasTrivialPhases (T.form (T.form.symm q))
    rwa [LinearEquiv.apply_symm_apply])
  simp only [InducedTorus.potential, LinearEquiv.apply_symm_apply] at h1
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
  refine ⟨m, ?_⟩
  have h2 := congrArg im hm
  simp at h2
  rw [sub_im, sub_im, sub_im]
  linarith

end InducedTorus

end FurtherTheory.Faithful

/-
The projections onto the lines of a projective space.
-/
import Canon.Lemmas.FreeFermion.RangeBundle
import Canon.Lemmas.GromovWitten.ChernClass.Cone

/-!
# The tautological line bundle of a projective space

The orthogonal projections onto the lines in `ℂⁿ ⊕ ℂ` are a continuous field of idempotent
matrices on the projective space, whose ranges form the tautological line bundle.

## Main definitions

* `FurtherNotions.ChernClass.completionLine`: the lines, as subspaces.
* `FurtherNotions.ChernClass.lineField`: the projections onto the lines.
* `FurtherNotions.ChernClass.tautologicalLineBundle`: the tautological line bundle.
-/

open FreeFermion GromovWitten Matrix

noncomputable section

namespace FurtherNotions.ChernClass

variable {n : Type}

/-- A pair of a vector and a number, as a vector of `ℂⁿ ⊕ ℂ`. -/
def coneVector (q : CompletionCone (n → ℂ)) : n ⊕ Unit → ℂ :=
  Sum.elim q.1.1 fun _ => q.1.2

/-- The vector is not zero. -/
theorem coneVector_ne_zero (q : CompletionCone (n → ℂ)) : coneVector q ≠ 0 := fun h =>
  q.2.elim (fun h1 => h1 <| by
    rw [zero_smul]
    exact (funext fun i => congrFun h (Sum.inl i)).symm) fun h1 => h1 (congrFun h (Sum.inr ()))

variable (n) in
/-- The lines in `ℂⁿ ⊕ ℂ`, as subspaces. -/
def completionLine : ProjectiveCompletion (n → ℂ) → Submodule ℂ (n ⊕ Unit → ℂ) :=
  Quot.lift (fun q => ℂ ∙ coneVector q) fun q r ⟨a, ha, h1, h2⟩ => by
    rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha) (coneVector q)]
    congr
    ext (i | i)
    exacts [congrFun h1 i, h2]

variable [Fintype n]

variable (n) in
/-- The orthogonal projections onto the lines in `ℂⁿ ⊕ ℂ`. -/
def lineField : C(ProjectiveCompletion (n → ℂ), Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) where
  toFun b := projTo (completionLine n b)
  continuous_toFun := by
    classical
    rw [(CompletionCone.isQuotientMap_toCompletion _).continuous_iff]
    let A (q : CompletionCone (n → ℂ)) : Matrix (n ⊕ Unit) Unit ℂ := of fun i _ => coneVector q i
    have hA : Continuous A := continuous_matrix fun i _ => by
      rcases i with i | i
      · exact (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
      · exact continuous_snd.comp continuous_subtype_val
    have hAv (q) (v : Unit → ℂ) : A q *ᵥ v = v () • coneVector q := by
      ext i
      simp [A, mulVec, dotProduct, mul_comm]
    have h0 (q) (v : Unit → ℂ) (hv : A q *ᵥ v = 0) : v = 0 := by
      rw [hAv] at hv
      exact funext fun _ => (smul_eq_zero.1 hv).resolve_right (coneVector_ne_zero q)
    refine (continuousOn_univ.1 (continuousOn_gramProj hA.continuousOn fun q _ => h0 q)).congr
      fun q => (isProjTo_gramProj (h0 q)).unique ?_
    have h : LinearMap.range (A q).mulVecLin =
        completionLine n (CompletionCone.toCompletion _ q) := Submodule.ext fun v =>
      Iff.trans ⟨fun ⟨w, hw⟩ => ⟨w (), (hAv q w).symm.trans hw⟩, fun ⟨a, ha⟩ =>
        ⟨fun _ => a, (hAv q fun _ => a).trans ha⟩⟩ Submodule.mem_span_singleton.symm
    rw [h]
    exact isProjTo_projTo _

/-- They are the orthogonal projections onto the lines. -/
theorem isProjTo_lineField (b : ProjectiveCompletion (n → ℂ)) :
    IsProjTo (lineField n b) (completionLine n b) :=
  isProjTo_projTo _

/-- The range of the projection is the line. -/
theorem range_lineField (b : ProjectiveCompletion (n → ℂ)) :
    LinearMap.range (lineField n b).mulVecLin = completionLine n b := by
  ext v
  rw [mem_range_mulVecLin_iff (isProjTo_lineField b).idem, (isProjTo_lineField b).fixed]

/-- The projections have rank one. -/
theorem rank_lineField (b : ProjectiveCompletion (n → ℂ)) : (lineField n b).rank = 1 := by
  have h := range_lineField b
  obtain ⟨q, rfl⟩ := (CompletionCone.isQuotientMap_toCompletion _).surjective b
  exact (congrArg (fun S : Submodule ℂ (n ⊕ Unit → ℂ) => Module.finrank ℂ S) h).trans
    (finrank_span_singleton (coneVector_ne_zero q))

/-- A Hermitian matrix that fixes the vectors of a line commutes with the projection onto it. -/
theorem lineField_mul_of_mulVec_eq {q : CompletionCone (n → ℂ)}
    {M : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ} (hM : M.IsHermitian)
    (hq : M *ᵥ coneVector q = coneVector q) :
    let L := lineField n (CompletionCone.toCompletion _ q)
    L * M = L ∧ M * L = L := by
  classical
  intro L
  have hL : IsProjTo L _ := isProjTo_lineField (CompletionCone.toCompletion _ q)
  have h : M * L = L := Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hL.mulVec_mem (Pi.single i 1))
    rw [← mulVec_mulVec, ← ha, mulVec_smul, hq]
  have h1 := congrArg conjTranspose h
  rw [conjTranspose_mul, hM.eq, hL.herm.eq] at h1
  exact ⟨h1, h⟩

variable (n) in
/-- **The tautological line bundle** over the projective space of `ℂⁿ ⊕ ℂ`: the fibre over a line is
the line. -/
def tautologicalLineBundle [DecidableEq n] :
    Bundle.ComplexVectorBundle (ProjectiveCompletion (n → ℂ)) :=
  rangeBundle (lineField n) (lineField n).continuous fun b => (isProjTo_lineField b).idem

end FurtherNotions.ChernClass

/-
Maps from flat unitary bundles to the bundles of a general line are isomorphisms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Adjoint
import Canon.Lemmas.FurtherProofs.LaszloHitchin.GluingUnique
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.FullRank
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.LineMaps
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LineEndomorphism

/-!
# Isomorphisms to the bundles of a line

The maps from flat unitary bundles to the bundles of a general line through an induced bundle are
zero or isomorphisms.  So the flat unitary bundles on the line are irreducible.

## Main definitions

* `LaszloRigidity.IsGeneralPosition`: general characters of the sheets of a cyclic covering.
* `LaszloRigidity.lineCharacter`: the quotients of the characters of an induced bundle.
* `LaszloRigidity.IsGeneralLine`: general lines through an induced bundle.

## Main results

* `LaszloRigidity.IsLineMap.exists_isModification`: the maps that are not zero are isomorphisms.
* `LaszloRigidity.isIrreducible_of_isModification`: the flat bundles on the line.
-/

open Complex Set Filter Topology Matrix FlatConnection QuantumRep.SUn LaszloRoute
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful FurtherProofs.LaszloSection LaszloVacuum
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {g N : ℕ} [NeZero N]

/-- The characters `lam` of the sheets of a cyclic covering are in general position for the
modifications at the point `p` along the sheets `0` and `k`. -/
structure IsGeneralPosition {Γ : Type*} [Group Γ] (ι : Γ →* SL(2, ℝ))
    (ε : Γ →* Multiplicative (ZMod N)) (k : ZMod N) (p : ℂ) (lam : ZMod N → ε.ker →* Circle) :
    Prop where
  exists_not_hasMultiplier : ∃ t, (ε t).toAdd = -k ∧ ∀ x ∈ AddSubgroup.zmultiples k, x ≠ 0 →
    ∀ E : ℂ → ℤ, (E = 0 ∨ ∃ y ∈ upperHalfPlaneSet, E = orbitDivisor (ι.comp ε.ker.subtype) y) →
      ¬HasMultiplier (ι.comp ε.ker.subtype) (fun z =>
        (E - orbitDivisor (ι.comp ε.ker.subtype) p) (moebius (ι t) z) -
          (E - orbitDivisor (ι.comp ε.ker.subtype) p) z) (lam x / lam 0)
  prod_ne_prod : ∀ x ∉ AddSubgroup.zmultiples k,
    ∏ y : AddSubgroup.zmultiples k, lam (x + y) ≠ ∏ y : AddSubgroup.zmultiples k, lam y

/-! ### The characters of an induced bundle -/

section Character

variable {d : ZMod N} {ρ : IrreducibleRep g N d} {x : Fin g × Fin 2}

/-- The kernel of the exponent sum fixes the lines. -/
theorem rotationHom_apply_of_mem (γ : (exponentSum N x).ker) (j : Fin N) :
    rotationHom N x γ j = j :=
  (ZMod.finEquiv N).injective (by
    rw [finEquiv_rotationHom, MonoidHom.mem_ker.1 γ.2, toAdd_one, add_zero])

/-- The kernel of the exponent sum is the kernel of the rotations. -/
theorem ker_exponentSum (x : Fin g × Fin 2) : (exponentSum N x).ker = (rotationHom N x).ker :=
  Subgroup.ext fun γ => by
    refine ⟨fun h => Equiv.ext fun j => rotationHom_apply_of_mem ⟨γ, h⟩ j, fun h => ?_⟩
    have h1 := finEquiv_rotationHom x γ (0 : Fin N)
    rw [MonoidHom.mem_ker.1 h, Equiv.Perm.one_apply, left_eq_add] at h1
    exact toAdd_eq_zero.1 h1

/-- The quotient of the characters of two lines of a monomial representation. -/
def lineCharacter (hρ : IsMonomial ρ (rotationHom N x)) (i j : Fin N) :
    (exponentSum N x).ker →* Circle :=
  (kerPhase hρ i j).comp (Subgroup.inclusion (ker_exponentSum x).le)

/-- The quotient of the characters is the factor of an entry. -/
theorem coe_lineCharacter (hρ : IsMonomial ρ (rotationHom N x)) (i j : Fin N)
    (γ : (exponentSum N x).ker) :
    (lineCharacter hρ i j γ : ℂ) = entryFactor ρ (rotationHom N x) γ i j :=
  coe_kerPhase hρ i j _

/-- The line with the root `p` through a monomial representation is general. -/
def IsGeneralLine (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hρ : IsMonomial ρ (rotationHom N x))
    (p : {p : Fin N × Fin N // p.1 ≠ p.2}) : Prop :=
  IsGeneralPosition (mirrorHom h) (exponentSum N x)
    (ZMod.finEquiv N p.1.1 - ZMod.finEquiv N p.1.2) I
      fun c => lineCharacter hρ (lineSheet p c) p.1.1

end Character

/-! ### The determinant of a map -/

namespace IsLineMap

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {a a' : Tuple g N}
  {p : {p : Fin N × Fin N // p.1 ≠ p.2}} {b : ℂ} {ψ : ℂ → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
/-- **The determinant of a map is constant.** -/
theorem exists_det_eq (hψ : IsLineMap (mirrorMarking h) (values a) (values a') p b ψ)
    (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) :
    ∃ c : ℂ, ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking h) → (ψ z).det = c := by
  obtain ⟨Z, hZ, he⟩ := hψ.isRegular
  have h1 : ∀ (a : Tuple g N) x, (values a x).det = 1 := fun a x => (a x).2.2
  obtain ⟨c, hc, -⟩ := LaszloHitchin.exists_eq_const hg hh (J := Unit) (m := fun z _ => (ψ z).det)
    (b := fun s _ => (Z s).det) (fun _ => by
      simp only [det_apply']
      exact DifferentiableOn.fun_sum fun σ _ => (DifferentiableOn.fun_finsetProd fun k _ =>
        hψ.isHolomorphicOffOrbit _ k).const_mul _)
    (fun x z hz => by
      have h2 := congrArg det (hψ.map_generator x z hz)
      rw [det_mul, det_mul, h1, h1, one_mul, mul_one] at h2
      simp only [h2])
    (continuousAt_pi.2 fun _ => (continuous_id.matrix_det.continuousAt).comp
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hZ i j).continuousAt))
    (by
      filter_upwards [he] with s hs
      rw [← hs, det_mul, LaszloLoops.det_loopMatrix, one_mul])
  exact ⟨c (), fun z hz hz' => congrFun (hc z hz hz') ()⟩

/-- **A map to a general line that is not zero** has full rank. -/
theorem det_ne_zero {d : ZMod N} {ρ : IrreducibleRep g N d} {x : Fin g × Fin 2}
    {hρ : IsMonomial ρ (rotationHom N x)}
    (hψ : IsLineMap (mirrorMarking h) (values (tuple ρ)) (values a') p b ψ) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hgen : IsGeneralLine h hρ p)
    {z : ℂ} (hz : 0 < z.im) (hz' : z ∉ markedOrbit (mirrorMarking h)) (hne : ψ z ≠ 0)
    {w : ℂ} (hw : 0 < w.im) (hw' : w ∉ markedOrbit (mirrorMarking h)) : (ψ w).det ≠ 0 := by
  have hP : ({I} : Set ℂ) ⊆ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hι := isProperCocompact_mirrorHom hg hh
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨c, hc⟩ := hψ.exists_det_eq hg hh
  rw [hc w hw hw']
  rintro rfl
  obtain ⟨t, ht, h1⟩ := hgen.exists_not_hasMultiplier
  obtain ⟨T, hT, h2⟩ := hψ.isHeckeMap hg hh hρ
  have h3 := h2.isIndependent_id (lam := fun c => lineCharacter hρ (lineSheet p c) p.1.1) hι
    (fun γ z hz hγ => eq_one_of_moebius_eq_self hι (fun _ => isOfFinOrder_relatorGroup hg) hz hγ) hI
    (sub_ne_zero.2 ((ZMod.finEquiv N).injective.ne p.2)) (fun γ j => ?_)
    hT ?_ (fun γ j => ?_) ?_ ht h1 hgen.prod_ne_prod
  · obtain ⟨w, hw, hwO⟩ := ((h2.eventually_linearIndependent h3 hI).and
      (eventually_mem_offOrbits hι (finite_singleton I) hP hI)).exists
    rw [mem_offOrbits_singleton hg hh] at hwO
    let e : ZMod N ≃ Fin N :=
      (Equiv.subLeft (ZMod.finEquiv N p.1.1)).trans (ZMod.finEquiv N).toEquiv.symm
    have h4 : LinearIndependent ℂ (ψ w).row := (linearIndependent_equiv e).1 hw
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      hc w hwO.1 hwO.2] at h4
    exact not_isUnit_zero h4
  · exact norm_entryFactor hρ γ _ _
  · intro e
    refine ⟨PresentedGroup.of x ^ e.toAdd.val, ?_⟩
    rw [map_pow, exponentSum_of, if_pos rfl, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val,
      ofAdd_toAdd]
  · have h4 : (exponentSum N x γ).toAdd = 0 := by rw [MonoidHom.mem_ker.1 γ.2, toAdd_one]
    simp only [h4, add_zero, coe_lineCharacter]
    simp [lineSheet]
  · obtain ⟨i, l, hil⟩ : ∃ i l, ψ z i l ≠ 0 := by
      by_contra! h0
      exact hne (Matrix.ext h0)
    refine ⟨z, hz, ZMod.finEquiv N p.1.1 - ZMod.finEquiv N i, l, fun h0 => hil ?_⟩
    have hl : lineSheet p (ZMod.finEquiv N p.1.1 - ZMod.finEquiv N i) = i := by simp [lineSheet]
    simp only [Matrix.of_apply, hl] at h0
    have hzO := (mem_offOrbits_singleton hg hh).2 ⟨hz, hz'⟩
    have h4 : ContinuousAt (fun w => ψ w i l) z := ((hψ.isHolomorphicOffOrbit i l).differentiableAt
      (by filter_upwards [eventually_nhds_mem_offOrbits hι (finite_singleton I) hP hzO] with w hw
            using (mem_offOrbits_singleton hg hh).1 hw)).continuousAt
    exact tendsto_nhds_unique (h4.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.1 h0).mono fun w hw => hw.symm))

end IsLineMap

/-! ### Isomorphisms -/

section Modification

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {a a' : Tuple g N}
  {p : {p : Fin N × Fin N // p.1 ≠ p.2}} {b : ℂ} {ψ A : ℂ → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
/-- The adjugates of matrices that intertwine two tuples. -/
theorem adjugate_mul_values {X Y : Matrix (Fin N) (Fin N) ℂ} {x : Fin g × Fin 2}
    (h : X * values a' x = values a x * Y) :
    X.adjugate * values a x = values a' x * Y.adjugate := by
  have h1 : ∀ a : Tuple g N, values a x * (values a x).adjugate = 1 ∧
      (values a x).adjugate * values a x = 1 := fun a => by
    have h2 : (values a x).det = 1 := (a x).2.2
    rw [mul_adjugate, adjugate_mul, h2, one_smul]
    exact ⟨rfl, rfl⟩
  have h2 := congrArg adjugate h
  rw [adjugate_mul_distrib, adjugate_mul_distrib] at h2
  rw [← one_mul (X.adjugate), ← (h1 a').1, mul_assoc (values a' x), h2, mul_assoc, mul_assoc,
    (h1 a).2, mul_one]

omit [NeZero N] in
/-- The inverse of a modification is a map to the bundle on the line. -/
theorem IsModification.isLineMap
    (hA : IsModification h (values a) (values a') (loopMatrix [(p, -1, b)]) A) :
    IsLineMap h (values a) (values a') p b fun z => (A z).adjugate where
  isHolomorphicOffOrbit := LaszloLoops.differentiableOn_adjugate hA.isHolomorphicOffOrbit
  map_generator x z hz := adjugate_mul_values (hA.map_generator x z hz)
  isRegular := hA.isRegular.adjugate.congr (.of_forall fun s => by
    rw [adjugate_mul_distrib, adjugate_loopMatrix_line])

/-- **A map of constant determinant** is an isomorphism. -/
theorem IsLineMap.exists_isModification (hψ : IsLineMap h (values a) (values a') p b ψ) {c : ℂ}
    (hc0 : c ≠ 0) (hc : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit h → (ψ z).det = c) :
    ∃ A, IsModification h (values a) (values a') (loopMatrix [(p, -1, b)]) A := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (NeZero.pos N)
  refine ⟨fun z => (d * c⁻¹) • (ψ z).adjugate, fun i j => ?_, fun z hz => ?_, fun x z hz => ?_, ?_⟩
  · exact (LaszloLoops.differentiableOn_adjugate hψ.isHolomorphicOffOrbit i j).const_mul (d * c⁻¹)
  · rw [det_smul, det_adjugate, hc z z.im_pos hz, Fintype.card_fin, mul_pow, hd, inv_pow,
      mul_right_comm, mul_pow_sub_one (NeZero.ne N), mul_inv_cancel₀ (pow_ne_zero _ hc0)]
  · rw [smul_mul_assoc, adjugate_mul_values (hψ.map_generator x z hz), mul_smul_comm]
  · refine ((isRegular_of_analyticAt (X := fun _ => (d * c⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ))
      fun _ _ => analyticAt_const).mul hψ.isRegular.adjugate).congr (.of_forall fun s => ?_)
    rw [smul_one_mul, adjugate_mul_distrib, adjugate_loopMatrix_line, neg_neg, smul_mul_assoc]

omit [NeZero N] in
/-- A map composed with an endomorphism. -/
theorem IsLineMap.mul_right (hψ : IsLineMap h (values a) (values a') p b ψ)
    {f : Matrix (Fin N) (Fin N) ℂ} (hf : ∀ x, values a' x * f = f * values a' x) :
    IsLineMap h (values a) (values a') p b fun z => ψ z * f where
  isHolomorphicOffOrbit i j := by
    simp only [Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun k _ => (hψ.isHolomorphicOffOrbit i k).mul_const _
  map_generator x z hz := by
    rw [mul_assoc, ← hf, ← mul_assoc, hψ.map_generator x z hz, mul_assoc]
  isRegular := (hψ.isRegular.mul (isRegular_of_analyticAt (X := fun _ => f)
    fun _ _ => analyticAt_const)).congr (.of_forall fun s => (mul_assoc _ _ _).symm)

/-- **The flat bundles on a general line are irreducible.** -/
theorem isIrreducible_of_isModification {d : ZMod N} {ρ : IrreducibleRep g N d} {x : Fin g × Fin 2}
    {hρ : IsMonomial ρ (rotationHom N x)} (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hgen : IsGeneralLine h hρ p)
    (hA : IsModification (mirrorMarking h) (values (tuple ρ)) (values a')
      (loopMatrix [(p, -1, b)]) A) : IsIrreducible a' := by
  refine (isIrreducible_iff (NeZero.pos N) a').2 fun X hX => ?_
  have hf : ∀ x, values a' x * X.1 = X.1 * values a' x := fun x => by
    have h1 := congrArg (fun Y : suAlgebra N => Y.1 * (a' x).1) (hX x)
    simp only [coe_suAd, mul_assoc, su_star_mul, mul_one] at h1
    exact h1
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ X.1
  rw [spectrum.mem_iff] at hμ
  obtain ⟨z, hz⟩ : ∃ z : UpperHalfPlane, (z : ℂ) ∉ markedOrbit (mirrorMarking h) := by
    obtain ⟨z, hz⟩ := (eventually_mem_offOrbits (isProperCocompact_mirrorHom hg hh)
      (finite_singleton I) (by simp [upperHalfPlaneSet])
      (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet)).exists
    exact ⟨⟨z, hz.1⟩, ((mem_offOrbits_singleton hg hh).1 hz).2⟩
  have h1 : (A z).adjugate * (algebraMap ℂ _ μ - X.1) = 0 := by
    by_contra h0
    have h2 := hA.isLineMap.mul_right (f := algebraMap ℂ _ μ - X.1) fun x => by
      rw [mul_sub, sub_mul, hf, Algebra.commutes]
    have h3 := h2.det_ne_zero hg hh hgen z.im_pos hz h0 z.im_pos hz
    rw [det_mul] at h3
    exact hμ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h3)))
  have h2 : X.1 = μ • 1 := by
    have h3 := congrArg (A z * ·) h1
    simp only [← mul_assoc, mul_adjugate, hA.det_eq_one z hz, one_smul, one_mul, mul_zero] at h3
    rw [← sub_eq_zero.1 h3, Algebra.algebraMap_eq_smul_one]
  have h3 := X.2.2
  rw [h2, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h3
  rw [(mul_eq_zero.1 h3).resolve_right (NeZero.ne _), zero_smul] at h2
  exact Subtype.ext h2

end Modification

end LaszloRigidity

end

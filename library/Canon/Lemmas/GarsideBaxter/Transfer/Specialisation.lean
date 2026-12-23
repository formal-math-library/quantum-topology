/-
Joint eigenvalues of a commuting family of matrices over a domain, and their specialisations.
-/
import Canon.Lemmas.GarsideBaxter.Borel.SimpleObjects
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nullstellensatz

/-!
# Specialisation of joint eigenvalues

Let `A x` be pairwise commuting matrices with entries in a domain `R` over `ℂ`, and suppose that
every system of joint eigenvalues in one algebraically closed field above `R` satisfies a property
given by polynomial equations and inequations in finitely many auxiliary unknowns.  Then, at every
point `φ : R →ₐ[ℂ] ℂ` off the zero set of some nonzero element of `R`, every system of joint
eigenvalues of the specialised matrices satisfies the property.

## Main statements

* `GarsideBaxter.Transfer.exists_separating_combination`: one combination separates finitely many
  nonzero functions.
* `GarsideBaxter.Transfer.exists_ne_zero_forall_specialisation`: the specialisation statement.
-/

namespace GarsideBaxter.Transfer

open Matrix

section Field

variable {F : Type*} [Field F]

/-- Over a field containing `ℂ`, one finitely supported combination is nonzero at each of finitely
many nonzero functions. -/
theorem exists_separating_combination [Algebra ℂ F] {X : Type*} (D : Finset (X → F))
    (hD : ∀ f ∈ D, f ≠ 0) :
    ∃ c : X →₀ ℂ, ∀ f ∈ D, Finsupp.linearCombination ℂ f c ≠ 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0, fun f hf => absurd hf (Finset.notMem_empty f)⟩
  | insert g D hg ih =>
    obtain ⟨c, hc⟩ := ih fun f hf => hD f (Finset.mem_insert_of_mem hf)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (hD g (Finset.mem_insert_self g D))
    set bad : Set ℂ :=
      {t | ∃ f ∈ insert g D, Finsupp.linearCombination ℂ f c + t • f x = 0}
    have hfin : bad.Finite := by
      refine ((insert g D).finite_toSet.biUnion (t := fun f =>
        {t : ℂ | Finsupp.linearCombination ℂ f c + t • f x = 0}) fun f hf => ?_).subset ?_
      · refine Set.Subsingleton.finite fun t ht t' ht' => ?_
        rcases eq_or_ne (f x) 0 with hfx | hfx
        · rcases Finset.mem_insert.1 hf with rfl | hfD
          · exact absurd hfx hx
          · exact absurd (by simpa [hfx] using ht) (hc f hfD)
        · exact smul_left_injective ℂ hfx (add_left_cancel (ht.trans ht'.symm))
      · rintro t ⟨f, hf, ht⟩
        exact Set.mem_biUnion hf ht
    obtain ⟨t, ht⟩ := hfin.exists_notMem
    refine ⟨c + Finsupp.single x t, fun f hf h => ht ⟨f, hf, ?_⟩⟩
    simpa [map_add] using h

end Field

section EigenSystem

variable {X n : Type*} [Fintype n] {F : Type*} [Field F]

/-- `μ` is a system of joint eigenvalues of the family `A`. -/
def IsEigenSystem (A : X → Matrix n n F) (μ : X → F) : Prop :=
  ∃ w : n → F, w ≠ 0 ∧ ∀ x, A x *ᵥ w = μ x • w

/-- A joint generalised eigenvector gives a system of joint eigenvalues. -/
theorem isEigenSystem_of_maxGenEigenspace [IsAlgClosed F] [DecidableEq n]
    {A : X → Matrix n n F} (hA : ∀ x y, Commute (A x) (A y)) {μ : X → F} {w : n → F} (hw : w ≠ 0)
    (hμ : ∀ x, w ∈ Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' (A x)) (μ x)) :
    IsEigenSystem A μ := by
  set T : X → Module.End F (n → F) := fun x => Matrix.toLinAlgEquiv' (A x)
  have hT : ∀ x y, Commute (T x) (T y) := fun x y => (hA x y).map _
  obtain ⟨d, v, hv, hv0, hvc⟩ := GarsideBaxter.Borel.exists_common_eigenvector hT
    (⨅ x, Module.End.maxGenEigenspace (T x) (μ x))
    (fun x u hu => Submodule.mem_iInf _ |>.2 fun y =>
      Module.End.mapsTo_maxGenEigenspace_of_comm (hT y x) _ ((Submodule.mem_iInf _).1 hu y))
    ((Submodule.ne_bot_iff _).2 ⟨w, Submodule.mem_iInf _ |>.2 hμ, hw⟩)
  refine ⟨v, hv0, fun x => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, T x v = c • v := ⟨d x, hvc x⟩
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 ((Submodule.mem_iInf _).1 hv x)
  have hpow : ∀ k : ℕ, ((T x - μ x • (1 : Module.End F (n → F))) ^ k) v = (c - μ x) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, hc, ← sub_smul, smul_smul, ← pow_succ]
  have hcμ : c = μ x :=
    sub_eq_zero.1 (eq_zero_of_pow_eq_zero
      ((smul_eq_zero.1 ((hpow k).symm.trans hk)).resolve_right hv0))
  simpa [T, hcμ] using hc

/-- A combination of the matrices acts on a joint eigenvector by the combination of the
eigenvalues. -/
theorem linearCombination_mulVec [Algebra ℂ F] {A : X → Matrix n n F} {μ : X → F} {w : n → F}
    (hμ : ∀ x, A x *ᵥ w = μ x • w) (c : X →₀ ℂ) :
    Finsupp.linearCombination ℂ A c *ᵥ w = Finsupp.linearCombination ℂ μ c • w := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp [map_add, add_mulVec, add_smul, hc, hc']
  | single x t => simp [smul_mulVec, hμ, smul_assoc]

/-- A commuting family has only finitely many systems of joint eigenvalues. -/
theorem finite_setOf_isEigenSystem [DecidableEq n] [Algebra ℂ F] (A : X → Matrix n n F) :
    {μ : X → F | IsEigenSystem A μ}.Finite := by
  classical
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Fintype.card n + 1)
  obtain ⟨c, hc⟩ := exists_separating_combination
    (((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => p.1 - p.2)
    (by
      intro f hf
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
      exact sub_ne_zero.2 (Finset.mem_filter.1 hp).2)
  set B := Finsupp.linearCombination ℂ A c
  have hroots : S.image (fun μ => Finsupp.linearCombination ℂ μ c) ⊆ B.charpoly.roots.toFinset := by
    intro z hz
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨w, hw, hμw⟩ := hS hμ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic B).ne_zero,
      Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    exact ⟨w, hw, by rw [sub_mulVec, linearCombination_mulVec hμw]; simp⟩
  have hinj : Set.InjOn (fun μ : X → F => Finsupp.linearCombination ℂ μ c) S := by
    intro μ hμ ν hν h
    by_contra hne
    refine hc _ (Finset.mem_image.2 ⟨(μ, ν), by simpa [hne] using ⟨hμ, hν⟩, rfl⟩) ?_
    simpa [Finsupp.linearCombination_apply, smul_sub, sub_eq_zero] using h
  have := (Finset.card_le_card hroots).trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_roots' _))
  rw [Finset.card_image_of_injOn hinj, hcard, charpoly_natDegree_eq_dim] at this
  omega

end EigenSystem

section Specialisation

/-- A point of `R` over `ℂ` extends to every integral extension of `R` without new kernel. -/
theorem exists_extension_of_isIntegral {R R' : Type*} [CommRing R] [Algebra ℂ R] [CommRing R']
    [Algebra R R'] [Algebra.IsIntegral R R'] (hinj : Function.Injective (algebraMap R R'))
    (φ : R →ₐ[ℂ] ℂ) : ∃ ψ : R' →+* ℂ, ∀ r, ψ (algebraMap R R' r) = φ r := by
  have := RingHom.ker_isPrime φ.toRingHom
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker φ.toRingHom) (⊥ : Ideal R')
    (by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj]
      exact bot_le)
  set π := (Ideal.Quotient.mk Q).comp (algebraMap R R')
  set f := π.comp (algebraMap ℂ R)
  have hf : ∀ r, f (φ r) = π r := by
    intro r
    have : algebraMap ℂ R (φ r) - r ∈ Q.comap (algebraMap R R') := by
      rw [hQc, RingHom.mem_ker]
      simp
    simpa [f, π, Ideal.Quotient.eq, sub_eq_zero] using
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_comap.1 this)
  have hint : f.IsIntegral := by
    refine RingHom.IsIntegral.tower_top φ.toRingHom f ?_
    rw [show f.comp φ.toRingHom = π from RingHom.ext hf]
    exact RingHom.IsIntegral.trans _ _ (algebraMap_isIntegral_iff.2 inferInstance)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  obtain ⟨e, he⟩ : ∃ e : ℂ ≃+* R' ⧸ Q, ∀ z, e z = f z :=
    ⟨RingEquiv.ofBijective f (IsAlgClosed.ringHom_bijective_of_isIntegral f hint), fun _ => rfl⟩
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  simpa [π, ← he] using congrArg e.symm (hf r).symm

/-- A polynomial system with one inequation that has a solution in some field above an
algebraically closed field has a solution in that field. -/
theorem exists_solution_of_isAlgClosed {k Ω : Type*} [Field k] [IsAlgClosed k] [CommRing Ω]
    [Nontrivial Ω] [Algebra k Ω] {σ ι : Type*} [Finite σ] (E : ι → MvPolynomial σ k)
    (g : MvPolynomial σ k) {q : σ → Ω} (hq : ∀ i, MvPolynomial.aeval q (E i) = 0) {u : Ω}
    (hu : MvPolynomial.aeval q g * u = 1) :
    ∃ p : σ → k, (∀ i, MvPolynomial.eval p (E i) = 0) ∧ MvPolynomial.eval p g ≠ 0 := by
  by_contra hno
  have hno : ∀ p : σ → k, (∀ i, MvPolynomial.eval p (E i) = 0) → MvPolynomial.eval p g = 0 :=
    fun p hp => by_contra fun h => hno ⟨p, hp, h⟩
  have hle : Ideal.span (Set.range E) ≤ RingHom.ker (MvPolynomial.aeval q).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hq i
  have hg : g ∈ (Ideal.span (Set.range E)).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro p hp
    exact hno p fun i => hp _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨j, hj⟩ := hg
  have hz : MvPolynomial.aeval q g ^ j = 0 := by rw [← map_pow]; exact hle hj
  have : (MvPolynomial.aeval q g * u) ^ j = 0 := by rw [mul_pow, hz, zero_mul]
  simp [hu] at this

/-- The joint eigenvalues of matrices with entries in `R` are integral over `R`. -/
theorem IsEigenSystem.isIntegral {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    {X n : Type*} [Fintype n] [DecidableEq n] {A : X → Matrix n n R} {μ : X → L}
    (hμ : IsEigenSystem (fun x => (A x).map (algebraMap R L)) μ) (x : X) :
    IsIntegral R (μ x) := by
  obtain ⟨w, hw, hμw⟩ := hμ
  refine ⟨(A x).charpoly, charpoly_monic _, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, ← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  exact ⟨w, hw, by rw [sub_mulVec, hμw]; simp⟩

/-- Every eigenvalue of a combination of a commuting family comes from a system of joint
eigenvalues. -/
theorem exists_isEigenSystem_of_mem_roots {L : Type*} [Field L] [IsAlgClosed L] [Algebra ℂ L]
    {X n : Type*} [Fintype n] [DecidableEq n] {A : X → Matrix n n L}
    (hA : ∀ x y, Commute (A x) (A y)) {b : X →₀ ℂ} {z : L}
    (hz : z ∈ (Finsupp.linearCombination ℂ A b).charpoly.roots) :
    ∃ μ, IsEigenSystem A μ ∧ z = Finsupp.linearCombination ℂ μ b := by
  set B := Finsupp.linearCombination ℂ A b with hB
  rw [Polynomial.mem_roots (charpoly_monic B).ne_zero, Polynomial.IsRoot, eval_charpoly,
    ← exists_mulVec_eq_zero_iff] at hz
  obtain ⟨w, hw, hzw⟩ := hz
  set T : X → Module.End L (n → L) := fun x => Matrix.toLinAlgEquiv' (A x) with hTdef
  have hBcomm : ∀ x, Commute B (A x) := fun x => by
    rw [hB, Finsupp.linearCombination_apply]
    exact Commute.sum_left _ _ _ fun y _ => (hA y x).smul_left _
  obtain ⟨μ, v, hv, hv0, hμ⟩ := GarsideBaxter.Borel.exists_common_eigenvector (f := T)
    (fun x y => (hA x y).map _)
    (LinearMap.ker (Matrix.toLinAlgEquiv' (Matrix.scalar n z - B)))
    (fun x u hu => by
      have hc : Commute (Matrix.scalar n z - B) (A x) :=
        (Matrix.scalar_commute z (fun r => Commute.all _ r) _).sub_left (hBcomm x)
      rw [LinearMap.mem_ker] at hu ⊢
      rw [hTdef, ← Module.End.mul_apply, ← map_mul, hc.eq, map_mul, Module.End.mul_apply, hu,
        map_zero])
    ((Submodule.ne_bot_iff _).2 ⟨w, LinearMap.mem_ker.2 hzw, hw⟩)
  have hμ' : ∀ x, A x *ᵥ v = μ x • v := hμ
  refine ⟨μ, ⟨v, hv0, hμ'⟩, smul_left_injective L hv0 (sub_eq_zero.1 ?_)⟩
  have hv' : (Matrix.scalar n z - B) *ᵥ v = 0 := hv
  rw [sub_mulVec, hB, linearCombination_mulVec hμ'] at hv'
  exact Eq.trans (by ext; simp) hv'

/-- A system of joint eigenvalues of the matrices specialised at a point is the image of a system
of joint eigenvalues under any extension of the point to the integral closure. -/
theorem exists_isEigenSystem_lift {R L : Type*} [CommRing R] [Algebra ℂ R] [Field L]
    [IsAlgClosed L] [Algebra R L] {X n : Type*} [Fintype n] [DecidableEq n]
    {A : X → Matrix n n R} (hA : ∀ x y, Commute (A x) (A y)) (φ : R →ₐ[ℂ] ℂ)
    (ψ : integralClosure R L →+* ℂ) (hψ : ∀ r, ψ (algebraMap R _ r) = φ r) {ν : X → ℂ}
    (hν : IsEigenSystem (fun x => (A x).map φ) ν) :
    ∃ μ, ∃ hμ : IsEigenSystem (fun x => (A x).map (algebraMap R L)) μ,
      ∀ x, ψ ⟨μ x, hμ.isIntegral x⟩ = ν x := by
  classical
  let _ : Algebra ℂ L := ((algebraMap R L).comp (algebraMap ℂ R)).toAlgebra
  have hCL : ∀ c : ℂ, algebraMap ℂ L c = algebraMap R L (algebraMap ℂ R c) := fun _ => rfl
  by_contra hno
  set T := (finite_setOf_isEigenSystem fun x => (A x).map (algebraMap R L)).toFinset
  have hT : ∀ μ : T, IsEigenSystem (fun x => (A x).map (algebraMap R L)) μ.1 :=
    fun μ => (finite_setOf_isEigenSystem fun x => (A x).map (algebraMap R L)).mem_toFinset.1 μ.2
  obtain ⟨b, hb⟩ := exists_separating_combination (F := ℂ) (T.attach.image
    fun μ : T => fun x => ψ ⟨μ.1 x, (hT μ).isIntegral x⟩ - ν x)
    fun f hf h0 => hno <| by
      obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hf
      exact ⟨μ.1, hT μ, fun x => sub_eq_zero.1 (congrFun h0 x)⟩
  set B : Matrix n n R := Finsupp.linearCombination ℂ A b
  have hBL : B.map (algebraMap R L) =
      Finsupp.linearCombination ℂ (fun x => (A x).map (algebraMap R L)) b := by
    simp only [B, Finsupp.linearCombination_apply, Finsupp.sum]
    ext a a'
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, map_sum]
    simp [Algebra.smul_def, hCL]
  have hBφ : B.map φ = Finsupp.linearCombination ℂ (fun x => (A x).map φ) b := by
    simp only [B, Finsupp.linearCombination_apply, Finsupp.sum]
    ext a a'
    simp [Matrix.sum_apply, map_sum]
  obtain ⟨w, hw, hνw⟩ := hν
  have hνroot : (B.map φ).charpoly.IsRoot (Finsupp.linearCombination ℂ ν b) := by
    rw [Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    refine ⟨w, hw, ?_⟩
    rw [sub_mulVec, hBφ, linearCombination_mulVec hνw]
    simp
  set BL := B.map (algebraMap R L)
  have hzint : ∀ z ∈ BL.charpoly.roots, z ∈ integralClosure R L := fun z hz =>
    ⟨B.charpoly, charpoly_monic _, by
      rw [Polynomial.eval₂_eq_eval_map, ← charpoly_map]
      exact (Polynomial.mem_roots (charpoly_monic BL).ne_zero).1 hz⟩
  set rs : Multiset (integralClosure R L) :=
    BL.charpoly.roots.pmap (fun z hz => (⟨z, hz⟩ : integralClosure R L)) hzint
  have hrs : rs.map Subtype.val = BL.charpoly.roots := by
    simp only [rs]
    rw [Multiset.map_pmap]
    exact (Multiset.pmap_eq_map _ id _ _).trans (Multiset.map_id _)
  have hfac : B.charpoly.map (algebraMap R (integralClosure R L)) =
      (rs.map fun z => Polynomial.X - Polynomial.C z).prod := by
    apply Polynomial.map_injective (integralClosure R L).val.toRingHom Subtype.val_injective
    rw [Polynomial.map_map, show (integralClosure R L).val.toRingHom.comp
        (algebraMap R (integralClosure R L)) = algebraMap R L from rfl,
      ← charpoly_map, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic BL)]
    congr 1
    rw [← hrs, Multiset.map_map]
    congr 1
    funext z
    simp
  have hev : Polynomial.eval (Finsupp.linearCombination ℂ ν b)
      ((B.charpoly.map (algebraMap R (integralClosure R L))).map ψ) = 0 := by
    rw [Polynomial.map_map, show ψ.comp (algebraMap R (integralClosure R L)) = φ.toRingHom from
        RingHom.ext fun r => hψ r,
      ← charpoly_map]
    exact hνroot
  rw [hfac, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
    Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hev
  obtain ⟨z, hz, hz0⟩ := hev
  obtain ⟨z', hz', rfl⟩ := Multiset.mem_pmap.1 hz
  obtain ⟨μ, hμ, hzμ⟩ := exists_isEigenSystem_of_mem_roots (b := b) (z := z')
    (A := fun x => (A x).map (algebraMap R L))
    (fun x y => (hA x y).map (algebraMap R L).mapMatrix) (by rw [← hBL]; exact hz')
  refine hb _ (Finset.mem_image.2
    ⟨⟨μ, by simpa [T] using hμ⟩, Finset.mem_attach _ _, rfl⟩) ?_
  have hO : (⟨z', hzint z' hz'⟩ : (integralClosure R L)) =
      ∑ x ∈ b.support,
        algebraMap R (integralClosure R L) (algebraMap ℂ R (b x)) * ⟨μ x, hμ.isIntegral x⟩ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    refine hzμ.trans ?_
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def, hCL]
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz0
  rw [hO, map_sum] at hz0
  simp only [map_mul, hψ, AlgHom.commutes] at hz0
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] at hz0 ⊢
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  exact hz0.symm

/-- A solution of the system above an algebraically closed field `L` gives one in `L`. -/
theorem exists_descended_solution {R L Ω : Type*} [CommRing R] [Field L] [IsAlgClosed L]
    [Field Ω] [Algebra R L] [Algebra R Ω] [Algebra L Ω] [IsScalarTower R L Ω]
    {X σ ι : Type*} [Finite σ] (E : ι → MvPolynomial (σ ⊕ X) R) (g : MvPolynomial σ R)
    (μ : X → L) {q : σ → Ω}
    (hq : ∀ i, MvPolynomial.aeval (Sum.elim q fun x => algebraMap L Ω (μ x)) (E i) = 0)
    (hqg : MvPolynomial.aeval q g ≠ 0) :
    ∃ p : σ → L, (∀ i, MvPolynomial.aeval (Sum.elim p μ) (E i) = 0) ∧
      MvPolynomial.aeval p g ≠ 0 := by
  obtain ⟨p, hp, hpg⟩ := exists_solution_of_isAlgClosed (Ω := Ω)
    (fun i => MvPolynomial.aeval (Sum.elim MvPolynomial.X fun x => MvPolynomial.C (μ x)) (E i))
    (MvPolynomial.map (algebraMap R L) g) (q := q) (u := (MvPolynomial.aeval q g)⁻¹)
    (fun i => by
      rw [← AlgHom.restrictScalars_apply R, MvPolynomial.comp_aeval_apply]
      refine Eq.trans ?_ (hq i)
      congr 2
      funext a
      rcases a with a | a <;> simp)
    (by rw [MvPolynomial.aeval_map_algebraMap, mul_inv_cancel₀ hqg])
  refine ⟨p, fun i => ?_, ?_⟩
  · refine Eq.trans ?_ (hp i)
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.restrictScalars_apply R (MvPolynomial.aeval p),
      MvPolynomial.comp_aeval_apply]
    congr 2
    funext a
    rcases a with a | a <;> simp
  · rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_map_algebraMap] at hpg
    exact hpg

/-- A solution whose values have denominators invertible at a point specialises to a solution at
that point. -/
theorem exists_specialised_solution {R L : Type*} [CommRing R] [Algebra ℂ R] [Field L]
    [Algebra R L] (φ : R →ₐ[ℂ] ℂ) (ψ : integralClosure R L →+* ℂ)
    (hψ : ∀ r, ψ (algebraMap R _ r) = φ r) {X σ ι : Type*}
    (E : ι → MvPolynomial (σ ⊕ X) R) (g : MvPolynomial σ R) (μ : X → L)
    (hμint : ∀ x, IsIntegral R (μ x))
    {ν : X → ℂ} (hμν : ∀ x, ψ ⟨μ x, hμint x⟩ = ν x) {q : σ → L}
    (hq : ∀ i, MvPolynomial.aeval (Sum.elim q μ) (E i) = 0) (hqg : MvPolynomial.aeval q g ≠ 0)
    {r : σ → R} (hr : ∀ a, φ (r a) ≠ 0 ∧ IsIntegral R (algebraMap R L (r a) * q a)) {s : R}
    (hs : φ s ≠ 0 ∧ IsIntegral R (algebraMap R L s * (MvPolynomial.aeval q g)⁻¹)) :
    ∃ p : σ → ℂ, (∀ i, MvPolynomial.eval₂ φ.toRingHom (Sum.elim p ν) (E i) = 0) ∧
      MvPolynomial.eval₂ φ.toRingHom p g ≠ 0 := by
  set M : Submonoid (integralClosure R L) :=
    (Submonoid.comap φ.toRingHom.toMonoidHom (nonZeroDivisors ℂ)).map
      (algebraMap R (integralClosure R L))
  have hMψ : ∀ m : M, IsUnit (ψ m) := by
    rintro ⟨_, r, hr, rfl⟩
    rw [hψ]
    exact isUnit_iff_ne_zero.2 (nonZeroDivisors.ne_zero (Submonoid.mem_comap.1 hr))
  have hM0 : M ≤ nonZeroDivisors (integralClosure R L) := fun m hm =>
    mem_nonZeroDivisors_of_ne_zero fun h => (hMψ ⟨m, hm⟩).ne_zero (by simp [h])
  have hML : ∀ m : M, IsUnit ((integralClosure R L).val.toRingHom m) := fun m =>
    isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.ne_zero (hM0 m.2) (Subtype.val_injective h)
  set B := Localization M
  set emb : B →+* L := IsLocalization.lift hML
  set pt : B →+* ℂ := IsLocalization.lift hMψ
  have hemb : Function.Injective emb := (IsLocalization.lift_injective_iff hML).2 fun u v =>
    ⟨fun h => congrArg _ (IsLocalization.injective B hM0 h),
      fun h => congrArg _ (Subtype.val_injective h)⟩
  have hcl : ∀ z r, φ r ≠ 0 → IsIntegral R (algebraMap R L r * z) → ∃ b : B, emb b = z := by
    intro z r hr hz
    refine ⟨IsLocalization.mk' B (⟨_, hz⟩ : (integralClosure R L))
      (⟨algebraMap R (integralClosure R L) r, Submonoid.mem_map.2
        ⟨r, Submonoid.mem_comap.2 (mem_nonZeroDivisors_of_ne_zero hr), rfl⟩⟩ : M), ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    rfl
  set base : R →+* B :=
    (algebraMap (integralClosure R L) B).comp (algebraMap R (integralClosure R L))
  have hembR : emb.comp base = algebraMap R L := by
    ext r
    simp only [emb, base, RingHom.comp_apply, IsLocalization.lift_eq]
    rfl
  have hptR : pt.comp base = φ.toRingHom := by
    ext r
    simp only [pt, base, RingHom.comp_apply, IsLocalization.lift_eq]
    exact hψ r
  choose qB hqB using fun a => hcl (q a) _ (hr a).1 (hr a).2
  obtain ⟨gB, hgB⟩ := hcl _ _ hs.1 hs.2
  refine ⟨fun a => pt (qB a), fun i => ?_, ?_⟩
  · have h0 : MvPolynomial.eval₂ base
        (Sum.elim qB fun x => algebraMap (integralClosure R L) B ⟨μ x, hμint x⟩) (E i) = 0 := by
      apply hemb
      rw [MvPolynomial.eval₂_comp_left, hembR, map_zero]
      refine Eq.trans ?_ (hq i)
      rw [MvPolynomial.aeval_def]
      congr 1
      funext a
      rcases a with a | a
      · exact hqB a
      · exact IsLocalization.lift_eq hML _
    have := (congrArg pt h0).trans (map_zero _)
    rw [MvPolynomial.eval₂_comp_left, hptR] at this
    refine Eq.trans ?_ this
    congr 1
    funext a
    rcases a with a | a
    · rfl
    · exact (hμν a).symm.trans (IsLocalization.lift_eq hMψ _).symm
  · have h1 : MvPolynomial.eval₂ base qB g * gB = 1 := by
      apply hemb
      rw [map_mul, MvPolynomial.eval₂_comp_left, hembR, hgB, map_one,
        show emb ∘ qB = q from funext hqB, ← MvPolynomial.aeval_def]
      exact mul_inv_cancel₀ hqg
    have := (congrArg pt h1).trans (map_one _)
    rw [map_mul, MvPolynomial.eval₂_comp_left, hptR] at this
    exact left_ne_zero_of_mul_eq_one this

/-- **Specialisation of joint eigenvalues.** Let the matrices `A x` over a domain `R` commute.  If
every system of joint eigenvalues in an algebraically closed field above `R` can be completed by
`σ` further values to a solution of the equations `E` and the inequation `g`, then some nonzero
`P` of `R` has this property at every point where it does not vanish. -/
theorem exists_ne_zero_forall_specialisation {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] (hR : Function.Injective (algebraMap R Ω))
    {X n σ ι : Type*} [Fintype n] [DecidableEq n] [Finite σ]
    (A : X → Matrix n n R) (hA : ∀ x y, Commute (A x) (A y))
    (E : ι → MvPolynomial (σ ⊕ X) R) (g : MvPolynomial σ R)
    (hΩ : ∀ μ : X → Ω, IsEigenSystem (fun x => (A x).map (algebraMap R Ω)) μ →
      ∃ q : σ → Ω, (∀ i, MvPolynomial.aeval (Sum.elim q μ) (E i) = 0) ∧
        MvPolynomial.aeval q g ≠ 0) :
    ∃ P : R, P ≠ 0 ∧ ∀ φ : R →ₐ[ℂ] ℂ, φ P ≠ 0 →
      ∀ ν : X → ℂ, IsEigenSystem (fun x => (A x).map φ) ν →
        ∃ q : σ → ℂ, (∀ i, MvPolynomial.eval₂ φ.toRingHom (Sum.elim q ν) (E i) = 0) ∧
          MvPolynomial.eval₂ φ.toRingHom q g ≠ 0 := by
  classical
  have := Fintype.ofFinite σ
  set K := FractionRing R
  set L := AlgebraicClosure K
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  let _ : Algebra K Ω := (IsFractionRing.lift hR).toAlgebra
  have : IsScalarTower R K Ω :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap hR r).symm
  let j : L →ₐ[K] Ω := IsAlgClosed.lift
  have hj : ∀ r, j (algebraMap R L r) = algebraMap R Ω r := fun r => by
    rw [IsScalarTower.algebraMap_apply R K L, j.commutes, ← IsScalarTower.algebraMap_apply]
  let _ : Algebra L Ω := j.toRingHom.toAlgebra
  have : IsScalarTower R L Ω := IsScalarTower.of_algebraMap_eq fun r => (hj r).symm
  set AL := fun x => (A x).map (algebraMap R L)
  set T := (finite_setOf_isEigenSystem AL).toFinset
  have hsol : ∀ μ ∈ T, ∃ q : σ → L, (∀ i, MvPolynomial.aeval (Sum.elim q μ) (E i) = 0) ∧
      MvPolynomial.aeval q g ≠ 0 := by
    intro μ hμ
    obtain ⟨w, hw, hμw⟩ : IsEigenSystem AL μ := by simpa [T] using hμ
    obtain ⟨q, hq, hqg⟩ := hΩ (fun x => j (μ x)) ⟨fun a => j (w a),
      fun h => hw (funext fun a => j.injective (by simpa using congrFun h a)),
      fun x => funext fun a => by
        have := congrArg j (congrFun (hμw x) a)
        simpa [AL, Matrix.mulVec, dotProduct, map_sum, hj] using this⟩
    exact exists_descended_solution E g μ hq hqg
  choose q hq hqg using hsol
  have : Algebra.IsAlgebraic R L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := K) (C := L)).2 inferInstance
  have den : ∀ z : L, ∃ c : R, c ≠ 0 ∧ IsIntegral R (algebraMap R L c * z) := fun z => by
    obtain ⟨⟨c, hc⟩, h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors R)
      (Rₘ := K) z (Algebra.IsIntegral.isIntegral z)
    exact ⟨c, nonZeroDivisors.ne_zero hc, by simpa [Submonoid.smul_def, Algebra.smul_def] using h⟩
  choose c hc hcint using den
  set c' : T → R := fun μ =>
    c (MvPolynomial.aeval (q μ.1 μ.2) g)⁻¹ * ∏ a, c (q μ.1 μ.2 a)
  refine ⟨∏ μ, c' μ, Finset.prod_ne_zero_iff.2 fun μ _ =>
    mul_ne_zero (hc _) (Finset.prod_ne_zero_iff.2 fun a _ => hc _), fun φ hφ ν hν => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_extension_of_isIntegral (R' := integralClosure R L)
    (fun a b h => hRL (congrArg (Subtype.val) h)) φ
  obtain ⟨μ, hμE, hμν⟩ := exists_isEigenSystem_lift hA φ ψ hψ hν
  have hμ : μ ∈ T := (finite_setOf_isEigenSystem AL).mem_toFinset.2 hμE
  have hc'φ : φ (c' ⟨μ, hμ⟩) ≠ 0 := by
    rw [map_prod] at hφ
    exact Finset.prod_ne_zero_iff.1 hφ _ (Finset.mem_univ _)
  simp only [c', map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hc'φ
  exact exists_specialised_solution φ ψ hψ E g μ hμE.isIntegral hμν (hq μ hμ) (hqg μ hμ)
    (fun a => ⟨hc'φ.2 a (Finset.mem_univ _), hcint _⟩) ⟨hc'φ.1, hcint _⟩

end Specialisation

end GarsideBaxter.Transfer

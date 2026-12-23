import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.RingTheory.AdjoinRoot

/-!
# The length of a quotient by a lattice is that of its volumes

Let `N` be a module with a volume form `ω` of degree `n` and a tuple of unit volume over a finite
algebra `Q` over a field that one element generates.  If the powers of an ideal grow in dimension
like those of an equation, a submodule that contains the multiples by it has for codimension that
of the ideal of its volumes.

## Main definitions

* `LanglandsSpectral.volumeIdeal ω L`: the ideal of the volumes of the tuples in `L`.

## Main results

* `LanglandsSpectral.finrank_quotient_eq_volumeIdeal_polynomial`: over polynomials.
* `LanglandsSpectral.finrank_quotient_eq_volumeIdeal`: over a monogenic algebra.
-/

noncomputable section

open Module Polynomial

namespace LanglandsSpectral

section Ideal

variable {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N] {n : ℕ}

/-- The ideal of the volumes of the tuples in a submodule. -/
def volumeIdeal (ω : N [⋀^Fin n]→ₗ[S] S) (L : Submodule S N) : Ideal S :=
  Ideal.span {a | ∃ v : Fin n → N, (∀ i, v i ∈ L) ∧ ω v = a}

/-- The volume of a tuple in the submodule lies in the ideal. -/
theorem apply_mem_volumeIdeal (ω : N [⋀^Fin n]→ₗ[S] S) {L : Submodule S N} {v : Fin n → N}
    (hv : ∀ i, v i ∈ L) : ω v ∈ volumeIdeal ω L :=
  Ideal.subset_span ⟨v, hv, rfl⟩

/-- The volumes of combinations of a tuple are multiples of its volume by determinants. -/
theorem apply_linearCombination (ω : N [⋀^Fin n]→ₗ[S] S) (v : Fin n → N)
    (c : Fin n → Fin n → S) :
    ω (fun l => ∑ i, c l i • v i) = (Matrix.of c).det * ω v := by
  classical
  have h : ∀ w : Fin n → Fin n → S, ω (fun l => Fintype.linearCombination S v (w l)) =
      ω (fun l => Fintype.linearCombination S v (Pi.basisFun S (Fin n) l)) *
        (Pi.basisFun S (Fin n)).det w := fun w =>
    DFunLike.congr_fun ((ω.compLinearMap (Fintype.linearCombination S v)).eq_smul_basis_det
      (Pi.basisFun S (Fin n))) w
  have hv : (fun l => Fintype.linearCombination S v (Pi.basisFun S (Fin n) l)) = v :=
    funext fun l => by simp [Pi.basisFun_apply]
  rw [show (fun l => ∑ i, c l i • v i) = fun l => Fintype.linearCombination S v (c l) from
    funext fun l => (Fintype.linearCombination_apply S v (c l)).symm, h, hv, mul_comm,
    Pi.basisFun_det_apply]

end Ideal

section Polynomial

variable {K : Type*} [Field K]

/-- A polynomial other than zero has finite quotient, of dimension its degree. -/
theorem finite_quotient_span_polynomial {f : K[X]} (hf : f ≠ 0) :
    Module.Finite K (K[X] ⧸ Ideal.span {f}) :=
  (AdjoinRoot.powerBasis hf).finite

/-- **Over polynomials the codimension of a lattice is that of its volumes.** -/
theorem finrank_quotient_eq_volumeIdeal_polynomial {n : ℕ}
    (L : Submodule K[X] (Fin n → K[X])) {q : K[X]} (hq : q ≠ 0)
    (hL : ∀ v : Fin n → K[X], q • v ∈ L) :
    finrank K ((Fin n → K[X]) ⧸ L) =
      finrank K (K[X] ⧸ volumeIdeal (Pi.basisFun K[X] (Fin n)).det L) := by
  classical
  set b := Pi.basisFun K[X] (Fin n)
  have h : finrank K[X] L = finrank K[X] (Fin n → K[X]) := by
    refine le_antisymm (Submodule.finrank_le L) (LinearMap.finrank_le_finrank_of_injective
        (f := (q • LinearMap.id : (Fin n → K[X]) →ₗ[K[X]] _).codRestrict L hL) fun v w e => ?_)
    exact smul_right_injective _ hq (congrArg Subtype.val e)
  set a := L.smithNormalFormCoeffs b h
  set bM := L.smithNormalFormTopBasis b h
  set bL := L.smithNormalFormBotBasis b h
  have ha : ∀ i, a i ≠ 0 := L.smithNormalFormCoeffs_ne_zero b h
  have hdet : b.det (fun i => (bL i : Fin n → K[X])) = (∏ i, a i) * b.det bM := by
    rw [funext fun i => L.smithNormalFormBotBasis_def b h i]
    exact b.det.map_smul_univ a bM
  have hvol : volumeIdeal b.det L = Ideal.span {∏ i, a i} := by
    refine le_antisymm (Ideal.span_le.2 ?_) ?_
    · rintro _ ⟨v, hv, rfl⟩
      have := DFunLike.congr_fun ((b.det.compLinearMap L.subtype).eq_smul_basis_det bL)
        (fun i => ⟨v i, hv i⟩)
      simp only [AlternatingMap.compLinearMap_apply, Submodule.subtype_apply,
        AlternatingMap.smul_apply, smul_eq_mul] at this
      rw [SetLike.mem_coe, this, hdet]
      exact Ideal.mem_span_singleton.2 ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    · rw [Ideal.span_singleton_le_iff_mem]
      refine (Ideal.mul_unit_mem_iff_mem _ (b.isUnit_det bM)).1 ?_
      rw [← hdet]
      exact apply_mem_volumeIdeal _ fun i => (bL i).2
  have hne : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha i
  have := fun i => finite_quotient_span_polynomial (ha i)
  rw [hvol, finrank_quotient_span_eq_natDegree,
    ((L.quotientEquivPiSpan b h).restrictScalars K).finrank_eq, Module.finrank_pi_fintype,
    Polynomial.natDegree_prod _ _ fun i _ => ha i]
  exact Finset.sum_congr rfl fun i _ => finrank_quotient_span_eq_natDegree

end Polynomial

section Monogenic

variable {K Q N : Type*} [Field K] [CommRing Q] [Algebra K Q] [Module.Finite K Q] [AddCommGroup N]
  [Module Q N] [Module K N] [IsScalarTower K Q N] {n : ℕ}

/-- **Over a monogenic algebra the codimension of a lattice is that of its volumes.** -/
theorem finrank_quotient_eq_volumeIdeal {x : Q} (hx : Function.Surjective (aeval (R := K) x))
    {J : Ideal Q} (hJn : J ^ n = ⊥) (hdim : finrank K Q = n * finrank K (Q ⧸ J))
    (ω : N [⋀^Fin n]→ₗ[Q] Q) {v : Fin n → N} (hv : IsUnit (ω v))
    (hspan : ∀ w, ω v • w ∈ Submodule.span Q (Set.range v)) {L : Submodule Q N}
    (hL : ∀ t ∈ J, ∀ w, t • w ∈ L) :
    finrank K (N ⧸ L) = finrank K (Q ⧸ volumeIdeal ω L) := by
  classical
  let π : K[X] →ₐ[K] Q := aeval x
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (J.comap π.toRingHom)).1
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal (RingHom.ker π.toRingHom)).1
  have hq' : ∀ g, π g ∈ J ↔ g ∈ Ideal.span {q} := fun g => SetLike.ext_iff.1 hq g
  have hp' : ∀ g, π g = 0 ↔ g ∈ Ideal.span {p} := fun g => SetLike.ext_iff.1 hp g
  let e : (K[X] ⧸ Ideal.span {p}) ≃ₗ[K] Q :=
    ((Ideal.span {p}).restrictScalars K).quotEquivOfEq (LinearMap.ker π.toLinearMap)
      (SetLike.ext fun g => (hp' g).symm) ≪≫ₗ π.toLinearMap.quotKerEquivOfSurjective hx
  let e' : (K[X] ⧸ Ideal.span {q}) ≃ₗ[K] Q ⧸ J :=
    ((Ideal.span {q}).restrictScalars K).quotEquivOfEq
      (LinearMap.ker ((J.restrictScalars K).mkQ ∘ₗ π.toLinearMap))
      (SetLike.ext fun g => ((Submodule.Quotient.mk_eq_zero _).trans (hq' g)).symm) ≪≫ₗ
      ((J.restrictScalars K).mkQ ∘ₗ π.toLinearMap).quotKerEquivOfSurjective
        ((Submodule.mkQ_surjective _).comp hx)
  have hp0 : p ≠ 0 := by
    rintro rfl
    have hinj : Function.Injective π := (injective_iff_map_eq_zero π).2 fun g hg => by
      simpa [Ideal.span_singleton_zero] using (hp' g).1 hg
    exact Polynomial.not_finite (Module.Finite.of_injective π.toLinearMap hinj)
  have hqp : q ∣ p := Ideal.mem_span_singleton.1 ((hq' p).1 (by
    rw [(hp' p).2 (Ideal.mem_span_singleton_self p)]; exact zero_mem _))
  have hq0 : q ≠ 0 := fun h => hp0 (zero_dvd_iff.1 (h ▸ hqp))
  have hqn : p ∣ q ^ n := Ideal.mem_span_singleton.1 ((hp' _).1 (by
    rw [← Ideal.mem_bot, ← hJn, map_pow]
    exact Ideal.pow_mem_pow ((hq' q).2 (Ideal.mem_span_singleton_self q)) n))
  have hassoc : Associated p (q ^ n) := Polynomial.associated_of_dvd_of_natDegree_le hqn
    (pow_ne_zero n hq0) (by
      rw [Polynomial.natDegree_pow, ← finrank_quotient_span_eq_natDegree (f := q), e'.finrank_eq,
        ← hdim, ← e.finrank_eq, finrank_quotient_span_eq_natDegree])
  let : Algebra K[X] Q := π.toRingHom.toAlgebra
  let : Module K[X] N := Module.compHom N π.toRingHom
  have : IsScalarTower K[X] Q N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower K K[X] N := IsScalarTower.of_algebraMap_smul fun r w => by
    show π (algebraMap K K[X] r) • w = r • w
    rw [AlgHom.commutes, algebraMap_smul]
  let ψ : (Fin n → K[X]) →ₗ[K[X]] N := Fintype.linearCombination K[X] v
  have hψ : ∀ c, ψ c = ∑ i, π (c i) • v i := fun c => Fintype.linearCombination_apply _ _ _
  have hψs : Function.Surjective ψ := fun w => by
    obtain ⟨u, hu⟩ := hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 (hspan ((↑u⁻¹ : Q) • w))
    choose g hg using fun i => hx (c i)
    refine ⟨g, (hψ g).trans ?_⟩
    rw [Finset.sum_congr rfl fun i _ => congrArg (· • v i) (hg i), hc, smul_smul, ← hu,
      Units.mul_inv, one_smul]
  set L' : Submodule K[X] (Fin n → K[X]) := (L.restrictScalars K[X]).comap ψ
  have hL' : ∀ c : Fin n → K[X], q • c ∈ L' := fun c => by
    show ψ (q • c) ∈ L
    rw [map_smul]
    exact hL _ ((hq' q).2 (Ideal.mem_span_singleton_self q)) _
  let E : ((Fin n → K[X]) ⧸ L') ≃ₗ[K] N ⧸ L :=
    (L'.restrictScalars K).quotEquivOfEq
      (LinearMap.ker ((L.restrictScalars K).mkQ ∘ₗ ψ.restrictScalars K))
      (SetLike.ext fun c =>
        (Submodule.Quotient.mk_eq_zero (L.restrictScalars K) (x := ψ c)).symm) ≪≫ₗ
      ((L.restrictScalars K).mkQ ∘ₗ ψ.restrictScalars K).quotKerEquivOfSurjective
        ((Submodule.mkQ_surjective _).comp hψs)
  set D' := volumeIdeal (Pi.basisFun K[X] (Fin n)).det L'
  have happ : ∀ c : Fin n → Fin n → K[X],
      ω (fun l => ψ (c l)) = π ((Pi.basisFun K[X] (Fin n)).det c) * ω v := fun c => by
    rw [funext fun l => hψ (c l), apply_linearCombination, Pi.basisFun_det_apply, AlgHom.map_det]
    rfl
  have hker : ∀ g, π g = 0 → g ∈ D' := fun g hg => by
    have hg' : g ∈ Ideal.span {q ^ n} := by
      rw [← Ideal.span_singleton_eq_span_singleton.2 hassoc]
      exact (hp' g).1 hg
    refine (Ideal.span_singleton_le_iff_mem _).2 ?_ hg'
    have : q ^ n = (Pi.basisFun K[X] (Fin n)).det fun l => q • Pi.single l (1 : K[X]) := by
      rw [AlternatingMap.map_smul_univ, ← funext fun l => Pi.basisFun_apply K[X] (Fin n) l,
        Basis.det_self, smul_eq_mul, mul_one, Fin.prod_const]
    rw [this]
    exact apply_mem_volumeIdeal _ fun l => hL' _
  have hvol : (volumeIdeal ω L).comap π.toRingHom = D' := by
    have himage : volumeIdeal ω L = D'.map π.toRingHom := by
      refine le_antisymm (Ideal.span_le.2 ?_) ?_
      · rintro _ ⟨w, hw, rfl⟩
        choose c hc using fun l => hψs (w l)
        rw [SetLike.mem_coe, show w = fun l => ψ (c l) from (funext hc).symm, happ]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
          (apply_mem_volumeIdeal _ fun l => show ψ (c l) ∈ L by rw [hc]; exact hw l))
      · rw [Ideal.map_le_iff_le_comap]
        refine Ideal.span_le.2 ?_
        rintro _ ⟨c, hc, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap]
        refine (Ideal.mul_unit_mem_iff_mem _ hv).1 ?_
        exact (happ c) ▸ apply_mem_volumeIdeal ω fun l => hc l
    rw [himage, Ideal.comap_map_of_surjective π.toRingHom hx, sup_eq_left]
    exact fun g hg => hker g hg
  let ED : (K[X] ⧸ D') ≃ₗ[K] Q ⧸ volumeIdeal ω L :=
    (D'.restrictScalars K).quotEquivOfEq
      (LinearMap.ker (((volumeIdeal ω L).restrictScalars K).mkQ ∘ₗ π.toLinearMap))
      (SetLike.ext fun g =>
        ((Submodule.Quotient.mk_eq_zero ((volumeIdeal ω L).restrictScalars K) (x := π g)).trans
          (SetLike.ext_iff.1 hvol g)).symm) ≪≫ₗ
      (((volumeIdeal ω L).restrictScalars K).mkQ ∘ₗ π.toLinearMap).quotKerEquivOfSurjective
        ((Submodule.mkQ_surjective _).comp hx)
  rw [← E.finrank_eq, ← ED.finrank_eq]
  exact finrank_quotient_eq_volumeIdeal_polynomial L' hq0 hL'

end Monogenic

end LanglandsSpectral

end

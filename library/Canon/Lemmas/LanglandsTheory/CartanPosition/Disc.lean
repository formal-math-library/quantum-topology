import Canon.Lemmas.LanglandsTheory.CartanPosition.Expansion
import Canon.Lemmas.LanglandsSpectral.HK.DiscMonogenic
import Canon.Lemmas.LanglandsSpectral.HK.Torsor.DiscDescent
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple
import Mathlib.RingTheory.LaurentSeries

/-!
# The disc around one point with values in a field

Around one point of a curve with values in a field the functions on the disc are the power series
over the field, the ideal of the graph is that of the variable, and the functions on the punctured
disc are the Laurent series.

## Main results

* `LanglandsTheory.exists_algEquiv_powerSeries_discRing`: the disc.
* `LanglandsTheory.exists_ringEquiv_laurentSeries`: the punctured disc.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands (discRing discKer pointDiscIdeal puncturedAt toPuncturedAt)
open scoped PowerSeries LaurentSeries

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] [Subsingleton I] {R : Type u} [Field R]
  [Algebra k R] (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)) (i : I)

omit [IsAlgClosed k] in
/-- For one point the ideal of its graph is that of the graphs. -/
theorem pointDiscIdeal_eq_discKer_of_subsingleton : pointDiscIdeal x i = discKer x 0 := by
  classical
  refine le_antisymm ?_ fun r hr => ?_
  · have := ClassicalLanglands.prod_pointDiscIdeal_le x
    rwa [Fintype.prod_subsingleton _ i] at this
  · rw [ClassicalLanglands.mem_discKer] at hr
    rw [ClassicalLanglands.pointDiscIdeal, Ideal.mem_comap, hr]
    exact zero_mem _

include i in
/-- **The functions on the disc around one point with values in a field are the power series**,
the variable generating the ideal of the graph. -/
theorem exists_algEquiv_powerSeries_discRing :
    ∃ (ϖ : discRing x) (e : discRing x ≃ₐ[R] R⟦X⟧),
      pointDiscIdeal x i = Ideal.span {ϖ} ∧ e ϖ = PowerSeries.X := by
  have hm := LanglandsSpectral.isMonogenicOfDegree_discKer
    (ClassicalLanglands.isDiscInclusion_discInclusion x)
  have := hm.finite_quotient
  have hfin : ∀ e, Module.finrank R (discRing x ⧸ discKer x 0 ^ e) = e := fun e => by
    have h := hm.rankAtStalk_quotient e ⟨⊥, Ideal.isPrime_bot⟩
    rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
      show Fintype.card I = 1 from Fintype.card_eq_one_iff.2 ⟨i, fun j => Subsingleton.elim j i⟩,
      mul_one] at h
    exact h
  let e₁ : (discRing x ⧸ discKer x 0 ^ 1) ≃ₐ[R] discRing x ⧸ discKer x 0 :=
    Ideal.quotientEquivAlgOfEq R (pow_one _)
  have : Module.Finite R (discRing x ⧸ discKer x 0) := Module.Finite.equiv e₁.toLinearEquiv
  have h₁ : Module.finrank R (discRing x ⧸ discKer x 0) = 1 := by
    rw [← e₁.toLinearEquiv.finrank_eq, hfin]
  have hc := LanglandsSpectral.isAdicComplete_discKer x
  obtain ⟨ϖ, -, hϖ⟩ := exists_span_singleton_of_finrank (k := R) (discKer x 0)
    (ClassicalLanglands.fg_discKer_zero x) (IsAdicComplete.le_jacobson_bot _) h₁ (hfin 2)
  have ht : ϖ ∈ nonZeroDivisors (discRing x) := by
    refine mem_nonZeroDivisors_iff_right.2 fun s hs =>
      (ClassicalLanglands.isDiscInclusion_discInclusion x).eq_zero_of_forall_mem_discKer_mul
        fun a ha => ?_
    rw [hϖ, Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [mul_assoc, mul_comm ϖ, hs, mul_zero]
  have : Nontrivial (discRing x ⧸ discKer x 0) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) h₁
  have hb : Function.Bijective (algebraMap R (discRing x ⧸ discKer x 0)) :=
    ⟨RingHom.injective _, fun q => by
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h₁ (x := 1) one_ne_zero q
      exact ⟨c, (Algebra.algebraMap_eq_smul_one c)⟩⟩
  let ε : discRing x →ₐ[R] R :=
    (AlgEquiv.ofBijective (Algebra.ofId R _) hb).symm.toAlgHom.comp (Ideal.Quotient.mkₐ R _)
  have hε : RingHom.ker ε = Ideal.span {ϖ} := by
    rw [← hϖ]
    ext r
    simp [ε, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have : IsAdicComplete (Ideal.span {ϖ}) (discRing x) := hϖ ▸ hc
  refine ⟨ϖ, AlgEquiv.ofBijective _ (expansionAt_bijective ε hε ht),
    (pointDiscIdeal_eq_discKer_of_subsingleton x i).trans hϖ, ?_⟩
  exact expansionAt_self ε hε ht

omit [IsAlgClosed k] in
/-- The disc punctured at its only point is where a generator of the ideal does not vanish. -/
theorem puncturedAt_eq_basicOpen {P : Set I} (hP : i ∈ P) {ϖ : discRing x}
    (h : pointDiscIdeal x i = Ideal.span {ϖ}) :
    puncturedAt x P = (PrimeSpectrum.basicOpen ϖ : (Spec (discRing x)).Opens) := by
  refine TopologicalSpace.Opens.ext ?_
  refine Eq.trans ?_ (PrimeSpectrum.basicOpen_eq_zeroLocus_compl ϖ).symm
  change (⋃ j ∈ P, PrimeSpectrum.zeroLocus (pointDiscIdeal x j : Set (discRing x)))ᶜ = _
  refine congrArg (fun s : Set (PrimeSpectrum (discRing x)) => sᶜ)
    (Set.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩)
  · obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 hp
    rw [Subsingleton.elim j i, h, PrimeSpectrum.zeroLocus_span] at hj
    exact hj
  · refine Set.mem_iUnion₂.2 ⟨i, hP, ?_⟩
    rw [h, PrimeSpectrum.zeroLocus_span]
    exact hp

/-- **The functions on the punctured disc around one point with values in a field are the Laurent
series**, compatibly with an identification of the functions on the disc. -/
theorem exists_ringEquiv_laurentSeries {P : Set I} (hP : i ∈ P) {ϖ : discRing x}
    (e : discRing x ≃ₐ[R] R⟦X⟧) (h : pointDiscIdeal x i = Ideal.span {ϖ})
    (he : e ϖ = PowerSeries.X) :
    ∃ e' : ClassicalLanglands.puncturedAtFunctions x P ≃+* R⸨X⸩,
      ∀ r, e' ((toPuncturedAt x P).hom r) = algebraMap R⟦X⟧ R⸨X⸩ (e r) := by
  suffices H : ∀ (D : (Spec (discRing x)).Opens), D = PrimeSpectrum.basicOpen ϖ →
      ∃ e' : Γ(Spec (discRing x), D) ≃+* R⸨X⸩, ∀ r,
        e' (((Scheme.ΓSpecIso (discRing x)).inv ≫
          (Spec (discRing x)).presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom r) =
            algebraMap R⟦X⟧ R⸨X⸩ (e r) from
    H (puncturedAt x P) (puncturedAt_eq_basicOpen x i hP h)
  intro D hD
  have : IsLocalization.Away ϖ Γ(Spec (discRing x), D) := by
    subst hD
    infer_instance
  have hmap : (Submonoid.powers ϖ).map e.toRingEquiv.toMonoidHom =
      Submonoid.powers (PowerSeries.X : R⟦X⟧) := by
    rw [Submonoid.map_powers]
    exact congrArg _ he
  refine ⟨IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers ϖ)
    (T := Submonoid.powers (PowerSeries.X : R⟦X⟧)) Γ(Spec (discRing x), D) R⸨X⸩ e.toRingEquiv hmap,
    fun r => ?_⟩
  refine Eq.trans (congrArg _ ?_) (IsLocalization.ringEquivOfRingEquiv_eq hmap r)
  rw [IsAffineOpen.algebraMap_Spec_obj]

end LanglandsTheory

import Canon.Lemmas.LanglandsSpectral.HK.Lattice.RankVolume
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Quotient

/-!
# Monogenic ideals of degree one

An ideal of degree one, like that of the graph of one point in its disc, has quotient the ring of
parameters, and near each maximal ideal of the parameters one of its elements generates it modulo
its square.  In the Jacobson radical such an element is a generator.

## Main results

* `LanglandsTheory.exists_retraction`
* `LanglandsTheory.exists_mul_mem_span_sup_sq`
* `LanglandsTheory.eq_span_singleton_of_le_sup_sq`
-/

noncomputable section

universe u

open LanglandsSpectral Polynomial Module

namespace LanglandsTheory

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {I : Ideal S}

/-- The quotient by an ideal of degree one is the ring of parameters: the algebra retracts onto
them with the ideal as kernel. -/
theorem exists_retraction (hI : IsMonogenicOfDegree R I 1) :
    ∃ π : S →ₐ[R] R, ∀ s, π s = 0 ↔ s ∈ I := by
  have hr : ∀ p, rankAtStalk (R := R) (S ⧸ I) p = 1 := fun p => by
    have h := hI.rankAtStalk_quotient 1 p
    rw [pow_one] at h
    rw [h, one_mul]
  have : Module.Finite R (S ⧸ I) := pow_one I ▸ hI.finite_quotient 1
  have : Module.Projective R (S ⧸ I) := pow_one I ▸ hI.projective_quotient 1
  have hb : Function.Bijective (algebraMap R (S ⧸ I)) :=
    ⟨rankAtStalk_pos_iff_algebraMap_injective.1 fun p => by rw [hr p]; exact Nat.one_pos,
      algebraMap_surjective_of_rankAtStalk_le_one fun p => (hr p).le⟩
  refine ⟨(AlgEquiv.ofBijective (Algebra.ofId R (S ⧸ I)) hb).symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ R I), fun s => ?_⟩
  rw [AlgHom.comp_apply]
  exact (map_eq_zero_iff _ (AlgEquiv.injective _)).trans Ideal.Quotient.eq_zero_iff_mem

/-- **Near a maximal ideal of the parameters one element generates modulo the square.** -/
theorem exists_mul_mem_span_sup_sq (hI : IsMonogenicOfDegree R I 1) (m : Ideal R) [m.IsMaximal] :
    ∃ g ∉ m, ∃ a ∈ I, ∀ b ∈ I, algebraMap R S g * b ∈ Ideal.span {a} ⊔ I ^ 2 := by
  obtain ⟨π, hπ⟩ := exists_retraction hI
  have hsub : ∀ s, s - algebraMap R S (π s) ∈ I := fun s => (hπ _).1 (by simp)
  obtain ⟨x, hx⟩ := hI.exists_generator m ‹_› 2
  let a := x - algebraMap R S (π x)
  have ha : a ∈ I := hsub x
  -- every value of a polynomial at `x` is affine in `a` modulo the square
  have hpoly : ∀ q : R[X], ∃ c₀ c₁ : R,
      aeval x q - (algebraMap R S c₀ + algebraMap R S c₁ * a) ∈ I ^ 2 := by
    intro q
    induction q using Polynomial.induction_on with
    | C c => exact ⟨c, 0, by simp⟩
    | add q r hq hr =>
      obtain ⟨c₀, c₁, hc⟩ := hq
      obtain ⟨d₀, d₁, hd⟩ := hr
      exact ⟨c₀ + d₀, c₁ + d₁, by convert add_mem hc hd using 1; simp; ring⟩
    | monomial n c hq =>
      obtain ⟨c₀, c₁, hc⟩ := hq
      refine ⟨c₀ * π x, c₀ + c₁ * π x, ?_⟩
      have h2 : a * a ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul ha ha
      convert add_mem (Ideal.mul_mem_right x _ hc) (Ideal.mul_mem_left _ (algebraMap R S c₁) h2)
        using 1
      simp only [map_mul, map_add, aeval_C, aeval_X, map_pow, pow_succ, a]
      ring
  -- the module of the ideal modulo the square and the span of `a`
  let L : Submodule R S :=
    (Ideal.span {a} ⊔ I ^ 2 : Ideal S).restrictScalars R
  let J : Submodule R S := I.restrictScalars R
  let N : Submodule R (S ⧸ L) := J.map L.mkQ
  have hle : ∀ b ∈ I, b ∈ L ⊔ m • J := by
    intro b hb
    obtain ⟨q, hq⟩ := hx b
    obtain ⟨c₀, c₁, hc⟩ := hpoly q
    obtain ⟨i₂, hi₂, μ, hμ, hsum⟩ := Submodule.mem_sup.1 hq
    have hμ' : π μ ∈ m ∧ μ - algebraMap R S (π μ) ∈ m • J := by
      refine Submodule.span_induction (p := fun μ _ => π μ ∈ m ∧
          μ - algebraMap R S (π μ) ∈ m • J) ?_ (by simp) ?_ ?_ hμ
      · rintro _ ⟨r, hr, rfl⟩
        exact ⟨by simpa using hr, by simp⟩
      · intro p q _ _ hp hq
        refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
        convert add_mem hp.2 hq.2 using 1
        rw [map_add, map_add]; ring
      · intro s p _ hp
        refine ⟨by rw [smul_eq_mul, map_mul]; exact m.mul_mem_left _ hp.1, ?_⟩
        rw [smul_eq_mul, map_mul, map_mul,
          show s * p - algebraMap R S (π s) * algebraMap R S (π p) =
            s * (p - algebraMap R S (π p)) + π p • (s - algebraMap R S (π s)) by
              rw [Algebra.smul_def]; ring]
        refine add_mem ?_ (Submodule.smul_mem_smul hp.1 (hsub s))
        refine Submodule.smul_induction_on hp.2 (fun r hr j hj => ?_) fun p q hp hq => ?_
        · rw [Algebra.mul_smul_comm]
          exact Submodule.smul_mem_smul hr (I.mul_mem_left s hj)
        · rw [mul_add]; exact add_mem hp hq
    let r : S := i₂ + (aeval x q - (algebraMap R S c₀ + algebraMap R S c₁ * a))
    have hr : r ∈ I ^ 2 := add_mem hi₂ hc
    have hπr : π r = 0 := (hπ _).2 (Ideal.pow_le_self two_ne_zero hr)
    have hb' : b = algebraMap R S c₀ + algebraMap R S c₁ * a + r + μ := by
      linear_combination -hsum
    have h0 : c₀ + π μ = 0 := by
      simpa [hπr, (hπ a).2 ha, (hπ b).2 hb] using (congrArg π hb').symm
    refine Submodule.mem_sup.2 ⟨algebraMap R S c₁ * a + r, ?_, _, hμ'.2, ?_⟩
    · exact Submodule.mem_sup.2
        ⟨_, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a), r, hr, rfl⟩
    · rw [hb', eq_neg_of_add_eq_zero_left h0, map_neg]; ring
  -- Nakayama on the finite module of `I` modulo `L`
  have hfin : Module.Finite R (S ⧸ I ^ 2) := hI.finite_quotient 2
  have hN : N.FG := by
    let J₂ : Submodule R (S ⧸ I ^ 2) := J.map (Ideal.Quotient.mkₐ R (I ^ 2)).toLinearMap
    let f : (S ⧸ I ^ 2) →ₗ[R] S ⧸ L :=
      ((I ^ 2).restrictScalars R).liftQ L.mkQ (fun z hz => by
        rw [Submodule.ker_mkQ]; exact Submodule.mem_sup_right hz) ∘ₗ
          (Submodule.Quotient.restrictScalarsEquiv R (I ^ 2)).symm.toLinearMap
    let P : (S ⧸ I ^ 2) →ₗ[R] S ⧸ I ^ 2 :=
      LinearMap.id - (Algebra.linearMap R (S ⧸ I ^ 2)) ∘ₗ
        ((I ^ 2).restrictScalars R).liftQ π.toLinearMap (fun z hz =>
          (hπ z).2 (Ideal.pow_le_self two_ne_zero
            ((Submodule.restrictScalars_mem R (I ^ 2) z).1 hz))) ∘ₗ
          (Submodule.Quotient.restrictScalarsEquiv R (I ^ 2)).symm.toLinearMap
    have hJ₂ : N = LinearMap.range (f ∘ₗ P) := by
      apply le_antisymm
      · rintro _ ⟨j, hj, rfl⟩
        refine ⟨Ideal.Quotient.mk _ j, ?_⟩
        change f (Ideal.Quotient.mk _ j - Ideal.Quotient.mk _ (algebraMap R S (π j))) = _
        rw [(hπ j).2 hj, map_zero, map_zero, sub_zero]
        rfl
      · rintro _ ⟨z, rfl⟩
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨_, hsub s, rfl⟩
    rw [hJ₂, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  have hNm : N ≤ m • N := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨l, hl, j, hj, hlj⟩ := Submodule.mem_sup.1 (hle b hb)
    rw [← Submodule.map_smul'']
    refine ⟨j, hj, ?_⟩
    rw [← hlj, map_add, L.mkQ_apply l, (Submodule.Quotient.mk_eq_zero L).2 hl, zero_add]
  obtain ⟨g, hg, hgN⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m N hN hNm
  refine ⟨g, fun hg' => Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one m).2 ?_), a, ha,
    fun b hb => ?_⟩
  · simpa using m.sub_mem hg' hg
  · have := hgN _ ⟨b, hb, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Algebra.smul_def] at this
    exact this

/-- A generator modulo the square of a finitely generated ideal in the Jacobson radical is one. -/
theorem eq_span_singleton_of_le_sup_sq {a : S} (ha : a ∈ I) (hfg : I.FG)
    (hJ : I ≤ Ideal.jacobson ⊥) (h : I ≤ Ideal.span {a} ⊔ I ^ 2) : I = Ideal.span {a} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 ha)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg hJ ?_
  rwa [smul_eq_mul, ← pow_two]

end LanglandsTheory

end

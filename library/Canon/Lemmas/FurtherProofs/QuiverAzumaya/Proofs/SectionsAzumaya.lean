/-
The sections of the sheaf of algebras are Azumaya, from dual operators.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.DualOperators
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.Coherence

/-!
# Azumaya sections from dual operators

Finitely many semi-invariants `r i` and semi-invariant coefficients for which the operators
`s ↦ ∑ Fr (y a b c) r b s r c` take values in the image of quantum Frobenius and express `f ^ M s`
through the `r a`, modulo the moment ideal, give such operators on the sections over `D(f)`.

## Main results

* `FurtherProofs.QuiverAzumaya.injective_sectionsMap`: the structure map is injective when a power
  of `f` kills the kernel of quantum Frobenius on the fibre.
* `FurtherProofs.QuiverAzumaya.isAzumaya_sections_of_dualOperators`: the sections are Azumaya.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver ShortProofs ShortProofs.QuiverReduction

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ}
  {hq : IsPrimitiveRoot (q : ℂ) ℓ} {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ} {m : ℕ}
  {f : classicalSemi (d := d) ξ ℓ θ m}

omit [Fintype Q.I₀] in
/-- A fraction does not change with its numerator modulo the moment ideal. -/
theorem isFraction_congr {s : FrobeniusSections hℓ hℓ1 hq ξ θ f}
    {a b : DetLocalizedQuantumQuiverAlgebra q Q d} {k : ℕ} (hs : s.IsFraction a k)
    (h : a - b ∈ reductionIdeal q ξ) : s.IsFraction b k := by
  refine Eq.trans hs ((Submodule.Quotient.eq _).2 ?_)
  change frac _ a k - frac _ b k ∈ _
  rw [frac_eq, frac_eq, ← sub_mul, ← map_sub, ((commute_invLoc _ _).pow_left k).symm.eq]
  exact Submodule.smul_mem _ _ (toLoc_mem_localizedIdeal _ h)

/-- A semi-invariant that is congruent to an element of the image of quantum Frobenius is congruent
to the image of a semi-invariant. -/
theorem exists_semiInvariant_congruent (f : classicalSemi (d := d) ξ ℓ θ m) {k : ℕ}
    {a : DetLocalizedQuantumQuiverAlgebra q Q d} (ha : a ∈ quantumSemi hℓ hℓ1 hq ξ θ (m * k))
    {t : FramedCoordinateRing ℂ Q d}
    (h : a - frobeniusEmbedding Q d hℓ hℓ1 hq t ∈ reductionIdeal q ξ) :
    ∃ b ∈ classicalSemi (d := d) ξ ℓ θ (m * k),
      a - frobeniusEmbedding Q d hℓ hℓ1 hq b ∈ reductionIdeal q ξ := by
  obtain ⟨n, hn, han, hndeg⟩ := QuiverFinite.exists_homogeneous_congruent hℓ hℓ1 hq ha
  have h1 : (1 : DetLocalizedQuantumQuiverAlgebra q Q d) ∈ quantumSemi hℓ hℓ1 hq ξ θ (m * 0) := by
    simpa using frobeniusImage_pow_mem hℓ hℓ1 hq ξ f 0
  obtain ⟨b, hb, hbn⟩ := QuiverFinite.exists_semiInvariant_coefficients hℓ hℓ1 hq
    (fun w => ReductiveDatum.isQuantumFrobenius_quantumFrobenius_gl (d w) hℓ hℓ1 hq) f (ι := Unit)
    (fun _ => 0) (fun _ => 1) (fun _ => h1)
    (fun _ => Submodule.subset_span ⟨[], fun v => by simp, rfl⟩) 0 (fun _ => le_rfl) hn hndeg
    (fun _ => t) (by
      convert sub_mem han h using 1
      simp)
  refine ⟨b (), hb (), ?_⟩
  convert sub_mem han hbn using 1
  simp

/-- A section that is congruent to an element of the image of quantum Frobenius comes from a
classical one. -/
theorem exists_section_eq {φ : (FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f
      →ₐ[ℂ] FrobeniusSections hℓ hℓ1 hq ξ θ f}
    (hφ : IsFrobeniusSectionsMap hℓ hℓ1 hq ξ f φ)
    {s : FrobeniusSections hℓ hℓ1 hq ξ θ f}
    {a : DetLocalizedQuantumQuiverAlgebra q Q d} {k : ℕ} (hs : s.IsFraction a k)
    (ha : a ∈ quantumSemi hℓ hℓ1 hq ξ θ (m * k)) {t : FramedCoordinateRing ℂ Q d}
    (h : a - frobeniusEmbedding Q d hℓ hℓ1 hq t ∈ reductionIdeal q ξ) : ∃ z, s = φ z := by
  obtain ⟨b, hb, hab⟩ := exists_semiInvariant_congruent f ha h
  let fbar := Ideal.Quotient.mk (reductionFibre ℓ ξ) (f : FramedCoordinateRing ℂ Q d)
  let w : Localization.Away fbar := IsLocalization.mk' _ (Ideal.Quotient.mk (reductionFibre ℓ ξ) b)
    (⟨fbar ^ k, _, rfl⟩ : Submonoid.powers fbar)
  have hw : w * algebraMap _ (Localization.Away fbar) fbar ^ k =
      algebraMap _ _ (Ideal.Quotient.mk (reductionFibre ℓ ξ) b) := by
    rw [← map_pow]
    exact IsLocalization.mk'_spec _ _ _
  exact ⟨⟨w, Algebra.subset_adjoin ⟨k, b, hb, hw⟩⟩, sections_ext hℓ hℓ1 hq ξ
    ((isFraction_congr hs hab).trans (hφ k b _ hb hw).symm)⟩

omit [Fintype Q.I₀] in
/-- **The structure map is injective** when a power of `f` kills the kernel of quantum Frobenius on
the fibre. -/
theorem injective_sectionsMap {φ : (FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ
      f →ₐ[ℂ] FrobeniusSections hℓ hℓ1 hq ξ θ f}
    (hφ : IsFrobeniusSectionsMap hℓ hℓ1 hq ξ f φ) {j : ℕ}
    (hj : ∀ z : FramedCoordinateRing ℂ Q d,
      frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ reductionIdeal q ξ →
        (f : FramedCoordinateRing ℂ Q d) ^ j * z ∈ reductionFibre ℓ ξ) :
    Function.Injective φ := by
  have hcen : ∀ z, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈
      Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq)
  refine (injective_iff_map_eq_zero φ).2 fun z hz => Subtype.ext ?_
  obtain ⟨k, a, ha, hza⟩ := QuiverSections.exists_fraction_of_mem_sections
    (FramedCoordinateRing.action Q d) θ _ f z.2
  have h0 := hφ k a z ha hza
  rw [hz] at h0
  obtain ⟨i, hi⟩ := (frac_mem_localizedIdeal_iff _ (Subalgebra.mem_center_iff.1 (hcen _)) _ k).1
    ((Submodule.Quotient.mk_eq_zero _).1 (Eq.trans h0.symm rfl))
  rw [← map_pow, ← map_mul] at hi
  have h1 := hj _ hi
  let fbar := Ideal.Quotient.mk (reductionFibre ℓ ξ) (f : FramedCoordinateRing ℂ Q d)
  have hu : IsUnit (algebraMap _ (Localization.Away fbar) fbar) :=
    IsLocalization.Away.algebraMap_isUnit fbar
  refine ((hu.pow (k + (j + i))).mul_left_eq_zero).1 ?_
  rw [pow_add, ← mul_assoc]
  refine (congrArg (· * _) hza).trans ?_
  rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, mul_comm a, pow_add, mul_assoc,
    Ideal.Quotient.eq_zero_iff_mem.2 h1, map_zero]

/-- Sums of semi-invariants are semi-invariants. -/
theorem sum_mem_quantumSemi {κ : Type*} (T : Finset κ) {n : ℕ}
    {a : κ → DetLocalizedQuantumQuiverAlgebra q Q d}
    (h : ∀ i, a i ∈ quantumSemi hℓ hℓ1 hq ξ θ n) : ∑ i ∈ T, a i ∈ quantumSemi hℓ hℓ1 hq ξ θ n := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa using frobeniusEmbedding_mem_semiInvariants' hℓ hℓ1 hq
      ((FramedCoordinateRing.action Q d).zero_semiInvariant (reductionFibre ℓ ξ) θ n)
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_quantumSemi hℓ hℓ1 hq ξ (h i) ih

/-- **The sections are Azumaya as soon as there are dual operators with semi-invariant
coefficients.** -/
theorem isAzumaya_sections_of_dualOperators (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (ξ : Q.I₀ → ℂˣ) {θ : Q.I₀ → ℤ} {m : ℕ}
    (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m)
    (φ : (FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f →ₐ[ℂ]
      FrobeniusSections hℓ hℓ1 hq ξ θ f)
    (hφ : IsFrobeniusSectionsMap hℓ hℓ1 hq ξ f φ)
    (hc : ∀ s r, φ.toRingHom s * r = r * φ.toRingHom s)
    (hinj : ∃ j : ℕ, ∀ z : FramedCoordinateRing ℂ Q d,
      frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ reductionIdeal q ξ →
        (f : FramedCoordinateRing ℂ Q d) ^ j * z ∈ reductionFibre ℓ ξ)
    {ι : Type} [Fintype ι] (K : ι → ℕ) (r : ι → DetLocalizedQuantumQuiverAlgebra q Q d)
    (hr : ∀ i, r i ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * K i))
    (M : ℕ) (y : ι → ι → ι → FramedCoordinateRing ℂ Q d)
    (hy : ∀ a b c, K a + K b + K c ≤ M ∧
      y a b c ∈ (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ
        (m * (M - (K a + K b + K c))))
    (h : ∀ k, ∀ s ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k),
      (∀ a, ∃ t, ∑ b, ∑ c, frobeniusEmbedding Q d hℓ hℓ1 hq (y a b c) * r b * s * r c -
        frobeniusEmbedding Q d hℓ hℓ1 hq t ∈ reductionIdeal q ξ) ∧
      ∑ a, (∑ b, ∑ c, frobeniusEmbedding Q d hℓ hℓ1 hq (y a b c) * r b * s * r c) * r a -
        frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ M * s ∈
          reductionIdeal q ξ) :
    letI := φ.toRingHom.toAlgebra' hc
    IsAzumaya ((FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f)
      (FrobeniusSections hℓ hℓ1 hq ξ θ f) := by
  let := φ.toRingHom.toAlgebra' hc
  have hcen : ∀ z, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈
      Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq)
  let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
  obtain ⟨j, hj⟩ := hinj
  choose u hu using fun a => exists_isFraction hℓ hℓ1 hq ξ f (hr a)
  have hyr (a b c : ι) : Fr (y a b c) * r b ∈ quantumSemi hℓ hℓ1 hq ξ θ
      (m * (M - (K a + K c))) := by
    have e : m * (M - (K a + K c)) = m * (M - (K a + K b + K c)) + m * K b := by
      rw [← mul_add]
      have := (hy a b c).1
      congr 1
      omega
    rw [e]
    exact QuiverFrobenius.mul_mem_semiInvariants
      (frobeniusEmbedding_mem_semiInvariants' hℓ hℓ1 hq (hy a b c).2) (hr b)
  choose v hv using fun a b c => exists_isFraction hℓ hℓ1 hq ξ f (hyr a b c)
  -- the values of the operators
  have key (t : FrobeniusSections hℓ hℓ1 hq ξ θ f)
      {k : ℕ} {s : DetLocalizedQuantumQuiverAlgebra q Q d} (hs : t.IsFraction s k) (a : ι) :
      (∑ p : ι × ι, v a p.1 p.2 * t * u p.2).IsFraction
        (∑ b, ∑ c, Fr (y a b c) * r b * s * r c) (M - K a + k) := by
    rw [← Fintype.sum_prod_type']
    refine sum_isFraction hℓ hℓ1 hq ξ _ fun p _ => ?_
    have e := isFraction_mul hℓ hℓ1 hq ξ (isFraction_mul hℓ hℓ1 hq ξ (hv a p.1 p.2) hs) (hu p.2)
    have := (hy a p.1 p.2).1
    rwa [show M - (K a + K p.2) + k + K p.2 = M - K a + k by omega] at e
  refine isAzumaya_of_dualOperators (injective_sectionsMap hφ hj) u
    (fun a (p : ι × ι) => v a p.1 p.2) (fun _ p => u p.2) (fun a t => ?_) fun t => ?_
  · obtain ⟨k, s, hs, ht⟩ := exists_isFraction_eq hℓ hℓ1 hq ξ hcen f t
    obtain ⟨t', ht'⟩ := (h k s hs).1 a
    refine exists_section_eq hφ (key t ht a) (sum_mem_quantumSemi _ (fun b =>
      sum_mem_quantumSemi _ fun c => ?_)) ht'
    have e : m * (M - K a + k) = m * (M - (K a + K c)) + m * k + m * K c := by
      rw [← mul_add, ← mul_add]
      have := (hy a b c).1
      congr 1
      omega
    rw [e]
    exact QuiverFrobenius.mul_mem_semiInvariants
      (QuiverFrobenius.mul_mem_semiInvariants (hyr a b c) hs) (hr c)
  · obtain ⟨k, s, hs, ht⟩ := exists_isFraction_eq hℓ hℓ1 hq ξ hcen f t
    have hsum := sum_isFraction hℓ hℓ1 hq ξ Finset.univ (k := M + k)
      (s := fun a => (∑ p : ι × ι, v a p.1 p.2 * t * u p.2) * u a) fun a _ => by
        have e := isFraction_mul hℓ hℓ1 hq ξ (key t ht a) (hu a)
        have := (hy a a a).1
        rwa [show M - K a + k + K a = M + k by omega] at e
    refine sections_ext hℓ hℓ1 hq ξ ((isFraction_congr hsum (h k s hs).2).trans
      (Eq.trans ?_ ht.symm))
    rw [fractionClass_eq, fractionClass_eq, ← frac_mul_pow _ s k M, add_comm M,
      (Commute.pow_right (Subalgebra.mem_center_iff.1 (hcen _) s) M).eq]

end FurtherProofs.QuiverAzumaya

end

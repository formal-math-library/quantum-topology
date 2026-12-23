/-
Dual operators of the quantised quiver algebra with semi-invariant coefficients.
-/
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence
import Canon.Lemmas.ShortProofs.QuiverFinite.InvariantCoefficients
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentIdeal

/-!
# Dual operators with semi-invariant coefficients

Dual operators `s ↦ ∑ Fr (z a b c) r b s r c` of the semi-invariants, whose coefficients are
functions on the fibre, are equivariant in the coefficients: the conditions on them are linear and
kept by the changes of basis.  So there are dual operators whose coefficients are semi-invariants,
once a power of a semi-invariant `f` is allowed.

## Main results

* `FurtherProofs.QuiverAzumaya.exists_semiInvariant_dualOperators`.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum ShortProofs
open ShortProofs.QuiverFinite

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ) {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}

omit [Fintype Q.I₀] in
/-- The degree at a vertex of an image of quantum Frobenius. -/
theorem vertexEuler_frobenius {Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ]
      AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ)}
    (hΦ : QuiverReduction.IsGrading Φ) (v : Q.I₀) (z : FramedCoordinateRing ℂ Q d) :
    vertexEuler Φ v (frobeniusEmbedding Q d hℓ hℓ1 hq z) =
      (ℓ : ℂ) • frobeniusEmbedding Q d hℓ hℓ1 hq (QuiverReduction.euler v z) := by
  rw [vertexEuler_apply, QuiverReduction.degreeScale_frobenius hΦ hℓ hℓ1 hq, ← map_smul]
  exact QuiverReduction.sum_coeff hΦ _

/-- The quantum Frobenius homomorphisms of the vertices have their two laws. -/
theorem isQuantumFrobenius_vertex (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (N : ℕ) : (gl N).IsQuantumFrobenius q ((gl N).quantumFrobenius q) := by
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  exact isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder
    ⟨hord ▸ hℓ1, hord ▸ hℓ, fun i => Nat.coprime_one_right _⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The combinations congruent to images of quantum Frobenius** are kept by the derivations
of the coefficients, twisted by any multiple of the weight. -/
theorem twistedDerivation_mem_frobenius {m : ℕ} {ι : Type} [Fintype ι] (K : ι → ℕ)
    {r : ι → DetLocalizedQuantumQuiverAlgebra q Q d}
    (hr : ∀ i, r i ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * K i))
    (hrdeg : ∀ i, r i ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q
      fun v => (ℓ : ℤ) * (m * K i : ℕ) * θ v * d v)
    {ζ : FramedCoordinateRing ℂ Q d}
    (hζ : ∀ v X', ((FramedCoordinateRing.action Q d).atVertex v).act
      (envelopingAlgebra.ι _ ℂ X') ζ = 0) (N : ℤ)
    (v : Q.I₀) {A : Matrix (Fin (d v)) (Fin (d v)) ℂ} (hA : A ∈ vertexGenerators v)
    {x : ι → MvPolynomial (Q.Entry d) ℂ}
    (h0 : ∃ t, frobeniusCombination hℓ hℓ1 hq r ζ x - frobeniusEmbedding Q d hℓ hℓ1 hq t ∈
      reductionIdeal q ξ) :
    ∃ t, frobeniusCombination hℓ hℓ1 hq r ζ (twistedDerivation
        (fun v i => (((m : ℤ) * (N - K i) * θ v : ℤ) : ℂ)) v A x) -
      frobeniusEmbedding Q d hℓ hℓ1 hq t ∈ reductionIdeal q ξ := by
  let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
  have hgl := fun w => isQuantumFrobenius_vertex hℓ hℓ1 hq (d w)
  have hρ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q
  obtain ⟨t, h0⟩ := h0
  simp only [frobeniusCombination_apply, twistedDerivation_apply,
    map_sub, map_smul, sub_mul, smul_mul_assoc, Finset.sum_sub_distrib] at h0 ⊢
  have key : ∀ (g : (gl (d v)).lieAlgebra ℂ) (U : VertexUq d q v),
      (gl (d v)).quantumFrobenius q U = envelopingAlgebra.ι _ ℂ g →
      ∑ i, Fr (polyToFramed (familyDerivation (actingFamily v (lieVectorRep (d v) g)) (x i)) * ζ) *
        r i - Fr (((FramedCoordinateRing.action Q d).atVertex v).act
          (envelopingAlgebra.ι _ ℂ g) t) ∈ reductionIdeal q ξ := by
    intro g U hU
    have h1 := act_mem_momentIdeal hρ v _ h0 U
    have h2 := sum_mem (t := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      act_frobenius_mul_sub_mem hℓ hℓ1 hq hgl (hr i) v U (polyToFramed (x i) * ζ)
    simp only [hU, action_toFramed_mul v g (hζ v g), Finset.sum_sub_distrib] at h2
    rw [map_sub, map_sum, QuiverReduction.isFrobeniusEquivariant_frobeniusEmbedding hℓ hℓ1 hq hgl
      v U t, hU] at h1
    convert sub_mem h1 h2 using 1
    abel
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  have hne : ∀ p : Fin (d v - 1), lowIndex (d v) p ≠ highIndex (d v) p := fun p => by
    simp [lowIndex, highIndex, Fin.ext_iff]
  rcases hA with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · obtain ⟨Φ, hΦ⟩ := QuiverReduction.exists_isGrading (Q := Q) (d := d) (q := q)
    have hE : lieVectorRep (d v) (lieAlgebra.h (gl (d v)) ℂ (QuiverReduction.totalCoweight d v)) =
        1 := by
      rw [lieVectorRep_h, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      simp [QuiverReduction.totalCoweight, AddMonoidHom.finsetSum_apply]
    have hl : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h1 := vertexEuler_mem hΦ v h0
    simp only [map_sub, map_sum, vertexEuler_frobenius_mul hℓ hℓ1 hq hΦ v (hrdeg _),
      vertexEuler_frobenius hℓ hℓ1 hq hΦ, QuiverReduction.euler, action_toFramed_mul v _ (hζ v _),
      hE] at h1
    set c : ℂ := ((m * N * θ v * d v : ℤ) : ℂ) with hc
    refine ⟨QuiverReduction.euler v t - c • t, ?_⟩
    have hi : ∀ i, (((m : ℤ) * (N - K i) * θ v : ℤ) : ℂ) *
        (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ).trace =
          c - (ℓ : ℂ)⁻¹ * (((ℓ : ℤ) * (m * K i : ℕ) * θ v * d v : ℤ) : ℂ) := fun i => by
      rw [Matrix.trace_one, Fintype.card_fin, hc]
      push_cast
      field_simp
    convert sub_mem (Submodule.smul_of_tower_mem _ (ℓ : ℂ)⁻¹ h1)
      (Submodule.smul_of_tower_mem _ c h0) using 1
    simp only [hi, sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub,
      smul_add, Finset.smul_sum, inv_smul_smul₀ hl, map_sub, map_smul]
    abel
  · have h1 := key (lieAlgebra.e (gl (d v)) ℂ p) (RestrictedUq.E _ ℂ q p ℓ) (by
      rw [(hgl v).map_E, hord, if_pos dvd_rfl, Nat.div_self (by omega)]
      simp [envelopingAlgebra.E])
    rw [lieVectorRep_e] at h1
    exact ⟨_, by simpa [Matrix.trace_single_eq_of_ne _ _ _ (hne p)] using h1⟩
  · have h1 := key (lieAlgebra.f (gl (d v)) ℂ p) (RestrictedUq.F _ ℂ q p ℓ) (by
      rw [(hgl v).map_F, hord, if_pos dvd_rfl, Nat.div_self (by omega)]
      simp [envelopingAlgebra.F])
    rw [lieVectorRep_f] at h1
    exact ⟨_, by simpa [Matrix.trace_single_eq_of_ne _ _ _ (hne p).symm] using h1⟩

variable (ξ) in
/-- The elements congruent to images of quantum Frobenius modulo the moment ideal. -/
def frobeniusPart : Submodule ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  (reductionIdeal q ξ).restrictScalars ℂ ⊔
    LinearMap.range (frobeniusEmbedding Q d hℓ hℓ1 hq).toLinearMap

omit [Fintype Q.I₀] in
/-- Membership in `frobeniusPart`. -/
theorem mem_frobeniusPart {a : DetLocalizedQuantumQuiverAlgebra q Q d} :
    a ∈ frobeniusPart hℓ hℓ1 hq ξ ↔
      ∃ t, a - frobeniusEmbedding Q d hℓ hℓ1 hq t ∈ reductionIdeal q ξ := by
  rw [frobeniusPart, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by simpa using hy⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, ht, _, ⟨t, rfl⟩, sub_add_cancel _ _⟩

variable (ξ θ) in
/-- The homogeneous semi-invariants of weight `θ ^ (m k)`. -/
def homogeneousPart (m k : ℕ) : Set (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  {s | s ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k) ∧
    s ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q
      fun v => (ℓ : ℤ) * (m * k : ℕ) * θ v * d v}

omit [Fintype Q.I₀] in
/-- Homogeneous semi-invariants multiply. -/
theorem mul_mem_homogeneousPart {m k l : ℕ} {a b : DetLocalizedQuantumQuiverAlgebra q Q d}
    (ha : a ∈ homogeneousPart hℓ hℓ1 hq ξ θ m k) (hb : b ∈ homogeneousPart hℓ hℓ1 hq ξ θ m l) :
    a * b ∈ homogeneousPart hℓ hℓ1 hq ξ θ m (k + l) := by
  refine ⟨?_, mul_mem_degreePart (funext fun v => ?_) ha.2 hb.2⟩
  · rw [mul_add]
    exact mul_mem_semiInvariants ha.1 hb.1
  · simp only [Pi.add_apply]
    push_cast
    ring

set_option backward.isDefEq.respectTransparency false in
/-- **Coefficients that are eigenvectors** of the derivations of the generators, for dual operators
of the homogeneous semi-invariants. -/
theorem exists_eigen_dualOperators {m : ℕ}
    (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m)
    {ι : Type} [Fintype ι] (K : ι → ℕ) {r : ι → DetLocalizedQuantumQuiverAlgebra q Q d}
    (hr : ∀ i, r i ∈ homogeneousPart hℓ hℓ1 hq ξ θ m (K i)) (M : ℕ)
    {ζ : FramedCoordinateRing ℂ Q d}
    (hζ : ∀ v X', ((FramedCoordinateRing.action Q d).atVertex v).act
      (envelopingAlgebra.ι _ ℂ X') ζ = 0) (p : ι × ι × ι → MvPolynomial (Q.Entry d) ℂ)
    (hp : ∀ k, ∀ s ∈ homogeneousPart hℓ hℓ1 hq ξ θ m k,
      (∀ a, frobeniusCombination hℓ hℓ1 hq (fun i : ι × ι => r i.1 * s * r i.2) ζ
        (fun i => p (a, i)) ∈ frobeniusPart hℓ hℓ1 hq ξ) ∧
      frobeniusCombination hℓ hℓ1 hq (fun i : ι × ι × ι => r i.2.1 * s * r i.2.2 * r i.1) ζ p -
        frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ M * s ∈
          reductionIdeal q ξ) :
    ∃ x : ι × ι × ι → MvPolynomial (Q.Entry d) ℂ,
      (∀ v, ∀ A ∈ vertexGenerators v, ∀ i, familyDerivation (actingFamily v A) (x i) =
        ((((m : ℤ) * ((M : ℤ) - (K i.1 + K i.2.1 + K i.2.2)) * θ v : ℤ) : ℂ) * A.trace) • x i) ∧
      ∀ k, ∀ s ∈ homogeneousPart hℓ hℓ1 hq ξ θ m k,
        (∀ a, frobeniusCombination hℓ hℓ1 hq (fun i : ι × ι => r i.1 * s * r i.2) ζ
          (fun i => x (a, i)) ∈ frobeniusPart hℓ hℓ1 hq ξ) ∧
        frobeniusCombination hℓ hℓ1 hq (fun i : ι × ι × ι => r i.2.1 * s * r i.2.2 * r i.1) ζ x -
          frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ M * s ∈
            reductionIdeal q ξ := by
  have hgl := fun w => isQuantumFrobenius_vertex hℓ hℓ1 hq (d w)
  let J := (reductionIdeal (Q := Q) (d := d) q ξ).restrictScalars ℂ
  let J' := frobeniusPart (Q := Q) (d := d) hℓ hℓ1 hq ξ
  let φ := fun (k : ℕ) (s : homogeneousPart (Q := Q) (d := d) hℓ hℓ1 hq ξ θ m k) (a : ι) =>
    frobeniusCombination hℓ hℓ1 hq (fun i : ι × ι => r i.1 * s.1 * r i.2) ζ ∘ₗ
      LinearMap.funLeft ℂ (MvPolynomial (Q.Entry d) ℂ) fun i => (a, i)
  let ψ := fun (k : ℕ) (s : homogeneousPart (Q := Q) (d := d) hℓ hℓ1 hq ξ θ m k) =>
    frobeniusCombination hℓ hℓ1 hq (fun i : ι × ι × ι => r i.2.1 * s.1 * r i.2.2 * r i.1) ζ
  let L : (ι × ι × ι → MvPolynomial (Q.Entry d) ℂ) →ₗ[ℂ]
      ∀ k : ℕ, ∀ _ : homogeneousPart (Q := Q) (d := d) hℓ hℓ1 hq ξ θ m k,
        (ι → DetLocalizedQuantumQuiverAlgebra q Q d ⧸ J') ×
          (DetLocalizedQuantumQuiverAlgebra q Q d ⧸ J) :=
    LinearMap.pi fun k => LinearMap.pi fun s =>
      LinearMap.prod (LinearMap.pi fun a => J'.mkQ ∘ₗ φ k s a) (J.mkQ ∘ₗ ψ k s)
  have hLt : ∀ x (t : ℂ), L x = t • L p → ∀ k (s : homogeneousPart hℓ hℓ1 hq ξ θ m k),
      (∀ a, φ k s a x ∈ J') ∧
        ψ k s x - t • (frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ M *
          s.1) ∈ J := by
    intro x t h k s
    have h1 := congrFun (congrFun h k) s
    refine ⟨fun a => ?_, ?_⟩
    · have h2 : J'.mkQ (φ k s a x) = J'.mkQ (t • φ k s a p) :=
        (congrFun (congrArg Prod.fst h1) a).trans (map_smul J'.mkQ t _).symm
      have hpa : φ k s a p ∈ J' := (hp k s.1 s.2).1 a
      have h3 := J'.add_mem ((Submodule.Quotient.eq J').1 h2) (J'.smul_mem t hpa)
      rwa [sub_add_cancel] at h3
    · have h2 : J.mkQ (ψ k s x) = J.mkQ (t • ψ k s p) :=
        (congrArg Prod.snd h1).trans (map_smul J.mkQ t _).symm
      have h3 := J.add_mem ((Submodule.Quotient.eq J).1 h2) (J.smul_mem t (hp k s.1 s.2).2)
      rwa [smul_sub, sub_add_sub_cancel] at h3
  obtain ⟨x, hxL, hx⟩ := exists_twisted_killed
    (fun v i => (((m : ℤ) * ((M : ℤ) - (K i.1 + K i.2.1 + K i.2.2)) * θ v : ℤ) : ℂ))
    (fun v i => map_intCast _ _) L p fun v A hA x t hxt => funext fun k => funext fun s => by
      obtain ⟨h1, h2⟩ := hLt x t hxt k s
      refine Prod.ext (funext fun a => (Submodule.Quotient.mk_eq_zero J').2 ?_)
        ((Submodule.Quotient.mk_eq_zero J).2 ?_)
      · have hR := fun i : ι × ι =>
          mul_mem_homogeneousPart hℓ hℓ1 hq (mul_mem_homogeneousPart hℓ hℓ1 hq (hr i.1) s.2)
            (hr i.2)
        have h3 := twistedDerivation_mem_frobenius hℓ hℓ1 hq (fun i : ι × ι => K i.1 + k + K i.2)
          (fun i => (hR i).1) (fun i => (hR i).2) hζ ((M : ℤ) - K a + k) v hA
          ((mem_frobeniusPart hℓ hℓ1 hq).1 (h1 a))
        have e : (fun (v : Q.I₀) (i : ι × ι) =>
            (((m : ℤ) * ((M : ℤ) - K a + k - (K i.1 + k + K i.2 : ℕ)) * θ v : ℤ) : ℂ)) =
            fun v i => (((m : ℤ) * ((M : ℤ) - (K a + K i.1 + K i.2)) * θ v : ℤ) : ℂ) := by
          funext v i
          congr 1
          push_cast
          ring
        rw [e] at h3
        exact (mem_frobeniusPart hℓ hℓ1 hq).2 h3
      · have hR := fun i : ι × ι × ι => mul_mem_homogeneousPart hℓ hℓ1 hq
          (mul_mem_homogeneousPart hℓ hℓ1 hq (mul_mem_homogeneousPart hℓ hℓ1 hq (hr i.2.1) s.2)
            (hr i.2.2)) (hr i.1)
        have hf := mul_mem_semiInvariants (QuiverReduction.frobeniusEmbedding_mem_semiInvariants hℓ
          hℓ1 hq hgl (fun _ hy => QuiverMoment.frobeniusEmbedding_mem_momentIdeal hℓ hℓ1 hq ξ hy)
          (QuiverSections.pow_semiInvariant _ θ _ f.2 M)) s.2.1
        rw [← mul_add, map_pow] at hf
        obtain ⟨n, hn, hfn, hndeg⟩ := exists_homogeneous_congruent hℓ hℓ1 hq hf
        have h3 := twistedDerivation_mem hℓ hℓ1 hq hgl
          (fun i : ι × ι × ι => K i.2.1 + k + K i.2.2 + K i.1) (fun i => (hR i).1)
          (fun i => (hR i).2) hn hndeg hζ v hA (x := x) (t := t) (by
            have h4 := J.add_mem h2 (J.smul_mem t hfn)
            rwa [smul_sub, sub_add_sub_cancel] at h4)
        have e : (fun (v : Q.I₀) (i : ι × ι × ι) =>
            (((m : ℤ) * (((M + k : ℕ) : ℤ) - (K i.2.1 + k + K i.2.2 + K i.1 : ℕ)) * θ v : ℤ) : ℂ)) =
            fun v i => (((m : ℤ) * ((M : ℤ) - (K i.1 + K i.2.1 + K i.2.2)) * θ v : ℤ) : ℂ) := by
          funext v i
          congr 1
          push_cast
          ring
        rw [e] at h3
        exact h3
  refine ⟨x, hx, fun k s hs => ?_⟩
  have h := hLt x 1 (by rw [hxL, one_smul]) k ⟨s, hs⟩
  rw [one_smul] at h
  exact h

omit [Fintype Q.I₀] in
/-- Products of congruent elements are congruent if the second factor is an invariant. -/
theorem mul_sub_mul_mem {a a' b b' : DetLocalizedQuantumQuiverAlgebra q Q d}
    (ha : a - a' ∈ reductionIdeal q ξ)
    (hb : b ∈ QuantumGlModuleAlgebra.smallInvariantLifts
      q ξ)
    (hbb : b - b' ∈ reductionIdeal q ξ) : a * b - a' * b' ∈ reductionIdeal q ξ := by
  convert add_mem (mul_mem_reductionIdeal hb ha) (Submodule.smul_mem _ a' hbb) using 1
  rw [smul_eq_mul, sub_mul, mul_sub, sub_add_sub_cancel]

omit [Fintype Q.I₀] in
/-- Semi-invariants are invariants of the small quantum groups. -/
theorem mem_smallInvariants_of_semi {n : ℕ} {a : DetLocalizedQuantumQuiverAlgebra q Q d}
    (ha : a ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ n) :
    a ∈ QuantumGlModuleAlgebra.smallInvariantLifts
      q ξ :=
  fun v => ⟨(ha.2 v).1, fun p => (ha.2 v).2 p 1 one_ne_zero⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Dual operators with semi-invariant coefficients.** -/
theorem exists_semiInvariant_dualOperators (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (ξ : Q.I₀ → ℂˣ) {θ : Q.I₀ → ℤ} {m : ℕ}
    (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m)
    {ι : Type} [Fintype ι] (K : ι → ℕ) (r : ι → DetLocalizedQuantumQuiverAlgebra q Q d)
    (hr : ∀ i, r i ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * K i))
    (M : ℕ) (z : ι → ι → ι → FramedCoordinateRing ℂ Q d)
    (hz : ∀ k, ∀ s ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k),
      (∀ a, ∃ t, ∑ b, ∑ c, frobeniusEmbedding Q d hℓ hℓ1 hq (z a b c) * r b * s * r c -
        frobeniusEmbedding Q d hℓ hℓ1 hq t ∈ reductionIdeal q ξ) ∧
      ∑ a, (∑ b, ∑ c, frobeniusEmbedding Q d hℓ hℓ1 hq (z a b c) * r b * s * r c) * r a -
        frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ M * s ∈
          reductionIdeal q ξ) :
    ∃ (M' : ℕ) (y : ι → ι → ι → FramedCoordinateRing ℂ Q d),
      (∀ a b c, K a + K b + K c ≤ M' ∧
        y a b c ∈ (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ
          (m * (M' - (K a + K b + K c)))) ∧
      ∀ k, ∀ s ∈ QuantumGlModuleAlgebra.semiInvariants
          (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k),
        (∀ a, ∃ t, ∑ b, ∑ c, frobeniusEmbedding Q d hℓ hℓ1 hq (y a b c) * r b * s * r c -
          frobeniusEmbedding Q d hℓ hℓ1 hq t ∈ reductionIdeal q ξ) ∧
        ∑ a, (∑ b, ∑ c, frobeniusEmbedding Q d hℓ hℓ1 hq (y a b c) * r b * s * r c) * r a -
          frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ M' * s ∈
            reductionIdeal q ξ := by
  let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
  choose r' hr' hrr' hr'deg using fun i => exists_homogeneous_congruent hℓ hℓ1 hq (hr i)
  obtain ⟨ζ, hζ, p, hp⟩ := exists_invariant_denominator fun i : ι × ι × ι => z i.1 i.2.1 i.2.2
  -- the sums for congruent elements
  have h₁ : ∀ {k : ℕ} {s s' : DetLocalizedQuantumQuiverAlgebra q Q d},
      s ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ k →
      s - s' ∈ reductionIdeal q ξ → ∀ w : ι → ι → FramedCoordinateRing ℂ Q d,
      ∑ b, ∑ c, Fr (w b c) * r b * s * r c -
        ∑ i : ι × ι, Fr (w i.1 i.2) * (r' i.1 * s' * r' i.2) ∈ reductionIdeal q ξ := by
    intro k s s' hs hss w
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine sum_mem fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun c _ => ?_
    have h := Submodule.smul_mem _ (Fr (w b c)) (mul_sub_mul_mem
      (mul_sub_mul_mem (hrr' b) (mem_smallInvariants_of_semi hℓ hℓ1 hq hs) hss)
      (mem_smallInvariants_of_semi hℓ hℓ1 hq (hr c)) (hrr' c))
    rwa [smul_eq_mul, mul_sub, ← mul_assoc, ← mul_assoc] at h
  have h₂ : ∀ {k : ℕ} {s s' : DetLocalizedQuantumQuiverAlgebra q Q d},
      s ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ k →
      s - s' ∈ reductionIdeal q ξ → ∀ w : ι → ι → ι → FramedCoordinateRing ℂ Q d,
      ∑ a, (∑ b, ∑ c, Fr (w a b c) * r b * s * r c) * r a -
        ∑ i : ι × ι × ι, Fr (w i.1 i.2.1 i.2.2) * (r' i.2.1 * s' * r' i.2.2 * r' i.1) ∈
          reductionIdeal q ξ := by
    intro k s s' hs hss w
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine sum_mem fun a _ => ?_
    have h := mul_sub_mul_mem (h₁ hs hss (w a)) (mem_smallInvariants_of_semi hℓ hℓ1 hq (hr a))
      (hrr' a)
    simpa only [Finset.sum_mul, mul_assoc] using h
  have hR := fun i => (⟨hr' i, hr'deg i⟩ : r' i ∈ homogeneousPart hℓ hℓ1 hq ξ θ m (K i))
  obtain ⟨x, hx, hxs⟩ := exists_eigen_dualOperators hℓ hℓ1 hq f K hR M hζ p fun k s hs => by
    obtain ⟨hA, hB⟩ := hz k s hs.1
    have hss : s - s ∈ reductionIdeal q ξ := by
      rw [sub_self]
      exact zero_mem _
    simp only [frobeniusCombination_apply, ← hp]
    refine ⟨fun a => ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hA a
      have h := sub_mem ht (h₁ hs.1 hss (z a))
      rw [sub_sub_sub_cancel_left] at h
      exact (mem_frobeniusPart hℓ hℓ1 hq).2 ⟨t, h⟩
    · have h := sub_mem hB (h₂ hs.1 hss z)
      rwa [sub_sub_sub_cancel_left] at h
  set N := 3 * Finset.univ.sup K with hN
  have hK : ∀ a, K a ≤ Finset.univ.sup K := fun a => Finset.le_sup (Finset.mem_univ a)
  let y : ι → ι → ι → FramedCoordinateRing ℂ Q d := fun a b c =>
    polyToFramed (x (a, b, c)) * ζ * (f : FramedCoordinateRing ℂ Q d) ^ N
  have hy : ∀ (i : ι × ι × ι) (b : DetLocalizedQuantumQuiverAlgebra q Q d),
      frobeniusEmbedding Q d hℓ hℓ1 hq ((f : FramedCoordinateRing ℂ Q d) ^ N) *
          (frobeniusEmbedding Q d hℓ hℓ1 hq (polyToFramed (x i) * ζ) * b) =
        frobeniusEmbedding Q d hℓ hℓ1 hq (y i.1 i.2.1 i.2.2) * b := fun i b => by
    rw [← mul_assoc, ← map_mul, mul_comm]
  refine ⟨M + N, y, fun a b c => ?_, fun k s hs => ?_⟩
  · have hle : K a + K b + K c ≤ M + N := by
      have := hK a
      have := hK b
      have := hK c
      omega
    refine ⟨hle, mul_mem_semiInvariants_of_eigen
      (a := (m : ℤ) * ((M : ℤ) - (K a + K b + K c))) (N := m * N) ?_ hζ
      (fun v A hA => hx v A hA (a, b, c)) rfl (QuiverSections.pow_semiInvariant _ θ _ f.2 N)⟩
    rw [Nat.cast_mul, Nat.cast_sub hle]
    push_cast
    ring
  · obtain ⟨s', hs', hss, hdeg⟩ := exists_homogeneous_congruent hℓ hℓ1 hq hs
    obtain ⟨hA, hB⟩ := hxs k s' ⟨hs', hdeg⟩
    refine ⟨fun a => ?_, ?_⟩
    · obtain ⟨t, ht⟩ := (mem_frobeniusPart hℓ hℓ1 hq).1 (hA a)
      have h := Submodule.smul_mem _
        (frobeniusEmbedding Q d hℓ hℓ1 hq ((f : FramedCoordinateRing ℂ Q d) ^ N)) ht
      rw [frobeniusCombination_apply, smul_eq_mul, mul_sub, Finset.mul_sum, ← map_mul] at h
      simp only [hy] at h
      have h3 := add_mem (h₁ hs hss (y a)) h
      rw [sub_add_sub_cancel] at h3
      exact ⟨_, h3⟩
    · have h := Submodule.smul_mem _
        (frobeniusEmbedding Q d hℓ hℓ1 hq ((f : FramedCoordinateRing ℂ Q d) ^ N)) hB
      rw [frobeniusCombination_apply, smul_eq_mul, mul_sub, Finset.mul_sum] at h
      simp only [hy] at h
      have h3 := add_mem (h₂ hs hss y) h
      rw [sub_add_sub_cancel] at h3
      rw [map_pow, ← mul_assoc, ← pow_add, add_comm N] at h3
      have h4 := sub_mem h3 (Submodule.smul_mem _
        (frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ (M + N)) hss)
      rwa [smul_eq_mul, mul_sub, sub_sub, add_sub_cancel] at h4

end FurtherProofs.QuiverAzumaya

end

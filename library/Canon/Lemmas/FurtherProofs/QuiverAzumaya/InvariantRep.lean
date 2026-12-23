import Canon.Lemmas.FurtherProofs.QuiverAzumaya.InvariantSpace
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.MomentWeights
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SemiInvariantDual
import Canon.Lemmas.ShortProofs.QuiverFinite.InvariantCoefficients

/-!
# The invariants of the small quantum group modulo the quantum moment ideal

At a root of unity of odd order `ℓ > 1`, the invariants of the small quantum group in the quotient
of `D_q(Mat(Q, d))°` by the quantum moment ideal are a locally finite representation of
`∏ GL_(d v)` and a module over `O(M_fr(Q, d)°)`, which acts through quantum Frobenius.

## Main definitions and results

* `FurtherProofs.QuiverAzumaya.mem_degreePart_of_mem_weightPiece`: degrees and weights.
* `FurtherProofs.QuiverAzumaya.frobeniusMul`: the module structure, and
  `invariantE_frobeniusMul`, `invariantF_frobeniusMul`, `frobeniusMul_mem_invariantWeight`.
* `FurtherProofs.QuiverAzumaya.mem_semiInvariants_iff`: the semi-invariants.
* `FurtherProofs.QuiverAzumaya.exists_invariantRep`: the representation.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ReductiveDatum
open FurtherNotions.QuantumGroup.ReductiveDatum
open FurtherNotions.QuantumQuiver (weightPiece weightPiece_induction)
open ShortProofs.QuiverReduction (IsGrading)
open ShortProofs.QuiverFinite (vertexEuler)
open RootPairing.Base (WeightRep)

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {q : ℂˣ}

omit [LinearOrder Q.I₁] in
/-- The sum of the coordinates at a vertex of a coordinate vector. -/
theorem sum_single (w v : Q.I₀) (j : Fin (d w)) :
    ∑ i, (Pi.single ⟨w, j⟩ 1 : (Σ v, Fin (d v)) → ℤ) ⟨v, i⟩ = (Pi.single w 1 : Q.I₀ → ℤ) v := by
  by_cases h : v = w
  · subst h
    rw [Pi.single_eq_same, Finset.sum_eq_single j]
    · exact Pi.single_eq_same _ _
    · intro i _ hi
      have hne : (⟨v, i⟩ : Σ v, Fin (d v)) ≠ ⟨v, j⟩ := fun e => hi (eq_of_heq (Sigma.mk.inj e).2)
      exact Pi.single_eq_of_ne hne _
    · simp
  · rw [Pi.single_eq_of_ne h]
    exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun e => h (congrArg Sigma.fst e)) _

/-- The entries of an inverse matrix of a matrix of degree zero have degree zero. -/
theorem inverse_mem_degreePart {N : ℕ}
    {F : Matrix (Fin N) (Fin N) (DetLocalizedQuantumQuiverAlgebra q Q d)} (hF : IsUnit F)
    {Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ]
      AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ)} (hΦ : IsGrading Φ)
    (h : ∀ i j, F i j ∈ ShortProofs.QuiverReduction.degreeZero Φ) (i j : Fin N) :
    (Ring.inverse F) i j ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q 0 := by
  have e : (Ring.inverse F).map Φ = 1 * (Ring.inverse F).map
      (AddMonoidAlgebra.singleZeroAlgHom : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] _) * 1 :=
    map_inverse_gauge hF (Matrix.mul_one 1) (Matrix.mul_one 1) (by
      rw [Matrix.one_mul, Matrix.mul_one]
      exact Matrix.ext fun i j => h i j)
  rw [Matrix.one_mul, Matrix.mul_one] at e
  have h0 := ShortProofs.QuiverReduction.coeff_mem_degreePart hΦ ((Ring.inverse F) i j) 0
  have e' : Φ ((Ring.inverse F) i j) = AddMonoidAlgebra.single 0 ((Ring.inverse F) i j) :=
    congrFun (congrFun e i) j
  rwa [e', AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0

/-- The degree at a vertex of an entry is the sum of its weights at the vertex. -/
theorem letter_mem_degreePart (e : Σ n, Fin (d (rowVertex Q n)) × Fin (d (colVertex Q n))) :
    letter (quiverMatrix Q d q) e ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q
      fun v => ∑ i, letterWeight e ⟨v, i⟩ := by
  obtain ⟨Φ, hΦ⟩ := ShortProofs.QuiverReduction.exists_isGrading (Q := Q) (d := d) (q := q)
  have hδ : (fun v => ∑ i, letterWeight e ⟨v, i⟩) =
      (Pi.single (rowVertex Q e.1) 1 - Pi.single (colVertex Q e.1) 1 : Q.I₀ → ℤ) := by
    funext v
    simp only [letterWeight, Pi.sub_apply, Finset.sum_sub_distrib, sum_single]
  rw [hδ]
  obtain ⟨x | e | e, i, j⟩ := e
  · exact ShortProofs.QuiverReduction.gen_mem_degreePart x i j
  · have h := inverse_mem_degreePart (DetLocalizedQuantumQuiverAlgebra.isUnit_factors e).1 hΦ
      (ShortProofs.QuiverReduction.factor_mem hΦ _ e).1 i j
    rwa [← sub_self (Pi.single (Q.s e) 1 : Q.I₀ → ℤ)] at h
  · have h := inverse_mem_degreePart (DetLocalizedQuantumQuiverAlgebra.isUnit_factors e).2 hΦ
      (ShortProofs.QuiverReduction.factor_mem hΦ _ e).2 i j
    rwa [← sub_self (Pi.single (Q.t e) 1 : Q.I₀ → ℤ)] at h

/-- The degree at a vertex of a product is the sum of its weights at the vertex. -/
theorem mem_degreePart_of_mem_weightPiece {x : (Σ v, Fin (d v)) → ℤ}
    {a : DetLocalizedQuantumQuiverAlgebra q Q d}
    (ha : a ∈ weightPiece (letter (quiverMatrix Q d q)) letterWeight x) :
    a ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q fun v => ∑ i, x ⟨v, i⟩ :=
  weightPiece_induction (p := fun (x : (Σ v, Fin (d v)) → ℤ) a =>
      a ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q fun v => ∑ i, x ⟨v, i⟩)
    (fun _ => zero_mem _) (fun _ _ _ => add_mem) (fun _ c _ => Submodule.smul_mem _ c)
    (Submodule.subset_span ⟨[], fun v => by simp, rfl⟩)
    (fun e x a _ ha => mul_mem_degreePart (funext fun v => by
      simp [Finset.sum_add_distrib]) (letter_mem_degreePart e) ha) ha

-- The module structure of the quotient is found through the abbreviation `reductionIdeal`.
set_option backward.isDefEq.respectTransparency false

variable [Fintype Q.I₁] {ξ : Q.I₀ → ℂˣ} {Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ]
  AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ)} (hΦ : IsGrading Φ)

variable (ξ) in
/-- The operator that multiplies by the degree at a vertex, modulo the moment ideal. -/
def quotientEuler (v : Q.I₀) :
    Module.End ℂ (DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal q ξ) :=
  quotientEnd (vertexEuler Φ v) fun _ ha => ShortProofs.QuiverFinite.vertexEuler_mem hΦ v ha

/-- It multiplies a vector by the sum of its weights at the vertex. -/
theorem quotientEuler_of_mem (v : Q.I₀) {x : (Σ v, Fin (d v)) → ℤ}
    {m : DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal q ξ}
    (hm : m ∈ quotientWeight (quiverMatrix Q d q) (reductionIdeal q ξ) x) :
    quotientEuler ξ hΦ v m = ((∑ i, x ⟨v, i⟩ : ℤ) : ℂ) • m := by
  obtain ⟨a, ha, rfl⟩ := hm
  rw [quotientEuler, quotientEnd_mk, ShortProofs.QuiverFinite.vertexEuler_of_mem hΦ v
    (mem_degreePart_of_mem_weightPiece ha), map_smul]

variable [Fintype Q.I₀] {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- The quantum group acts on the image of quantum Frobenius through the enveloping algebra. -/
theorem act_frobeniusEmbedding (v : Q.I₀) (h : VertexUq d q v) (z : FramedCoordinateRing ℂ Q d) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act h
        (frobeniusEmbedding Q d hℓ hℓ1 hq z) =
      frobeniusEmbedding Q d hℓ hℓ1 hq (((FramedCoordinateRing.action Q d).atVertex v).act
        ((gl (d v)).quantumFrobenius q h) z) :=
  ShortProofs.QuiverReduction.isFrobeniusEquivariant_frobeniusEmbedding hℓ hℓ1 hq
    (fun w => isQuantumFrobenius_vertex hℓ hℓ1 hq (d w)) v h z

theorem act_K_frobeniusEmbedding (v : Q.I₀) (μ : (Fin (d v) → ℤ) →+ ℤ)
    (z : FramedCoordinateRing ℂ Q d) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act (RestrictedUq.K _ ℂ q μ)
      (frobeniusEmbedding Q d hℓ hℓ1 hq z) = frobeniusEmbedding Q d hℓ hℓ1 hq z := by
  rw [act_frobeniusEmbedding, map_K_eq_one, map_one, Module.End.one_apply]

theorem act_E_frobeniusEmbedding_eq_zero (v : Q.I₀) (p : Fin (d v - 1))
    (z : FramedCoordinateRing ℂ Q d) (s : ℕ) (h0 : s ≠ 0) (hs : s < orderOf q) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act (RestrictedUq.E _ ℂ q p s)
      (frobeniusEmbedding Q d hℓ hℓ1 hq z) = 0 := by
  rw [act_frobeniusEmbedding, (isQuantumFrobenius_vertex hℓ hℓ1 hq (d v)).map_E,
    if_neg (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) hs), map_zero, LinearMap.zero_apply,
    map_zero]

theorem act_F_frobeniusEmbedding_eq_zero (v : Q.I₀) (p : Fin (d v - 1))
    (z : FramedCoordinateRing ℂ Q d) (s : ℕ) (h0 : s ≠ 0) (hs : s < orderOf q) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act (RestrictedUq.F _ ℂ q p s)
      (frobeniusEmbedding Q d hℓ hℓ1 hq z) = 0 := by
  rw [act_frobeniusEmbedding, (isQuantumFrobenius_vertex hℓ hℓ1 hq (d v)).map_F,
    if_neg (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) hs), map_zero, LinearMap.zero_apply,
    map_zero]

theorem act_E_order_frobeniusEmbedding (v : Q.I₀) (p : Fin (d v - 1))
    (z : FramedCoordinateRing ℂ Q d) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act
      (RestrictedUq.E _ ℂ q p (orderOf q)) (frobeniusEmbedding Q d hℓ hℓ1 hq z) =
    frobeniusEmbedding Q d hℓ hℓ1 hq (((FramedCoordinateRing.action Q d).atVertex v).act
      (envelopingAlgebra.ι _ ℂ (lieAlgebra.e (gl (d v)) ℂ p)) z) := by
  have h : 0 < orderOf q := by
    rw [← (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf]
    omega
  rw [act_frobeniusEmbedding, (isQuantumFrobenius_vertex hℓ hℓ1 hq (d v)).map_E,
    if_pos dvd_rfl, Nat.div_self h]
  simp [envelopingAlgebra.E]

theorem act_F_order_frobeniusEmbedding (v : Q.I₀) (p : Fin (d v - 1))
    (z : FramedCoordinateRing ℂ Q d) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act
      (RestrictedUq.F _ ℂ q p (orderOf q)) (frobeniusEmbedding Q d hℓ hℓ1 hq z) =
    frobeniusEmbedding Q d hℓ hℓ1 hq (((FramedCoordinateRing.action Q d).atVertex v).act
      (envelopingAlgebra.ι _ ℂ (lieAlgebra.f (gl (d v)) ℂ p)) z) := by
  have h : 0 < orderOf q := by
    rw [← (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf]
    omega
  rw [act_frobeniusEmbedding, (isQuantumFrobenius_vertex hℓ hℓ1 hq (d v)).map_F,
    if_pos dvd_rfl, Nat.div_self h]
  simp [envelopingAlgebra.F]

variable {hJ : IsWeighted (DetLocalizedQuantumQuiverAlgebra.action Q d q) (quiverMatrix Q d q)
  (reductionIdeal q ξ)}

/-- The invariants are a module over the image of quantum Frobenius. -/
theorem frobenius_smul_mem (z : FramedCoordinateRing ℂ Q d)
    {m : DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal q ξ} (hm : m ∈ invariantSpace hJ) :
    frobeniusEmbedding Q d hℓ hℓ1 hq z • m ∈ invariantSpace hJ := by
  have h1 : 1 < orderOf q := by rwa [← (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf]
  refine fun v => ⟨fun p => ?_, fun p => ?_, fun μ => ?_⟩
  · have hE := act_E_frobeniusEmbedding_eq_zero hℓ hℓ1 hq v p z
    rw [quotientAct_E_smul hm hE one_ne_zero h1.le, hE 1 one_ne_zero h1, zero_smul, zero_add,
      (hm v).1, smul_zero]
  · have hF := act_F_frobeniusEmbedding_eq_zero hℓ hℓ1 hq v p z
    rw [quotientAct_F_smul hF (fun μ => act_K_frobeniusEmbedding hℓ hℓ1 hq v μ z) one_ne_zero h1.le,
      hF 1 one_ne_zero h1, zero_smul, zero_add, (hm v).2.1, smul_zero]
  · rw [quotientAct_K_smul (act_K_frobeniusEmbedding hℓ hℓ1 hq v μ z), (hm v).2.2]

variable (hJ) in
/-- The multiplications by the images of quantum Frobenius on the invariants. -/
def frobeniusMul : FramedCoordinateRing ℂ Q d →ₗ[ℂ] Module.End ℂ (invariantSpace hJ) where
  toFun z := (Algebra.lsmul ℂ ℂ (DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal q ξ)
    (frobeniusEmbedding Q d hℓ hℓ1 hq z)).restrict fun _ => frobenius_smul_mem hℓ hℓ1 hq z
  map_add' y z := LinearMap.ext fun m => Subtype.ext (by simp)
  map_smul' c z := LinearMap.ext fun m => Subtype.ext (by simp)

variable (h1 : 1 < orderOf q) (h2 : Odd (orderOf q))

theorem invariantE_frobeniusMul (p : Σ v, Fin (d v - 1)) (z : FramedCoordinateRing ℂ Q d)
    (m : invariantSpace hJ) :
    invariantE hJ h1 h2 p (frobeniusMul hℓ hℓ1 hq hJ z m) =
      frobeniusMul hℓ hℓ1 hq hJ (((FramedCoordinateRing.action Q d).atVertex p.1).act
        (envelopingAlgebra.ι _ ℂ (lieAlgebra.e (gl (d p.1)) ℂ p.2)) z) m +
      frobeniusMul hℓ hℓ1 hq hJ z (invariantE hJ h1 h2 p m) := by
  refine Subtype.ext ?_
  have h := quotientAct_E_smul m.2 (act_E_frobeniusEmbedding_eq_zero hℓ hℓ1 hq p.1 p.2 z)
    (by omega : orderOf q ≠ 0) le_rfl
  rw [act_E_order_frobeniusEmbedding] at h
  exact h

theorem invariantF_frobeniusMul (p : Σ v, Fin (d v - 1)) (z : FramedCoordinateRing ℂ Q d)
    (m : invariantSpace hJ) :
    invariantF hJ h1 h2 p (frobeniusMul hℓ hℓ1 hq hJ z m) =
      frobeniusMul hℓ hℓ1 hq hJ (((FramedCoordinateRing.action Q d).atVertex p.1).act
        (envelopingAlgebra.ι _ ℂ (lieAlgebra.f (gl (d p.1)) ℂ p.2)) z) m +
      frobeniusMul hℓ hℓ1 hq hJ z (invariantF hJ h1 h2 p m) := by
  refine Subtype.ext ?_
  have h := quotientAct_F_smul (hJ := hJ) (m := m)
    (act_F_frobeniusEmbedding_eq_zero hℓ hℓ1 hq p.1 p.2 z)
    (fun μ => act_K_frobeniusEmbedding hℓ hℓ1 hq p.1 μ z) (by omega : orderOf q ≠ 0) le_rfl
  rw [act_F_order_frobeniusEmbedding] at h
  exact h

/-- The weight of a product with an image of quantum Frobenius. -/
theorem frobeniusMul_mem_invariantWeight {z : FramedCoordinateRing ℂ Q d}
    {κ μ : (Σ v, Fin (d v)) → ℤ} (hz : ∀ v η, ((FramedCoordinateRing.action Q d).atVertex v).act
      (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d v)) ℂ η)) z = (η (fun i => κ ⟨v, i⟩) : ℂ) • z)
    {m : invariantSpace hJ} (hm : m ∈ invariantWeight hJ μ) :
    frobeniusMul hℓ hℓ1 hq hJ z m ∈ invariantWeight hJ (κ + μ) := by
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  have h1 : 1 < orderOf q := by rwa [hord]
  have h2 : Odd (orderOf q) := by rwa [hord]
  obtain ⟨Φ, hΦ⟩ := ShortProofs.QuiverReduction.exists_isGrading (Q := Q) (d := d) (q := q)
  refine mem_invariantWeight_of_eigen hJ h1 h2 (D := quotientEuler ξ hΦ)
    (fun v x m hm => quotientEuler_of_mem hΦ v hm) (fun p => ?_) fun v => ?_
  · have hT := invariantE_invariantF hJ h1 h2 p p μ hm
    rw [if_pos rfl] at hT
    have hL := congrArg (fun u => ((FramedCoordinateRing.action Q d).atVertex p.1).act u z)
      (envelopingAlgebra.ι_lie (gl (d p.1)) ℂ (lieAlgebra.e (gl (d p.1)) ℂ p.2)
        (lieAlgebra.f (gl (d p.1)) ℂ p.2))
    simp only [lieAlgebra.lie_e_f, hz, map_sub, map_mul, LinearMap.sub_apply,
      Module.End.mul_apply] at hL
    have hz' := congrArg (fun y => frobeniusMul hℓ hℓ1 hq hJ y m) hL
    have hm' := congrArg (frobeniusMul hℓ hℓ1 hq hJ z) hT
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at hz' hm'
    simp only [invariantF_frobeniusMul, invariantE_frobeniusMul, map_add, Int.cast_add, add_smul]
    rw [← hm']
    refine Eq.trans ?_ (congrArg (· + _) hz'.symm)
    abel
  · obtain ⟨a, ha, hma⟩ := hm
    have hz' : ShortProofs.QuiverReduction.euler v z = ((∑ i, κ ⟨v, i⟩ : ℤ) : ℂ) • z := by
      refine (hz v _).trans ?_
      simp [ShortProofs.QuiverReduction.totalCoweight, AddMonoidHom.finsetSum_apply]
    have h := congrArg (quotientMk (reductionIdeal q ξ))
      (ShortProofs.QuiverFinite.vertexEuler_frobenius_mul hℓ hℓ1 hq hΦ v
        (mem_degreePart_of_mem_weightPiece ha) z)
    have e : (frobeniusMul hℓ hℓ1 hq hJ z m :
        DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal q ξ) =
          quotientMk (reductionIdeal q ξ) (frobeniusEmbedding Q d hℓ hℓ1 hq z * a) :=
      congrArg (frobeniusEmbedding Q d hℓ hℓ1 hq z • ·) hma.symm
    rw [e, quotientEuler, quotientEnd_mk, h, hz', hord]
    simp only [map_smul, smul_mul_assoc, smul_smul, ← add_smul]
    congr 1
    simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

/-- The semi-invariants are the elements with a class in the semi-invariants of a weight. -/
theorem mem_semiInvariants_iff {θ : Q.I₀ → ℤ} {n : ℕ} {a : DetLocalizedQuantumQuiverAlgebra q Q d}
    (ha : quotientMk (reductionIdeal q ξ) a ∈ invariantSpace hJ) :
    a ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ n ↔
      (⟨_, ha⟩ : invariantSpace hJ) ∈ invariantWeight hJ (fun s => n * θ s.1) ∧
        ∀ p, invariantE hJ h1 h2 p ⟨_, ha⟩ = 0 ∧ invariantF hJ h1 h2 p ⟨_, ha⟩ = 0 := by
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  have hdeg : ∀ v, ∑ i : Fin (d v), (orderOf q • fun s : Σ v, Fin (d v) => (n : ℤ) * θ s.1) ⟨v, i⟩ =
      (ℓ : ℤ) * n * θ v * d v := fun v => by
    simp [hord]
    ring
  constructor
  · rintro ⟨⟨b, hb, hab⟩, hv⟩
    have h0 := (forall_invariantE_eq_zero_iff hJ h1 h2 ha).2 fun v => (hv v).2
    obtain ⟨Φ, hΦ⟩ := ShortProofs.QuiverReduction.exists_isGrading (Q := Q) (d := d) (q := q)
    refine ⟨mem_invariantWeight_of_eigen hJ h1 h2 (D := quotientEuler ξ hΦ)
      (fun v x m hm => quotientEuler_of_mem hΦ v hm) (fun p => ?_) fun v => ?_, h0⟩
    · have e : vertexCoroot d p (fun s => (n : ℤ) * θ s.1) = 0 := sub_self _
      rw [(h0 p).1, (h0 p).2, map_zero, map_zero, e, Int.cast_zero, zero_smul, sub_zero]
    · rw [hdeg]
      change quotientEuler ξ hΦ v (quotientMk (reductionIdeal q ξ) a) =
        _ • quotientMk (reductionIdeal q ξ) a
      rw [(quotientMk_eq _).2 hab, quotientEuler, quotientEnd_mk,
        ShortProofs.QuiverFinite.vertexEuler_of_mem hΦ v hb, map_smul]
  · rintro ⟨⟨b, hb, hab⟩, h0⟩
    have hb' := mem_degreePart_of_mem_weightPiece hb
    rw [funext hdeg] at hb'
    refine ⟨⟨b, hb', (quotientMk_eq _).1 hab.symm⟩, fun v => ⟨?_, ?_⟩⟩
    · exact ((quotientMk_mem_invariantSpace hJ).1 ha v).1
    · exact (forall_invariantE_eq_zero_iff hJ h1 h2 ha).1 h0 v

/-- **The invariants of the small quantum group modulo the quantum moment ideal** are a locally
finite representation of `∏ GL_(d v)` whose weights have sum zero.  They are an equivariant module
over the image of quantum Frobenius, and the semi-invariants are those of this representation. -/
theorem exists_invariantRep (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) :
    ∃ (E : Submodule ℂ (DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal (d := d) q ξ))
      (ρ : WeightRep ℂ (base (vertexDatum d)) E),
      (∀ a : DetLocalizedQuantumQuiverAlgebra q Q d, Submodule.Quotient.mk a ∈ E ↔
        a ∈ QuantumGlModuleAlgebra.smallInvariantLifts
          q ξ) ∧
      (∀ z, ∀ m ∈ E, frobeniusEmbedding Q d hℓ hℓ1 hq z • m ∈ E) ∧
      (∀ m : E, ∃ W : Submodule ℂ E, m ∈ W ∧ Module.Finite ℂ W ∧ ρ.IsStable W) ∧
      (∀ μ, ρ.wt μ ≠ ⊥ → ∑ s, μ s = 0) ∧
      (∀ (θ : Q.I₀ → ℤ) (n : ℕ) (a : DetLocalizedQuantumQuiverAlgebra q Q d)
          (ha : Submodule.Quotient.mk a ∈ E),
        a ∈ QuantumGlModuleAlgebra.semiInvariants
          (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ n ↔
        (⟨Submodule.Quotient.mk a, ha⟩ : E) ∈ ρ.wt (fun s => n * θ s.1) ∧
          ∀ i, ρ.e i ⟨Submodule.Quotient.mk a, ha⟩ = 0 ∧
            ρ.f i ⟨Submodule.Quotient.mk a, ha⟩ = 0) ∧
      ∀ (z : FramedCoordinateRing ℂ Q d) (m m' : E),
        m'.1 = frobeniusEmbedding Q d hℓ hℓ1 hq z • m.1 →
        (∀ p, (ρ.e (simpleEquiv _ p) m').1 =
          frobeniusEmbedding Q d hℓ hℓ1 hq (((FramedCoordinateRing.action Q d).atVertex p.1).act
            (envelopingAlgebra.ι _ ℂ (lieAlgebra.e (gl (d p.1)) ℂ p.2)) z) • m.1 +
          frobeniusEmbedding Q d hℓ hℓ1 hq z • (ρ.e (simpleEquiv _ p) m).1) ∧
        (∀ p, (ρ.f (simpleEquiv _ p) m').1 =
          frobeniusEmbedding Q d hℓ hℓ1 hq (((FramedCoordinateRing.action Q d).atVertex p.1).act
            (envelopingAlgebra.ι _ ℂ (lieAlgebra.f (gl (d p.1)) ℂ p.2)) z) • m.1 +
          frobeniusEmbedding Q d hℓ hℓ1 hq z • (ρ.f (simpleEquiv _ p) m).1) ∧
        ∀ κ μ, (∀ v η, ((FramedCoordinateRing.action Q d).atVertex v).act
            (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d v)) ℂ η)) z =
              (η (fun i => κ ⟨v, i⟩) : ℂ) • z) →
          m ∈ ρ.wt μ → m' ∈ ρ.wt (κ + μ) := by
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  have h1 : 1 < orderOf q := by rwa [hord]
  have h2 : Odd (orderOf q) := by rwa [hord]
  have hJ := isWeighted_reductionIdeal (q := q) (d := d) ξ
  refine ⟨invariantSpace hJ, invariantRep hJ h1 h2, fun a => quotientMk_mem_invariantSpace hJ,
    fun z m hm => frobenius_smul_mem hℓ hℓ1 hq z hm, exists_finite_isStable hJ h1 h2,
    fun μ hμ => sum_eq_zero_of_invariantWeight_ne_bot hJ h1 hμ, fun θ n a ha =>
      (mem_semiInvariants_iff hℓ hℓ1 hq h1 h2 ha).trans (and_congr_right' ?_),
    fun z m m' hm => ?_⟩
  · exact (simpleEquiv (vertexDatum d)).symm.forall_congr_right.symm
  · obtain rfl : m' = frobeniusMul hℓ hℓ1 hq hJ z m := Subtype.ext hm
    refine ⟨fun p => ?_, fun p => ?_, fun κ μ hz hm' => ?_⟩
    · rw [invariantRep_e, invariantE_frobeniusMul]
      rfl
    · rw [invariantRep_f, invariantF_frobeniusMul]
      rfl
    · exact frobeniusMul_mem_invariantWeight hℓ hℓ1 hq hz hm'

end FurtherProofs.QuiverAzumaya

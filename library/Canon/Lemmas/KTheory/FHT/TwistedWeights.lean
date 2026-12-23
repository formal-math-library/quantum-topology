/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CharacterInjective
import Canon.Lemmas.KTheory.FHT.TorusExtension
import Canon.Lemmas.KTheory.FHT.TwistedCharacters
import Canon.Lemmas.Lie.CompactStrata.TorusRepresentation

/-!
# Twisted representations of extensions of centralisers

Let `E` be an extension of the component of the centraliser of a torus point by scalars.  The
restrictions of twisted virtual characters to the preimage of the torus are exactly the integral
combinations of twisted characters that are invariant under the normalisers.  Such a combination
extends to a continuous class function, by fusion; its products with the conjugates of the twisted
irreducible characters descend to invariant sums of weights, hence to virtual characters of the
component, so its Fourier coefficients are integers and only finitely many are nonzero.

## Main results

* `LieStrata.IsCompactFrame.exists_twisted_sum_trace_eq`: invariant combinations are restrictions
  of twisted virtual characters.
* `LieStrata.IsCompactFrame.exists_trace_eq_torusLifts`: restrictions are such combinations.
* `LieStrata.IsCompactFrame.eq_of_eq_on_torusLifts` and
  `LieStrata.IsCompactFrame.eq_of_character_eq_on_torusLifts`: restriction is injective.
* `LieStrata.IsCompactFrame.mem_stabilizerGroup_iff_exists_normalizes`: the normalisers induce
  the stabiliser group of the point.
-/

open Module LieAlgebra MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  {δ : Type*} [Fintype δ] [DecidableEq δ]

namespace IsCompactFrame

variable {x : ι → ℝ} {p : E →* Matrix n n ℂ} {χ : E → ℂ} {W : E →* Matrix δ δ ℂ}
  (hE : IsComponentExtension b φ τ x p χ W)
  (hF : IsCompactFrame G φ b τ)

include hE hF

omit [DecidableEq ι] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] in
/-- **Restriction to the preimage of the torus is injective** on class functions. -/
theorem eq_of_eq_on_torusLifts {F F' : E → ℂ} (hF₁ : ∀ g e, F (g * e * g⁻¹) = F e)
    (hF₂ : ∀ g e, F' (g * e * g⁻¹) = F' e) (h : ∀ t ∈ hF.torusLifts p, F t = F' t) : F = F' :=
  funext fun e => by
    obtain ⟨g, hg⟩ := hF.exists_conj_mem_torusLifts hE e
    rw [← hF₁ g e, ← hF₂ g e, h _ hg]

omit [DecidableEq ι] [T2Space E] in
/-- **A class in the representation ring is determined by its character on the preimage of the
torus.** -/
theorem eq_of_character_eq_on_torusLifts
    {y y' : KTheory.equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))}
    (h : ∀ t ∈ hF.torusLifts p,
      KTheory.equivariantK0.character t y = KTheory.equivariantK0.character t y') : y = y' :=
  KTheory.equivariantK0.eq_of_character_eq fun g => congrFun
    (hF.eq_of_eq_on_torusLifts hE
      (F := fun e => KTheory.equivariantK0.character e y)
      (F' := fun e => KTheory.equivariantK0.character e y')
      (fun g e => KTheory.equivariantK0.character_conj g e y)
      (fun g e => KTheory.equivariantK0.character_conj g e y') h) g

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [T2Space E] in
/-- The restriction of a twisted representation is a sum of twisted characters. -/
theorem exists_trace_eq_torusLifts {d : ℕ} {θ : E →* Matrix (Fin d) (Fin d) ℂ}
    (hθ : Continuous θ) (htw : ∀ k, p k = 1 → θ k = χ k • 1) :
    ∃ c : Fin d → (hF.torusLifts p →* ℂ), (∀ i, Continuous (c i)) ∧
      (∀ i (k : hF.torusLifts p), p k = 1 → c i k = χ k) ∧
      ∀ t : hF.torusLifts p, Matrix.trace (θ t) = ∑ i, c i t := by
  obtain ⟨c, hc, hcs, hctr⟩ := exists_trace_eq_sum_hom (θ.comp (hF.torusLifts p).subtype)
    (hθ.comp continuous_subtype_val) fun a a' => (hF.commute_torusLifts hE a.2 a'.2).map θ
  exact ⟨c, hc, fun i k hk => hcs k _ (htw _ hk) i, hctr⟩

/-- A function on the preimage of the torus that is invariant under the normalisers and
transforms by `χ` extends to a continuous class function that transforms by `χ`. -/
theorem exists_classFunction {f : hF.torusLifts p → ℂ} (hf : Continuous f)
    (hinv : ∀ (m : E) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)),
      (∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z)) →
      ∀ t t' : hF.torusLifts p, m * t * m⁻¹ = t' → f t' = f t)
    (htw : ∀ k t : hF.torusLifts p, p k = 1 → f (k * t) = χ k * f t) :
    ∃ F : E → ℂ, Continuous F ∧ (∀ g e, F (g * e * g⁻¹) = F e) ∧
      (∀ k e, p k = 1 → F (k * e) = χ k * F e) ∧ ∀ t : hF.torusLifts p, F t = f t := by
  choose g hg using fun e => hF.exists_conj_mem_torusLifts hE e
  let F : E → ℂ := fun e => f ⟨_, hg e⟩
  have key : ∀ (h e : E) (hh : h * e * h⁻¹ ∈ hF.torusLifts p), F e = f ⟨_, hh⟩ := fun h e hh => by
    obtain ⟨m, A, hA, hm⟩ := hF.exists_conj_normalizer hE hh (hg e) (g := g e * h⁻¹)
      (by simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left])
    exact hinv m A hA ⟨_, hh⟩ ⟨_, hg e⟩ hm
  refine ⟨F, ?_, fun h e => ?_, fun k e hk => ?_, fun t => ?_⟩
  · -- conjugation is a quotient map of compact spaces
    have hclosed : IsClosed (hF.torusLifts p : Set E) := by
      have : (hF.torusLifts p : Set E) =
          p ⁻¹' (torusPoint b φ '' Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
        ext e
        constructor
        · rintro ⟨z, hz⟩
          exact ⟨fun j => Int.fract (z j), fun j _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
            (hF.torusPoint_fract z).trans hz.symm⟩
        · rintro ⟨z, -, hz⟩
          exact ⟨z, hz.symm⟩
      rw [this]
      exact ((isCompact_univ_pi fun _ => isCompact_Icc).image continuous_torusPoint).isClosed.preimage
        hE.continuous_proj
    have : CompactSpace (hF.torusLifts p) := isCompact_iff_compactSpace.1 hclosed.isCompact
    let Ψ : E × hF.torusLifts p → E := fun u => u.1⁻¹ * u.2 * u.1
    have hΨ : Continuous Ψ :=
      (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst
    have hsurj : Function.Surjective Ψ := fun e => ⟨(g e, ⟨_, hg e⟩), by
      simp [Ψ, mul_assoc]⟩
    rw [(hΨ.isClosedMap.isQuotientMap hΨ hsurj).continuous_iff]
    refine (hf.comp continuous_snd).congr fun u => ?_
    have hu : u.1 * Ψ u * u.1⁻¹ = (u.2 : E) := by simp [Ψ, mul_assoc]
    rw [Function.comp_apply, Function.comp_apply, key u.1 (Ψ u) (hu ▸ u.2.2)]
    exact congrArg f (Subtype.ext hu.symm)
  · have hh : g e * h⁻¹ * (h * e * h⁻¹) * (g e * h⁻¹)⁻¹ ∈ hF.torusLifts p := by
      simpa [mul_assoc] using hg e
    rw [key _ _ hh]
    exact congrArg f (Subtype.ext (by simp [mul_assoc]))
  · have hkT : k ∈ hF.torusLifts p := ⟨0, by rw [hk, torusPoint_zero]⟩
    have hconj : g e * (k * e) * (g e)⁻¹ = k * (g e * e * (g e)⁻¹) := by
      rw [← mul_assoc (g e), ← (commute_of_map_eq_one hE hk (g e)).eq]
      simp only [mul_assoc]
    rw [key (g e) (k * e) (hconj ▸ mul_mem hkT (hg e))]
    exact (congrArg f (Subtype.ext hconj)).trans (htw ⟨k, hkT⟩ ⟨_, hg e⟩ hk)
  · rw [key 1 t (by simp)]
    exact congrArg f (Subtype.ext (by simp))

omit [DecidableEq ι] [T2Space E] in
/-- The product of a twisted character with the inverse of a twisted representation descends to
the torus. -/
theorem exists_weightSum_eq_smul {c : hF.torusLifts p →* ℂ} (hc : Continuous c)
    (hcs : ∀ k : hF.torusLifts p, p k = 1 → c k = χ k) {d : ℕ}
    {θ : E →* Matrix (Fin d) (Fin d) ℂ} (hθ : Continuous θ)
    (htw : ∀ k, p k = 1 → θ k = χ k • 1) :
    ∃ g : (ι → ℤ) →₀ ℤ, ∀ (t : hF.torusLifts p) (z : ι → ℝ), p t = torusPoint b φ z →
      c t * Matrix.trace (θ ((t : E)⁻¹)) = weightSum g z := by
  have hs : ∀ z : ι → ℝ, ∃ e, p e = torusPoint b φ z := fun z =>
    exists_map_eq hE (hF.torusPoint_mem_centralizerComponent x z)
  choose s hs using hs
  let s' : (ι → ℝ) → hF.torusLifts p := fun z => ⟨s z, z, hs z⟩
  let η : (ι → ℝ) → Matrix (Fin d) (Fin d) ℂ := fun z => c (s' z) • θ (s z)⁻¹
  have key : ∀ (t : hF.torusLifts p) z, p t = torusPoint b φ z → c t • θ (t : E)⁻¹ = η z := by
    intro t z ht
    set k : hF.torusLifts p := (s' z)⁻¹ * t
    have hk : p (k : E) = 1 := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, ht, ← hs z, ← map_mul, inv_mul_cancel,
        map_one]
    have hθk : χ (k : E) • θ (k : E)⁻¹ = 1 := by
      rw [← Matrix.mul_one (θ (k : E)⁻¹), ← Matrix.mul_smul, ← htw _ hk, ← map_mul,
        inv_mul_cancel, map_one]
    have hct : c t = c (s' z) * χ (k : E) := by rw [← hcs k hk, ← map_mul, mul_inv_cancel_left]
    have hθt : θ (t : E)⁻¹ = θ (k : E)⁻¹ * θ (s z)⁻¹ := by
      rw [← map_mul, ← mul_inv_rev]
      simp [k, s']
    rw [hct, hθt, mul_smul, ← Matrix.smul_mul (χ (k : E)), hθk, Matrix.one_mul]
  have hη0 : η 0 = 1 := by
    rw [← key 1 0 (by rw [Subgroup.coe_one, map_one, torusPoint_zero]), map_one, one_smul,
      Subgroup.coe_one, inv_one, map_one]
  have hηc : Continuous η := by
    let Q : Set ((ι → ℝ) × E) := {u | p u.2 = torusPoint b φ u.1}
    have hQ : IsClosed Q := isClosed_eq (hE.continuous_proj.comp continuous_snd)
      (continuous_torusPoint.comp continuous_fst)
    let π : Q → (ι → ℝ) := fun u => u.1.1
    have hπc : Continuous π := continuous_fst.comp continuous_subtype_val
    have hπ : IsClosedMap π :=
      isClosedMap_fst_of_compactSpace.comp hQ.isClosedEmbedding_subtypeVal.isClosedMap
    rw [(hπ.isQuotientMap hπc fun z => ⟨⟨(z, s z), hs z⟩, rfl⟩).continuous_iff]
    have hval : Continuous fun u : Q => u.1.2 := continuous_snd.comp continuous_subtype_val
    refine (((hc.comp (hval.subtype_mk fun u => ⟨u.1.1, u.2⟩)).smul
      (hθ.comp hval.inv))).congr fun u => ?_
    exact key ⟨u.1.2, u.1.1, u.2⟩ u.1.1 u.2
  have hηadd : ∀ z w, η (z + w) = η z * η w := fun z w => by
    rw [← key (s' z * s' w) (z + w) (by
      rw [Subgroup.coe_mul, map_mul, hs z, hs w, hF.torusPoint_add]), map_mul, Subgroup.coe_mul,
      (hF.commute_torusLifts hE (s' z).2 (s' w).2).eq, mul_inv_rev, map_mul,
      ← smul_mul_smul_comm]
  have hηint : ∀ m, IsIntegral m → η m = 1 := fun m hm => by
    rw [← hη0, ← key (s' 0) 0 (hs 0)]
    refine (key (s' 0) m ?_).symm
    rw [(hF.torusPoint_eq_one_iff m).2 hm, hs 0, torusPoint_zero]
  obtain ⟨g, hg⟩ := exists_trace_eq_weightSum hηc hη0 hηadd hηint
  exact ⟨g, fun t z ht => by rw [← hg z, ← key t z ht, Matrix.trace_smul, smul_eq_mul]⟩

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [T2Space E] in
/-- An element of `torusCharacters` is the restriction of a continuous class function on the
extension whose integral is an integer. -/
theorem exists_classFunction_of_mem_torusCharacters [MeasurableSpace E] [BorelSpace E]
    {f : (ι → ℝ) → ℂ} (hf : f ∈ hF.torusCharacters x) :
    ∃ (Ψ : E → ℂ) (k : ℤ), Continuous Ψ ∧ (∀ g e, Ψ (g * e * g⁻¹) = Ψ e) ∧
      (∀ e z, p e = torusPoint b φ z → Ψ e = f z) ∧
      ∫ e, Ψ e ∂KTheory.compactHaar E = k := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨d, θ, hθ, rfl⟩ := hf
    let P : E →* centralizerComponent φ τ (torusPoint b φ x) := p.codRestrict _ (map_mem hE)
    have hP : Continuous (θ.comp P) := hθ.comp (hE.continuous_proj.subtype_mk _)
    obtain ⟨k, hk⟩ := KTheory.exists_nat_integral_trace_eq (θ.comp P) hP
    refine ⟨fun e => Matrix.trace (θ (P e)), k, hP.matrix_trace, fun g e => ?_, fun e z he => ?_,
      hk.trans (Int.cast_natCast k).symm⟩
    · simp only [map_mul]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul θ, ← map_mul P, inv_mul_cancel,
        map_one, map_one, Matrix.one_mul]
    · exact congrArg (fun y => Matrix.trace (θ y)) (Subtype.ext he)
  | zero => exact ⟨0, 0, continuous_const, fun _ _ => rfl, fun _ _ _ => rfl, by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨Ψ, k, hc, hcl, hr, hi⟩ := h
    obtain ⟨Ψ', k', hc', hcl', hr', hi'⟩ := h'
    refine ⟨Ψ + Ψ', k + k', hc.add hc', fun g e => ?_, fun e z he => ?_, ?_⟩
    · simp [hcl, hcl']
    · simp [hr e z he, hr' e z he]
    · simp only [Pi.add_apply, Int.cast_add]
      rw [integral_add (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), hi, hi']
  | neg f _ h =>
    obtain ⟨Ψ, k, hc, hcl, hr, hi⟩ := h
    refine ⟨-Ψ, -k, hc.neg, fun g e => by simp [hcl], fun e z he => by simp [hr e z he], ?_⟩
    simp only [Pi.neg_apply, integral_neg, Int.cast_neg, hi]

/-- **Every invariant integral combination of twisted characters of the preimage of the torus is
the restriction of a twisted virtual character.** -/
theorem exists_twisted_sum_trace_eq {M : ℕ} (a : Fin M → ℤ)
    (c : Fin M → (hF.torusLifts p →* ℂ)) (hc : ∀ i, Continuous (c i))
    (hcs : ∀ i (k : hF.torusLifts p), p k = 1 → c i k = χ k)
    (hinv : ∀ (m : E) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)),
      (∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z)) →
      ∀ t t' : hF.torusLifts p, m * t * m⁻¹ = t' →
        ∑ i, (a i : ℂ) * c i t' = ∑ i, (a i : ℂ) * c i t) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (θ : ∀ i, E →* Matrix (Fin (d i)) (Fin (d i)) ℂ) (n' : Fin N → ℤ),
      (∀ i, WittenVolume.MatrixIrrep (θ i) ∧ ∀ k, p k = 1 → θ i k = χ k • 1) ∧
        ∀ t : hF.torusLifts p,
          ∑ i, (a i : ℂ) * c i t = ∑ i, (n' i : ℂ) * Matrix.trace (θ i t) := by
  classical
  borelize E
  obtain ⟨F, hFc, hclass, htw, hres⟩ := hF.exists_classFunction hE
    (f := fun t => ∑ i, (a i : ℂ) * c i t)
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)) hinv fun k t hk => by
      simp only [Finset.mul_sum, map_mul, hcs _ k hk]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  -- the joint representation is faithful
  let ι' : E →* Matrix (n ⊕ δ) (n ⊕ δ) ℂ :=
    { toFun := fun e => Matrix.fromBlocks (p e) 0 0 (W e)
      map_one' := by simp
      map_mul' := fun e e' => by simp [Matrix.fromBlocks_multiply] }
  have hinj : Function.Injective ι' := (injective_iff_map_eq_one ι').2 fun e he => by
    simp only [ι', MonoidHom.coe_mk, OneHom.coe_mk, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_inj] at he
    exact hE.faithful e he.1 he.2.2.2
  have hker : ∀ k, p.toHomUnits k = 1 ↔ p k = 1 := fun k =>
    Units.ext_iff.trans (by rw [MonoidHom.coe_toHomUnits, Units.val_one])
  have hint : ∀ (d : ℕ) (θ : E →* Matrix (Fin d) (Fin d) ℂ), WittenVolume.MatrixIrrep θ →
      KTheory.IsTwisted p.toHomUnits χ θ →
      ∃ k : ℤ, ∫ e, F e * Matrix.trace (θ e⁻¹) ∂KTheory.compactHaar E = k := by
    intro d θ hθ hθtw
    have hθtw' : ∀ k, p k = 1 → θ k = χ k • 1 := fun k hk => hθtw k ((hker k).2 hk)
    choose g hg using fun i =>
      hF.exists_weightSum_eq_smul hE (hc i) (hcs i) hθ.continuous hθtw'
    set Φ : E → ℂ := fun e => F e * Matrix.trace (θ e⁻¹) with hΦ
    have hΦclass : ∀ h e, Φ (h * e * h⁻¹) = Φ e := fun h e => by
      simp only [Φ, hclass, mul_inv_rev, inv_inv, map_mul]
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one,
        Matrix.mul_one]
    have hΦt : ∀ (t : hF.torusLifts p) z, p t = torusPoint b φ z →
        Φ t = weightSum (∑ i, a i • g i) z := fun t z ht => by
      have hadd : weightSum (∑ i, a i • g i) z = ∑ i, weightSum (a i • g i) z := by
        simp only [weightSum]
        exact (Finsupp.sum_finsetSum_index (fun _ => by simp) fun _ _ _ => by push_cast; ring).symm
      simp only [Φ, hres, Finset.sum_mul, mul_assoc, hadd, weightSum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [hg i t z ht]
    have hinvΦ : ∀ A ∈ hF.alcoveSystem.stabilizerGroup x, ∀ z,
        weightSum (∑ i, a i • g i) (A z) = weightSum (∑ i, a i • g i) z := by
      intro A hA z
      obtain ⟨q, hq, hqA⟩ := hF.exists_mem_centralizerComponent_of_mem_stabilizerGroup hA
      obtain ⟨m, rfl⟩ := exists_map_eq hE hq
      obtain ⟨t, ht⟩ := exists_map_eq hE (hF.torusPoint_mem_centralizerComponent x z)
      have hm : p (m * t * m⁻¹) = torusPoint b φ (A z) := by
        rw [map_mul, map_mul, ht, hF.map_inv_eq_adjugate hE,
          hF.conj_torusPoint (hF.centralizerComponent_le _ hq) hqA]
      rw [← hΦt ⟨_, A z, hm⟩ (A z) hm, ← hΦt ⟨t, z, ht⟩ z ht]
      exact hΦclass m t
    obtain ⟨Ψ, k, -, hΨclass, hΨres, hΨint⟩ :=
      hF.exists_classFunction_of_mem_torusCharacters hE (hF.mem_torusCharacters x hinvΦ)
    have heq : Φ = Ψ := hF.eq_of_eq_on_torusLifts hE hΦclass hΨclass fun t ht => by
      obtain ⟨z, hz⟩ := ht
      rw [hΨres t z hz, hΦt ⟨t, z, hz⟩ z hz]
    exact ⟨k, by rw [← hΨint, ← heq]⟩
  obtain ⟨N, d, θ, n', hθ, hsum⟩ := KTheory.exists_sum_trace_eq (q := p.toHomUnits) ι'
    (hE.continuous_proj.matrix_fromBlocks continuous_const continuous_const hE.continuous_rep)
    hinj hFc hclass (fun k e hk => htw k e ((hker k).1 hk)) hint
  exact ⟨N, d, θ, n', fun i => ⟨(hθ i).1, fun k hk => (hθ i).2 k ((hker k).2 hk)⟩,
    fun t => (hres t).symm.trans (hsum t)⟩

omit [IsTopologicalGroup E] [CompactSpace E] [T2Space E] in
/-- The elements of the extension that normalise the torus induce exactly the stabiliser group of
a point of the alcove. -/
theorem mem_stabilizerGroup_iff_exists_normalizes (hx : x ∈ hF.alcoveSystem.alcove)
    {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} :
    A ∈ hF.alcoveSystem.stabilizerGroup x ↔
      ∃ m : E, ∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z) := by
  constructor
  · intro hA
    obtain ⟨q, hq, hqA⟩ := hF.exists_mem_centralizerComponent_of_mem_stabilizerGroup hA
    obtain ⟨m, rfl⟩ := exists_map_eq hE hq
    exact ⟨m, hqA⟩
  · rintro ⟨m, hA⟩
    have hm := map_mem hE m
    have hmG := hF.centralizerComponent_le _ hm
    refine hF.alcoveSystem.mem_stabilizerGroup (hF.mem_torusNormalizer.2 ⟨p m, hmG, hA⟩) hx
      ((hF.torusPoint_eq_one_iff _).1 ?_)
    rw [sub_eq_add_neg, hF.torusPoint_add, ← hF.conj_torusPoint hmG hA,
      hF.conj_eq_self_of_commute hmG (commute_of_mem_centralizerComponent hm),
      ← hF.torusPoint_add, add_neg_cancel, torusPoint_zero]

end IsCompactFrame

end LieStrata

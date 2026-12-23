/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.TwistedRep
import Canon.Lemmas.KTheory.FHT.TorusCharacter
import Canon.Lemmas.KTheory.FHT.TwistedInvariants

/-!
# The weights of an extension split over the torus

Let an extension of the component of the centraliser of a torus point have a representation of
the coordinates over the torus.  The characters of the preimage of the torus that are twisted on
the kernel then correspond to the weights, an element that normalises the torus permutes them, and
elements with one automorphism of the coordinates do so alike.  So the restrictions of twisted
virtual representations are the functions on the weights invariant under lifts of any generators of
the stabiliser of the point.

## Main results

* `LieStrata.IsCompactFrame.exists_weight`: the twisted characters are the weights.
* `LieStrata.IsCompactFrame.exists_transport`: normalisers permute the weights.
* `LieStrata.IsCompactFrame.exists_twisted_iff_weights_invariant`: the image of restriction.
* `LieStrata.IsCompactFrame.eq_of_character_section_eq`: restriction is injective.
-/

open Module LieAlgebra KTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

/-- The character of a twisted class at a translate by the kernel. -/
theorem character_mul_of_map_eq_one {E M : Type*} [Group E] [TopologicalSpace E] [Group M]
    {q : E →* M} {χ : E → ℂ} {k : E} (hk : q k = 1) (e : E)
    {y : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))} (hy : y ∈ twistedClasses q χ) :
    equivariantK0.character (e * k) y = χ k * equivariantK0.character e y := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, θ, hθ, htw, rfl⟩ := hy
    rw [equivariantK0.character_idemClass_one, equivariantK0.character_idemClass_one, map_mul,
      htw k hk, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  | zero => simp
  | add y y' _ _ hy hy' => rw [map_add, map_add, hy, hy', mul_add]
  | neg y _ hy => rw [map_neg, map_neg, hy, mul_neg]

end KTheory

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {E : Type*} [Group E] [TopologicalSpace E]

/-- The character of a weight as a complex number. -/
theorem coe_weightExp_eq_weightCharacter (μ : ι → ℤ) (y : ι → ℝ) :
    (weightExp μ y : ℂ) = weightCharacter μ y := by
  rw [weightExp, Circle.coe_exp, weightCharacter]
  push_cast
  congr 1
  ring

/-- A representation `s` of the coordinates in `E`, trivial at the integral points, over the
torus. -/
structure IsTorusSection (b : LieAlgebra.Basis ι H) (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (p : E →* Matrix n n ℂ) (s : (ι → ℝ) → E) : Prop where
  /-- It is continuous. -/
  continuous : Continuous s
  /-- It is a representation. -/
  map_add : ∀ y y', s (y + y') = s y * s y'
  /-- It descends to the torus. -/
  map_intCast : ∀ m : ι → ℤ, s (fun i => (m i : ℝ)) = 1
  /-- It lies over the torus. -/
  proj_eq : ∀ y, p (s y) = torusPoint b φ y

variable {b : LieAlgebra.Basis ι H} {φ : L →ₗ[ℂ] Matrix n n ℂ} {p : E →* Matrix n n ℂ}
  {s : (ι → ℝ) → E}

/-- The value at the origin. -/
theorem IsTorusSection.map_zero (hs : IsTorusSection b φ p s) : s 0 = 1 := by
  simpa [show (fun _ : ι => (0 : ℝ)) = 0 from rfl] using hs.map_intCast 0

variable [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] {G : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {x : ι → ℝ} {χ : E → ℂ} {δ : Type*} [Fintype δ] [DecidableEq δ] [Nonempty δ]
  {W : E →* Matrix δ δ ℂ}

namespace IsCompactFrame

variable (hE : IsComponentExtension b φ τ x p χ W) (hF : IsCompactFrame G φ b τ)
  (hs : IsTorusSection b φ p s)

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] in
include hE in
/-- The twist is multiplicative on the kernel. -/
theorem twist_mul {k k' : E} (hk : p k = 1) (hk' : p k' = 1) : χ (k * k') = χ k * χ k' := by
  have h := hE.twisted_rep (k * k') (by rw [map_mul, hk, hk', one_mul])
  rw [map_mul, hE.twisted_rep k hk, hE.twisted_rep k' hk', smul_mul_smul_comm, one_mul] at h
  obtain ⟨a⟩ := ‹Nonempty δ›
  simpa using (congrFun (congrFun h a) a).symm

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] in
include hE in
/-- The twist at the identity. -/
theorem twist_one : χ 1 = 1 := by
  have h := hE.twisted_rep 1 (map_one p)
  rw [map_one] at h
  obtain ⟨a⟩ := ‹Nonempty δ›
  simpa using (congrFun (congrFun h a) a).symm

include hF hs

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] in
/-- The representation takes values over the torus. -/
theorem section_mem_torusLifts (y : ι → ℝ) : s y ∈ hF.torusLifts p :=
  ⟨y, hs.proj_eq y⟩

omit [DecidableEq ι] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] in
/-- A value over the identity is the identity. -/
theorem section_eq_one {y : ι → ℝ} (h : p (s y) = 1) : s y = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ι → ℤ, y = fun i => (m i : ℝ) := by
    rw [hs.proj_eq] at h
    choose m hm using (hF.torusPoint_eq_one_iff y).1 h
    exact ⟨m, funext hm⟩
  rw [hm, hs.map_intCast]

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] in
/-- Every element over the torus is a value times an element of the kernel. -/
theorem exists_eq_section_mul {t : E} (ht : t ∈ hF.torusLifts p) :
    ∃ z k, p k = 1 ∧ t = s z * k := by
  obtain ⟨z, hz⟩ := ht
  refine ⟨z, (s z)⁻¹ * t, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [map_mul, hz, ← hs.proj_eq z, ← map_mul, inv_mul_cancel, map_one]

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] in
/-- A twisted character is determined by its values on the representation. -/
theorem hom_ext {c c' : hF.torusLifts p →* ℂ}
    (hc : ∀ k : hF.torusLifts p, p k = 1 → c k = χ k)
    (hc' : ∀ k : hF.torusLifts p, p k = 1 → c' k = χ k)
    (h : ∀ y, c ⟨s y, hF.section_mem_torusLifts hs y⟩ =
      c' ⟨s y, hF.section_mem_torusLifts hs y⟩) : c = c' := by
  refine MonoidHom.ext fun t => ?_
  obtain ⟨z, k, hk, ht⟩ := hF.exists_eq_section_mul hs t.2
  have hkm : k ∈ hF.torusLifts p := ⟨0, by rw [hk, torusPoint_zero]⟩
  obtain rfl : t = ⟨s z, hF.section_mem_torusLifts hs z⟩ * ⟨k, hkm⟩ := Subtype.ext ht
  rw [map_mul, map_mul, h, hc ⟨k, hkm⟩ hk, hc' ⟨k, hkm⟩ hk]

include hE

omit [DecidableEq ι] in
/-- **Every weight gives a twisted character** of the preimage of the torus. -/
theorem exists_weightHom (μ : ι → ℤ) :
    ∃ c : hF.torusLifts p →* ℂ, Continuous c ∧ (∀ k : hF.torusLifts p, p k = 1 → c k = χ k) ∧
      ∀ y, c ⟨s y, hF.section_mem_torusLifts hs y⟩ = weightExp μ y := by
  have hdiff : ∀ z z' k k', p k = 1 → p k' = 1 → s z * k = s z' * k' →
      weightExp μ z = weightExp μ z' ∧ k = k' := fun z z' k k' hk hk' h => by
    have h1 : p (s z) = p (s z') := by simpa [map_mul, hk, hk'] using congrArg p h
    have h2 : p (s (z - z')) = 1 := by
      have h3 : p (s (z - z')) * p (s z') = 1 * p (s z') := by
        rw [← map_mul, ← hs.map_add, sub_add_cancel, h1, one_mul]
      have h4 := congrArg (fun M => M * p (s z')⁻¹) h3
      simpa [mul_assoc, ← map_mul] using h4
    have h5 := hs.proj_eq (z - z')
    rw [h2] at h5
    choose m hm using (hF.torusPoint_eq_one_iff _).1 h5.symm
    have hz : z = (fun i => (m i : ℝ)) + z' := by rw [← funext hm, sub_add_cancel]
    refine ⟨by rw [hz, weightExp_add, weightExp_intCast, one_mul], ?_⟩
    rw [hz, hs.map_add, hs.map_intCast, one_mul] at h
    exact mul_left_cancel h
  choose Z K hK hdec using fun t : hF.torusLifts p => hF.exists_eq_section_mul hs t.2
  let f : hF.torusLifts p → ℂ := fun t => weightExp μ (Z t) * χ (K t)
  have hf : ∀ (t : hF.torusLifts p) (z : ι → ℝ) (k : E), p k = 1 → (t : E) = s z * k →
      f t = weightExp μ z * χ k := fun t z k hk ht => by
    obtain ⟨h1, h2⟩ := hdiff _ _ _ _ (hK t) hk ((hdec t).symm.trans ht)
    simp only [f, h1, h2]
  have hcomm : ∀ {k}, p k = 1 → ∀ e, Commute k e := fun hk => commute_of_map_eq_one hE hk
  let c : hF.torusLifts p →* ℂ :=
    { toFun := f
      map_one' := by
        rw [hf 1 0 1 (map_one p) (by simp [hs.map_zero]), weightExp, map_zero, mul_zero,
          Circle.exp_zero, twist_one hE]
        simp
      map_mul' := fun t t' => by
        rw [hf (t * t') (Z t + Z t') (K t * K t') (by rw [map_mul, hK, hK, one_mul]) (by
          show (t : E) * t' = _
          rw [hdec t, hdec t', hs.map_add, mul_assoc, ← mul_assoc (K t), (hcomm (hK t) _).eq]
          simp only [mul_assoc]), weightExp_add, twist_mul hE (hK t) (hK t'), Circle.coe_mul]
        simp only [f]
        ring }
  refine ⟨c, ?_, fun k hk => ?_, fun y => ?_⟩
  · -- the preimage of the torus is a quotient of a cube times the kernel
    have : CompactSpace {k : E // p k = 1} :=
      isCompact_iff_compactSpace.1
        (isClosed_eq hE.continuous_proj continuous_const).isCompact
    have : CompactSpace (Set.pi Set.univ fun _ : ι => Set.Icc (0 : ℝ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_Icc)
    let Φ : (Set.pi Set.univ fun _ : ι => Set.Icc (0 : ℝ) 1) × {k : E // p k = 1} →
        hF.torusLifts p := fun q => ⟨s q.1 * q.2, mul_mem (hF.section_mem_torusLifts hs _)
          (⟨0, by rw [q.2.2, torusPoint_zero]⟩ : (q.2 : E) ∈ hF.torusLifts p)⟩
    have hΦ : Continuous Φ := ((hs.continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    have hsurj : Function.Surjective Φ := fun t => by
      refine ⟨⟨⟨fun i => Int.fract (Z t i),
        fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ⟨K t, hK t⟩⟩, Subtype.ext ?_⟩
      show s _ * K t = t
      conv_rhs => rw [hdec t,
        show Z t = (fun i => Int.fract (Z t i)) + (fun i => (⌊Z t i⌋ : ℝ)) from
          funext fun i => (Int.fract_add_floor _).symm, hs.map_add, hs.map_intCast, mul_one]
    refine (hΦ.isClosedMap.isQuotientMap hΦ hsurj).continuous_iff.2 ?_
    have heq : (c ∘ Φ) = fun q => (weightExp μ q.1 : ℂ) *
        (Matrix.trace (W q.2) / Fintype.card δ) := funext fun q => by
      show f (Φ q) = _
      rw [hf (Φ q) q.1 q.2 q.2.2 rfl, hE.twisted_rep _ q.2.2]
      simp
    show Continuous (c ∘ Φ)
    rw [heq]
    exact (continuous_subtype_val.comp ((continuous_weightExp μ).comp
      (continuous_subtype_val.comp continuous_fst))).mul
      ((hE.continuous_rep.comp (continuous_subtype_val.comp continuous_snd)).matrix_trace.div_const
        _)
  · show f k = χ k
    rw [hf k 0 k hk (by rw [hs.map_zero, one_mul]), weightExp, map_zero, mul_zero, Circle.exp_zero]
    simp
  · show f ⟨s y, _⟩ = _
    rw [hf ⟨s y, _⟩ y 1 (map_one p) (mul_one _).symm, twist_one hE, mul_one]

/-- The twisted character of a weight. -/
def weightHom (μ : ι → ℤ) : hF.torusLifts p →* ℂ :=
  (hF.exists_weightHom hE hs μ).choose

omit [DecidableEq ι] in
/-- The character of a weight is twisted. -/
theorem weightHom_of_map_eq_one (μ : ι → ℤ) {k : hF.torusLifts p} (hk : p k = 1) :
    hF.weightHom hE hs μ k = χ k :=
  (hF.exists_weightHom hE hs μ).choose_spec.2.1 k hk

omit [DecidableEq ι] in
/-- The character of a weight is continuous. -/
theorem continuous_weightHom (μ : ι → ℤ) : Continuous (hF.weightHom hE hs μ) :=
  (hF.exists_weightHom hE hs μ).choose_spec.1

omit [DecidableEq ι] in
/-- The character of a weight on the representation. -/
theorem weightHom_section (μ : ι → ℤ) (y : ι → ℝ) :
    hF.weightHom hE hs μ ⟨s y, hF.section_mem_torusLifts hs y⟩ = weightExp μ y :=
  (hF.exists_weightHom hE hs μ).choose_spec.2.2 y

omit [DecidableEq ι] in
/-- Different weights have different characters. -/
theorem weightHom_injective : Function.Injective (hF.weightHom hE hs) := fun μ ν h =>
  weightExp_injective (funext fun y => Subtype.ext (by
    rw [← hF.weightHom_section hE hs μ y, h, hF.weightHom_section hE hs ν y]))

omit [DecidableEq ι] in
/-- **The twisted characters are the weights.** -/
theorem exists_weight {c : hF.torusLifts p →* ℂ} (hc : Continuous c)
    (hc' : ∀ k : hF.torusLifts p, p k = 1 → c k = χ k) : ∃ μ, hF.weightHom hE hs μ = c := by
  let ψ : (ι → ℝ) → ℂ := fun y => c ⟨s y, hF.section_mem_torusLifts hs y⟩
  obtain ⟨μ, hμ⟩ := exists_eq_weightCharacter (ψ := ψ)
    (hc.comp (hs.continuous.subtype_mk _))
    (by
      show c _ = 1
      rw [← map_one c]
      exact congrArg c (Subtype.ext hs.map_zero))
    (fun z w => by
      show c _ = c _ * c _
      rw [← map_mul]
      exact congrArg c (Subtype.ext (hs.map_add z w)))
    fun m hm => by
      choose k hk using hm
      show c _ = 1
      rw [← map_one c]
      exact congrArg c (Subtype.ext (by rw [funext hk]; exact hs.map_intCast k))
  exact ⟨μ, hF.hom_ext hs (fun k hk => hF.weightHom_of_map_eq_one hE hs μ hk) hc' fun y => by
    rw [hF.weightHom_section, coe_weightExp_eq_weightCharacter]
    exact (congrFun hμ y).symm⟩

omit hs [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [Nonempty δ] in
/-- The inverse of a normalising element induces the inverse automorphism. -/
theorem normalizes_inv {m : E} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : ∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z)) (z : ι → ℝ) :
    p m⁻¹ * torusDir b φ z * (p m⁻¹).adjugate = torusDir b φ (A.symm z) := by
  have hmG := hF.centralizerComponent_le _ (map_mem hE m)
  conv_lhs => rw [← A.apply_symm_apply z, ← hA]
  rw [hF.map_inv_eq_adjugate hE,
    show (p m).adjugate.adjugate = p m from
      left_inv_eq_right_inv (hF.adjugate_mul (hF.adjugate_mem hmG)) (hF.adjugate_mul hmG)]
  simp only [mul_assoc, hF.adjugate_mul hmG, mul_one, ← mul_assoc (p m).adjugate (p m), one_mul]

omit hs hE hF [TopologicalSpace E] [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] in
/-- A product of normalising elements induces the product of the automorphisms. -/
theorem normalizes_mul {m m' : E} {A A' : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : ∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z))
    (hA' : ∀ z, p m' * torusDir b φ z * (p m').adjugate = torusDir b φ (A' z)) (z : ι → ℝ) :
    p (m * m') * torusDir b φ z * (p (m * m')).adjugate = torusDir b φ ((A * A') z) := by
  rw [LinearEquiv.mul_apply, ← hA, ← hA', map_mul, Matrix.adjugate_mul_distrib]
  simp only [mul_assoc]

omit [DecidableEq ι] in
/-- **A normalising element permutes the weights.** -/
theorem exists_transport {m : E} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : ∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z)) (μ : ι → ℤ) :
    ∃ μ', ∀ t t' : hF.torusLifts p, m * t * m⁻¹ = t' →
      hF.weightHom hE hs μ' t = hF.weightHom hE hs μ t' := by
  obtain ⟨c', hc'⟩ := hF.exists_hom_apply_conj hE hA (hF.weightHom hE hs μ)
  have heq : ∀ t : hF.torusLifts p, c' t = hF.weightHom hE hs μ
      ⟨m * t * m⁻¹, hF.conj_mem_torusLifts hE hA t.2⟩ := fun t => hc' t _ rfl
  obtain ⟨μ', hμ'⟩ := hF.exists_weight hE hs (c := c')
    (((hF.continuous_weightHom hE hs μ).comp
      (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)).congr
        fun t => (heq t).symm)
    fun k hk => by
      rw [heq]
      have hk' : m * (k : E) * m⁻¹ = k := by
        rw [← (commute_of_map_eq_one hE hk m).eq, mul_inv_cancel_right]
      exact (congrArg _ (Subtype.ext hk')).trans (hF.weightHom_of_map_eq_one hE hs μ hk)
  exact ⟨μ', hμ' ▸ hc'⟩

omit hs [T2Space E] [Nonempty δ] in
/-- Elements with one automorphism conjugate the preimage of the torus alike. -/
theorem conj_eq_of_normalizes {m m' : E} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : ∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z))
    (hA' : ∀ z, p m' * torusDir b φ z * (p m').adjugate = torusDir b φ (A z)) {t : E}
    (ht : t ∈ hF.torusLifts p) : m * t * m⁻¹ = m' * t * m'⁻¹ := by
  obtain ⟨u, hu⟩ := hF.alcoveSystem.exists_simple_eq fun _ => 1
  have hreg : ∀ α ∈ rootForms b, α u ≠ 0 := fun α hα =>
    hF.alcoveSystem.apply_ne_zero_of_pos (fun i => by rw [hu]; norm_num) hα
  have hone := normalizes_mul (hF.normalizes_inv hE hA') hA u
  rw [LinearEquiv.mul_apply, A.symm_apply_apply] at hone
  have hG := hF.centralizerComponent_le _ (map_mem hE (m'⁻¹ * m))
  obtain ⟨v, hv⟩ := hF.exists_torusPoint_of_commute hG hreg ((hF.conj_eq_iff hG).1 hone)
  have hc := hF.commute_torusLifts hE (⟨v, hv⟩ : m'⁻¹ * m ∈ hF.torusLifts p) ht
  calc m * t * m⁻¹ = m' * ((m'⁻¹ * m) * t * (m'⁻¹ * m)⁻¹) * m'⁻¹ := by group
    _ = m' * t * m'⁻¹ := by rw [hc.eq, mul_inv_cancel_right]

/-- **The restrictions of twisted virtual representations on the weights** are the functions
invariant under lifts of generators of the stabiliser of the point. -/
theorem exists_twisted_iff_weights_invariant (hx : x ∈ hF.alcoveSystem.alcove)
    {κ : Type*} (gens : κ → ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)))
    (hgen : hF.alcoveSystem.stabilizerGroup x ≤ Subgroup.closure (Set.range gens))
    (F : κ → (ι → ℤ) → ι → ℤ)
    (hlift : ∀ i, ∃ m : E,
      (∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (gens i z)) ∧
      ∀ μ, ∀ t t' : hF.torusLifts p, m * t * m⁻¹ = t' →
        hF.weightHom hE hs (F i μ) t = hF.weightHom hE hs μ t')
    (g : (ι → ℤ) →₀ ℤ) :
    (∃ (N : ℕ) (d : Fin N → ℕ) (θ : ∀ i, E →* Matrix (Fin (d i)) (Fin (d i)) ℂ) (k : Fin N → ℤ),
      (∀ i, Continuous (θ i) ∧ ∀ e, p e = 1 → θ i e = χ e • 1) ∧
        ∀ y, (g.sum fun μ a => (a : ℂ) * weightExp μ y) =
          ∑ i, (k i : ℂ) * Matrix.trace (θ i (s y))) ↔
      ∀ i μ, g (F i μ) = g μ := by
  set wH := hF.weightHom hE hs
  have hinj : Function.Injective wH := hF.weightHom_injective hE hs
  set g' := g.mapDomain wH
  have hg' : ∀ c ∈ g'.support, Continuous c ∧ ∀ k : hF.torusLifts p, p k = 1 → c k = χ k :=
    fun c hc => by
      classical
      obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
      exact ⟨hF.continuous_weightHom hE hs μ, fun k hk => hF.weightHom_of_map_eq_one hE hs μ hk⟩
  have hsum : ∀ t : hF.torusLifts p, (g'.sum fun c a => (a : ℂ) * c t) =
      g.sum fun μ a => (a : ℂ) * wH μ t := fun t =>
    Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring
  have hkey := hF.exists_twisted_iff_invariant hE hg'
  constructor
  · rintro ⟨N, d, θ, k, hθ, hsumy⟩ i₀ μ
    have hinv := hkey.1 ⟨N, d, θ, k, hθ, fun t => ?_⟩
    · obtain ⟨m, hm, hF'⟩ := hlift i₀
      have h := hinv m _ hm (wH μ) (wH (F i₀ μ)) (hF' μ)
      rwa [Finsupp.mapDomain_apply hinj, Finsupp.mapDomain_apply hinj] at h
    · obtain ⟨z, e, he, ht⟩ := hF.exists_eq_section_mul hs t.2
      have hem : e ∈ hF.torusLifts p := ⟨0, by rw [he, torusPoint_zero]⟩
      obtain rfl : t = ⟨s z, hF.section_mem_torusLifts hs z⟩ * ⟨e, hem⟩ := Subtype.ext ht
      rw [hsum]
      calc (g.sum fun μ a => (a : ℂ) * wH μ (⟨s z, _⟩ * ⟨e, hem⟩))
          = χ e * g.sum fun μ a => (a : ℂ) * weightExp μ z := by
            rw [Finsupp.mul_sum]
            refine Finsupp.sum_congr fun μ _ => ?_
            rw [map_mul, hF.weightHom_section, hF.weightHom_of_map_eq_one hE hs μ he]
            ring
        _ = ∑ i, (k i : ℂ) * Matrix.trace (θ i (s z * e)) := by
            rw [hsumy, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, (hθ i).2 e he, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
              smul_eq_mul]
            ring
  · intro hinv
    -- invariance along every automorphism of the stabiliser
    have hall : ∀ A ∈ Subgroup.closure (Set.range gens), ∃ m : E,
        (∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z)) ∧
        ∀ μ μ', (∀ t t' : hF.torusLifts p, m * t * m⁻¹ = t' → wH μ' t = wH μ t') →
          g μ' = g μ := by
      intro A hA
      induction hA using Subgroup.closure_induction with
      | mem A hA =>
        obtain ⟨i₀, rfl⟩ := hA
        obtain ⟨m, hm, hF'⟩ := hlift i₀
        refine ⟨m, hm, fun μ μ' hμ' => ?_⟩
        rw [show μ' = F i₀ μ from hinj (MonoidHom.ext fun t =>
          (hμ' t ⟨_, hF.conj_mem_torusLifts hE hm t.2⟩ rfl).trans
            (hF' μ t ⟨_, hF.conj_mem_torusLifts hE hm t.2⟩ rfl).symm), hinv i₀]
      | one =>
        refine ⟨1, fun z => by simp, fun μ μ' hμ' => ?_⟩
        rw [show μ' = μ from hinj (MonoidHom.ext fun t => hμ' t t (by simp))]
      | mul A A' _ _ hA hA' =>
        obtain ⟨m, hm, hmg⟩ := hA
        obtain ⟨m', hm', hmg'⟩ := hA'
        refine ⟨m * m', normalizes_mul hm hm', fun μ μ₂ hμ₂ => ?_⟩
        obtain ⟨μ₁, hμ₁⟩ := hF.exists_transport hE hs hm μ
        rw [hmg' μ₁ μ₂ fun t t' htt' => ?_, hmg μ μ₁ hμ₁]
        have hmem := hF.conj_mem_torusLifts hE hm t'.2
        rw [hμ₁ t' ⟨_, hmem⟩ rfl]
        exact hμ₂ t _ (by show m * m' * t * (m * m')⁻¹ = m * t' * m⁻¹; rw [← htt']; group)
      | inv A _ hA =>
        obtain ⟨m, hm, hmg⟩ := hA
        refine ⟨m⁻¹, hF.normalizes_inv hE hm, fun μ μ' hμ' => ?_⟩
        refine (hmg μ' μ fun t t' htt' => (hμ' t' t ?_).symm).symm
        rw [← htt']
        group
    obtain ⟨N, d, θ, k, hθ, hsum'⟩ := hkey.2 fun m A hA c c' hcc' => by
      obtain ⟨m₀, hm₀, hinvA⟩ :=
        hall A (hgen ((hF.mem_stabilizerGroup_iff_exists_normalizes hE hx).2 ⟨m, hA⟩))
      -- `c` is the character of a weight exactly when `c'` is
      have hfwd : ∀ μ, c = wH μ → ∃ μ', c' = wH μ' := fun μ hμ => by
        obtain ⟨μ', hμ'⟩ := hF.exists_transport hE hs hA μ
        exact ⟨μ', MonoidHom.ext fun t => by
          rw [hcc' t ⟨_, hF.conj_mem_torusLifts hE hA t.2⟩ rfl, hμ,
            hμ' t ⟨_, hF.conj_mem_torusLifts hE hA t.2⟩ rfl]⟩
      have hbwd : ∀ μ', c' = wH μ' → ∃ μ, c = wH μ := fun μ' hμ' => by
        have hA' := hF.normalizes_inv hE hA
        obtain ⟨μ, hμ⟩ := hF.exists_transport hE hs hA' μ'
        refine ⟨μ, MonoidHom.ext fun t => ?_⟩
        rw [hμ t ⟨_, hF.conj_mem_torusLifts hE hA' t.2⟩ rfl,
          show hF.weightHom hE hs μ' = c' from hμ'.symm,
          hcc' ⟨_, hF.conj_mem_torusLifts hE hA' t.2⟩ t
            (by show m * (m⁻¹ * t * m⁻¹⁻¹) * m⁻¹ = t; group)]
      by_cases hc : ∃ μ, c = wH μ
      · obtain ⟨μ, rfl⟩ := hc
        obtain ⟨μ', rfl⟩ := hfwd μ rfl
        rw [Finsupp.mapDomain_apply hinj, Finsupp.mapDomain_apply hinj]
        exact hinvA μ μ' fun t t' htt' =>
          hcc' t t' ((hF.conj_eq_of_normalizes hE hA hm₀ t.2).trans htt')
      · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨μ, hμ⟩ =>
            hc (hbwd μ hμ.symm), Finsupp.mapDomain_of_notMem_range _ _ fun ⟨μ, hμ⟩ => hc ⟨μ, hμ.symm⟩]
    refine ⟨N, d, θ, k, hθ, fun y => ?_⟩
    rw [← hsum' ⟨s y, hF.section_mem_torusLifts hs y⟩, hsum]
    exact Finsupp.sum_congr fun μ _ => by rw [hF.weightHom_section hE hs μ y]

omit [DecidableEq ι] [T2Space E] [Nonempty δ] in
include hE hF hs in
/-- **A twisted class is determined by its character on the torus.** -/
theorem eq_of_character_section_eq {M : Type*} [Group M] {q : E →* M}
    (hq : ∀ k, p k = 1 → q k = 1) {y y' : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))}
    (hy : y ∈ twistedClasses q χ) (hy' : y' ∈ twistedClasses q χ)
    (h : ∀ z, equivariantK0.character (s z) y = equivariantK0.character (s z) y') : y = y' :=
  hF.eq_of_character_eq_on_torusLifts hE fun t ht => by
    obtain ⟨z, k, hk, rfl⟩ := hF.exists_eq_section_mul hs ht
    rw [character_mul_of_map_eq_one (hq k hk) _ hy, character_mul_of_map_eq_one (hq k hk) _ hy', h]

end IsCompactFrame

end LieStrata

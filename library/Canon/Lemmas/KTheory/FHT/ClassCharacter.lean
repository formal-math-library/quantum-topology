/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Splitting
import Canon.Lemmas.KTheory.Sections.FixedFrame

/-!
# The characters of the classes of splittings

Let `p` be a frame over a point fixed by the torus.  A class of splittings over the point has one
representative with the frame `p` up to scalars, so an element of the extension of `p` over the
torus point of `y` acts on the Hilbert space by a scalar times the representation at `y`.  These
scalars form the character of the class, twisted by the scalars of the kernel.  All continuous
twisted characters occur, each once, and an element that normalises the torus and fixes the point
moves the characters by conjugation.

## Main definitions

* `KTheory.CompactOperatorBundle.IsClassCharacter`: the character of a class at a frame.

## Main results

* `KTheory.CompactOperatorBundle.existsUnique_isClassCharacter`: every class has one.
* `KTheory.CompactOperatorBundle.IsClassCharacter.shift`: shifts multiply it by the character of
  the weight.
* `KTheory.CompactOperatorBundle.existsUnique_isClassCharacter_shift`: every twisted character
  belongs to one class.
* `KTheory.CompactOperatorBundle.IsClassCharacter.apply_conj`: translation is conjugation.
-/

open LieStrata
open scoped InnerProductSpace

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G} {p : P}
  {K : Subgroup (τ.FrameExtension p)}

/-- A unitary operator has one scalar in each of its multiples. -/
theorem eq_of_smul_unitary_eq {u : unitary (H →L[ℂ] H)} {z z' : ℂ}
    (h : z • (u : H →L[ℂ] H) = z' • (u : H →L[ℂ] H)) : z = z' :=
  smul_left_injective ℂ (M := H →L[ℂ] H) (fun h0 => by
    obtain ⟨f, hf⟩ := exists_norm_eq H zero_le_one
    simpa [h0, hf] using Unitary.norm_map u f) h

/-- `c` is the character of the class `C` at the frame `p`: an element over the torus point of
`y` acts by `c` times the representation at `y` of a representative with the frame `p`. -/
def IsClassCharacter (C : τ.SplittingClass a) (c : K →* ℂ) : Prop :=
  C.point = τ.proj p ∧ ∀ S : τ.TorusSplitting a, S.toClass = C → S.frame = p →
    ∀ (e : K) (y : ι → ℝ), τ.frameHom p e = a y →
      τ.frameRep p e = c e • (S.rep y : H →L[ℂ] H)

/-- A class over the point of a frame has a representative with this frame. -/
theorem exists_toClass_eq_and_frame_eq {C : τ.SplittingClass a} (hC : C.point = τ.proj p) :
    ∃ S : τ.TorusSplitting a, S.toClass = C ∧ S.frame = p := by
  obtain ⟨T, rfl⟩ := C.exists_toClass_eq
  obtain ⟨w, hw⟩ := τ.exists_act_eq T.frame p hC
  exact ⟨T.move w, (TorusSplitting.toClass_eq_iff.2 ⟨w, rfl⟩).symm, hw⟩

/-- Equivalent splittings with one frame have one representation. -/
theorem rep_eq_of_toClass_eq {S S' : τ.TorusSplitting a} (h : S.toClass = S'.toClass)
    (hf : S'.frame = S.frame) : S'.rep = S.rep := by
  obtain ⟨w, rfl⟩ := TorusSplitting.toClass_eq_iff.1 h
  obtain ⟨z, hz⟩ := (τ.act_eq_self_iff S.frame w).1 hf
  funext y
  rw [TorusSplitting.move_rep, mul_assoc, inv_mul_eq_iff_eq_mul]
  exact Subtype.ext (by simp [hz])

/-- It is enough to check the character at one representative. -/
theorem isClassCharacter_of_rep {S : τ.TorusSplitting a} (hS : S.frame = p) {c : K →* ℂ}
    (h : ∀ (e : K) (y : ι → ℝ), τ.frameHom p e = a y →
      τ.frameRep p e = c e • (S.rep y : H →L[ℂ] H)) :
    IsClassCharacter S.toClass c :=
  ⟨congrArg τ.proj hS, fun S' hS' hf e y he => by
    rw [rep_eq_of_toClass_eq hS'.symm (hf.trans hS.symm)]
    exact h e y he⟩

/-- The representation at a point over the same torus element. -/
theorem rep_eq_of_apply_eq (S : τ.TorusSplitting a)
    (hker : ∀ y y', a y = a y' → ∃ m : ι → ℤ, y' = y + fun i => (m i : ℝ)) {y y' : ι → ℝ}
    (h : a y = a y') : S.rep y = S.rep y' := by
  obtain ⟨m, rfl⟩ := hker y y' h
  rw [S.rep_add, S.rep_int, mul_one]

/-- **Every class over the point of the frame has one character.** -/
theorem existsUnique_isClassCharacter (ha_add : ∀ y y', a (y + y') = a y * a y')
    (hker : ∀ y y', a y = a y' → ∃ m : ι → ℤ, y' = y + fun i => (m i : ℝ))
    (hK : ∀ e : K, ∃ y, τ.frameHom p e = a y) {C : τ.SplittingClass a}
    (hC : C.point = τ.proj p) : ∃! c : K →* ℂ, IsClassCharacter C c := by
  obtain ⟨S, rfl, hS⟩ := exists_toClass_eq_and_frame_eq hC
  choose y hy using hK
  have hex : ∀ e : K, ∃ z : ℂ, τ.frameRep p e = z • (S.rep (y e) : H →L[ℂ] H) := fun e =>
    (τ.act_eq_act_iff p _ _).1 (by
      rw [← τ.frameHom_smul, hy e, ← hS]
      exact S.smul_frame (y e))
  choose z hz using hex
  have h1 : a 0 = 1 := by
    have h := ha_add 0 0
    rwa [add_zero, left_eq_mul] at h
  have hmul : ∀ e e', z (e * e') = z e * z e' := fun e e' =>
    eq_of_smul_unitary_eq (u := S.rep (y (e * e'))) <| by
      rw [← hz, rep_eq_of_apply_eq S hker (y := y (e * e')) (y' := y e + y e')
        (by rw [ha_add, ← hy, ← hy, ← hy, Subgroup.coe_mul, map_mul]),
        Subgroup.coe_mul, map_mul, hz e, hz e', S.rep_add, Submonoid.coe_mul, smul_mul_smul_comm]
  have hone : z 1 = 1 := eq_of_smul_unitary_eq (u := S.rep (y 1)) <| by
    rw [← hz, rep_eq_of_apply_eq S hker (y := y 1) (y' := 0) (by rw [← hy, h1, Subgroup.coe_one,
      map_one]), Subgroup.coe_one, map_one, one_smul]
    have h := S.rep_int 0
    simp only [Pi.zero_apply, Int.cast_zero] at h
    rw [show (0 : ι → ℝ) = fun _ => 0 from rfl, h]
    rfl
  refine ⟨MonoidHom.mk ⟨z, hone⟩ hmul,
    isClassCharacter_of_rep hS fun e v he => ?_, fun c hc => MonoidHom.ext fun e => ?_⟩
  · rw [← rep_eq_of_apply_eq S hker ((hy e).symm.trans he)]
    exact hz e
  · exact eq_of_smul_unitary_eq (u := S.rep (y e))
      ((hc.2 S rfl hS e _ (hy e)).symm.trans (hz e))

namespace IsClassCharacter

variable {C : τ.SplittingClass a} {c : K →* ℂ}

/-- The kernel of the map to the group acts by the character. -/
theorem frameRep_eq_smul_one (h : IsClassCharacter C c) (ha : a 0 = 1) {k : K}
    (hk : τ.frameHom p k = 1) : τ.frameRep p k = c k • (1 : H →L[ℂ] H) := by
  obtain ⟨S, rfl, hS⟩ := exists_toClass_eq_and_frame_eq h.1
  have h0 := S.rep_int 0
  simp only [Pi.zero_apply, Int.cast_zero] at h0
  rw [h.2 S rfl hS k 0 (hk.trans ha.symm), show (0 : ι → ℝ) = fun _ => 0 from rfl, h0]
  rfl

/-- The values have absolute value one. -/
theorem norm_apply (h : IsClassCharacter C c) (hK : ∀ e : K, ∃ y, τ.frameHom p e = a y) (e : K) :
    ‖c e‖ = 1 := by
  obtain ⟨S, rfl, hS⟩ := exists_toClass_eq_and_frame_eq h.1
  obtain ⟨y, hy⟩ := hK e
  obtain ⟨f, hf⟩ := exists_norm_eq H zero_le_one
  have h1 := τ.norm_frameRep_apply p (e : τ.FrameExtension p) f
  rw [h.2 S rfl hS e y hy, FunLike.coe_smul, Pi.smul_apply, norm_smul, Unitary.norm_map, hf,
    mul_one] at h1
  exact h1

variable [Fintype ι]

/-- **The character of a shift** is multiplied by the character of the weight. -/
theorem shift (h : IsClassCharacter C c) {μ : ι → ℤ} {c' : K →* ℂ}
    (hc' : ∀ (e : K) (y : ι → ℝ), τ.frameHom p e = a y → c' e = c e * weightExp μ y) :
    IsClassCharacter (C.shift μ) c' := by
  obtain ⟨S, rfl, hS⟩ := exists_toClass_eq_and_frame_eq h.1
  rw [SplittingClass.shift_toClass]
  refine isClassCharacter_of_rep (S := S.shift μ) hS fun e y he => ?_
  rw [h.2 S rfl hS e y he, hc' e y he, TorusSplitting.shift_rep, Submonoid.coe_mul,
    coe_weightUnitary, smul_mul_assoc, one_mul, smul_smul]
  congr 1
  rw [mul_assoc, ← Circle.coe_mul, ← weightExp_add_weight, add_neg_cancel, weightExp_zero,
    Circle.coe_one, mul_one]

variable {g : G} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} {hg : ∀ y, a (A y) = g * a y * g⁻¹}
  {hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}

/-- **Translation moves the characters by conjugation.** -/
theorem apply_conj (h : IsClassCharacter C c) {c' : K →* ℂ}
    (h' : IsClassCharacter (C.map g A hg hA) c') {m : τ.FrameExtension p}
    (hm : τ.frameHom p m = g) {e e' : K} (he' : (e' : τ.FrameExtension p) = m * e * m⁻¹)
    {y : ι → ℝ} (hy : τ.frameHom p e = a y) : c' e' = c e := by
  obtain ⟨S, rfl, hS⟩ := exists_toClass_eq_and_frame_eq h.1
  set u := τ.frameUnitary p m with hu
  have hfr : ((TorusSplitting.map g A hg hA S).move u⁻¹).frame = p := by
    rw [TorusSplitting.move_frame, TorusSplitting.map_frame, hS, ← hm, τ.frameHom_smul,
      τ.act_mul, hu, mul_inv_cancel, τ.act_one]
  have hy' : τ.frameHom p e' = a (A y) := by
    rw [he', map_mul, map_mul, map_inv, hm, hy, hg]
  have h2 := h'.2 _ (by
    rw [SplittingClass.map_toClass]
    exact (TorusSplitting.toClass_eq_iff.2 ⟨u⁻¹, rfl⟩).symm) hfr e' (A y) hy'
  have h3 : τ.frameRep p e' = c e • (((TorusSplitting.map g A hg hA S).move u⁻¹).rep (A y) :
      H →L[ℂ] H) := by
    rw [he', map_mul, map_mul, frameRep_inv, h.2 S rfl hS e y hy, TorusSplitting.move_rep,
      TorusSplitting.map_rep, LinearEquiv.symm_apply_apply, inv_inv, Submonoid.coe_mul,
      Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, frameRep_apply, hu,
      mul_smul_comm, smul_mul_assoc]
  exact eq_of_smul_unitary_eq (h2.symm.trans h3)

end IsClassCharacter

variable [Fintype ι] [T2Space G] [CompactSpace K]

omit [Fintype ι] in
/-- **The characters of classes are continuous.** -/
theorem IsClassCharacter.continuous {C : τ.SplittingClass a} {c : K →* ℂ}
    (h : IsClassCharacter C c) (ha : Continuous a) (ha_add : ∀ y y', a (y + y') = a y * a y')
    (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    (hK : ∀ e : K, ∃ y, τ.frameHom p e = a y) : Continuous c := by
  obtain ⟨S, rfl, hS⟩ := exists_toClass_eq_and_frame_eq h.1
  let B : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have : CompactSpace B :=
    isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_Icc)
  let Q : Set (B × K) := {u | τ.frameHom p u.2 = a u.1}
  have hQ : IsClosed Q := isClosed_eq
    ((τ.continuous_frameHom p).comp (continuous_subtype_val.comp continuous_snd))
    (ha.comp (continuous_subtype_val.comp continuous_fst))
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ.isCompact
  have hsnd : Continuous fun u : Q => u.1.2 := continuous_snd.comp continuous_subtype_val
  have hfst : Continuous fun u : Q => (u.1.1 : ι → ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hsurj : Function.Surjective fun u : Q => u.1.2 := fun e => by
    obtain ⟨y, hy⟩ := hK e
    refine ⟨⟨(⟨fun i => Int.fract (y i), fun i _ =>
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, e), ?_⟩, rfl⟩
    show τ.frameHom p e = a fun i => Int.fract (y i)
    have hsplit : y = (fun i => Int.fract (y i)) + fun i => (⌊y i⌋ : ℝ) :=
      funext fun i => (Int.fract_add_floor (y i)).symm
    rw [hy]
    conv_lhs => rw [hsplit, ha_add, ha_int, mul_one]
  rw [(hsnd.isClosedMap.isQuotientMap hsnd hsurj).continuous_iff]
  obtain ⟨f, hf⟩ := exists_norm_eq H zero_le_one
  have hval : Continuous fun u : Q =>
      ⟪(S.rep u.1.1 : H →L[ℂ] H) f, τ.frameRep p u.1.2 f⟫_ℂ :=
    ((S.continuous_rep f).comp hfst).inner
      ((τ.continuous_frameRep_apply p f).comp (continuous_subtype_val.comp hsnd))
  refine hval.congr fun u => ?_
  rw [h.2 S rfl hS u.1.2 u.1.1 u.2, FunLike.coe_smul, Pi.smul_apply, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one (by rw [Unitary.norm_map, hf]), mul_one]
  rfl

/-- **Every continuous twisted character is that of one shift of a class.** -/
theorem existsUnique_isClassCharacter_shift (ha : Continuous a)
    (ha_add : ∀ y y', a (y + y') = a y * a y')
    (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    (hK : ∀ e : K, ∃ y, τ.frameHom p e = a y) (hK' : ∀ y, ∃ e : K, τ.frameHom p e = a y)
    {C : τ.SplittingClass a} {c : K →* ℂ} (h : IsClassCharacter C c) {c' : K →* ℂ}
    (hc' : Continuous c') (htw : ∀ k : K, τ.frameHom p k = 1 → c' k = c k) :
    ∃! μ : ι → ℤ, IsClassCharacter (C.shift μ) c' := by
  have hc := h.continuous ha ha_add ha_int hK
  have hc0 : ∀ e, c e ≠ 0 := fun e h0 => by simpa [h0] using h.norm_apply hK e
  have hnorm : ∀ e, ‖c' e‖ = 1 := fun e => by
    obtain ⟨M, hM⟩ := (isCompact_range hc'.norm).bddAbove
    have hle : ∀ e, ‖c' e‖ ≤ 1 := fun e => not_lt.1 fun hlt => by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M hlt
      rw [← norm_pow, ← map_pow] at hk
      exact absurd (hM ⟨e ^ k, rfl⟩) (not_le.2 hk)
    refine le_antisymm (hle e) (not_lt.1 fun hlt => ?_)
    have h1 : (1 : ℝ) = ‖c' e‖ * ‖c' e⁻¹‖ := by
      rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
    nlinarith [hle e⁻¹, norm_nonneg (c' e), norm_nonneg (c' e⁻¹)]
  choose s hs using hK'
  let z : (ι → ℝ) → Circle := fun y =>
    ⟨c' (s y) / c (s y), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, hnorm, h.norm_apply hK, div_one])⟩
  have hz : ∀ (e : K) (y : ι → ℝ), τ.frameHom p e = a y → c' e = c e * (z y : ℂ) := fun e y he => by
    have hk : τ.frameHom p ((s y)⁻¹ * e : K) = 1 := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hs, he, inv_mul_cancel]
    have h1 : c' e = c' (s y) * c ((s y)⁻¹ * e) := by
      rw [← htw _ hk, ← map_mul, mul_inv_cancel_left]
    have h2 : c e = c (s y) * c ((s y)⁻¹ * e) := by rw [← map_mul, mul_inv_cancel_left]
    rw [h1, h2]
    show _ = _ * (c' (s y) / c (s y))
    field_simp [hc0 (s y)]
  have hone : ∀ y, (z y : ℂ) = c' (s y) / c (s y) := fun _ => rfl
  have hzc : Continuous z := by
    refine Continuous.subtype_mk ?_ _
    let Q : Set ((ι → ℝ) × K) := {u | τ.frameHom p u.2 = a u.1}
    have hQ : IsClosed Q := isClosed_eq
      ((τ.continuous_frameHom p).comp (continuous_subtype_val.comp continuous_snd))
      (ha.comp continuous_fst)
    have hπc : Continuous fun u : Q => u.1.1 := continuous_fst.comp continuous_subtype_val
    have hπ : IsClosedMap fun u : Q => u.1.1 :=
      isClosedMap_fst_of_compactSpace.comp hQ.isClosedEmbedding_subtypeVal.isClosedMap
    rw [(hπ.isQuotientMap hπc fun y => ⟨⟨(y, s y), hs y⟩, rfl⟩).continuous_iff]
    have hsnd : Continuous fun u : Q => u.1.2 := continuous_snd.comp continuous_subtype_val
    refine ((hc'.comp hsnd).div₀ (hc.comp hsnd) fun u => hc0 _).congr fun u => ?_
    simp only [Function.comp_apply, ← hone]
    rw [hz u.1.2 u.1.1 u.2]
    field_simp [hc0 u.1.2]
  have hzadd : ∀ y y', z (y + y') = z y * z y' := fun y y' => Subtype.ext <| by
    have he := hz (s y * s y') (y + y')
      (by rw [Subgroup.coe_mul, map_mul, hs, hs, ha_add])
    rw [map_mul, map_mul, hz (s y) y (hs y), hz (s y') y' (hs y')] at he
    show (z (y + y') : ℂ) = z y * z y'
    refine mul_left_cancel₀ (mul_ne_zero (hc0 (s y)) (hc0 (s y'))) ?_
    rw [← he]
    ring
  have hzint : ∀ m : ι → ℤ, z (fun i => (m i : ℝ)) = 1 := fun m => Subtype.ext <| by
    have he := hz 1 (fun i => (m i : ℝ)) (by rw [Subgroup.coe_one, map_one, ha_int])
    rw [map_one, map_one, one_mul] at he
    exact he.symm
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_weightExp_eq hzc hzadd hzint
  refine ⟨μ, h.shift fun e y he => by rw [hμ]; exact hz e y he, fun ν hν => huniq ν ?_⟩
  obtain ⟨S, rfl, hS⟩ := exists_toClass_eq_and_frame_eq h.1
  funext y
  have h1 := hν.2 (S.shift ν) (SplittingClass.shift_toClass ν S).symm hS (s y) y (hs y)
  rw [h.2 S rfl hS _ y (hs y), TorusSplitting.shift_rep, Submonoid.coe_mul, coe_weightUnitary,
    smul_mul_assoc, one_mul, smul_smul] at h1
  have h2 := eq_of_smul_unitary_eq h1
  refine Circle.ext ?_
  rw [hone, eq_div_iff (hc0 _), h2]
  calc (weightExp ν y : ℂ) * (c' (s y) * (weightExp (-ν) y : ℂ))
      = c' (s y) * ((weightExp ν y : ℂ) * (weightExp (-ν) y : ℂ)) := by ring
    _ = c' (s y) := by
      rw [← Circle.coe_mul, ← weightExp_add_weight, add_neg_cancel, weightExp_zero,
        Circle.coe_one, mul_one]

end KTheory.CompactOperatorBundle

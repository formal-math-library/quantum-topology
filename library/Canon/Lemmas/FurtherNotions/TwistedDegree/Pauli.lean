/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CharacterInjective
import Canon.Lemmas.KTheory.FHT.Degree
import Canon.Lemmas.KTheory.FHT.OriginClass
import Canon.Lemmas.KTheory.FHT.VertexExtension
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.FurtherNotions.TwistedDegree.FourGroup

/-!
# The twisted groups of a point for the Pauli matrices

The Pauli matrices are a projective representation of the four-group that is not a representation up
to scalars.  The elements of the central extension over those of the four-group other than the unit
anticommute with others, so a twisted class is determined by its dimension, which is even.  So the
twisted group of a point is free of rank one on the class of the unit section, of rank two, in every
even degree, and zero in every odd degree, while the untwisted group is free of rank four.

## Main results

* `FurtherNotions.TwistedDegree.existsUnique_zsmul_pauliUnit`: the generator.
* `FurtherNotions.TwistedDegree.pauliDegreeEquiv`: the groups in even degree.
* `FurtherNotions.TwistedDegree.eq_zero_of_odd`: the groups of a point in odd degree, for any twisting.
* `FurtherNotions.TwistedDegree.isEmpty_pauli_addEquiv_untwisted`: the twisting changes the group.
-/

open KTheory KTheory.CompactOperatorBundle Matrix

noncomputable section

namespace FurtherNotions.TwistedDegree

attribute [local instance high] pullbackFramesAction

section Extension

variable {E M : Type*} [Group E] [TopologicalSpace E] [Group M] {q : E →* M} {χ : E → ℂ}
  {a b k : E} {y : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))}

/-- The character of a twisted class vanishes at an element that anticommutes with another one. -/
theorem character_eq_zero_of_anticommute (hk : q k = 1) (hχ : χ k = -1) (hab : a * b = b * a * k)
    (hy : y ∈ twistedClasses q χ) : equivariantK0.character a y = 0 := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, θ, hθ, htw, rfl⟩ := hy
    rw [equivariantK0.character_idemClass_one]
    have h1 : θ b * θ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h2 : θ a = -(θ b * θ a * θ b⁻¹) := by
      calc θ a = θ a * θ b * θ b⁻¹ := by rw [mul_assoc, h1, mul_one]
        _ = θ (b * a * k) * θ b⁻¹ := by rw [← map_mul, hab]
        _ = -(θ b * θ a * θ b⁻¹) := by
          rw [map_mul, map_mul, htw k hk, hχ, neg_one_smul, mul_neg, mul_one, neg_mul]
    have h3 := congrArg Matrix.trace h2
    rw [Matrix.trace_neg, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul] at h3
    exact self_eq_neg.1 h3
  | zero => simp
  | add y y' _ _ hy hy' => rw [map_add, hy, hy', add_zero]
  | neg y _ hy => rw [map_neg, hy, neg_zero]

/-- Two elements that anticommute make the dimension of a twisted class even. -/
theorem exists_character_one_eq_two_mul (hk : q k = 1) (hχ : χ k = -1) (hab : a * b = b * a * k)
    (hy : y ∈ twistedClasses q χ) : ∃ n : ℤ, equivariantK0.character 1 y = 2 * n := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, θ, hθ, htw, rfl⟩ := hy
    rw [equivariantK0.character_idemClass_one]
    have h : θ a * θ b = -(θ b * θ a) := by
      rw [← map_mul, hab, map_mul, map_mul, htw k hk, hχ, neg_one_smul, mul_neg, mul_one]
    have hu (c : E) : (θ c).det ≠ 0 := fun h0 => by
      have h1 := congrArg Matrix.det ((map_mul θ c c⁻¹).symm.trans
        ((congrArg θ (mul_inv_cancel c)).trans (map_one θ)))
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hd := congrArg Matrix.det h
    rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, mul_comm (θ b).det, Fintype.card_fin,
      eq_comm, mul_eq_right₀ (mul_ne_zero (hu a) (hu b))] at hd
    obtain ⟨m, hm⟩ := (neg_one_pow_eq_one_iff_even (by norm_num)).1 hd
    refine ⟨m, ?_⟩
    rw [map_one, Matrix.trace_one, Fintype.card_fin, hm]
    push_cast
    ring
  | zero => exact ⟨0, by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨n, hn⟩ := hy
    obtain ⟨n', hn'⟩ := hy'
    exact ⟨n + n', by rw [map_add, hn, hn']; push_cast; ring⟩
  | neg y _ hy =>
    obtain ⟨n, hn⟩ := hy
    exact ⟨-n, by rw [map_neg, hn]; push_cast; ring⟩

end Extension

section Corner

variable {E 𝓗 A : Type*} [Group E] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] {ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {W : E →* (𝓗 →L[ℂ] 𝓗)}

/-- The corner of the whole space is the whole algebra. -/
theorem mem_corner_of_eq_top {U : FiniteInvariant W} (hU : U.1 = ⊤) (a : A) : a ∈ corner ev U := by
  have hone : U.1.starProjection = 1 := ContinuousLinearMap.ext fun x =>
    Submodule.starProjection_eq_self_iff.2 (hU ▸ Submodule.mem_top)
  exact mem_corner.2 ⟨by rw [hone, one_mul], by rw [hone, mul_one]⟩

variable {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M]
  [T2Space M] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [CompleteSpace 𝓗]
  [Nontrivial 𝓗] [FiniteDimensional ℂ 𝓗] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A] {α : AlgAction M A} {q : E →* M} {χ : E → ℂ}

/-- The class of the unit of the operators has the dimension of the space. -/
theorem character_one_k0Equiv (hS : IsCompactOperatorModel α q χ W ev)
    (e : EquivariantIdempotent α.unitAction) (hr : e.rank = 1) (he : ∀ i j, (e.matrix i j).fst = 0)
    (h1 : ∀ i j, ev (e.matrix i j).snd = 1) (hc : equivariantK0.of e ∈ α.k0) :
    equivariantK0.character 1 (hS.k0Equiv ⟨equivariantK0.of e, hc⟩ :
      equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))) = Module.finrank ℂ 𝓗 := by
  let U : NonzeroInvariant W :=
    ⟨⟨⊤, inferInstance, fun _ _ _ => Submodule.mem_top⟩, top_ne_bot⟩
  have hs : Subsingleton (Fin e.rank) := by
    rw [hr]
    infer_instance
  refine (hS.character_k0Equiv_of_mem_corner U e he (fun i j => mem_corner_of_eq_top rfl _) hc
    (κ := Fin e.rank × Fin U.1.dim) (T := 1) (S := 1) ?_ (Matrix.one_mul _) 1 (M := 1) ?_).trans ?_
  · refine Matrix.ext fun x y => ?_
    rw [Matrix.of_apply, h1, Matrix.mul_one, one_apply_eq_self, U.1.inner_vec,
      Matrix.one_apply]
    exact if_congr ⟨fun h => Prod.ext (Subsingleton.elim _ _) h, congrArg Prod.snd⟩ rfl rfl
  · rw [map_one, map_one, map_one, Matrix.one_kronecker_one]
  · rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hr, one_mul]
    exact congrArg Nat.cast (finrank_top ℂ 𝓗)

end Corner

section Point

variable {G Y H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TopologicalSpace Y] [Subsingleton Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [FiniteDimensional ℂ H] [TopologicalSpace Q] [MulAction G Q]

/-- The class over a point of an idempotent section with value the identity has the dimension of
the space. -/
theorem character_one_of_value_eq_one (σ : CompactOperatorBundle G Y H Q) (p : Q)
    (e : EquivariantIdempotent σ.action) (hr : e.rank = 1) (he : ∀ i j, (e.matrix i j).fst = 0)
    (h1 : ∀ i j, (e.matrix i j).snd.1 p = 1) (x : σ.twistedK) (hx : x.1 = equivariantK0.of e) :
    equivariantK0.character 1 ((σ.isCompactOperatorModel p).k0Equiv (σ.twistedKEquiv.symm x) :
        equivariantK0 (1 : σ.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) = Module.finrank ℂ H := by
  obtain ⟨⟨y, hc⟩, rfl⟩ := σ.twistedKEquiv.surjective x
  obtain rfl : y = equivariantK0.of e := (σ.coe_twistedKEquiv ⟨y, hc⟩).symm.trans hx
  rw [AddEquiv.symm_apply_apply]
  exact character_one_k0Equiv (σ.isCompactOperatorModel p) e hr he h1 hc

end Point

section Frames

variable {X : Type*} [TopologicalSpace X] [Subsingleton X] [MulAction (ℤˣ × ℤˣ) X]
  [ContinuousSMul (ℤˣ × ℤˣ) X] (p : pauliProjectiveRep.Frames X)

/-- Each element of the four-group other than the unit has one whose Pauli matrix anticommutes with
its own. -/
theorem exists_pauliUnitary_anticommute {g : ℤˣ × ℤˣ} (hg : g ≠ 1) : ∃ h : ℤˣ × ℤˣ,
    (pauliUnitary g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * pauliUnitary h =
      -(pauliUnitary h * pauliUnitary g) := by
  have key (g h : ℤˣ × ℤˣ) (he : signPower pauliX g.1 * signPower pauliZ g.2 *
      (signPower pauliX h.1 * signPower pauliZ h.2) =
        -(signPower pauliX h.1 * signPower pauliZ h.2 *
          (signPower pauliX g.1 * signPower pauliZ g.2))) :
      (pauliUnitary g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * pauliUnitary h =
        -(pauliUnitary h * pauliUnitary g) := by
    rw [coe_pauliUnitary, coe_pauliUnitary, ← map_mul, he, map_neg, map_mul]
  obtain ⟨a, b⟩ := g
  rcases Int.units_eq_one_or b with rfl | rfl
  · rcases Int.units_eq_one_or a with rfl | rfl
    · exact absurd rfl hg
    · exact ⟨(1, -1), key _ _ (by simp [signPower_one, signPower_neg_one, pauliZ_mul_pauliX])⟩
  · refine ⟨(-1, 1), key _ _ ?_⟩
    rcases Int.units_eq_one_or a with rfl | rfl
    · simp [signPower_one, signPower_neg_one, pauliZ_mul_pauliX]
    · simp [signPower_one, signPower_neg_one, pauliZ_mul_pauliX, Matrix.mul_assoc]

/-- An element of the extension of a frame over an element other than the unit anticommutes with
another one. -/
theorem exists_frameExtension_anticommute {a : (pauliTwisting X).FrameExtension p}
    (ha : (pauliTwisting X).frameHom p a ≠ 1) : ∃ b k : (pauliTwisting X).FrameExtension p,
      (pauliTwisting X).frameHom p k = 1 ∧ (pauliTwisting X).frameScalar p k = -1 ∧
        a * b = b * a * k := by
  obtain ⟨h, hh⟩ := exists_pauliUnitary_anticommute ha
  obtain ⟨b, rfl⟩ := (pauliTwisting X).surjective_frameHom p (fun _ => Subsingleton.elim _ _) h
  obtain ⟨w, hw⟩ := pauliProjectiveRep.exists_star_mul_mul_eq_smul
    pauliProjectiveRep.continuous_conj_of_discreteTopology p
  obtain ⟨y, hy⟩ := hw _ _ ((pauliTwisting X).frameHom_smul p a)
  obtain ⟨z, hz⟩ := hw _ _ ((pauliTwisting X).frameHom_smul p b)
  have hconj (S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
      star (w : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * S * w *
        (star (w : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * T * w) =
      star (w : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * (S * T) * w := by
    have h1 : (w : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        (star w : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 :=
      Unitary.mul_star_self_of_mem w.2
    calc _ = star (w : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * S *
          (w * star (w : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) * T * w := by
          simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one, mul_assoc (star _) S T]
  have hne (c : (pauliTwisting X).FrameExtension p) (x : ℂ)
      (hx : star (w : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        (pauliProjectiveRep.1 ((pauliTwisting X).frameHom p c) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * w =
        x • ((pauliTwisting X).frameUnitary p c :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) : x ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hx
    have h := Unitary.star_mul_self_of_mem
      (star w * pauliProjectiveRep.1 ((pauliTwisting X).frameHom p c) * w).2
    rw [show ((star w * pauliProjectiveRep.1 ((pauliTwisting X).frameHom p c) * w : unitary _) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 from hx, mul_zero] at h
    exact zero_ne_one h
  have hanti : (pauliTwisting X).frameRep p a * (pauliTwisting X).frameRep p b =
      -((pauliTwisting X).frameRep p b * (pauliTwisting X).frameRep p a) := by
    refine smul_right_injective _ (mul_ne_zero (hne a y hy) (hne b z hz)) ?_
    have h := hconj (pauliUnitary ((pauliTwisting X).frameHom p a))
      (pauliUnitary ((pauliTwisting X).frameHom p b))
    rw [hh, mul_neg, neg_mul, ← hconj] at h
    have h' := (congrArg₂ (· * ·) hy hz).symm.trans (h.trans (congrArg Neg.neg
      (congrArg₂ (· * ·) hz hy)))
    simp only [smul_mul_smul_comm] at h'
    rw [mul_comm z y] at h'
    exact h'.trans (smul_neg _ _).symm
  have hk : (pauliTwisting X).frameHom p ((b * a)⁻¹ * (a * b)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm ((pauliTwisting X).frameHom p b),
      inv_mul_cancel]
  refine ⟨b, _, hk, ?_, by rw [mul_inv_cancel_left]⟩
  have h := (pauliTwisting X).frameRep_eq_frameScalar_smul_one p hk
  rw [map_mul, map_mul _ a b, hanti, ← map_mul, mul_neg, ← map_mul, inv_mul_cancel, map_one,
    ← neg_one_smul ℂ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))] at h
  exact (smul_left_injective ℂ one_ne_zero h).symm

variable (X) in
/-- The class of the unit section in the twisted group. -/
def pauliUnit [CompactSpace X] : (pauliTwisting X).twistedK :=
  ⟨pauliProjectiveRep.unitClass pauliProjectiveRep.continuous_conj_of_discreteTopology,
    pauliProjectiveRep.unitClass_mem_twistedK _⟩

/-- The class of the unit section has dimension two. -/
theorem character_one_pauliUnit [CompactSpace X] :
    equivariantK0.character 1 (((pauliTwisting X).isCompactOperatorModel p).k0Equiv
      ((pauliTwisting X).twistedKEquiv.symm (pauliUnit X)) :
        equivariantK0 (1 : (pauliTwisting X).FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) = 2 := by
  have h := character_one_of_value_eq_one (pauliTwisting X) p
    ((pauliTwisting X).idempotentOfSection (pauliProjectiveRep.unitSection
      pauliProjectiveRep.continuous_conj_of_discreteTopology)
      (pauliProjectiveRep.unitSection_mul_self _) (pauliProjectiveRep.translate_unitSection _)) rfl
    (fun _ _ => rfl) (fun _ _ => pauliProjectiveRep.unitSection_apply
      pauliProjectiveRep.continuous_conj_of_discreteTopology p) (pauliUnit X) rfl
  rw [finrank_euclideanSpace_fin] at h
  exact h

/-- Two twisted classes of one dimension agree. -/
theorem eq_of_character_one_eq
    {x y : twistedClasses ((pauliTwisting X).frameHom p) ((pauliTwisting X).frameScalar p)}
    (h : equivariantK0.character 1 (x : equivariantK0 (1 : (pauliTwisting X).FrameExtension p →*
      (ℂ →ₐ[ℂ] ℂ))) = equivariantK0.character 1 y.1) : x = y := by
  refine Subtype.ext (equivariantK0.eq_of_character_eq fun a => ?_)
  by_cases ha : (pauliTwisting X).frameHom p a = 1
  · rw [← one_mul a, character_mul_of_map_eq_one ha 1 x.2, character_mul_of_map_eq_one ha 1 y.2, h]
  · obtain ⟨b, k, hk, hχ, hab⟩ := exists_frameExtension_anticommute p ha
    rw [character_eq_zero_of_anticommute hk hχ hab x.2,
      character_eq_zero_of_anticommute hk hχ hab y.2]

/-- **The twisted group of a point for the Pauli matrices** is free on the class of the unit
section, whose rank is two. -/
theorem existsUnique_zsmul_pauliUnit [Nonempty X] [CompactSpace X]
    (x : (pauliTwisting X).twistedK) : ∃! n : ℤ, x = n • pauliUnit X := by
  let p : pauliProjectiveRep.Frames X := (Classical.arbitrary X, Frame.one)
  let Φ := (pauliTwisting X).twistedKEquiv.symm.trans
    ((pauliTwisting X).isCompactOperatorModel p).k0Equiv
  have hu := character_one_pauliUnit p
  obtain ⟨a, ha⟩ := (pauliTwisting X).surjective_frameHom p (fun _ => Subsingleton.elim _ _)
    ((-1, 1) : ℤˣ × ℤˣ)
  obtain ⟨b, k, hk, hχ, hab⟩ := exists_frameExtension_anticommute p (a := a) (by rw [ha]; decide)
  obtain ⟨n, hn⟩ := exists_character_one_eq_two_mul hk hχ hab (Φ x).2
  refine ⟨n, Φ.injective (eq_of_character_one_eq p ?_), fun m hm => ?_⟩
  · rw [hn, map_zsmul, AddSubgroup.coe_zsmul, map_zsmul]
    refine Eq.trans ?_ (congrArg (n • ·) hu).symm
    rw [zsmul_eq_mul, mul_comm]
  · rw [hm, map_zsmul, AddSubgroup.coe_zsmul, map_zsmul] at hn
    have h := ((congrArg (m • ·) hu).symm.trans hn)
    rw [zsmul_eq_mul, mul_comm] at h
    exact Int.cast_injective (mul_left_cancel₀ two_ne_zero h)

end Frames

section Degree

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The twisted group in even degree is the twisted group. -/
def evenDegreeEquiv [T2Space X] (m : ℕ) : τ.TwistedKDegree (2 * m) ≃+ τ.twistedK :=
  (τ.twistedKDegreeEquiv (2 * m)).trans
    ((τ.sectionsAction.k0EquivEuclideanEven m).symm.trans τ.twistedKEquiv)

/-- The twisted group of a point in odd degree is zero. -/
theorem eq_zero_of_odd [Unique X] {d : ℕ} (hd : Odd d) (x : τ.TwistedKDegree d) : x = 0 := by
  obtain ⟨p, -⟩ := τ.surjective_proj default
  have : T2Space X := (Subsingleton.discreteTopology : DiscreteTopology X).toT2Space
  exact (τ.twistedKDegreeEquiv d).injective
    ((τ.point_k0_eq_zero_of_odd p hd _).trans (map_zero _).symm)

end Degree

section Values

variable (X : Type*) [TopologicalSpace X] [Unique X] [MulAction (ℤˣ × ℤˣ) X]
  [ContinuousSMul (ℤˣ × ℤˣ) X]

/-- The twisted group of a point for the Pauli matrices is infinite cyclic. -/
def pauliEquiv : ℤ ≃+ (pauliTwisting X).twistedK :=
  AddEquiv.ofBijective (zmultiplesHom _ (pauliUnit X)) ⟨fun m _ h =>
      (existsUnique_zsmul_pauliUnit (m • pauliUnit X)).unique rfl h,
    fun x => (existsUnique_zsmul_pauliUnit x).exists.imp fun _ h => h.symm⟩

/-- **The twisted groups of a point for the Pauli matrices** in even degree are infinite cyclic. -/
def pauliDegreeEquiv [T2Space X] (m : ℕ) : ℤ ≃+ (pauliTwisting X).TwistedKDegree (2 * m) :=
  (pauliEquiv X).trans (evenDegreeEquiv (pauliTwisting X) m).symm

/-- The untwisted group of a point for the four-group is free of rank four. -/
theorem nonempty_addEquiv_untwisted (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] :
    Nonempty ((Fin 2 × Fin 2 → ℤ) ≃+ (trivialTwisting (ℤˣ × ℤˣ) X H).twistedK) := by
  obtain ⟨e⟩ := nonempty_addEquiv_representationRing
  let p : (trivialProjectiveRep (ℤˣ × ℤˣ) H).Frames X := (default, Frame.one)
  have hp (g : ℤˣ × ℤˣ) : g • p = (trivialTwisting (ℤˣ × ℤˣ) X H).act p 1 :=
    ((smul_trivialTwisting g p).trans (show (g • p.1, p.2) = p from
      Prod.ext (Subsingleton.elim _ _) rfl)).trans ((trivialTwisting (ℤˣ × ℤˣ) X H).act_one p).symm
  obtain ⟨Φ, -⟩ := FurtherNotions.RepresentationClass.exists_addEquiv_isClassFor (π := 1)
    (fun _ => continuous_const) hp
  exact ⟨e.trans Φ⟩

/-- The twisting by the Pauli matrices changes the group of a point. -/
theorem isEmpty_pauli_addEquiv_untwisted (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    IsEmpty ((pauliTwisting X).twistedK ≃+ (trivialTwisting (ℤˣ × ℤˣ) X H).twistedK) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e'⟩ := nonempty_addEquiv_untwisted X H
  have h := (((pauliEquiv X).trans e).trans e'.symm).toIntLinearEquiv.finrank_eq
  simp at h

end Values

end FurtherNotions.TwistedDegree

end
